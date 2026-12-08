# KernelFast

`decide_fast` is `decide +kernel` for goals over arrays, strings, byte arrays, powers and
logarithms that the kernel evaluates slowly. Before calling the kernel, it rewrites the goal with
`@[kernel_fast]` equations. Each equation has the form `f x = fFast x`, where `fFast` computes the
same value in a form that is cheap for the kernel to evaluate.

```lean
import KernelFast

example : (3 : UInt8) ^ (2 ^ 200 + 1) = 3 := by decide_fast
example : #[1, 2, 3, 4, 5].reverse = #[5, 4, 3, 2, 1] := by decide_fast
example : "HeLLo λ".toLower = "hello λ" := by decide_fast
```

## Soundness

- **No new trust.** Every `kernel_fast` equation is a theorem. `decide_fast` produces an
  ordinary proof term, the rewrite followed by `decide`, and the kernel checks all of it. There is
  no `native_decide`, `Lean.ofReduceBool` or `Lean.trustCompiler`.
- **Checked three ways in CI.**
  - `KernelFastTest.Axioms` checks that each equation (162 on v4.37.0-rc1) depends only on `propext`,
    `Classical.choice` and `Quot.sound`.
  - `KernelFastTest.ProofAxioms` does the same for every proof `decide_fast` produces in the
    tests.
  - `lake check --paranoid` exports the whole project and replays every declaration in a sandbox.
    It uses Lean's default and paranoid kernels and four independent kernels: lean4lean, nanoda,
    con-leche and con-ron. All six accept, and the axiom audit reports only the three standard
    axioms.
- **Opt-in.** The equations are in their own `kernel_fast` simp set, not in `@[simp]`. Importing
  the package does not change what `simp`, `decide` or `rfl` do. Only goals that call
  `decide_fast` are affected.
- **At least as strong as `decide +kernel`.** If the rewritten goal does not decide, `decide_fast`
  falls back to `decide +kernel` on the original goal. It can be slower on small goals, because it
  rewrites first, and slower when it falls back, because it tries twice.

CI builds and tests it on Lean v4.29.0, v4.32.0, v4.33.0, v4.34.1, v4.35.0, v4.36.0 and
v4.37.0-rc1. The derived equations depend on the core library, so their number varies by
version (123 on v4.29.0, 141 on v4.37.0-rc1). To use it, add the package as a dependency:

```toml
[[require]]
name = "kernelFast"
git = "https://github.com/alpaylan/lean-kernel-fast"
rev = "v0.0.2"
```

The package is written as Lean modules, so it can be imported from both `module` files and
ordinary files:

```lean
module
import KernelFast   -- `public import` to re-export it

theorem roundConstants_ok : RC = Vector.ofFn roundConstant := by decide_fast
```

## In `module` files

In a `module`, the kernel sees only the definitions that core marks `@[expose]`. On some
toolchains that makes plain `decide +kernel` fail outright, not just run slowly, on goals such as:

| Goal mentions | `decide +kernel` gets stuck in a module on |
|---|---|
| `Array.ofFn`, `Vector.ofFn` | v4.34.1 and earlier |
| `String.toUTF8` | v4.35.0 and earlier |
| `String.toUpper`, `String.toLower` | every tested version, v4.29.0 to v4.37.0-rc1 |

`decide_fast` rewrites these to definitions the kernel can see, and proves them on every
supported toolchain (`KernelFastTest/InModule.lean`).

## Example: the lean4#16865 lookup table

lean4#16865 reports a table of 1,024 entries built with `Vector.ofFn`, where one kernel
evaluation took about 16 s. The issue's reproductions, with and without `decide_fast`
(`KernelFastTest/EdgeCases.lean`):

```lean
theorem viaArrayOfFn : (Array.ofFn (n := 1024) fun i => i.val).size = 1024 := by
  decide_fast

def table : Vector Nat 1024 := Vector.ofFn fun i => i.val * 3 % 1024
theorem tableLookup : table[1000] = 952 := by
  unfold table; decide_fast
```

| | `decide +kernel` | `decide_fast` |
|---|---|---|
| `viaArrayOfFn` | 24.2–25.9 s | 3.6–4.2 s |
| `tableLookup` | 24.8–26.3 s | 3.1–7.5 s |

These are `lake env lean` wall times for the whole file, three runs each, on a loaded laptop with
Lean v4.37.0-rc1. A file that only imports `KernelFast` took 2.8–8.2 s.

`decide_fast` only rewrites what is visible in the goal. A table defined with `def` has to be
unfolded first (`unfold table`), or nothing is rewritten and `decide_fast` behaves like
`decide +kernel`.

## Why the kernel is slow here

- **Arrays.** To the kernel, an `Array` is a structure around a `List`, so `a[i]`, `set`, `push`
  and `extract` each walk the list. Index loops become quadratic. This is why `Array.reverse`,
  `append`, `zip`, `ofFn`, queries such as `contains` and `idxOf`, and `decide` on array
  equality are slow. A `String` is a `ByteArray`, which is an `Array UInt8`, so string functions
  that index or splice bytes pay the same cost: `String.append` is `ByteArray` `++`.
- **Strings rebuilt per character.** `String.map` (and so `toLower`/`toUpper`) replaces one
  character at a time. Each replacement writes one byte of the `ByteArray` (when both characters
  are ASCII) or splices copies of the slices around it, and each of those walks the byte list.
- **Recursion on the value of a number.** `UInt8.pow` through `UInt64.pow` and `BitVec.pow` use
  one multiplication per unit of the exponent. `Nat.log2` uses one halving per bit, and each
  halving costs O(bits).

## Where the equations come from

- **`KernelFast.Derived`.** `derive_kernel_fast` derives these from the core library's own
  list-model lemmas, in two families:
  - from `(F args).toList = rhs`: for arrays, `F args = rhs.toArray`; for strings,
    `F args = String.ofList rhs`;
  - from any unconditional equation between an array or string function applied to variables
    and an expression that uses only lists (plus `toList`, `size`, `length`), oriented toward the
    list side. This covers queries such as `contains`, `elem`, `idxOf`, `count`, `erase`,
    `find?`, `findSome?`, `min?`, `max?`, `sum` and `prod`. (`Array.foldl`, `all` and `any` are
    already linear in the kernel and need no rewrite.)

  On Lean v4.37.0-rc1 that gives 142 equations, covering `map`, `filter`, `filterMap`, `flatMap`,
  `ofFn`, `range`, `reverse`, `++`, `push`, `pop`, `set!`, `extract`, `zip`, `zipWith`,
  `takeWhile`, `unzip`, string `map`, `join`, `intercalate`, the queries above, and others.
  Because the equations are derived, they follow the core library as it changes.
- **`KernelFast.Pow` and `KernelFast.Log2`.** These provide square-and-multiply for `BitVec.pow`
  and `UIntN.pow`, and a binary-search `log2`, all proved equal to the originals. The recursion
  runs on a fuel argument of size `log2 e + 1`, because well-founded recursion does not reduce in
  the kernel.
- **`KernelFast.Manual`.** This covers the few cases with no list-model lemma:
  - `ByteArray.toList`;
  - `Array.take`;
  - `toLower`/`toUpper`, rewritten to `String.map`;
  - array equality, rewritten to list equality;
  - function-form calls (`UInt64.pow x n`, `BitVec.pow`, `Array.append`, `String.append`),
    rewritten to the `^` and `++` forms the other equations are stated for;
  - `Vector.ofFn`, rewritten to the `Array.ofFn` it is built from;
  - `String.toUTF8` and `String.toByteArray`, rewritten to the UTF-8 encoding of the
    character list.

## Limits

- Functions defined by well-founded recursion stay stuck in the kernel, for example
  `List.mergeSort`, `Array.qsort` and `String.splitOn`. The same is true of functions that reach
  an `opaque` extern, for example `String.toNat?` and `Char.repr`.
- `decide_fast` helps only callers that use it. Plain `decide` and `rfl` see the original
  definitions.
- It rewrites only the goal as written. Definitions of your own are not unfolded.
- Goals with free variables are not decided, with or without the rewrite
  (`KernelFastTest/EdgeCases.lean`).

## Related work

lean4#5806 plans the same mechanism for core: a `rsimp_decide` tactic over an `rsimp` simp set,
"initially without any promise of standard library coverage", leaving early adopters to extend
it. This package is such a simp set, derived and measured across the
standard library. lean4#16865 reports the array cost for `Array.ofFn`.

## Measurements

The equations were chosen by measuring the kernel on the standard library: 1,210 `Init`/`Std`
definitions at input sizes 1, 2, 4, …. The metric is kernel heartbeats, Lean's allocation counter, read
before and after the kernel checks `f args = value`. Heartbeats are deterministic: two runs gave
identical counts at all 3,182 sizes they shared. The table compares the original with the goal
after `simp only [kernel_fast]`, at the largest size both reached. The rewrite's own (simp) time
is not included.

| Function | Input | Heartbeats, original | With `kernel_fast` | Ratio | Growth exponent |
|---|---|---|---|---|---|
| `ByteArray.toList` | 1,024 bytes | 311,418,188 | 36,884 | 8,443× | 1.91 → 0.99 |
| `Array.append` | 512 + 512 elements | 190,794,549 | 194,781 | 980× | 1.97 → 1.00 |
| `Array.reverse` | 512 elements | 129,542,877 | 157,925 | 820× | 1.95 → 0.99 |
| `Array.zip` | 512 + 512 elements | 194,641,825 | 275,505 | 706× | 1.96 → 0.99 |
| `Array.take` | 512 elements | 115,991,544 | 195,152 | 594× | 1.96 → 0.99 |
| `Array.ofFn` | 1,024 elements | 149,472,738 | 319,679 | 468× | 1.97 → 1.00 |
| `Array.contains` | 512 elements | 66,873,376 | 177,196 | 377× | 1.96 → 0.97 |
| `String.map` | 64 characters | 58,803,138 | 169,411 | 347× | 3.27 → 0.93 |
| `String.toLower` | 64 characters | 58,714,868 | 169,601 | 346× | 3.22 → 0.94 |
| `String.append` | 512 + 512 characters | 213,574,060 | 2,385,499 | 90× | 1.91 → 1.31 |
| `String.intercalate` | 64 strings of 64 characters | 106,033,659 | 1,528,177 | 69× | 2.87 → 1.55 |
| `String.join` | 256 strings of 256 characters | 44,079,321 | 670,907 | 66× | 1.68 → 0.80 |
| `UInt64.pow` | exponent 98,305 | 29,741,304 | 30,766 | 967× | 1.0 → ≈ 0 |
| `BitVec.pow` | width 65,536, exponent 131,074 | 40,179,529 | 31,069 | 1,293× | 1.0 → ≈ 0 |

Growth exponents are log-log slopes of heartbeats against input size. For `String.intercalate`
the output has about s² characters, so a slope above 1 is expected.

Heartbeats undercount big-number arithmetic, so for `Nat` work the kernel time is the better
measure. `Nat.log2` at 131,072 bits: 2,850 ms originally (7,340,160 heartbeats), 5 ms with
`kernel_fast`; the original's time roughly triples per doubling of the bit length. For the
`pow` rows above: `UInt64.pow` 5,329 ms → 6 ms, `BitVec.pow` 8,383 ms → 6 ms. Kernel times are
from a loaded laptop and indicative only.

End to end, including the rewrite: `decide` on two equal 1,024-element `Array Nat` literals
took 66–95 s with `decide +kernel` and 3.7–7.6 s with `decide_fast` (three runs each, wall
clock, loaded laptop), where loading the file and elaborating the literal alone took 2.8–6.5 s.

Over the 234 function/input pairs the sweep flagged as slow (more than 5 s, timed out, or
growth exponent at least 1.5), `kernel_fast` gives at least 3× fewer heartbeats on 54, leaves
180 within that factor, and makes none worse by more than 1.5×. By namespace the 180 are 56
`String`, 35 `List`, 18 `BitVec`, 18 `Substring`, 17 `Array` and 36 others. A rewrite to lists
cannot help functions that are slow in their own `List` or `Nat`-recursive definitions.
