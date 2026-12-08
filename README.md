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
  - `KernelFastTest.Axioms` checks that each of the 156 equations depends only on `propext`,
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

Tested with Lean v4.37.0-rc1. To use it, add the package as a dependency:

```toml
[[require]]
name = "kernelFast"
git = "https://github.com/alpaylan/lean-kernel-fast"
rev = "main"
```

## Why the kernel is slow here

- **Arrays.** To the kernel, an `Array` is a structure around a `List`, so `a[i]`, `set`, `push`
  and `extract` each walk the list. Index loops become quadratic. That covers `Array.reverse`,
  `append`, `zip`, `ofFn`, and `decide` on array equality. It also covers `String.append` and
  `String.map`, which go through byte arrays.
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
    list side. This covers queries and folds such as `contains`, `idxOf`, `count`, `foldl`,
    `all`, `any`, `find?`, `max?` and `sum`.

  On Lean v4.37.0-rc1 that gives 145 equations, covering `map`, `filter`, `filterMap`, `flatMap`,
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
  - array equality, rewritten to list equality.

## Limits

- Functions defined by well-founded recursion stay stuck in the kernel, for example
  `List.mergeSort`, `Array.qsort` and `String.splitOn`. The same is true of functions that reach
  an `opaque` extern, for example `String.toNat?` and `Char.repr`.
- `decide_fast` helps only callers that use it. Plain `decide` and `rfl` see the original
  definitions.

## Related work

lean4#5806 plans the same mechanism for core: a `rsimp_decide` tactic over an `rsimp` simp set. It
explicitly makes no promise of standard library coverage. This package is such a simp set,
derived and measured across the standard library. lean4#16865 reports the array cost for
`Array.ofFn`.

## Measurements

The equations were chosen by measuring how the kernel's cost grows on the standard library: every
first-order `Init`/`Std` definition, at input sizes 1, 2, 4, …. The table shows kernel time to
check `f args = value`, before and after the rewrite. These are wall-clock times on a loaded
machine, so treat them as indicative.

| Function | Size | Original | With `kernel_fast` |
|---|---|---|---|
| `Array.reverse` | 512 elements | 23 s | 16 ms |
| `Array.zip` | 512 elements | 18 s | 23 ms |
| `Array.take` | 512 elements | 16 s | 19 ms |
| `ByteArray.toList` | 512 bytes | 6.7 s | 8 ms |
| `String.append` | 512 + 512 chars | 18 s | 0.24 s |
| `String.toLower` | 64 chars | 8.7 s | 25 ms |
| `String.intercalate` | 64 strings, 64-char separator | 21 s | 0.10 s |
| `UInt64.pow` | 16-bit exponent | 4.7 s | 9 ms |
| `BitVec.pow` | width and exponent 65,536 | 12 s | 12 ms |
| `Nat.log2` | 131,072 bits | 5.4 s | 9 ms |
