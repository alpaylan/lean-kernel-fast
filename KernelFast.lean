import KernelFast.Attr
import KernelFast.Log2
import KernelFast.Pow
import KernelFast.Derive
import KernelFast.Derived
import KernelFast.Manual
import KernelFast.Tactic

/-!
# KernelFast

Equations `f x = fFast x`, tagged `@[kernel_fast]`, where `fFast` is cheap for the kernel to
evaluate, and the `decide_fast` tactic, which rewrites with them before `decide +kernel`.
Every equation is a theorem, so `decide_fast` trusts nothing beyond the kernel.

* `KernelFast.Derived`: derived from the library's list-model lemmas (`derive_kernel_fast`).
* `KernelFast.Pow`, `KernelFast.Log2`: square-and-multiply and binary-search logarithm.
* `KernelFast.Manual`: the rest.
-/
