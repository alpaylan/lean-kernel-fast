import KernelFast

/-! Edge cases: what `decide_fast` does outside the happy path. -/

namespace KernelFastTest

/-! The reproductions from lean4#16865. -/

-- `Array.ofFn` is quadratic in the kernel; the derived equation goes through `List.ofFn`.
theorem viaArrayOfFn : (Array.ofFn (n := 1024) fun i => i.val).size = 1024 := by
  decide_fast

-- A lookup table built with `Vector.ofFn`. The rewrite only sees the goal as written, so a
-- table defined with `def` must be unfolded first.
def table : Vector Nat 1024 := Vector.ofFn fun i => i.val * 3 % 1024
theorem tableLookup : table[1000] = 952 := by
  unfold table; decide_fast

-- Without unfolding, nothing is rewritten and `decide_fast` is plain `decide +kernel`: still
-- correct, just not faster.
def smallTable : Vector Nat 16 := Vector.ofFn fun i => i.val * 3
theorem smallTableLookup : smallTable[5] = 15 := by decide_fast

/-! Failures stay failures. -/

-- A false statement is not proved.
example : True := by
  fail_if_success have : #[1, 2, 3].reverse = #[1, 2, 3] := by decide_fast
  trivial

-- Goals with free variables are not decidable by evaluation, with or without the rewrite.
example (a : Array Nat) : a.reverse.reverse = a := by
  fail_if_success decide_fast
  simp

/-! The rewrite can close the goal on its own; `decide_fast` then succeeds without `decide`. -/
theorem closedBySimp : (#[1, 2, 3] ++ #[4]).toList = [1, 2, 3, 4] := by decide_fast

end KernelFastTest
