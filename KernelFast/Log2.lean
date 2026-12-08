module

public import KernelFast.Attr

@[expose] public section

/-!
# Binary logarithm, computable by the kernel

`log2 n = ⌊log₂ n⌋` (and `log2 0 = 0`) is the same function as `Nat.log2` (`log2_eq`), computed
differently. The kernel evaluates `Nat.log2` one halving at a time, and each halving costs time
linear in the bit length, so the whole is quadratic: seconds for numbers of tens of thousands of
bits. `log2` finds the bit length by binary search over shifts, which the kernel performs with GMP,
in 64 steps for any `n < 2^(2^64)`.
-/

namespace KernelFast

/-- `acc + ⌊log₂ n⌋`, for `n < 2^(2^j)`: at each step, whether the top half of the `2^(j+1)`
possible bits is empty. -/
def log2Search : (j n acc : Nat) → Nat
  | 0, _, acc => acc
  | j + 1, n, acc =>
    if n >>> 2 ^ j = 0 then log2Search j n acc else log2Search j (n >>> 2 ^ j) (acc + 2 ^ j)

/-- `⌊log₂ n⌋`, with `log2 0 = 0`. -/
def log2 (n : Nat) : Nat := if n >>> 2 ^ 64 = 0 then log2Search 64 n 0 else Nat.log2 n

theorem log2_eq_of_bounds {n k : Nat} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) : Nat.log2 n = k := by
  have hn : n ≠ 0 := by have := Nat.two_pow_pos k; omega
  apply Nat.le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hn).mpr h2)
  · exact (Nat.le_log2 hn).mpr h1

theorem log2_div_pow {n s : Nat} (h : n / 2 ^ s ≠ 0) : Nat.log2 n = s + Nat.log2 (n / 2 ^ s) := by
  have hL1 := (Nat.le_log2 h).mp (Nat.le_refl _)
  have hL2 := (Nat.log2_lt h).mp (Nat.lt_succ_self _)
  apply log2_eq_of_bounds
  · rw [Nat.pow_add, Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mp hL1
  · rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mp hL2

theorem log2Search_eq (j : Nat) : ∀ n acc, n < 2 ^ 2 ^ j → log2Search j n acc = acc + Nat.log2 n := by
  induction j with
  | zero =>
    intro n acc h
    have : n = 0 ∨ n = 1 := by simp at h; omega
    have h0 : Nat.log2 0 = 0 := by decide
    have h1 : Nat.log2 1 = 0 := by decide
    rcases this with rfl | rfl <;> simp [log2Search, h0, h1]
  | succ j ih =>
    intro n acc h
    simp only [log2Search, Nat.shiftRight_eq_div_pow]
    split
    · next h0 => exact ih n acc (by rwa [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)] at h0)
    · next h0 =>
      rw [ih _ _ ?_, log2_div_pow h0, Nat.add_assoc]
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ']
      exact h

theorem log2Search_eq_of_shift (d n : Nat) (h : n >>> 2 ^ d = 0) : log2Search d n 0 = Nat.log2 n := by
  rw [log2Search_eq d n 0 ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp
    (Nat.shiftRight_eq_div_pow n _ ▸ h)), Nat.zero_add]

theorem log2_eq (n : Nat) : log2 n = Nat.log2 n := by
  unfold log2
  split
  · next h => exact log2Search_eq_of_shift 64 n h
  · rfl

@[kernel_fast] theorem Nat.log2_fast (n : Nat) : Nat.log2 n = log2 n := (log2_eq n).symm

end KernelFast

end
