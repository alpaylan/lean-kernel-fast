module

public import KernelFast.Attr
public import KernelFast.Log2

@[expose] public section

/-!
# Powers, computable by the kernel

`UInt8.pow`, …, `UInt64.pow` and `BitVec.pow` recurse once per unit of the exponent, so the kernel
needs `n` multiplications (and stack frames) for `x ^ n`. Square-and-multiply needs `log₂ n`.
It recurses on a fuel argument because well-founded recursion on `e / 2` does not reduce in the
kernel; `log2` (binary search over shifts) supplies enough fuel cheaply.
-/

namespace KernelFast

/-- `b ^ e % m`, if `e < 2 ^ fuel`. -/
def powModAux (m : Nat) : (fuel b e : Nat) → Nat
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else
      let r := powModAux m fuel (b * b % m) (e / 2)
      if e % 2 = 0 then r else r * b % m

theorem powModAux_eq (m : Nat) : ∀ fuel b e, e < 2 ^ fuel → powModAux m fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro b e h; simp at h; subst h; simp [powModAux]
  | succ fuel ih =>
    intro b e h
    unfold powModAux
    by_cases he : e = 0
    · subst he; simp
    · simp only [he, ite_false]
      rw [ih _ _ (by rw [Nat.pow_succ] at h; omega)]
      have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
      split
      · next h2 => rw [hsq]; congr 2; omega
      · next h2 =>
        rw [Nat.mul_mod, hsq, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ]
        congr 2; omega

/-- `b ^ e % m`, by square-and-multiply. -/
def powMod (m b e : Nat) : Nat := powModAux m (log2 e + 1) b e

theorem powMod_eq (m b e : Nat) : powMod m b e = b ^ e % m :=
  powModAux_eq m _ b e (log2_eq e ▸ Nat.lt_log2_self)

/-- Core has this as `BitVec.toNat_pow` only from v4.36.0 on. -/
theorem toNat_pow {w : Nat} (x : BitVec w) (n : Nat) : (x ^ n).toNat = x.toNat ^ n % 2 ^ w := by
  induction n with
  | zero => simp [BitVec.pow_zero]
  | succ n ih => rw [BitVec.pow_succ, BitVec.toNat_mul, ih, Nat.pow_succ, Nat.mod_mul_mod]

@[kernel_fast] theorem BitVec.pow_fast {w : Nat} (x : BitVec w) (n : Nat) :
    x ^ n = BitVec.ofNat w (powMod (2 ^ w) x.toNat n) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_pow]
  simp [powMod_eq]

@[kernel_fast] theorem UInt8.pow_fast (x : UInt8) (n : Nat) :
    x ^ n = UInt8.ofBitVec (BitVec.ofNat 8 (powMod (2 ^ 8) x.toNat n)) := by
  apply UInt8.toBitVec_inj.mp; simp; rw [BitVec.pow_fast]; rfl
@[kernel_fast] theorem UInt16.pow_fast (x : UInt16) (n : Nat) :
    x ^ n = UInt16.ofBitVec (BitVec.ofNat 16 (powMod (2 ^ 16) x.toNat n)) := by
  apply UInt16.toBitVec_inj.mp; simp; rw [BitVec.pow_fast]; rfl
@[kernel_fast] theorem UInt32.pow_fast (x : UInt32) (n : Nat) :
    x ^ n = UInt32.ofBitVec (BitVec.ofNat 32 (powMod (2 ^ 32) x.toNat n)) := by
  apply UInt32.toBitVec_inj.mp; simp; rw [BitVec.pow_fast]; rfl
@[kernel_fast] theorem UInt64.pow_fast (x : UInt64) (n : Nat) :
    x ^ n = UInt64.ofBitVec (BitVec.ofNat 64 (powMod (2 ^ 64) x.toNat n)) := by
  apply UInt64.toBitVec_inj.mp; simp; rw [BitVec.pow_fast]; rfl

end KernelFast

end
