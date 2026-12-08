module

public import KernelFast.Attr
-- `String.toUpper`'s body is not exposed to modules; `import all` makes it visible here.
import all Init.Data.String.Modify

@[expose] public section

/-!
# Hand-written equations

For functions with no list-model lemma to derive from (see `KernelFast.Derive`).
-/

namespace KernelFast

theorem ByteArray.toList_loop_eq (b : ByteArray) :
    ∀ i r, ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  intro i r
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r h ih =>
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hi : i < b.data.toList.length := by rw [Array.length_toList]; exact h
    rw [List.drop_eq_getElem_cons hi]
    congr 2
    simp only [ByteArray.get!, Array.getElem_toList]
    exact getElem!_pos b.data i h
  | case2 i r h =>
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt h)]
    simp

/-- `ByteArray.toList` reads one byte at a time with `get!`, which walks the list inside the array. -/
@[kernel_fast] theorem ByteArray.toList_fast (b : ByteArray) : b.toList = b.data.toList := by
  simp [ByteArray.toList, toList_loop_eq]

/-- `Array.take` is `extract 0 n`; rewritten directly so that it need not be unfolded first. -/
@[kernel_fast] theorem Array.take_fast {α : Type _} (a : Array α) (n : Nat) :
    a.take n = (a.toList.take n).toArray := by
  apply Array.toList_inj.mp; simp

/-- To `String.map`, whose derived equation does the rest. -/
@[kernel_fast] theorem String.toLower_eq_map (s : String) : s.toLower = s.map Char.toLower := by
  unfold String.toLower; rfl
@[kernel_fast] theorem String.toUpper_eq_map (s : String) : s.toUpper = s.map Char.toUpper := by
  unfold String.toUpper; rfl

/-- `decide (a = b)` on arrays compares by index, which is quadratic in the kernel; compare the
lists instead. -/
@[kernel_fast] theorem Array.eq_fast {α : Type _} (a b : Array α) : (a = b) = (a.toList = b.toList) :=
  propext Array.toList_inj.symm

end KernelFast

namespace KernelFast

/-! Function-form calls, rewritten to the notation the equations above are stated for. -/
@[kernel_fast] theorem BitVec.pow_eq_hPow {w : Nat} (x : BitVec w) (n : Nat) : BitVec.pow x n = x ^ n := rfl
@[kernel_fast] theorem UInt8.pow_eq_hPow (x : UInt8) (n : Nat) : UInt8.pow x n = x ^ n := rfl
@[kernel_fast] theorem UInt16.pow_eq_hPow (x : UInt16) (n : Nat) : UInt16.pow x n = x ^ n := rfl
@[kernel_fast] theorem UInt32.pow_eq_hPow (x : UInt32) (n : Nat) : UInt32.pow x n = x ^ n := rfl
@[kernel_fast] theorem UInt64.pow_eq_hPow (x : UInt64) (n : Nat) : UInt64.pow x n = x ^ n := rfl
@[kernel_fast] theorem Array.append_eq_hAppend {α : Type _} (a b : Array α) : Array.append a b = a ++ b := rfl
@[kernel_fast] theorem String.append_eq_hAppend (s t : String) : String.append s t = s ++ t := rfl

/-- A string's UTF-8 bytes, computed from its characters. -/
@[kernel_fast] theorem String.toByteArray_fast (s : String) : s.toByteArray = s.toList.utf8Encode := by
  rw [← String.toByteArray_ofList, String.ofList_toList]
@[kernel_fast] theorem String.toUTF8_fast (s : String) : s.toUTF8 = s.toList.utf8Encode := by
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_fast]

/-- `Vector.ofFn` builds an `Array.ofFn`; exposing it lets the `Array.ofFn` equation fire. -/
@[kernel_fast] theorem Vector.ofFn_eq_mk {α : Type _} {n : Nat} (f : Fin n → α) :
    Vector.ofFn f = Vector.mk (Array.ofFn f) Array.size_ofFn := rfl

end KernelFast

end
