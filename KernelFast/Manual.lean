import KernelFast.Attr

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
@[kernel_fast] theorem String.toLower_eq_map (s : String) : s.toLower = s.map Char.toLower := rfl
@[kernel_fast] theorem String.toUpper_eq_map (s : String) : s.toUpper = s.map Char.toUpper := rfl

/-- `decide (a = b)` on arrays compares by index, which is quadratic in the kernel; compare the
lists instead. -/
@[kernel_fast] theorem Array.eq_fast {α : Type _} (a b : Array α) : (a = b) = (a.toList = b.toList) :=
  propext Array.toList_inj.symm

end KernelFast
