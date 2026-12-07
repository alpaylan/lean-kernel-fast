import KernelFast

/-! Every `kernel_fast` equation depends only on `propext`, `Classical.choice` and `Quot.sound`. -/

open Lean Meta Elab Command in
elab "#check_kernel_fast_axioms" : command => do
  let some ext ← liftCoreM (getSimpExtension? `kernel_fast) | throwError "no kernel_fast simp set"
  let thms ← liftCoreM ext.getTheorems
  let names := thms.lemmaNames.toList.filterMap fun | .decl n .. => some n | _ => none
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← collectAxioms n
    for a in axs do
      unless a ∈ ok do throwError "{n} depends on {a}"
  logInfo m!"{names.length} kernel_fast equations, standard axioms only"

#check_kernel_fast_axioms
