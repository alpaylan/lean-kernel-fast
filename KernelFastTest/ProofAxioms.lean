import KernelFastTest.Examples
import KernelFastTest.EdgeCases
import KernelFastTest.InModule

/-! The proofs `decide_fast` produced in `KernelFastTest.Examples`, `KernelFastTest.EdgeCases` and `KernelFastTest.InModule` use only standard axioms: in
particular no `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. -/

open Lean Elab Command in
elab "#check_decide_fast_axioms" : command => do
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  for (name, ci) in (← getEnv).constants.toList do
    unless (`KernelFastTest).isPrefixOf name do continue
    let .thmInfo _ := ci | continue
    for a in ← collectAxioms name do
      unless a ∈ ok do throwError "{name} depends on {a}"
    n := n + 1
  if n == 0 then throwError "no test theorems found"
  logInfo m!"{n} decide_fast proofs, standard axioms only"

#check_decide_fast_axioms
