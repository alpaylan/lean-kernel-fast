import Lean
import KernelFast.Attr

/-!
# Deriving kernel-fast equations from list-model lemmas

The library states most `Array` and `String` operations through their lists:
`Array.toList_reverse : xs.reverse.toList = xs.toList.reverse`. To the kernel, lists are cheap,
and arrays and strings are not: an `Array` is a structure around a `List`, so indexed access walks
the list. Each such lemma gives an equation the kernel can use instead:

* `(F args).toList = rhs` for arrays gives `F args = rhs.toArray`, by `Array.toList_inj`.
* `(F args).toList = rhs` for strings gives `F args = String.ofList rhs`, by `String.toList_injective`.

`derive_kernel_fast` adds one such equation, with the `kernel_fast` attribute, for every
unconditional lemma of this shape in the environment.
-/

open Lean Meta Elab Command

namespace KernelFast

/-- Which list model a lemma's left-hand side goes through. -/
inductive Model | array | string

/-- `rhs` uses no `Array.*` or `String.*` function except `toList`, `size` and `length`. -/
def listOnly (rhs : Expr) : Bool :=
  rhs.getUsedConstants.all fun c =>
    !((`Array).isPrefixOf c || (`String).isPrefixOf c) ||
      c ∈ [``Array, ``String, ``Array.toList, ``Array.size, ``String.toList, ``String.length]

/-- If `thm : ∀ xs, (F args).toList = rhs` qualifies, the derived statement and its proof. -/
def derive? (thm : Name) (info : TheoremVal) : MetaM (Option (Expr × Expr)) := do
  let us := info.levelParams.map mkLevelParam
  forallTelescopeReducing info.type fun xs body => do
    -- unconditional only: no hypotheses
    for x in xs do
      if ← isProp (← inferType x) then return none
    let some (_, lhs, rhs) := body.eq? | return none
    let lhs := lhs.cleanupAnnotations
    let model ← if lhs.isAppOfArity ``Array.toList 2 then pure Model.array
      else if lhs.isAppOfArity ``String.toList 1 then pure Model.string else return none
    let inner := lhs.appArg!
    let .const f _ := inner.getAppFn | return none
    -- the head must be an array or string function (or `++`), and not the constructor itself
    let arrayOrString (g : Name) := (`Array).isPrefixOf g || (`String).isPrefixOf g
    -- `xs.unzip.fst`: a projection of an array function's result
    let projOfArrayFn := (f == ``Prod.fst || f == ``Prod.snd) &&
      (match inner.appArg!.getAppFn with | .const g _ => arrayOrString g | _ => false)
    unless arrayOrString f || f == ``HAppend.hAppend || projOfArrayFn do return none
    if inner.getAppArgs.isEmpty || f == ``List.toArray || f == ``String.ofList then
      return none
    unless listOnly rhs do return none
    let h := mkAppN (mkConst thm us) xs
    let (stmt, prf) ← match model with
      | .array =>
        let rhs' ← mkAppM ``List.toArray #[rhs]
        let stmt ← mkEq inner rhs'
        -- `rhs'.toList` reduces to `rhs`, so `h` proves `inner.toList = rhs'.toList`
        pure (stmt, ← mkAppM ``Iff.mp #[← mkAppOptM ``Array.toList_inj #[none, inner, rhs'], h])
      | .string =>
        let rhs' := mkApp (mkConst ``String.ofList) rhs
        let stmt ← mkEq inner rhs'
        let back ← mkEqSymm (← mkAppOptM ``String.toList_ofList #[rhs])
        pure (stmt, ← mkAppM ``String.toList_injective #[← mkEqTrans h back])
    unless ← isDefEq (← inferType prf) stmt do return none
    return some (← mkForallFVars xs stmt, ← mkLambdaFVars xs prf)

/-- Add a `kernel_fast` equation for every qualifying list-model lemma (see the module docs). -/
elab "derive_kernel_fast" : command => do
  let env ← getEnv
  let mut added : Nat := 0
  for (n, ci) in env.constants.toList do
    let .thmInfo info := ci | continue
    unless (`Array).isPrefixOf n || (`String).isPrefixOf n do continue
    if n.isInternalDetail then continue
    let some (ty, prf) ← liftTermElabM (try derive? n info catch _ => pure none) | continue
    let name := `KernelFast.Derived ++ n
    liftCoreM <| addDecl <| .thmDecl
      { name, levelParams := info.levelParams, type := ← liftTermElabM (instantiateMVars ty),
        value := ← liftTermElabM (instantiateMVars prf) }
    liftTermElabM <| Term.applyAttributes name #[{ name := `kernel_fast }]
    added := added + 1
  logInfo m!"derive_kernel_fast: {added} equations"

end KernelFast
