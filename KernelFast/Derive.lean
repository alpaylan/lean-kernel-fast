module

public meta import Lean
public import KernelFast.Attr

@[expose] public meta section

/-!
# Deriving kernel-fast equations from list-model lemmas

The library states most `Array` and `String` operations through their lists:
`Array.toList_reverse : xs.reverse.toList = xs.toList.reverse`. To the kernel, lists are cheap,
and arrays and strings are not: an `Array` is a structure around a `List`, so indexed access walks
the list. Each such lemma gives an equation the kernel can use instead:

* `(F args).toList = rhs` for arrays gives `F args = rhs.toArray`, by `Array.toList_inj`.
* `(F args).toList = rhs` for strings gives `F args = String.ofList rhs`, by `String.toList_injective`.

The library also states many queries directly through lists, in either direction:
`Array.contains_toList : xs.toList.contains a = xs.contains a`,
`List.idxOf_toArray : l.toArray.idxOf a = l.idxOf a`. Each unconditional equation between an array
or string function applied to variables (or to `l.toArray`, `String.ofList l`) and a list-only
expression gives an equation oriented towards the list side.

`derive_kernel_fast` adds one such equation, with the `kernel_fast` attribute, for every lemma of
either shape in the environment.

**Termination.** Every derived equation rewrites `F args`, with `F` an array or string function,
to a list-only term built from `args`: one that uses no array or string function except `toList`,
`size`, `length` and the types themselves, which are never rewritten. Ordering array and string
functions above all other constants, each rewrite decreases the term in the recursive path
ordering (even if an argument is copied), so rewriting with the set terminates.
-/

open Lean Meta Elab Command

namespace KernelFast

/-- Which list model a lemma's left-hand side goes through. -/
inductive Model | array | string

/-- `rhs` uses no `Array.*` or `String.*` function except `toList`, `size` and `length`, and no
`Std.*` constant (such as the `0...n` ranges, which do not reduce in modules). -/
def listOnly (rhs : Expr) : Bool :=
  rhs.getUsedConstants.all fun c =>
    c ∈ [``Array, ``String, ``Array.toList, ``Array.size, ``String.toList, ``String.length] ||
      !((`Array).isPrefixOf c || (`String).isPrefixOf c || (`Std).isPrefixOf c ||
        arrayOrStringInst c)
where
  /-- Instances such as `instAppendString`: `r ++ s` on strings is a string function too. -/
  arrayOrStringInst (c : Name) : Bool :=
    let n := match c with | .str _ s => s | _ => ""
    n.startsWith "inst" && ((n.splitOn "String").length > 1 || (n.splitOn "Array").length > 1)

/-- If `thm : ∀ xs, (F args).toList = rhs` qualifies, the derived statement and its proof. -/
def derive? (thm : Name) (info : ConstantVal) : MetaM (Option (Expr × Expr)) := do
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

/-- Array and string functions that derived equations may rewrite: not the list views and sizes
that list-only terms keep, nor positions, slices and propositions. -/
def rewritable (f : Name) : Bool :=
  ((`Array).isPrefixOf f || (`String).isPrefixOf f) &&
  f ∉ [``Array, ``String, ``Array.toList, ``Array.size, ``String.toList, ``String.length] &&
  !((`String.Pos).isPrefixOf f || (`String.Slice).isPrefixOf f || (`Array.Perm).isPrefixOf f)

/-- An argument of the rewritten function: a variable, or an array or string built from one. -/
def simpleArg (e : Expr) : Bool :=
  e.isFVar || e.isSort ||
  ((e.isAppOfArity ``List.toArray 2 || e.isAppOfArity ``String.ofList 1) && e.appArg!.isFVar)

/-- If `thm : ∀ xs, a = b` with one side `F args` (`F` rewritable, simple arguments) and the other
side list-only, the equation `F args = listSide` and its proof. -/
def deriveQuery? (thm : Name) (info : ConstantVal) : MetaM (Option (Expr × Expr)) := do
  if (thm.toString.splitOn "_simp_").length > 1 || (thm.toString.splitOn "_cbv_").length > 1 then
    return none
  let us := info.levelParams.map mkLevelParam
  forallTelescopeReducing info.type fun xs body => do
    for x in xs do
      if ← isProp (← inferType x) then return none
    let some (_, l, r) := body.eq? | return none
    let h := mkAppN (mkConst thm us) xs
    for (side, other, flip) in [(l, r, false), (r, l, true)] do
      let side := side.cleanupAnnotations
      let .const f _ := side.getAppFn | continue
      unless rewritable f && side.getAppArgs.all simpleArg && listOnly other do continue
      let stmt ← mkEq side other
      let prf ← if flip then mkEqSymm h else pure h
      unless ← isDefEq (← inferType prf) stmt do continue
      return some (← mkForallFVars xs stmt, ← mkLambdaFVars xs prf)
    return none

/-- Add a `kernel_fast` equation for every qualifying list-model lemma (see the module docs). -/
elab "derive_kernel_fast" : command => do
  let env ← getEnv
  let mut added : Nat := 0
  for (n, ci) in env.constants.toList do
    -- In a `module`, imported theorems are visible only as their statements (`axiomInfo`).
    -- Either way only the statement is used; the derived proof refers to the lemma by name.
    let info ← match ci with
      | .thmInfo v => pure v.toConstantVal
      | .axiomInfo v => if v.isUnsafe then continue else pure v.toConstantVal
      | _ => continue
    unless (`Array).isPrefixOf n || (`String).isPrefixOf n || (`List).isPrefixOf n do continue
    if n.isInternalDetail then continue
    let derived ← liftTermElabM (try derive? n info catch _ => pure none)
    let derived ← match derived with
      | some d => pure (some d)
      | none => liftTermElabM (try deriveQuery? n info catch _ => pure none)
    let some (ty, prf) := derived | continue
    let name := `KernelFast.Derived ++ n
    liftCoreM <| addDecl <| .thmDecl
      { name, levelParams := info.levelParams, type := ← liftTermElabM (instantiateMVars ty),
        value := ← liftTermElabM (instantiateMVars prf) }
    liftTermElabM <| Term.applyAttributes name #[{ name := `kernel_fast }]
    added := added + 1
  logInfo m!"derive_kernel_fast: {added} equations"

end KernelFast

end
