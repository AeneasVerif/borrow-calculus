module

public import Lean
public import BorrowCheck.Tactics.LCv

public meta section

/-!
# Closing local-closedness goals (partition-local fix of `lcv_close`)

A copy of `BorrowCheck.Tactics.LCv` whose only change is that the validity facts are read
through `Value.AllValidLifetimes.toLCv` with its now explicit value argument (the upstream
tactic still calls it with the proof only, so it never uses validity facts; REQUEST filed in
`reports/par-D-journal.md`). The upstream syntax `lcv_close` is extended with a macro trying
this version first, so the auto-params `(hl : τ.LCv [] := by lcv_close)` of the upstream
lemmas are discharged from validity facts in the files importing this one. To be deleted once
the upstream tactic is fixed.

Original documentation:

`lcv_close` proves a goal `Value.LCv A τ`, `Values.LCv A τs` or `LftVar.Closed α`
from the local hypotheses about enclosing values. The hypotheses are unfolded
along the constructors of their values and split into their conjuncts; the goal
is unfolded the same way when no hypothesis matches it directly, and an element
`τs[i]` of a list is read from `Values.LCv A τs`. It is meant as the default
proof of a closedness argument threaded through a recursion over the
structure of the values (`(hl : a.LCv [] := by lcv_close)`).
-/

namespace BorrowCheck.LLBCA.TacticsD

open Lean Elab Meta Tactic

private def lcvHeads : List Name :=
  [`BorrowCheck.BC.Value.LCv, `BorrowCheck.BC.Values.LCv,
    `BorrowCheck.BC.Value.ClosedIn, `BorrowCheck.BC.Values.ClosedIn]

private def lcvLemmas : List Name :=
  [`BorrowCheck.BC.TypeDecl.fieldTypes_LCv, `BorrowCheck.BC.TypeDecl.fieldType_substDecl_lcv,
    `BorrowCheck.LLBCA.Value.toBC_LCv, `BorrowCheck.LLBCA.Value.BCWellFormed.toBC_LCv,
    `BorrowCheck.LLBCA.latestFuture_LCv,
    `BorrowCheck.LLBCA.lftVar_LC_bind, `BorrowCheck.LLBCA.lftVar_LC_ofOpt,
    `BorrowCheck.LLBCA.lftVar_LC_coe]

private def isLcvHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => lcvHeads.contains n
  | _ => false

/-- Validity and well-formedness facts, unfolded like the closedness facts;
    validity is read through `Value.AllValidLifetimes.toLCv`, well-formedness
    through its local-closure conjunct. -/
private def validHeads : List Name :=
  [`BorrowCheck.BC.Value.AllValidLifetimes, `BorrowCheck.LLBCA.Value.AllValidLifetimes,
    `BorrowCheck.BC.Value.WellFormed]

private def isValidHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => validHeads.contains n
  | _ => false


/-- Functions on values whose application to a constructor is unfolded by
    their equations: an instantiation `Value.substDecl T_d αs τs (C …)` and the
    BC view `LLBCA.Value.toBC (C …)` of an LLBCα value. -/
private def lcvUnfoldable : List (Name × Nat) :=
  [(`BorrowCheck.BC.Value.substDecl, 4), (`BorrowCheck.LLBCA.Value.toBC, 1)]

/-- Rewrite a closedness statement `P A x` whose value `x` is an application
    of an `lcvUnfoldable` function to a constructor into `P A x'`, `x'` the
    unfolded value. Returns the new statement and a proof of `old = new`. -/
private def lcvUnfoldArg (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  unless isLcvHead ty && ty.getAppNumArgs == 2 do return none
  let x := ty.appArg!
  let some (f, _) := lcvUnfoldable.find? (fun (f, n) => x.isAppOfArity f n) | return none
  unless (← isConstructorApp (← whnfR x.appArg!)) do return none
  let r ← Lean.Meta.unfold x f
  if r.expr == x then return none
  let ty' := mkApp ty.appFn! r.expr
  let pf ← mkCongrArg ty.appFn! (← r.getProof)
  return some (ty', pf)

/-- Split a proof of a closedness fact into its atomic conjuncts. -/
private partial def lcvAtoms (fuel : Nat) (e ty : Expr) (acc : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  if fuel == 0 then return acc.push (e, ty)
  let ty := (← instantiateMVars ty).cleanupAnnotations
  let acc := acc.push (e, ty)
  let acc ← if ty.isAppOf `BorrowCheck.BC.Value.AllValidLifetimes then
      match ← observing? (mkAppM `BorrowCheck.BC.Value.AllValidLifetimes.toLCv #[ty.appArg!, e]) with
      | some e' => lcvAtoms (fuel - 1) e' (← inferType e') acc
      | none => pure acc
    else pure acc
  let ty' ← if isLcvHead ty || isValidHead ty then whnf ty else pure ty
  if ty'.isAppOfArity ``And 2 then
    let acc ← lcvAtoms (fuel - 1) (← mkAppM ``And.left #[e]) ty'.appFn!.appArg! acc
    lcvAtoms (fuel - 1) (← mkAppM ``And.right #[e]) ty'.appArg! acc
  else if ty' != ty && (isLcvHead ty' || isValidHead ty') then
    lcvAtoms (fuel - 1) e ty' acc
  else if let some (ty'', pf) ← lcvUnfoldArg ty then
    lcvAtoms (fuel - 1) (← mkEqMP pf e) ty'' acc
  else
    return acc

private def isRelevant (ty : Expr) : Bool :=
  isLcvHead ty || isValidHead ty || ty.isAppOfArity ``And 2 ||
    ty.isAppOf `BorrowCheck.BC.LftVar.ClosedIn

/-- Prove `goal` from the atoms, unfolding the goal along constructors. -/
private partial def lcvProve (fuel : Nat) (atoms : Array (Expr × Expr)) (goal : Expr) :
    MetaM (Option Expr) := do
  let goal := (← instantiateMVars goal).cleanupAnnotations
  for (e, ty) in atoms do
    if ← withReducible (isDefEq ty goal) then return some e
  -- `LftVar.Closed α` is `LftVar.ClosedIn [] α`
  if goal.isAppOfArity `BorrowCheck.BC.LftVar.Closed 1 && fuel > 0 then
    let nil := mkApp (mkConst ``List.nil [Lean.Level.zero]) (mkConst ``Nat)
    let g' := mkAppN (mkConst `BorrowCheck.BC.LftVar.ClosedIn) #[nil, goal.appArg!]
    if let some p ← lcvProve (fuel - 1) atoms g' then return some p
  -- lifetimes may be written through coercions that only unfold by reduction
  if goal.isAppOf `BorrowCheck.BC.LftVar.ClosedIn then
    for (e, ty) in atoms do
      if ty.isAppOf `BorrowCheck.BC.LftVar.ClosedIn then
        if ← withDefault (isDefEq ty goal) then return some e
  if fuel == 0 then return none
  -- an element of a list: `Value.LCv A τs[i]` from `Values.LCv A τs`
  for (vName, vsName, iffName) in
      [(`BorrowCheck.BC.Value.LCv, `BorrowCheck.BC.Values.LCv, `BorrowCheck.BC.Values.LCv_iff),
       (`BorrowCheck.BC.Value.ClosedIn, `BorrowCheck.BC.Values.ClosedIn, `BorrowCheck.BC.Values.LC_iff)] do
    if goal.isAppOfArity vName 2 then
      let x := goal.appArg!
      if x.isAppOfArity ``GetElem.getElem 8 then
        let xs := x.getArg! 5
        let hi := x.getArg! 7
        let A := goal.appFn!.appArg!
        for (e, ty) in atoms do
          if ty.isAppOfArity vsName 2 then
            if ← withReducible (isDefEq ty.appArg! xs) <&&>
                withReducible (isDefEq ty.appFn!.appArg! A) then
              let hiff ← mkAppOptM iffName #[A, xs]
              let hall ← mkAppM ``Iff.mp #[hiff, e]
              let hmem ← mkAppM ``List.getElem_mem #[hi]
              return some (← mkAppM' hall #[x, hmem])
  -- `Value.LCv A x` from `Value.ClosedIn A x`
  if goal.isAppOfArity `BorrowCheck.BC.Value.LCv 2 then
    let lcGoal := mkAppN (mkConst `BorrowCheck.BC.Value.ClosedIn) #[goal.appFn!.appArg!, goal.appArg!]
    if let some p ← lcvProve (fuel - 1) atoms lcGoal then
      return some (mkAppN (mkConst `BorrowCheck.BC.Value.ClosedIn.toLCv') #[goal.appArg!, goal.appFn!.appArg!, p])
  if let some (goal'', pf) ← lcvUnfoldArg goal then
    if let some p ← lcvProve (fuel - 1) atoms goal'' then
      return some (← mkEqMPR pf p)
  -- `Value.LCv A (f τs[i])` from `Values.LCv A (τs.map f)`
  for (vName, vsName, iffName) in
      [(`BorrowCheck.BC.Value.LCv, `BorrowCheck.BC.Values.LCv, `BorrowCheck.BC.Values.LCv_iff),
       (`BorrowCheck.BC.Value.ClosedIn, `BorrowCheck.BC.Values.ClosedIn, `BorrowCheck.BC.Values.LC_iff)] do
    if goal.isAppOfArity vName 2 then
      let x := goal.appArg!
      let A := goal.appFn!.appArg!
      if x.isApp then
        let y := x.appArg!
        if y.isAppOfArity ``GetElem.getElem 8 then
          let ys := y.getArg! 5
          let hi := y.getArg! 7
          for (e, ty) in atoms do
            if ty.isAppOfArity vsName 2 && ty.appArg!.isAppOfArity ``List.map 4 then
              let L := ty.appArg!
              let f := L.getArg! 2
              let zs := L.getArg! 3
              if ← withReducible (isDefEq zs ys) <&&> withReducible (isDefEq (mkApp f y) x)
                  <&&> withReducible (isDefEq ty.appFn!.appArg! A) then
                let hiff ← mkAppOptM iffName #[A, L]
                let hall ← mkAppM ``Iff.mp #[hiff, e]
                let hmem ← mkAppM ``List.getElem_mem #[hi]
                let memTy ← mkAppM ``Membership.mem #[L, x]
                let m ← mkFreshExprMVar memTy
                let gs ← m.mvarId!.apply (← mkConstWithFreshMVarLevels ``List.mem_map_of_mem)
                for g in gs do
                  if !(← g.isAssigned) then
                    if ← isDefEq (← g.getType) (← inferType hmem) then g.assign hmem
                return some (← mkAppM' hall #[x, ← instantiateMVars m])
  -- closedness lemmas, applied with the local context
  if goal.isAppOfArity `BorrowCheck.BC.Value.LCv 2 || goal.isAppOf `BorrowCheck.BC.LftVar.ClosedIn then
    for lem in lcvLemmas do
      if (← getEnv).contains lem then
        let m ← mkFreshExprMVar goal
        let r ← observing? do
          let gs ← m.mvarId!.apply (← mkConstWithFreshMVarLevels lem)
          for g in gs do
            unless ← g.isAssigned do
              let gty ← instantiateMVars (← g.getType)
              match ← lcvProve (fuel - 1) atoms gty with
              | some p => g.assign p
              | none => g.assumption
          instantiateMVars m
        if let some p := r then return some p
  if goal.isAppOf `BorrowCheck.BC.LftVar.ClosedIn || goal.isAppOf `BorrowCheck.BC.LftVar.Closed then
    if (← whnf goal).isConstOf ``True then return some (mkConst ``True.intro)
  if isLcvHead goal || goal.isAppOfArity ``And 2 then
    let goal' ← if isLcvHead goal then whnf goal else pure goal
    if goal'.isConstOf ``True then return some (mkConst ``True.intro)
    if goal'.isAppOfArity ``And 2 then
      let some p ← lcvProve (fuel - 1) atoms goal'.appFn!.appArg! | return none
      let some q ← lcvProve (fuel - 1) atoms goal'.appArg! | return none
      return some (← mkAppM ``And.intro #[p, q])
    if goal' != goal && isLcvHead goal' then
      return ← lcvProve (fuel - 1) atoms goal'
  return none

/-- Close a local-closedness goal from the local hypotheses; on failure,
    return the facts that were tried. -/
private def lcvCloseCore : TacticM (Option (Array Expr)) := withMainContext do
  let g ← getMainGoal
  let mut atoms : Array (Expr × Expr) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).cleanupAnnotations
    if isRelevant ty then
      let prev := atoms
      atoms ← try lcvAtoms 12 decl.toExpr ty atoms catch _ => pure prev
  match ← lcvProve 8 atoms (← g.getType) with
  | some p => g.assign p; replaceMainGoal []; return none
  | none => return some (atoms.map (·.2))

/-- Close a local-closedness goal, substituting the local equations if needed. -/
private def lcvClose : TacticM Unit := do
  let some tys ← lcvCloseCore | return
  let saved ← saveState
  try
    evalTactic (← `(tactic| subst_vars))
    if (← lcvCloseCore).isNone then return
  catch _ => pure ()
  saved.restore
  throwError "lcv_close_d: could not prove {← (← getMainGoal).getType}\nfacts: {tys}"

elab "lcv_close_d" : tactic => lcvClose

macro_rules | `(tactic| lcv_close) => `(tactic| lcv_close_d)

end BorrowCheck.LLBCA.TacticsD

end
