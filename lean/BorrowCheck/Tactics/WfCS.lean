module

public import Lean

public meta section

/-!
# Closing `callable`-well-formedness goals

`cs_close` proves a goal `Value.WellFormedCS D Δ x` from the local hypotheses about
enclosing values: `WellFormedCS` and `WellFormed` facts are unfolded along the
constructors of their values (`Value.WellFormedCS.<ctor>_iff`) and split into their
conjuncts. A goal whose value is a constructor is unfolded the same way, and an
element `τs[i]` (or a member `x ∈ τs`) of a list is read from a fact
`∀ τ ∈ τs, …`. It is meant as the default proof of the `callable` part of the
well-formedness of a cut source threaded through a recursion over the structure of
the values (`(hcs : a.WellFormedCS D Δ := by cs_close)`).
-/

namespace BorrowCheck.Tactics

open Lean Elab Meta Tactic

private def csHead : Name := `BorrowCheck.BC.Value.WellFormedCS
private def wfHead : Name := `BorrowCheck.BC.Value.WellFormed

/-- The unfolding lemma of `WellFormedCS` at a value whose head is the constructor `c`. -/
private def csIffOf (c : Name) : Option Name :=
  match c with
  | .str `BorrowCheck.BC.Value s =>
      if ["tuple", "mutBorrow", "shrBorrow", "mutLoan", "shrLoan", "box", "resBorrow",
          "resLoan", "bot", "lit", "var", "symbolic", "ifThenElse", "cons", "adt"].contains s
      then some (.str `BorrowCheck.BC.Value.WellFormedCS (s ++ "_iff"))
      else none
  | _ => none

/-- The unfolding lemma `x.WellFormedCS D Δ ↔ rhs`, instantiated at `ty`, if `x` is a
    constructor application. -/
private def csUnfold (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  unless ty.isAppOfArity csHead 3 do return none
  let x ← whnfR ty.appArg!
  let some c := x.getAppFn.constName? | return none
  let some lem := csIffOf c | return none
  unless (← getEnv).contains lem do return none
  let k ← mkConstWithFreshMVarLevels lem
  let (ms, _, kty) ← forallMetaTelescopeReducing (← inferType k)
  unless kty.isAppOfArity ``Iff 2 do return none
  unless ← isDefEq kty.appFn!.appArg! ty do return none
  let pf ← instantiateMVars (mkAppN k ms)
  let rhs ← instantiateMVars kty.appArg!
  return some (pf, rhs)

/-- Split a fact into its atomic conjuncts, unfolding `WellFormedCS` along the
    constructors and reading the `callable` part of `WellFormed`. -/
private partial def csAtoms (fuel : Nat) (e ty : Expr) (acc : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  let acc := acc.push (e, ty)
  if fuel == 0 then return acc
  if ty.isAppOfArity wfHead 3 then
    match ← observing? (mkAppM `BorrowCheck.BC.Value.WellFormed.toCS #[e]) with
    | some e' => return ← csAtoms (fuel - 1) e' (← inferType e') acc
    | none => return acc
  if ty.isAppOfArity ``And 2 then
    let acc ← csAtoms (fuel - 1) (← mkAppM ``And.left #[e]) ty.appFn!.appArg! acc
    return ← csAtoms (fuel - 1) (← mkAppM ``And.right #[e]) ty.appArg! acc
  if let some (pf, rhs) ← csUnfold ty then
    return ← csAtoms (fuel - 1) (← mkAppM ``Iff.mp #[pf, e]) rhs acc
  return acc

/-- Whether a fact may carry `callable`-well-formedness: a `WellFormedCS` or `WellFormed`
    fact, a conjunction, or a universally quantified fact concluding one of them. -/
private partial def isRelevant (ty : Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  ty.isAppOf csHead || ty.isAppOf wfHead ||
    (ty.isAppOfArity ``And 2 && (isRelevant ty.appFn!.appArg! || isRelevant ty.appArg!)) ||
    (ty.isForall && isRelevant ty.getForallBody)

/-- Membership proofs `x ∈ xs` available for the value `x`. -/
private def memProofs (x : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let x' := x
  if x'.isAppOfArity ``GetElem.getElem 8 then
    if let some p ← observing? (mkAppM ``List.getElem_mem #[x'.getArg! 7]) then
      out := out.push p
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    if ty.isAppOfArity ``Membership.mem 5 then
      if ← withReducible (isDefEq ty.appArg! x) then out := out.push d.toExpr
  return out

/-- Lemmas proving a `WellFormedCS` goal from `WellFormedCS` premises (applied when no
    atom matches, their premises proved recursively). -/
private def csLemmas : List Name :=
  [`BorrowCheck.LLBCA.latestFuture_wellFormedCS]

/-- A proof of `goal` among the conjuncts of the fact `p`. -/
private def csFromFact (p : Expr) (goal : Expr) : MetaM (Option Expr) := do
  let pty ← instantiateMVars (← inferType p)
  for (e, ty) in ← csAtoms 4 p pty #[] do
    if ← withReducible (isDefEq ty goal) then return some e
  return none

/-- Prove `goal` from the atoms. -/
private partial def csProve (fuel : Nat) (atoms : Array (Expr × Expr)) (goal : Expr) :
    MetaM (Option Expr) := do
  let goal := (← instantiateMVars goal).cleanupAnnotations
  for (e, ty) in atoms do
    if ← withReducible (isDefEq ty goal) then return some e
  if fuel == 0 then return none
  if goal.isConstOf ``True then return some (mkConst ``True.intro)
  if goal.isAppOfArity ``And 2 then
    let some p ← csProve (fuel - 1) atoms goal.appFn!.appArg! | return none
    let some q ← csProve (fuel - 1) atoms goal.appArg! | return none
    return some (← mkAppM ``And.intro #[p, q])
  if goal.isAppOfArity csHead 3 then
    let x := goal.appArg!
    -- an element of a list, from a fact about all its elements by index
    if x.isAppOfArity ``GetElem.getElem 8 then
      for (e, ty) in atoms do
        unless ty.isForall && isRelevant ty do continue
        let r ← observing? do
          let p ← mkAppM' e #[x.getArg! 6, x.getArg! 7]
          let some q ← csFromFact p goal | throwError "cs_close: no match"
          return q
        if let some p := r then return some p
    -- a member of a list, from a fact about all its members
    for hm in ← memProofs x do
      for (e, ty) in atoms do
        unless ty.isForall && isRelevant ty do continue
        let r ← observing? do
          let p ← mkAppM' e #[x, hm]
          let some q ← csFromFact p goal | throwError "cs_close: no match"
          return q
        if let some p := r then return some p
    -- a constructor: unfold the goal
    if let some (pf, rhs) ← csUnfold goal then
      if let some p ← csProve (fuel - 1) atoms rhs then
        return some (← mkAppM ``Iff.mpr #[pf, p])
    -- a lemma whose premises are proved recursively
    for lem in csLemmas do
      unless (← getEnv).contains lem do continue
      let m ← mkFreshExprMVar goal
      let r ← observing? do
        let gs ← m.mvarId!.apply (← mkConstWithFreshMVarLevels lem)
        for g in gs do
          unless ← g.isAssigned do
            let gty ← instantiateMVars (← g.getType)
            match ← csProve (fuel - 1) atoms gty with
            | some p => g.assign p
            | none => throwError "cs_close: premise"
        instantiateMVars m
      if let some p := r then return some p
  -- a universally quantified goal over list members
  if goal.isForall then
    let r ← observing? do
      forallTelescopeReducing goal fun xs body => do
        let mut atoms' := atoms
        for x in xs do
          atoms' ← csAtoms 4 x (← inferType x) atoms'
        let some p ← csProve (fuel - 1) atoms' body | throwError "cs_close: body"
        mkLambdaFVars xs p
    if let some p := r then return some p
  return none

/-- Close a `Value.WellFormedCS` goal from the local hypotheses. -/
def csClose : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let goal ← instantiateMVars (← g.getType)
  let mut atoms : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    if isRelevant ty then
      atoms ← csAtoms 8 d.toExpr ty atoms
  match ← csProve 8 atoms goal with
  | some p => g.assign p; replaceMainGoal []
  | none => throwError "cs_close: could not prove {goal}"

elab "cs_close" : tactic => csClose

/-- `cs_close` as the tactic of an `autoParam` (`autoParam P csCloseAuto`), for statements
    inside a `mutual` block, where the binder form `(h : P := by cs_close)` is unavailable. -/
def csCloseAuto : Syntax := Unhygienic.run `(Lean.Parser.Tactic.tacticSeq| cs_close)

end BorrowCheck.Tactics
