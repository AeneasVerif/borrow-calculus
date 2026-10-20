module

public import Lean
public meta import Lean.Meta.Tactic.Rename

public meta section

/-!
# Restricting an induction on the mixed judgements to the polarity `∘`

The mixed judgements (`SubtypeMixed`, `SharedSubtypeMixed`, `ForgettableMixed`, …) carry a
polarity index `ε`. Their structural rules pass `ε` unchanged, so a statement about the `∘`
instance is proved by the recursor with the motive `fun … ε … => ε = .circ → P …`.

`pn_circ_intros` starts such a case: it introduces the hypotheses of the case, substitutes
`ε := ∘` (or closes the case when the conclusion of the rule is at another polarity), removes
the premises `∘ = ∘`, and strips the `∘ = ∘ →` premise of the induction hypotheses. The
remaining hypotheses keep their relative order, so that the `rename_i` patterns of the case
are those of the judgement without polarity.

`pn_circ_absurd` closes the case of a rule that has no instance at `∘` (`-FnPtr-Pos`, whose
premise `ε ∈ {+, ±}` fails at `∘`, `-FnPtr-Link` and the negative leaves).
-/

namespace BorrowCheck.Tactics

open Lean Lean.Elab Lean.Meta Tactic

private def circName : Name := `BorrowCheck.LLBCA.Polarity.circ

private def isCirc (e : Expr) : Bool := e.isConstOf circName

/-- `e` is `∘ = ∘`. -/
private def isCircCircEq (e : Expr) : Bool :=
  match e.eq? with
  | some (_, a, b) => isCirc a && isCirc b
  | none => false

/-- Given `h : ty`, remove the first premise `∘ = ∘` of `ty` (under the leading binders),
    returning the new type and its proof. -/
private partial def stripCircPremise (h ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty := (← instantiateMVars ty).headBeta
  match ty with
  | .forallE n d b bi =>
    let d := (← instantiateMVars d).headBeta
    if isCircCircEq d then
      if b.hasLooseBVars then return none
      return some (b, mkApp h (← mkEqRefl (mkConst circName)))
    else
      withLocalDecl n bi d fun x => do
        match ← stripCircPremise (mkApp h x) (b.instantiate1 x) with
        | none => return none
        | some (ty', v') => return some (← mkForallFVars #[x] ty', ← mkLambdaFVars #[x] v')
  | _ => return none

/-- Remove the hypotheses `∘ = ∘` and the premises `∘ = ∘` of the other hypotheses. -/
private def cleanupCirc : TacticM Unit := do
  let mut g ← getMainGoal
  let mut i := 0
  repeat
    let decls := (← g.getDecl).lctx.decls.toArray.filterMap id
      |>.filter (fun d => !d.isImplementationDetail)
    if h : i < decls.size then
      let decl := decls[i]
      let ty ← g.withContext do return (← instantiateMVars decl.type).headBeta
      if isCircCircEq ty then
        g ← g.clear decl.fvarId
      else
        let r ← g.withContext (stripCircPremise (.fvar decl.fvarId) ty)
        match r with
        | some (ty', v') =>
          let res ← g.replace decl.fvarId v' (some ty')
          g := res.mvarId
        | none => pure ()
        i := i + 1
    else
      break
  replaceMainGoal [g]

/-- Introduce the hypotheses of a case of an induction with motive `ε = ∘ → …` and
    specialize it to `ε := ∘`. Returns `true` if the case is still open. -/
def circIntros : TacticM Bool := do
  evalTactic (← `(tactic| intros))
  withMainContext do
    let lctx ← getLCtx
    -- the last hypothesis `_ = ∘` is the premise of the motive
    let mut hε? : Option LocalDecl := none
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).headBeta
      if let some (_, _, b) := ty.eq? then
        if isCirc b then hε? := some decl
    -- a motive without the premise `ε = ∘` (e.g. `True`): plain `intros`
    let some hε := hε? | return true
    let ty := (← instantiateMVars hε.type).headBeta
    let some (_, a, _) := ty.eq? | throwError "pn_circ_intros: unexpected hypothesis"
    match a with
    | .fvar ε =>
      -- revert everything after `ε` except `hε`, substitute, and reintroduce
      let some εDecl := lctx.find? ε | throwError "pn_circ_intros: unknown polarity"
      let mut after : Array FVarId := #[]
      for decl in lctx do
        if decl.isImplementationDetail then continue
        if decl.index > εDecl.index && decl.fvarId != hε.fvarId then
          after := after.push decl.fvarId
      let g ← getMainGoal
      let (_, g) ← g.revert after (preserveOrder := true)
      let g ← subst g hε.fvarId
      replaceMainGoal [g]
      evalTactic (← `(tactic| intros))
      cleanupCirc
      return true
    | _ =>
      let g ← getMainGoal
      g.withContext do
        let some gs ← observing? (g.cases hε.fvarId) |
          throwError "pn_circ_intros: cannot refute the polarity premise"
        unless gs.isEmpty do throwError "pn_circ_intros: polarity premise not refuted"
      replaceMainGoal []
      return false

elab "pn_circ_intros" : tactic => discard circIntros

elab "pn_circ_absurd" : tactic => do
  if ← circIntros then
    withMainContext do
      if (← whnfR (← getMainTarget)).isConstOf ``True then
        evalTactic (← `(tactic| trivial))
        return
      let lctx ← getLCtx
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).headBeta
        if ty.isAppOf ``Membership.mem then
          let (_, g) ← (← getMainGoal).revert #[decl.fvarId]
          replaceMainGoal [g]
          evalTactic (← `(tactic| (intro hpn; simp at hpn)))
          return
      throwError "pn_circ_absurd: no polarity membership premise"

/-! ### Polarity relations

`pn_pol_intros` starts a case of an induction on the mixed judgements whose motive begins with
`∀ {ε'}, R ε ε' → …` for a relation `R` between polarities (the head of `R` is a constant whose
two last arguments are polarities). It introduces the hypotheses of the case, names the source
polarity `pε`, the target polarity `pε'` and the relation hypothesis `hpε`, and specializes every
induction hypothesis whose premise is the same relation at the same source polarity (the
structural rules, which pass the polarity unchanged) to `pε'` and `hpε`. The inaccessible
hypotheses keep their relative order, so that the `rename_i` patterns of the case are those of
`pn_circ_intros`.
-/

private def polarityName : Name := `BorrowCheck.LLBCA.Polarity

/-- `ty` is `R … ε ε'` for a constant `R` whose two last arguments are polarities. -/
private def polRel? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← whnfR (← instantiateMVars ty)
  let args := ty.getAppArgs
  unless ty.getAppFn.isConst && args.size ≥ 2 do return none
  let a := args[args.size - 2]!
  let b := args[args.size - 1]!
  let ta ← whnfR (← inferType a)
  let tb ← whnfR (← inferType b)
  if ta.isConstOf polarityName && tb.isConstOf polarityName then return some (a, b)
  return none

/-- `ty` is an induction hypothesis `∀ {ε'}, R … ε ε' → …`. -/
private def isPolIH (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  let .forallE _ d _ _ := ty | return false
  unless (← whnfR d).isConstOf polarityName do return false
  forallBoundedTelescope ty (some 2) fun xs _ => do
    if xs.size < 2 then return false
    return (← polRel? (← inferType xs[1]!)).isSome

private def userDecls (g : MVarId) : MetaM (Array LocalDecl) := do
  return (← g.getDecl).lctx.decls.toArray.filterMap id |>.filter (fun d => !d.isImplementationDetail)

def polIntros : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  let mut g ← getMainGoal
  -- the relation hypothesis `R ε ε'` of the motive (the last one) and the target polarity `ε'`
  let decls ← userDecls g
  let mut hεIdx? : Option Nat := none
  for h : k in [:decls.size] do
    if (← g.withContext (polRel? decls[k].type)).isSome then hεIdx? := some k
  let some hεIdx := hεIdx? | throwError "pn_pol_intros: no polarity relation hypothesis"
  let hεFv := decls[hεIdx]!.fvarId
  let some (ε, ε') ← g.withContext (polRel? decls[hεIdx]!.type) | throwError "pn_pol_intros"
  let .fvar ε'Fv := ε' | throwError "pn_pol_intros: the target polarity is not a variable"
  -- move `ε'` and `R ε ε'` before the first induction hypothesis
  let mut firstIH? : Option Nat := none
  for h : k in [:decls.size] do
    if firstIH?.isNone && (← g.withContext (isPolIH decls[k].type)) then firstIH? := some k
  if let some k₀ := firstIH? then
    if k₀ < hεIdx then
      let toRevert := (decls.extract k₀ decls.size).map (·.fvarId)
      let (_, g₁) ← g.revert toRevert (preserveOrder := true)
      let some a := toRevert.findIdx? (· == ε'Fv) | throwError "pn_pol_intros: reorder"
      let some b := toRevert.findIdx? (· == hεFv) | throwError "pn_pol_intros: reorder"
      let perm := #[a, b] ++ ((List.range toRevert.size).filter (fun k => k != a && k != b)).toArray
      let g₂ ← g₁.withContext do
        let ty ← instantiateMVars (← g₁.getType)
        let newTy ← forallBoundedTelescope ty (some toRevert.size) fun xs body =>
          mkForallFVars (perm.map (xs[·]!)) body
        let m ← mkFreshExprSyntheticOpaqueMVar newTy (← g₁.getTag)
        let val ← forallBoundedTelescope ty (some toRevert.size) fun xs _ =>
          mkLambdaFVars xs (mkAppN m (perm.map (xs[·]!)))
        g₁.assign val
        return m.mvarId!
      let (_, g₃) ← g₂.introNP toRevert.size
      g := g₃
  -- specialize the induction hypotheses at the same source polarity
  let decls ← userDecls g
  let mut hε? : Option LocalDecl := none
  for d in decls do
    if (← g.withContext (polRel? d.type)).isSome then hε? := some d
  let some hε := hε? | throwError "pn_pol_intros: lost the relation hypothesis"
  let some (ε, ε') ← g.withContext (polRel? hε.type) | throwError "pn_pol_intros"
  let mut i := 0
  repeat
    let decls ← userDecls g
    if h : i < decls.size then
      let decl := decls[i]
      i := i + 1
      if decl.fvarId == hε.fvarId then continue
      let r ← g.withContext do
        let ty ← instantiateMVars decl.type
        let .forallE _ d b _ := ty | return none
        unless (← isDefEq d (← inferType ε')) do return none
        let .forallE _ d2 b2 _ := b.instantiate1 ε' | return none
        unless (← isDefEq d2 hε.type) do return none
        return some (mkApp2 (.fvar decl.fvarId) ε' (.fvar hε.fvarId), b2)
      if let some (v, ty') := r then
        g := (← g.replace decl.fvarId v (some ty')).mvarId
    else
      break
  let names : List (Expr × Name) := [(ε, `pε), (ε', `pε'), (.fvar hε.fvarId, `hpε)]
  for (e, n) in names do
    if let .fvar f := e then
      g ← g.rename f n
  replaceMainGoal [g]

elab "pn_pol_intros" : tactic => polIntros

end BorrowCheck.Tactics
