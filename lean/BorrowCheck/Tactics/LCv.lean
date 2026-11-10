module

public import Lean

public meta section

/-!
# Closing local-closedness goals

`lcv_close` proves a goal `Ty.LCv A τ`, `Tys.LCv A τs`, `Ty.ClosedIn A τ`,
`Ty.Closed τ` or `LftVar.Closed α` from the local hypotheses about enclosing values
(closedness, validity, and BC well-formedness, which implies closedness). The hypotheses are unfolded
along the constructors of their values and split into their conjuncts; the goal
is unfolded the same way when no hypothesis matches it directly, and an element
`τs[i]` of a list is read from `Tys.LCv A τs`. It is meant as the default
proof of a closedness argument threaded through a recursion over the
structure of the values (`(hl : a.LCv [] := by lcv_close)`).
-/

namespace BorrowCheck.Tactics

open Lean Elab Meta Tactic

private def lcvHeads : List Name :=
  [`BorrowCheck.BC.Ty.LCv, `BorrowCheck.BC.Tys.LCv,
    `BorrowCheck.BC.Ty.ClosedIn, `BorrowCheck.BC.Tys.ClosedIn,
    `BorrowCheck.BC.Ty.Closed]

private def lcvLemmas : List Name :=
  [`BorrowCheck.BC.TypeDecl.fieldTypes_LCv, `BorrowCheck.BC.TypeDecl.fieldType_substDecl_lcv,
    `BorrowCheck.LLBCA.Value.toBC_LCv, `BorrowCheck.LLBCA.Value.BCWellFormed.toBC_LCv,
    `BorrowCheck.LLBCA.latestFuture_LCv,
    `BorrowCheck.LLBCA.lftVar_LC_bind, `BorrowCheck.LLBCA.lftVar_LC_ofOpt,
    `BorrowCheck.LLBCA.lftVar_LC_coe]

/-- Proof bundles (structures) whose projections carry well-formedness or
    closedness facts, with the projections (or lemmas) extracting them. -/
private def lcvBundles : List (Name × List Name) :=
  [(`BorrowCheck.BC.WfDeclTy, [`BorrowCheck.BC.WfDeclTy.wf]),
    (`BorrowCheck.BC.WfDeclTyG, [`BorrowCheck.BC.WfDeclTyG.ty]),
    (`BorrowCheck.BC.WfDeclTyS, [`BorrowCheck.BC.WfDeclTyS.ty]),
    (`BorrowCheck.BC.SubstHdrTF, [`BorrowCheck.BC.SubstHdrTF.shared]),
    (`BorrowCheck.BC.SubstHdrT, [`BorrowCheck.BC.SubstHdrT.shared]),
    (`BorrowCheck.BC.SubstHdr, [`BorrowCheck.BC.SubstHdr.wf]),
    (`BorrowCheck.BC.SubstHdrD, [`BorrowCheck.BC.SubstHdrD.wf]),
    (`BorrowCheck.BC.SubstWfOkC, [`BorrowCheck.BC.SubstWfOkC.toSubstWfOk]),
    (`BorrowCheck.BC.SubstWfOk,
      [`BorrowCheck.BC.SubstWfOk.closedArgs, `BorrowCheck.BC.SubstWfOk.closedArgs']),
    (`BorrowCheck.BC.Ty.WellFormedV, [`BorrowCheck.BC.Ty.WellFormedV.closed]),
    (`BorrowCheck.LLBCA.Value.WellFormed, [`BorrowCheck.LLBCA.Value.WellFormed.toBC_closed]),
    (`BorrowCheck.LLBCA.Value.BCWellFormed, [`BorrowCheck.LLBCA.Value.BCWellFormed.toBC_closed]),
    (`BorrowCheck.LLBCA.Values.WellFormed, [`BorrowCheck.LLBCA.Values.WellFormed.toBC_closed]),
    (`BorrowCheck.LLBCA.Values.BCWellFormed, [`BorrowCheck.LLBCA.Values.BCWellFormed.toBC_closed]),
    (`BorrowCheck.LLBCA.Values.WeakWellFormed,
      [`BorrowCheck.LLBCA.Values.WeakWellFormed.toBC_closed]),
    (`BorrowCheck.LLBCA.Value.WeakWellFormed,
      [`BorrowCheck.LLBCA.Value.WeakWellFormed.toBC_closed])]

/-- Relations between closed values only, with their `closed_iff` lemma
    (`(hD : D.WellFormed) → R … a b → (a.Closed ↔ b.Closed)`). -/
private def lcvRelations : List (Name × Name) :=
  [(`BorrowCheck.BC.Subtype, `BorrowCheck.BC.Subtype.closed_iff),
    (`BorrowCheck.BC.SharedSubtype, `BorrowCheck.BC.SharedSubtype.closed_iff),
    (`BorrowCheck.BC.Compat, `BorrowCheck.BC.Compat.closed_iff),
    (`BorrowCheck.BC.SubtypeTF, `BorrowCheck.BC.SubtypeTF.closed_iff),
    (`BorrowCheck.BC.Ty.LayoutEquivalent, `BorrowCheck.BC.Ty.LayoutEquivalent.closed_iff),
    (`BorrowCheck.BC.SubtypeDTF, `BorrowCheck.BC.SubtypeDTF.closed_iff),
    (`BorrowCheck.BC.SharedDTF, `BorrowCheck.BC.SharedDTF.closed_iff)]

/-- Lemmas proving a `Ty.ClosedIn`/`Ty.Closed` goal from the local context. -/
private def lcvClosedLemmas : List Name :=
  [`BorrowCheck.BC.TypeDecl.fieldTypes_getElem_closed, `BorrowCheck.BC.Ty.ClosedIn.substSymbolicIds,
    `BorrowCheck.BC.Ty.Closed.substDecl_ofOpt, `BorrowCheck.BC.Ty.ClosedIn.expandFn,
    `BorrowCheck.BC.Tys.ClosedIn.map_substSymbolicIds, `BorrowCheck.LLBCA.latestFuture_closedIn]

private def isLcvHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => lcvHeads.contains n
  | _ => false

/-- Validity and well-formedness facts, unfolded like the closedness facts;
    validity is read through `Ty.ValidLifetimes.toLCv`, well-formedness
    through its local-closure conjunct. -/
private def validHeads : List Name :=
  [`BorrowCheck.BC.Ty.ValidLifetimes, `BorrowCheck.LLBCA.Value.AllValidLifetimes,
    `BorrowCheck.BC.Ty.WellFormed, `BorrowCheck.BC.Ty.WellFormedV,
    `BorrowCheck.LLBCA.Value.WellFormed, `BorrowCheck.LLBCA.Value.BCWellFormed,
    `BorrowCheck.LLBCA.Value.WeakWellFormed]

private def isValidHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => validHeads.contains n
  | _ => false


/-- Functions on values whose application to a constructor is unfolded by
    their equations: an instantiation `Ty.substDecl T_d αs τs (C …)` and the
    BC view `LLBCA.Value.toBC (C …)` of an LLBCα value. -/
private def lcvUnfoldable : List (Name × Nat) :=
  [(`BorrowCheck.BC.Ty.substDecl, 4), (`BorrowCheck.LLBCA.Value.toBC, 1)]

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
  let acc ← if ty.isAppOf `BorrowCheck.BC.Ty.ValidLifetimes then
      match ← observing? (mkAppM `BorrowCheck.BC.Ty.ValidLifetimes.toLCv #[e]) with
      | some e' => lcvAtoms (fuel - 1) e' (← inferType e') acc
      | none => pure acc
    else pure acc
  -- proof bundles carrying well-formedness / closedness facts
  let mut accB := acc
  for (st, projs) in lcvBundles do
    if ty.isAppOf st then
      for pr in projs do
        if (← getEnv).contains pr then
          match ← observing? (mkAppM pr #[e]) with
          | some e' => accB ← lcvAtoms (fuel - 1) e' (← inferType e') accB
          | none => pure ()
  let acc := accB
  -- a well-formed BC value is closed
  let acc ← if ty.isAppOfArity `BorrowCheck.BC.Ty.WellFormed 3 then
      match ← observing? (mkAppM `BorrowCheck.BC.Ty.WellFormed.closed #[ty.appArg!, e]) with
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
  isLcvHead ty || isValidHead ty || lcvBundles.any (fun (st, _) => ty.isAppOf st) ||
    lcvRelations.any (fun (r, _) => ty.isAppOf r) ||
    ty.isAppOf `BorrowCheck.BC.DeclCtx.WellFormed || ty.isAppOfArity ``And 2 || ty.isForall ||
    ty.isAppOfArity `BorrowCheck.BC.Ty.WellFormedL 3 ||
    ty.isAppOf `BorrowCheck.BC.LftVar.ClosedIn

/-- Prove `goal` from the atoms, unfolding the goal along constructors. -/
private partial def lcvProve (fuel : Nat) (atoms : Array (Expr × Expr)) (goal : Expr) :
    MetaM (Option Expr) := do
  let goal := (← instantiateMVars goal).cleanupAnnotations
  for (e, ty) in atoms do
    if ← withReducible (isDefEq ty goal) then return some e
  -- lifetimes may be written through coercions that only unfold by reduction
  if goal.isAppOf `BorrowCheck.BC.LftVar.ClosedIn then
    for (e, ty) in atoms do
      if ty.isAppOf `BorrowCheck.BC.LftVar.ClosedIn then
        if ← withDefault (isDefEq ty goal) then return some e
  if fuel == 0 then return none
  -- an element of a list: `Ty.LCv A τs[i]` from `Tys.LCv A τs`
  for (vName, vsName, iffName) in
      [(`BorrowCheck.BC.Ty.LCv, `BorrowCheck.BC.Tys.LCv, `BorrowCheck.BC.Tys.LCv_iff),
       (`BorrowCheck.BC.Ty.ClosedIn, `BorrowCheck.BC.Tys.ClosedIn, `BorrowCheck.BC.Tys.LC_iff)] do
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
        if vsName == `BorrowCheck.BC.Tys.ClosedIn then
          let lgoal := mkAppN (mkConst vsName) #[A, xs]
          if let some e ← lcvProve (fuel - 1) atoms lgoal then
            let r ← observing? do
              let hiff ← mkAppOptM iffName #[A, xs]
              let hall ← mkAppM ``Iff.mp #[hiff, e]
              let hmem ← mkAppM ``List.getElem_mem #[hi]
              mkAppM' hall #[x, hmem]
            if let some p := r then return some p
  -- `Tys.LCv A xs` from `Tys.ClosedIn A xs`
  if goal.isAppOfArity `BorrowCheck.BC.Tys.LCv 2 then
    let lcGoal := mkAppN (mkConst `BorrowCheck.BC.Tys.ClosedIn) #[goal.appFn!.appArg!, goal.appArg!]
    for (e, ty) in atoms do
      if ← withReducible (isDefEq ty lcGoal) then
        try return some (← mkAppM `BorrowCheck.BC.Tys.ClosedIn.toLCvIn #[e])
        catch _ => pure ()
  -- `Ty.LCv A x` from `Ty.ClosedIn A x`
  if goal.isAppOfArity `BorrowCheck.BC.Ty.LCv 2 then
    let lcGoal := mkAppN (mkConst `BorrowCheck.BC.Ty.ClosedIn) #[goal.appFn!.appArg!, goal.appArg!]
    if let some p ← lcvProve (fuel - 1) atoms lcGoal then
      return some (mkAppN (mkConst `BorrowCheck.BC.Ty.ClosedIn.toLCv') #[goal.appArg!, goal.appFn!.appArg!, p])
  if let some (goal'', pf) ← lcvUnfoldArg goal then
    if let some p ← lcvProve (fuel - 1) atoms goal'' then
      return some (← mkEqMPR pf p)
  -- `Ty.LCv A (f τs[i])` from `Tys.LCv A (τs.map f)`
  for (vName, vsName, iffName) in
      [(`BorrowCheck.BC.Ty.LCv, `BorrowCheck.BC.Tys.LCv, `BorrowCheck.BC.Tys.LCv_iff),
       (`BorrowCheck.BC.Ty.ClosedIn, `BorrowCheck.BC.Tys.ClosedIn, `BorrowCheck.BC.Tys.LC_iff)] do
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
  if goal.isAppOfArity `BorrowCheck.BC.Ty.LCv 2 || goal.isAppOf `BorrowCheck.BC.LftVar.ClosedIn then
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
  if goal.isAppOfArity `BorrowCheck.BC.Tys.ClosedIn 2 then
    for lem in lcvClosedLemmas do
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
  if goal.isAppOfArity `BorrowCheck.BC.Ty.ClosedIn 2 ||
      goal.isAppOfArity `BorrowCheck.BC.Ty.Closed 1 then
    for lem in lcvClosedLemmas do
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
  if goal.isAppOf `BorrowCheck.BC.LftVar.ClosedIn then
    if (← whnf goal).isConstOf ``True then return some (mkConst ``True.intro)
  -- closedness transported along a relation that relates closed values only
  let isClosedGoal ← do
    if goal.isAppOfArity `BorrowCheck.BC.Ty.Closed 1 then pure true
    else if goal.isAppOfArity `BorrowCheck.BC.Ty.ClosedIn 2 then
      pure ((← whnfR goal.appFn!.appArg!).isAppOfArity ``List.nil 1)
    else pure false
  if fuel ≥ 4 && isClosedGoal then
    let x := goal.appArg!
    let hDs := atoms.filter fun (_, ty) => ty.isAppOf `BorrowCheck.BC.DeclCtx.WellFormed
    for (e, ty) in atoms do
      let some (_, iffName) := lcvRelations.find? (fun (r, _) => ty.isAppOf r) | continue
      let a := ty.appFn!.appArg!
      let b := ty.appArg!
      for (other, fwd) in [(b, false), (a, true)] do
        let endp := if fwd then b else a
        unless ← withReducible (isDefEq endp x) do continue
        let otherGoal := mkApp (mkConst `BorrowCheck.BC.Ty.Closed) other
        let some p ← lcvProve (fuel - 3) atoms otherGoal | continue
        for (hD, _) in hDs do
          let r ← observing? do
            let hiff ← mkAppM iffName #[hD, e]
            let q ← if fwd then mkAppM ``Iff.mp #[hiff, p] else mkAppM ``Iff.mpr #[hiff, p]
            unless ← isDefEq (← inferType q) goal do throwError "lcv: no match"
            instantiateMVars q
          if let some q := r then return some q
  if isLcvHead goal || goal.isAppOfArity ``And 2 then
    let goal' ← if isLcvHead goal then whnf goal else pure goal
    if goal'.isConstOf ``True then return some (mkConst ``True.intro)
    if goal'.isAppOfArity ``And 2 then
      let some p ← lcvProve (fuel - 1) atoms goal'.appFn!.appArg! | return none
      let some q ← lcvProve (fuel - 1) atoms goal'.appArg! | return none
      return some (← mkAppM ``And.intro #[p, q])
    if goal' != goal && isLcvHead goal' then
      if let some p ← lcvProve (fuel - 1) atoms goal' then return some p
  return none

/-- Membership facts available for instantiating `∀ x ∈ xs, Q x` hypotheses:
    the local hypotheses `a ∈ xs` and the elements `xs[i]` occurring in `goal`. -/
private def lcvMembers (goal : Expr) : MetaM (Array (Expr × Expr × Expr)) := do
  let mut mems : Array (Expr × Expr × Expr) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).cleanupAnnotations
    if ty.isAppOfArity ``Membership.mem 5 then
      mems := mems.push (decl.toExpr, ty.getArg! 4, ty.getArg! 3)
  let getsRef ← IO.mkRef (#[] : Array Expr)
  forEachExpr goal fun e => do
    if e.isAppOfArity ``GetElem.getElem 8 then getsRef.modify (·.push e)
  for e in ← getsRef.get do
    if let some pm ← observing? (mkAppM ``List.getElem_mem #[e.getArg! 7]) then
      mems := mems.push (pm, e, e.getArg! 5)
  return mems

/-- Instantiate the hypotheses `∀ x ∈ xs, Q x` at the available membership facts,
    and derive `Tys.ClosedIn [] xs` from those whose `Q x` gives closedness. -/
private def lcvMemAtoms (atoms : Array (Expr × Expr)) (goal : Expr) :
    MetaM (Array (Expr × Expr)) := do
  let mems ← lcvMembers goal
  let mut out := atoms
  let mut cands : Array (Expr × Expr) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).cleanupAnnotations
    if ty.isForall then cands := cands.push (decl.toExpr, ty)
  for (e, ty) in atoms do
    if ty.isForall && !e.isFVar then cands := cands.push (e, ty)
  for (e, ty) in cands do
    for (pm, a, _) in mems do
      if let some t ← observing? (do
          let t := mkApp2 e a pm
          let _ ← inferType t
          Meta.check t
          pure t) then
        let prev := out
        out ← try lcvAtoms 12 t (← inferType t) out catch _ => pure prev
    let r ← observing? <| forallBoundedTelescope ty (some 2) fun xs body => do
      unless xs.size == 2 do throwError "lcv: arity"
      let hxTy ← instantiateMVars (← inferType xs[1]!)
      unless hxTy.isAppOfArity ``Membership.mem 5 do throwError "lcv: not membership"
      let coll := hxTy.getArg! 3
      unless (← inferType xs[0]!).isConstOf `BorrowCheck.BC.Ty do throwError "lcv: type"
      let local_ ← lcvAtoms 12 (mkApp2 e xs[0]! xs[1]!) body atoms
      let some p ← lcvProve 4 local_ (mkApp (mkConst `BorrowCheck.BC.Ty.Closed) xs[0]!)
        | throwError "lcv: no closedness"
      let lam ← mkLambdaFVars xs p
      let iff ← mkAppOptM `BorrowCheck.BC.Tys.LC_iff
        #[some (← mkAppOptM ``List.nil #[mkConst ``Nat]), some coll]
      let pf ← mkAppM ``Iff.mpr #[iff, lam]
      pure (pf, ← inferType pf)
    if let some (pf, pty) := r then out := out.push (pf, pty)
  return out

/-- Close a local-closedness goal from the local hypotheses; on failure,
    return the facts that were tried. -/
def lcvCloseCore : TacticM (Option (Array Expr)) := withMainContext do
  let g ← getMainGoal
  let mut atoms : Array (Expr × Expr) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).cleanupAnnotations
    if isRelevant ty then
      let prev := atoms
      atoms ← try lcvAtoms 12 decl.toExpr ty atoms catch _ => pure prev
  let goalTy ← instantiateMVars (← g.getType)
  if let some p ← lcvProve 8 atoms goalTy then
    g.assign p; replaceMainGoal []
    return none
  -- second chance: instantiate the membership-guarded hypotheses `∀ x ∈ xs, Q x`
  let atoms₂ ← lcvMemAtoms atoms goalTy
  match ← lcvProve 8 atoms₂ goalTy with
  | some p =>
      g.assign p; replaceMainGoal []
      return none
  | none => return some (atoms₂.map (·.2))

/-- Close a local-closedness goal, substituting the local equations if needed. -/
def lcvClose : TacticM Unit := do
  let some tys ← lcvCloseCore | return
  let saved ← saveState
  try
    evalTactic (← `(tactic| subst_vars))
    if (← lcvCloseCore).isNone then return
  catch _ => pure ()
  saved.restore
  throwError "lcv_close: could not prove {← (← getMainGoal).getType}\nfacts: {tys}"

elab "lcv_close" : tactic => lcvClose

end BorrowCheck.Tactics

end
