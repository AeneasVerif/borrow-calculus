/-
  BorrowCheck.BC.Tactics.WellFormed — `bc_wf`: prove `𝒟.WellFormed`; and
  `bc_borrow_checks`, `bc_function`: reduce `𝒟.BorrowChecks` to one `WPBlock`
  goal per function

  Every type and function declaration is checked conjunct by conjunct with
  `bc_solve`; the callability conditions go through `wfCall_of_tyvars`, the
  names are checked distinct by the kernel. The declarations of a crate with
  external items take the unknown parts `ext : X.Externals` of these items:
  `bc_wf h` closes the external declarations with `h : X.Externals.WellFormed
  ext`.

  `⊢ 𝒟` includes the well-formedness of `𝒟`: `bc_borrow_checks` takes it from
  a term `using` of type `𝒟.WellFormed` (e.g. `wellFormed'`) or from a
  hypothesis, and otherwise proves it with `bc_wf`.

  Nothing here is trusted: the proofs are checked by the kernel.
-/
import BorrowCheck.BC.Tactics.Driver

namespace BorrowCheck.BC.Tactics

open Lean Meta Elab Tactic
open BorrowCheck.BC

/-- Prove `T_d.WellFormed 𝒟`. -/
def wfType (g : MVarId) : TacticM Unit := do
  match ← runOn g (← `(tactic|
      (unfold BorrowCheck.BC.TypeDecl.WellFormed
       refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))) with
  | [c, ctors, var, mv, cp, fg, call, ex] =>
    let [c] ← runOn c (← `(tactic| unfold BorrowCheck.BC.TypeDecl.Consistent)) | throwError "bc_wf"
    solveTop c
    for h in [ctors, var, mv, cp, fg] do solveTop h
    -- the existential lifetimes: field by field
    let [ex] ← runOn ex (← `(tactic| apply wfExists_of_forall)) | throwError "bc_wf"
    solveTop ex
    let [call] ← runOn call (← `(tactic| apply wfCall_of_tyvars)) | throwError "bc_wf"
    solveTop call
  | _ => throwError "bc_wf: unexpected goals for a type declaration"

/-- Prove `f_d.WellFormed 𝒟`. -/
def wfFun (g : MVarId) : TacticM Unit := do
  let gs ← runOn g (← `(tactic| (unfold BorrowCheck.BC.FunDecl.WellFormed; refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))
  for h in gs do solveTop h

/-- `bc_wf`, `bc_wf h`: prove `𝒟.WellFormed` for a declaration context built by
    `crate`. With `h : X.Externals.WellFormed ext`, the external declarations
    are closed by `h`. -/
syntax (name := bcWf) "bc_wf" (ppSpace colGt term)? : tactic

elab_rules : tactic
  | `(tactic| bc_wf $[$h]?) => do
  let hs ← match h with
    | some h => conjuncts (← elabTerm h none)
    | none => pure []
  match ← runOn (← getMainGoal) (← `(tactic|
      (unfold BorrowCheck.BC.DeclCtx.WellFormed
       refine ⟨?_, ?_, by bc_decide, by bc_decide⟩))) with
  | [types, funs] =>
    for g in ← splitMem types do
      unless ← closeWithOneOf g hs do wfType g
    for g in ← splitMem funs do
      unless ← closeWithOneOf g hs do wfFun g
  | _ => throwError "bc_wf: unexpected goals"

/-- `bc_borrow_checks`, `bc_borrow_checks h`, `bc_borrow_checks h using e₁, …`:
    reduce `𝒟.BorrowChecks` to one block-evaluation goal per function, in the
    order of the declarations. The well-formedness of `𝒟` is a term `eᵢ` of
    type `𝒟.WellFormed` (e.g. `wellFormed'`), or a hypothesis, or is proved by
    `bc_wf`. With `h : X.Externals.BorrowChecks ext`, the external functions are
    closed by `h`; the other `eᵢ` are lemmas `∀ hwf, f_d.BorrowChecks 𝒟 hwf`
    closing the function `f_d` (one theorem per function, proved with
    `bc_function`). -/
syntax (name := bcBorrowChecks) "bc_borrow_checks" (ppSpace colGt term)?
  (&" using" term,+)? : tactic

elab_rules : tactic
  | `(tactic| bc_borrow_checks $[$h]? $[using $fs,*]?) => do
  withMainContext do
    let g ← getMainGoal
    let t ← whnfR (← instantiateMVars (← g.getType))
    unless t.isAppOfArity ``DeclCtx.BorrowChecks 1 do
      throwError "bc_borrow_checks: the goal is not `𝒟.BorrowChecks`"
    let D := t.appArg!
    let wfTy := mkApp (mkConst ``DeclCtx.WellFormed) D
    let mut hs ← match h with
      | some h => conjuncts (← elabTerm h none)
      | none => pure []
    let mut hD? : Option Expr := none
    for f in (fs.map (·.getElems)).getD #[] do
      let e ← elabTerm f none
      let ty ← whnfR (← inferType e)
      if hD?.isNone && ty.isAppOfArity ``DeclCtx.WellFormed 1 then
        if ← isDefEq ty wfTy then
          hD? := some e
          continue
      hs := hs ++ [e]
    if hD?.isNone then
      if let some d ← findLocalDeclWithType? wfTy then
        hD? := some (mkFVar d)
    -- the well-formedness of `𝒟`
    let hD ← match hD? with
      | some hD => pure hD
      | none =>
        let m ← mkFreshExprMVar wfTy
        unless (← runOn m.mvarId! (← `(tactic| bc_wf))).isEmpty do
          throwError "bc_borrow_checks: cannot prove the well-formedness of the declarations"
        instantiateMVars m
    let [g] ← g.apply (mkApp2 (mkConst ``declCtx_borrowChecks_of) D hD)
      | throwError "bc_borrow_checks: unexpected goals"
    let mut out := #[]
    for g in ← splitMem g do
      if ← closeWithOneOf g hs then continue
      out := out ++ (← runOn g (← `(tactic|
        (intro hwf
         refine borrowChecks_of_wp' hwf (by bc_decide) ?_)))).toArray
    setGoals out.toList

/-- `bc_function`: reduce `∀ hwf, f_d.BorrowChecks 𝒟 hwf` (the borrow-checking
    of one function, stated as a theorem of its own) to its block-evaluation
    goal. -/
elab "bc_function" : tactic => do
  let rest := (← getUnsolvedGoals).tail
  let gs ← runOn (← getMainGoal) (← `(tactic|
    (intro hwf
     refine borrowChecks_of_wp' hwf (by bc_decide) ?_)))
  setGoals (gs ++ rest)

end BorrowCheck.BC.Tactics
