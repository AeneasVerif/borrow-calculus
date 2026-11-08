/-
  BorrowCheck.BC.Tactics.WellFormed — `bc_wf`: prove `𝒟.WellFormed`

  Every type and function declaration is checked conjunct by conjunct with
  `bc_solve`; the callability conditions go through `wfCall_of_tyvars`, the
  names are checked distinct by the kernel. The declarations of a crate with
  external items take the unknown parts `ext : X.Externals` of these items:
  `bc_wf h` closes the external declarations with `h : X.Externals.WellFormed
  ext`.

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
  | [c, ctors, var, mv, cp, call, fg, ex] =>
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
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)))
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

end BorrowCheck.BC.Tactics
