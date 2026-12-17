import BorrowCheck.BL.Typing.FragTac.Tactic

/-! Test driver for T1: `bcft_match` evaluates a `match` by `Eval-Match-Adt` as `bcf_step` does (the fragment's
    `match` has BC's premises). -/

namespace BorrowCheck.BC.Tactics.Frag

open Lean Meta Elab Tactic
open BorrowCheck.BC

def t1Match : TacticM Unit := do
  leaveFinished
  let g ← getMainGoal
  let rest ← getUnsolvedGoals
  let [g] ← runOn g (← `(tactic| apply wpBlock_cons BorrowCheck.BC.ReorgF.refl))
    | throwError "bcft_match: unexpected goals"
  let mut newGoals : List MVarId := []
  match ← runOn g (← `(tactic| apply wpStmt_matchAdt')) with
  | hacc :: hdecl :: hlt :: hcover :: hbranches :: _ =>
    solveTop hacc
    solveTop hdecl
    let _ ← runOn hlt (← `(tactic| bc_decide))
    let _ ← runOn hcover (← `(tactic| bc_decide))
    for bg in ← splitBranches hbranches do
      let gs ← runOn bg (← `(tactic| refine ⟨?_, ?_, ?_⟩))
      let mut hw? := none
      let mut hbr? := none
      for g' in gs do
        let ty ← instantiateMVars (← g'.getType)
        if ty.isAppOf ``Env.Write then hw? := some g'
        else if ty.isAppOf ``WPBlock then hbr? := some g'
        else g'.setKind .natural
      match hw?, hbr? with
      | some hw, some hbr =>
        solveTop hw
        newGoals := newGoals ++ (← closeAborts (← post (← normGoal hbr)))
      | _, _ => throwError "bcft_match: unexpected goals for a branch"
  | _ => throwError "bcft_match: unexpected goals for a match"
  setGoals (newGoals ++ rest.tail)

syntax (name := bcftMatch) "bcft_match" : tactic

@[tactic bcftMatch] def evalBcftMatch : Tactic := fun _ => t1Match

end BorrowCheck.BC.Tactics.Frag

namespace BorrowCheck.BC.Tactics

open Lean Meta Elab Tactic

/-- `bct_step_by r`: BC's `bc_step` on an assignment whose rvalue is evaluated by the rule term `r`. -/
syntax (name := bctStepBy) "bct_step_by " term : tactic

@[tactic bctStepBy] def evalBctStepBy : Tactic := fun stx => do
  leaveFinished
  let g ← getMainGoal
  let rest ← getUnsolvedGoals
  let [g] ← runOn g (← `(tactic| apply wpBlock_cons BorrowCheck.BC.Reorg.refl))
    | throwError "bct_step_by: unexpected goals"
  let gs ← runOn g (← `(tactic| apply wpStmt_assign))
  let rgs ← runOn gs.head! (← `(tactic| apply $(⟨stx[1]⟩)))
  for g' in rgs do
    unless ← isProp (← g'.getType) do g'.setKind .natural
  for g' in rgs do
    if ← g'.isAssigned then continue
    if ← isProp (← g'.getType) then solveTop g'
  setGoals ((← sides gs) ++ rest.tail)

end BorrowCheck.BC.Tactics
