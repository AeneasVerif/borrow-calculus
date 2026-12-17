import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

/-! Test drivers for T6: `t6_step_by r using h` / `t6f_step_by r using h` evaluate an assignment as `bct_step_by r` /
    `bcf_step_by r`, except that a `Compat` side condition the solver does not prove is closed by `h`. -/

namespace BorrowCheck.BL.Corpus.Ledger.T6

open Lean Meta Elab Tactic

def compatOr (g : MVarId) (h : Term) (solve : MVarId → TacticM Unit) : TacticM Unit := do
  let s ← saveState
  try solve g
  catch e =>
    s.restore
    if (← instantiateMVars (← g.getType)).isAppOf ``BorrowCheck.BC.Compat then
      let gs ← BorrowCheck.BC.Tactics.runOn g (← `(tactic| exact $h))
      unless gs.isEmpty do throwError "t6: the Compat term leaves goals"
    else throw e

def sidesWith (gs : List MVarId) (h : Term) (solve : MVarId → TacticM Unit)
    (isPost : Expr → Bool) (post : MVarId → TacticM (List MVarId)) : TacticM (List MVarId) := do
  let mut posts := #[]
  for g in gs do
    if ← g.isAssigned then continue
    let ty ← instantiateMVars (← g.getType)
    unless ← isProp ty do continue
    if isPost ty then posts := posts.push g else compatOr g h solve
  let mut out := []
  for g in posts do out := out ++ (← post g)
  return out

syntax (name := t6StepBy) "t6_step_by " term " using " term : tactic

@[tactic t6StepBy] def evalT6StepBy : Tactic := fun stx => do
  BorrowCheck.BC.Tactics.leaveFinished
  let g ← getMainGoal
  let rest ← getUnsolvedGoals
  let h : Term := ⟨stx[3]⟩
  let [g] ← BorrowCheck.BC.Tactics.runOn g (← `(tactic| apply BorrowCheck.BC.Tactics.wpBlock_cons BorrowCheck.BC.Reorg.refl))
    | throwError "t6_step_by: unexpected goals"
  let gs ← BorrowCheck.BC.Tactics.runOn g (← `(tactic| apply BorrowCheck.BC.Tactics.wpStmt_assign))
  let rgs ← Term.withoutErrToSorry <| BorrowCheck.BC.Tactics.runOn gs.head! (← `(tactic| apply $(⟨stx[1]⟩)))
  for g' in rgs do
    unless ← isProp (← g'.getType) do g'.setKind .natural
  for g' in rgs do
    if ← g'.isAssigned then continue
    if ← isProp (← g'.getType) then compatOr g' h (BorrowCheck.BC.Tactics.solveTop ·)
  setGoals ((← sidesWith gs h (BorrowCheck.BC.Tactics.solveTop ·) BorrowCheck.BC.Tactics.isPost
    BorrowCheck.BC.Tactics.post) ++ rest.tail)

syntax (name := t6fStepBy) "t6f_step_by " term " using " term : tactic

@[tactic t6fStepBy] def evalT6fStepBy : Tactic := fun stx => do
  BorrowCheck.BC.Tactics.Frag.leaveFinished
  let g ← getMainGoal
  let rest ← getUnsolvedGoals
  let h : Term := ⟨stx[3]⟩
  let [g] ← BorrowCheck.BC.Tactics.Frag.runOn g (← `(tactic| apply BorrowCheck.BC.Tactics.Frag.wpBlock_cons BorrowCheck.BC.ReorgF.refl))
    | throwError "t6f_step_by: unexpected goals"
  let gs ← BorrowCheck.BC.Tactics.Frag.runOn g (← `(tactic| apply BorrowCheck.BC.Tactics.Frag.wpStmt_assign))
  let rgs ← Term.withoutErrToSorry <| BorrowCheck.BC.Tactics.Frag.runOn gs.head! (← `(tactic| apply $(⟨stx[1]⟩)))
  for g' in rgs do
    unless ← isProp (← g'.getType) do g'.setKind .natural
  for g' in rgs do
    if ← g'.isAssigned then continue
    if ← isProp (← g'.getType) then compatOr g' h (BorrowCheck.BC.Tactics.Frag.solveTop ·)
  setGoals ((← sidesWith gs h (BorrowCheck.BC.Tactics.Frag.solveTop ·) BorrowCheck.BC.Tactics.Frag.isPost
    BorrowCheck.BC.Tactics.Frag.post) ++ rest.tail)

open BorrowCheck.BC in
def setTy (x : String) (τ : Ty) (Ω : Env) : Env := ⟨Ω.bindings.map fun b => if Prod.fst b == x then Prod.mk x τ else b⟩

def subtypeLeave (f : BorrowCheck.BC.Env → BorrowCheck.BC.Env) : TacticM Unit := do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let some args ← BorrowCheck.BC.Tactics.wpBlockArgs? g | throwError "t6: not a block evaluation goal"
  let some Ω ← BorrowCheck.BC.Tactics.evalEnv? args[3]! | throwError "t6: cannot evaluate the environment"
  let Ω' ← g.withContext (Term.exprToSyntax (toExpr (f Ω)))
  let gs ← BorrowCheck.BC.Tactics.runOn g (← `(tactic|
    refine BorrowCheck.BC.Tactics.wpBlock_directReorg (Ω' := $Ω') (BorrowCheck.BC.DirectReorg.subtype rfl (BorrowCheck.BC.Env.Subtype.iff_forall₂.mpr ?_) ?_) ?_))
  match gs with
  | [hsub, hvalid, hwp] =>
    BorrowCheck.BC.Tactics.solveTop hvalid
    let g ← BorrowCheck.BC.Tactics.normGoal hwp
    setGoals (hsub :: g :: rest)
  | _ => throwError "t6: unexpected goals"

def subtypeLeaveF (f : BorrowCheck.BC.Env → BorrowCheck.BC.Env) : TacticM Unit := do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let some args ← BorrowCheck.BC.Tactics.Frag.wpBlockArgs? g | throwError "t6: not a block evaluation goal"
  let some Ω ← BorrowCheck.BC.Tactics.Frag.evalEnv? args[3]! | throwError "t6: cannot evaluate the environment"
  let Ω' ← g.withContext (Term.exprToSyntax (toExpr (f Ω)))
  let gs ← BorrowCheck.BC.Tactics.Frag.runOn g (← `(tactic|
    refine BorrowCheck.BC.Tactics.Frag.wpBlock_directReorg (Ω' := $Ω') (BorrowCheck.BC.Tactics.Frag.DirectReorg.subtype rfl (BorrowCheck.BC.Env.Subtype.iff_forall₂.mpr ?_) ?_) ?_))
  match gs with
  | [hsub, hvalid, hwp] =>
    BorrowCheck.BC.Tactics.Frag.solveTop hvalid
    let g ← BorrowCheck.BC.Tactics.Frag.normGoal hwp
    setGoals (hsub :: g :: rest)
  | _ => throwError "t6: unexpected goals"

open BorrowCheck.BC in
/-- S1's final type after `end 'x 'y`. -/
abbrev τf0 : Ty := .resLoan none (.adt "Opt" [] []) (.adt "Opt" [] []) none (.adt "Opt" [] [])

open BorrowCheck.BC in
/-- S1 after `end 'a`: the reservation activated, `p`'s current re-typed to its promise. -/
def s1Act (Ω : Env) : Env :=
  setTy "o" (.mutLoan (some (.free { name := "b" })) τf0)
    (setTy "p" (.mutBorrow (some (.free { name := "b" })) τf0 τf0) Ω)

elab "t6_s1_activate" : tactic => subtypeLeave s1Act
elab "t6f_s1_activate" : tactic => subtypeLeaveF s1Act

open BorrowCheck.BC in
/-- S2 (i) after `end 'c 'd`: the dead inner reservation activated and dropped. -/
def s2iClean (Ω : Env) : Env :=
  setTy "o" (.resLoan (some (.free { name := "a" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "b" }))
    (.adt "Opt" [] [])) Ω

elab "t6_s2i_clean" : tactic => subtypeLeave s2iClean
elab "t6f_s2i_clean" : tactic => subtypeLeaveF s2iClean

end BorrowCheck.BL.Corpus.Ledger.T6
