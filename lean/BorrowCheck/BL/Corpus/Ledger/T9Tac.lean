import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic

/-! T9: `t9_show x y …` (`t9f_show x y …`) logs the types of the named variables in BC's (the fragment's) state of the
    main block goal. -/

namespace BorrowCheck.BL.Corpus.Ledger.T9

open Lean Meta Elab Tactic

def showVars (Ω : BorrowCheck.BC.Env) (ids : Array Syntax) : MessageData := Id.run do
  let mut out : List MessageData := []
  for id in ids do
    let x := id.getId.toString
    match Ω.bindings.find? (fun b => Prod.fst b == x) with
    | some b => out := out ++ [m!"{x} : {toExpr (Prod.snd b)}"]
    | none => out := out ++ [m!"{x} : -"]
  return MessageData.joinSep out m!" ; "

syntax (name := t9Show) "t9_show" (ppSpace colGt ident)+ : tactic

@[tactic t9Show] def evalT9Show : Tactic := fun stx => do
  let g ← getMainGoal
  let some args ← BorrowCheck.BC.Tactics.wpBlockArgs? g | throwError "t9_show: not a block evaluation goal"
  let some Ω ← BorrowCheck.BC.Tactics.evalEnv? args[3]! | throwError "t9_show: cannot evaluate the environment"
  logInfo (showVars Ω stx[1].getArgs)

syntax (name := t9fShow) "t9f_show" (ppSpace colGt ident)+ : tactic

@[tactic t9fShow] def evalT9fShow : Tactic := fun stx => do
  let g ← getMainGoal
  let some args ← BorrowCheck.BC.Tactics.Frag.wpBlockArgs? g | throwError "t9f_show: not a block evaluation goal"
  let some Ω ← BorrowCheck.BC.Tactics.Frag.evalEnv? args[3]! | throwError "t9f_show: cannot evaluate the environment"
  logInfo (showVars Ω stx[1].getArgs)

end BorrowCheck.BL.Corpus.Ledger.T9

namespace BorrowCheck.BC.Tactics

open Lean Meta Elab Tactic

/-- `t9_end_open 'α …`: `bc_end` with the `Env.Endable` premise left as the first goal (then the block). -/
syntax (name := t9EndOpen) "t9_end_open" (ppSpace BorrowCheck.BC.Syntax.lftP)+ : tactic

@[tactic t9EndOpen] def evalT9EndOpen : Tactic := fun stx => do
  let lfts ← stx[1].getArgs.mapM lftTerm
  let rest := (← getUnsolvedGoals).tail
  let gs ← runOn (← getMainGoal) (← `(tactic|
    apply wpBlock_directReorg (DirectReorg.endLifetimes (Alpha := List.toFinset [$lfts,*])
      ?_ ?_ ?_ rfl)))
  let gs ← gs.filterM fun g => return !(← g.isAssigned)
  let find (c : Name) : TacticM MVarId := do
    for g in gs do
      if (← instantiateMVars (← g.getType)).isAppOf c then return g
    throwError "t9_end_open: missing goal {c}"
  let hctx ← find ``NoOutliveFrozen
  let hendable ← find ``Env.Endable
  let hend ← find ``Env.EndLifetimes
  let hwp ← find ``WPBlock
  let _ ← runOn hctx (← `(tactic|
    simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive, LftFrozen]; bc_decide))
  let [hend] ← runOn hend (← `(tactic| rw [killSet_eq_killSetB]))
    | throwError "t9_end_open: cannot rewrite the lifetime context"
  solveTop hend
  let [hendable] ← runOn hendable (← `(tactic| rw [killSet_eq_killSetB]))
    | throwError "t9_end_open: cannot rewrite the lifetime context"
  let g ← normGoal hwp
  setGoals (hendable :: g :: rest)

end BorrowCheck.BC.Tactics
