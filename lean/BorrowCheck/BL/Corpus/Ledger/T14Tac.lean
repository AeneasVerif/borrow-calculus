import BorrowCheck.BC.Tactics.Driver

/-! T14: `t14_pin` logs the goals that are not block evaluations (the open premises) and fails. -/

namespace BorrowCheck.BL.Corpus.Ledger.T14

open Lean Meta Elab Tactic

elab "t14_pin" : tactic => do
  for g in ← getGoals do
    let t ← instantiateMVars (← g.getType)
    unless (t.getAppFn.constName?.map (fun n => n.toString.endsWith "WPBlock")).getD false do
      logInfo m!"{t}"
  throwError "t14_pin: the goals above are open"

end BorrowCheck.BL.Corpus.Ledger.T14
