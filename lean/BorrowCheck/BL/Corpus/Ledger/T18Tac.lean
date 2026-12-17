import BorrowCheck.BL.Corpus.Ledger.T17Tac

/-! T18: `t18_strip x` (`t18f_strip x`) retypes `x : ⌊∅ τ⌋` to `τ` by Subtype-SharedLoan-Dead-Left. -/

namespace BorrowCheck.BL.Corpus.Ledger.T18

open Lean Meta Elab Tactic

open BorrowCheck.BC in
def stripTy (x : String) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun b => if Prod.fst b == x then
    (match Prod.snd b with
     | .shrLoan _ τ => Prod.mk x τ
     | τ => Prod.mk x τ) else b⟩

def closeStrip (subs : List MVarId) (run : MVarId → Syntax → TacticM (List MVarId)) : TacticM Unit := do
  for g in subs do
    let r ← run g (← `(tactic|
      exact BorrowCheck.BC.SubtypeM.shrLoanDeadLeft rfl (by simp) (.emptyDead rfl) .refl))
    unless r.isEmpty do throwError "t18_strip: goals left"

elab "t18_strip " x:ident : tactic => do
  let (subs, gs) ← T17.leave (stripTy x.getId.toString)
  closeStrip subs BorrowCheck.BC.Tactics.runOn
  setGoals gs

elab "t18f_strip " x:ident : tactic => do
  let (subs, gs) ← T17.leaveF (stripTy x.getId.toString)
  closeStrip subs BorrowCheck.BC.Tactics.Frag.runOn
  setGoals gs

end BorrowCheck.BL.Corpus.Ledger.T18
