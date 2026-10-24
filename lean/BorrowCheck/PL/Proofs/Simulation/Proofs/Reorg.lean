module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.SBErase
public import BorrowCheck.PL.Proofs.Simulation.Proofs.ResCyc
public import BorrowCheck.PL.Proofs.Simulation.Proofs.MutEnd
public import BorrowCheck.PL.Proofs.Simulation.Proofs.KEnd
public import BorrowCheck.PL.Proofs.Simulation.Proofs.CMEnd
public import BorrowCheck.PL.Proofs.Simulation.Proofs.LoanFresh
public import BorrowCheck.PL.Proofs.Renaming

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Reorganizations

An LLBC reorganization leaves the PL state unchanged. The invariant is stated
through the conjuncts of `SimInv` (defined in `Statement.lean`, which imports
this module). -/

variable {D : BC.DeclCtx}

theorem Reorg.sim {S : State} {Ω Ω' : LLBC.Env} (h : LLBC.Reorg D Ω Ω')
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω) :
    EnvInv D Ω' ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω' σ ∧
      ∀ n, EnvRel D S.heap Ω' σ n S.env Ω' := by
  induction h with
  | refl hΩ =>
      subst hΩ
      exact hinv
  | trans _ _ ih₁ ih₂ =>
      exact ih₂ (ih₁ hinv)
  | shrBorrow hread hwrite => exact sim_sbErase (EnvWrite.sbErase hread hwrite) hinv
  | shrLoan hl hw => exact sim_shrLoan hl hw hinv
  | shrLoanFresh hv hfresh hw => exact sim_shrLoanFresh hv hfresh hw hinv
  | mutBorrow hb hl hdisj hlay hw1 hw2 => exact sim_mbEnd hb hl hdisj hlay hw1 hw2 hinv
  | mutBorrowCyclic hb hr hw hlay hw2 => exact sim_mbCyc hb hr hw hlay hw2 hinv
  | cyclicMutBorrowEnd hb hl hdisj hw1 hw2 => exact sim_cmbEnd hb hl hdisj hw1 hw2 hinv
  | resBorrow hl hb hdisj hw1 hw2 =>
      exact sim_resEnd (c := false) hl hb hdisj hw1 hw2 hinv
  | resBorrowCyclic hl hb hwv hw => exact sim_resCyc hl hb hwv hw hinv
  | cyclicResBorrowBreakCycle hl hb hdisj hw1 hw2 =>
      exact sim_resEnd (c := true) hl hb hdisj hw1 hw2 hinv
  | cyclicResBorrowEnd hl hrb hlay hwi hw => exact sim_crbEnd hl hrb hlay hwi hw hinv

end BorrowCheck.PL.Sim

end
