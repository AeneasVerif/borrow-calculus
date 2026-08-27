import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW5
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdSplitWL

/-! # End-to-end assembly scoreboard

`Subtype.transOfThirdSplitWL` (`Block1ThirdSplitWL`) is the widened-cover
transitivity: it is `sorry`-free and takes exactly four hypotheses.  This module
replaces its `Hgf` hypothesis by the **loan residual as this lane now states
it**, so that the remaining inputs are visible by name in one statement.

⛔ Nothing here consumes `Block1HgfClose.MutLoanRightDemandCore`'s *proof* — it
is threaded as a hypothesis, exactly as it is in `Block1HloanRepaired`.
-/

namespace BorrowCheck.BC
namespace Block1HloanW5Scoreboard

/-- The gate-free classification the `Hgf` leg still needs: a gate-free block
state is either already covered, or it is the covariant head-loan-introduction
class that `GateFreeLoanDichotomyW5` speaks about.  ⚠ This is **not** proved
here; it is the wiring that connects `Block1Empty.blockView`/`GateBlockR` to the
chain-level residual, and no theorem in the landed tree supplies it. -/
def GateFreeHeadLoanIntroClass : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR →
    Block1CoveredPlus.coveredPlusGBL s ∨
      (s.p = .covariant ∧ ¬ s.w.1.AnyGate ∧ s.w.1.HeadIsLoanIntroP)

/-- The `Hgf` leg, from the three inputs this lane can name. -/
theorem Hgf_of_W5
    (Hclass : GateFreeHeadLoanIntroClass)
    (Hloan : Block1HloanW5.GateFreeLoanDichotomyW5)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (hbv : Block1Empty.blockView s) (hgR : ¬ s.GateBlockR) :
    Block1CoveredPlus.coveredPlusGBL s := by
  rcases Hclass s hbv hgR with hcov | ⟨hp, hgate, hhead⟩
  case inl => exact hcov
  case inr =>
    exact Block1HloanW5.coveredPlusGBL_of_dichotomyW5 Hloan Hcore s hp hgate
      hhead

/-- ⭐ **The end-to-end assembly.**  Transitivity of `Subtype`, from the widened
27-arm cover, with `Hgf` expanded into this lane's residual.  Six hypotheses
remain; `LoanPrefixScanW5` is reachable from `Hloan` through
`Block1HloanW5.GateFreeLoanDichotomyW5_of_scan`. -/
theorem Subtype.transScoreboard
    (Hgate : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlockR →
      Block1CoveredPlus.coveredPlusGBL s)
    (Hclass : GateFreeHeadLoanIntroClass)
    (Hloan : Block1HloanW5.GateFreeLoanDichotomyW5)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (Hinv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → s.p = .invariant →
      Block1Third.GateInvMirrorFires s)
    (HsplitW : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s →
      (s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s))
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) :
    Subtype D Δ Γ a c :=
  Block1ThirdSplitWL.Subtype.transOfThirdSplitWL
    (fun s => Hgate s)
    (fun s hbv hgR => Hgf_of_W5 Hclass Hloan Hcore s hbv hgR)
    (fun s => Hinv s) (fun s => HsplitW s)
    hD hwa h₀ h₁

/-- The same assembly stated from the **scan** rather than the dichotomy. -/
theorem Subtype.transScoreboardOfScan
    (Hgate : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlockR →
      Block1CoveredPlus.coveredPlusGBL s)
    (Hclass : GateFreeHeadLoanIntroClass)
    (Hscan : Block1HloanW5.LoanPrefixScanW5)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (Hinv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → s.p = .invariant →
      Block1Third.GateInvMirrorFires s)
    (HsplitW : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s →
      (s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s))
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) :
    Subtype D Δ Γ a c :=
  Subtype.transScoreboard Hgate Hclass
    (Block1HloanW5.GateFreeLoanDichotomyW5_of_scan Hscan) Hcore Hinv HsplitW
    hD hwa h₀ h₁

/-- ⭐ **The escape-parametrised assembly** — the form to build on.  `Hloan` is
stated at the abstract escape predicate, so a future widening of the loan leg
re-instantiates `W5Escape` **without** re-vacuating this theorem.  (`W2`→`W5`
each vacuated its predecessor's consumption theorem; that is the failure mode
this form removes.) -/
theorem Subtype.transScoreboardOfEscape
    (Hgate : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlockR →
      Block1CoveredPlus.coveredPlusGBL s)
    (Hclass : GateFreeHeadLoanIntroClass)
    (Hloan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx},
      Block1HloanW5.GateFreeLoanDichotomyE (D := D) (Δ := Δ) (Γ := Γ)
        Block1HloanW5.W5Escape)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (Hinv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → s.p = .invariant →
      Block1Third.GateInvMirrorFires s)
    (HsplitW : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s →
      (s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s))
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) :
    Subtype D Δ Γ a c :=
  Subtype.transScoreboard Hgate Hclass
    (Block1HloanW5.gateFreeLoanDichotomyW5_of_E Hloan) Hcore Hinv HsplitW
    hD hwa h₀ h₁

end Block1HloanW5Scoreboard
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1ThirdSplitWL.Subtype.transOfThirdSplitWL
#print axioms BorrowCheck.BC.Block1HloanW5Scoreboard.Hgf_of_W5
#print axioms BorrowCheck.BC.Block1HloanW5Scoreboard.Subtype.transScoreboard
#print axioms BorrowCheck.BC.Block1HloanW5Scoreboard.Subtype.transScoreboardOfScan
#print axioms BorrowCheck.BC.Block1HloanW5Scoreboard.Subtype.transScoreboardOfEscape
#print axioms BorrowCheck.BC.Block1HloanW5.not_gateFreeLoanDichotomyE_false
-- ⛔ The shipped statement, still on the `composeFuel` route with its one `sorry`.
#print axioms BorrowCheck.BC.Subtype.trans
end Audit
