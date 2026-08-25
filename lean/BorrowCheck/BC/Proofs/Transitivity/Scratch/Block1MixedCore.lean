/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1MixedCore — laneThird.

  ⭐⭐⭐ **The mixed-position core REFRAMED: it reduces to the SCAN
  (`asLoanCancelBlk?`) — the SAME view laneBoth's `ContractiblePairExists`
  concludes fires.**

  After both tail-free ends are discharged (`Block1LoanHeadRead` head-ELIM,
  `Block1LoanLastRead` last-INTRO), the only remaining `LoanChainViewFires`
  disjunct is `asLoanCancelBlk?` — a **contractible-pair scan** over adjacent
  elements (`Step/BlockCancel.lean:502`, `g.pairStep?`/`g.pairContractBlk? h`).

  ⭐ **The reframing the recursion demanded:** a mixed loan chain has a loan
  *created* by an intro and *consumed* by an elim at interior positions — an
  **adjacent contractible pair** — so it is served by the SCAN, not by a
  head/last-read.  ⇒ the mixed core is a **contractible-pair claim**, and its
  conclusion (`asLoanCancelBlk?.isSome`) is **identical** to laneBoth's
  `ContractiblePairExists` (`GapInvLoanFamily.lean:244`).  ⇒ Core A's two slices —
  laneThird (gate-free) and laneBoth (gated) — share not just the KIND but the exact
  **scan mechanism**.  laneBoth's contractible-pair machinery is directly relevant here.

  This module records the reduction `MixedScanCore ⟹ (mixed HgfFiring)`, `sorry`-free.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanHeadRead
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanLastRead
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvLoanFamily

namespace BorrowCheck.BC
namespace Block1MixedCore

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ✅ **The scan is the fifth `LoanChainViewFires` disjunct.**  So on the mixed
    residue (where head/last reads decline) the scan is the only loan view left. -/
theorem loanChainViewFires_of_scan (s : AdmittedState D Δ)
    (h : (GenChain.asLoanCancelBlk? s.w.1).isSome = true) :
    H4RLoanView.LoanChainViewFires s :=
  Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- ⭐⭐⭐ **The mixed-position core, reframed as a SCAN / contractible-pair claim.**
    On a loan-headed, gate-free, viewable chain whose head is NOT an elim and whose
    last is NOT an intro, the contractible-pair scan fires (or the `.both` arm). This
    is the honest residue — and its scan conclusion is laneBoth's `ContractiblePairExists`
    conclusion on the gate-free domain. -/
def MixedScanCore : Prop :=
  ∀ s : AdmittedState D Δ, Block1Empty.blockView s → ¬ s.GateBlockR →
    ¬ Block1Arm.GapHeadStructural s → ¬ H4RBorrowPeel.GapHeadBorrow s →
    ¬ (Block1LoanHeadRead.GenChain.headMutDeadLeft s.w.1 ∨
       Block1LoanHeadRead.GenChain.headShrDeadLeft s.w.1) →
    ¬ (Block1LoanLastRead.GenChain.lastMutSame s.w.1 ∨
       Block1LoanLastRead.GenChain.lastShrRight s.w.1) →
    (GenChain.asLoanCancelBlk? s.w.1).isSome = true ∨
      Block1GateFreeLeg.BothLoanFires s

/-- ⭐⭐⭐ **`HgfFiring` FROM the reframed scan core, `sorry`-free.**  Both tail-free
    ends are discharged directly (`headDeadLeft` / `lastIntro`); the interior residue
    is the scan/`.both`.  ⇒ leg 1's gate-free `HgfFiring` reduces to `MixedScanCore`
    — a contractible-pair claim shared with laneBoth's mechanism. -/
theorem hgfFiring_of_mixedScanCore
    (H : @MixedScanCore D Δ) :
    ∀ s : AdmittedState D Δ, Block1Empty.blockView s → ¬ s.GateBlockR →
      ¬ Block1Arm.GapHeadStructural s → ¬ H4RBorrowPeel.GapHeadBorrow s →
      (H4RLoanView.LoanChainViewFires s ∨ Block1GateFreeLeg.BothLoanFires s) := by
  intro s hbv hgR hstr hbor
  by_cases he : Block1LoanHeadRead.GenChain.headMutDeadLeft s.w.1 ∨
                Block1LoanHeadRead.GenChain.headShrDeadLeft s.w.1
  · exact Or.inl (Block1LoanHeadRead.loanChainViewFires_of_headDeadLeft s he)
  · by_cases hi : Block1LoanLastRead.GenChain.lastMutSame s.w.1 ∨
                  Block1LoanLastRead.GenChain.lastShrRight s.w.1
    · exact Or.inl (Block1LoanLastRead.loanChainViewFires_of_lastIntro s hi)
    · rcases H s hbv hgR hstr hbor he hi with h | h
      · exact Or.inl (loanChainViewFires_of_scan s h)
      · exact Or.inr h

/-! # §2 — ⭐⭐⭐ UNIFICATION EVIDENCE: my scan core reduces through laneBoth's
    PROVEN gate-agnostic bridge `GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair`. -/

/-- My gate-free domain's structural claim: the mixed-residue chain has a local
    contractible pair.  Same conclusion (`HasContractiblePair`) as laneBoth's
    `DomainHasContractiblePair` — only the DOMAIN (gate-free vs gated) differs. -/
def MyDomainHasContractiblePair (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ s : AdmittedState D Δ, Block1Empty.blockView s → ¬ s.GateBlockR →
    ¬ Block1Arm.GapHeadStructural s → ¬ H4RBorrowPeel.GapHeadBorrow s →
    ¬ (Block1LoanHeadRead.GenChain.headMutDeadLeft s.w.1 ∨
       Block1LoanHeadRead.GenChain.headShrDeadLeft s.w.1) →
    ¬ (Block1LoanLastRead.GenChain.lastMutSame s.w.1 ∨
       Block1LoanLastRead.GenChain.lastShrRight s.w.1) →
    s.w.1.HasContractiblePair

/-- ⭐⭐⭐ **`MixedScanCore` FROM the structural `HasContractiblePair` claim, via laneBoth's
    PROVEN gate-agnostic bridge.**  This is the concrete unification witness: laneThird's
    firing residue reduces to `HasContractiblePair` through the SAME theorem
    (`GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair`) that discharges laneBoth's
    gated obligation.  ⇒ the two Core-A slices share ONE structural target and ONE bridge. -/
theorem mixedScanCore_of_myDomainHasContractiblePair
    (H : MyDomainHasContractiblePair D Δ) : @MixedScanCore D Δ :=
  fun s hbv hgR hstr hbor he hi =>
    Or.inl (GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair s.w.1
      (H s hbv hgR hstr hbor he hi))

end Block1MixedCore
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1MixedCore.hgfFiring_of_mixedScanCore
#print axioms BorrowCheck.BC.Block1MixedCore.mixedScanCore_of_myDomainHasContractiblePair
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
