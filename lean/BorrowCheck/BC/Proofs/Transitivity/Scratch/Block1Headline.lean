/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Headline — laneH1.

  ⭐⭐⭐ **THE NEW HEADLINE — `NoneResidue ∧ h3 ∧ h4 ⟹ Subtype.trans`, `sorryAx`-free.**

  Closes the loop opened by `Block1EndgamePlus.Subtype.transOfForallCoveredPlus`
  (`(∀ s, coveredPlus s) → Subtype.trans`, axiom-clean) by assembling
  `∀ s, coveredPlus s` from the four-block decomposition of `blocks_exhaustive` at
  `V := Block1Empty.blockView`:

  * **block 1** (`¬ blockView`)                         — `Block1Route`, needs `∀ s, NoneResidue s`;
  * **block 2** (`blockView ∧ GateBlock ∧ IsSingle`)    — ⭐ **VACUOUS**, closed by
    `AdmittedState.not_isSingle` (no admitted state is single); NO residual, and NOT
    routed through `GateBlockServe`;
  * **block 3** (`blockView ∧ GateBlock ∧ ¬ IsSingle`)  — the standing `h3`;
  * **block 4** (`blockView ∧ ¬ GateBlock`)             — the standing `h4`.

  ⇒ block 1 is **served by the 20th arm**, not proved empty via `HevQuantN`.  The
  remaining obligation set is exactly `{ NoneResidue, h3, h4 }`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1EndgamePlus
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Route
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AdmittedWitness
-- ⭐ rebased onto laneQuant's REPAIRED, invariant-aware gate block (`GateBlockR`).
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockRepair

namespace BorrowCheck.BC
namespace Block1Headline

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐⭐ **The four-block assembly at the `CoveredPlus` level.**  Every admitted state is
    `coveredPlus`, given block 1's `NoneResidue` and the standing block-3/4 serving lemmas.
    Block 2 needs nothing — it is empty. -/
theorem forall_coveredPlus_of_blocks
    (Hnr : ∀ s : AdmittedState D Δ, Block1Route.NoneResidue s)
    (h3 : ∀ s : AdmittedState D Δ,
        Block1Empty.blockView s → s.GateBlockR → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ s : AdmittedState D Δ,
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    (s : AdmittedState D Δ) : Block1CoveredPlus.coveredPlus s := by
  rcases AdmittedState.blocks_exhaustive' Block1Empty.blockView s with
    hnv | ⟨_hv, _hg, hs⟩ | ⟨hv, hg, hns⟩ | ⟨hv, hg⟩
  · exact Block1Route.coveredPlus_of_not_blockView s (Hnr s) hnv
  · exact absurd hs s.not_isSingle
  · exact Block1CoveredPlus.coveredPlus_of_covered s (h3 s hv hg hns)
  · exact Block1CoveredPlus.coveredPlus_of_covered s (h4 s hv hg)

end Block1Headline

/-- ⛔⛔ **VACUOUS — `∀ s, blockView s` (`= HevQuantN`) is FALSE (laneQuant: `subst`@`.mutBorrow`
    is `¬ HasElemViewQ`).**  True theorem, **false hypothesis**; NOT a live route.  Block 1's
    live route is `Block1Route`/`Block1Split`, which do not assume block-1 emptiness. -/
theorem Block1Headline.forall_noneResidue_of_forall_blockView
    {D : DeclCtx} {Δ : TyVarCtx}
    (H : ∀ s : AdmittedState D Δ, Block1Empty.blockView s) :
    ∀ s : AdmittedState D Δ, Block1Route.NoneResidue s :=
  fun s hnv _ => absurd (H s) hnv

/-- ⛔⛔ **VACUOUS — `HevQuantN` is FALSE (laneQuant).**  True theorem, false hypothesis;
    NOT a live route.  Retained only to document that the old block-1-emptiness route is
    dead; use `Block1Split` instead. -/
theorem Block1Headline.forall_noneResidue_of_hevQuantN {D : DeclCtx} {Δ : TyVarCtx}
    (h : QuantProvider.HevQuantN D Δ) :
    ∀ s : AdmittedState D Δ, Block1Route.NoneResidue s :=
  Block1Headline.forall_noneResidue_of_forall_blockView
    (fun s => Block1Empty.blockView_of_hevQuantN h s)

/-- ⭐⭐⭐ **THE NEW HEADLINE.**  Transitivity of subtyping from exactly three residuals —
    block 1's `NoneResidue` (the `asMutBorrowBlk?`-none branch), and the standing block-3
    and block-4 serving lemmas — with `sorryAx` **absent**.  Block 1 is served by the 20th
    arm (`composeMutBorrowBlk`); `HevQuantN` does not appear.

    ⭐ Rebased onto laneQuant's **repaired** gate predicate `GateBlockR` (invariant-aware):
    invariant gated states (`ceChain2` / `ContractiblePairExists`) now sit in block 3
    (`h3`), not block 4 — fixing the covariant-only defect of the old `GateBlock`. -/
theorem Subtype.transOfResidualPlus
    (Hnr : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ), Block1Route.NoneResidue s)
    (h3 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlockR → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.transOfForallCoveredPlus
    (fun {_D _Δ} s =>
      Block1Headline.forall_coveredPlus_of_blocks
        (fun s => Hnr s) (fun s => h3 s) (fun s => h4 s) s)
    hD hwa h₀ h₁

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Headline.forall_coveredPlus_of_blocks
#print axioms BorrowCheck.BC.Subtype.transOfResidualPlus
#print axioms BorrowCheck.BC.Block1Headline.forall_noneResidue_of_hevQuantN
-- ⭐ POSITIVE CONTROL: a known sorry-contaminated declaration; the audit MUST report
--   `sorryAx` here, proving it detects contamination.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
