/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1MixedReach — laneH1.

  ⭐⭐⭐ **The reduction of block 1 to a single POSITIVE lemma, and the resulting
  sharper headline.**  `sorry`-free; the reachability lemma itself is isolated as the
  hypothesis `ViewedOrAllBlock` and attacked separately (see the unregistered
  `Block1MixedReachWork`).

  ⛔ **CORRECTION carried from round 5.**  The structural chain view `GenChain.asBox?`
  (`Step/Shapes.lean:582`) is a **UNIFORM WALK**: its `cons` arm fires only when BOTH the
  head `asBoxB?` AND the tail `asBox?` fire.  So `composeBox` does **not** serve a mixed
  `[box, subst@mutBorrow-block]` chain — the round-5 DIRECT-ARM claim (R5-f) is **FALSE**.
  All arms are uniform (or endpoint+uniform) walks; a mixed chain is served by **no** arm.
  ⇒ `MixedResidue` can only close by **VACUITY** — the offending mixed chain must be
  **unreachable**.  That is exactly `ViewedOrAllBlock` below.

  ⭐ **The right target is a POSITIVE disjunction.**  `¬ blockView` and `¬ AllElemBlk` are
  both negative and yield nothing; their *conjunction being empty* is the positive fact
  `blockView s ∨ s.w.1.AllElemBlk` — "every admitted state is fully viewed, or fully
  block-shaped."  Proving it is a reachability induction (every reachable chain is
  view-uniform or block-uniform); the `subst`@`.mutBorrow` blocks arise only in the
  uniform ADT-field chains of §round-5, so the disjunction is expected to hold.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1None
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Headline

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐⭐ **`ViewedOrAllBlock`** — every admitted state is fully viewed (`blockView`) or its
    normalised chain is uniformly block-shaped (`AllElemBlk`).  This is the single
    positive lemma that block 1 reduces to; it is the emptiness of `MixedResidue`'s
    domain, stated positively. -/
def ViewedOrAllBlock (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ s : AdmittedState D Δ, Block1Empty.blockView s ∨ s.w.1.AllElemBlk

/-- ⭐⭐ **`ViewedOrAllBlock` ⟹ `MixedResidue`** (vacuously).  If a state is viewed or
    all-block, then `¬ blockView ∧ ¬ AllElemBlk` is impossible, so the residual is
    discharged. -/
theorem Block1None.mixedResidue_of_viewedOrAllBlock (H : ViewedOrAllBlock D Δ)
    (s : AdmittedState D Δ) : Block1None.MixedResidue s :=
  fun hnv hnab => (H s).elim (fun hv => absurd hv hnv) (fun hab => absurd hab hnab)

/-- ⭐⭐ **…hence `ViewedOrAllBlock` discharges block 1's `NoneResidue`.** -/
theorem Block1Route.noneResidue_of_viewedOrAllBlock (H : ViewedOrAllBlock D Δ)
    (s : AdmittedState D Δ) : Block1Route.NoneResidue s :=
  Block1None.noneResidue_of_mixedResidue s
    (Block1None.mixedResidue_of_viewedOrAllBlock H s)

/-- ⭐⭐⭐ **THE SHARPER HEADLINE.**  Transitivity from `ViewedOrAllBlock ∧ h3 ∧ h4`,
    `sorryAx`-free.  Block 1's obligation is now the **single positive reachability lemma**
    `ViewedOrAllBlock`, replacing the negative `NoneResidue`; blocks 3/4 are the standing
    `h3`/`h4`. -/
theorem Subtype.transOfViewedOrAllBlock
    (HV : ∀ {D : DeclCtx} {Δ : TyVarCtx}, ViewedOrAllBlock D Δ)
    (h3 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlockR → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.transOfResidualPlus
    (fun {_D _Δ} s => Block1Route.noneResidue_of_viewedOrAllBlock HV s)
    (fun {_D _Δ} s => h3 s) (fun {_D _Δ} s => h4 s) hD hwa h₀ h₁

/-- ⛔⛔ **VACUOUS — `HevQuantN` is FALSE (laneQuant, machine-checked: `subst`@`.mutBorrow`
    is `¬ HasElemViewQ`).**  This is a true theorem with a **false hypothesis**; it is **NOT
    a live route** to `ViewedOrAllBlock`.  Kept only to record that block-1 emptiness
    (`∀ s, blockView s`) does *not* hold, so the correct route is the `Block1Split`
    interface (`NoBlockOfNotAllBlk ∧ ViewedOfNoBlock`), which does not mention `HevQuantN`.
    ⚠ Do not build on this. -/
theorem viewedOrAllBlock_of_hevQuantN (h : QuantProvider.HevQuantN D Δ) :
    ViewedOrAllBlock D Δ :=
  fun s => Or.inl (Block1Empty.blockView_of_hevQuantN h s)

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1None.mixedResidue_of_viewedOrAllBlock
#print axioms BorrowCheck.BC.Block1Route.noneResidue_of_viewedOrAllBlock
#print axioms BorrowCheck.BC.Subtype.transOfViewedOrAllBlock
#print axioms BorrowCheck.BC.viewedOrAllBlock_of_hevQuantN
-- ⭐ POSITIVE CONTROL: a known sorry-contaminated declaration.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
