import BorrowCheck.BC.Proofs.Transitivity.Scratch.WireToTrans
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockServe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Empty
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockRepair

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Residual — `laneIntegrate`.

  ⭐⭐ Assembles the four landed lane outputs into ONE live statement of the
  residual obligation between the tree and `Subtype.trans`.
-/

namespace BorrowCheck.BC
namespace Residual

/-! ## §1 — THE HEADLINE: what remains between the tree and `Subtype.trans` -/

/-- ⭐⭐⭐ **THE INTEGRATION THEOREM.**  Instantiating `trans_of_serving_lemmas`
    at the project's concrete viewing predicate `V := Block1Empty.blockView`:

    * **block 1** discharges to `QuantProvider.HevQuantN` (block-1 emptiness);
    * **block 2 VANISHES** — `GateBlockServe.block2_served` serves it
      unconditionally on `rec` and on `V`;
    * **blocks 3 and 4** remain as the two hypotheses `h3`, `h4`.

    ⇒ the residual is exactly `HevQuantN ∧ h3 ∧ h4`, and its conclusion is the
    full statement of `Subtype.trans`. -/
theorem trans_of_residual
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, QuantProvider.HevQuantN D Δ)
    (h3 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlock → s.Covered)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  trans_of_serving_lemmas (fun {_ _} => Block1Empty.blockView)
    (fun s hnv => Block1Empty.covered_of_not_blockView_of_hevQuantN HQ s hnv)
    (fun s _ hg hs => GateBlockServe.block2_served s hg hs)
    (fun s hv hg hns => h3 s hv hg hns)
    (fun s hv hg => h4 s hv hg)
    hD hwa h₀ h₁

/-! ## §2 — THE BRIDGE: the repaired predicate ENLARGES the old gate block

`FallThrough.AdmittedState.GateBlock` (= `w.1.AnyGate`) and my
`GateBlockRepair.AdmittedState.GateBlockR` (= `w.1.GateBlockCov`) are related by a
**one-way** implication: the repair strictly enlarges the block.  `AnyGate` can
only hold at `covariant` (`not_anyGate_of_invariant`, `not_anyGate_of_contravariant`),
and there `GateBlockCov` is defeq to `AnyGate`. -/

/-- ⭐ **`AnyGate → GateBlockCov`.**  Any chain in the old gate block is in the
    repaired one; the converse fails (e.g. `ceChain2`, invariant, is in
    `GateBlockCov` but not `AnyGate`). -/
theorem _root_.BorrowCheck.BC.GenChain.gateBlockCov_of_anyGate
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.AnyGate) : c.GateBlockCov := by
  cases p with
  | covariant => exact (GenChain.gateBlockCov_covariant c).mpr h
  | contravariant => exact absurd h (GenChain.not_anyGate_of_contravariant c)
  | invariant => exact absurd h (GenChain.not_anyGate_of_invariant c)

/-- ⭐ **The bridge on a packaged state**: `GateBlock → GateBlockR`. -/
theorem _root_.BorrowCheck.BC.AdmittedState.gateBlockR_of_gateBlock
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ) (h : s.GateBlock) :
    s.GateBlockR :=
  GenChain.gateBlockCov_of_anyGate s.w.1 h

/-! ## §3 — THE REPAIRED-COVER ROUTE, AND THE BLOCK-2′ SEAM (a first-class finding)

The same headline, wired through my repaired cover `coverageProviderN_of_blocks'`
(so `ceChain2`'s family sits in block 3′ rather than block 4).  ⛔ **But block 2
does NOT vanish here**, and that is a real finding — see §3.1. -/

/-- The repaired-cover integration.  Residual is `HevQuantN ∧ h2′ ∧ h3′ ∧ h4′`
    against `GateBlockR`.  ⚠ Note `h2′` is a **hypothesis**, unlike in
    `trans_of_residual` where block 2 vanishes — see `block2_seam` below. -/
theorem trans_of_residual'
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, QuantProvider.HevQuantN D Δ)
    (h2' : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlockR → s.IsSingle → s.Covered)
    (h3' : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlockR → ¬ s.IsSingle → s.Covered)
    (h4' : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.trans_of_coverageBuilder
    (fun D Δ => coverageProviderN_of_blocks' (@Block1Empty.blockView D Δ)
      (fun s hnv => Block1Empty.covered_of_not_blockView_of_hevQuantN HQ s hnv)
      (fun s hv hg hs => h2' s hv hg hs)
      (fun s hv hg hns => h3' s hv hg hns)
      (fun s hv hg => h4' s hv hg))
    hD hwa h₀ h₁

/-! ### §3.1 — ⛔ WHY block 2 does not vanish under the repaired cover

`GateBlockServe.block2_served` serves `s.GateBlock ∧ s.IsSingle` — and
`s.GateBlock` (old `AnyGate`) **forces the chain covariant**.  Under the repaired
cover block 2′ is `s.GateBlockR ∧ s.IsSingle`, and `GateBlockR` at `IsSingle` can
hold at **invariant** or **contravariant** (a single element whose *covariant
half* is a gate — e.g. a single invariant gate), where `GateBlock` is false.
`block2_served` cannot reach those, so it discharges only the **covariant**
sub-case of block 2′. -/

/-- ⭐ **The covariant sub-case of block 2′ IS served** (via `block2_served` and
    the bridge, since at covariant `GateBlockR` is defeq to `GateBlock`).  This is
    exactly the part of block 2′ that overlaps the old block 2. -/
theorem block2'_served_of_covariant (s : AdmittedState D Δ)
    (hg : s.GateBlock) (hs : s.IsSingle) : s.Covered :=
  GateBlockServe.block2_served s hg hs

/-- ⛔ **THE SEAM, as a theorem.**  Nothing about `GateBlockR ∧ IsSingle` alone
    lets us invoke `block2_served`: it needs the *old* `GateBlock`, which is not
    implied.  This records that the repaired block 2′ has an invariant/
    contravariant single-gate residue that `block2_served` does not cover — the
    price of moving `ceChain2`'s family out of block 4. -/
theorem block2_seam (s : AdmittedState D Δ) (hg : s.GateBlockR) (hs : s.IsSingle) :
    s.GateBlockR ∧ s.IsSingle ∧ (s.GateBlock → s.Covered) :=
  ⟨hg, hs, fun hgb => GateBlockServe.block2_served s hgb hs⟩

/-! ## §4 — THE `V` COORDINATION OBLIGATION — SETTLED: `V := Block1Empty.blockView`

The four lanes must agree on ONE `V`.  ⭐ **The project's choice is
`Block1Empty.blockView`** (`= s.w.1.AllElemViewQ s.w.2.2.2.1`), pinned **at the
instantiation site** (here), never in `blocks_exhaustive`/`blocks_exhaustive'`,
which keep `V` a parameter on purpose (the viewing predicate has already moved
once, `AllElemView → AllElemViewQ`).  Per-block compatibility: -/

/-- ⭐ **block 2 is `V`-AGNOSTIC** — its server ignores `V` entirely, so it is
    compatible with `blockView` (and any other choice) with no side condition. -/
theorem block2_V_agnostic (V : AdmittedState D Δ → Prop) (s : AdmittedState D Δ)
    (_hv : V s) (hg : s.GateBlock) (hs : s.IsSingle) : s.Covered :=
  GateBlockServe.block2_served s hg hs

/-- ⭐ **block 1 is `V`-SPECIFIC** — it *is* `blockView` by definition, and its
    emptiness is definitionally `QuantProvider.HevQuantN` at `blockView`.  So the
    block-1 serving lemma at `V := blockView` reduces to `HevQuantN`, with no
    freedom in `V`. -/
theorem block1_V_specific (HQ : QuantProvider.HevQuantN D Δ)
    (s : AdmittedState D Δ) (hnv : ¬ Block1Empty.blockView s) : s.Covered :=
  Block1Empty.covered_of_not_blockView_of_hevQuantN HQ s hnv

/-! ⚠ **blocks 3 and 4 are `V`-CONSUMING**: their serving lemmas *receive*
`blockView s` as a hypothesis and may use it (it certifies every element of the
normalised chain is read by an element view).  They are the open work; pinning
`V := blockView` fixes the resource they get.  No lane may weaken `V` below
`blockView` without re-checking blocks 3 and 4. -/

/-! ## §5 — NON-VACUITY.  The residual is satisfiable iff coverage holds.

`WireToTrans.serving_bundle_iff_coverageProviderN` proves the four serving lemmas
(any `V`) are inter-derivable with `CoverageProviderN D Δ` — the honest
domain-indexed obligation, which is **open, not refuted**.  My residual is that
bundle with block 2 discharged (`block2_served`) and block 1 routed through
`HevQuantN`; it therefore cannot be jointly unsatisfiable in any way
`CoverageProviderN` is not.  This is the guard that `globalCoverageA` lacked. -/

/-- ⭐ **The residual is SUFFICIENT for coverage** — packaged for audit: the three
    residual pieces at `V := blockView` reconstruct all four serving lemmas
    (block 2 via `block2_served`) and hence `CoverageProviderN`. -/
theorem coverageProviderN_of_residual
    (HQ : QuantProvider.HevQuantN D Δ)
    (h3 : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlock → s.Covered) :
    CoverageProviderN D Δ :=
  (serving_bundle_iff_coverageProviderN Block1Empty.blockView).mp
    ⟨fun s hnv => Block1Empty.covered_of_not_blockView_of_hevQuantN HQ s hnv,
     fun s _ hg hs => GateBlockServe.block2_served s hg hs,
     fun s hv hg hns => h3 s hv hg hns,
     fun s hv hg => h4 s hv hg⟩

end Residual
end BorrowCheck.BC

/-! ## §6 — GENERATED AUDIT — scope BY FILE PATH; validate on the WRAPPING control
    (`declineInhabitedWeak_of_declineInhabited`); verify coverage by name-set diff. -/

section Audit
#print axioms BorrowCheck.BC.Residual.trans_of_residual
#print axioms BorrowCheck.BC.GenChain.gateBlockCov_of_anyGate
#print axioms BorrowCheck.BC.AdmittedState.gateBlockR_of_gateBlock
#print axioms BorrowCheck.BC.Residual.trans_of_residual'
#print axioms BorrowCheck.BC.Residual.block2'_served_of_covariant
#print axioms BorrowCheck.BC.Residual.block2_seam
#print axioms BorrowCheck.BC.Residual.block2_V_agnostic
#print axioms BorrowCheck.BC.Residual.block1_V_specific
#print axioms BorrowCheck.BC.Residual.coverageProviderN_of_residual
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
