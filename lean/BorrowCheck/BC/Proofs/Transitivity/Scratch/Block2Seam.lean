import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockRepair
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockServe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Empty
import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedServe

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block2Seam — `laneIntegrate`.

  ⭐⭐ Settling the block-2′ seam discovered in
  `report-laneIntegrate-residual.md` §3: does the REPAIRED cover's block 2′
  (`GateBlockCov ∧ IsSingle`) serve, or is it strictly harder than the old
  block 2 (`GateBlock ∧ IsSingle`, covariant-only)?

  Verdict, by polarity of the single element:
  * covariant     — SERVED (arm 15), defeq to the old block 2 (`block2_served`);
  * contravariant — VACUOUS: `GateBlockCov` is *identically false* at a
    contravariant single (§1, a correction to `GateBlockCov`'s contravariant branch);
  * invariant     — the ∨/∧ GAP: `GateBlockCov` at a single is a **disjunction**
    (fwd ∨ bwd gate); arm 17 needs the **conjunction** (fwd ∧ bwd); arms 15/16 are
    covariant/contravariant only; arm 19 is blind at length one.  ⇒ a *one-sided*
    invariant single gate is in block 2′ yet every gate arm declines on it, for
    every `w`/`rec` (§3).

  ⇒ `block2'_served` (as stated, no side condition) is **NOT provable through the
  gate arms**; the provable serving lemma is the admit-and-serve form (§4).  This
  permanently settles block 2 in favour of the OLD cover (old block 2 = covariant
  single, fully served) — matching the project decision.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace Block2Seam

open InvGatedServe BotReach

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — ⛔ CONTRAVARIANT SINGLE: `GateBlockCov` IS IDENTICALLY FALSE

`GenChain.reverse` wraps every element in the `Gen.flip` constructor, and
`Gen.asForgetGate?` is `none` on `flip`.  So `GateBlockCov` at contravariant
(= `c.reverse.AnyGate`) can never hold on a single.  ⚠ This is a correction to
`GateBlockRepair`'s contravariant branch: it is vacuous, so contravariant gates
are NOT captured by `GateBlockCov` — the same defect class as §GB.1, on the
contravariant side.  Harmless for the cover (those chains fall into block 4′);
here it makes the contravariant third of block 2′ vacuous. -/

/-- ⭐ Definitional unfolding of `GateBlockCov` at contravariant (mirror of
    `GenChain.gateBlockCov_covariant`/`_invariant`). -/
theorem gateBlockCov_contravariant {a b : Value}
    (c : GenChain D Δ Γ .contravariant a b) :
    c.GateBlockCov ↔ c.reverse.AnyGate := Iff.rfl

/-- ⛔ **A contravariant single is never in the repaired gate block.** -/
theorem not_gateBlockCov_of_contravariant_single {a b : Value}
    (g : Gen D Δ Γ .contravariant a b) : ¬ (GenChain.single g).GateBlockCov := by
  rw [gateBlockCov_contravariant]
  simp only [GenChain.reverse, GenChain.AnyGate, Gen.asForgetGate?,
    Option.isSome_none, Bool.false_eq_true, not_false_eq_true]

/-! ## §2 — INVARIANT SINGLE: `GateBlockCov` is a DISJUNCTION over the two halves -/

/-- ⭐ At an invariant `single`, `GateBlockCov` is exactly "forward half is a gate
    OR backward half is a gate". -/
theorem gateBlockCov_invariant_single {a b : Value}
    (g : Gen D Δ Γ .invariant a b) :
    (GenChain.single g).GateBlockCov ↔
      ((GenChain.single g).covHalf.AnyGate ∨ (GenChain.single g).reverse.covHalf.AnyGate) :=
  GenChain.gateBlockCov_invariant _

/-! ## §3 — ⛔⛔ THE ∨/∧ GAP, CONCRETELY: a one-sided invariant single gate

`oneSidedVt` is the invariant element whose **forward** half is a
`Subtype-SharedBorrow-Dead-Right` gate and whose **backward** half is a plain
`Subtype-SharedBorrow` comparison (the forward half of `shrGateVt` glued to the
backward half of `shrHeadVt`).  It is in `GateBlockCov` (forward gate) but arm 17
declines (backward half is not a gate), for every `w`/`rec`. -/

/-- One-sided invariant gate element: comparison forward, gate backward.  (The
    `shrHeadVt` forward half glued to the `shrGateVt` backward half.)  The forward
    covariant half is a plain `Subtype-SharedBorrow` comparison; the backward half
    is the `Subtype-SharedBorrow-Dead-Right` gate. -/
def oneSidedVt (Z : Value) :
    SubtypeVT E Δ Γ .invariant (.shrBorrow none Z) (.shrBorrow none Z) :=
  SubtypeVT.invariant
    (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
      rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))
    (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
      (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
      (Compat.refl rfl))

/-- The one-sided single chain. -/
def oneSidedChain (Z : Value) :
    GenChain E Δ Γ .invariant (.shrBorrow none Z) (.shrBorrow none Z) :=
  GenChain.single (Gen.base (oneSidedVt (Δ := Δ) (Γ := Γ) Z))

/-- ⭐ The one-sided single IS in the repaired gate block (its **backward** half is
    a gate). -/
theorem oneSided_gateBlockCov (Z : Value) :
    (oneSidedChain (Δ := Δ) (Γ := Γ) Z).GateBlockCov :=
  (gateBlockCov_invariant_single _).mpr (Or.inr (by rfl))

/-- ⭐ It is `IsSingle` in shape (it is its own normal form). -/
theorem oneSided_isSingle_shape (Z : Value) :
    ∃ g, (oneSidedChain (Δ := Δ) (Γ := Γ) Z) = GenChain.single g :=
  ⟨_, rfl⟩

/-- The forward covariant half declines (`shrBorrow` comparison — not a gate). -/
theorem oneSided_covHalf_declines (Z : Value) (hD : E.WellFormed) (gc : FrozenGC E Δ)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    GenChain.forgetGateBack? (Γ := Γ) hD gc
      (oneSidedChain (Δ := Δ) (Γ := Γ) Z).covHalf hwa = none := rfl

/-- ⛔⛔ **ARM 17 DECLINES on the one-sided single, for every `w`/`rec`.**  The
    forward covariant half is the `shrBorrow` comparison, whose `asForgetGate?`
    is `none`, so `composeForgetGateInv`'s first reader already fails. -/
theorem oneSided_composeForgetGateInv_none (Z : Value) (hD : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (w : Normalised (oneSidedChain (Δ := Δ) (Γ := Γ) Z))
    (hw : w.1 = oneSidedChain Z)
    (rec : ComposeRec E Δ ((oneSidedChain (Δ := Δ) (Γ := Γ) Z).comp₁,
      (oneSidedChain (Δ := Δ) (Γ := Γ) Z).decl, (oneSidedChain (Δ := Δ) (Γ := Γ) Z).mass)) :
    composeForgetGateInv hD hwa hwb (oneSidedChain (Δ := Δ) (Γ := Γ) Z) w rec = none := by
  simp only [composeForgetGateInv, hw, oneSided_covHalf_declines Z hD _ hwa]

/-- ⛔ **ARM 15 declines** (invariant polarity). -/
theorem oneSided_composeForgetGate_none (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z))
    (w : Normalised (oneSidedChain (Δ := Δ) (Γ := Γ) Z))
    (rec : ComposeRec E Δ ((oneSidedChain (Δ := Δ) (Γ := Γ) Z).comp₁,
      (oneSidedChain (Δ := Δ) (Γ := Γ) Z).decl, (oneSidedChain (Δ := Δ) (Γ := Γ) Z).mass)) :
    composeForgetGate hD hwa (oneSidedChain (Δ := Δ) (Γ := Γ) Z) w rec = none := rfl

/-- ⛔ **ARM 16 declines** (invariant polarity). -/
theorem oneSided_composeForgetGateContra_none (Z : Value) (hD : E.WellFormed)
    (hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (w : Normalised (oneSidedChain (Δ := Δ) (Γ := Γ) Z))
    (rec : ComposeRec E Δ ((oneSidedChain (Δ := Δ) (Γ := Γ) Z).comp₁,
      (oneSidedChain (Δ := Δ) (Γ := Γ) Z).decl, (oneSidedChain (Δ := Δ) (Γ := Γ) Z).mass)) :
    composeForgetGateContra hD hwb (oneSidedChain (Δ := Δ) (Γ := Γ) Z) w rec = none := rfl

/-- ⛔ **ARM 19 declines** — structurally blind at length one
    (`asLoanCancelBlk?_single_eq_none`). -/
theorem oneSided_asLoanCancelBlk_none (Z : Value) :
    GenChain.asLoanCancelBlk? (oneSidedChain (Δ := Δ) (Γ := Γ) Z) = none :=
  GenChain.asLoanCancelBlk?_single_eq_none _

/-! ## §4 — ⭐ THE ADMIT-AND-SERVE FORM: what block 2′ CAN be served on

The provable serving lemma splits block 2′ into what the arms actually cover.
Covariant is `block2_served`; contravariant is vacuous (§1); invariant is served
exactly when **both** halves fire (arm 17), which is a genuine ADDED hypothesis
over `GateBlockCov` (a disjunction). -/

/-- ⭐⭐ **Block 2′ invariant sub-case, SERVED with the both-halves hypothesis.**
    Given both covariant halves' `forgetGateBack?` fire, arm 17 covers the state,
    for every `rec` — via `GateBlockServe.composeForgetGateInv_invariant_isSome_iff`.
    ⚠ `both-halves` is the added hypothesis; `GateBlockCov` (fwd ∨ bwd) does not
    imply it (§3). -/
theorem block2'_invariant_served_of_both {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h1 : (GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
        w.1.covHalf hwa).isSome = true)
    (h2 : (GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
        w.1.reverse.covHalf hwb).isSome = true) :
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true :=
  (GateBlockServe.composeForgetGateInv_invariant_isSome_iff hD hwa hwb c w rec).mpr ⟨h1, h2⟩

end Block2Seam
end BorrowCheck.BC

/-! ## §5 — GENERATED AUDIT — scope BY FILE PATH; validate on the WRAPPING control. -/

section Audit
#print axioms BorrowCheck.BC.Block2Seam.gateBlockCov_contravariant
#print axioms BorrowCheck.BC.Block2Seam.not_gateBlockCov_of_contravariant_single
#print axioms BorrowCheck.BC.Block2Seam.gateBlockCov_invariant_single
#print axioms BorrowCheck.BC.Block2Seam.oneSidedVt
#print axioms BorrowCheck.BC.Block2Seam.oneSidedChain
#print axioms BorrowCheck.BC.Block2Seam.oneSided_gateBlockCov
#print axioms BorrowCheck.BC.Block2Seam.oneSided_isSingle_shape
#print axioms BorrowCheck.BC.Block2Seam.oneSided_covHalf_declines
#print axioms BorrowCheck.BC.Block2Seam.oneSided_composeForgetGateInv_none
#print axioms BorrowCheck.BC.Block2Seam.oneSided_composeForgetGate_none
#print axioms BorrowCheck.BC.Block2Seam.oneSided_composeForgetGateContra_none
#print axioms BorrowCheck.BC.Block2Seam.oneSided_asLoanCancelBlk_none
#print axioms BorrowCheck.BC.Block2Seam.block2'_invariant_served_of_both
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
