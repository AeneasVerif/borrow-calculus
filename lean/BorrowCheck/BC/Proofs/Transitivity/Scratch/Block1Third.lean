/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Third — laneThird.

  ⭐⭐⭐ **Positive structural characterisation of `Block1Split3.Third`.**

  `Third s := ¬ Block1Empty.blockView s ∧ ¬ s.w.1.AllElemBlkFlip` is defined
  *negatively* (via `em` on `AllElemBlkFlip`).  This module turns that negation
  into a **positive** structural statement:

    `Third s  ↔  s.w.1` has (i) a **blind** element — read by NONE of the fifteen
    shipped element views and NOT an invariant gate (`¬ Gen.HasElemViewQ`), AND
    (ii) a **non-block** element — not a `subst`@`.mutBorrow` block even under one
    `flip` (`Gen.isBlkFlip = false`).

  ⭐ Because a bare `subst`@`.mutBorrow` block is itself blind
  (`ViewedNoBlk.elem_hasElemViewQ_of_noBlock` excludes it explicitly) yet IS a
  flip-block, and a viewed non-block element supplies (ii) but not (i), `Third`
  is exactly the **MIXED / interior residue**: a chain that is neither uniformly
  viewable (so `blockView` fails) nor uniformly a flip-block (so the 21st arm's
  `AllElemBlkFlip` leg declines).  This matches the session-wide structural
  result — *arms serve only end-gates of UNIFORM chains; they decline at flipped,
  interior and mixed positions.*

  ⚠ **NON-VACUOUS.**  `MixedBorrowReach.reachedChain` — the reachable, `NoBlock`,
  `¬ AllElemViewQ` uniform `base(invariant (mutBorrowDeadRight)(mutBorrow-congr))`
  chain — satisfies BOTH conjuncts (§3), so `Third` cannot be discharged by
  vacuity.  Its serving arm is `MutBorrowGateArm.composeMutBorrowGateInvMirror`
  (the one-sided gate/congruence invariant arm, already built axiom-clean) — but
  that arm is NOT in `Block1CoveredPlus.coveredPlus` yet, and the firing lemma
  (arm fires on every `Third` witness) is OPEN.  See `reports/report-laneThird-third-leg.md`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Split3
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MixedBorrowReach

namespace BorrowCheck.BC
namespace Block1Third

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! # §1 — the two positive existential witnesses over a chain -/

/-- **Some element of the chain is BLIND** — read by none of the fifteen shipped
    element views and not an invariant gate (`¬ Gen.HasElemViewQ`).  This is the
    exact negation-witness of `GenChain.AllElemViewQ`. -/
def GenChain.HasBlindElem :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.NoRefl → Prop
  | _, _, .single g, hnr => ¬ Gen.HasElemViewQ g hnr
  | _, _, .cons g t, hnr =>
      ¬ Gen.HasElemViewQ g hnr.1 ∨ GenChain.HasBlindElem t hnr.2

/-- **Some element of the chain is NOT a (flip-)block** (`Gen.isBlkFlip = false`).
    The exact negation-witness of `GenChain.AllElemBlkFlip`. -/
def GenChain.HasNonBlkFlipElem :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.isBlkFlip = false
  | _, _, .cons g t => g.isBlkFlip = false ∨ GenChain.HasNonBlkFlipElem t

/-! # §2 — the extraction theorems: negation of `All` ⟺ the existential witness -/

/-- ✅ `HasBlindElem → ¬ AllElemViewQ` (constructive direction). -/
theorem not_allElemViewQ_of_hasBlindElem :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
      GenChain.HasBlindElem c hnr → ¬ c.AllElemViewQ hnr
  | _, _, .single _, _, hb => hb
  | _, _, .cons _ t, hnr, hb => by
      simp only [GenChain.AllElemViewQ]
      rcases hb with hb | hb
      · exact fun h => hb h.1
      · exact fun h => not_allElemViewQ_of_hasBlindElem t hnr.2 hb h.2

/-- ✅ `¬ AllElemViewQ → HasBlindElem` (classical direction). -/
theorem hasBlindElem_of_not_allElemViewQ :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
      ¬ c.AllElemViewQ hnr → GenChain.HasBlindElem c hnr
  | _, _, .single _, _, h => h
  | _, _, .cons _ t, hnr, h => by
      simp only [GenChain.AllElemViewQ] at h
      rcases Classical.em (Gen.HasElemViewQ _ hnr.1) with hg | hg
      · exact Or.inr (hasBlindElem_of_not_allElemViewQ t hnr.2 (fun ht => h ⟨hg, ht⟩))
      · exact Or.inl hg

/-- ⭐ `HasBlindElem ⟺ ¬ AllElemViewQ`. -/
theorem hasBlindElem_iff_not_allElemViewQ
    {a b : Value} (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl) :
    GenChain.HasBlindElem c hnr ↔ ¬ c.AllElemViewQ hnr :=
  ⟨not_allElemViewQ_of_hasBlindElem c hnr, hasBlindElem_of_not_allElemViewQ c hnr⟩

/-- ✅ `HasNonBlkFlipElem → ¬ AllElemBlkFlip` (constructive direction). -/
theorem not_allElemBlkFlip_of_hasNonBlkFlipElem :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
      GenChain.HasNonBlkFlipElem c → ¬ c.AllElemBlkFlip
  | _, _, .single g, hb => by
      have hb' : g.isBlkFlip = false := hb
      intro h
      have h' : g.isBlkFlip = true := h
      rw [hb'] at h'
      exact Bool.noConfusion h'
  | _, _, .cons g t, hb => by
      intro h
      have h' : g.isBlkFlip = true ∧ t.AllElemBlkFlip := h
      rcases (hb : g.isBlkFlip = false ∨ GenChain.HasNonBlkFlipElem t) with hb | hb
      · rw [hb] at h'; exact Bool.noConfusion h'.1
      · exact not_allElemBlkFlip_of_hasNonBlkFlipElem t hb h'.2

/-- ✅ `¬ AllElemBlkFlip → HasNonBlkFlipElem` (classical direction). -/
theorem hasNonBlkFlipElem_of_not_allElemBlkFlip :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
      ¬ c.AllElemBlkFlip → GenChain.HasNonBlkFlipElem c
  | _, _, .single g, h => by
      show g.isBlkFlip = false
      cases hbf : g.isBlkFlip with
      | false => rfl
      | true => exact absurd (show (GenChain.single g).AllElemBlkFlip from hbf) h
  | _, _, .cons g t, h => by
      show g.isBlkFlip = false ∨ GenChain.HasNonBlkFlipElem t
      cases hbf : g.isBlkFlip with
      | false => exact Or.inl rfl
      | true =>
          refine Or.inr (hasNonBlkFlipElem_of_not_allElemBlkFlip t ?_)
          intro ht
          exact h (show (GenChain.cons g t).AllElemBlkFlip from ⟨hbf, ht⟩)

/-- ⭐ `HasNonBlkFlipElem ⟺ ¬ AllElemBlkFlip`. -/
theorem hasNonBlkFlipElem_iff_not_allElemBlkFlip
    {a b : Value} (c : GenChain D Δ Γ p a b) :
    GenChain.HasNonBlkFlipElem c ↔ ¬ c.AllElemBlkFlip :=
  ⟨not_allElemBlkFlip_of_hasNonBlkFlipElem c, hasNonBlkFlipElem_of_not_allElemBlkFlip c⟩

/-! # §3 — the positive characterisation of `Third` -/

/-- ⭐⭐⭐ **THE POSITIVE CHARACTERISATION.**  `Third s` holds iff the normalised
    chain `s.w.1` carries a **blind** element AND a **non-block** element. -/
theorem third_iff (s : AdmittedState D Δ) :
    Block1Split3.Third s ↔
      (GenChain.HasBlindElem s.w.1 s.w.2.2.2.1 ∧ GenChain.HasNonBlkFlipElem s.w.1) := by
  unfold Block1Split3.Third Block1Empty.blockView
  rw [hasBlindElem_iff_not_allElemViewQ, hasNonBlkFlipElem_iff_not_allElemBlkFlip]

/-! # §4 — ⚠ NON-VACUITY: a reachable chain lands in the Third residue

  `MixedBorrowReach.reachedChain P` is the reachable, `NoBlock`, `¬ AllElemViewQ`
  uniform `base(invariant (mutBorrowDeadRight)(mutBorrow-congruence))` chain.  Its
  head element is BOTH blind (`mixed_head_not_hasElemViewQ`) and a non-block
  (`.base`, so `asMutBorrowBlk?` = `none`, hence `isBlkFlip = false`).  So the
  chain satisfies both Third witnesses — the residue is genuinely inhabited by a
  reachable chain, and `Third` is NOT vacuous. -/

/-- The head `base(mixedVT)` element is a non-block: `isBlkFlip = false`. -/
theorem mixed_head_isBlkFlip_false (P : Value) :
    (Gen.base (MixedBorrowReach.mixedVT (Δ := Δ) (Γ := Γ) P)).isBlkFlip = false := by
  have h := MixedBorrowReach.mixed_head_not_hasElemView (Δ := Δ) (Γ := Γ) P rfl
  by_contra hbf
  rw [Bool.not_eq_false] at hbf
  apply h
  have hb : (Gen.base (MixedBorrowReach.mixedVT (Δ := Δ) (Γ := Γ) P)).asMutBorrowB?.isSome = true := by
    simpa only [Gen.isBlkFlip, Gen.asMutBorrowBlk?, Option.isSome_map] using hbf
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))

/-- `reachedChain` is `NoRefl` — both elements have `isRefl? = none`. -/
theorem reachedChain_noRefl (P : Value) :
    (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P).NoRefl :=
  ⟨MixedBorrowReach.mixed_head_isRefl_none P, MixedBorrowReach.mixed_head_isRefl_none P⟩

/-- ⚠ **The reachable chain carries a blind element** — so `¬ AllElemViewQ`. -/
theorem reachedChain_hasBlindElem (P : Value) :
    GenChain.HasBlindElem (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P)
      (reachedChain_noRefl P) :=
  Or.inl (MixedBorrowReach.mixed_head_not_hasElemViewQ P
    (MixedBorrowReach.mixed_head_isRefl_none P))

/-- ⚠ **The reachable chain carries a non-block element** — so `¬ AllElemBlkFlip`. -/
theorem reachedChain_hasNonBlkFlipElem (P : Value) :
    GenChain.HasNonBlkFlipElem (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P) :=
  Or.inl (mixed_head_isBlkFlip_false P)

/-- ⚠⚠⚠ **THE RESIDUE IS NON-VACUOUS.**  The reachable mixed chain satisfies BOTH
    positive Third witnesses (blind element ∧ non-block element).  Any state whose
    normalised chain is this chain lies in `Third` — it cannot be discharged by
    vacuity.  ⛔ The remaining obligation is therefore to SERVE it (see report):
    `MutBorrowGateArm.composeMutBorrowGateInvMirror` is the built arm, not yet in
    `coveredPlus`, with an OPEN firing lemma. -/
theorem reachedChain_third_witnesses (P : Value) :
    GenChain.HasBlindElem (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P)
        (reachedChain_noRefl P)
      ∧ GenChain.HasNonBlkFlipElem (MixedBorrowReach.reachedChain (Δ := Δ) (Γ := Γ) P) :=
  ⟨reachedChain_hasBlindElem P, reachedChain_hasNonBlkFlipElem P⟩

end Block1Third
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Third.hasBlindElem_iff_not_allElemViewQ
#print axioms BorrowCheck.BC.Block1Third.hasNonBlkFlipElem_iff_not_allElemBlkFlip
#print axioms BorrowCheck.BC.Block1Third.third_iff
#print axioms BorrowCheck.BC.Block1Third.mixed_head_isBlkFlip_false
#print axioms BorrowCheck.BC.Block1Third.reachedChain_third_witnesses
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
