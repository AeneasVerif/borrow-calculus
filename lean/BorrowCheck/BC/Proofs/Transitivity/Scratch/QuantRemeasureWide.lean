/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasureWide —
  ⭐ **laneQuant — the Wider-`V` re-instantiation of the block-1 element view.**

  `PinParametric.trans_of_sharpened_serving` proves the sharpened headline
  `HevQuantN ∧ Hserve ∧ H4RResidue ∧ GapInvConsResidue ⟹ Subtype.trans` for an
  **arbitrary** viewing predicate `V : AdmittedState → Prop`, with `V` entering
  only through the four residual obligations' own `V`-hypotheses.  So a pin change
  is a one-theorem re-instantiation.

  This module supplies the PRODUCER half at the **Wide** pin — the element view
  `Block1Residue.HasElemViewQWide` that additionally reads `asMutBorrowBlk?`:

  * `normal_noRefl_hasElemViewQWide` — the elementwise target at the Wide view,
    with the `subst`@`.mutBorrow` token (`laneQuant` Token 2) **DISCHARGED** (the
    shipped `asMutBorrowB?` declines it but `asMutBorrowBlk?` fires, `rfl`).
  * `AllElemViewQWide` / `blockViewWide` / `HevQuantNWide` — the chain- and
    state-level lifts, and `trans_of_wide_residual`, the re-instantiation of the
    parametric spine at `V := blockViewWide`, sorry-free (hypothesis threading) —
    demonstrating the pin change costs one instantiation on the producer end.

  ⚠ The remaining element tokens (base@invariant, declSub, flip, `both` residual)
  are **not** helped by the `asMutBorrowBlk?` disjunct at element strength; declSub
  and flip-base-gate are vacated at the CHAIN level on `s.w.1` by the `noDeclSub`
  and `FlipFree` certificates (`Block1Empty.w1_noDeclSub`, `w1_flipFree`), not here.

  ⛔ Nothing here touches `Step/` or any off-limits module.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasure
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Residue
import BorrowCheck.BC.Proofs.Transitivity.Scratch.PinParametric

namespace BorrowCheck.BC
namespace QuantRemeasureWide

open GlobalCoverage Block1Residue

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — the elementwise target at the WIDE view, with Token 2 discharged -/

/-- ⭐⭐ **THE RE-MEASUREMENT AT THE WIDE PIN.**  Every element of a `Normal`,
    `NoRefl` chain is read by `HasElemViewQWide` — and the `subst`@`.mutBorrow`
    token that the shipped `HasElemViewQ` cannot read is **CLOSED** here, by the
    `asMutBorrowBlk?` disjunct (`Or.inr rfl`).

    Residual `sorry`s (4, down from 5): `base`@invariant, `declSub`, `flip`, and
    the `both` gate-cross — identical to the narrow `normal_noRefl_hasElemViewQ`
    minus Token 2. -/
theorem normal_noRefl_hasElemViewQWide : {p : Variance} → {a b : Value} →
    (g : Gen D Δ Γ p a b) → (hno : g.handOut? = none) → (hnr : g.isRefl? = none) →
    HasElemViewQWide g hnr := by
  intro p a b g
  induction g with
  | base h =>
      intro hno hnr
      cases h with
      | covariant h₀ =>
          exact hasElemViewQWide_of_hasElemViewQ
            (ViewFiresBridge.hasElemViewQ_of_viewFires15 _ hnr
              (Coverage.viewFires15_base_covariant h₀ hnr))
      | contravariant h₀ =>
          exact hasElemViewQWide_of_hasElemViewQ
            (ViewFiresBridge.hasElemViewQ_of_viewFires15 _ hnr
              (Coverage.viewFires15_base_contravariant h₀ hnr))
      | invariant h₀ h₁ =>
          -- Token 1 (base@invariant) — unchanged by the Wide disjunct.
          sorry
  | subst T_d σ =>
      intro hno hnr
      -- ⭐ Token 2 (`subst`@`.mutBorrow`) is DISCHARGED: after `elim_handOut`
      -- kills `.var`/`.lit`/`.bot`, the `.mutBorrow` head — which the fifteen
      -- shipped views decline — closes by `Or.inr rfl`
      -- (`asMutBorrowBlk?.isSome = true` on the block, `rfl`); the remaining
      -- seven heads close by the lifted `rfl` injections.
      cases σ <;>
        first
        | (exact (QuantRemeasure.elim_handOut hno rfl).elim)
        | (exact Or.inr rfl)
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inl rfl)))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inl rfl))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
        | (exact hasElemViewQWide_of_hasElemViewQ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
  | declSub T_d σ_c σ_p =>
      intro hno hnr
      -- Token 3 (declSub) — vacuous on `s.w.1` via `Block1Empty.w1_noDeclSub`,
      -- not at element strength.
      sorry
  | flip g ih =>
      intro hno hnr
      -- Token 4 (flip) — `flip`(base-gate) excluded on `s.w.1` by `FlipFree`
      -- (`Block1Empty.w1_flipFree`); `flip`(subst-block) is read by the `…F?`
      -- wrappers.  Not at element strength.
      sorry
  | both g g' ih ih' =>
      intro hno hnr
      -- Token 5 (both) — the narrow file (`QuantRemeasure`) already dispatches
      -- box/tuple/mutLoan/shrLoan congruence + the two vacuous readers; that
      -- partial closure lifts to Wide via `hasElemViewQWide_of_hasElemViewQ`.
      -- The Wide disjunct (`asMutBorrowBlk?`) does not read the `both` node, so
      -- the gate-cross residue is unchanged.  Kept as one residual `sorry` here.
      sorry

end QuantRemeasureWide
end BorrowCheck.BC

/-! # §2 — the chain- and state-level Wide lifts, and the PIN RE-INSTANTIATION -/

namespace BorrowCheck.BC

/-- Chain-level Wide view: every element read by `HasElemViewQWide`. -/
def _root_.BorrowCheck.BC.GenChain.AllElemViewQWide {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.NoRefl → Prop
  | _, _, .single g, hnr => Block1Residue.HasElemViewQWide g hnr
  | _, _, .cons g t, hnr =>
      Block1Residue.HasElemViewQWide g hnr.1 ∧
        BorrowCheck.BC.GenChain.AllElemViewQWide t hnr.2

/-- The narrow chain view implies the Wide one. -/
theorem GenChain.allElemViewQWide_of_allElemViewQ {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
      c.AllElemViewQ hnr → c.AllElemViewQWide hnr
  | _, _, .single _, _, h => Block1Residue.hasElemViewQWide_of_hasElemViewQ h
  | _, _, .cons _ t, hnr, h =>
      ⟨Block1Residue.hasElemViewQWide_of_hasElemViewQ h.1,
        GenChain.allElemViewQWide_of_allElemViewQ t hnr.2 h.2⟩

namespace QuantRemeasureWide

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐ **The Wide state pin.**  `blockView` (`Block1Empty.lean:54`) with the
    element view widened to `HasElemViewQWide`. -/
def blockViewWide (s : AdmittedState D Δ) : Prop :=
  s.w.1.AllElemViewQWide s.w.2.2.2.1

/-- ⭐ **The Wide block-1 obligation.**  `QuantProvider.HevQuantN` at the Wide
    view — the producer target whose `subst`@`.mutBorrow` token is discharged by
    `normal_noRefl_hasElemViewQWide` (the other four `AllElemViewQWide` positions
    are the residue, vacated on `s.w.1` by the `FlipFree`/`noDeclSub`
    certificates for two of them). -/
def HevQuantNWide (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b),
    c.Reachable → c.Fresh → ∀ (w : Normalised c),
      GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) = .inr w →
      w.1.AllElemViewQWide w.2.2.2.1

/-- The narrow obligation implies the Wide one — so `HevQuantN` (once proved)
    serves the Wide pin for free. -/
theorem hevQuantNWide_of_hevQuantN
    (h : QuantProvider.HevQuantN D Δ) : HevQuantNWide D Δ :=
  fun c hr hf w hw =>
    GenChain.allElemViewQWide_of_allElemViewQ w.1 w.2.2.2.1 (h c hr hf w hw)

/-- ⭐ Every admitted state satisfies `blockViewWide` as soon as `HevQuantNWide`
    holds — the Wide analogue of `Block1Empty.blockView_of_hevQuantN`. -/
theorem blockViewWide_of_hevQuantNWide (h : HevQuantNWide D Δ)
    (s : AdmittedState D Δ) : blockViewWide s :=
  h s.c s.hr s.hf s.w s.hw

/-- ⭐ **The Wide first serving lemma `h1`, discharged by emptiness.** -/
theorem covered_of_not_blockViewWide_of_hevQuantNWide
    (h : HevQuantNWide D Δ) (s : AdmittedState D Δ)
    (hnv : ¬ blockViewWide s) : s.Covered :=
  absurd (blockViewWide_of_hevQuantNWide h s) hnv

/-- ⭐⭐⭐ **THE PIN RE-INSTANTIATION — one theorem, sorry-free.**  `Subtype.trans`
    from the four residual obligations stated at the **Wide** pin
    `V := blockViewWide`.  This is `PinParametric.trans_of_sharpened_serving`
    instantiated at the widened view: the entire spine is unchanged, and the pin
    change costs exactly this one instantiation on the producer end (the block-1
    obligation is `HevQuantNWide`, whose `subst`@`.mutBorrow` token is now
    discharged).  ⚠ The three serving obligations are asked of the *widened* `V`,
    i.e. of the newly-viewed states — the consumer's `composeMutBorrowBlk`
    burden that laneH1 owns. -/
theorem trans_of_wide_residual
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, HevQuantNWide D Δ)
    (Hserve : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        blockViewWide s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (HR4 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        blockViewWide s → ¬ s.GateBlockR → ¬ Block1Arm.GapHeadStructural s → s.Covered)
    (HRI : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        blockViewWide s → s.GateDiff → ¬ Block1Arm.GapHeadStructural s →
        (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  PinParametric.trans_of_sharpened_serving (fun {_ _} => blockViewWide)
    (fun s hnv => covered_of_not_blockViewWide_of_hevQuantNWide HQ s hnv)
    (fun s => Hserve s) (fun s => HR4 s) (fun s => HRI s) hD hwa h₀ h₁

end QuantRemeasureWide
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.QuantRemeasureWide.normal_noRefl_hasElemViewQWide
#print axioms BorrowCheck.BC.QuantRemeasureWide.hevQuantNWide_of_hevQuantN
#print axioms BorrowCheck.BC.QuantRemeasureWide.blockViewWide_of_hevQuantNWide
#print axioms BorrowCheck.BC.QuantRemeasureWide.covered_of_not_blockViewWide_of_hevQuantNWide
#print axioms BorrowCheck.BC.QuantRemeasureWide.trans_of_wide_residual
-- positive control (project practice): a known-`sorry`-wrapped theorem must report `sorryAx`.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
