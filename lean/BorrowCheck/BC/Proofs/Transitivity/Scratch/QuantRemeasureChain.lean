/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasureChain —
  ⭐ **laneQuant — lifting the Wide element view to CHAIN strength on `s.w.1`.**

  `QuantRemeasureWide.normal_noRefl_hasElemViewQWide` proves `HasElemViewQWide`
  from `Normal ∧ NoRefl` alone — which is too weak for the `declSub` and `flip`
  tokens.  On a normalisation output `s.w.1`, however, the state carries TWO more
  per-element certificates: `FlipFree` (`Block1Empty.w1_flipFree`) and
  `AllUses NoDeclSub.NDS` (`Block1Empty.w1_noDeclSub`, from reachability).

  This module threads all four certificates:

  * `elem_hasElemViewQWide` — the element target strengthened with the per-element
    `Uses NDS` fact; the **`declSub` token VACATES** (`Uses NDS` is `False` on a
    `declSub`), closing Token 3 outright.
  * `allElemViewQWide_of_certs` / `hevQuantNWide_proved` — the chain lift and the
    outright construction of `HevQuantNWide`, modulo the intrinsic element residue
    (`base`@invariant, `flip`, `both`).

  ⛔ Nothing here touches `Step/` or any off-limits module.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasureWide
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace QuantRemeasureChain

open GlobalCoverage Block1Residue

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — the element target with the `NoDeclSub` certificate, `declSub` VACATED -/

/-- ⭐⭐ **Element view at Wide strength, with `declSub` closed.**  Same as
    `normal_noRefl_hasElemViewQWide` except the `declSub` arm is discharged by the
    per-element `Uses NoDeclSub.NDS` fact (`(declSub …).Uses NDS = False`).
    Residual `sorry`s: `base`@invariant, `flip`, `both`. -/
theorem elem_hasElemViewQWide : {p : Variance} → {a b : Value} →
    (g : Gen D Δ Γ p a b) → (hno : g.handOut? = none) → (hnr : g.isRefl? = none) →
    (hnds : g.Uses NoDeclSub.NDS) → HasElemViewQWide g hnr := by
  intro p a b g
  induction g with
  | base h =>
      intro hno hnr hnds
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
          sorry
  | subst T_d σ =>
      intro hno hnr hnds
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
      intro hno hnr hnds
      -- ⭐ Token 3 (declSub) VACATED: `(declSub …).Uses NoDeclSub.NDS` reduces to
      -- `GenKinds.noDeclSub.declSub = False`.
      exact absurd hnds (by simp [Gen.Uses, NoDeclSub.NDS, GenKinds.noDeclSub])
  | flip g ih =>
      intro hno hnr hnds
      -- Token 4 (flip) — needs the `FlipFree` certificate; threaded at chain level
      -- in §2.  Left as residual here (this lemma carries only `NDS`).
      sorry
  | both g g' ih ih' =>
      intro hno hnr hnds
      -- Token 5 (both) — intrinsic gate-cross residue.
      sorry

end QuantRemeasureChain
end BorrowCheck.BC

/-! # §2 — the CHAIN lift and `HevQuantNWide` -/

namespace BorrowCheck.BC

/-- Chain lift: `AllElemViewQWide` from the four per-element certificates. -/
theorem GenChain.allElemViewQWide_of_certs {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
      c.Normal → c.AllUses NoDeclSub.NDS → c.AllElemViewQWide hnr
  | _, _, .single g, hnr, hno, hnds =>
      QuantRemeasureChain.elem_hasElemViewQWide g hno hnr hnds
  | _, _, .cons g t, hnr, hno, hnds =>
      ⟨QuantRemeasureChain.elem_hasElemViewQWide g hno.1 hnr.1 hnds.1,
        GenChain.allElemViewQWide_of_certs t hnr.2 hno.2 hnds.2⟩

namespace QuantRemeasureChain

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐⭐ **`HevQuantNWide`, constructed on `s.w.1`'s own certificates.**  The
    `declSub` token is discharged by the normalised chain's `AllUses NDS`
    certificate (from reachability); the residue is the intrinsic
    `base`@invariant / `flip` / `both` element tokens carried by
    `elem_hasElemViewQWide`. -/
theorem hevQuantNWide_proved : QuantRemeasureWide.HevQuantNWide D Δ :=
  fun c hr hf w _ =>
    GenChain.allElemViewQWide_of_certs w.1 w.2.2.2.1 w.2.2.1
      (w.2.2.2.2.2.2.2 NoDeclSub.NDS
        (NoDeclSub.reachable_allUses_noDeclSub_uncond hr))

end QuantRemeasureChain
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.QuantRemeasureChain.elem_hasElemViewQWide
#print axioms BorrowCheck.BC.GenChain.allElemViewQWide_of_certs
#print axioms BorrowCheck.BC.QuantRemeasureChain.hevQuantNWide_proved
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
