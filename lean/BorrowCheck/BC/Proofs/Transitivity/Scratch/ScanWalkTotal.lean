import BorrowCheck.BC.Proofs.Transitivity.Scratch.HgateAttack

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ScanWalkTotal —
  **the scan-walk totality lemma: the last piece of `Hgate` (H3).**

  `HgateAttack` reduced `GatedGuardResidual` at arbitrary polarity to `hT` modulo one
  named obligation: the contravariant instance
  `hcontra : GatedGuardResidual D Δ Γ .contravariant hD`.

  This module DISCHARGES that obligation.  Its core is the scan-walk totality lemma
  `mutLoanRightForgetFrontScanWalk?_isSome` (proved at §1 below, `:62ff`) — the
  contravariant analogue of the covariant walk totality that `hT` supplies — plus
  `headIsGated` routing and `asMutLoanRight?`-none-at-contravariant.  It yields the
  OUTRIGHT `hT → Hgate` at arbitrary polarity (`gatedGuardResidual_of_hT`, no `hcontra`).

  ⚠ INTERFACE NOTE (2026-08-23): the `hT` consumed here is the ORIGINAL
  `Coverage.ForgetBackTotalOn`, which is REFUTED as a statement.  The provable object is
  `ForgetTotalBudget.ForgetBackBudgetTotalOn₃`, but it does NOT yet supply this leaf: the
  `₃` outer walk (threading the per-step `hf`-inclusive `MLe` via `ForgetOutputBound`) is
  unbuilt and depends on the unlanded GC-recursion conservation.  See report §46.  Do NOT
  repoint `hT` to `₃` until that bridge exists.

  Created by the supervisor and pre-registered in the `Scratch` aggregator
  so that the owning agent never has to edit `Scratch.lean` (a shared file).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace ScanWalkTotal

open BorrowCheck.BC
open Assembly

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- `asMutLoanRightFirst?` on a `single` whose element is not a `mutLoanRight`
    head is `none`. -/
theorem first_single_none {a b : Value} (g : Gen D Δ Γ .contravariant a b)
    (hg : g.asMutLoanRightFirst? = none) :
    GenChain.asMutLoanRightFirst? (GenChain.single g) = none := by
  simp only [GenChain.asMutLoanRightFirst?, hg]

/-- **The scanning view, on a `cons` whose HEAD is not a `mutLoanRight` head,
    fires only if it fires on the TAIL.**  This is the monotone core of the scan:
    when the head declines (`hg`), the only way the scan answers `some` is through
    its new deeper arm, which requires the tail's scan to answer `some`. -/
theorem scan_cons_none_imp_tail {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (t : GenChain D Δ Γ .contravariant m b)
    (hg : g.asMutLoanRightFirst? = none)
    (h : (GenChain.asMutLoanRightFirstScan? (GenChain.cons g t)).isSome = true) :
    (GenChain.asMutLoanRightFirstScan? t).isSome = true := by
  cases hst : GenChain.asMutLoanRightFirstScan? t with
  | some wt => rfl
  | none =>
      exfalso
      simp only [GenChain.asMutLoanRightFirstScan?] at h
      split at h
      · split at h
        · rename_i hgb hsc
          rw [hst] at hsc
          exact absurd hsc (by simp)
        · exact absurd h (by simp)
      · rename_i w hgs
        rw [hg] at hgs
        exact absurd hgs (by simp)

/-- ⭐⭐ **THE SCAN-WALK TOTALITY LEMMA.**  The contravariant analogue of
    `GenChain.mutLoanRightForgetWalk?_isSome`: whenever the scanning view fires on
    a contravariant chain, the scanning forget-front walk answers `some` — under
    the SAME `hT = Coverage.ForgetBackTotalOn allBase` at the SAME fixed budget
    `gc` (the walk never rebuilds `gc`; see report §21).

    This is the last piece of the contravariant residual `hcontra`, at PARITY with
    the covariant side. -/
theorem mutLoanRightForgetFrontScanWalk?_isSome (gc : FrozenGC D Δ)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase)) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .contravariant a b),
      (GenChain.asMutLoanRightFirstScan? c).isSome = true →
      (GenChain.mutLoanRightForgetFrontScanWalk? gc c).isSome = true
  | _, _, .single g, h => by
      show (match g.asMutLoanRightFirst? with
        | none => none
        | some w => some w.2.2.2.2.1).isSome = true
      split
      · rename_i hg
        rw [ContraScan.scan_single_eq, first_single_none g hg] at h
        exact absurd h (by simp)
      · rfl
  | _, _, .cons g t, h => by
      show (match g.asMutLoanRightFirst? with
        | none => GenChain.mutLoanRightForgetFrontScanWalk? gc t
        | some w => GenChain.forgetFrontWalkOr? gc t w.2.2.2.2.1).isSome = true
      split
      · rename_i hg
        exact mutLoanRightForgetFrontScanWalk?_isSome gc hT t
          (scan_cons_none_imp_tail g t hg h)
      · rename_i w hg
        exact GenChain.forgetFrontWalkOr?_isSome_allBase gc hT t w.2.2.2.2.1

section Audit
#print axioms ScanWalkTotal.mutLoanRightForgetFrontScanWalk?_isSome
end Audit

/-! ## §2 — the contravariant "none" element facts (general, any `g`) -/

/-- `asMutLoanRightLast?` (a covariant END view) is `none` on every contravariant
    element. -/
theorem contra_asMutLoanRightLast?_none {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .contravariant) :
    g.asMutLoanRightLast? = none := by
  cases g with
  | base h => subst hp; cases h with | contravariant h₀ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- `asForgetGate?` (a covariant END view) is `none` on every contravariant
    element. -/
theorem contra_asForgetGate?_none {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .contravariant) :
    g.asForgetGate? = none := by
  cases g with
  | base h => subst hp; cases h with | contravariant h₀ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- `GenChain.asMutLoanRight?` (built from `asMutLoanRightLast?`) is `none` on
    every contravariant chain. -/
theorem contra_asMutLoanRight?_none :
    ∀ {a b : Value} (c : GenChain D Δ Γ .contravariant a b),
      GenChain.asMutLoanRight? c = none
  | _, _, .single g => by
      simp only [GenChain.asMutLoanRight?, contra_asMutLoanRightLast?_none g rfl]
  | _, _, .cons g t => by
      simp only [GenChain.asMutLoanRight?, contra_asMutLoanRight?_none t,
        contra_asMutLoanRightLast?_none g rfl]

section Audit2
#print axioms ScanWalkTotal.contra_asMutLoanRightLast?_none
#print axioms ScanWalkTotal.contra_asForgetGate?_none
#print axioms ScanWalkTotal.contra_asMutLoanRight?_none
end Audit2

/-! ## §3 — arm firers: view/walk `isSome` ⇒ arm fires -/

/-- `composeMutLoanRightContra` fires whenever the SCANNING view fires (the
    scan-walk half is supplied by `mutLoanRightForgetFrontScanWalk?_isSome` under
    `hT`). -/
theorem composeMutLoanRightContra_of_scan {a b : Value}
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .contravariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hscan : (GenChain.asMutLoanRightFirstScan? w.1).isSome = true) :
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true :=
  GlobalCoverage.composeMutLoanRightContra_isSome_of_view_of_walk hwa hwb c hr hf w rec
    (mutLoanRightForgetFrontScanWalk?_isSome ⟨(c.comp₁, c.decl, c.mass), rec⟩ hT w.1 hscan)
    hscan

/-- `composeForgetGateContra` fires whenever the forget-gate FRONT walk answers
    `some` on `w.1`. -/
theorem composeForgetGateContra_of_fw {a b : Value} (hD : D.WellFormed)
    (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .contravariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hfw : (GenChain.forgetGateFrontWalk? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
            w.1 hwb).isSome = true) :
    (composeForgetGateContra hD hwb c w rec).isSome = true := by
  show (match GenChain.forgetGateFrontWalk? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
      w.1 hwb with
    | none => none
    | some v => some (v.1 v.2 (Compat.refl rfl))).isSome = true
  split
  · rename_i h; rw [h] at hfw; exact absurd hfw (by simp)
  · rfl

/-! ## §4 — the contravariant residual, closed modulo `hT` -/

/-- ⭐⭐⭐ **`GatedGuardResidual` at `.contravariant`, PROVED modulo `hT`.**  The
    marker `gatedAtClaimedEnd ∨ asMutLoanRight?.isSome` at contravariant is
    `(headIsGated ∨ asMutLoanRightFirstScan?.isSome) ∨ asMutLoanRight?.isSome`.
    The last disjunct is impossible (`contra_asMutLoanRight?_none`); the scan
    disjunct routes to `composeMutLoanRightContra` (via the scan-walk totality
    lemma); and `headIsGated` — `Gen.IsGated` of the FIRST element — splits four
    ways: `asMutLoanRightLast?`/`asForgetGate?` are impossible at contravariant,
    `asMutLoanRightFirst?` reduces to the scan route (the scan sees the head),
    and `asForgetGateFirst?` routes to `composeForgetGateContra`. -/
theorem gatedGuardResidual_contra_of_hT (hD : D.WellFormed)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase)) :
    GatedGuardResidual D Δ Γ .contravariant hD := by
  intro a b hwa hwb c hr hf w rec hmark
  rcases hmark with hgate | hmr
  · rcases (hgate : w.1.headIsGated ∨
        (GenChain.asMutLoanRightFirstScan? w.1).isSome = true) with hhead | hscan
    · -- headIsGated: route Gen.IsGated of the first element
      cases hw1 : w.1 with
      | single g =>
          rw [hw1] at hhead
          rcases hhead with h | h | h | h
          · rw [contra_asMutLoanRightLast?_none g rfl] at h; exact absurd h (by simp)
          · rw [contra_asForgetGate?_none g rfl] at h; exact absurd h (by simp)
          · -- asForgetGateFirst? → composeForgetGateContra
            refine Or.inr (Or.inr (Or.inr (Or.inl
              (composeForgetGateContra_of_fw hD hwb c w rec ?_))))
            rw [hw1]; exact h
          · -- asMutLoanRightFirst? → scan route
            refine Or.inr (Or.inl (composeMutLoanRightContra_of_scan hT hwa hwb
              c hr hf w rec ?_))
            rw [hw1, ContraScan.scan_single_eq]
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
            simp only [GenChain.asMutLoanRightFirst?, hv, Option.isSome_some]
      | cons g t =>
          rw [hw1] at hhead
          rcases hhead with h | h | h | h
          · rw [contra_asMutLoanRightLast?_none g rfl] at h; exact absurd h (by simp)
          · rw [contra_asForgetGate?_none g rfl] at h; exact absurd h (by simp)
          · refine Or.inr (Or.inr (Or.inr (Or.inl
              (composeForgetGateContra_of_fw hD hwb c w rec ?_))))
            rw [hw1]
            exact GenChain.forgetGateFrontWalk?_isSome hD
              ⟨(c.comp₁, c.decl, c.mass), rec⟩ hT g t hwb h
          · refine Or.inr (Or.inl (composeMutLoanRightContra_of_scan hT hwa hwb
              c hr hf w rec ?_))
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
            rw [hw1, ContraScan.scan_cons_head_gate_eq g t v hv]
            simp only [GenChain.asMutLoanRightFirst?, hv, Option.isSome_some]
    · exact Or.inr (Or.inl (composeMutLoanRightContra_of_scan hT hwa hwb
        c hr hf w rec hscan))
  · rw [contra_asMutLoanRight?_none w.1] at hmr; exact absurd hmr (by simp)

section Audit3
#print axioms ScanWalkTotal.gatedGuardResidual_contra_of_hT
end Audit3

/-- ⭐⭐⭐⭐ **`hT → Hgate` at arbitrary polarity, OUTRIGHT — no `hcontra`.**
    The contravariant obligation that `HgateAttack.gatedGuardResidual_of_hT` left
    open is now discharged by `gatedGuardResidual_contra_of_hT`.  Combined with
    the covariant reduction and the free invariant win, `GatedGuardResidual` at
    ANY polarity is now a function of `hT` alone. -/
theorem gatedGuardResidual_of_hT {p : Variance} (hD : D.WellFormed)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase)) :
    GatedGuardResidual D Δ Γ p hD :=
  HgateAttack.gatedGuardResidual_of_cov_contra hD
    (HgateAttack.gatedGuardResidual_cov_of_hT hD hT)
    (gatedGuardResidual_contra_of_hT hD hT)

section Audit4
#print axioms ScanWalkTotal.gatedGuardResidual_of_hT
end Audit4

end ScanWalkTotal
end BorrowCheck.BC
