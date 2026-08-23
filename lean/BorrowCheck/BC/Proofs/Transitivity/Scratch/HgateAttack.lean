import BorrowCheck.BC.Proofs.Transitivity.Scratch.Assembly
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole16
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AndRecWall

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HgateAttack —
  **Lane F**: the attack on the `Hgate` (`GatedGuardResidual`) hypothesis of
  `Assembly.globalCoverageA`.

  Created empty by the supervisor and pre-registered in the `Scratch` aggregator
  so that the owning agent never has to edit `Scratch.lean` (a shared file).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace HgateAttack

open Assembly

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-!
  ## Polarity reduction for `GatedGuardResidual`

  `Hole16` settles the gated-guard residual polarity by polarity:
  * `.invariant`     — unconditionally TRUE (vacuous), `Hole16.gatedGuardResidual_inv`;
  * `.covariant`     — TRUE modulo `hT = Coverage.ForgetBackTotalOn allBase` (D9)
                       plus the `And.rec` wall on `composeMutLoanRight`;
  * `.contravariant` — refuted *conditionally* (see the report) — the D22 marker
                       admits a `mutLoanRight` gate at depth ≥ 2 behind a
                       comparison that the head-only arm never reads.

  The theorem below packages the *free* invariant case and reduces the whole
  residual (at an arbitrary polarity `p`) to exactly the two hard polarities, so
  the final assembly lane never has to re-derive the invariant win. -/

/-- **Polarity reduction.**  `GatedGuardResidual` at an arbitrary polarity `p`
    follows from its covariant and contravariant instances; the invariant
    instance is discharged for free by `Hole16.gatedGuardResidual_inv`
    (the marker is unsatisfiable at invariant). -/
theorem gatedGuardResidual_of_cov_contra (hD : D.WellFormed)
    (hcov : GatedGuardResidual D Δ Γ .covariant hD)
    (hcontra : GatedGuardResidual D Δ Γ .contravariant hD) :
    GatedGuardResidual D Δ Γ p hD := by
  cases p with
  | covariant => exact hcov
  | contravariant => exact hcontra
  | invariant => exact Hole16.gatedGuardResidual_inv hD

/-- The invariant instance, re-exported for downstream convenience. -/
theorem gatedGuardResidual_inv (hD : D.WellFormed) :
    GatedGuardResidual D Δ Γ .invariant hD :=
  Hole16.gatedGuardResidual_inv hD

/-! ## Covariant assembly: `hT → GatedGuardResidual … .covariant`

  Two small bridges, then the assembly.  Both bridges avoid the *unprovable*
  direction `HoldsMutLoanRight → asMutLoanRight?.isSome` (which fails on a
  head-only-gated chain): we decompose the marker straight into
  `EndsInGate ∨ asMutLoanRight?.isSome`, and convert the latter to
  `HoldsMutLoanRight` (the provable direction) only to feed the `hT`-driven walk. -/

/-- **Marker decomposition (the good shape).**  `lastIsGated` splits into the two
    END predicates the covariant arms actually consume, but stated with
    `asMutLoanRight?.isSome` (not `HoldsMutLoanRight`), so it is directly usable
    both as the `composeMutLoanRight` view hypothesis and — via
    `holds_of_asMutLoanRight_isSome` — as the walk's `HoldsMutLoanRight`. -/
theorem cov_lastIsGated_to_endsInGate_or_asMutLoanRight :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
      c.lastIsGated →
      GenChain.EndsInGate c ∨ (GenChain.asMutLoanRight? c).isSome = true
  | _, _, .single g, hg => by
      rcases Hole16.cov_isGated_cases g rfl hg with h | h
      · exact Or.inr (GenChain.asMutLoanRight?_isSome_single g h)
      · exact Or.inl h
  | _, _, .cons g t, hg => by
      rcases cov_lastIsGated_to_endsInGate_or_asMutLoanRight t hg with h | h
      · exact Or.inl h
      · exact Or.inr (GenChain.asMutLoanRight?_isSome_cons g t h)

/-- **The provable bridge direction.**  `asMutLoanRight?` firing (it reads the
    LAST gated element) implies `HoldsMutLoanRight` — the walk's hypothesis. -/
theorem holds_of_asMutLoanRight_isSome :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
      (GenChain.asMutLoanRight? c).isSome = true → GenChain.HoldsMutLoanRight c
  | _, _, .single g, h => by
      simp only [GenChain.asMutLoanRight?] at h
      split at h
      · exact absurd h (by simp)
      · rename_i w hc
        show g.asMutLoanRightLast?.isSome = true
        rw [hc]; rfl
  | _, _, .cons g t, h => by
      simp only [GenChain.asMutLoanRight?] at h
      split at h
      · rename_i w ht
        exact Or.inl (holds_of_asMutLoanRight_isSome t (by rw [ht]; rfl))
      · rename_i ht
        split at h
        · rename_i wg wt hg _
          exact Or.inr (by rw [hg]; rfl)
        · exact absurd h (by simp)

/-- ⭐ **The covariant residual reduces to `hT` ALONE.**  Marker
    (`lastIsGated ∨ asMutLoanRight?.isSome`) decomposes into `EndsInGate` (served
    by `composeForgetGate`, `Hole16.cov_composeForgetGate_of_endsInGate`) or
    `asMutLoanRight?.isSome` (served by `composeMutLoanRight`, via the
    now-unblocked `AndRecWall.composeMutLoanRight_isSome_of_view_of_walk` whose
    walk premise is the `hT`-driven `GenChain.mutLoanRightForgetOr?_isSome`).
    Both routes consume `hT` at `gc = ⟨(c.comp₁, c.decl, c.mass), rec⟩`. -/
theorem gatedGuardResidual_cov_of_hT (hD : D.WellFormed)
    (hT : Coverage.ForgetBackTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c' => c'.AllUses GenKinds.allBase)) :
    GatedGuardResidual D Δ Γ .covariant hD := by
  intro a b hwa hwb c hr hf w rec hmark
  have hcase :
      GenChain.EndsInGate w.1 ∨ (GenChain.asMutLoanRight? w.1).isSome = true := by
    rcases hmark with hlg | hmr
    · exact cov_lastIsGated_to_endsInGate_or_asMutLoanRight w.1 hlg
    · exact Or.inr hmr
  rcases hcase with hend | hmr
  · exact Or.inr (Or.inr (Or.inl
      (Hole16.cov_composeForgetGate_of_endsInGate hD hwa hT c w rec hend)))
  · refine Or.inl ?_
    have hHolds : GenChain.HoldsMutLoanRight w.1 :=
      holds_of_asMutLoanRight_isSome w.1 hmr
    have hwlk : (GenChain.mutLoanRightForgetOr?
        ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1).isSome = true :=
      GenChain.mutLoanRightForgetOr?_isSome
        ⟨(c.comp₁, c.decl, c.mass), rec⟩ hT w.1 hHolds
    exact AndRecWall.composeMutLoanRight_isSome_of_view_of_walk
      hwa hwb c hr hf w rec hwlk hmr

/- ⭐ The covariant residual reduces to `hT` alone (`gatedGuardResidual_cov_of_hT`,
   above).  Combined with the free invariant win and the contravariant residual
   (discharged in `ScanWalkTotal.gatedGuardResidual_contra_of_hT`), it feeds the
   OUTRIGHT `hT → Hgate` at arbitrary polarity — `ScanWalkTotal.gatedGuardResidual_of_hT`.

   ⚠ RULE 52: the older, weaker `gatedGuardResidual_of_hT` (which took an `hcontra`
   argument) was DELETED from this module to avoid short-name collision with the
   superseding `ScanWalkTotal.gatedGuardResidual_of_hT`.  Final assembly must consume
   the `ScanWalkTotal` one. -/
section Audit
#print axioms HgateAttack.gatedGuardResidual_of_cov_contra
#print axioms HgateAttack.gatedGuardResidual_inv
#print axioms HgateAttack.gatedGuardResidual_cov_of_hT
end Audit

end HgateAttack
end BorrowCheck.BC
