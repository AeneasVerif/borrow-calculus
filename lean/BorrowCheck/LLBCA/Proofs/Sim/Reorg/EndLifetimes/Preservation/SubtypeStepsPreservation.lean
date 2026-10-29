module

public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeUpToSatB

@[expose] public section

namespace BorrowCheck.LLBCA

theorem subtypedValSequence.subtypeSteps {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence D Δ (.ext Γ) Α Λ source views target) :
    SubtypeSteps D Δ Γ source target := by
  induction views generalizing Λ source with
  | nil =>
      simp only [subtypedValSequence] at hseq
      subst target
      exact .refl
  | cons τ views ih =>
      simp only [subtypedValSequence] at hseq
      obtain ⟨next, hsub, hto, hrest⟩ := hseq
      exact .trans (.step hsub) (ih hrest.2)

theorem subtypedValSequence.sharedLoanUnique {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence D Δ (.ext Γ) Α Λ source views target)
    (huniq : source.SharedLoanUnique) :
    target.SharedLoanUnique := by
  induction views generalizing Λ source with
  | nil =>
      simp only [subtypedValSequence] at hseq
      subst target
      exact huniq
  | cons τ views ih =>
      simp only [subtypedValSequence] at hseq
      obtain ⟨next, hsub, hto, hrest⟩ := hseq
      exact ih hrest.2 (hsub.sharedLoanUnique_of_retarget huniq)

/-- Well-formedness along a chain of subtyping steps, under a context
    weakening.

    The index is **existential on both sides**, exactly as for
    `SubtypeSteps.wellFormed`: `SubtypeSteps.step` quantifies its own `Α`, so no
    fixed index is preserved by a chain. At a fixed `Α₀` the statement is false —
    `Subtype-SharedLoan-Right` at `Α = {some 'a}` with `'a` live relates `42` to
    `SL false ℓ (some 'a) 42`, and the latter is well formed at no `Α₀` with
    `some 'a ∉ Α₀`, at either mode. -/
private theorem SubtypeSteps.wellFormed_of_le_true (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ' Α true) :
    ∃ Α : BC.LftSet, target.WellFormed D Δ Γ' Α true := by
  induction hsteps with
  | refl =>
      exact hwf
  | @step Α₁ Λ w w' hsub =>
      obtain ⟨Α₀, hwf⟩ := hwf
      exact ⟨Α₀ ∪ Α₁, Value.WellFormed.subtype_of_le hD hΓΓ' hΓ'Γ
        (hwf.mono_alpha Finset.subset_union_left)
        (hsub.mono_alpha Finset.subset_union_right)⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      exact ih₁₂ (ih₀₁ hwf)

private theorem SubtypeSteps.wellFormed_of_le (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {allowDead : Bool} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ' Α allowDead) :
    ∃ Α : BC.LftSet, target.WellFormed D Δ Γ' Α true :=
  hsteps.wellFormed_of_le_true hD hΓΓ' hΓ'Γ (hwf.imp fun _ hw => hw.to_allowDead)

private theorem SubtypeSteps.sharedSubtype_of_le_true {Δ : TyVarCtx}
    {Γ Γ' Γwf : LftCtx} {source target : Value} {m : BC.ExtSubtypeMode}
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hD : D.WellFormed) (hm : m.IsShared)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf) (hwfΓ : BC.Ctx.Le Γwf Γ)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γwf Α true)
    (hsat : Value.SatBelowMode Γ' ∅ m source)
    {τ : BC.Value}
    (hview : SharedSubtypeVT D Δ Γ' m source τ) :
    SharedSubtypeVT D Δ Γ' m target τ := by
  induction hsteps with
  | refl =>
      exact hview
  | @step Α₁ Λ w w' hsub =>
      obtain ⟨Α₀, hwf⟩ := hwf
      exact hview.subtype_of_le hD hm hΓΓ' hΓwf hwfΓ hWfΓ'
        (hwf.mono_alpha Finset.subset_union_left)
        hsat
        (hsub.mono_alpha (Α' := Α₀ ∪ Α₁) Finset.subset_union_right)
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      have hview₁ := ih₀₁ hwf hsat hview
      have hwf₁ := h₀₁.wellFormed_of_le_true hD hΓwf hwfΓ hwf
      exact ih₁₂ hwf₁ (h₀₁.satBelowMode hsat) hview₁

/-- Shared-view preservation along a chain of subtyping steps, under a context
    weakening. `hwf` is existential in `Α` for the reason recorded on
    `SubtypeSteps.wellFormed_of_le_true`. -/
theorem SubtypeSteps.sharedSubtype_of_le {Δ : TyVarCtx}
    {Γ Γ' Γwf : LftCtx} {allowDead : Bool} {source target : Value} {m : BC.ExtSubtypeMode}
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hD : D.WellFormed) (hm : m.IsShared)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf) (hwfΓ : BC.Ctx.Le Γwf Γ)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γwf Α allowDead)
    (hsat : Value.SatBelowMode Γ' ∅ m source)
    {τ : BC.Value}
    (hview : SharedSubtypeVT D Δ Γ' m source τ) :
    SharedSubtypeVT D Δ Γ' m target τ :=
  hsteps.sharedSubtype_of_le_true hD hm hΓΓ' hΓwf hwfΓ hWfΓ'
    (hwf.imp fun _ hw => hw.to_allowDead) hsat hview

/-- The shared views up to saturation are kept along a chain of subtyping steps: the hidden
    constraints justified below the mode in the target give those of the source (subtyping keeps
    the recorded constraints exactly), which give the hypothesis of the view transport when the
    lifetime of the mode is not hidden. -/
theorem SharedSubtypeVT.UpToSat.subtypeSteps {Δ : TyVarCtx} {Γ : LftCtx} {allowDead : Bool}
    {source target : Value} {α₀ : Lifetime} {τ : BC.Value}
    (hsteps : SubtypeSteps D Δ Γ source target) (hD : D.WellFormed)
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ Α allowDead)
    (h : SharedSubtypeVT.UpToSat D Δ Γ (.sharedExists (some α₀)) source τ) :
    SharedSubtypeVT.UpToSat D Δ Γ (.sharedExists (some α₀)) target τ :=
  h.transport (fun _ hs => hsteps.satBelow_rev hs)
    (fun hm hle hsat _ hview => hsteps.sharedSubtype_of_le hD hm hle (BC.Ctx.Le.refl _)
      (BC.Ctx.Le.refl _) hle hwf hsat hview)

/-- The bounded shared views up to saturation are kept along a chain of subtyping steps
    (`SharedSubtypeVT.UpToSat.subtypeSteps` for `SharedSubtypeVTB U`). -/
theorem SharedSubtypeVTB.UpToSat.subtypeSteps {Δ : TyVarCtx} {Γ : LftCtx} {allowDead : Bool}
    {U : List (Option Lifetime)} {source target : Value} {α₀ : Lifetime} {τ : BC.Value}
    (hsteps : SubtypeSteps D Δ Γ source target) (hD : D.WellFormed)
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ Α allowDead)
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) source τ) :
    SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) target τ := by
  -- TODO(exadt-w1): bounded twin of `SharedSubtypeVT.UpToSat.subtypeSteps`. Needs
  -- `SharedSubtypeVT.subtype_of_le` (`Typing/SharedViewPreservation.lean`) restated on
  -- `SharedSubtypeVTB U` (its SharedSubtype-Lower case then closes with `Value.SatBelowModes U`)
  -- and the reverse transport of `Value.SatBelowBound` along subtyping (as `satBelow_rev`).
  sorry

end BorrowCheck.LLBCA

end
