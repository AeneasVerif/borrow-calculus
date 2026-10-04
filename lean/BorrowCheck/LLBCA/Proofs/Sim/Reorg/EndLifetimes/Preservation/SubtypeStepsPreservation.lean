module

public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

theorem subtypedValSequence.subtypeSteps {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence D Δ Γ Α Λ S source views target) :
    SubtypeSteps D Δ Γ S source target := by
  induction views generalizing Λ source with
  | nil =>
      simp only [subtypedValSequence] at hseq
      subst target
      exact .refl
  | cons τ views ih =>
      simp only [subtypedValSequence] at hseq
      obtain ⟨next, hsub, hto, hrest⟩ := hseq
      exact .trans (.step hsub) (ih hrest)

theorem subtypedValSequence.sharedLoanUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence D Δ Γ Α Λ S source views target)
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
      exact ih hrest (hsub.sharedLoanUnique_of_retarget huniq)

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
    {Γ Γ' : BC.LftCtx} {S : SymbolFacts} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ S source target)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ' S Α true) :
    ∃ Α : BC.LftSet, target.WellFormed D Δ Γ' S Α true := by
  induction hsteps with
  | refl =>
      exact hwf
  | @step Α₁ Λ w w' hsub =>
      obtain ⟨Α₀, hwf⟩ := hwf
      exact ⟨Α₀ ∪ Α₁, Value.WellFormed.subtype_of_le hD hΓΓ'
        (hwf.mono_alpha Finset.subset_union_left)
        (hsub.mono_alpha Finset.subset_union_right)⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      exact ih₁₂ (ih₀₁ hwf)

private theorem SubtypeSteps.wellFormed_of_le (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {S : SymbolFacts} {allowDead : Bool} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ S source target)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ' S Α allowDead) :
    ∃ Α : BC.LftSet, target.WellFormed D Δ Γ' S Α true :=
  hsteps.wellFormed_of_le_true hD hΓΓ' (hwf.imp fun _ hw => hw.to_allowDead)

private theorem SubtypeSteps.sharedSubtype_of_le_true {Δ : TyVarCtx}
    {Γ Γ' Γwf : BC.LftCtx} {S : SymbolFacts} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ S source target)
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γwf S Α true)
    (hguard : Value.GuardsKnown S source)
    {τ : BC.Value}
    (hview : SharedSubtypeVT D Δ Γ' S source τ) :
    SharedSubtypeVT D Δ Γ' S target τ := by
  /- Conditional elimination needs the selected guard to be known; the
  source's `Value.GuardsKnown` is threaded along the chain. -/
  induction hsteps with
  | refl =>
      exact hview
  | @step Α₁ Λ w w' hsub =>
      obtain ⟨Α₀, hwf⟩ := hwf
      exact hview.subtype_of_le hD hΓΓ' hΓwf hWfΓ'
        (hwf.mono_alpha Finset.subset_union_left) hguard
        (hsub.mono_alpha (Α' := Α₀ ∪ Α₁) Finset.subset_union_right)
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      have hview₁ := ih₀₁ hwf hguard hview
      have hwf₁ := h₀₁.wellFormed_of_le_true hD hΓwf hwf
      exact ih₁₂ hwf₁ (h₀₁.guardsKnown hguard) hview₁

/-- Shared-view preservation along a chain of subtyping steps, under a context
    weakening, for a source whose physical conditionals have known guards.
    `hwf` is existential in `Α` for the reason recorded on
    `SubtypeSteps.wellFormed_of_le_true`. -/
theorem SubtypeSteps.sharedSubtype_of_le {Δ : TyVarCtx}
    {Γ Γ' Γwf : BC.LftCtx} {S : SymbolFacts} {allowDead : Bool} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ S source target)
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γwf S Α allowDead)
    (hguard : Value.GuardsKnown S source)
    {τ : BC.Value}
    (hview : SharedSubtypeVT D Δ Γ' S source τ) :
    SharedSubtypeVT D Δ Γ' S target τ :=
  hsteps.sharedSubtype_of_le_true hD hΓΓ' hΓwf hWfΓ'
    (hwf.imp fun _ hw => hw.to_allowDead) hguard hview
end BorrowCheck.LLBCA

end
