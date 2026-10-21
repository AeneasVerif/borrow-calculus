module

public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

theorem subtypedValSequence.subtypeSteps {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence D Δ Γ Α Λ source views target) :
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
    {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence D Δ Γ Α Λ source views target)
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
    {Γ : LLBCA.LftCtx} {Γ' : LLBCA.LftCtx} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ' Α true)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    ∃ Α : BC.LftSet, target.WellFormed D Δ Γ' Α true := by
  induction hsteps with
  | refl =>
      exact hwf
  | @step Α₁ Λ w w' hsub =>
      obtain ⟨Α₀, hwf⟩ := hwf
      exact ⟨Α₀ ∪ Α₁, Value.WellFormed.subtype_of_le hD hΓΓ' hg hO1 hgh
        (hwf.mono_alpha Finset.subset_union_left)
        (hsub.mono_alpha Finset.subset_union_right)⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      exact ih₁₂ (ih₀₁ hwf)

private theorem SubtypeSteps.wellFormed_of_le (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Γ' : LLBCA.LftCtx} {allowDead : Bool} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ' Α allowDead)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    ∃ Α : BC.LftSet, target.WellFormed D Δ Γ' Α true :=
  hsteps.wellFormed_of_le_true hD hΓΓ' hg hO1 hgh (hwf.imp fun _ hw => hw.to_allowDead)

private theorem SubtypeSteps.sharedSubtype_of_le_true {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Γ_b Γ' Γwf : LLBCA.LftCtx} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf) (hgΓwf : BC.Ctx.Le Γ.killGhosts Γwf.killGhosts)
    (hO1w : TransSub Γ.toLftCtx Γwf.toLftCtx Γ.ghosts Γwf.ghosts) (hghw : Γ.ghosts ⊆ Γwf.ghosts)
    (hWfΓ' : BC.Ctx.Le Γwf Γ') (hgWf : BC.Ctx.Le Γwf.killGhosts Γ'.killGhosts)
    (hGWf : Γ'.ghosts ⊆ Γwf.ghosts)
    (hWfb : BC.Ctx.Le Γwf Γ_b) (hgWfb : BC.Ctx.Le Γwf.killGhosts Γ_b.killGhosts)
    (hO1b : TransSub Γwf.toLftCtx Γ_b.toLftCtx Γwf.ghosts Γwf.ghosts) (hghb : Γwf.ghosts ⊆ Γ_b.ghosts)
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γwf Α true)
    {τ : BC.Value}
    (hview : SharedSubtypeVTP Γ_b D Δ Γ' source τ)
    (hAw : AnchorT Γ Γwf := by anchorT_tac)
    (hAb : AnchorT Γwf Γ_b := by anchorT_tac)
    (hdWf : GhostsDropDead Γ'.toLftCtx Γwf.ghosts Γ'.ghosts := by dropDead_tac) :
    SharedSubtypeVTP Γ_b D Δ Γ' target τ := by
  induction hsteps with
  | refl =>
      exact hview
  | @step Α₁ Λ w w' hsub =>
      obtain ⟨Α₀, hwf⟩ := hwf
      exact hview.subtype_of_le hD hΓΓ' hΓwf hgΓwf hO1w hghw hWfΓ' hgWf hGWf hWfb hgWfb hO1b hghb
        (hwf.mono_alpha Finset.subset_union_left)
        (hsub.mono_alpha (Α' := Α₀ ∪ Α₁) Finset.subset_union_right)
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      have hview₁ := ih₀₁ hwf hview
      have hwf₁ := h₀₁.wellFormed_of_le_true hD hΓwf hgΓwf hO1w hghw hwf
      exact ih₁₂ hwf₁ hview₁

/-- Shared-view preservation along a chain of subtyping steps, under a context
    weakening. `hwf` is existential in `Α` for the reason recorded on
    `SubtypeSteps.wellFormed_of_le_true`. -/
theorem SubtypeSteps.sharedSubtype_of_le {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Γ_b Γ' Γwf : LLBCA.LftCtx} {allowDead : Bool} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf) (hgΓwf : BC.Ctx.Le Γ.killGhosts Γwf.killGhosts)
    (hO1w : TransSub Γ.toLftCtx Γwf.toLftCtx Γ.ghosts Γwf.ghosts) (hghw : Γ.ghosts ⊆ Γwf.ghosts)
    (hWfΓ' : BC.Ctx.Le Γwf Γ') (hgWf : BC.Ctx.Le Γwf.killGhosts Γ'.killGhosts)
    (hGWf : Γ'.ghosts ⊆ Γwf.ghosts)
    (hWfb : BC.Ctx.Le Γwf Γ_b) (hgWfb : BC.Ctx.Le Γwf.killGhosts Γ_b.killGhosts)
    (hO1b : TransSub Γwf.toLftCtx Γ_b.toLftCtx Γwf.ghosts Γwf.ghosts) (hghb : Γwf.ghosts ⊆ Γ_b.ghosts)
    (hwf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γwf Α allowDead)
    {τ : BC.Value}
    (hview : SharedSubtypeVTP Γ_b D Δ Γ' source τ)
    (hAw : AnchorT Γ Γwf := by anchorT_tac)
    (hAb : AnchorT Γwf Γ_b := by anchorT_tac)
    (hdWf : GhostsDropDead Γ'.toLftCtx Γwf.ghosts Γ'.ghosts := by dropDead_tac) :
    SharedSubtypeVTP Γ_b D Δ Γ' target τ :=
  hsteps.sharedSubtype_of_le_true hD hΓΓ' hΓwf hgΓwf hO1w hghw hWfΓ' hgWf hGWf hWfb hgWfb hO1b hghb
    (hwf.imp fun _ hw => hw.to_allowDead) hview
end BorrowCheck.LLBCA

end
