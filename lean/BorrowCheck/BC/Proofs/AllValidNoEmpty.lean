/-
  BorrowCheck.BC.Proofs.AllValidNoEmpty — a type with valid lifetimes and no empty
  lifetime has all its lifetimes live (`Ty.ValidLifetimes.allLive_of_noEmpty`).
-/
module

public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.VarianceFnPtr

@[expose] public section

namespace BorrowCheck.BC

private theorem LftValidV.live_of_ne_none {Γ : LftCtx} {α : Option LftVar}
    (h : LftValidV Γ α) (hne : α ≠ none) : LftLiveOptV Γ α := by
  rcases α with _ | (a | b)
  · exact absurd rfl hne
  · exact LftLiveOptV_free.mpr (LftValidV_free.mp h)
  · exact LftLiveOptV_bound

/-- **Valid lifetimes and no empty lifetime give live lifetimes.** -/
theorem Ty.ValidLifetimes.allLive_of_noEmpty :
    ∀ (τ : Ty) {Γ : LftCtx}, τ.ValidLifetimes Γ → τ.noEmptyLifetime →
      τ.LiveLifetimes Γ := by
  refine Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intros; simp [Ty.LiveLifetimes_lit]
  case var => intros; simp [Ty.LiveLifetimes_var]
  case symbolic => intros; simp [Ty.LiveLifetimes_symbolic]
  case bot => intros; simp [Ty.LiveLifetimes_bot]
  case tuple =>
    intro τs ih Γ h hne
    rw [Ty.ValidLifetimes_tuple] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_tuple]
    exact fun τ hτ => ih τ hτ (h τ hτ) (hne τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h hne
    rw [Ty.ValidLifetimes_mutBorrow] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_mutBorrow]
    exact ⟨h.1.live_of_ne_none hne.1, ihp h.2.1 hne.2.1, ihc h.2.2 hne.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h hne
    rw [Ty.ValidLifetimes_shrBorrow] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_shrBorrow]
    exact ⟨h.1.live_of_ne_none hne.1, ih h.2 hne.2⟩
  case mutLoan =>
    intro α τ ih Γ h hne
    rw [Ty.ValidLifetimes_mutLoan] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_mutLoan]
    exact ⟨h.1.live_of_ne_none hne.1, ih h.2 hne.2⟩
  case shrLoan =>
    intro α τ ih Γ h hne
    rw [Ty.ValidLifetimes_shrLoan] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_shrLoan]
    exact ⟨h.1.live_of_ne_none hne.1, ih h.2 hne.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h hne
    rw [Ty.ValidLifetimes_resLoan] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_resLoan]
    exact ⟨h.1.live_of_ne_none hne.1, h.2.1.live_of_ne_none hne.2.1, ihp h.2.2.1 hne.2.2.1,
      ihc h.2.2.2.1 hne.2.2.2.1, ihf h.2.2.2.2 hne.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h hne
    rw [Ty.ValidLifetimes_resBorrow] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_resBorrow]
    exact ⟨h.1.live_of_ne_none hne.1, h.2.1.live_of_ne_none hne.2.1, ihp h.2.2.1 hne.2.2.1,
      ihf h.2.2.2 hne.2.2.2⟩
  case box =>
    intro τ ih Γ h hne
    rw [Ty.ValidLifetimes_box] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_box]
    exact ih h hne
  case adt =>
    intro T αs τs ih Γ h hne
    rw [Ty.ValidLifetimes_adt] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_adt]
    exact ⟨fun α hα => (h.1 α hα).live_of_ne_none (hne.1 α hα),
      fun τ hτ => ih τ hτ (h.2 τ hτ) (hne.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h hne
    rw [Ty.ValidLifetimes_cons] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_cons]
    exact fun υ hυ => ihυ υ hυ (h υ hυ) (hne.2 υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h hne
    rw [Ty.ValidLifetimes_ifThenElse] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_ifThenElse]
    exact ⟨ih₀ h.1 hne.1, ih₁ h.2 hne.2⟩
  case fnPtr =>
    intro n C τs τ ihs ih _ Γ h hne
    rw [Ty.ValidLifetimes_fnPtr] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_fnPtr]
    exact ⟨fun c hc => ⟨(h.1 c hc).1.live_of_ne_none (hne.1 c hc).1,
        (h.1 c hc).2.live_of_ne_none (hne.1 c hc).2⟩,
      fun τ' hτ' => ihs τ' hτ' (h.2.1 τ' hτ') (hne.2.1 τ' hτ'), ih h.2.2 hne.2.2⟩
  case variants =>
    intro T τs V _ ihV Γ h hne
    rw [Ty.ValidLifetimes_variants] at h
    simp only [Ty.noEmptyLifetime] at hne
    rw [Ty.LiveLifetimes_variants]
    exact fun υs hυs υ hυ => ihV υs hυs υ hυ (h υs hυs υ hυ) (hne.2 υs hυs υ hυ)

end BorrowCheck.BC

end
