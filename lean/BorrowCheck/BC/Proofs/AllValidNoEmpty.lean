/-
  BorrowCheck.BC.Proofs.AllValidNoEmpty — a type with valid lifetimes and no empty
  lifetime has all its lifetimes live (`Value.AllValidLifetimes.allLive_of_noEmpty`).
-/
module

public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.VarianceFnPtr

@[expose] public section

namespace BorrowCheck.BC

private theorem LftLiveOptV.live_of_ne_none {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveOptV Γ α) (hne : α ≠ none) : LftLiveNonemptyV Γ α := by
  rcases α with _ | (a | b)
  · exact absurd rfl hne
  · exact LftLiveNonemptyV_free.mpr (LftLiveOptV_free.mp h)
  · exact LftLiveNonemptyV_bound

/-- **Valid lifetimes and no empty lifetime give live lifetimes.** -/
theorem Value.AllValidLifetimes.allLive_of_noEmpty :
    ∀ (τ : Value) {Γ : LftCtx}, τ.AllValidLifetimes Γ → τ.noEmptyLifetime →
      τ.AllLiveLifetimes Γ := by
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp [Value.AllLiveLifetimes_lit]
  case var => intros; simp [Value.AllLiveLifetimes_var]
  case symbolic => intros; simp [Value.AllLiveLifetimes_symbolic]
  case bot => intros; simp [Value.AllLiveLifetimes_bot]
  case tuple =>
    intro τs ih Γ h hne
    rw [Value.AllValidLifetimes_tuple] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_tuple]
    exact fun τ hτ => ih τ hτ (h τ hτ) (hne τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h hne
    rw [Value.AllValidLifetimes_mutBorrow] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_mutBorrow]
    exact ⟨h.1.live_of_ne_none hne.1, ihp h.2.1 hne.2.1, ihc h.2.2 hne.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h hne
    rw [Value.AllValidLifetimes_shrBorrow] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_shrBorrow]
    exact ⟨h.1.live_of_ne_none hne.1, ih h.2 hne.2⟩
  case mutLoan =>
    intro α τ ih Γ h hne
    rw [Value.AllValidLifetimes_mutLoan] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_mutLoan]
    exact ⟨h.1.live_of_ne_none hne.1, ih h.2 hne.2⟩
  case shrLoan =>
    intro α τ ih Γ h hne
    rw [Value.AllValidLifetimes_shrLoan] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_shrLoan]
    exact ⟨h.1.live_of_ne_none hne.1, ih h.2 hne.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h hne
    rw [Value.AllValidLifetimes_resLoan] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_resLoan]
    exact ⟨h.1.live_of_ne_none hne.1, h.2.1.live_of_ne_none hne.2.1, ihp h.2.2.1 hne.2.2.1,
      ihc h.2.2.2.1 hne.2.2.2.1, ihf h.2.2.2.2 hne.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h hne
    rw [Value.AllValidLifetimes_resBorrow] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_resBorrow]
    exact ⟨h.1.live_of_ne_none hne.1, h.2.1.live_of_ne_none hne.2.1, ihp h.2.2.1 hne.2.2.1,
      ihf h.2.2.2 hne.2.2.2⟩
  case box =>
    intro τ ih Γ h hne
    rw [Value.AllValidLifetimes_box] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_box]
    exact ih h hne
  case adt =>
    intro T αs τs ih Γ h hne
    rw [Value.AllValidLifetimes_adt] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_adt]
    exact ⟨fun α hα => (h.1 α hα).live_of_ne_none (hne.1 α hα),
      fun τ hτ => ih τ hτ (h.2 τ hτ) (hne.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h hne
    rw [Value.AllValidLifetimes_cons] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_cons]
    exact fun υ hυ => ihυ υ hυ (h υ hυ) (hne.2 υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h hne
    rw [Value.AllValidLifetimes_ifThenElse] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_ifThenElse]
    exact ⟨ih₀ h.1 hne.1, ih₁ h.2 hne.2⟩
  case fnPtr =>
    intro n C τs τ ihs ih _ Γ h hne
    rw [Value.AllValidLifetimes_fnPtr] at h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_fnPtr]
    exact ⟨fun c hc => ⟨(h.1 c hc).1.live_of_ne_none (hne.1 c hc).1,
        (h.1 c hc).2.live_of_ne_none (hne.1 c hc).2⟩,
      fun τ' hτ' => ihs τ' hτ' (h.2.1 τ' hτ') (hne.2.1 τ' hτ'), ih h.2.2 hne.2.2⟩

end BorrowCheck.BC

end
