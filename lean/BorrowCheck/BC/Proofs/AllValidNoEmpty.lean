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
  obtain ⟨a, rfl, h⟩ := h
  rcases a with _ | a
  · exact absurd rfl hne
  · exact ⟨some a, rfl, h⟩

private theorem LftVarConstraint.AllValid.allLive_of_ne_none {Γ : LftCtx}
    {C : List LftVarConstraint} (h : LftVarConstraint.AllValid Γ C)
    (hne : ∀ c ∈ C, c.shorter ≠ none ∧ c.longer ≠ none) :
    LftVarConstraint.AllLive Γ C := by
  intro c hc
  obtain ⟨α, β, rfl, hα, hβ⟩ := h c hc
  obtain ⟨hα', hβ'⟩ := hne _ hc
  rcases α with _ | a
  · exact absurd rfl hα'
  rcases β with _ | b
  · exact absurd rfl hβ'
  exact ⟨some a, some b, rfl, hα, hβ⟩

private theorem LftVarConstraint.openBody_ne_none {βs : List Lifetime}
    {C : List LftVarConstraint} (hne : ∀ c ∈ C, c.shorter ≠ none ∧ c.longer ≠ none) :
    ∀ c ∈ LftVarConstraint.openBody (βs.map some) C, c.shorter ≠ none ∧ c.longer ≠ none := by
  have hopt : ∀ {α : Option LftVar}, α ≠ none →
      α.bind (LftVar.openLft 0 (βs.map some)) ≠ none := by
    intro α h
    rcases α with _ | (a | ⟨d, i⟩)
    · exact absurd rfl h
    · simp [LftVar.openLft]
    · simp only [Option.bind_some, LftVar.openLft]
      split
      · split
        · rename_i heq
          simp only [List.getElem?_map] at heq
          cases hb : βs[i]? with
          | none => rw [hb] at heq; cases heq
          | some b =>
              rw [hb] at heq
              cases heq
              simp [LftVar.ofOpt]
        · simp
      · simp
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact ⟨hopt (hne c₀ hc₀).1, hopt (hne c₀ hc₀).2⟩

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
    intro n C τs τ _ _ ihop Γ h hne
    obtain ⟨βs, hfr, hC, hτs, hτ⟩ := Value.AllValidLifetimes_fnPtr.mp h
    simp only [Value.noEmptyLifetime] at hne
    rw [Value.AllLiveLifetimes_fnPtr]
    refine ⟨βs, hfr, hC.allLive_of_ne_none (LftVarConstraint.openBody_ne_none hne.1),
      fun τ' hτ' => ?_, ?_⟩
    · exact (ihop 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')
        (Value.noEmptyLifetime_openLft βs τ' 0 (hne.2.1 τ' hτ'))
    · exact (ihop 0 (βs.map some)).2 hτ (Value.noEmptyLifetime_openLft βs τ 0 hne.2.2)

end BorrowCheck.BC

end
