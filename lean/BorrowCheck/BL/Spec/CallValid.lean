module

public import BorrowCheck.BL.Spec.InterpCall

@[expose] public section

set_option linter.unusedSectionVars false

/-! A signature type instantiated by a call has valid lifetimes in the caller. -/

namespace BorrowCheck.BL

open BorrowCheck.BC

theorem validLifetimes_subst_of {Γ : LftCtx} (τ : Ty) :
    ∀ σ : Subst, τ.allLifetimes (fun α => LftValidV Γ (LftVar.subst σ α)) →
      (∀ a, (σ.tyVars a).ValidLifetimes Γ) → (τ.subst σ).ValidLifetimes Γ := by
  induction τ using Ty.induct with
  | lit => intros; simp [Ty.subst, Ty.ValidLifetimes, Ty.allLifetimes]
  | var a => intro σ _ h; rw [Ty.subst]; exact h a
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      obtain ⟨hα, hp, hc⟩ := h
      exact ⟨hα, ihp σ hp hσ, ihc σ hc hσ⟩
  | mutLoan α τ ih =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      obtain ⟨hα, h⟩ := h
      exact ⟨hα, ih σ h hσ⟩
  | shrBorrow α τ ih =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      obtain ⟨hα, h⟩ := h
      exact ⟨hα, ih σ h hσ⟩
  | shrLoan α τ ih =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      obtain ⟨hα, h⟩ := h
      exact ⟨hα, ih σ h hσ⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      obtain ⟨hα, hp, hβ, hf⟩ := h
      exact ⟨hα, ihp σ hp hσ, hβ, ihf σ hf hσ⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      obtain ⟨hα, hp, hc, hβ, hf⟩ := h
      exact ⟨hα, ihp σ hp hσ, ihc σ hc hσ, hβ, ihf σ hf hσ⟩
  | box τ ih =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      exact ih σ h hσ
  | tuple τs ih =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      show ∀ τ ∈ τs.map (Ty.subst σ), _
      simp only [List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩; exact ih τ hτ σ (h τ hτ) hσ
  | adt T αs τs ih =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      obtain ⟨hαs, hτs⟩ := h
      refine ⟨?_, ?_⟩
      · simp only [List.mem_map]; rintro _ ⟨α, hα, rfl⟩; exact hαs α hα
      · simp only [List.mem_map]; rintro _ ⟨τ, hτ, rfl⟩; exact ih τ hτ σ (hτs τ hτ) hσ
  | cons T n τs υs _ ihυ =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      show ∀ υ ∈ υs.map (Ty.subst σ), _
      simp only [List.mem_map]
      rintro _ ⟨υ, hυ, rfl⟩; exact ihυ υ hυ σ (h υ hυ) hσ
  | bot => intros; simp [Ty.subst, Ty.ValidLifetimes, Ty.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      obtain ⟨hC, hτs, hτ⟩ := h
      have hσ' : ∀ a, (σ.shift.tyVars a).ValidLifetimes Γ := fun a => (hσ a).shiftLft 0
      refine ⟨?_, ?_, ih σ.shift hτ hσ'⟩
      · simp only [List.mem_map]; rintro _ ⟨c, hc, rfl⟩; exact hC c hc
      · simp only [List.mem_map]; rintro _ ⟨τ', hτ', rfl⟩; exact ihs τ' hτ' σ.shift (hτs τ' hτ') hσ'
  | symbolic => intros; simp [Ty.subst, Ty.ValidLifetimes, Ty.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro σ h hσ
      simp only [Ty.subst, Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      obtain ⟨h₀, h₁⟩ := h
      exact ⟨ih₀ σ h₀ hσ, ih₁ σ h₁ hσ⟩
  | variants T τs V _ ihV =>
      intro σ h hσ
      rw [Ty.subst_variants]
      simp only [Ty.allValidLifetimes_iff, Ty.allLifetimes] at h ⊢
      intro υs' hυs' υ' hυ'
      obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihV υs hυs υ hυ σ (h υs hυs υ hυ) hσ

theorem validLifetimes_subst_call {Γ : LftCtx} {f_d : FunDecl} {αs : List Lifetime} {τs : List Ty} {τ : Ty}
    (hα : αs.length = f_d.lifetimes.length) (hαl : ∀ i (hi : i < αs.length), LftLive Γ αs[i])
    (hτs : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j])
    (hl : τ.lifetimes ⊆ f_d.lifetimes.toFinset) :
    (τ.subst (f_d.substParams (αs.map some) τs)).ValidLifetimes Γ := by
  refine validLifetimes_subst_of τ _ ?_ fun a => ?_
  · refine (Ty.allLifetimes_iff_lifetimes (by simp [LftVar.subst])
      (fun _ => by simp [LftVar.subst]) τ).2 fun α hm => ?_
    have hm' : α ∈ f_d.lifetimes := List.mem_toFinset.1 (hl hm)
    simp only [LftVar.subst, callSubst_lftVars hα, hm', ite_true, LftValidV_ofOpt]
    refine Or.inr ?_
    show callAct f_d αs α ∈ Γ.live
    unfold callAct
    cases hi : f_d.lifetimes.findIdx? (fun β => decide (β = α)) with
    | none => exact absurd hm' (fun h => by simpa using List.findIdx?_eq_none_iff.1 hi α h)
    | some i =>
      have hil : i < αs.length := hα ▸ (List.findIdx?_eq_some_iff_getElem.1 hi).1
      simp only [List.getElem?_eq_getElem hil, Option.getD_some]
      exact hαl i hil
  · simp only [FunDecl.substParams, Subst.ofParams]
    split
    · rename_i j _
      cases hj : τs[j]? with
      | none => simp [Ty.ValidLifetimes, Ty.allLifetimes]
      | some τ' =>
        obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
        refine Ty.allLifetimes_mono (fun α h => ?_) _ (hτs j hjl)
        rcases α with _ | (_ | _)
        · exact absurd h id
        · exact Or.inr h
        · trivial
    · simp [Ty.ValidLifetimes, Ty.allLifetimes]

end BorrowCheck.BL
