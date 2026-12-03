module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Signature
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem map_fixed {A : Type*} {f : A → A} {xs : List A}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  calc
    _ = xs.map id := List.map_congr_left h
    _ = xs := by simp

private theorem option_fixed {ρ : Lifetime → Lifetime} {α : Option BC.LftVar}
    (h : ∀ β ∈ BC.LftVar.freeLifetimes α, ρ β = β) : α.map (BC.LftVar.rename ρ) = α := by
  match α with
  | none => rfl
  | some (.bound b) => rfl
  | some (.free α) =>
      simp only [Option.map_some, BC.LftVar.rename, h α (by simp)]

private theorem lifetime_args_fixed {ρ : Lifetime → Lifetime} {αs : List (Option BC.LftVar)}
    (h : ∀ α ∈ (αs.flatMap (fun α => (BC.LftVar.toFree? α).toList)).toFinset, ρ α = α) :
    αs.map (fun α => α.map (BC.LftVar.rename ρ)) = αs :=
  map_fixed (fun α hα => option_fixed (fun β hβ =>
    h β (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨α, hα, List.mem_toFinset.mp hβ⟩))))

private theorem constraints_fixed {ρ : Lifetime → Lifetime} {C : List BC.LftVarConstraint}
    (h : ∀ α ∈ BC.LftVarConstraint.lifetimes C, ρ α = α) :
    C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename ρ),
      c.longer.map (BC.LftVar.rename ρ)⟩ : BC.LftVarConstraint)) = C := by
  refine map_fixed (fun c hc => ?_)
  rw [option_fixed (fun β hβ => h β
      (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, .inl hβ⟩)),
    option_fixed (fun β hβ => h β
      (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, .inr hβ⟩))]

/-- Full literal support is fixed, including every bottom annotation. -/
theorem substLifetimes_fixed {ρ : Lifetime → Lifetime} :
    ∀ τ : BC.Ty, (∀ α ∈ τ.fullLifetimes, ρ α = α) → τ.substLifetimes ρ = τ := by
  intro τ
  induction τ using BC.Ty.induct with
  | lit l => intro h; simp only [BC.Ty.substLifetimes]
  | symbolic s l => intro h; simp only [BC.Ty.substLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Ty.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [BC.Ty.substLifetimes, ih₀ h.1, ih₁ h.2]
  | var a => intro h; simp only [BC.Ty.substLifetimes]
  | tuple τs ih =>
      intro h
      simp only [BC.Ty.fullLifetimes] at h
      simp only [BC.Ty.substLifetimes]
      exact congrArg BC.Ty.tuple
        (map_fixed (fun τ hτ => ih τ hτ (fullLifetimes_support_of_mem h hτ)))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Ty.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [BC.Ty.substLifetimes, option_fixed h.1.1, ihp h.1.2, ihc h.2]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      have ha := option_fixed (α := α)
        (fun γ hγ => h γ (by simp [BC.Ty.fullLifetimes, hγ]))
      have hb := option_fixed (α := β)
        (fun γ hγ => h γ (by simp [BC.Ty.fullLifetimes, hγ]))
      have hp := ihp (fun γ hγ => h γ (by simp [BC.Ty.fullLifetimes, hγ]))
      have hc := ihc (fun γ hγ => h γ (by simp [BC.Ty.fullLifetimes, hγ]))
      have hf := ihf (fun γ hγ => h γ (by simp [BC.Ty.fullLifetimes, hγ]))
      simp only [BC.Ty.substLifetimes, ha, hb, hp, hc, hf]
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      have ha := option_fixed (α := α)
        (fun γ hγ => h γ (by simp [BC.Ty.fullLifetimes, hγ]))
      have hb := option_fixed (α := β)
        (fun γ hγ => h γ (by simp [BC.Ty.fullLifetimes, hγ]))
      have hp := ihp (fun γ hγ => h γ (by simp [BC.Ty.fullLifetimes, hγ]))
      have hf := ihf (fun γ hγ => h γ (by simp [BC.Ty.fullLifetimes, hγ]))
      simp only [BC.Ty.substLifetimes, ha, hb, hp, hf]
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Ty.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [BC.Ty.substLifetimes, option_fixed h.1, ih h.2]
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Ty.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [BC.Ty.substLifetimes, option_fixed h.1, ih h.2]
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Ty.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [BC.Ty.substLifetimes, option_fixed h.1, ih h.2]
  | box τ ih =>
      intro h
      simp only [BC.Ty.fullLifetimes] at h
      simp only [BC.Ty.substLifetimes]
      exact congrArg BC.Ty.box (ih h)
  | adt T αs τs ih =>
      intro h
      simp only [BC.Ty.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      have ht := map_fixed (fun τ hτ => ih τ hτ (fullLifetimes_support_of_mem h.2 hτ))
      simp only [BC.Ty.substLifetimes, lifetime_args_fixed h.1, ht]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [BC.Ty.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      have ht := map_fixed (fun τ hτ => ihτ τ hτ (fullLifetimes_support_of_mem h.1 hτ))
      have hv := map_fixed (fun υ hυ => ihυ υ hυ (fullLifetimes_support_of_mem h.2 hυ))
      simp only [BC.Ty.substLifetimes, ht, hv]
  | bot τ ih =>
      intro h
      simp only [BC.Ty.fullLifetimes] at h
      simp only [BC.Ty.substLifetimes]
      exact congrArg BC.Ty.bot (ih h)
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [BC.Ty.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      have ht := map_fixed (fun τ hτ => ihs τ hτ (fullLifetimes_support_of_mem h.1.2 hτ))
      simp only [BC.Ty.substLifetimes, constraints_fixed h.1.1, ht, ih h.2]
  | variants T τs V ihτ ihV =>
      intro h
      have ht := map_fixed (fun τ hτ => ihτ τ hτ (fullLifetimes_support_of_mem
        (fun α hα => h α (BC.Ty.mem_fullLifetimes_variants.mpr (Or.inl hα))) hτ))
      rw [BC.Ty.substLifetimes_variants, ht, BC.Variants.map_optMap_id fun υs hυs =>
        map_fixed fun υ hυ => ihV υs hυs υ hυ fun α hα =>
          h α (BC.Ty.mem_fullLifetimes_variants.mpr (Or.inr ⟨υs, hυs, υ, hυ, hα⟩))]

theorem substLifetimes_subst_comm {σ : BC.RenSubst} {ρ ρ' : Lifetime → Lifetime}
    (hcomm : ∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α))
    (hvars : ∀ a, (σ.applyTy a).substLifetimes ρ' = σ.applyTy a) :
    ∀ τ : BC.Ty, (τ.subst σ).substLifetimes ρ' = (τ.substLifetimes ρ).subst σ := by
  have hrename : ∀ {σ : BC.RenSubst}, (∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α)) →
      ∀ a : Option BC.LftVar,
        (BC.LftVar.subst σ a).map (BC.LftVar.rename ρ') =
          BC.LftVar.subst σ (a.map (BC.LftVar.rename ρ)) := by
    intro σ hcomm a
    match a with
    | none => rfl
    | some (.bound b) => rfl
    | some (.free α) => exact congrArg (some ∘ BC.LftVar.free) (hcomm α)
  intro τ
  induction τ using BC.Ty.induct generalizing σ with
  | lit l => simp only [BC.Ty.subst, BC.Ty.substLifetimes]
  | symbolic s l => simp only [BC.Ty.subst, BC.Ty.substLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes, ih₀ hcomm hvars, ih₁ hcomm hvars]
  | var a =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes]
      exact hvars a
  | tuple τs ih =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes, List.map_map]
      exact congrArg BC.Ty.tuple
        (List.map_congr_left (fun τ hτ => ih τ hτ hcomm hvars))
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes, hrename hcomm,
        ihp hcomm hvars, ihc hcomm hvars]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes, hrename hcomm,
        ihp hcomm hvars, ihc hcomm hvars, ihf hcomm hvars]
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes, hrename hcomm,
        ihp hcomm hvars, ihf hcomm hvars]
  | shrBorrow α τ ih =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes, hrename hcomm, ih hcomm hvars]
  | mutLoan α τ ih =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes, hrename hcomm, ih hcomm hvars]
  | shrLoan α τ ih =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes, hrename hcomm, ih hcomm hvars]
  | box τ ih => simp only [BC.Ty.subst, BC.Ty.substLifetimes, ih hcomm hvars]
  | adt T αs τs ih =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes, List.map_map,
        Function.comp_def, hrename hcomm]
      exact congrArg (BC.Ty.adt T _)
        (List.map_congr_left (fun τ hτ => ih τ hτ hcomm hvars))
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.subst, BC.Ty.substLifetimes, List.map_map]
      exact congrArg₂ (BC.Ty.cons T n)
        (List.map_congr_left (fun τ hτ => ihτ τ hτ hcomm hvars))
        (List.map_congr_left (fun υ hυ => ihυ υ hυ hcomm hvars))
  | bot τ ih => simp only [BC.Ty.subst, BC.Ty.substLifetimes, ih hcomm hvars]
  | fnPtr n C τs τ ihs ih =>
      have hcomm' : ∀ α, ρ' (σ.shift.applyLft α) = σ.shift.applyLft (ρ α) := hcomm
      have hvars' : ∀ a, (σ.shift.applyTy a).substLifetimes ρ' = σ.shift.applyTy a := by
        intro a
        change ((σ.applyTy a).shiftLft 0).substLifetimes ρ' = (σ.applyTy a).shiftLft 0
        rw [BC.Ty.substLifetimes_shiftLft, hvars]
      simp only [BC.Ty.subst, BC.RenSubst.coe_shift, BC.Ty.substLifetimes, List.map_map,
        ih hcomm' hvars', Function.comp_def, hrename hcomm]
      exact congrArg (BC.Ty.fnPtr n _ · _)
        (List.map_congr_left (fun τ' hτ' => ihs τ' hτ' hcomm' hvars'))
  | variants T τs V ihτ ihV =>
      rw [BC.Ty.subst_variants, BC.Ty.substLifetimes_variants, BC.Ty.substLifetimes_variants,
        BC.Ty.subst_variants, BC.Variants.map_optMap_comm fun υs h => by
          simp only [List.map_map]
          exact List.map_congr_left fun υ hυ => ihV υs h υ hυ hcomm hvars]
      simp only [List.map_map]
      exact congrArg (BC.Ty.variants T · _)
        (List.map_congr_left (fun τ hτ => ihτ τ hτ hcomm hvars))

end BorrowCheck.LLBCA.Call

end
