module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Signature

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem map_fixed {A : Type*} {f : A → A} {xs : List A}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  calc
    _ = xs.map id := List.map_congr_left h
    _ = xs := by simp

private theorem option_fixed {ρ : Lifetime → Lifetime} {α : Option Lifetime}
    (h : ∀ β ∈ α.toList.toFinset, ρ β = β) : α.map ρ = α := by
  cases α with
  | none => rfl
  | some α => exact congrArg some (h α (by simp))

private theorem lifetime_args_fixed {ρ : Lifetime → Lifetime} {αs : List (Option Lifetime)}
    (h : ∀ α ∈ (αs.flatMap Option.toList).toFinset, ρ α = α) :
    αs.map (fun α => α.map ρ) = αs :=
  map_fixed (fun α hα => option_fixed (fun β hβ =>
    h β (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨α, hα, List.mem_toFinset.mp hβ⟩))))

/-- Full literal support is fixed, including every bottom annotation. -/
theorem substLifetimes_fixed {ρ : Lifetime → Lifetime} :
    ∀ τ : BC.Value, (∀ α ∈ τ.allLifetimes, ρ α = α) → τ.substLifetimes ρ = τ := by
  intro τ
  induction τ using BC.Value.induct with
  | lit l => intro h; simp only [BC.Value.substLifetimes]
  | var a => intro h; simp only [BC.Value.substLifetimes]
  | tuple τs ih =>
      intro h
      simp only [BC.Value.allLifetimes] at h
      simp only [BC.Value.substLifetimes]
      exact congrArg BC.Value.tuple
        (map_fixed (fun τ hτ => ih τ hτ (allLifetimes_support_of_mem h hτ)))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [BC.Value.substLifetimes, option_fixed h.1.1, ihp h.1.2, ihc h.2]
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [BC.Value.substLifetimes, option_fixed h.1, ih h.2]
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [BC.Value.substLifetimes, option_fixed h.1, ih h.2]
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [BC.Value.substLifetimes, option_fixed h.1, ih h.2]
  | box τ ih =>
      intro h
      simp only [BC.Value.allLifetimes] at h
      simp only [BC.Value.substLifetimes]
      exact congrArg BC.Value.box (ih h)
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at h
      have ht := map_fixed (fun τ hτ => ih τ hτ (allLifetimes_support_of_mem h.2 hτ))
      simp only [BC.Value.substLifetimes, lifetime_args_fixed h.1, ht]
  | cons T n αs τs υs ihτ ihυ =>
      intro h
      simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at h
      have ht := map_fixed (fun τ hτ => ihτ τ hτ (allLifetimes_support_of_mem h.1.2 hτ))
      have hv := map_fixed (fun υ hυ => ihυ υ hυ (allLifetimes_support_of_mem h.2 hυ))
      simp only [BC.Value.substLifetimes, lifetime_args_fixed h.1.1, ht, hv]
  | bot τ ih =>
      intro h
      simp only [BC.Value.allLifetimes] at h
      simp only [BC.Value.substLifetimes]
      exact congrArg BC.Value.bot (ih h)

theorem substLifetimes_subst_comm {σ : BC.Subst} {ρ ρ' : Lifetime → Lifetime}
    (hcomm : ∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α))
    (hvars : ∀ a, (σ.applyTy a).substLifetimes ρ' = σ.applyTy a) :
    ∀ τ : BC.Value, (τ.subst σ).substLifetimes ρ' = (τ.substLifetimes ρ).subst σ := by
  have hL : σ.lft = σ.applyLft := by rfl
  have hT : σ.ty = σ.applyTy := by rfl
  intro τ
  induction τ using BC.Value.induct with
  | lit l => simp only [BC.Value.subst, BC.Value.substLifetimes]
  | var a => simp only [BC.Value.subst, BC.Value.substLifetimes, hT, hvars]
  | tuple τs ih =>
      simp only [BC.Value.subst, BC.Value.substLifetimes, List.map_map]
      exact congrArg BC.Value.tuple (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.subst, BC.Value.substLifetimes, hL, Option.map_map,
        Function.comp_def, hcomm, ihp, ihc]
  | shrBorrow α τ ih =>
      simp only [BC.Value.subst, BC.Value.substLifetimes, hL, Option.map_map,
        Function.comp_def, hcomm, ih]
  | mutLoan α τ ih =>
      simp only [BC.Value.subst, BC.Value.substLifetimes, hL, Option.map_map,
        Function.comp_def, hcomm, ih]
  | shrLoan α τ ih =>
      simp only [BC.Value.subst, BC.Value.substLifetimes, hL, Option.map_map,
        Function.comp_def, hcomm, ih]
  | box τ ih => simp only [BC.Value.subst, BC.Value.substLifetimes, ih]
  | adt T αs τs ih =>
      simp only [BC.Value.subst, BC.Value.substLifetimes, hL, List.map_map,
        Option.map_map, Function.comp_def, hcomm]
      exact congrArg (BC.Value.adt T _) (List.map_congr_left ih)
  | cons T n αs τs υs ihτ ihυ =>
      simp only [BC.Value.subst, BC.Value.substLifetimes, hL, List.map_map,
        Option.map_map, Function.comp_def, hcomm]
      exact congrArg₂ (BC.Value.cons T n _) (List.map_congr_left ihτ) (List.map_congr_left ihυ)
  | bot τ ih => simp only [BC.Value.subst, BC.Value.substLifetimes, ih]

end BorrowCheck.LLBCA.Call

end
