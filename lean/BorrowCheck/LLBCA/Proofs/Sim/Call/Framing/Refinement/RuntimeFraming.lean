module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.DeclaredEntry
public import BorrowCheck.LLBCA.Proofs.FullLifetimes
import BorrowCheck.Tactics.Termination
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem forall_support {A : Type*} (f : A → Finset Lifetime)
    (P : Lifetime → Prop) (xs : List A) (s : Finset Lifetime) :
    (∀ α ∈ xs.foldl (fun acc x => acc ∪ f x) s, P α) ↔
      (∀ α ∈ s, P α) ∧ ∀ x ∈ xs, ∀ α ∈ f x, P α := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
      simp [List.foldl_cons, ih, Finset.mem_union, or_imp, forall_and, and_assoc]

private theorem map_fixed {A : Type*} {f : A → A} {xs : List A}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  calc
    _ = xs.map id := List.map_congr_left h
    _ = xs := List.map_id xs

private theorem optional_fixed {ρ : Lifetime → Lifetime} {α : Option Lifetime}
    (h : ∀ β ∈ optionalLifetimeSet α, ρ β = β) : α.map ρ = α := by
  cases α with
  | none => rfl
  | some α => exact congrArg some (h α (Finset.mem_singleton_self _))

private theorem type_list_fixed {ρ : Lifetime → Lifetime} {τs : List BC.Ty}
    (h : ∀ α ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅, ρ α = α) :
    τs.map (BC.Ty.substLifetimes ρ) = τs :=
  map_fixed (fun τ hτ => substLifetimes_fixed τ (fullLifetimes_support_of_mem h hτ))

private theorem lftSet_fixed {ρ : Lifetime → Lifetime} {Α : BC.LftSet}
    (h : ∀ α ∈ lftSetLifetimes Α, ρ α = α) :
    Α.image (Option.map ρ) = Α := by
  conv_rhs => rw [← Finset.image_id (s := Α)]
  apply Finset.image_congr
  intro o ho
  cases o with
  | none => rfl
  | some a =>
      have ha : a ∈ lftSetLifetimes Α :=
        Finset.mem_biUnion.mpr ⟨some a, ho, by simp only [optionalLifetimeSet,
          Finset.mem_singleton]⟩
      simp only [Option.map_some, id_eq, h a ha]

/-- Fixing full runtime support fixes the value itself, including bottom
layouts, opaque payloads, stored initial views and ghost wrappers. -/
theorem runtimeValue_substLifetimes_fixed {ρ : Lifetime → Lifetime} (v : Value)
    (h : ∀ α ∈ v.fullLifetimes, ρ α = α) : v.substLifetimes ρ = v := by
  cases v with
  | lit l => simp only [Value.substLifetimes]
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [Value.substLifetimes, type_list_fixed h.1.1, substLifetimes_fixed τ_fn h.1.2,
        substLifetimes_fixed τ_fn_0 h.2]
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [Value.substLifetimes, runtimeValue_substLifetimes_fixed v h.1.1,
        substLifetimes_fixed τ_i_0 h.1.2, substLifetimes_fixed τ h.2]
  | var name v =>
      simp only [Value.fullLifetimes] at h
      simp only [Value.substLifetimes, runtimeValue_substLifetimes_fixed v h]
  | tuple vs =>
      simp only [Value.fullLifetimes] at h
      simp only [Value.substLifetimes]
      apply congrArg Value.tuple
      apply map_fixed
      intro v hv
      exact runtimeValue_substLifetimes_fixed v
        (((forall_support Value.fullLifetimes _ vs ∅).mp h).2 v hv)
  | mutLoan vis ℓ α₀ α τ_f τs =>
      simp only [Value.fullLifetimes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, or_imp, forall_and, forall_eq] at h
      simp only [Value.substLifetimes, h.1.1.1, h.1.1.2,
        substLifetimes_fixed τ_f h.1.2, type_list_fixed h.2]
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      simp only [Value.fullLifetimes, Finset.mem_union, Finset.mem_singleton,
        or_imp, forall_and, forall_eq] at h
      simp only [Value.substLifetimes, h.1.1.1.1, optional_fixed h.1.1.1.2,
        substLifetimes_fixed τ_p_0 h.1.1.2, substLifetimes_fixed τ_p h.1.2,
        runtimeValue_substLifetimes_fixed v h.2]
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none =>
          simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
          simp only [Value.substLifetimes, optional_fixed h.1.1.1.1,
            substLifetimes_fixed τ_p_0 h.1.1.1.2, substLifetimes_fixed τ_p h.1.1.2,
            substLifetimes_fixed τ_c_0 h.1.2, substLifetimes_fixed τ_c h.2]
      | some v =>
          simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
          simp only [Value.substLifetimes, optional_fixed h.1.1.1.1.1,
            substLifetimes_fixed τ_p_0 h.1.1.1.1.2, substLifetimes_fixed τ_p h.1.1.1.2,
            substLifetimes_fixed τ_c_0 h.1.1.2, substLifetimes_fixed τ_c h.1.2,
            runtimeValue_substLifetimes_fixed v h.2]
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [Value.substLifetimes, lftSet_fixed h.1.1.1, optional_fixed h.1.1.2,
        substLifetimes_fixed τ_f h.1.2, type_list_fixed h.2]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [Value.substLifetimes, lftSet_fixed h.1.1.1.1.1.1,
        optional_fixed h.1.1.1.1.1.2, substLifetimes_fixed τ_p_0 h.1.1.1.1.2,
        substLifetimes_fixed τ_p h.1.1.1.2, substLifetimes_fixed τ_c_0 h.1.1.2,
        substLifetimes_fixed τ_c h.1.2, runtimeValue_substLifetimes_fixed v h.2]
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      simp only [Value.fullLifetimes, Finset.mem_union, Finset.mem_singleton,
        or_imp, forall_and, forall_eq] at h
      simp only [Value.substLifetimes, h.1.1.1.1.1, optional_fixed h.1.1.1.1.2,
        substLifetimes_fixed τ_p_0 h.1.1.1.2,
        substLifetimes_fixed τ_p h.1.1.2, substLifetimes_fixed τ_c h.1.2,
        runtimeValue_substLifetimes_fixed v h.2]
  | virtualMutLoan α₀ α v τ_f τs =>
      simp only [Value.fullLifetimes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, or_imp, forall_and, forall_eq] at h
      simp only [Value.substLifetimes, h.1.1.1.1, h.1.1.1.2,
        runtimeValue_substLifetimes_fixed v h.1.1.2,
        substLifetimes_fixed τ_f h.1.2, type_list_fixed h.2]
  | fakeMutLoan α v =>
      simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [Value.substLifetimes, optional_fixed h.1,
        runtimeValue_substLifetimes_fixed v h.2]
  | shrLoan vis ℓ α v =>
      simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      simp only [Value.substLifetimes, optional_fixed h.1,
        runtimeValue_substLifetimes_fixed v h.2]
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.fullLifetimes, Finset.mem_union, Finset.mem_singleton,
        or_imp, forall_and, forall_eq] at h
      simp only [Value.substLifetimes, h.1.1.1, substLifetimes_fixed τ₀ h.1.1.2,
        optional_fixed h.1.2, substLifetimes_fixed τ h.2]
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      simp only [Value.fullLifetimes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, or_imp, forall_and, forall_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨ha₀, ha, hb₀⟩, hb⟩, hp⟩, hf₀⟩, hf⟩, hts⟩ := h
      simp only [Value.substLifetimes, ha₀, ha, hb₀, optional_fixed hb,
        substLifetimes_fixed p hp, substLifetimes_fixed f₀ hf₀, substLifetimes_fixed f hf,
        type_list_fixed hts]
  | activatedResBorrow α p β f v =>
      simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      obtain ⟨⟨⟨⟨ha, hb⟩, hp⟩, hf⟩, hv⟩ := h
      simp only [Value.substLifetimes, optional_fixed ha, optional_fixed hb,
        substLifetimes_fixed p hp, substLifetimes_fixed f hf,
        runtimeValue_substLifetimes_fixed v hv]
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      simp only [Value.fullLifetimes, Finset.mem_union, Finset.mem_singleton,
        or_imp, forall_and, forall_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hA, hb₀⟩, hb⟩, hf₀⟩, hf⟩, hp⟩, hts⟩ := h
      simp only [Value.substLifetimes, lftSet_fixed hA, hb₀, optional_fixed hb,
        substLifetimes_fixed f₀ hf₀, substLifetimes_fixed f hf, substLifetimes_fixed p hp,
        type_list_fixed hts]
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      simp only [Value.fullLifetimes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, or_imp, forall_and, forall_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨ha₀, hb₀⟩, ha⟩, hb⟩, hp⟩, hv⟩, hf⟩, hts⟩ := h
      simp only [Value.substLifetimes, ha₀, hb₀, optional_fixed hb, optional_fixed ha,
        substLifetimes_fixed p hp, runtimeValue_substLifetimes_fixed v hv,
        substLifetimes_fixed f hf, type_list_fixed hts]
  | activatedResLoan α p c β f v =>
      simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      obtain ⟨⟨⟨⟨⟨ha, hb⟩, hp⟩, hc⟩, hf⟩, hv⟩ := h
      simp only [Value.substLifetimes, optional_fixed ha, optional_fixed hb,
        substLifetimes_fixed p hp, substLifetimes_fixed c hc,
        substLifetimes_fixed f hf, runtimeValue_substLifetimes_fixed v hv]
  | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
      simp only [Value.fullLifetimes, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, or_imp, forall_and, forall_eq] at h
      obtain ⟨⟨⟨⟨hA, hb₀, hb⟩, hf⟩, hv⟩, hts⟩ := h
      simp only [Value.substLifetimes, lftSet_fixed hA, hb₀, hb, substLifetimes_fixed f hf,
        runtimeValue_substLifetimes_fixed v hv, type_list_fixed hts]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
          simp only [Value.substLifetimes, optional_fixed h.1.1, substLifetimes_fixed τ₀ h.1.2,
            substLifetimes_fixed τ h.2]
      | some v =>
          simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
          simp only [Value.substLifetimes, optional_fixed h.1.1.1,
            substLifetimes_fixed τ₀ h.1.1.2, substLifetimes_fixed τ h.1.2,
            runtimeValue_substLifetimes_fixed v h.2]
  | box v =>
      simp only [Value.fullLifetimes] at h
      simp only [Value.substLifetimes, runtimeValue_substLifetimes_fixed v h]
  | adt T n cons αs τs vs ηs ζ φ =>
      simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      have hl : αs.map (fun (αs, θ₀) => (αs.map (fun α => α.map ρ), θ₀.substLifetimes ρ)) = αs := by
        cases αs with
        | none => rfl
        | some p =>
            obtain ⟨αs, θ₀⟩ := p
            have hh := h.1.1.1.1
            simp only [headerAllLifetimes, Finset.mem_union, or_imp, forall_and] at hh
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
            refine ⟨?_, substLifetimes_fixed θ₀ hh.2⟩
            apply map_fixed
            intro α hα
            apply optional_fixed
            intro β hβ
            apply hh.1 β
            apply List.mem_toFinset.mpr
            apply List.mem_flatMap.mpr
            refine ⟨α, by simpa using hα, ?_⟩
            cases α with
            | none => simp [optionalLifetimeSet] at hβ
            | some α => simpa [optionalLifetimeSet] using hβ
      have hv : vs.map (Value.substLifetimes ρ) = vs := by
        apply map_fixed
        intro v hv
        exact runtimeValue_substLifetimes_fixed v
          (((forall_support Value.fullLifetimes _ vs ∅).mp h.2).2 v hv)
      have hη : ηs.map ρ = ηs := map_fixed fun η hη => h.1.1.2 η (List.mem_toFinset.mpr hη)
      simp only [Value.substLifetimes, hl, type_list_fixed h.1.1.1.2, hv, hη,
        optional_fixed h.1.2]
  | variants T n τs vs V =>
      simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
      have hty := substLifetimes_fixed (BC.Ty.variants T τs V) h.1
      rw [BC.Ty.substLifetimes_variants] at hty
      obtain ⟨-, hτs, hV⟩ := BC.Ty.variants.inj hty
      have hv : vs.map (Value.substLifetimes ρ) = vs := by
        apply map_fixed
        intro v hv
        exact runtimeValue_substLifetimes_fixed v
          (((forall_support Value.fullLifetimes _ vs ∅).mp h.2).2 v hv)
      simp only [Value.substLifetimes, hτs, hv]
      conv_rhs => rw [← hV]
      congr 1
      apply List.map_congr_left
      intro x hx
      cases x with
      | none => rfl
      | some υs => rfl
  | bot v τ =>
      cases v with
      | none =>
          simp only [Value.fullLifetimes] at h
          simp only [Value.substLifetimes, substLifetimes_fixed τ h]
      | some v =>
          simp only [Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at h
          simp only [Value.substLifetimes, runtimeValue_substLifetimes_fixed v h.2,
            substLifetimes_fixed τ h.1]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

/-- Full-support identity lifts to all frames without consulting the BC image. -/
theorem runtimeEnv_substLifetimes_fixed {ρ : Lifetime → Lifetime} (Ω : Env)
    (h : ∀ α ∈ Ω.fullLifetimeSet, ρ α = α) : Ω.substLifetimes ρ = Ω := by
  have hb := ((forall_support (fun p : Binder × Value => p.2.fullLifetimes)
    _ Ω.bindings ∅).mp (fun α hα => h α (Finset.mem_union_left _ hα))).2
  have hu : ∀ c ∈ Ω.upConstraints, BC.LftConstraint.substLifetimes ρ c = c := by
    intro c hc
    have hs : ρ c.shorter = c.shorter := h c.shorter
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_insert_self _ _⟩))
    have hl : ρ c.longer = c.longer := h c.longer
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
    cases c
    simp only [BC.LftConstraint.substLifetimes, hs, hl]
  cases Ω with
  | mk es U =>
      apply congrArg₂ Env.mk
      · apply map_fixed
        intro e he
        cases e with
        | frame => rfl
        | binding b v =>
            have hm : (b, v) ∈ (Env.mk es U).bindings := by
              simp only [Env.bindings]
              exact List.mem_filterMap.mpr ⟨.binding b v, he, rfl⟩
            exact congrArg (EnvElem.binding b) (runtimeValue_substLifetimes_fixed v (hb _ hm))
      · calc U.image (BC.LftConstraint.substLifetimes ρ)
          _ = U.image id := Finset.image_congr hu
          _ = U := Finset.image_id

/-- The off-signature lift fixes the actual caller value representation, not
only its visible lifetime support or BC image. -/
theorem exists_renaming_lift_framed {Γ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {αs : List Lifetime} {τs : List BC.Ty} {Ω : Env} {ρ : Lifetime → Lifetime}
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs Ω) (hfull : SubstFreshFull σ f_d τs Ω)
    (hinj : Function.Injective ρ) (hfixed : ∀ α ∈ f_d.lifetimes, ρ α = α) :
    ∃ ρ' : Lifetime → Lifetime,
      Function.Injective ρ' ∧
      (∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α)) ∧
      (∀ α ∈ Γ.live, ρ' α = α) ∧
      (∀ τ ∈ τs, ∀ α ∈ τ.fullLifetimes, ρ' α = α) ∧
      Ω.substLifetimes ρ' = Ω := by
  obtain ⟨ρ', hi, hc, hl, ht, hr⟩ := exists_renaming_lift hσ hfresh hfull hinj hfixed
  exact ⟨ρ', hi, hc, hl, ht, runtimeEnv_substLifetimes_fixed Ω hr⟩

/-- The collapse map used by instantiated bodies also fixes all saved caller
values, even where their layout mentions a nonlive lifetime. -/
theorem collapse_lift_fixes_caller {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {τs : List BC.Ty} {Ω : Env} {α β : Lifetime}
    (hfull : SubstFreshFull σ f_d τs Ω) (ha : α ∉ f_d.lifetimes) :
    Ω.substLifetimes (fun γ => if γ = σ.applyLft α then σ.applyLft β else γ) = Ω := by
  apply runtimeEnv_substLifetimes_fixed
  intro γ hγ
  have hn : γ ≠ σ.applyLft α := fun he => (hfull α ha).2 (he ▸ hγ)
  exact if_neg hn

theorem substLifetimes_pushCallFrame (ρ : Lifetime → Lifetime) (Ω_c Ω : Env) :
    (Ω_c.pushCallFrame Ω).substLifetimes ρ =
      (Ω_c.substLifetimes ρ).pushCallFrame (Ω.substLifetimes ρ) := by
  simp only [Env.pushCallFrame, Env.substLifetimes, List.map_append, List.map_cons,
    Finset.image_union]

/-- The lifetimes of the other variants of a set of variants are lifetimes of its BC view (a
    local copy of `Value.lifetimes_variants_set_none_subset_toBC`, `Environment/VariantsValid.lean`,
    which this module does not import). -/
private theorem Value.lifetimes_variants_set_none_subset_toBC_rf {T : String} {n : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))} :
    (BC.Ty.variants T τs (V.set n none)).lifetimes ⊆
      (Value.variants T n τs vs V).toBC.lifetimes := by
  intro x hx
  obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hυs
  have hmn : m ≠ n := by
    rintro rfl
    simp at he
  rw [List.getElem_set_ne (Ne.symm hmn)] at he
  simp only [Value.toBC]
  refine BC.Ty.mem_lifetimes_variants.mpr ⟨υs, List.mem_iff_getElem.mpr ⟨m, by simpa using hm, ?_⟩,
    υ, hυ, hx⟩
  rw [List.getElem_set_ne (Ne.symm hmn)]
  exact he

/-- `Env.VariantsValid` from `Env.AllValidLifetimes` and the third conjunct of `hidden_wf` (a local
    copy of `Env.VariantsValid.of_hidden`, `Environment/VariantsValid.lean`). -/
private theorem Env.VariantsValid.of_hidden_rf {Γ : BC.LftCtx} {Ω : Env}
    (hal : Env.AllValidLifetimes Γ Ω)
    (h3 : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
      Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅) : Env.VariantsValid Γ Ω := by
  intro x v hv P T n τs vs V hvis hr
  have hV : (BC.Ty.variants T τs V).ValidLifetimes (Env.hctx Γ Ω) := ((hal _ hv).read hr).2
  rw [BC.Ty.allValidLifetimes_iff_lifetimes] at hV ⊢
  intro a ha
  have hlive := hV a (BC.Ty.mem_lifetimes_variants.mpr
    (by
      obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp ha
      exact ⟨υs, (List.mem_or_eq_of_mem_set hυs).resolve_right (by simp), υ, hυ, hx⟩))
  have hbc := Read.toBC_lifetimes_subset hr hvis
    (Value.lifetimes_variants_set_none_subset_toBC_rf ha)
  rcases Finset.mem_union.mp hlive with h | h
  · exact h
  · have hmem : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes := Finset.mem_inter.mpr ⟨h, hbc⟩
    rw [h3 x v hv] at hmem
    simp at hmem

/-- Select the constructive current-frame subtype at an arbitrary call-body
stage. Its exact suffix and counted acyclicity are part of the result. -/
theorem exists_subtype_framed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_c Ω : Env} {Ω_t : BC.Env}
    (hframe : EnvElem.frame ∉ Ω_c.elems) (hu : Ω_c.upConstraints = ∅)
    (hinv : Env.SimInvariant D Δ Γ [] (Ω_c.pushCallFrame Ω))
    (hs : BC.Env.Subtype D Δ.toBC Γ (Ω_c.pushCallFrame Ω).toBC Ω_t)
    (hv : BC.Env.ValidLifetimes Γ Ω_t)
    (hup_t : ∀ c ∈ (Ω_c.pushCallFrame Ω).upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω_t.bindings → β ∉ τ.lifetimes) :
    ∃ Ω'_c : Env,
      EnvElem.frame ∉ Ω'_c.elems ∧
      Reorg D Δ Γ (Ω_c.pushCallFrame Ω) Γ (Ω'_c.pushCallFrame Ω) ∧
      Env.SimInvariant D Δ Γ [] (Ω'_c.pushCallFrame Ω) ∧
      (Ω'_c.pushCallFrame Ω).toBC = Ω_t := by
  have hw : Env.WellFormedAndLive D Δ Γ (Ω_c.pushCallFrame Ω) := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨bs, hr, hsub, hi, ht⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hinv hs hv hw.declsWf hup_t
  have he := withCurFrame_pushCallFrame (Ω := Ω) hframe hu bs
  have hreorg : Reorg D Δ Γ (Ω_c.pushCallFrame Ω) Γ
      ((Ω_c.pushCallFrame Ω).withCurFrame bs) :=
    Reorg.single (.subtype rfl hsub hi.core.wellFormedAndLive.allLive
      (Env.VariantsValid.of_hidden_rf hi.core.wellFormedAndLive.allLive hi.hiddenWf.2.2.1))
  rw [he] at hreorg hi ht
  refine ⟨⟨bs.map (fun p => .binding p.1 p.2), ∅⟩, ?_, hreorg, hi, ht⟩
  simp only [List.mem_map]
  rintro ⟨p, hp, he⟩
  cases he

end BorrowCheck.LLBCA.Call

end
