module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Fresh
public import BorrowCheck.BC.Proofs.Variance

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem lftArg_of_signature {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} (hnd : f_d.lifetimes.Nodup)
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    {α : Lifetime} (hα : α ∈ f_d.lifetimes) :
    f_d.binders.lftArg (αs.map some) α = some (σ.applyLft α) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
  have hnd' : (f_d.binders.lifetimes.map BC.LftBinder.name).Nodup := by
    simpa [BC.FunDecl.binders, Function.comp_def] using hnd
  have hi' : i < f_d.binders.lifetimes.length := by
    simpa [BC.FunDecl.binders] using hi
  have harg := hσ i f_d.lifetimes[i] (List.getElem?_eq_getElem hi)
  have hpos := BC.TypeDecl.lftArg_getElem (αs := αs.map some) hnd' hi'
  simpa [BC.FunDecl.binders, List.getElem?_map, harg] using hpos

theorem tyArg_of_signature {f_d : BC.FunDecl} {σ : BC.Subst}
    {τs : List BC.Value} (hnd : f_d.typeVars.Nodup)
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    {a : String} (ha : a ∈ f_d.typeVars) :
    f_d.binders.tyArg τs a = some (σ.applyTy a) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  have hnd' : (f_d.binders.typeVars.map BC.TyVarBinder.name).Nodup := by
    simpa [BC.FunDecl.binders, Function.comp_def] using hnd
  have hj' : j < f_d.binders.typeVars.length := by
    simpa [BC.FunDecl.binders] using hj
  have harg := hσ j f_d.typeVars[j] (List.getElem?_eq_getElem hj)
  have hpos := BC.TypeDecl.tyArg_getElem (τs := τs) hnd' hj'
  simpa [BC.FunDecl.binders, harg] using hpos

private theorem forall_foldl_union {A B : Type*} [DecidableEq B]
    (P : B → Prop) (f : A → Finset B) (xs : List A) (s : Finset B) :
    (∀ b ∈ xs.foldl (fun acc x => acc ∪ f x) s, P b) ↔
      (∀ b ∈ s, P b) ∧ ∀ x ∈ xs, ∀ b ∈ f x, P b := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
      simp [List.foldl_cons, ih, Finset.mem_union, or_imp, forall_and, and_assoc]

private theorem support_list {A B : Type*} [DecidableEq B]
    {P : B → Prop} {f : A → Finset B} {xs : List A}
    (h : ∀ b ∈ xs.foldl (fun acc x => acc ∪ f x) ∅, P b)
    {x : A} (hx : x ∈ xs) : ∀ b ∈ f x, P b :=
  ((forall_foldl_union P f xs ∅).mp h).2 x hx

theorem allLifetimes_support_of_mem {P : Lifetime → Prop} {τs : List BC.Value}
    (h : ∀ α ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅, P α)
    {τ : BC.Value} (hτ : τ ∈ τs) : ∀ α ∈ τ.allLifetimes, P α :=
  support_list h hτ

private theorem option_subst_eq {σ : BC.Subst} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {α : Option Lifetime}
    (h : ∀ β ∈ α.toList.toFinset, T_d.lftArg αs β = some (σ.applyLft β)) :
    α.map σ.lft = α.bind (T_d.lftArg αs) := by
  cases α with
  | none => rfl
  | some β => exact (h β (by simp)).symm

private theorem options_subst_eq {σ : BC.Subst} {T_d : BC.TypeDecl}
    {αs βs : List (Option Lifetime)}
    (h : ∀ β ∈ (βs.flatMap Option.toList).toFinset,
      T_d.lftArg αs β = some (σ.applyLft β)) :
    βs.map (fun β => β.map σ.lft) =
      βs.map (fun β => β.bind (T_d.lftArg αs)) := by
  apply List.map_congr_left
  intro β hβ
  apply option_subst_eq
  intro γ hγ
  exact h γ (List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨β, hβ, List.mem_toFinset.mp hγ⟩))

/-- Total body substitution agrees with declaration substitution wherever every
    occurring lifetime and type variable has the same supplied argument. The
    lifetime support includes bottom annotations. -/
theorem subst_eq_substDecl_of_support {σ : BC.Subst} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value} (τ : BC.Value) :
    (∀ α ∈ τ.allLifetimes, T_d.lftArg αs α = some (σ.applyLft α)) →
    (∀ a ∈ τ.typeVars, T_d.tyArg τs a = some (σ.applyTy a)) →
    τ.subst σ = τ.substDecl T_d αs τs := by
  induction τ using BC.Value.induct with
  | lit l => intro _ _; simp [BC.Value.subst, BC.Value.substDecl]
  | symbolic s l => intro hl ht; simp only [BC.Value.subst, BC.Value.substDecl]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hl ht
      simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
      simp only [BC.Value.typeVars, Finset.mem_union, or_imp, forall_and] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, ih₀ hl.1 ht.1, ih₁ hl.2 ht.2]
  | var a =>
      intro _ ht
      rw [BC.Value.subst, BC.Value.substDecl, ht a (by simp [BC.Value.typeVars])]
      rfl
  | tuple vs ih =>
      intro hl ht
      simp only [BC.Value.allLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.substDecl]
      apply congrArg BC.Value.tuple
      apply List.map_congr_left
      intro v hv
      exact ih v hv (support_list hl hv) (support_list ht hv)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hl ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun β hb => hl β (by simp [BC.Value.allLifetimes, hb]))
      have hp := ihp
        (fun β hb => hl β (by simp [BC.Value.allLifetimes, hb]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      have hc := ihc
        (fun β hb => hl β (by simp [BC.Value.allLifetimes, hb]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hp, hc]
  | shrBorrow α τ ih =>
      intro hl ht
      simp only [BC.Value.typeVars] at ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun β hb => hl β (by simp [BC.Value.allLifetimes, hb]))
      have hτ := ih (fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])) ht
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hτ]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hl ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ]))
      have hb := option_subst_eq (σ := σ) (α := β)
        (fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ]))
      have hp := ihp
        (fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      have hc := ihc
        (fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      have hf := ihf
        (fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hb, hp, hc, hf]
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hl ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ]))
      have hb := option_subst_eq (σ := σ) (α := β)
        (fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ]))
      have hp := ihp
        (fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      have hf := ihf
        (fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hb, hp, hf]
  | mutLoan α τ ih =>
      intro hl ht
      simp only [BC.Value.typeVars] at ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun β hb => hl β (by simp [BC.Value.allLifetimes, hb]))
      have hτ := ih (fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])) ht
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hτ]
  | shrLoan α τ ih =>
      intro hl ht
      simp only [BC.Value.typeVars] at ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun β hb => hl β (by simp [BC.Value.allLifetimes, hb]))
      have hτ := ih (fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])) ht
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hτ]
  | box τ ih =>
      intro hl ht
      simp only [BC.Value.allLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      simpa only [BC.Value.subst, BC.Value.substDecl] using
        congrArg BC.Value.box (ih hl ht)
  | adt T βs vs ih =>
      intro hl ht
      simp only [BC.Value.allLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      have hβ := options_subst_eq (σ := σ) (βs := βs)
        (fun β hb => hl β (Finset.mem_union_left _ hb))
      have hv : vs.map (BC.Value.subst σ) =
          vs.map (BC.Value.substDecl T_d αs τs) := by
        apply List.map_congr_left
        intro v hv
        exact ih v hv
          (support_list (fun β hb => hl β (Finset.mem_union_right _ hb)) hv)
          (support_list ht hv)
      simp only [BC.Value.subst, BC.Value.substDecl, hβ, hv]
  | cons T n vs ws ihv ihw =>
      intro hl ht
      simp only [BC.Value.allLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      have hv : vs.map (BC.Value.subst σ) =
          vs.map (BC.Value.substDecl T_d αs τs) := by
        apply List.map_congr_left
        intro v hv
        exact ihv v hv
          (support_list (fun β hb => hl β (Finset.mem_union_left _ hb)) hv)
          (support_list (fun a ha => ht a (Finset.mem_union_left _ ha)) hv)
      have hw : ws.map (BC.Value.subst σ) =
          ws.map (BC.Value.substDecl T_d αs τs) := by
        apply List.map_congr_left
        intro w hw
        exact ihw w hw
          (support_list (fun β hb => hl β (Finset.mem_union_right _ hb)) hw)
          (support_list (fun a ha => ht a (Finset.mem_union_right _ ha)) hw)
      simp only [BC.Value.subst, BC.Value.substDecl, hv, hw]
  | bot τ ih =>
      intro hl ht
      simp only [BC.Value.allLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      simpa only [BC.Value.subst, BC.Value.substDecl] using
        congrArg BC.Value.bot (ih hl ht)
  | fnPtr vs τ ihv ih =>
      intro hl ht
      simp only [BC.Value.allLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      have hv : vs.map (BC.Value.subst σ) =
          vs.map (BC.Value.substDecl T_d αs τs) := by
        apply List.map_congr_left
        intro v hv
        exact ihv v hv
          (support_list (fun β hb => hl β (Finset.mem_union_left _ hb)) hv)
          (support_list (fun a ha => ht a (Finset.mem_union_left _ ha)) hv)
      have hτ := ih (fun β hb => hl β (Finset.mem_union_right _ hb))
        (fun a ha => ht a (Finset.mem_union_right _ ha))
      simp only [BC.Value.subst, BC.Value.substDecl, hv, hτ]

/-- The two call substitutions coincide on scoped signature types. This does
    not require injective actual lifetime arguments, nor does it assert that
    fresh layout lifetimes in arbitrary local types are signature-bound. -/
theorem subst_eq_substFunDecl {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {τ : BC.Value}
    (hnα : f_d.lifetimes.Nodup) (hnτ : f_d.typeVars.Nodup)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hα : ∀ α ∈ τ.allLifetimes, α ∈ f_d.lifetimes)
    (hτ : ∀ a ∈ τ.typeVars, a ∈ f_d.typeVars) :
    τ.subst σ = τ.substFunDecl f_d αs τs := by
  exact subst_eq_substDecl_of_support τ
    (fun α ha => lftArg_of_signature hnα hσlft (hα α ha))
    (fun a ha => tyArg_of_signature hnτ hσty (hτ a ha))

theorem subst_eq_substFunDecl_of_signature {D : BC.DeclCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {τ : BC.Value}
    (hwf : f_d.WellFormed D)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hτ : τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output]) :
    τ.subst σ = τ.substFunDecl f_d αs τs := by
  obtain ⟨hα, ht⟩ := hwf.2.2.2.2.1 τ hτ
  exact subst_eq_substFunDecl hwf.1 hwf.2.1 hσlft hσty
    (fun α ha => List.mem_toFinset.mp (hα ha))
    (fun a ha => List.mem_toFinset.mp (ht ha))

private theorem allValid_map {Γ : BC.LftCtx} {σ : BC.Subst} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, (τ.subst σ).AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ (τs.map (BC.Value.subst σ)) := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun τ ht => h τ (List.mem_cons_of_mem _ ht))⟩

private theorem option_subst_live {Γ : BC.LftCtx} {σ : BC.Subst}
    (α : Option Lifetime)
    (h : ∀ β ∈ α.toList.toFinset, BC.LftLive Γ (σ.applyLft β)) :
    BC.LftLiveOpt Γ (α.map σ.lft) := by
  cases α with
  | none => trivial
  | some β => exact h β (by simp)

/-- Instantiation preserves lifetime validity when each occurring binder is
    replaced by an actually live name or an actually valid type. -/
theorem subst_allValid_of_support {Γ : BC.LftCtx} {σ : BC.Subst} (τ : BC.Value) :
    (∀ α ∈ τ.allLifetimes, BC.LftLive Γ (σ.applyLft α)) →
    (∀ a ∈ τ.typeVars, (σ.applyTy a).AllValidLifetimes Γ) →
    (τ.subst σ).AllValidLifetimes Γ := by
  induction τ using BC.Value.induct with
  | lit l =>
      intro _ _
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
  | symbolic s l =>
      intro hl ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hl ht
      simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
      simp only [BC.Value.typeVars, Finset.mem_union, or_imp, forall_and] at ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact ⟨ih₀ hl.1 ht.1, ih₁ hl.2 ht.2⟩
  | var a =>
      intro _ ht
      simpa only [BC.Value.subst, BC.Subst.applyTy] using
        ht a (by simp [BC.Value.typeVars])
  | bot τ ih =>
      intro _ _
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
  | fnPtr τs τ ihs ih =>
      intro hl ht
      simp only [BC.Value.allLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      refine ⟨allValid_map (fun τ' hτ' => ?_), ih (fun β hb => hl β (Finset.mem_union_right _ hb))
        (fun a ha => ht a (Finset.mem_union_right _ ha))⟩
      exact ihs τ' hτ' (support_list (fun β hb => hl β (Finset.mem_union_left _ hb)) hτ')
        (support_list (fun a ha => ht a (Finset.mem_union_left _ ha)) hτ')
  | tuple τs ih =>
      intro hl ht
      simp only [BC.Value.allLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      apply allValid_map
      intro τ hτ
      exact ih τ hτ (support_list hl hτ) (support_list ht hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hl ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      refine ⟨option_subst_live α ?_, ihp ?_ ?_, ihc ?_ ?_⟩
      · exact fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])
      · exact fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])
      · exact fun a ha => ht a (by simp [BC.Value.typeVars, ha])
      · exact fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])
      · exact fun a ha => ht a (by simp [BC.Value.typeVars, ha])
  | shrBorrow α τ ih =>
      intro hl ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      refine ⟨option_subst_live α ?_, ih ?_ ht⟩
      · exact fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])
      · exact fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])
  | mutLoan α τ ih =>
      intro hl ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      refine ⟨option_subst_live α ?_, ih ?_ ht⟩
      · exact fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])
      · exact fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])
  | shrLoan α τ ih =>
      intro hl ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      refine ⟨option_subst_live α ?_, ih ?_ ht⟩
      · exact fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])
      · exact fun β hb => hl β (by simp [BC.Value.allLifetimes, hb])
  | box τ ih =>
      simpa only [BC.Value.allLifetimes, BC.Value.typeVars, BC.Value.subst,
        BC.Value.AllValidLifetimes] using ih
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hl ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      refine ⟨option_subst_live α ?_, option_subst_live β ?_,
        ihp ?_ ?_, ihc ?_ ?_, ihf ?_ ?_⟩
      · exact fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ])
      · exact fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ])
      · exact fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ])
      · exact fun a ha => ht a (by simp [BC.Value.typeVars, ha])
      · exact fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ])
      · exact fun a ha => ht a (by simp [BC.Value.typeVars, ha])
      · exact fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ])
      · exact fun a ha => ht a (by simp [BC.Value.typeVars, ha])
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hl ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      refine ⟨option_subst_live α ?_, option_subst_live β ?_, ihp ?_ ?_, ihf ?_ ?_⟩
      · exact fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ])
      · exact fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ])
      · exact fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ])
      · exact fun a ha => ht a (by simp [BC.Value.typeVars, ha])
      · exact fun γ hγ => hl γ (by simp [BC.Value.allLifetimes, hγ])
      · exact fun a ha => ht a (by simp [BC.Value.typeVars, ha])
  | adt T αs τs ih =>
      intro hl ht
      simp only [BC.Value.allLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      refine ⟨?_, allValid_map ?_⟩
      · intro α hα
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        apply option_subst_live
        intro γ hγ
        exact hl γ (Finset.mem_union_left _ (List.mem_toFinset.mpr
          (List.mem_flatMap.mpr ⟨β, hβ, List.mem_toFinset.mp hγ⟩)))
      · intro τ hτ
        exact ih τ hτ
          (support_list (fun β hb => hl β (Finset.mem_union_right _ hb)) hτ)
          (support_list ht hτ)
  | cons T n τs υs iht ihv =>
      intro hl ht
      simp only [BC.Value.allLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      apply allValid_map
      intro υ hυ
      exact ihv υ hυ
        (support_list (fun β hb => hl β (Finset.mem_union_right _ hb)) hυ)
        (support_list (fun a ha => ht a (Finset.mem_union_right _ ha)) hυ)

theorem signature_subst_allValid {D : BC.DeclCtx} {f_d : BC.FunDecl}
    {Γ : BC.LftCtx} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    (hwf : f_d.WellFormed D)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hαs : ∀ α ∈ αs, BC.LftLive Γ α)
    (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    {τ : BC.Value} (hτ : τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output]) :
    (τ.subst σ).AllValidLifetimes Γ := by
  obtain ⟨hl, ht⟩ := hwf.2.2.2.2.1 τ hτ
  apply subst_allValid_of_support
  · intro α hα
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hl hα))
    exact hαs _ (List.mem_of_getElem? (hσlft i α
      (heq ▸ List.getElem?_eq_getElem hi)))
  · intro a ha
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (ht ha))
    exact hτs _ (List.mem_of_getElem? (hσty j a
      (heq ▸ List.getElem?_eq_getElem hj)))

end BorrowCheck.LLBCA.Call

end
