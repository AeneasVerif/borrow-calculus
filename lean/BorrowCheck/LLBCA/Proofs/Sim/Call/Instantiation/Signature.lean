module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Fresh
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.AnnotationEquivalence
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem lftArg_of_signature {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {αs : List Lifetime} (hnd : f_d.lifetimes.Nodup)
    (hσ : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    {α : Lifetime} (hα : α ∈ f_d.lifetimes) :
    f_d.binders.lftArg (αs.map (fun α => some (BC.LftVar.free α))) α =
      some (BC.LftVar.free (σ.applyLft α)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
  have hnd' : (f_d.binders.lifetimes.map BC.LftBinder.name).Nodup := by
    simpa [BC.FunDecl.binders, Function.comp_def] using hnd
  have hi' : i < f_d.binders.lifetimes.length := by
    simpa [BC.FunDecl.binders] using hi
  have harg := hσ i f_d.lifetimes[i] (List.getElem?_eq_getElem hi)
  have hpos := BC.TypeDecl.lftArg_getElem
    (αs := αs.map (fun α => some (BC.LftVar.free α))) hnd' hi'
  simpa [BC.FunDecl.binders, List.getElem?_map, harg] using hpos

theorem tyArg_of_signature {f_d : BC.FunDecl} {σ : BC.RenSubst}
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

theorem forall_foldl_union {A B : Type*} [DecidableEq B]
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

theorem lifetimes_support_of_mem {P : Lifetime → Prop} {τs : List BC.Value}
    (h : ∀ α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, P α)
    {τ : BC.Value} (hτ : τ ∈ τs) : ∀ α ∈ τ.lifetimes, P α :=
  support_list h hτ

theorem fullLifetimes_support_of_mem {P : Lifetime → Prop} {τs : List BC.Value}
    (h : ∀ α ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅, P α)
    {τ : BC.Value} (hτ : τ ∈ τs) : ∀ α ∈ τ.fullLifetimes, P α :=
  support_list h hτ

private theorem option_subst_eq {σ : BC.RenSubst} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {α : Option BC.LftVar}
    (h : ∀ β ∈ BC.LftVar.freeLifetimes α,
      T_d.lftArg αs β = some (.free (σ.applyLft β))) :
    BC.LftVar.subst σ α = T_d.substLftVar αs α := by
  match α with
  | none => rfl
  | some (.bound _) => rfl
  | some (.free β) => exact (h β (by simp)).symm

private theorem options_subst_eq {σ : BC.RenSubst} {T_d : BC.TypeDecl}
    {αs βs : List (Option BC.LftVar)}
    (h : ∀ β ∈ (βs.flatMap (fun α => (BC.LftVar.toFree? α).toList)).toFinset,
      T_d.lftArg αs β = some (.free (σ.applyLft β))) :
    βs.map (BC.LftVar.subst σ) = βs.map (T_d.substLftVar αs) := by
  apply List.map_congr_left
  intro β hβ
  apply option_subst_eq
  intro γ hγ
  exact h γ (List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨β, hβ, List.mem_toFinset.mp hγ⟩))

private theorem constraints_subst_eq {σ : BC.RenSubst} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {C : List BC.LftVarConstraint}
    (h : ∀ β ∈ BC.LftVarConstraint.lifetimes C,
      T_d.lftArg αs β = some (.free (σ.applyLft β))) :
    C.map (fun c => (⟨BC.LftVar.subst σ c.shorter,
        BC.LftVar.subst σ c.longer⟩ : BC.LftVarConstraint)) =
      T_d.substConstraints αs C := by
  apply List.map_congr_left
  intro c hc
  rw [option_subst_eq (fun β hβ => h β
      (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hβ⟩)),
    option_subst_eq (fun β hβ => h β
      (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hβ⟩))]

private theorem tyArg_map' {T_d : BC.TypeDecl} {τs : List BC.Value}
    {e : BC.Value → BC.Value} {a : String} :
    T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [BC.TypeDecl.tyArg, h]
  | some j => simp [BC.TypeDecl.tyArg, h, List.getElem?_map]

/-- Total body substitution agrees with declaration substitution wherever every
    occurring lifetime and type variable has the same supplied argument. The
    lifetime support includes bottom annotations. -/
theorem subst_eq_substDecl_of_support {σ : BC.RenSubst} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value} (τ : BC.Value) :
    (∀ α ∈ τ.fullLifetimes, T_d.lftArg αs α = some (.free (σ.applyLft α))) →
    (∀ a ∈ τ.typeVars, T_d.tyArg τs a = some (σ.applyTy a)) →
    τ.subst σ = τ.substDecl T_d αs τs := by
  induction τ using BC.Value.induct generalizing σ αs τs with
  | lit l => intro _ _; simp [BC.Value.subst, BC.Value.substDecl]
  | symbolic s l => intro hl ht; simp only [BC.Value.subst, BC.Value.substDecl]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hl ht
      simp only [BC.Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at hl
      simp only [BC.Value.typeVars, Finset.mem_union, or_imp, forall_and] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, ih₀ hl.1 ht.1, ih₁ hl.2 ht.2]
  | var a =>
      intro _ ht
      rw [BC.Value.subst, BC.Value.substDecl, ht a (by simp [BC.Value.typeVars])]
      rfl
  | tuple vs ih =>
      intro hl ht
      simp only [BC.Value.fullLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.substDecl]
      apply congrArg BC.Value.tuple
      apply List.map_congr_left
      intro v hv
      exact ih v hv (support_list hl hv) (support_list ht hv)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hl ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun β hb => hl β (by simp [BC.Value.fullLifetimes, hb]))
      have hp := ihp
        (fun β hb => hl β (by simp [BC.Value.fullLifetimes, hb]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      have hc := ihc
        (fun β hb => hl β (by simp [BC.Value.fullLifetimes, hb]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hp, hc]
  | shrBorrow α τ ih =>
      intro hl ht
      simp only [BC.Value.typeVars] at ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun β hb => hl β (by simp [BC.Value.fullLifetimes, hb]))
      have hτ := ih (fun β hb => hl β (by simp [BC.Value.fullLifetimes, hb])) ht
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hτ]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hl ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun γ hγ => hl γ (by simp [BC.Value.fullLifetimes, hγ]))
      have hb := option_subst_eq (σ := σ) (α := β)
        (fun γ hγ => hl γ (by simp [BC.Value.fullLifetimes, hγ]))
      have hp := ihp
        (fun γ hγ => hl γ (by simp [BC.Value.fullLifetimes, hγ]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      have hc := ihc
        (fun γ hγ => hl γ (by simp [BC.Value.fullLifetimes, hγ]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      have hf := ihf
        (fun γ hγ => hl γ (by simp [BC.Value.fullLifetimes, hγ]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hb, hp, hc, hf]
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hl ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun γ hγ => hl γ (by simp [BC.Value.fullLifetimes, hγ]))
      have hb := option_subst_eq (σ := σ) (α := β)
        (fun γ hγ => hl γ (by simp [BC.Value.fullLifetimes, hγ]))
      have hp := ihp
        (fun γ hγ => hl γ (by simp [BC.Value.fullLifetimes, hγ]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      have hf := ihf
        (fun γ hγ => hl γ (by simp [BC.Value.fullLifetimes, hγ]))
        (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hb, hp, hf]
  | mutLoan α τ ih =>
      intro hl ht
      simp only [BC.Value.typeVars] at ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun β hb => hl β (by simp [BC.Value.fullLifetimes, hb]))
      have hτ := ih (fun β hb => hl β (by simp [BC.Value.fullLifetimes, hb])) ht
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hτ]
  | shrLoan α τ ih =>
      intro hl ht
      simp only [BC.Value.typeVars] at ht
      have ha := option_subst_eq (σ := σ) (α := α)
        (fun β hb => hl β (by simp [BC.Value.fullLifetimes, hb]))
      have hτ := ih (fun β hb => hl β (by simp [BC.Value.fullLifetimes, hb])) ht
      simp only [BC.Value.subst, BC.Value.substDecl, ha, hτ]
  | box τ ih =>
      intro hl ht
      simp only [BC.Value.fullLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      simpa only [BC.Value.subst, BC.Value.substDecl] using
        congrArg BC.Value.box (ih hl ht)
  | adt T βs vs ih =>
      intro hl ht
      simp only [BC.Value.fullLifetimes] at hl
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
      simp only [BC.Value.fullLifetimes] at hl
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
      simp only [BC.Value.fullLifetimes] at hl
      simp only [BC.Value.typeVars] at ht
      simpa only [BC.Value.subst, BC.Value.substDecl] using
        congrArg BC.Value.bot (ih hl ht)
  | fnPtr n C vs τ ihv ih =>
      intro hl ht
      simp only [BC.Value.fullLifetimes, Finset.mem_union, or_imp, forall_and] at hl
      simp only [BC.Value.typeVars, Finset.mem_union, or_imp, forall_and] at ht
      have hl' : ∀ β, T_d.lftArg (αs.map (·.map (BC.LftVar.shift 0))) β =
          some (.free (σ.applyLft β)) → T_d.lftArg (αs.map (·.map (BC.LftVar.shift 0))) β =
          some (.free (σ.shift.applyLft β)) := fun _ h => h
      have hshiftL : ∀ β, T_d.lftArg αs β = some (.free (σ.applyLft β)) →
          T_d.lftArg (αs.map (·.map (BC.LftVar.shift 0))) β =
            some (.free (σ.shift.applyLft β)) := by
        intro β hβ
        apply hl'
        rw [← BC.TypeDecl.lftArg_map (f := Option.map (BC.LftVar.shift 0)) rfl, hβ]
        rfl
      have hshiftT : ∀ a, T_d.tyArg τs a = some (σ.applyTy a) →
          T_d.tyArg (τs.map (BC.Value.shiftLft 0)) a = some (σ.shift.applyTy a) := by
        intro a ha
        rw [tyArg_map', ha]
        rfl
      have hv : vs.map (BC.Value.subst σ.shift) =
          vs.map (BC.Value.substDecl T_d (αs.map (·.map (BC.LftVar.shift 0)))
            (τs.map (BC.Value.shiftLft 0))) := by
        apply List.map_congr_left
        intro v hv
        exact ihv v hv
          (support_list (fun β hb => hshiftL β (hl.1.2 β hb)) hv)
          (support_list (fun a ha => hshiftT a (ht.1 a ha)) hv)
      have hτ := ih (fun β hb => hshiftL β (hl.2 β hb))
        (fun a ha => hshiftT a (ht.2 a ha))
      have hC := constraints_subst_eq (σ := σ)
        (αs := αs.map (·.map (BC.LftVar.shift 0))) (C := C)
        (fun β hb => hshiftL β (hl.1.1 β hb))
      simp only [BC.Value.subst, BC.RenSubst.coe_shift, BC.Value.substDecl, hv, hτ]
      rw [← hC]

/-- Substituting commutes with erasing the layout annotations, up to erasure. -/
theorem eraseLayout_subst_eraseLayout (τ : BC.Value) :
    ∀ σ : BC.RenSubst, (τ.eraseLayout.subst σ).eraseLayout = (τ.subst σ).eraseLayout := by
  have hlist : ∀ (vs : List BC.Value), (∀ v ∈ vs, ∀ σ : BC.RenSubst,
      (v.eraseLayout.subst σ).eraseLayout = (v.subst σ).eraseLayout) → ∀ σ : BC.RenSubst,
      ((vs.map BC.Value.eraseLayout).map (BC.Value.subst σ)).map BC.Value.eraseLayout =
        (vs.map (BC.Value.subst σ)).map BC.Value.eraseLayout := by
    intro vs ih σ
    simp only [List.map_map]
    exact List.map_congr_left fun v hv => ih v hv σ
  induction τ using BC.Value.induct with
  | lit | var | symbolic => intro σ; simp only [BC.Value.eraseLayout]
  | bot τ _ => intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, List.map_nil]
  | tuple vs ih =>
      intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, hlist vs ih σ]
  | mutBorrow α p c ihp ihc =>
      intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, ihp σ, ihc σ]
  | shrBorrow α τ ih => intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, ih σ]
  | mutLoan α τ ih => intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, ih σ]
  | shrLoan α τ ih => intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, ih σ]
  | resLoan α p c β f ihp ihc ihf =>
      intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, ihp σ, ihc σ, ihf σ]
  | resBorrow α p β f ihp ihf =>
      intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, ihp σ, ihf σ]
  | box τ ih => intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, ih σ]
  | adt T αs vs ih =>
      intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, hlist vs ih σ]
  | cons T n vs ws _ ihw =>
      intro σ
      simp only [BC.Value.eraseLayout, BC.Value.subst, List.map_nil, hlist ws ihw σ]
  | fnPtr n C vs τ ihv ih =>
      intro σ
      simp only [BC.Value.eraseLayout, BC.Value.subst, BC.RenSubst.coe_shift, hlist vs ihv σ.shift,
        ih σ.shift]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro σ; simp only [BC.Value.eraseLayout, BC.Value.subst, ih₀ σ, ih₁ σ]

/-- Declaration substitution commutes with erasing the layout annotations, up to
    erasure. -/
theorem eraseLayout_substDecl_eraseLayout (T_d : BC.TypeDecl) (τ : BC.Value) :
    ∀ (αs : List (Option BC.LftVar)) (τs : List BC.Value),
      (τ.eraseLayout.substDecl T_d αs τs).eraseLayout =
        (τ.substDecl T_d αs τs).eraseLayout :=
  BC.Value.eraseLayout_substDecl_eraseLayout T_d τ

/-- Erasing the layout annotations does not add type variables. -/
theorem typeVars_eraseLayout_subset (τ : BC.Value) :
    ∀ a ∈ τ.eraseLayout.typeVars, a ∈ τ.typeVars := by
  have hlist : ∀ (vs : List BC.Value), (∀ v ∈ vs, ∀ a ∈ v.eraseLayout.typeVars,
      a ∈ v.typeVars) → ∀ a ∈ (vs.map BC.Value.eraseLayout).foldl
        (fun acc τ => acc ∪ τ.typeVars) ∅,
      a ∈ vs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ := by
    intro vs ih
    have hmem := ((forall_foldl_union (· ∈ vs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅)
      BC.Value.typeVars vs ∅).mp fun _ hb => hb).2
    refine (forall_foldl_union _ BC.Value.typeVars _ ∅).mpr ⟨by simp, fun w hw a ha => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact hmem v hv a (ih v hv a ha)
  induction τ using BC.Value.induct with
  | lit | var | symbolic => intro a ha; simpa only [BC.Value.eraseLayout] using ha
  | bot τ _ => intro a ha; simp [BC.Value.eraseLayout, BC.Value.typeVars] at ha
  | tuple vs ih => intro a ha; simp only [BC.Value.eraseLayout, BC.Value.typeVars] at ha ⊢; exact hlist vs ih a ha
  | mutBorrow α p c ihp ihc =>
      intro a ha
      simp only [BC.Value.eraseLayout, BC.Value.typeVars, Finset.mem_union] at ha ⊢
      exact ha.imp (ihp a) (ihc a)
  | shrBorrow α τ ih => intro a ha; simp only [BC.Value.eraseLayout, BC.Value.typeVars] at ha ⊢; exact ih a ha
  | mutLoan α τ ih => intro a ha; simp only [BC.Value.eraseLayout, BC.Value.typeVars] at ha ⊢; exact ih a ha
  | shrLoan α τ ih => intro a ha; simp only [BC.Value.eraseLayout, BC.Value.typeVars] at ha ⊢; exact ih a ha
  | resLoan α p c β f ihp ihc ihf =>
      intro a ha
      simp only [BC.Value.eraseLayout, BC.Value.typeVars, Finset.mem_union] at ha ⊢
      exact ha.imp (Or.imp (ihp a) (ihc a)) (ihf a)
  | resBorrow α p β f ihp ihf =>
      intro a ha
      simp only [BC.Value.eraseLayout, BC.Value.typeVars, Finset.mem_union] at ha ⊢
      exact ha.imp (ihp a) (ihf a)
  | box τ ih => intro a ha; simp only [BC.Value.eraseLayout, BC.Value.typeVars] at ha ⊢; exact ih a ha
  | adt T αs vs ih => intro a ha; simp only [BC.Value.eraseLayout, BC.Value.typeVars] at ha ⊢; exact hlist vs ih a ha
  | cons T n vs ws _ ihw =>
      intro a ha
      simp only [BC.Value.eraseLayout, BC.Value.typeVars, Finset.mem_union, List.foldl_nil,
        Finset.notMem_empty, false_or] at ha ⊢
      exact Or.inr (hlist ws ihw a ha)
  | fnPtr n C vs τ ihv ih =>
      intro a ha
      simp only [BC.Value.eraseLayout, BC.Value.typeVars, Finset.mem_union] at ha ⊢
      exact ha.imp (hlist vs ihv a) (ih a)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro a ha
      simp only [BC.Value.eraseLayout, BC.Value.typeVars, Finset.mem_union] at ha ⊢
      exact ha.imp (ih₀ a) (ih₁ a)

/-- The two call substitutions coincide on scoped signature types. This does
    not require injective actual lifetime arguments, nor does it assert that
    fresh layout lifetimes in arbitrary local types are signature-bound. -/
theorem subst_eq_substFunDecl {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {αs : List Lifetime} {τs : List BC.Value} {τ : BC.Value}
    (hnα : f_d.lifetimes.Nodup) (hnτ : f_d.typeVars.Nodup)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hα : ∀ α ∈ τ.fullLifetimes, α ∈ f_d.lifetimes)
    (hτ : ∀ a ∈ τ.typeVars, a ∈ f_d.typeVars) :
    τ.subst σ = τ.substFunDecl f_d αs τs := by
  exact subst_eq_substDecl_of_support τ
    (fun α ha => lftArg_of_signature hnα hσlft (hα α ha))
    (fun a ha => tyArg_of_signature hnτ hσty (hτ a ha))

/-- Erasing every lifetime, the total substitution and a declaration instantiation which
    agree on the type variables give the same type. -/
theorem eraseAllLfts_subst_eq_substDecl {σ : BC.RenSubst} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value} (τ : BC.Value) :
    (∀ a ∈ τ.typeVars, T_d.tyArg τs a = some (σ.applyTy a)) →
    (τ.subst σ).eraseAllLfts = (τ.substDecl T_d αs τs).eraseAllLfts := by
  induction τ using BC.Value.induct generalizing σ αs τs with
  | lit l => intro _; simp only [BC.Value.subst, BC.Value.substDecl]
  | symbolic s l => intro _; simp only [BC.Value.subst, BC.Value.substDecl]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro ht
      simp only [BC.Value.typeVars, Finset.mem_union, or_imp, forall_and] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts,
        ih₀ (αs := αs) ht.1, ih₁ (αs := αs) ht.2]
  | var a =>
      intro ht
      rw [BC.Value.subst, BC.Value.substDecl, ht a (by simp [BC.Value.typeVars])]
      rfl
  | tuple vs ih =>
      intro ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts, List.map_map,
        Function.comp_def]
      congr 1
      exact List.map_congr_left fun v hv => ih v hv (support_list ht hv)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts,
        ihp (αs := αs) (fun a ha => ht a (by simp [BC.Value.typeVars, ha])),
        ihc (αs := αs) (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))]
  | shrBorrow α τ ih =>
      intro ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts, ih (αs := αs) ht]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts,
        ihp (αs := αs) (fun a ha => ht a (by simp [BC.Value.typeVars, ha])),
        ihc (αs := αs) (fun a ha => ht a (by simp [BC.Value.typeVars, ha])),
        ihf (αs := αs) (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))]
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts,
        ihp (αs := αs) (fun a ha => ht a (by simp [BC.Value.typeVars, ha])),
        ihf (αs := αs) (fun a ha => ht a (by simp [BC.Value.typeVars, ha]))]
  | mutLoan α τ ih =>
      intro ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts, ih (αs := αs) ht]
  | shrLoan α τ ih =>
      intro ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts, ih (αs := αs) ht]
  | box τ ih =>
      intro ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts, ih (αs := αs) ht]
  | adt T βs vs ih =>
      intro ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts, List.map_map,
        Function.comp_def]
      congr 1
      exact List.map_congr_left fun v hv => ih v hv (support_list ht hv)
  | cons T n vs ws ihv ihw =>
      intro ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts, List.map_map,
        Function.comp_def]
      congr 1
      · exact List.map_congr_left fun v hv =>
          ihv v hv (support_list (fun a ha => ht a (Finset.mem_union_left _ ha)) hv)
      · exact List.map_congr_left fun w hw =>
          ihw w hw (support_list (fun a ha => ht a (Finset.mem_union_right _ ha)) hw)
  | bot τ ih =>
      intro ht
      simp only [BC.Value.typeVars] at ht
      simp only [BC.Value.subst, BC.Value.substDecl, BC.Value.eraseAllLfts, ih (αs := αs) ht]
  | fnPtr n C vs τ ihv ih =>
      intro ht
      simp only [BC.Value.typeVars, Finset.mem_union, or_imp, forall_and] at ht
      have hshiftT : ∀ a, T_d.tyArg τs a = some (σ.applyTy a) →
          T_d.tyArg (τs.map (BC.Value.shiftLft 0)) a = some (σ.shift.applyTy a) := by
        intro a ha
        rw [tyArg_map', ha]
        rfl
      simp only [BC.Value.subst, BC.RenSubst.coe_shift, BC.Value.substDecl, BC.Value.eraseAllLfts,
        List.map_map, Function.comp_def,
        ih (αs := αs.map (·.map (BC.LftVar.shift 0))) (fun a ha => hshiftT a (ht.2 a ha))]
      congr 1
      exact List.map_congr_left fun v hv => ihv v hv
        (support_list (fun a ha => hshiftT a (ht.1 a ha)) hv)

/-- The two call substitutions of a signature type differ at most in the lifetimes of
    its layout annotations: `FunDecl.WellFormed` only binds the lifetimes outside them,
    and on an unbound annotation lifetime the total substitution `σ` and the
    declaration instantiation `substFunDecl` (which sends it to `∅`) differ. -/
theorem subst_erase_eq_substFunDecl_of_signature {D : BC.DeclCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {αs : List Lifetime} {τs : List BC.Value} {τ : BC.Value}
    (hwf : f_d.WellFormed D)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hτ : τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output]) :
    (τ.subst σ).eraseLayout = (τ.substFunDecl f_d αs τs).eraseLayout ∧
      (τ.subst σ).eraseAllLfts = (τ.substFunDecl f_d αs τs).eraseAllLfts := by
  obtain ⟨hα, ht⟩ := hwf.2.2.2.2.1 τ hτ
  refine ⟨?_, eraseAllLfts_subst_eq_substDecl τ fun a ha =>
    tyArg_of_signature hwf.2.1 hσty (List.mem_toFinset.mp (ht ha))⟩
  rw [← eraseLayout_subst_eraseLayout, BC.Value.substFunDecl,
    ← eraseLayout_substDecl_eraseLayout,
    subst_eq_substFunDecl hwf.1 hwf.2.1 hσlft hσty
      (fun α ha => List.mem_toFinset.mp (hα (BC.Value.fullLifetimes_eraseLayout τ α ha)))
      (fun a ha => List.mem_toFinset.mp (ht (typeVars_eraseLayout_subset τ a ha)))]
  rfl

end BorrowCheck.LLBCA.Call

end
