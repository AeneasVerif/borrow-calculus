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

theorem allLifetimes_support_of_mem {P : Lifetime → Prop} {τs : List BC.Value}
    (h : ∀ α ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅, P α)
    {τ : BC.Value} (hτ : τ ∈ τs) : ∀ α ∈ τ.allLifetimes, P α :=
  support_list h hτ

private theorem option_subst_eq {σ : BC.Subst} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {α : Option BC.LftVar}
    (h : ∀ β ∈ BC.LftVar.freeLifetimes α,
      T_d.lftArg αs β = some (.free (σ.applyLft β))) :
    α.map (BC.LftVar.rename σ.lft) = T_d.substLftVar αs α := by
  match α with
  | none => rfl
  | some (.bound _) => rfl
  | some (.free β) => exact (h β (by simp)).symm

private theorem options_subst_eq {σ : BC.Subst} {T_d : BC.TypeDecl}
    {αs βs : List (Option BC.LftVar)}
    (h : ∀ β ∈ (βs.flatMap (fun α => (BC.LftVar.toFree? α).toList)).toFinset,
      T_d.lftArg αs β = some (.free (σ.applyLft β))) :
    βs.map (fun β => β.map (BC.LftVar.rename σ.lft)) =
      βs.map (T_d.substLftVar αs) := by
  apply List.map_congr_left
  intro β hβ
  apply option_subst_eq
  intro γ hγ
  exact h γ (List.mem_toFinset.mpr
    (List.mem_flatMap.mpr ⟨β, hβ, List.mem_toFinset.mp hγ⟩))

private theorem constraints_subst_eq {σ : BC.Subst} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {C : List BC.LftVarConstraint}
    (h : ∀ β ∈ BC.LftVarConstraint.lifetimes C,
      T_d.lftArg αs β = some (.free (σ.applyLft β))) :
    C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename σ.lft),
        c.longer.map (BC.LftVar.rename σ.lft)⟩ : BC.LftVarConstraint)) =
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
theorem subst_eq_substDecl_of_support {σ : BC.Subst} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value} (τ : BC.Value) :
    (∀ α ∈ τ.allLifetimes, T_d.lftArg αs α = some (.free (σ.applyLft α))) →
    (∀ a ∈ τ.typeVars, T_d.tyArg τs a = some (σ.applyTy a)) →
    τ.subst σ = τ.substDecl T_d αs τs := by
  induction τ using BC.Value.induct generalizing σ αs τs with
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
  | fnPtr n C vs τ ihv ih =>
      intro hl ht
      simp only [BC.Value.allLifetimes, Finset.mem_union, or_imp, forall_and] at hl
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
      simp only [BC.Value.subst, BC.Value.substDecl, hv, hτ]
      rw [← hC]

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



/-- The arities `A'` are `A` with one binder inserted at depth `c`. -/
private def ShiftArities (c : Nat) (A A' : List Nat) : Prop :=
  ∀ d, A[d]? = A'[if c ≤ d then d + 1 else d]?

private theorem ShiftArities.cons {c n : Nat} {A A' : List Nat}
    (hA : ShiftArities c A A') : ShiftArities (c + 1) (n :: A) (n :: A') := by
  intro d
  match d with
  | 0 => simp
  | d + 1 =>
      have hd := hA d
      by_cases hc : c ≤ d
      · simp only [hc, if_true] at hd
        simp only [Nat.add_le_add_iff_right, hc, if_true, List.getElem?_cons_succ, hd]
      · simp only [hc, if_false] at hd
        simp only [Nat.add_le_add_iff_right, hc, if_false, List.getElem?_cons_succ, hd]

private theorem ShiftArities.zero (m : Nat) (A : List Nat) :
    ShiftArities 0 A (m :: A) := by
  intro d
  simp

private theorem ShiftArities.nil (c : Nat) : ShiftArities c [] [] := by
  intro d
  simp


private theorem lc_shift {c : Nat} {A A' : List Nat}
    (hA : ShiftArities c A A') {α : Option BC.LftVar}
    (h : BC.LftVar.ClosedIn A α) :
    BC.LftVar.ClosedIn A' (α.map (BC.LftVar.shift c)) := by
  match α with
  | none => trivial
  | some (.free _) => trivial
  | some (.bound ⟨d, i⟩) =>
      have hd := hA d
      by_cases hc : c ≤ d
      · simp only [hc, if_true] at hd
        simp only [Option.map_some, BC.LftVar.shift, hc, if_true]
        simp only [BC.LftVar.ClosedIn, ← hd]
        exact h
      · simp only [hc, if_false] at hd
        simp only [Option.map_some, BC.LftVar.shift, hc, if_false]
        simp only [BC.LftVar.ClosedIn, ← hd]
        exact h

private theorem lc_rename {A : List Nat} {f : BC.Lifetime → BC.Lifetime}
    {α : Option BC.LftVar} (h : BC.LftVar.ClosedIn A α) :
    BC.LftVar.ClosedIn A (α.map (BC.LftVar.rename f)) := by
  match α with
  | none => trivial
  | some (.free _) => trivial
  | some (.bound _) => exact h

private theorem values_allValid_iff {Γ : BC.LftCtx} {τs : List BC.Value} :
    BC.Values.AllValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ := by
  induction τs with
  | nil => simp [BC.Values.AllValidLifetimes]
  | cons τ τs ih => simp [BC.Values.AllValidLifetimes, ih]




theorem allValid_shiftLft {Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ c, τ.AllValidLifetimes Γ → (τ.shiftLft c).AllValidLifetimes Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry


/-- Instantiation preserves lifetime validity when each occurring binder is
    replaced by an actually live name or an actually valid type. -/
theorem subst_allValid_of_support {Γ : BC.LftCtx} {σ : BC.Subst}
    (τ : BC.Value) : τ.Closed →
    (∀ α ∈ τ.allLifetimes, BC.LftLive Γ (σ.applyLft α)) →
    (∀ a ∈ τ.typeVars, (σ.applyTy a).AllValidLifetimes Γ) →
    (τ.subst σ).AllValidLifetimes Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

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
  · exact (hwf.2.2.2.2.2.2.2.2.2.2.1 τ (by grind)).closed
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
