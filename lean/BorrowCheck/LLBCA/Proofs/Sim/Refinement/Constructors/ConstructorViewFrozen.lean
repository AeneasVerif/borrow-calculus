module

public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorView
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.SnapErase
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem frozenOrBound_shift {Γ : BC.LftCtx} {c : Nat} {a : Option BC.LftVar}
    (h : LftFrozenOrBound Γ a) : LftFrozenOrBound Γ (a.map (BC.LftVar.shift c)) := by
  match a with
  | none => exact h
  | some (.free α) => exact h
  | some (.bound ⟨d, i⟩) =>
      simp only [Option.map_some, BC.LftVar.shift]
      split
      · trivial
      · trivial

private theorem BCValueAllFrozenDeep.shiftLft {Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ c, BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ (τ.shiftLft c) := by
  induction τ using BC.Value.induct with
  | lit l => intro _ h; simpa only [BC.Value.shiftLft] using h
  | var a => intro _ h; simpa only [BC.Value.shiftLft] using h
  | symbolic s l => intro _ h; simpa only [BC.Value.shiftLft] using h
  | bot τ ih =>
      intro _ _
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep]
  | box τ ih =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep] at h ⊢
      exact ih c h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨ih₀ c h.1, ih₁ c h.2⟩
  | tuple τs ih =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep, List.mem_map] at h ⊢
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ c (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ihp c h.2.1, ihc c h.2.2⟩
  | shrBorrow α τ ih =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ih c h.2⟩
  | mutLoan α τ ih =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ih c h.2⟩
  | shrLoan α τ ih =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨frozenOrBound_shift h.1, ih c h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨frozenOrBound_shift h.1, frozenOrBound_shift h.2.1, ihp c h.2.2.1,
        ihc c h.2.2.2.1, ihf c h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep] at h ⊢
      exact ⟨frozenOrBound_shift h.1, frozenOrBound_shift h.2.1, ihp c h.2.2.1,
        ihf c h.2.2.2⟩
  | adt T αs τs ih =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩
        exact frozenOrBound_shift (h.1 α hα)
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ih τ hτ c (h.2 τ hτ)
  | cons T n τs υs iht ihv =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep, List.mem_map] at h ⊢
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihv υ hυ c (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro c h
      simp only [BC.Value.shiftLft, BCValueAllFrozenDeep, List.mem_map,
        BC.LftVarConstraint.lifetimes_shift] at h ⊢
      refine ⟨h.1, ?_, ih (c + 1) h.2.2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      exact ihs τ' hτ' (c + 1) (h.2.1 τ' hτ')

private theorem frozen_substLftVar {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {α : Option BC.LftVar}
    (hnone : α ≠ none)
    (hlft : ∀ a ∈ BC.LftVar.freeLifetimes α, LftFrozenOrBound Γ (T_d.lftArg αs a)) :
    LftFrozenOrBound Γ (T_d.substLftVar αs α) := by
  match α with
  | none => exact (hnone rfl).elim
  | some (.bound b) => trivial
  | some (.free a) => exact hlft a (by simp)

private theorem frozen_substLftVars {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs βs : List (Option BC.LftVar)}
    (hnone : ∀ β ∈ βs, β ≠ none)
    (hlft : ∀ b ∈ (βs.flatMap (fun β => (BC.LftVar.toFree? β).toList)).toFinset,
      LftFrozenOrBound Γ (T_d.lftArg αs b)) :
    ∀ β ∈ βs.map (T_d.substLftVar αs), LftFrozenOrBound Γ β := by
  intro β hβ
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
  refine frozen_substLftVar (hnone b hb) (fun a ha => hlft a ?_)
  simp only [List.mem_toFinset, List.mem_flatMap]
  exact ⟨b, hb, by simpa [BC.LftVar.freeLifetimes] using ha⟩

/-- The free lifetimes of instantiated constraints are frozen when every
    substituted binder is frozen (or bound). -/
private theorem frozen_substConstraints {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {C : List BC.LftVarConstraint}
    (hlft : ∀ a ∈ BC.LftVarConstraint.lifetimes C, LftFrozenOrBound Γ (T_d.lftArg αs a)) :
    ∀ α ∈ BC.LftVarConstraint.lifetimes (T_d.substConstraints αs C), α ∈ Γ.frozen := by
  have hend : ∀ e : Option BC.LftVar,
      (∀ a ∈ BC.LftVar.freeLifetimes e, LftFrozenOrBound Γ (T_d.lftArg αs a)) →
      ∀ α ∈ BC.LftVar.freeLifetimes (T_d.substLftVar αs e), α ∈ Γ.frozen := by
    intro e he α hα
    match e with
    | none => simp [BC.TypeDecl.substLftVar] at hα
    | some (.bound b) => simp [BC.TypeDecl.substLftVar] at hα
    | some (.free a) =>
        have hfa := he a (by simp)
        simp only [BC.TypeDecl.substLftVar, BC.LftVar.mem_freeLifetimes] at hα
        rw [hα] at hfa
        exact hfa
  intro α hα
  obtain ⟨c', hc', hα⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hα
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  rcases hα with hα | hα
  · exact hend c.shorter (fun a ha => hlft a
      (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, .inl ha⟩)) α hα
  · exact hend c.longer (fun a ha => hlft a
      (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, .inr ha⟩)) α hα

/-- Field instantiation introduces no non-frozen lifetime when declared fields
    contain no empty lifetimes and every substituted binder is frozen. -/
theorem BCValueAllFrozenDeep.substDecl {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value} {ρ : BC.Value}
    (hnone : ρ.noEmptyLifetime)
    (hlft : ∀ a ∈ ρ.allLifetimes, LftFrozenOrBound Γ (T_d.lftArg αs a))
    (hty : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (ρ.substDecl T_d αs τs) := by
  cases ρ with
  | lit l => simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
  | symbolic s l => simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
  | ifThenElse s τ₀ τ₁ =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes] at hnone hlft ⊢
      exact ⟨BCValueAllFrozenDeep.substDecl hnone.1
        (fun a ha => hlft a (Finset.mem_union_left _ ha)) hty,
        BCValueAllFrozenDeep.substDecl hnone.2
          (fun a ha => hlft a (Finset.mem_union_right _ ha)) hty⟩
  | var x =>
      cases hi : T_d.typeVars.findIdx? (fun b => b.name = x) with
      | none =>
          simp only [BC.Value.substDecl, BC.TypeDecl.tyArg, hi, Option.getD_none,
            BCValueAllFrozenDeep]
      | some i =>
          cases hg : τs[i]? with
          | none =>
              simp only [BC.Value.substDecl, BC.TypeDecl.tyArg, hi, hg, Option.getD_none,
                BCValueAllFrozenDeep]
          | some τ =>
              simpa only [BC.Value.substDecl, BC.TypeDecl.tyArg, hi, hg, Option.getD_some]
                using hty τ (List.mem_of_getElem? hg)
  | tuple σs =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes] at hnone hlft ⊢
      intro η hη
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hσ
      exact BCValueAllFrozenDeep.substDecl (hnone σ hσ)
        (fun a ha => hlft a (BC.Values.mem_foldl_allLifetimes hσ ha)) hty
  | mutBorrow β σ_p σ_c =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      exact ⟨frozen_substLftVar hnone.1 (fun a ha => hlft a (.inl (.inl ha))),
        BCValueAllFrozenDeep.substDecl hnone.2.1 (fun a ha => hlft a (.inl (.inr ha))) hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | shrBorrow β σ | mutLoan β σ | shrLoan β σ =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      exact ⟨frozen_substLftVar hnone.1 (fun a ha => hlft a (.inl ha)),
        BCValueAllFrozenDeep.substDecl hnone.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | box σ =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes] at hnone hlft ⊢
      exact BCValueAllFrozenDeep.substDecl hnone hlft hty
  | resLoan α σ_p σ_c β σ_f =>
      simp only [BC.Value.noEmptyLifetime] at hnone
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
      refine ⟨frozen_substLftVar hnone.1 ?_, frozen_substLftVar hnone.2.1 ?_,
        BCValueAllFrozenDeep.substDecl hnone.2.2.1 ?_ hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2.2.1 ?_ hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
  | resBorrow α σ_p β σ_f =>
      simp only [BC.Value.noEmptyLifetime] at hnone
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
      refine ⟨frozen_substLftVar hnone.1 ?_, frozen_substLftVar hnone.2.1 ?_,
        BCValueAllFrozenDeep.substDecl hnone.2.2.1 ?_ hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
  | adt U βs σs =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      refine ⟨frozen_substLftVars hnone.1 (fun a ha => hlft a (.inl ha)), ?_⟩
      intro η hη
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hσ
      exact BCValueAllFrozenDeep.substDecl (hnone.2 σ hσ)
        (fun a ha => hlft a (.inr (BC.Values.mem_foldl_allLifetimes hσ ha))) hty
  | cons U c σs υs =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      intro η hη
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hυ
      exact BCValueAllFrozenDeep.substDecl (hnone.2 υ hυ)
        (fun a ha => hlft a (.inr (BC.Values.mem_foldl_allLifetimes hυ ha))) hty
  | bot σ => simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
  | fnPtr m C σs σ =>
      have hlft' : ∀ a ∈ (BC.Value.fnPtr m C σs σ).allLifetimes,
          LftFrozenOrBound Γ
            (T_d.lftArg (αs.map (·.map (BC.LftVar.shift 0))) a) := by
        intro a ha
        rw [← BC.TypeDecl.lftArg_map rfl]
        exact frozenOrBound_shift (hlft a ha)
      have hty' : ∀ τ ∈ τs.map (BC.Value.shiftLft 0), BCValueAllFrozenDeep Γ τ := by
        intro τ hτ
        obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
        exact BCValueAllFrozenDeep.shiftLft τ₀ 0 (hty τ₀ hτ₀)
      simp only [BC.Value.noEmptyLifetime] at hnone
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
      refine ⟨frozen_substConstraints (fun a ha => hlft' a ?_), fun η hη => ?_, ?_⟩
      · simp only [BC.Value.allLifetimes, Finset.mem_union]
        exact .inl (.inl ha)
      · obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hη
        have hsize := List.sizeOf_lt_of_mem hυ
        exact BCValueAllFrozenDeep.substDecl (hnone.2.1 υ hυ)
          (fun a ha => hlft' a (by
            simp only [BC.Value.allLifetimes, Finset.mem_union]
            exact .inl (.inr (BC.Values.mem_foldl_allLifetimes hυ ha)))) hty'
      · exact BCValueAllFrozenDeep.substDecl hnone.2.2 (fun a ha => hlft' a (by
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact .inr ha)) hty'
termination_by sizeOf ρ
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- The field types of a constructor instantiated at strongly frozen arguments of
    the declared arity are themselves strongly frozen. -/
theorem BCValueAllFrozenDeep.fieldTypes
    {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hα : T_d.lifetimes.length = αs.length)
    (hf : BCValueAllFrozenDeep Γ (.adt T αs τs)) :
    ∀ υ ∈ T_d.fieldTypes c αs τs, BCValueAllFrozenDeep Γ υ := by
  simp only [BCValueAllFrozenDeep] at hf
  intro υ hυ
  change υ ∈ (T_d.ctor c).fields.map (BC.Value.substDecl T_d αs τs) at hυ
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hυ
  have hbound := ((hD.consistent hT).1 _ (BC.TypeDecl.ctor_mem hc) _ hρ).1
  have hnone := (hD.consistent hT).2.1 _ (BC.TypeDecl.ctor_mem hc) _ hρ
  exact BCValueAllFrozenDeep.substDecl hnone
    (fun a ha => hf.1 _ (T_d.lftArg_mem (hbound ha) hα)) hf.2

/-- Constructor fields chosen at the original frozen arguments are themselves
    strongly frozen. Declaration consistency rules out empty or unbound field
    lifetimes; no arbitrary target arguments are substituted. -/
theorem BCValueAllFrozenDeep.constructor
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hwf : (BC.Value.adt T αs τs).WellFormedRec D Δ)
    (hf : BCValueAllFrozenDeep Γ (.adt T αs τs)) :
    BCValueAllFrozenDeep Γ (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  simp only [BCValueAllFrozenDeep] at hf ⊢
  obtain ⟨⟨T_d', hT', hα, hτ⟩, hargs⟩ := BC.Value.WellFormedRec.adt_iff.mp hwf
  have heq := hT.unique hT'
  subst T_d'
  intro υ hυ
  change υ ∈ (T_d.ctor c).fields.map (BC.Value.substDecl T_d αs τs) at hυ
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hυ
  have hbound := ((hD.consistent hT).1 _ (BC.TypeDecl.ctor_mem hc) _ hρ).1
  have hnone := (hD.consistent hT).2.1 _ (BC.TypeDecl.ctor_mem hc) _ hρ
  exact BCValueAllFrozenDeep.substDecl hnone
    (fun a ha => hf.1 _ (T_d.lftArg_mem (hbound ha) hα)) hf.2

/-- A shared-loan erasure keeps strong frozenness: it only drops shared loans and
    unfolds single-constructor ADTs at their own arguments. -/
theorem BCValueAllFrozenDeep.snapErasure
    {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx} {F : BC.LftSet} {x x' : BC.Value}
    (hD : D.WellFormed) (h : BC.SnapErasure D Γ F x x') :
    BCValueAllFrozenDeep Γ' x → BCValueAllFrozenDeep Γ' x' := by
  induction h with
  | refl => exact id
  | tuple hlen _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ih k (by omega) (hf _ (List.getElem_mem _))
  | mutBorrow _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨hf.1, hf.2.1, ih hf.2.2⟩
  | mutLoan _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨hf.1, ih hf.2⟩
  | shrLoanKeep _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨hf.1, ih hf.2⟩
  | shrLoanDrop _ _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf
      exact ih hf.2
  | resBorrow _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨hf.1, hf.2.1, ih hf.2.2.1, hf.2.2.2⟩
  | resLoan _ _ ihc ihf =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨hf.1, hf.2.1, hf.2.2.1, ihc hf.2.2.2.1, ihf hf.2.2.2.2⟩
  | box _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ih hf
  | unfold hd hone hlenα hlen _ ih =>
      intro hf
      have hfields := BCValueAllFrozenDeep.fieldTypes (c := 0) hD hd (by omega) hlenα.symm hf
      simp only [BCValueAllFrozenDeep]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ih k (by omega) (hfields _ (List.getElem_mem _))
  | cons hlen _ ih =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ih k (by omega) (hf _ (List.getElem_mem _))
  | ifThenElse _ _ ih₀ ih₁ =>
      intro hf
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨ih₀ hf.1, ih₁ hf.2⟩

end BorrowCheck.LLBCA

end
