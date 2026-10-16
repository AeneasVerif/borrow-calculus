module

public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorView
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.SnapErase
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem frozen_substLftVar {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {α : Option BC.LftVar}
    (hnone : α ≠ none) (hcl : BC.LftVar.Closed α)
    (hlft : ∀ a ∈ BC.LftVar.freeLifetimes α,
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? (T_d.lftArg αs a))) :
    BC.LftFrozenOpt Γ (BC.LftVar.toFree? (T_d.substLftVar αs α)) := by
  match α with
  | none => exact (hnone rfl).elim
  | some (.bound b) => simp [BC.LftVar.Closed, BC.LftVar.ClosedIn] at hcl
  | some (.free a) => exact hlft a (by simp)

private theorem frozen_substLftVars {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs βs : List (Option BC.LftVar)}
    (hnone : ∀ β ∈ βs, β ≠ none) (hcl : ∀ β ∈ βs, BC.LftVar.ClosedIn [] β)
    (hlft : ∀ b ∈ (βs.flatMap (fun β => (BC.LftVar.toFree? β).toList)).toFinset,
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? (T_d.lftArg αs b))) :
    ∀ β ∈ βs.map (T_d.substLftVar αs), BC.LftFrozenOpt Γ (BC.LftVar.toFree? β) := by
  intro β hβ
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
  refine frozen_substLftVar (hnone b hb) (hcl b hb) (fun a ha => hlft a ?_)
  simp only [List.mem_toFinset, List.mem_flatMap]
  exact ⟨b, hb, by simpa [BC.LftVar.freeLifetimes] using ha⟩

/-- Field instantiation introduces no non-frozen lifetime when declared fields
    contain no empty lifetimes and every substituted binder is frozen. -/
theorem BCValueAllFrozenDeep.substDecl {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value} {ρ : BC.Value}
    (hnone : ρ.noEmptyLifetime) (hcl : ρ.Closed)
    (hlft : ∀ a ∈ ρ.allLifetimes, BC.LftFrozenOpt Γ (BC.LftVar.toFree? (T_d.lftArg αs a)))
    (hty : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (ρ.substDecl T_d αs τs) := by
  cases ρ with
  | lit l => simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
  | symbolic s l => simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
  | ifThenElse s τ₀ τ₁ =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep, BC.Value.Closed, BC.Value.ClosedIn,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes] at hnone hcl hlft ⊢
      exact ⟨BCValueAllFrozenDeep.substDecl hnone.1 hcl.1
        (fun a ha => hlft a (Finset.mem_union_left _ ha)) hty,
        BCValueAllFrozenDeep.substDecl hnone.2 hcl.2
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
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep, BC.Value.Closed, BC.Value.ClosedIn,
        BC.Values.LC_iff, BC.Value.noEmptyLifetime, BC.Value.allLifetimes] at hnone hcl hlft ⊢
      intro η hη
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hσ
      exact BCValueAllFrozenDeep.substDecl (hnone σ hσ) (hcl σ hσ)
        (fun a ha => hlft a (BC.Values.mem_foldl_allLifetimes hσ ha)) hty
  | mutBorrow β σ_p σ_c =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep, BC.Value.Closed, BC.Value.ClosedIn,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hcl hlft ⊢
      exact ⟨frozen_substLftVar hnone.1 hcl.1 (fun a ha => hlft a (.inl (.inl ha))),
        BCValueAllFrozenDeep.substDecl hnone.2.1 hcl.2.1
          (fun a ha => hlft a (.inl (.inr ha))) hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2 hcl.2.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | shrBorrow β σ | mutLoan β σ | shrLoan β σ =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep, BC.Value.Closed, BC.Value.ClosedIn,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hcl hlft ⊢
      exact ⟨frozen_substLftVar hnone.1 hcl.1 (fun a ha => hlft a (.inl ha)),
        BCValueAllFrozenDeep.substDecl hnone.2 hcl.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | box σ =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep, BC.Value.Closed, BC.Value.ClosedIn,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes] at hnone hcl hlft ⊢
      exact BCValueAllFrozenDeep.substDecl hnone hcl hlft hty
  | resLoan α σ_p σ_c β σ_f =>
      simp only [BC.Value.noEmptyLifetime] at hnone
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hcl
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
      refine ⟨frozen_substLftVar hnone.1 hcl.1 ?_, frozen_substLftVar hnone.2.1 hcl.2.2.2.1 ?_,
        BCValueAllFrozenDeep.substDecl hnone.2.2.1 hcl.2.1 ?_ hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2.2.1 hcl.2.2.1 ?_ hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2.2.2 hcl.2.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
  | resBorrow α σ_p β σ_f =>
      simp only [BC.Value.noEmptyLifetime] at hnone
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hcl
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
      refine ⟨frozen_substLftVar hnone.1 hcl.1 ?_, frozen_substLftVar hnone.2.1 hcl.2.2.1 ?_,
        BCValueAllFrozenDeep.substDecl hnone.2.2.1 hcl.2.1 ?_ hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2.2 hcl.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
  | adt U βs σs =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep, BC.Value.Closed, BC.Value.ClosedIn,
        BC.Values.LC_iff, BC.Value.noEmptyLifetime, BC.Value.allLifetimes,
        Finset.mem_union] at hnone hcl hlft ⊢
      refine ⟨frozen_substLftVars hnone.1 hcl.1 (fun a ha => hlft a (.inl ha)), ?_⟩
      intro η hη
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hσ
      exact BCValueAllFrozenDeep.substDecl (hnone.2 σ hσ) (hcl.2 σ hσ)
        (fun a ha => hlft a (.inr (BC.Values.mem_foldl_allLifetimes hσ ha))) hty
  | cons U c σs υs =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep, BC.Value.Closed, BC.Value.ClosedIn,
        BC.Values.LC_iff, BC.Value.noEmptyLifetime, BC.Value.allLifetimes,
        Finset.mem_union] at hnone hcl hlft ⊢
      intro η hη
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hη
      have hsize := List.sizeOf_lt_of_mem hυ
      exact BCValueAllFrozenDeep.substDecl (hnone.2 υ hυ) (hcl.2 υ hυ)
        (fun a ha => hlft a (.inr (BC.Values.mem_foldl_allLifetimes hυ ha))) hty
  | bot σ => simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
  | fnPtr m C σs σ =>
      /- TODO(convention-fix): `BCValueAllFrozenDeep` now opens the binder of a
         function pointer at fresh lifetimes frozen in `Γ.addFrozen βs`. Repair:
         choose `βs` fresh for `Γ`, `ρ` and the substituted arguments, commute
         `openBody` with `substDecl` (`Value.openLft_substDecl`) and use the
         monotonicity of frozenness from `Γ` to `Γ.addFrozen βs`. -/
      sorry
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
    {αs : List (Option BC.Lifetime)} {τs : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hα : T_d.lifetimes.length = αs.length)
    (hf : BCValueAllFrozenDeep Γ (.adt T (αs.map BC.LftVar.ofOpt) τs)) :
    ∀ υ ∈ T_d.fieldTypes c αs τs, BCValueAllFrozenDeep Γ υ := by
  simp only [BCValueAllFrozenDeep] at hf
  intro υ hυ
  change υ ∈ (T_d.ctor c).fields.map (BC.Value.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) at hυ
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hυ
  have hbound := ((hD.consistent hT).1 _ (BC.TypeDecl.ctor_mem hc) _ hρ).1
  have hnone := (hD.consistent hT).2.1 _ (BC.TypeDecl.ctor_mem hc) _ hρ
  have hcl : ρ.Closed := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hρ
    exact ((hD.wellFormedCtors hT) _ (BC.TypeDecl.ctor_mem hc) i hi).closed
  exact BCValueAllFrozenDeep.substDecl hnone hcl
    (fun a ha => hf.1 _ (T_d.lftArg_mem (hbound ha) (by simpa using hα))) hf.2

/-- Constructor fields chosen at the original frozen arguments are themselves
    strongly frozen. Declaration consistency rules out empty or unbound field
    lifetimes; no arbitrary target arguments are substituted. -/
theorem BCValueAllFrozenDeep.constructor
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option BC.Lifetime)} {τs : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hwf : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ)
    (hf : BCValueAllFrozenDeep Γ (.adt T (αs.map BC.LftVar.ofOpt) τs)) :
    BCValueAllFrozenDeep Γ (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  simp only [BCValueAllFrozenDeep] at hf ⊢
  obtain ⟨⟨T_d', hT', hα, hτ⟩, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hwf
  have heq := hT.unique hT'
  subst T_d'
  intro υ hυ
  change υ ∈ (T_d.ctor c).fields.map (BC.Value.substDecl T_d (αs.map BC.LftVar.ofOpt) τs) at hυ
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hυ
  have hbound := ((hD.consistent hT).1 _ (BC.TypeDecl.ctor_mem hc) _ hρ).1
  have hnone := (hD.consistent hT).2.1 _ (BC.TypeDecl.ctor_mem hc) _ hρ
  have hcl : ρ.Closed := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hρ
    exact ((hD.wellFormedCtors hT) _ (BC.TypeDecl.ctor_mem hc) i hi).closed
  exact BCValueAllFrozenDeep.substDecl hnone hcl
    (fun a ha => hf.1 _ (T_d.lftArg_mem (hbound ha) (by simpa using hα))) hf.2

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
