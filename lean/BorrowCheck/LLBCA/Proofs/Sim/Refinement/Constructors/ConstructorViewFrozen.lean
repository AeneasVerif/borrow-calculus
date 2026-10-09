module

public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorView
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.SnapErase
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem frozen_lftArg {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {α : Option Lifetime}
    (hnone : α ≠ none)
    (hlft : ∀ a ∈ α.toList.toFinset, BC.LftFrozenOpt Γ (T_d.lftArg αs a)) :
    BC.LftFrozenOpt Γ (α.bind (T_d.lftArg αs)) := by
  cases α with
  | none => exact (hnone rfl).elim
  | some a => exact hlft a (by simp)

private theorem frozen_lftArgs {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs βs : List (Option Lifetime)}
    (hnone : ∀ β ∈ βs, β ≠ none)
    (hlft : ∀ b ∈ (βs.flatMap Option.toList).toFinset,
      BC.LftFrozenOpt Γ (T_d.lftArg αs b)) :
    ∀ β ∈ βs.map (fun β => β.bind (T_d.lftArg αs)), BC.LftFrozenOpt Γ β := by
  intro β hβ
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
  cases b with
  | none => exact (hnone none hb rfl).elim
  | some b =>
      apply hlft b
      simp only [List.mem_toFinset, List.mem_flatMap, Option.mem_toList]
      exact ⟨some b, hb, rfl⟩

/-- Field instantiation introduces no non-frozen lifetime when declared fields
    contain no empty lifetimes and every substituted binder is frozen. -/
theorem BCValueAllFrozenDeep.substDecl {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {ρ : BC.Value}
    (hnone : ρ.noEmptyLifetime)
    (hlft : ∀ a ∈ ρ.allLifetimes, BC.LftFrozenOpt Γ (T_d.lftArg αs a))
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
      cases β with
      | none => exact (hnone.1 rfl).elim
      | some b =>
          refine ⟨hlft b (by simp), ?_, ?_⟩
          · exact BCValueAllFrozenDeep.substDecl hnone.2.1
              (fun a ha => hlft a (.inl (.inr ha))) hty
          · exact BCValueAllFrozenDeep.substDecl hnone.2.2
              (fun a ha => hlft a (.inr ha)) hty
  | shrBorrow β σ | mutLoan β σ | shrLoan β σ =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      cases β with
      | none => exact (hnone.1 rfl).elim
      | some b =>
          exact ⟨hlft b (by simp),
            BCValueAllFrozenDeep.substDecl hnone.2 (fun a ha => hlft a (.inr ha)) hty⟩
  | box σ =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes] at hnone hlft ⊢
      exact BCValueAllFrozenDeep.substDecl hnone hlft hty
  | resLoan α σ_p σ_c β σ_f =>
      simp only [BC.Value.noEmptyLifetime] at hnone
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep]
      refine ⟨frozen_lftArg hnone.1 ?_, frozen_lftArg hnone.2.1 ?_,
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
      refine ⟨frozen_lftArg hnone.1 ?_, frozen_lftArg hnone.2.1 ?_,
        BCValueAllFrozenDeep.substDecl hnone.2.2.1 ?_ hty,
        BCValueAllFrozenDeep.substDecl hnone.2.2.2 ?_ hty⟩
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
      · exact fun a ha => hlft a (by simp [BC.Value.allLifetimes, ha])
  | adt U βs σs =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      refine ⟨frozen_lftArgs hnone.1 (fun a ha => hlft a (.inl ha)), ?_⟩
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
  | fnPtr σs σ =>
      simp only [BC.Value.substDecl, BCValueAllFrozenDeep,
        BC.Value.noEmptyLifetime, BC.Value.allLifetimes, Finset.mem_union] at hnone hlft ⊢
      refine ⟨fun η hη => ?_, ?_⟩
      · obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hη
        have hsize := List.sizeOf_lt_of_mem hυ
        exact BCValueAllFrozenDeep.substDecl (hnone.1 υ hυ)
          (fun a ha => hlft a (.inl (BC.Values.mem_foldl_allLifetimes hυ ha))) hty
      · exact BCValueAllFrozenDeep.substDecl hnone.2 (fun a ha => hlft a (.inr ha)) hty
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
    {αs : List (Option Lifetime)} {τs : List BC.Value}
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
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hwf : (BC.Value.adt T αs τs).WellFormed D Δ)
    (hf : BCValueAllFrozenDeep Γ (.adt T αs τs)) :
    BCValueAllFrozenDeep Γ (.cons T c τs (T_d.fieldTypes c αs τs)) := by
  simp only [BCValueAllFrozenDeep] at hf ⊢
  obtain ⟨⟨T_d', hT', hα, hτ⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hwf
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
