module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- `instantiate_source_value_namespace`, for a value whose type variables are bound
    by `Δ`: only these images are read. -/
private theorem instantiate_source_value_namespace_tyVars
    {Δ : BC.TyVarCtx} (ν₀ ν : SymbolicId → SymbolicId) :
    ∀ (v : BC.Ty) (σ : BC.RenSubst), (∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbolicIds ν₀ = (σ.applyTy a).substSymbolicIds ν) →
      (∀ a ∈ v.allTypeVars, a ∈ Δ.names) → v.symbolicIds = ∅ →
      instantiateValueWithSymbolicIds ν₀ σ v = (v.subst σ).substSymbolicIds ν := by
  have hTV : ∀ {xs : List BC.Ty} {x : BC.Ty}, x ∈ xs → ∀ a ∈ x.allTypeVars,
      a ∈ xs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ := by
    intro xs x hx a ha
    exact ((forall_foldl_union (fun b => b ∈ xs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅)
      BC.Ty.allTypeVars xs ∅).mp (fun b hb => hb)).2 x hx a ha
  intro v
  apply BC.Ty.rec
    (motive_1 := fun v => ∀ σ : BC.RenSubst, (∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbolicIds ν₀ = (σ.applyTy a).substSymbolicIds ν) →
      (∀ a ∈ v.allTypeVars, a ∈ Δ.names) → v.symbolicIds = ∅ →
      instantiateValueWithSymbolicIds ν₀ σ v = (v.subst σ).substSymbolicIds ν)
    (motive_2 := fun vs => ∀ σ : BC.RenSubst, (∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbolicIds ν₀ = (σ.applyTy a).substSymbolicIds ν) →
      (∀ v ∈ vs, ∀ a ∈ v.allTypeVars, a ∈ Δ.names) →
      vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅ = ∅ →
      vs.map (instantiateValueWithSymbolicIds ν₀ σ) =
        (vs.map (BC.Ty.subst σ)).map (BC.Ty.substSymbolicIds ν))
    (motive_3 := fun V => ∀ vs, some vs ∈ V → ∀ σ : BC.RenSubst, (∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbolicIds ν₀ = (σ.applyTy a).substSymbolicIds ν) →
      (∀ v ∈ vs, ∀ a ∈ v.allTypeVars, a ∈ Δ.names) →
      vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅ = ∅ →
      vs.map (instantiateValueWithSymbolicIds ν₀ σ) =
        (vs.map (BC.Ty.subst σ)).map (BC.Ty.substSymbolicIds ν))
    (motive_4 := fun vs? => ∀ vs, vs? = some vs → ∀ σ : BC.RenSubst, (∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbolicIds ν₀ = (σ.applyTy a).substSymbolicIds ν) →
      (∀ v ∈ vs, ∀ a ∈ v.allTypeVars, a ∈ Δ.names) →
      vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅ = ∅ →
      vs.map (instantiateValueWithSymbolicIds ν₀ σ) =
        (vs.map (BC.Ty.subst σ)).map (BC.Ty.substSymbolicIds ν))
    (t := v)
  case lit =>
      intro l σ himages hw hs
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.Ty.substSymbolicIds]
  case var =>
      intro a σ himages hw hs
      simpa only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
        BC.RenSubst.toSubst_ty, BC.RenSubst.coe_shift, BC.RenSubst.applyTy] using
        himages a (hw a (by simp [BC.Ty.allTypeVars]))
  case tuple =>
      intro vs ih σ himages hw hs
      simp only [BC.Ty.symbolicIds] at hs
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.Ty.substSymbolicIds]
      exact congrArg BC.Ty.tuple (ih σ himages (fun v hv a ha => hw a (by
        simp only [BC.Ty.allTypeVars]; exact hTV hv a ha)) hs)
  case fnPtr =>
      intro n C τs τ ihs ih σ himages hw hs
      simp only [BC.Ty.symbolicIds, Finset.union_eq_empty] at hs
      have hshift : ∀ a ∈ Δ.names,
          (σ.shift.applyTy a).substSymbolicIds ν₀ = (σ.shift.applyTy a).substSymbolicIds ν := by
        intro a ha
        simp only [BC.RenSubst.applyTy, BC.RenSubst.shift, BC.Ty.substSymbolicIds_shiftLft]
        exact congrArg (BC.Ty.shiftLft 0) (himages a ha)
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
        BC.RenSubst.coe_shift, BC.Ty.substSymbolicIds,
        ihs σ.shift hshift (fun v hv a ha => hw a (by
          simp only [BC.Ty.allTypeVars, Finset.mem_union]; exact Or.inl (hTV hv a ha))) hs.1,
        ih σ.shift hshift (fun a ha => hw a (by
          simp only [BC.Ty.allTypeVars, Finset.mem_union]; exact Or.inr ha)) hs.2, hlft]
  case mutBorrow =>
      intro α p c ihp ihc σ himages hw hs
      simp only [BC.Ty.symbolicIds] at hs
      have hsp : p.symbolicIds = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_left c.symbolicIds hm)
      have hsc : c.symbolicIds = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_right p.symbolicIds hm)
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
        BC.Ty.substSymbolicIds,
        ihp σ himages (fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])) hsp,
        ihc σ himages (fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])) hsc, hlft]
  case shrBorrow =>
      intro α v ih σ himages hw hs
      simp only [BC.Ty.symbolicIds] at hs
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
        BC.Ty.substSymbolicIds,
        hlft, ih σ himages (fun a ha => hw a (by simpa [BC.Ty.allTypeVars] using ha)) hs]
  case mutLoan =>
      intro α v ih σ himages hw hs
      simp only [BC.Ty.symbolicIds] at hs
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
        BC.Ty.substSymbolicIds,
        hlft, ih σ himages (fun a ha => hw a (by simpa [BC.Ty.allTypeVars] using ha)) hs]
  case shrLoan =>
      intro α v ih σ himages hw hs
      simp only [BC.Ty.symbolicIds] at hs
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
        BC.Ty.substSymbolicIds,
        hlft, ih σ himages (fun a ha => hw a (by simpa [BC.Ty.allTypeVars] using ha)) hs]
  case resBorrow =>
      intro α p β f ihp ihf σ himages hw hs
      simp only [BC.Ty.symbolicIds] at hs
      have hsp : p.symbolicIds = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_left f.symbolicIds hm)
      have hsf : f.symbolicIds = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_right p.symbolicIds hm)
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
        BC.Ty.substSymbolicIds,
        ihp σ himages (fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])) hsp,
        ihf σ himages (fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])) hsf, hlft]
  case resLoan =>
      intro α p c β f ihp ihc ihf σ himages hw hs
      simp only [BC.Ty.symbolicIds] at hs
      have hsp : p.symbolicIds = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_left f.symbolicIds
          (Finset.mem_union_left c.symbolicIds hm))
      have hsc : c.symbolicIds = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_left f.symbolicIds
          (Finset.mem_union_right p.symbolicIds hm))
      have hsf : f.symbolicIds = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_right (p.symbolicIds ∪ c.symbolicIds) hm)
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
        BC.Ty.substSymbolicIds,
        ihp σ himages (fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])) hsp,
        ihc σ himages (fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])) hsc,
        ihf σ himages (fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])) hsf, hlft]
  case box =>
      intro v ih σ himages hw hs
      simp only [BC.Ty.symbolicIds] at hs
      simpa only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
        BC.RenSubst.toSubst_ty, BC.RenSubst.coe_shift, BC.Ty.substSymbolicIds] using
        congrArg BC.Ty.box (ih σ himages (fun a ha => hw a (by simpa [BC.Ty.allTypeVars] using ha))
          hs)
  case adt =>
      intro T αs vs ih σ himages hw hs
      simp only [BC.Ty.symbolicIds] at hs
      have hlft : σ.applyLft = σ.lft := rfl
      have hmap : αs.map (BC.LftVar.subst (σ : BC.Subst)) =
          αs.map (fun α => α.map (BC.LftVar.rename σ.applyLft)) :=
        List.map_congr_left (fun α _ => BC.RenSubst.lftVar_subst σ α)
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst,
        BC.Ty.substSymbolicIds,
        hmap, hlft, ih σ himages (fun v hv a ha => hw a (by
          simp only [BC.Ty.allTypeVars]; exact hTV hv a ha)) hs]
  case cons =>
      intro T n ts vs iht ihv σ himages hw hs
      simp only [BC.Ty.symbolicIds] at hs
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.Ty.substSymbolicIds]
      exact congrArg (BC.Ty.cons T n (ts.map (BC.Ty.subst σ)))
        (ihv σ himages (fun v hv a ha => hw a (by
          simp only [BC.Ty.allTypeVars, Finset.mem_union]; exact Or.inr (hTV hv a ha))) hs)
  case bot =>
      intro v ih σ himages hw hs
      simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.Ty.substSymbolicIds]
  case symbolic =>
      intro s l σ himages hw hs
      have : s ∈ (BC.Ty.symbolic s l).symbolicIds := by simp [BC.Ty.symbolicIds]
      rw [hs] at this
      exact (Finset.notMem_empty s this).elim
  case ifThenElse =>
      intro s a b iha ihb σ himages hw hs
      have : s ∈ (BC.Ty.ifThenElse s a b).symbolicIds := by simp [BC.Ty.symbolicIds]
      rw [hs] at this
      exact (Finset.notMem_empty s this).elim
  case variants =>
      intro T τs V _ ihV σ himages hw hs
      have hinst : instantiateValueWithSymbolicIds ν₀ σ (.variants T τs V) =
          .variants T (τs.map (BC.Ty.subst σ))
            (V.map (Option.map (List.map (instantiateValueWithSymbolicIds ν₀ σ)))) := by
        simp only [instantiateValueWithSymbolicIds, BC.Ty.variants.injEq, true_and]
        congr 1
        funext υs?
        cases υs? <;> rfl
      rw [hinst, BC.Ty.subst_variants, BC.Ty.substSymbolicIds_variants,
        BC.Variants.map_optMap_map]
      congr 1
      apply BC.Variants.map_optMap_congr
      intro υs hυs
      rw [ihV υs hυs σ himages ?_ ?_, List.map_map]
      · intro w hw' a ha
        exact hw a (BC.Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, w, hw', ha⟩))
      · apply Finset.subset_empty.mp
        intro s hm
        obtain hm | ⟨w, hw', hs'⟩ := (mem_foldl_union BC.Ty.symbolicIds υs ∅ s).mp hm
        · exact (Finset.notMem_empty s hm).elim
        · rw [← hs]
          exact BC.Ty.mem_symbolicIds_variants.mpr ⟨υs, hυs, w, hw', hs'⟩
  case nil =>
      intro σ himages hw hs
      rfl
  case cons =>
      intro v vs ih ihs σ himages hw hs
      have hsv : v.symbolicIds = ∅ := Finset.subset_empty.mp (fun s hm =>
        hs ▸ (mem_foldl_union BC.Ty.symbolicIds (v :: vs) ∅ s).mpr
          (Or.inr ⟨v, List.mem_cons_self, hm⟩))
      have hsvs : vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅ = ∅ := by
        apply Finset.subset_empty.mp
        intro s hm
        exact hs ▸ (mem_foldl_union BC.Ty.symbolicIds (v :: vs) ∅ s).mpr
          (Or.inr (by
            obtain hm | ⟨v', hv', hs'⟩ :=
              (mem_foldl_union BC.Ty.symbolicIds vs ∅ s).mp hm
            · exact (Finset.notMem_empty s hm).elim
            · exact ⟨v', List.mem_cons_of_mem v hv', hs'⟩))
      simp only [List.map_cons, ih σ himages (hw v List.mem_cons_self) hsv,
        ihs σ himages (fun v' hv' => hw v' (List.mem_cons_of_mem v hv')) hsvs]
  case nil => exact BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BC.Variants.forall_cons h₀ h
  case none => exact BC.OptTys.forall_none
  case some => intro υs h; exact BC.OptTys.forall_some h

/-- Only declared semantic type images matter to the namespace of source CALL
    arguments. Layout annotations are unchanged on both sides. -/
theorem instantiate_source_value_namespace
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (σ : BC.RenSubst)
    (ν₀ ν : SymbolicId → SymbolicId)
    (himages : ∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbolicIds ν₀ = (σ.applyTy a).substSymbolicIds ν)
    (v : BC.Ty) (hw : v.WellFormedL D Δ) (hs : v.symbolicIds = ∅) :
    instantiateValueWithSymbolicIds ν₀ σ v = (v.subst σ).substSymbolicIds ν :=
  instantiate_source_value_namespace_tyVars ν₀ ν v σ himages (typeVars_mem_names hw) hs

theorem source_call_arguments_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ : BC.LftCtx} {Ω : BC.Env}
    {p : BC.Place} {f : String} {αs : List Lifetime} {τs : List BC.Ty}
    {ops : List BC.Operand} {Out : Set BC.Outcome}
    (h : BC.EvalStmt D Δ Ξ Ω (.call p f αs τs ops) Out) :
    ∀ τ ∈ τs, τ.WellFormed D Δ := by
  cases h with
  | call he hd hα hτ hm hin hσ hl hlive hw =>
      injection he with hp hf hα' hτ' ho
      subst hτ'
      intro τ hτm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτm
      exact hw j hj
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he
  | loop he
  | callPtr he =>
      cases he

theorem source_call_namespace
    {D : BC.DeclCtx} {f_d : BC.FunDecl} {σ : BC.RenSubst} {saved : Env}
    {ν₀ ν : SymbolicId → SymbolicId} {imported : Finset SymbolicId}
    {p : BC.Place} {f : String} {αs : List Lifetime} {τs : List BC.Ty}
    {ops : List BC.Operand}
    (ha : NamespaceAgrees imported ν₀ ν)
    (hi : sourceCallerSymbolicIds f_d σ saved ⊆ imported)
    (hw : ∀ τ ∈ τs, τ.WellFormed D f_d.tyVarCtx)
    (hs : statementSymbolicIds (.call p f αs τs ops) = ∅) :
    instantiateStatementWithSymbolicIds ν₀ σ (.call p f αs τs ops) =
      statementWithSymbolicIds ν ((BC.Statement.call p f αs τs ops).subst σ) := by
  have himages (a : String) (ha' : a ∈ f_d.tyVarCtx.names) :
      (σ.applyTy a).substSymbolicIds ν₀ = (σ.applyTy a).substSymbolicIds ν := by
    apply BC.Ty.substSymbolicIds_congr
    intro s hm
    apply (ha s (hi ?_)).symm
    apply Finset.mem_union_right
    exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
      (Or.inr ⟨a, ha', hm⟩)
  have hvalues : τs.map (instantiateValueWithSymbolicIds ν₀ σ) =
      (τs.map (BC.Ty.subst σ)).map (BC.Ty.substSymbolicIds ν) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro τ hτ
    have hsτ : τ.symbolicIds = ∅ := by
      apply Finset.subset_empty.mp
      intro s hm
      have hmem : s ∈ statementSymbolicIds (.call p f αs τs ops) := by
        simp only [statementSymbolicIds]
        exact Finset.mem_union_left _
          ((mem_foldl_union BC.Ty.symbolicIds τs ∅ s).mpr (Or.inr ⟨τ, hτ, hm⟩))
      rwa [hs] at hmem
    exact instantiate_source_value_namespace σ ν₀ ν himages τ (hw τ hτ).toL hsτ
  have hoperand : instantiateOperandWithSymbolicIds ν₀ σ = BC.Operand.subst σ :=
    funext (instantiateOperandWithSymbolicIds_eq_subst ν₀ σ)
  have hrename : operandWithSymbolicIds ν = id := funext (operandWithSymbolicIds_eq_self ν)
  have hlft : σ.applyLft = σ.lft := by funext α; rfl
  simp only [instantiateStatementWithSymbolicIds, BC.Statement.subst, statementWithSymbolicIds,
    hvalues, hoperand, hrename, List.map_id, BC.RenSubst.toSubst_renameLft, hlft]

end BorrowCheck.LLBCA.Call
