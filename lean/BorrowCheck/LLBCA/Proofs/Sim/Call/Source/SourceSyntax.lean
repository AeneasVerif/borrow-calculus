module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Only declared semantic type images matter to the namespace of source CALL
    arguments. Layout annotations are unchanged on both sides. -/
theorem instantiate_source_value_namespace
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (σ : BC.Subst)
    (ν₀ ν : SymbolId → SymbolId)
    (himages : ∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbols ν₀ = (σ.applyTy a).substSymbols ν)
    (v : BC.Value) (hw : v.WellFormedRec D Δ) (hs : v.symbols = ∅) :
    instantiateValueWithSymbols ν₀ σ v = (v.subst σ).substSymbols ν := by
  revert σ hw hs
  apply BC.Value.rec
    (motive_1 := fun v => ∀ σ : BC.Subst, (∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbols ν₀ = (σ.applyTy a).substSymbols ν) →
      v.WellFormedRec D Δ → v.symbols = ∅ →
      instantiateValueWithSymbols ν₀ σ v = (v.subst σ).substSymbols ν)
    (motive_2 := fun vs => ∀ σ : BC.Subst, (∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbols ν₀ = (σ.applyTy a).substSymbols ν) →
      (∀ v ∈ vs, v.WellFormedRec D Δ) →
      vs.foldl (fun acc v => acc ∪ v.symbols) ∅ = ∅ →
      vs.map (instantiateValueWithSymbols ν₀ σ) =
        (vs.map (BC.Value.subst σ)).map (BC.Value.substSymbols ν))
    (t := v)
  case lit =>
      intro l σ himages hw hs
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols]
  case var =>
      intro a σ himages hw hs
      simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Subst.applyTy] using
        himages a (BC.Value.WellFormedRec.var_iff.mp hw)
  case tuple =>
      intro vs ih σ himages hw hs
      simp only [BC.Value.symbols] at hs
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols]
      exact congrArg BC.Value.tuple
        (ih σ himages (BC.Value.WellFormedRec.tuple_iff.mp hw) hs)
  case fnPtr =>
      intro n C τs τ ihs ih σ himages hw hs
      rw [BC.Value.WellFormedRec.fnPtr_iff] at hw
      simp only [BC.Value.symbols, Finset.union_eq_empty] at hs
      have hshift : ∀ a ∈ Δ.names,
          (σ.shift.applyTy a).substSymbols ν₀ = (σ.shift.applyTy a).substSymbols ν := by
        intro a ha
        simp only [BC.Subst.applyTy, BC.Subst.shift, BC.Value.substSymbols_shiftLft]
        exact congrArg (BC.Value.shiftLft 0) (himages a ha)
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols,
        ihs σ.shift hshift hw.1 hs.1, ih σ.shift hshift hw.2 hs.2, hlft]
  case mutBorrow =>
      intro α p c ihp ihc σ himages hw hs
      simp only [BC.Value.symbols] at hs
      obtain ⟨hc, hwp, hwc⟩ := BC.Value.WellFormedRec.mutBorrow_iff.mp hw
      have hsp : p.symbols = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_left c.symbols hm)
      have hsc : c.symbols = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_right p.symbols hm)
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols,
        ihp σ himages hwp hsp, ihc σ himages hwc hsc, hlft]
  case shrBorrow =>
      intro α v ih σ himages hw hs
      simp only [BC.Value.symbols] at hs
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols,
        hlft, ih σ himages (BC.Value.WellFormedRec.shrBorrow_iff.mp hw) hs]
  case mutLoan =>
      intro α v ih σ himages hw hs
      simp only [BC.Value.symbols] at hs
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols,
        hlft, ih σ himages (BC.Value.WellFormedRec.mutLoan_iff.mp hw) hs]
  case shrLoan =>
      intro α v ih σ himages hw hs
      simp only [BC.Value.symbols] at hs
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols,
        hlft, ih σ himages (BC.Value.WellFormedRec.shrLoan_iff.mp hw) hs]
  case resBorrow =>
      intro α p β f ihp ihf σ himages hw hs
      simp only [BC.Value.symbols] at hs
      obtain ⟨hc, hwp, hwf⟩ := BC.Value.WellFormedRec.resBorrow_iff.mp hw
      have hsp : p.symbols = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_left f.symbols hm)
      have hsf : f.symbols = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_right p.symbols hm)
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols,
        ihp σ himages hwp hsp, ihf σ himages hwf hsf, hlft]
  case resLoan =>
      intro α p c β f ihp ihc ihf σ himages hw hs
      simp only [BC.Value.symbols] at hs
      obtain ⟨hc, hf, hwp, hwc, hwf⟩ := BC.Value.WellFormedRec.resLoan_iff.mp hw
      have hsp : p.symbols = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_left f.symbols
          (Finset.mem_union_left c.symbols hm))
      have hsc : c.symbols = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_left f.symbols
          (Finset.mem_union_right p.symbols hm))
      have hsf : f.symbols = ∅ := Finset.subset_empty.mp
        (fun s hm => hs ▸ Finset.mem_union_right (p.symbols ∪ c.symbols) hm)
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols,
        ihp σ himages hwp hsp, ihc σ himages hwc hsc, ihf σ himages hwf hsf, hlft]
  case box =>
      intro v ih σ himages hw hs
      simp only [BC.Value.symbols] at hs
      simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols] using
        congrArg BC.Value.box (ih σ himages (BC.Value.WellFormedRec.box_iff.mp hw) hs)
  case adt =>
      intro T αs vs ih σ himages hw hs
      simp only [BC.Value.symbols] at hs
      have hlft : σ.applyLft = σ.lft := rfl
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols,
        hlft, ih σ himages (BC.Value.WellFormedRec.adt_iff.mp hw).2 hs]
  case cons =>
      intro T n ts vs iht ihv σ himages hw hs
      simp only [BC.Value.symbols] at hs
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols]
      exact congrArg (BC.Value.cons T n (ts.map (BC.Value.subst σ)))
        (ihv σ himages (BC.Value.WellFormedRec.cons_iff.mp hw).2.2 hs)
  case bot =>
      intro v ih σ himages hw hs
      simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.substSymbols]
  case symbolic =>
      intro s l σ himages hw hs
      have : s ∈ (BC.Value.symbolic s l).symbols := by simp [BC.Value.symbols]
      rw [hs] at this
      exact (Finset.notMem_empty s this).elim
  case ifThenElse =>
      intro s a b iha ihb σ himages hw hs
      have : s ∈ (BC.Value.ifThenElse s a b).symbols := by simp [BC.Value.symbols]
      rw [hs] at this
      exact (Finset.notMem_empty s this).elim
  case nil =>
      intro σ himages hw hs
      rfl
  case cons =>
      intro v vs ih ihs σ himages hw hs
      have hsv : v.symbols = ∅ := Finset.subset_empty.mp (fun s hm =>
        hs ▸ (mem_foldl_union BC.Value.symbols (v :: vs) ∅ s).mpr
          (Or.inr ⟨v, List.mem_cons_self, hm⟩))
      have hsvs : vs.foldl (fun acc v => acc ∪ v.symbols) ∅ = ∅ := by
        apply Finset.subset_empty.mp
        intro s hm
        exact hs ▸ (mem_foldl_union BC.Value.symbols (v :: vs) ∅ s).mpr
          (Or.inr (by
            obtain hm | ⟨v', hv', hs'⟩ :=
              (mem_foldl_union BC.Value.symbols vs ∅ s).mp hm
            · exact (Finset.notMem_empty s hm).elim
            · exact ⟨v', List.mem_cons_of_mem v hv', hs'⟩))
      simp only [List.map_cons, ih σ himages (hw v List.mem_cons_self) hsv,
        ihs σ himages (fun v' hv' => hw v' (List.mem_cons_of_mem v hv')) hsvs]

theorem source_call_arguments_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ : BC.LftCtx} {Ω : BC.Env}
    {p : BC.Place} {f : String} {αs : List Lifetime} {τs : List BC.Value}
    {ops : List BC.Operand} {Out : Set BC.Outcome}
    (h : BC.EvalStmt D Δ Ξ Ω (.call p f αs τs ops) Out) :
    ∀ τ ∈ τs, τ.WellFormed D Δ := by
  cases h with
  | call he hd ha ht hm hi hl hv hw =>
      injection he with hp hf hα hτ ho
      subst hτ
      exact hw
  | assign he | abort he | nop he | «return» he | «break» he | «continue» he
  | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he
  | callPtr he =>
      cases he

theorem source_call_namespace
    {D : BC.DeclCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {saved : Env}
    {ν₀ ν : SymbolId → SymbolId} {imported : Finset SymbolId}
    {p : BC.Place} {f : String} {αs : List Lifetime} {τs : List BC.Value}
    {ops : List BC.Operand}
    (ha : NamespaceAgrees imported ν₀ ν)
    (hi : sourceCallerSymbols f_d σ saved ⊆ imported)
    (hw : ∀ τ ∈ τs, τ.WellFormed D f_d.tyVarCtx)
    (hs : statementSymbols (.call p f αs τs ops) = ∅) :
    instantiateStatementWithSymbols ν₀ σ (.call p f αs τs ops) =
      statementWithSymbols ν ((BC.Statement.call p f αs τs ops).subst σ) := by
  have himages (a : String) (ha' : a ∈ f_d.tyVarCtx.names) :
      (σ.applyTy a).substSymbols ν₀ = (σ.applyTy a).substSymbols ν := by
    apply BC.Value.substSymbols_congr
    intro s hm
    apply (ha s (hi ?_)).symm
    apply Finset.mem_union_right
    exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ s).mpr
      (Or.inr ⟨a, ha', hm⟩)
  have hvalues : τs.map (instantiateValueWithSymbols ν₀ σ) =
      (τs.map (BC.Value.subst σ)).map (BC.Value.substSymbols ν) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro τ hτ
    have hsτ : τ.symbols = ∅ := by
      apply Finset.subset_empty.mp
      intro s hm
      have hmem : s ∈ statementSymbols (.call p f αs τs ops) := by
        simp only [statementSymbols]
        exact Finset.mem_union_left _
          ((mem_foldl_union BC.Value.symbols τs ∅ s).mpr (Or.inr ⟨τ, hτ, hm⟩))
      rwa [hs] at hmem
    exact instantiate_source_value_namespace σ ν₀ ν himages τ (hw τ hτ).toRec hsτ
  have hoperand : instantiateOperandWithSymbols ν₀ σ = BC.Operand.subst σ :=
    funext (instantiateOperandWithSymbols_eq_subst ν₀ σ)
  have hrename : operandWithSymbols ν = id := funext (operandWithSymbols_eq_self ν)
  have hlft : σ.applyLft = σ.lft := by funext α; rfl
  simp only [instantiateStatementWithSymbols, BC.Statement.subst, statementWithSymbols,
    hvalues, hoperand, hrename, List.map_id, hlft]

end BorrowCheck.LLBCA.Call
