module

public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.HR.ClosedRec
public import BorrowCheck.BC.Proofs.Transitivity

@[expose] public section

namespace BorrowCheck.BC

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedRec.tuple_iff, Value.WellFormedRec.mutBorrow_iff,
    Value.WellFormedRec.shrBorrow_iff, Value.WellFormedRec.mutLoan_iff,
    Value.WellFormedRec.shrLoan_iff, Value.WellFormedRec.box_iff,
    Value.WellFormedRec.resLoan_iff, Value.WellFormedRec.resBorrow_iff,
    Value.WellFormedRec.bot_iff, Value.WellFormedRec.ifThenElse_iff,
    Value.WellFormedRec.adt_iff, Value.WellFormedRec.cons_iff] at $hs*)

private theorem symbols_empty_of_mem {vs : List Value}
    (hs : vs.foldl (fun acc v => acc ∪ v.symbols) ∅ = ∅)
    {v : Value} (hv : v ∈ vs) : v.symbols = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hmem
  have h : s ∈ vs.foldl (fun acc v => acc ∪ v.symbols) ∅ := by
    rw [mem_foldl_union]
    exact Or.inr ⟨v, hv, hmem⟩
  simp only [hs, Finset.notMem_empty] at h

private theorem tyArg_substSymbols (T_d : TypeDecl) (τs : List Value)
    (ρ : SymbolId → SymbolId) (a : String) :
    ((T_d.tyArg τs a).getD (.var a)).substSymbols ρ =
      (T_d.tyArg (τs.map (Value.substSymbols ρ)) a).getD (.var a) := by
  unfold TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [Value.substSymbols]
  | some i =>
      simp only [List.getElem?_map]
      cases τs[i]? with
      | none => simp [Value.substSymbols]
      | some v => rfl

theorem Value.substSymbols_shiftLft (ρ : SymbolId → SymbolId) (τ : Value) :
    ∀ c, (τ.shiftLft c).substSymbols ρ = (τ.substSymbols ρ).shiftLft c := by
  apply Value.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).substSymbols ρ = (τ.substSymbols ρ).shiftLft c)
    (motive_2 := fun vs => ∀ c, (vs.map (Value.shiftLft c)).map (Value.substSymbols ρ) =
      (vs.map (Value.substSymbols ρ)).map (Value.shiftLft c))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft, Value.substSymbols]
  case tuple =>
    intro vs ih c
    simp only [Value.shiftLft, Value.substSymbols, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.substSymbols, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih c
    simp only [Value.shiftLft, Value.substSymbols, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.substSymbols, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Value.shiftLft, Value.substSymbols, ihp, ihq, ihf]
  case box =>
    intro v ih c
    simp only [Value.shiftLft, Value.substSymbols, ih]
  case adt =>
    intro T αs vs ih c
    simp only [Value.shiftLft, Value.substSymbols, ih]
  case cons =>
    intro T n vs ws ihv ihw c
    simp only [Value.shiftLft, Value.substSymbols, ihw]
  case bot =>
    intro v ih c
    simp only [Value.shiftLft, Value.substSymbols]
  case fnPtr =>
    intro n C vs v ihs ih c
    simp only [Value.shiftLft, Value.substSymbols, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw c
    simp only [Value.shiftLft, Value.substSymbols, ihv, ihw]
  case nil => intro c; rfl
  case cons =>
    intro v vs ih ihs c
    simp only [List.map_cons, ih, ihs]

private theorem SubstWfOk.shiftLft {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs : List Value} {ρ : SymbolId → SymbolId}
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ))) (c : Nat) :
    SubstWfOk D T_d Δ (τs.map (Value.shiftLft c))
      ((τs.map (Value.shiftLft c)).map (Value.substSymbols ρ)) := by
  have hcomm : (τs.map (Value.shiftLft c)).map (Value.substSymbols ρ) =
      (τs.map (Value.substSymbols ρ)).map (Value.shiftLft c) := by
    simp only [List.map_map, Function.comp_def, Value.substSymbols_shiftLft]
  rw [hcomm]
  refine ⟨hok.decls, by simpa using hok.len, by simpa using hok.len', ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedRec.shiftLft hok.decls u c (hok.args u hu)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedRec.shiftLft hok.decls u c (hok.args' u hu)
  · simp only [List.map_map, Function.comp_def, Value.shape_shiftLft]
    simpa only [List.map_map, Function.comp_def] using hok.shape

theorem SubstWfOk.compat {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Value} (hok : SubstWfOk D T_d Δ τs τs') {αs : List (Option LftVar)}
    {τ : Value} (hwf : τ.WellFormedRec D T_d.boundTyVarCtx) :
    Compat D (τ.substDecl T_d αs τs) (τ.substDecl T_d αs τs') :=
  Compat.ofShapeRec
    (Value.WellFormedRec.substDecl hok.decls τ αs τs hok.len hok.args hwf hwf.arityOk)
    (Value.WellFormedRec.substDecl hok.decls τ αs τs' hok.len' hok.args' hwf hwf.arityOk)
    (Value.shape_substDecl hok.shape τ)

/-- Namespace substitution commutes with declaration instantiation up to
    compatible layout annotations, not as literal equality. -/
theorem Value.substDecl_substSymbols_layoutEquivalent
    {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Value}
    (ρ : SymbolId → SymbolId)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)))
    {τ : Value} (hw : τ.WellFormedRec D T_d.boundTyVarCtx)
    (hs : τ.symbols = ∅) :
    LayoutEquivalent D ((τ.substDecl T_d αs τs).substSymbols ρ)
      (τ.substDecl T_d αs (τs.map (Value.substSymbols ρ))) := by
  suffices key : ∀ τ : Value, ∀ (αs : List (Option LftVar)) (τs : List Value),
      SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)) →
      τ.WellFormedRec D T_d.boundTyVarCtx → τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d αs τs).substSymbols ρ)
        (τ.substDecl T_d αs (τs.map (Value.substSymbols ρ))) from
    key τ αs τs hok hw hs
  intro τ
  apply Value.rec
    (motive_1 := fun τ => ∀ (αs : List (Option LftVar)) (τs : List Value),
      SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)) →
      τ.WellFormedRec D T_d.boundTyVarCtx → τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d αs τs).substSymbols ρ)
        (τ.substDecl T_d αs (τs.map (Value.substSymbols ρ))))
    (motive_2 := fun vs => ∀ v ∈ vs, ∀ (αs : List (Option LftVar)) (τs : List Value),
      SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)) →
      v.WellFormedRec D T_d.boundTyVarCtx → v.symbols = ∅ →
      LayoutEquivalent D ((v.substDecl T_d αs τs).substSymbols ρ)
        (v.substDecl T_d αs (τs.map (Value.substSymbols ρ))))
    (t := τ)
  case lit =>
    intro l αs τs hok hw hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .refl rfl
  case var =>
    intro a αs τs hok hw hs
    simp only [Value.substDecl, tyArg_substSymbols]
    exact .refl rfl
  case symbolic =>
    intro s l αs τs hok hw hs
    simp [Value.symbols] at hs
  case tuple =>
    intro vs ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
    refine .tuple rfl rfl (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) _ _ hok (hw _ (List.getElem_mem hi))
        (symbols_empty_of_mem hs (List.getElem_mem hi))
  case mutBorrow =>
    intro α p c ihp ihc αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .mutBorrow rfl rfl (ihp _ _ hok hw.2.1 hs.1) (ihc _ _ hok hw.2.2 hs.2)
  case shrBorrow =>
    intro α v ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .shrBorrow rfl rfl (ih _ _ hok hw hs)
  case mutLoan =>
    intro α v ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .mutLoan rfl rfl (ih _ _ hok hw hs)
  case shrLoan =>
    intro α v ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .shrLoan rfl rfl (ih _ _ hok hw hs)
  case resBorrow =>
    intro α p β f ihp ihf αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .resBorrow rfl rfl (ihp _ _ hok hw.2.1 hs.1) (ihf _ _ hok hw.2.2 hs.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .resLoan rfl rfl (ihp _ _ hok hw.2.2.1 hs.1.1) (ihc _ _ hok hw.2.2.2.1 hs.1.2)
      (ihf _ _ hok hw.2.2.2.2 hs.2)
  case box =>
    intro v ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .box rfl rfl (ih _ _ hok hw hs)
  case adt =>
    intro T βs vs ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    obtain ⟨⟨U_d, hd, hα, hτ⟩, hw⟩ := hw
    simp only [Value.substDecl, Value.substSymbols]
    refine .adt rfl rfl hd (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) _ _ hok (hw _ (List.getElem_mem hi))
        (symbols_empty_of_mem hs (List.getElem_mem hi))
  case cons =>
    intro T n vs ws ihv ihw αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
    refine .cons rfl rfl (by simp) ?_ (by simp) ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact hok.compat (hw.1 _ (List.getElem_mem hi))
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihw ws[i] (List.getElem_mem hi) _ _ hok (hw.2.2 _ (List.getElem_mem hi))
          (symbols_empty_of_mem hs (List.getElem_mem hi))
  case bot =>
    intro v ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.substDecl, Value.substSymbols]
    exact .bot rfl rfl (hok.compat hw)
  case fnPtr =>
    intro n C vs v ihs ih αs τs hok hw hs
    simp only [Value.WellFormedRec.fnPtr_iff] at hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    have hok' := hok.shiftLft 0
    have hcomm : (τs.map (Value.substSymbols ρ)).map (Value.shiftLft 0) =
        (τs.map (Value.shiftLft 0)).map (Value.substSymbols ρ) := by
      simp only [List.map_map, Function.comp_def, Value.substSymbols_shiftLft]
    simp only [Value.substDecl, Value.substSymbols, hcomm]
    refine .fnPtr rfl rfl (by simp) (fun i hi => ?_) (ih _ _ hok' hw.2 hs.2)
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ihs vs[i] (List.getElem_mem hi) _ _ hok' (hw.1 _ (List.getElem_mem hi))
        (symbols_empty_of_mem hs.1 (List.getElem_mem hi))
  case ifThenElse =>
    intro s v w ihv ihw αs τs hok hw hs
    simp [Value.symbols] at hs
  case nil =>
    intro v hv
    simp at hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw

theorem TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Value} {n : Nat}
    (ρ : SymbolId → SymbolId)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length) :
    Value.LayoutEquivalent D ((T_d.fieldTypes n αs τs)[k].substSymbols ρ)
      ((T_d.fieldTypes n αs (τs.map (Value.substSymbols ρ)))[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  obtain ⟨hconsistent, hctors, hvariance, hmove, hcallable, hforget⟩ := hok.decls.1 T T_d hd
  have hw := hctors _ hctor k hk'
  obtain ⟨hbound, hnonempty, hlfts, hnames, htynames, hmoveLen, hforgetLen, hs⟩ :=
    hconsistent
  have hs' := hs _ hctor _ (List.getElem_mem hk')
  simpa only [TypeDecl.fieldTypes, List.getElem_map] using
    Value.substDecl_substSymbols_layoutEquivalent ρ hok hw.toRec hs'

/-- The struct case may replace a renamed instantiated field with the field
    instantiated at renamed arguments; layout annotations need not coincide. -/
theorem TypeDecl.fieldTypes_substSymbols_forgettable
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    {αs : List (Option LftVar)} {τs : List Value} {n : Nat}
    (ρ : SymbolId → SymbolId)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hw : ((T_d.fieldTypes n αs τs)[k].substSymbols ρ).WellFormed D Δ)
    (hf : Forgettable D Δ Γ Α inside
      ((T_d.fieldTypes n αs τs)[k].substSymbols ρ)) :
    Forgettable D Δ Γ Α inside
      ((T_d.fieldTypes n αs (τs.map (Value.substSymbols ρ)))[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := (hok.decls.1 T T_d hd).2.1 _ hctor k hk'
  have hw' := Value.WellFormedRec.substDecl hok.decls _ αs _ hok.len' hok.args'
    hfield.toRec hfield.toRec.arityOk
  exact (TypeDecl.fieldTypes_substSymbols_layoutEquivalent ρ hok hd hn k hk).forgettable
    hok.decls hw (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using hw') hf

theorem Value.substSymbols_openLft (ρ : SymbolId → SymbolId)
    (βs : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k βs).substSymbols ρ = (τ.substSymbols ρ).openLft k βs := by
  apply Value.rec
    (motive_1 := fun τ => ∀ k,
      (τ.openLft k βs).substSymbols ρ = (τ.substSymbols ρ).openLft k βs)
    (motive_2 := fun vs => ∀ k, (vs.map (Value.openLft k βs)).map (Value.substSymbols ρ) =
      (vs.map (Value.substSymbols ρ)).map (Value.openLft k βs))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.openLft, Value.substSymbols]
  case tuple =>
    intro vs ih k
    simp only [Value.openLft, Value.substSymbols, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Value.openLft, Value.substSymbols, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih k
    simp only [Value.openLft, Value.substSymbols, ih]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Value.openLft, Value.substSymbols, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [Value.openLft, Value.substSymbols, ihp, ihq, ihf]
  case box =>
    intro v ih k
    simp only [Value.openLft, Value.substSymbols, ih]
  case adt =>
    intro T αs vs ih k
    simp only [Value.openLft, Value.substSymbols, ih]
  case cons =>
    intro T n vs ws ihv ihw k
    simp only [Value.openLft, Value.substSymbols, ihw]
  case bot =>
    intro v ih k
    simp only [Value.openLft, Value.substSymbols]
  case fnPtr =>
    intro n C vs v ihs ih k
    simp only [Value.openLft, Value.substSymbols, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw k
    simp only [Value.openLft, Value.substSymbols, ihv, ihw]
  case nil => intro k; rfl
  case cons =>
    intro v vs ih ihs k
    simp only [List.map_cons, ih, ihs]

theorem Value.substSymbols_openBody (ρ : SymbolId → SymbolId)
    (βs : List (Option Lifetime)) (τ : Value) :
    (τ.openBody βs).substSymbols ρ = (τ.substSymbols ρ).openBody βs :=
  Value.substSymbols_openLft ρ βs τ 0

theorem Value.LCv_substSymbols' (σ : SymbolId → SymbolId) (τ : Value) :
    ∀ (A : List Nat), τ.LCv A → (τ.substSymbols σ).LCv A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.LCv A → (τ.substSymbols σ).LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat), Values.LCv A τs →
      Values.LCv A (τs.map (Value.substSymbols σ)))
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Value.substSymbols, Value.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Value.substSymbols, Value.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Value.substSymbols, Value.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Value.substSymbols, Value.LCv] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Value.substSymbols, Value.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.substSymbols, Value.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Value.substSymbols, Value.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2.1, h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Value.substSymbols, Value.LCv] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Value.substSymbols, Value.LCv] at h ⊢
    exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Value.substSymbols, Value.LCv] at h ⊢
    exact ⟨h.1, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Value.substSymbols, Value.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case nil => intros; trivial
  case cons => intro τ τs ih ihs A h; exact ⟨ih A h.1, ihs A h.2⟩

theorem Value.LCv.substSymbols (σ : SymbolId → SymbolId) {A : List Nat} {τ : Value}
    (h : τ.LCv A) : (τ.substSymbols σ).LCv A :=
  Value.LCv_substSymbols' σ τ A h

section NamespaceTransport

variable {D : DeclCtx} {ρ : SymbolId → SymbolId}
  (hD : D.WellFormed)
  (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
    τ.WellFormedRec D Δ → Compat D τ (τ.substSymbols ρ))

include hD hρ

private theorem namespace_wellFormedRec {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormedRec D Δ) : (τ.substSymbols ρ).WellFormedRec D Δ :=
  (Compat.wellFormedRec_iff hD (hρ hw)).mp hw

private theorem namespace_wellFormed {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormed D Δ) : (τ.substSymbols ρ).WellFormed D Δ :=
  ⟨hw.toLC.substSymbols ρ, namespace_wellFormedRec hD hρ hw.toRec⟩

omit hD in
private theorem namespace_compat {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormedRec D Δ) (hw : w.WellFormedRec D Δ)
    (hc : Compat D v w) : Compat D (v.substSymbols ρ) (w.substSymbols ρ) :=
  (hρ hv).symm.trans (hc.trans (hρ hw))

private theorem namespace_substWfOk {Δ : TyVarCtx} {T_d : TypeDecl}
    {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormedRec D Δ) :
    SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)) := by
  refine ⟨hD, hlen, by simpa using hlen, hw, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact namespace_wellFormedRec hD hρ (hw v hv)
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hρ (hw v hv)).toShape

private theorem namespace_field_subtypes {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d) (hlc : (Value.adt T αs τs).LC [])
    (hwr : (Value.adt T αs τs).WellFormedRec D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) :
    let v := (T_d.fieldTypes n αs τs)[k].substSymbols ρ
    let w := (T_d.fieldTypes n αs (τs.map (Value.substSymbols ρ)))[k]'(by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  have hw : (Value.adt T αs τs).WellFormed D Δ := ⟨hlc, hwr⟩
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ (fun v hv => (hargs v hv).toRec)
  have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw k hk
  have hw' : (Value.adt T αs (τs.map (Value.substSymbols ρ))).WellFormedRec D Δ :=
    Value.WellFormedRec.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := TypeDecl.fieldTypes_wellFormedRec hD hd hw' k
    (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
  have hv := namespace_wellFormed hD hρ hfield
  exact (TypeDecl.fieldTypes_substSymbols_layoutEquivalent ρ hok hd hn k hk).subtypeRec
    hD Δ Γ Α hv.toLC hv.toRec hfield'


omit hD hρ

/-- Namespace substitution commutes with sanitizing. -/
theorem Value.substSymbols_sanitize (ρ : SymbolId → SymbolId) (τ : Value) :
    ∀ A, (τ.sanitize A).substSymbols ρ = (τ.substSymbols ρ).sanitize A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ A, (τ.sanitize A).substSymbols ρ = (τ.substSymbols ρ).sanitize A)
    (motive_2 := fun vs => ∀ A, (vs.map (Value.sanitize A)).map (Value.substSymbols ρ) =
      (vs.map (Value.substSymbols ρ)).map (Value.sanitize A))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.sanitize, Value.substSymbols]
  case tuple =>
    intro vs ih A
    simp only [Value.sanitize, Value.substSymbols, ih]
  case mutBorrow =>
    intro α p q ihp ihq A
    simp only [Value.sanitize, Value.substSymbols, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih A
    simp only [Value.sanitize, Value.substSymbols, ih]
  case resBorrow =>
    intro α p β f ihp ihf A
    simp only [Value.sanitize, Value.substSymbols, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf A
    simp only [Value.sanitize, Value.substSymbols, ihp, ihq, ihf]
  case box =>
    intro v ih A
    simp only [Value.sanitize, Value.substSymbols, ih]
  case adt =>
    intro T αs vs ih A
    simp only [Value.sanitize, Value.substSymbols, ih]
  case cons =>
    intro T n vs ws ihv ihw A
    simp only [Value.sanitize, Value.substSymbols, ihw]
  case bot =>
    intro v ih A
    simp only [Value.sanitize, Value.substSymbols]
  case fnPtr =>
    intro n C vs v ihs ih A
    simp only [Value.sanitize, Value.substSymbols, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw A
    simp only [Value.sanitize, Value.substSymbols, ihv, ihw]
  case nil => intro A; rfl
  case cons =>
    intro v vs ih ihs A
    simp only [List.map_cons, ih, ihs]

/-- Proven together: the two judgements are mutually defined. The induction is
    on derivations between locally closed values (`subtypeBlock_closedRec`):
    the bridge between instantiated field types needs local closure. -/
private theorem subtypeBlock_substSymbols (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedRec D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v w : Value}, SharedSubtype D Δ Γ v w →
      v.WellFormedRec D Δ → w.WellFormedRec D Δ →
      SharedSubtype D Δ Γ ((v.sanitize []).substSymbols ρ) ((w.sanitize []).substSymbols ρ)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, Subtype D Δ Γ Α v w →
      v.WellFormedRec D Δ → w.WellFormedRec D Δ →
      Subtype D Δ Γ (Α.image (LftVar.sanitize [])) ((v.sanitize []).substSymbols ρ)
        ((w.sanitize []).substSymbols ρ)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedRec D Δ →
      Forgettable D Δ Γ (Α.image (LftVar.sanitize [])) inside
        ((v.sanitize []).substSymbols ρ)) := by
  refine subtypeBlock_closedRec (Δ := Δ) hD
      (fun Γ v w => SharedSubtype D Δ Γ (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ p v w => SharedSubtypeV D Δ Γ p (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ Α v w => Subtype D Δ Γ Α (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ p v w => SubtypeV D Δ Γ p (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ Α inside v => Forgettable D Δ Γ Α inside (v.substSymbols ρ))
      (fun hΓ h => h.mono hΓ) (fun hΓ h => h.mono hΓ) (fun hΑ h => h.change_alpha hΑ)
      (fun _ _ _ _ _ _ h₀ h₁ => .transRule h₀ h₁) (fun _ _ _ _ _ _ h₀ h₁ => .transRule h₀ h₁)
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse
  case sRefl =>
    intro Γ v w he hw hw' hc hc'
    subst he
    exact .refl rfl
  case sLiteralValue =>
    intro Γ v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
  case sMutBorrow =>
    intro Γ v w α β p p' c c' he₀ he₁ hl _ _ ihp ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .mutBorrow rfl rfl hl (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1)
      (ih hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case sShrBorrow =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .shrBorrow rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case sMutLoan =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case sShrLoan =>
    intro Γ v w α β τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .shrLoan rfl rfl (ih hw hw' hc.2 hc'.2)
  case sResBorrow =>
    intro Γ v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ _ _ ih ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1 hc.2.1 hc'.2.1)
      (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case sResBorrowActivate =>
    intro Γ v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowActivate rfl rfl hd
  case sResBorrowRight =>
    intro Γ v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowRight rfl rfl
  case sResLoan =>
    intro Γ v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .resLoan rfl rfl hl₀ hl₁
      (namespace_compat hρ hw.2.2.1 hw'.2.2.1 hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case sResLoanActivate =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.substSymbols]
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.1 hw.2.2.2.1 hpc)
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf)
  case sResLoanDeadRight =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.substSymbols]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case sBox =>
    intro Γ v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .box rfl rfl (ih hw hw' hc hc')
  case sTuple =>
    intro Γ v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case sBot =>
    intro Γ v w τ τ_p he₀ he₁ hcp hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .bot rfl rfl ((hρ hw).symm.trans hcp)
  case sMutLoanDeadLeft =>
    intro Γ v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.LC] at hc
    simp only [Value.substSymbols]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case sShrLoanLeft =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.LC] at hc
    simp only [Value.substSymbols]
    exact .shrLoanLeft rfl rfl (ih hw hw' hc.2 hc')
  case sMutLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.LC] at hc'
    simp only [Value.substSymbols]
    exact .mutLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case sShrLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.LC] at hc'
    simp only [Value.substSymbols]
    exact .shrLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case sAdt =>
    intro Γ v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .adt rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case sCons =>
    intro Γ v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case sConsAdt =>
    intro Γ v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih
      hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedRec.adt_iff.mp hw').2
    have hvals := (Value.WellFormedRec.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.LC [] := by
      simp only [Value.LC, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.substSymbols]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd ⟨hc', hw'⟩ i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toRec
        (hlcv _ (List.getElem_mem hi)) hfield.toLC
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ ∅).1
      have hshared := hbridge.toSharedRec hD (namespace_wellFormedRec hD hρ hfield.toRec)
      simpa only [List.getElem_map] using SharedSubtype.transRule hren hshared
  case sAdtStruct =>
    intro Γ v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih
      hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedRec.adt_iff.mp hw).2
    have hvals := (Value.WellFormedRec.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.LC [] := by
      simp only [Value.LC, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.substSymbols]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi))).symm.trans (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd ⟨hc, hw⟩ i hk
      have hren := ih i hk hfield.toRec (hvals _ (List.getElem_mem (by omega))) hfield.toLC
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ ∅).2
      have hfield' := (hbridge.wellFormedRec_iff hD).mpr
        (namespace_wellFormedRec hD hρ hfield.toRec)
      have hshared := hbridge.toSharedRec hD hfield'
      simpa only [List.getElem_map] using SharedSubtype.transRule hshared hren
  case sSymbolicElim =>
    intro Γ v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
    intro Γ v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .symbolicSubtype rfl rfl ht
  case sIfThenElse =>
    intro Γ v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1) (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2)
  case sCovariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .covariant (ih hw hw' hc hc')
  case sContravariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .contravariant (ih hw' hw hc' hc)
  case sInvariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    exact .invariant (ih₀ hw hw' hc hc') (ih₁ hw' hw hc' hc)
  case sFnPtr =>
    intro Γ v w n C C' τs τs' τ τ' he₀ he₁ hlen L hC hs h ihs ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.WellFormedRec.fnPtr_iff] at hw hw'
    simp only [Value.LC, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .fnPtr rfl rfl (by simpa using hlen) L hC
      (fun βs hl hnd hL k hk => ?_) (fun βs hl hnd hL => ?_)
    · have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hl
      simp only [List.length_map] at hk
      simp only [List.getElem_map, ← Value.substSymbols_openBody ρ]
      exact ihs βs hl hnd hL k hk
        (Value.WellFormedRec.openBody hD _ (hw'.1 _ (List.getElem_mem (by omega))))
        (Value.WellFormedRec.openBody hD _ (hw.1 _ (List.getElem_mem hk)))
        (Value.LC_openBody hβ (hc'.2.1 _ (List.getElem_mem (by omega))))
        (Value.LC_openBody hβ (hc.2.1 _ (List.getElem_mem hk)))
    · have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hl
      simp only [← Value.substSymbols_openBody ρ]
      exact ih βs hl hnd hL (Value.WellFormedRec.openBody hD _ hw.2)
        (Value.WellFormedRec.openBody hD _ hw'.2) (Value.LC_openBody hβ hc.2.2)
        (Value.LC_openBody hβ hc'.2.2)
  case refl =>
    intro Γ Α v w he hw hw' hc hc'
    subst he
    exact .refl rfl
  case literalValue =>
    intro Γ Α v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc₀ ihp ihc hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case shrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ihs hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .shrBorrow rfl rfl hl (ihs hw hw' hc.2 hc'.2)
  case mutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case shrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .shrLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case resBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1) (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case resBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf
      ihp ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case resLoanActivate =>
    intro Γ Α v w α β p c f he₀ he₁ hd hcf hf ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.LC] at hc
    have hf' := ih
      (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    simp only [Value.substSymbols] at hf' ⊢
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf) hf'
  case resLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.substSymbols]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case shrLoanSubsumed =>
    intro Γ Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.LC] at hc
    simp only [Value.substSymbols]
    exact .shrLoanSubsumed rfl rfl hmem hl (ih hw hw' hc.2 hc')
  case box =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .box rfl rfl (ih hw hw' hc hc')
  case tuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hcb ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .bot rfl rfl (ih hw hc) (hcb.trans (hρ hw))
  case mutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.LC] at hc
    simp only [Value.substSymbols]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case shrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.LC] at hc
    simp only [Value.substSymbols]
    exact .shrLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case mutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht hf iht ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.LC] at hc'
    simp only [Value.substSymbols]
    exact .mutLoanRight rfl rfl (iht hw hw' hc hc'.2) (ihf hw hc)
  case mutLoanSame =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.LC] at hc'
    simp only [Value.substSymbols]
    exact .mutLoanSame rfl rfl (ih hw hw' hc hc'.2)
  case shrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.LC] at hc'
    simp only [Value.substSymbols]
    exact .shrLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case adt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .adt rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case cons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi))
        (hw'.2.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case consAdt =>
    intro Γ Α v w T T_d n αs ts us vs fs
      he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedRec.adt_iff.mp hw').2
    have hvals := (Value.WellFormedRec.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.LC [] := by
      simp only [Value.LC, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.substSymbols]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd ⟨hc', hw'⟩ i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toRec
        (hlcv _ (List.getElem_mem hi)) hfield.toLC
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ Α).1
      simpa only [List.getElem_map] using Subtype.transRule hren hbridge
  case adtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedRec.adt_iff.mp hw).2
    have hvals := (Value.WellFormedRec.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.LC [] := by
      simp only [Value.LC, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.substSymbols]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi))).symm.trans (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd ⟨hc, hw⟩ i hk
      have hren := ih i hk hfield.toRec (hvals _ (List.getElem_mem (by omega))) hfield.toLC
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ Α).2
      simpa only [List.getElem_map] using Subtype.transRule hbridge hren
  case symbolicElim =>
    intro Γ Α v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.LC] at hc hc'
    simp only [Value.substSymbols]
    exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1) (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2)
  case covariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .covariant (ih hw hw' hc hc')
  case contravariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .contravariant (ih hw' hw hc' hc)
  case invariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    exact .invariant (ih₀ hw hw' hc hc') (ih₁ hw' hw hc' hc)
  case fVar =>
    intro Γ Α inside v name he hf hw hc
    subst he
    simp only [Value.substSymbols]
    exact .var rfl hf
  case fBox =>
    intro Γ Α inside v τ he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.LC] at hc
    simp only [Value.substSymbols]
    exact .box rfl (ih hw hc)
  case fTuple =>
    intro Γ Α inside v vs he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.LC, Values.LC_iff] at hc
    simp only [Value.substSymbols]
    refine .tuple rfl ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hc _ (List.getElem_mem hi))
  case fLit =>
    intro Γ Α inside v l he hw hc
    subst he
    simp only [Value.substSymbols]
    exact .lit rfl
  case fMutBorrow =>
    intro Γ Α inside v β p c he ht hf iht ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Value.LC] at hc
    simp only [Value.substSymbols]
    exact .mutBorrow rfl (iht hw.2.2 hw.2.1 hc.2.2 hc.2.1) (ihf hw.2.2 hc.2.2)
  case fShrBorrow =>
    intro Γ Α inside v β τ he hw hc
    subst he
    simp only [Value.substSymbols]
    exact .shrBorrow rfl
  case fMutLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.LC] at hc
    simp only [Value.substSymbols]
    exact .mutLoan rfl (ih hw hc.2) hi
  case fShrLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.LC] at hc
    simp only [Value.substSymbols]
    exact .shrLoan rfl (ih hw hc.2) hi
  case fResBorrow =>
    intro Γ Α inside v α β p f he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.LC] at hc
    have hf' := ih
      (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩)
      ⟨hc.2.2.1, hc.2.2.2, hc.2.1⟩
    simp only [Value.substSymbols] at hf' ⊢
    exact .resBorrow rfl hf'
  case fResLoan =>
    intro Γ Α inside v α β p c f he hp hf ihp ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Value.LC] at hc
    have hp' := ihp
      (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have hf' := ihf
      (Value.WellFormedRec.mutLoan_iff.mpr hw.2.2.2.2) ⟨hc.2.2.2.1, hc.2.2.2.2⟩
    simp only [Value.substSymbols] at hp' hf' ⊢
    exact .resLoan rfl hp' hf'
  case fAdt =>
    intro Γ Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.LC, Values.LC_iff] at hc
    simp only [Value.substSymbols]
    refine .adt rfl hd hlenα (by simpa using hlenτ) hl ?_
    intro i hi hcf
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi hcf (hw.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fCons =>
    intro Γ Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.LC, Values.LC_iff] at hc
    simp only [Value.substSymbols]
    refine .cons rfl hd hlenτ hn (by simpa using hlenυ) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fStruct =>
    intro Γ Α inside v T T_d αs ts fs he hd hlenα hlenτ hone hefields hf ih hw hc
    subst he; subst hefields
    have hargs := (Value.WellFormedRec.adt_iff.mp hw).2
    have hok := namespace_substWfOk hD hρ hlenτ hargs
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.substSymbols]
    refine .struct rfl hd hlenα (by simpa using hlenτ) hone rfl ?_
    intro i hi
    have hk : i < (T_d.fieldTypes 0 αs ts).length := by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hi
    have hfieldWf := TypeDecl.fieldTypes_wellFormed hD hd ⟨hc, hw⟩ i hk
    have hren := ih i hk hfieldWf.toRec hfieldWf.toLC
    exact TypeDecl.fieldTypes_substSymbols_forgettable ρ hok hd hn i hk
      (namespace_wellFormed hD hρ hfieldWf) hren
  case fBot =>
    intro Γ Α inside v τ he hw hc
    subst he
    simp only [Value.substSymbols]
    exact .bot rfl
  case fSymbolic =>
    intro Γ Α inside v s l he hw hc
    subst he
    simp only [Value.substSymbols]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ Α inside v v₀ v₁ s he h₀ h₁ ih₀ ih₁ hw hc
    subst he
    unfold_wfr hw
    simp only [Value.LC] at hc
    simp only [Value.substSymbols]
    exact .ifThenElse rfl (ih₀ hw.2.1 hc.1) (ih₁ hw.2.2 hc.2)
  case fnPtr =>
    intro Γ Α v w n C C' τs τs' τ τ' he₀ he₁ hlen L hC hs h ihs ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.WellFormedRec.fnPtr_iff] at hw hw'
    simp only [Value.LC, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .fnPtr rfl rfl (by simpa using hlen) L hC
      (fun βs hl hnd hL k hk => ?_) (fun βs hl hnd hL => ?_)
    · have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hl
      simp only [List.length_map] at hk
      simp only [List.getElem_map, ← Value.substSymbols_openBody ρ]
      exact ihs βs hl hnd hL k hk
        (Value.WellFormedRec.openBody hD _ (hw'.1 _ (List.getElem_mem (by omega))))
        (Value.WellFormedRec.openBody hD _ (hw.1 _ (List.getElem_mem hk)))
        (Value.LC_openBody hβ (hc'.2.1 _ (List.getElem_mem (by omega))))
        (Value.LC_openBody hβ (hc.2.1 _ (List.getElem_mem hk)))
    · have hβ : (βs.map some).length = n := by simpa only [List.length_map] using hl
      simp only [← Value.substSymbols_openBody ρ]
      exact ih βs hl hnd hL (Value.WellFormedRec.openBody hD _ hw.2)
        (Value.WellFormedRec.openBody hD _ hw'.2) (Value.LC_openBody hβ hc.2.2)
        (Value.LC_openBody hβ hc'.2.2)
  case fFnPtr =>
    intro Γ Α inside v n C τs τ he hw hc
    subst he
    simp only [Value.substSymbols]
    exact .fnPtr rfl

/-- A value closed outside its layout annotations is a subtype, both ways, of
    the namespace substitution of its sanitized form. -/
private theorem substSymbols_bridge (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedRec D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} (Γ : LftCtx) (Α : LftSet) {v : Value}
    (hw : v.WellFormedRec D Δ) (hc : v.LCv []) :
    Subtype D Δ Γ Α (v.substSymbols ρ) ((v.sanitize []).substSymbols ρ) ∧
      Subtype D Δ Γ Α ((v.sanitize []).substSymbols ρ) (v.substSymbols ρ) := by
  rw [Value.substSymbols_sanitize]
  have hwe := namespace_wellFormedRec hD hρ hw
  exact (Value.layoutEquivalent_sanitize hD _ [] (hc.substSymbols ρ) hwe).subtypeRecV hD Δ Γ Α
    (hc.substSymbols ρ) hwe ((Value.WellFormedRec.sanitize_iff hD _ []).mpr hwe)

theorem SharedSubtype.substSymbols_of_compatRec
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedRec D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormedRec D Δ)
    (hcv : v.LCv []) (hcw : w.LCv []) :
    SharedSubtype D Δ Γ (v.substSymbols ρ) (w.substSymbols ρ) := by
  have hw' := (h.wellFormedRec_iff hD).mp hw
  have hmain := (subtypeBlock_substSymbols hD hρ).1 h hw hw'
  have hbv := substSymbols_bridge hD hρ Γ ∅ hw hcv
  have hbw := substSymbols_bridge hD hρ Γ ∅ hw' hcw
  have hws' := namespace_wellFormedRec hD hρ ((Value.WellFormedRec.sanitize_iff hD w []).mpr hw')
  exact .transRule (hbv.1.toSharedRec hD (namespace_wellFormedRec hD hρ hw))
    (.transRule hmain (hbw.2.toSharedRec hD hws'))

theorem Subtype.substSymbols_of_compatRec
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedRec D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormedRec D Δ)
    (hcv : v.LCv []) (hcw : w.LCv []) :
    Subtype D Δ Γ Α (v.substSymbols ρ) (w.substSymbols ρ) := by
  have hw' := (h.wellFormedRec_iff hD).mp hw
  have hmain := ((subtypeBlock_substSymbols hD hρ).2.1 h hw hw').change_alpha
    (LftSet.image_sanitize_sub Γ Α)
  exact .transRule (substSymbols_bridge hD hρ Γ Α hw hcv).1
    (.transRule hmain (substSymbols_bridge hD hρ Γ Α hw' hcw).2)

theorem Forgettable.substSymbols_of_compatRec
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedRec D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormedRec D Δ) (hc : v.LCv []) :
    Forgettable D Δ Γ Α inside (v.substSymbols ρ) := by
  have hmain := ((subtypeBlock_substSymbols hD hρ).2.2 h hw).change_alpha (Α' := Α)
    (fun β hβ => (LftSet.image_sanitize_sub Γ Α β hβ).elim
      (fun h => Or.inr (Or.inr ⟨β, h, LftLe.refl rfl⟩)) (fun h => Or.inr (Or.inl h)))
  exact Forgettable.of_subtypeRecV hD (namespace_wellFormedRec hD hρ hw) (hc.substSymbols ρ)
    (substSymbols_bridge hD hρ Γ Α hw hc).1 hmain

theorem SharedSubtype.substSymbols_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedRec D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormed D Δ) (hcw : w.LCv []) :
    SharedSubtype D Δ Γ (v.substSymbols ρ) (w.substSymbols ρ) :=
  h.substSymbols_of_compatRec hD hρ hw.toRec hw.toLC.toLCv hcw

theorem Subtype.substSymbols_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedRec D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormed D Δ) (hcw : w.LCv []) :
    Subtype D Δ Γ Α (v.substSymbols ρ) (w.substSymbols ρ) :=
  h.substSymbols_of_compatRec hD hρ hw.toRec hw.toLC.toLCv hcw

theorem Forgettable.substSymbols_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedRec D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormed D Δ) :
    Forgettable D Δ Γ Α inside (v.substSymbols ρ) :=
  h.substSymbols_of_compatRec hD hρ hw.toRec hw.toLC.toLCv

end NamespaceTransport

end BorrowCheck.BC
