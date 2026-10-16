/-
  BC typing judgements are preserved by conditional simplification
  (`Value.expand`), following the namespace-transport proofs of
  `Proofs/SymbolsSubtyping.lean`.
-/
module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.Expand
public import BorrowCheck.BC.Proofs.HR.ClosedRec
public import BorrowCheck.BC.Proofs.HR.ReorgLCv
public import BorrowCheck.BC.Proofs.HR.LayoutRename

@[expose] public section

namespace BorrowCheck.BC

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff, Value.WellFormedL.cons_iff] at $hs*)

private theorem symbols_empty_of_mem {vs : List Value}
    (hs : vs.foldl (fun acc v => acc ∪ v.symbols) ∅ = ∅)
    {v : Value} (hv : v ∈ vs) : v.symbols = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hmem
  have h : s ∈ vs.foldl (fun acc v => acc ∪ v.symbols) ∅ := by
    rw [mem_foldl_union]
    exact Or.inr ⟨v, hv, hmem⟩
  simp only [hs, Finset.notMem_empty] at h

private theorem tyArg_expand (T_d : TypeDecl) (τs : List Value)
    (gs : SymbolId) (gb : Bool) (a : String) :
    ((T_d.tyArg τs a).getD (.var a)).expand gs gb =
      (T_d.tyArg (τs.map (Value.expand gs gb)) a).getD (.var a) := by
  unfold TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [Value.expand]
  | some i =>
      simp only [List.getElem?_map]
      cases τs[i]? with
      | none => simp [Value.expand]
      | some v => rfl

private theorem Value.expand_shiftLft (gs : SymbolId) (gb : Bool) (τ : Value) :
    ∀ c, (τ.shiftLft c).expand gs gb = (τ.expand gs gb).shiftLft c := by
  apply Value.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).expand gs gb = (τ.expand gs gb).shiftLft c)
    (motive_2 := fun vs => ∀ c, (vs.map (Value.shiftLft c)).map (Value.expand gs gb) =
      (vs.map (Value.expand gs gb)).map (Value.shiftLft c))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft, Value.expand]
  case tuple =>
    intro vs ih c
    simp only [Value.shiftLft, Value.expand, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.expand, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih c
    simp only [Value.shiftLft, Value.expand, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.expand, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Value.shiftLft, Value.expand, ihp, ihq, ihf]
  case box =>
    intro v ih c
    simp only [Value.shiftLft, Value.expand, ih]
  case adt =>
    intro T αs vs ih c
    simp only [Value.shiftLft, Value.expand, ih]
  case cons =>
    intro T n vs ws ihv ihw c
    simp only [Value.shiftLft, Value.expand, ihw]
  case bot =>
    intro v ih c
    simp only [Value.shiftLft, Value.expand]
  case fnPtr =>
    intro n C vs v ihs ih c
    simp only [Value.shiftLft, Value.expand, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw c
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false => simp only [Value.shiftLft, Value.expand, ↓reduceIte, Bool.false_eq_true, ihw]
      | true => simp only [Value.shiftLft, Value.expand, ↓reduceIte, ihv]
    · simp only [Value.shiftLft, Value.expand, hs, ↓reduceIte, ihv, ihw]
  case nil => intro c; rfl
  case cons =>
    intro v vs ih ihs c
    simp only [List.map_cons, ih, ihs]

private theorem SubstWfOk.shiftLft {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs : List Value} {gs : SymbolId} {gb : Bool}
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expand gs gb))) (c : Nat) :
    SubstWfOk D T_d Δ (τs.map (Value.shiftLft c))
      ((τs.map (Value.shiftLft c)).map (Value.expand gs gb)) := by
  have hcomm : (τs.map (Value.shiftLft c)).map (Value.expand gs gb) =
      (τs.map (Value.expand gs gb)).map (Value.shiftLft c) := by
    simp only [List.map_map, Function.comp_def, Value.expand_shiftLft]
  rw [hcomm]
  refine ⟨hok.decls, by simpa using hok.len, by simpa using hok.len', ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedL.shiftLft hok.decls u c (hok.args u hu)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedL.shiftLft hok.decls u c (hok.args' u hu)
  · simp only [List.map_map, Function.comp_def, Value.shape_shiftLft]
    simpa only [List.map_map, Function.comp_def] using hok.shape

/-- Namespace substitution commutes with declaration instantiation up to
    compatible layout annotations, not as literal equality. -/
theorem Value.substDecl_expand_layoutEquivalent
    {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Value}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expand gs gb)))
    {τ : Value} (hw : τ.WellFormedL D T_d.boundTyVarCtx)
    (hs : τ.symbols = ∅) :
    LayoutEquivalent D ((τ.substDecl T_d αs τs).expand gs gb)
      (τ.substDecl T_d αs (τs.map (Value.expand gs gb))) := by
  suffices key : ∀ τ : Value, ∀ (αs : List (Option LftVar)) (τs : List Value),
      SubstWfOk D T_d Δ τs (τs.map (Value.expand gs gb)) →
      τ.WellFormedL D T_d.boundTyVarCtx → τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d αs τs).expand gs gb)
        (τ.substDecl T_d αs (τs.map (Value.expand gs gb))) from
    key τ αs τs hok hw hs
  intro τ
  apply Value.rec
    (motive_1 := fun τ => ∀ (αs : List (Option LftVar)) (τs : List Value),
      SubstWfOk D T_d Δ τs (τs.map (Value.expand gs gb)) →
      τ.WellFormedL D T_d.boundTyVarCtx → τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d αs τs).expand gs gb)
        (τ.substDecl T_d αs (τs.map (Value.expand gs gb))))
    (motive_2 := fun vs => ∀ v ∈ vs, ∀ (αs : List (Option LftVar)) (τs : List Value),
      SubstWfOk D T_d Δ τs (τs.map (Value.expand gs gb)) →
      v.WellFormedL D T_d.boundTyVarCtx → v.symbols = ∅ →
      LayoutEquivalent D ((v.substDecl T_d αs τs).expand gs gb)
        (v.substDecl T_d αs (τs.map (Value.expand gs gb))))
    (t := τ)
  case lit =>
    intro l αs τs hok hw hs
    simp only [Value.substDecl, Value.expand]
    exact .refl rfl
  case var =>
    intro a αs τs hok hw hs
    simp only [Value.substDecl, tyArg_expand]
    exact .refl rfl
  case symbolic =>
    intro s l αs τs hok hw hs
    simp [Value.symbols] at hs
  case tuple =>
    intro vs ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expand]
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
    simp only [Value.substDecl, Value.expand]
    exact .mutBorrow rfl rfl (ihp _ _ hok hw.2.1 hs.1) (ihc _ _ hok hw.2.2 hs.2)
  case shrBorrow =>
    intro α v ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expand]
    exact .shrBorrow rfl rfl (ih _ _ hok hw hs)
  case mutLoan =>
    intro α v ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expand]
    exact .mutLoan rfl rfl (ih _ _ hok hw hs)
  case shrLoan =>
    intro α v ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expand]
    exact .shrLoan rfl rfl (ih _ _ hok hw hs)
  case resBorrow =>
    intro α p β f ihp ihf αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expand]
    exact .resBorrow rfl rfl (ihp _ _ hok hw.2.1 hs.1) (ihf _ _ hok hw.2.2 hs.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expand]
    exact .resLoan rfl rfl (ihp _ _ hok hw.2.2.1 hs.1.1) (ihc _ _ hok hw.2.2.2.1 hs.1.2)
      (ihf _ _ hok hw.2.2.2.2 hs.2)
  case box =>
    intro v ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expand]
    exact .box rfl rfl (ih _ _ hok hw hs)
  case adt =>
    intro T βs vs ih αs τs hok hw hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    obtain ⟨⟨U_d, hd, hα, hτ⟩, hw⟩ := hw
    simp only [Value.substDecl, Value.expand]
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
    simp only [Value.substDecl, Value.expand]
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
    simp only [Value.substDecl, Value.expand]
    exact .bot rfl rfl (hok.compat hw)
  case fnPtr =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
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

theorem TypeDecl.fieldTypes_expand_layoutEquivalent
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Value} {n : Nat}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expand gs gb)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length) :
    Value.LayoutEquivalent D ((T_d.fieldTypes n αs τs)[k].expand gs gb)
      ((T_d.fieldTypes n αs (τs.map (Value.expand gs gb)))[k]'(by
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
    Value.substDecl_expand_layoutEquivalent gs gb hok hw.toL hs'

/-- The struct case may replace a renamed instantiated field with the field
    instantiated at renamed arguments; layout annotations need not coincide. -/
theorem TypeDecl.fieldTypes_expand_forgettable
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    {αs : List (Option LftVar)} {τs : List Value} {n : Nat}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expand gs gb)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hw : ((T_d.fieldTypes n αs τs)[k].expand gs gb).WellFormed D Δ)
    (hf : Forgettable D Δ Γ Α inside
      ((T_d.fieldTypes n αs τs)[k].expand gs gb)) :
    Forgettable D Δ Γ Α inside
      ((T_d.fieldTypes n αs (τs.map (Value.expand gs gb)))[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := (hok.decls.1 T T_d hd).2.1 _ hctor k hk'
  have hw' := Value.WellFormedL.substDecl hok.decls _ αs _ hok.len' hok.args'
    hfield.toL hfield.toL.arityOk
  exact (TypeDecl.fieldTypes_expand_layoutEquivalent gs gb hok hd hn k hk).forgettable
    hok.decls hw (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using hw') hf

private theorem Value.expand_openBody (gs : SymbolId) (gb : Bool)
    (βs : List (Option Lifetime)) (τ : Value) :
    (τ.openBody βs).expand gs gb = (τ.expand gs gb).openBody βs :=
  Value.openLft_expand gs gb βs τ 0

/-- Simplification preserves local closure. -/
theorem Value.ClosedIn.expand (gs : SymbolId) (gb : Bool) {A : List Nat} {v : Value}
    (hv : v.ClosedIn A) : (v.expand gs gb).ClosedIn A := by
  suffices key : ∀ (A : List Nat), v.ClosedIn A → (v.expand gs gb).ClosedIn A from key A hv
  apply Value.rec
    (motive_1 := fun v => ∀ (A : List Nat), v.ClosedIn A → (v.expand gs gb).ClosedIn A)
    (motive_2 := fun vs => ∀ (A : List Nat), Values.ClosedIn A vs →
      Values.ClosedIn A (vs.map (Value.expand gs gb)))
    (t := v)
  case lit =>
    intro l A h
    simpa only [Value.expand] using h
  case var =>
    intro a A h
    simpa only [Value.expand] using h
  case symbolic =>
    intro s l A h
    simp only [Value.expand, Value.ClosedIn]
  case tuple =>
    intro vs ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ih _ h
  case mutBorrow =>
    intro α p c ihp ihc A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2⟩
  case shrBorrow =>
    intro α v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case mutLoan =>
    intro α v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case shrLoan =>
    intro α v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case resBorrow =>
    intro α p β f ihp ihf A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, h.2.2.1, ihf _ h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2.1, h.2.2.2.1, ihf _ h.2.2.2.2⟩
  case box =>
    intro v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ih _ h
  case bot =>
    intro v ih A h
    simpa only [Value.expand] using h
  case adt =>
    intro T αs vs ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case cons =>
    intro T n ts vs iht ihv A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ⟨h.1, ihv _ h.2⟩
  case fnPtr =>
    intro n C τs τ ihs ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expand, Value.ClosedIn]
    exact ⟨h.1, ihs _ h.2.1, ih _ h.2.2⟩
  case ifThenElse =>
    intro s a b iha ihb A h
    rw [Value.ClosedIn] at h
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using ihb _ h.2
      | true => simpa only [Value.expand, ↓reduceIte] using iha _ h.1
    · simp only [Value.expand, hs, ↓reduceIte, Value.ClosedIn]
      exact ⟨iha _ h.1, ihb _ h.2⟩
  case nil =>
    intro A h
    exact h
  case cons =>
    intro v vs ih iht A h
    rw [Values.ClosedIn] at h
    rw [List.map_cons, Values.ClosedIn]
    exact ⟨ih _ h.1, iht _ h.2⟩

/-- Simplification does not introduce lifetimes. -/
theorem Value.allLifetimes_expand (gs : SymbolId) (gb : Bool) (τ : Value) :
    ∀ x ∈ (τ.expand gs gb).allLifetimes, x ∈ τ.allLifetimes := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ x ∈ (τ.expand gs gb).allLifetimes,
      x ∈ τ.allLifetimes) → ∀ x ∈ (τs.map (Value.expand gs gb)).foldl
        (fun acc τ => acc ∪ τ.allLifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs ih x hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_allLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact Values.mem_foldl_allLifetimes hτ₀ (ih τ₀ hτ₀ x hxτ)
  induction τ using Value.induct with
  | lit | var | symbolic => intro x hx; simp [Value.expand, Value.allLifetimes] at hx
  | bot v _ => intro x hx; simpa only [Value.expand] using hx
  | tuple τs ih =>
      intro x hx; simp only [Value.expand, Value.allLifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx; simp only [Value.expand, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx; simp only [Value.expand, Value.allLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx; simp only [Value.expand, Value.allLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx; simp only [Value.expand, Value.allLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx; simp only [Value.expand, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx; simp only [Value.expand, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Value.expand, Value.allLifetimes] at hx ⊢
      exact ih x hx
  | adt T αs τs ih =>
      intro x hx; simp only [Value.expand, Value.allLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n ts vs iht ihv =>
      intro x hx; simp only [Value.expand, Value.allLifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist vs ihv x)
  | fnPtr n C τs τ ihs ih =>
      intro x hx; simp only [Value.expand, Value.allLifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s a b iha ihb =>
      intro x hx
      by_cases hs : gs = s
      · subst s
        cases gb with
        | false =>
            simp only [Value.expand, ↓reduceIte, Bool.false_eq_true] at hx
            simp only [Value.allLifetimes, Finset.mem_union]
            exact Or.inr (ihb x hx)
        | true =>
            simp only [Value.expand, ↓reduceIte] at hx
            simp only [Value.allLifetimes, Finset.mem_union]
            exact Or.inl (iha x hx)
      · simp only [Value.expand, hs, ↓reduceIte, Value.allLifetimes, Finset.mem_union] at hx ⊢
        exact hx.imp (iha x) (ihb x)

section ExpandTransport

variable {D : DeclCtx} {gs : SymbolId} {gb : Bool}
  (hD : D.WellFormed)
  (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
    τ.WellFormedL D Δ → Compat D τ (τ.expand gs gb))

include hD hρ

private theorem namespace_wellFormedL {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormedL D Δ) : (τ.expand gs gb).WellFormedL D Δ :=
  (Compat.wellFormedL_iff hD (hρ hw)).mp hw

private theorem namespace_wellFormed {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormed D Δ) : (τ.expand gs gb).WellFormed D Δ :=
  (namespace_wellFormedL hD hρ hw.toL).toWF (Value.ClosedIn.expand gs gb hw.closed)

omit hD in
private theorem namespace_compat {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ)
    (hc : Compat D v w) : Compat D (v.expand gs gb) (w.expand gs gb) :=
  (hρ hv).symm.trans (hc.trans (hρ hw))

private theorem namespace_substWfOk {Δ : TyVarCtx} {T_d : TypeDecl}
    {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormedL D Δ) :
    SubstWfOk D T_d Δ τs (τs.map (Value.expand gs gb)) := by
  refine ⟨hD, hlen, by simpa using hlen, hw, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact namespace_wellFormedL hD hρ (hw v hv)
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hρ (hw v hv)).toShape

private theorem namespace_field_subtypes {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d) (hlc : (Value.adt T αs τs).ClosedIn [])
    (hwr : (Value.adt T αs τs).WellFormedL D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) :
    let v := (T_d.fieldTypes n αs τs)[k].expand gs gb
    let w := (T_d.fieldTypes n αs (τs.map (Value.expand gs gb)))[k]'(by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  have hw : (Value.adt T αs τs).WellFormed D Δ := hwr.toWF hlc
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ (fun v hv => (hargs v hv).toL)
  have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw k hk
  have hw' : (Value.adt T αs (τs.map (Value.expand gs gb))).WellFormedL D Δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := TypeDecl.fieldTypes_wellFormedL hD hd hw' k
    (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
  have hv := namespace_wellFormed hD hρ hfield
  exact (TypeDecl.fieldTypes_expand_layoutEquivalent gs gb hok hd hn k hk).subtypeRec
    hD Δ Γ Α hv.closed hv.toL hfield'


omit hD hρ

/-- Simplification commutes with sanitizing. -/
theorem Value.expand_sanitize (gs : SymbolId) (gb : Bool) (τ : Value) :
    ∀ A, (τ.sanitize A).expand gs gb = (τ.expand gs gb).sanitize A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ A, (τ.sanitize A).expand gs gb = (τ.expand gs gb).sanitize A)
    (motive_2 := fun vs => ∀ A, (vs.map (Value.sanitize A)).map (Value.expand gs gb) =
      (vs.map (Value.expand gs gb)).map (Value.sanitize A))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.sanitize, Value.expand]
  case tuple =>
    intro vs ih A
    simp only [Value.sanitize, Value.expand, ih]
  case mutBorrow =>
    intro α p q ihp ihq A
    simp only [Value.sanitize, Value.expand, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih A
    simp only [Value.sanitize, Value.expand, ih]
  case resBorrow =>
    intro α p β f ihp ihf A
    simp only [Value.sanitize, Value.expand, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf A
    simp only [Value.sanitize, Value.expand, ihp, ihq, ihf]
  case box =>
    intro v ih A
    simp only [Value.sanitize, Value.expand, ih]
  case adt =>
    intro T αs vs ih A
    simp only [Value.sanitize, Value.expand, ih]
  case cons =>
    intro T n vs ws ihv ihw A
    simp only [Value.sanitize, Value.expand, ihw]
  case bot =>
    intro v ih A
    simp only [Value.sanitize, Value.expand]
  case fnPtr =>
    intro n C vs v ihs ih A
    simp only [Value.sanitize, Value.expand, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw A
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simp only [Value.sanitize, Value.expand, ↓reduceIte, Bool.false_eq_true, ihw]
      | true => simp only [Value.sanitize, Value.expand, ↓reduceIte, ihv]
    · simp only [Value.sanitize, Value.expand, hs, ↓reduceIte, ihv, ihw]
  case nil => intro A; rfl
  case cons =>
    intro v vs ih ihs A
    simp only [List.map_cons, ih, ihs]

/-- Proven together: the two judgements are mutually defined. The induction is
    on derivations between locally closed values (`subtypeBlock_closedRec`):
    the bridge between instantiated field types needs local closure. -/
private theorem subtypeBlock_expand (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedL D Δ → Compat D τ (τ.expand gs gb))
    {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v w : Value}, SharedSubtype D Δ Γ v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ →
      SharedSubtype D Δ Γ ((v.sanitize []).expand gs gb) ((w.sanitize []).expand gs gb)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, Subtype D Δ Γ Α v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ →
      Subtype D Δ Γ (Α.image (LftVar.sanitize [])) ((v.sanitize []).expand gs gb)
        ((w.sanitize []).expand gs gb)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ →
      Forgettable D Δ Γ (Α.image (LftVar.sanitize [])) inside
        ((v.sanitize []).expand gs gb)) := by
  have key := subtypeBlock_closedRec (Δ := Δ) hD
      (fun Γ v w => SharedSubtype D Δ Γ (v.expand gs gb) (w.expand gs gb))
      (fun Γ p v w => SharedSubtypeV D Δ Γ p (v.expand gs gb) (w.expand gs gb))
      (fun Γ Α v w => Subtype D Δ Γ Α (v.expand gs gb) (w.expand gs gb))
      (fun Γ p v w => SubtypeV D Δ Γ p (v.expand gs gb) (w.expand gs gb))
      (fun Γ Α inside v => Forgettable D Δ Γ Α inside (v.expand gs gb))
      (fun hΓ h => h.mono hΓ) (fun hΓ h => h.mono hΓ) (fun hΑ h => h.change_alpha hΑ)
      (fun _ _ _ _ _ _ h₀ h₁ => .transRule h₀ h₁) (fun _ _ _ _ _ _ h₀ h₁ => .transRule h₀ h₁)
  dsimp only [SubtypeBlock.Cases] at key
  refine key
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
      simp only [Literal.Val.toType, Value.expand]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.expand]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.expand]
      exact .literalValue rfl rfl
  case sMutBorrow =>
    intro Γ v w α β p p' c c' he₀ he₁ hl _ _ ihp ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .mutBorrow rfl rfl hl (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1)
      (ih hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case sShrBorrow =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .shrBorrow rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case sMutLoan =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case sShrLoan =>
    intro Γ v w α β τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .shrLoan rfl rfl (ih hw hw' hc.2 hc'.2)
  case sResBorrow =>
    intro Γ v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ _ _ ih ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1 hc.2.1 hc'.2.1)
      (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case sResBorrowActivate =>
    intro Γ v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .resBorrowActivate rfl rfl hd
  case sResBorrowRight =>
    intro Γ v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .resBorrowRight rfl rfl
  case sResLoan =>
    intro Γ v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .resLoan rfl rfl hl₀ hl₁
      (namespace_compat hρ hw.2.2.1 hw'.2.2.1 hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case sResLoanActivate =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.expand]
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.1 hw.2.2.2.1 hpc)
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf)
  case sResLoanDeadRight =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.expand]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case sBox =>
    intro Γ v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .box rfl rfl (ih hw hw' hc hc')
  case sTuple =>
    intro Γ v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expand]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case sBot =>
    intro Γ v w τ τ_p he₀ he₁ hcp hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .bot rfl rfl ((hρ hw).symm.trans hcp)
  case sMutLoanDeadLeft =>
    intro Γ v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expand]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case sShrLoanLeft =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expand]
    exact .shrLoanLeft rfl rfl (ih hw hw' hc.2 hc')
  case sMutLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expand]
    exact .mutLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case sShrLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expand]
    exact .shrLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case sAdt =>
    intro Γ v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expand]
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
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expand]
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
    have hargs := (Value.WellFormedL.adt_iff.mp hw').2
    have hvals := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.expand]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw'.toWF hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ ∅).1
      have hshared := hbridge.toSharedRec hD (namespace_wellFormedL hD hρ hfield.toL)
      simpa only [List.getElem_map] using SharedSubtype.transRule hren hshared
  case sAdtStruct =>
    intro Γ v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih
      hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hvals := (Value.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expand]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi))).symm.trans (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ ∅).2
      have hfield' := (hbridge.wellFormedL_iff hD).mpr
        (namespace_wellFormedL hD hρ hfield.toL)
      have hshared := hbridge.toSharedRec hD hfield'
      simpa only [List.getElem_map] using SharedSubtype.transRule hshared hren
  case sSymbolicElim =>
    intro Γ v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
    intro Γ v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .symbolicSubtype rfl rfl ht
  case sIfThenElse =>
    intro Γ v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using
            ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2
      | true => simpa only [Value.expand, ↓reduceIte] using ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1
    · simp only [Value.expand, hs, ↓reduceIte]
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
    intro Γ Γ' v w n C C' τs τs' τ τ' βs he₀ he₁ hlen hfr hΓ' hsat hs h ihs ih hw hw' hc hc'
    subst he₀; subst he₁
    have hβ : (βs.map some).length = n := by rw [List.length_map]; exact hfr.1
    obtain ⟨-, hwf, hw₀⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1).mp hw
    obtain ⟨-, hwf', hw₀'⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1).mp hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    have hex : ∀ (C : List LftVarConstraint) (τs : List Value) (τ : Value),
        Value.fnPtr n C (τs.map (Value.expand gs gb)) (τ.expand gs gb) =
          (Value.fnPtr n C τs τ).expand gs gb := fun _ _ _ => by
      simp only [Value.expand]
    simp only [Value.expand]
    refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen) ?_ hΓ' hsat ?_ ?_
    · rw [hex, hex]
      refine hfr.mono (fun x hx => ?_)
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (Value.allLifetimes_expand gs gb _ x hx))
      · exact Or.inr (Value.allLifetimes_expand gs gb _ x hx)
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, Value.openBody, ← Value.openLft_expand]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Value.LC_openBody hβ (hc'.2.1 _ (List.getElem_mem hk')))
        (Value.LC_openBody hβ (hc.2.1 _ (List.getElem_mem hk)))
    · simp only [Value.openBody, ← Value.openLft_expand]
      exact ih hw₀ hw₀' (Value.LC_openBody hβ hc.2.2) (Value.LC_openBody hβ hc'.2.2)
  case refl =>
    intro Γ Α v w he hw hw' hc hc'
    subst he
    exact .refl rfl
  case literalValue =>
    intro Γ Α v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.expand]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.expand]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.expand]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc₀ ihp ihc hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case shrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ihs hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .shrBorrow rfl rfl hl (ihs hw hw' hc.2 hc'.2)
  case mutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case shrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .shrLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case resBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1) (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case resBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf
      ihp ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case resLoanActivate =>
    intro Γ Α v w α β p c f he₀ he₁ hd hcf hf ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hf' := ih
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    simp only [Value.expand] at hf' ⊢
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf) hf'
  case resLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.expand]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case shrLoanSubsumed =>
    intro Γ Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expand]
    exact .shrLoanSubsumed rfl rfl hmem hl (ih hw hw' hc.2 hc')
  case box =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expand]
    exact .box rfl rfl (ih hw hw' hc hc')
  case tuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expand]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hcb ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .bot rfl rfl (ih hw hc) (hcb.trans (hρ hw))
  case mutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expand]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case shrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expand]
    exact .shrLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case mutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht hf iht ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expand]
    exact .mutLoanRight rfl rfl (iht hw hw' hc hc'.2) (ihf hw hc)
  case mutLoanSame =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expand]
    exact .mutLoanSame rfl rfl (ih hw hw' hc hc'.2)
  case shrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expand]
    exact .shrLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case adt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expand]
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
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expand]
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
    have hargs := (Value.WellFormedL.adt_iff.mp hw').2
    have hvals := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.expand]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw'.toWF hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ Α).1
      simpa only [List.getElem_map] using Subtype.transRule hren hbridge
  case adtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hvals := (Value.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expand]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi))).symm.trans (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ Α).2
      simpa only [List.getElem_map] using Subtype.transRule hbridge hren
  case symbolicElim =>
    intro Γ Α v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using
            ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2
      | true => simpa only [Value.expand, ↓reduceIte] using ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1
    · simp only [Value.expand, hs, ↓reduceIte]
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
    simp only [Value.expand]
    exact .var rfl hf
  case fBox =>
    intro Γ Α inside v τ he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expand]
    exact .box rfl (ih hw hc)
  case fTuple =>
    intro Γ Α inside v vs he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.expand]
    refine .tuple rfl ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hc _ (List.getElem_mem hi))
  case fLit =>
    intro Γ Α inside v l he hw hc
    subst he
    simp only [Value.expand]
    exact .lit rfl
  case fMutBorrow =>
    intro Γ Α inside v β p c he ht hf iht ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expand]
    exact .mutBorrow rfl (iht hw.2.2 hw.2.1 hc.2.2 hc.2.1) (ihf hw.2.2 hc.2.2)
  case fShrBorrow =>
    intro Γ Α inside v β τ he hw hc
    subst he
    simp only [Value.expand]
    exact .shrBorrow rfl
  case fMutLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expand]
    exact .mutLoan rfl (ih hw hc.2) hi
  case fShrLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expand]
    exact .shrLoan rfl (ih hw hc.2) hi
  case fResBorrow =>
    intro Γ Α inside v α β p f he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hf' := ih
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩)
      ⟨hc.2.2.1, hc.2.2.2, hc.2.1⟩
    simp only [Value.expand] at hf' ⊢
    exact .resBorrow rfl hf'
  case fResLoan =>
    intro Γ Α inside v α β p c f he hp hf ihp ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hp' := ihp
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have hf' := ihf
      (Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) ⟨hc.2.2.2.1, hc.2.2.2.2⟩
    simp only [Value.expand] at hp' hf' ⊢
    exact .resLoan rfl hp' hf'
  case fAdt =>
    intro Γ Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.expand]
    refine .adt rfl hd hlenα (by simpa using hlenτ) hl ?_
    intro i hi hcf
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi hcf (hw.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fCons =>
    intro Γ Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.expand]
    refine .cons rfl hd hlenτ hn (by simpa using hlenυ) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fStruct =>
    intro Γ Α inside v T T_d αs ts fs he hd hlenα hlenτ hone hefields hf ih hw hc
    subst he; subst hefields
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hok := namespace_substWfOk hD hρ hlenτ hargs
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expand]
    refine .struct rfl hd hlenα (by simpa using hlenτ) hone rfl ?_
    intro i hi
    have hk : i < (T_d.fieldTypes 0 αs ts).length := by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hi
    have hfieldWf := TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hc) i hk
    have hren := ih i hk hfieldWf.toL hfieldWf.closed
    exact TypeDecl.fieldTypes_expand_forgettable gs gb hok hd hn i hk
      (namespace_wellFormed hD hρ hfieldWf) hren
  case fBot =>
    intro Γ Α inside v τ he hw hc
    subst he
    simp only [Value.expand]
    exact .bot rfl
  case fSymbolic =>
    intro Γ Α inside v s l he hw hc
    subst he
    simp only [Value.expand]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ Α inside v v₀ v₁ s he h₀ h₁ ih₀ ih₁ hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using ih₁ hw.2.2 hc.2
      | true => simpa only [Value.expand, ↓reduceIte] using ih₀ hw.2.1 hc.1
    · simp only [Value.expand, hs, ↓reduceIte]
      exact .ifThenElse rfl (ih₀ hw.2.1 hc.1) (ih₁ hw.2.2 hc.2)
  case fnPtr =>
    intro Γ Γ' Α v w n C C' τs τs' τ τ' βs he₀ he₁ hlen hfr hΓ' hsat hs h ihs ih hw hw' hc hc'
    subst he₀; subst he₁
    have hβ : (βs.map some).length = n := by rw [List.length_map]; exact hfr.1
    obtain ⟨-, hwf, hw₀⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1).mp hw
    obtain ⟨-, hwf', hw₀'⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1).mp hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    have hex : ∀ (C : List LftVarConstraint) (τs : List Value) (τ : Value),
        Value.fnPtr n C (τs.map (Value.expand gs gb)) (τ.expand gs gb) =
          (Value.fnPtr n C τs τ).expand gs gb := fun _ _ _ => by
      simp only [Value.expand]
    simp only [Value.expand]
    refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen) ?_ hΓ' hsat ?_ ?_
    · rw [hex, hex]
      refine hfr.mono (fun x hx => ?_)
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (Value.allLifetimes_expand gs gb _ x hx))
      · exact Or.inr (Value.allLifetimes_expand gs gb _ x hx)
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, Value.openBody, ← Value.openLft_expand]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Value.LC_openBody hβ (hc'.2.1 _ (List.getElem_mem hk')))
        (Value.LC_openBody hβ (hc.2.1 _ (List.getElem_mem hk)))
    · simp only [Value.openBody, ← Value.openLft_expand]
      exact ih hw₀ hw₀' (Value.LC_openBody hβ hc.2.2) (Value.LC_openBody hβ hc'.2.2)
  case fFnPtr =>
    intro Γ Α inside v n C τs τ he hw hc
    subst he
    simp only [Value.expand]
    exact .fnPtr rfl

/-- A value closed outside its layout annotations is a subtype, both ways, of
    the simplification of its sanitized form. -/
private theorem expand_bridge (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedL D Δ → Compat D τ (τ.expand gs gb))
    {Δ : TyVarCtx} (Γ : LftCtx) (Α : LftSet) {v : Value}
    (hw : v.WellFormedL D Δ) (hc : v.LCv []) :
    Subtype D Δ Γ Α (v.expand gs gb) ((v.sanitize []).expand gs gb) ∧
      Subtype D Δ Γ Α ((v.sanitize []).expand gs gb) (v.expand gs gb) := by
  rw [Value.expand_sanitize]
  have hwe := namespace_wellFormedL hD hρ hw
  exact (Value.layoutEquivalent_sanitize hD _ [] (hc.expand gs gb) hwe).subtypeRecV hD Δ Γ Α
    (hc.expand gs gb) hwe ((Value.WellFormedL.sanitize_iff hD _ []).mpr hwe)

theorem SharedSubtype.expand_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedL D Δ → Compat D τ (τ.expand gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormedL D Δ)
    (hcv : v.LCv []) (hcw : w.LCv []) :
    SharedSubtype D Δ Γ (v.expand gs gb) (w.expand gs gb) := by
  have hw' := (h.wellFormedL_iff hD).mp hw
  have hmain := (subtypeBlock_expand hD hρ).1 h hw hw'
  have hbv := expand_bridge hD hρ Γ ∅ hw hcv
  have hbw := expand_bridge hD hρ Γ ∅ hw' hcw
  have hws' := namespace_wellFormedL hD hρ ((Value.WellFormedL.sanitize_iff hD w []).mpr hw')
  exact .transRule (hbv.1.toSharedRec hD (namespace_wellFormedL hD hρ hw))
    (.transRule hmain (hbw.2.toSharedRec hD hws'))

theorem Subtype.expand_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedL D Δ → Compat D τ (τ.expand gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormedL D Δ)
    (hcv : v.LCv []) (hcw : w.LCv []) :
    Subtype D Δ Γ Α (v.expand gs gb) (w.expand gs gb) := by
  have hw' := (h.wellFormedL_iff hD).mp hw
  have hmain := ((subtypeBlock_expand hD hρ).2.1 h hw hw').change_alpha
    (LftSet.image_sanitize_sub Γ Α)
  exact .transRule (expand_bridge hD hρ Γ Α hw hcv).1
    (.transRule hmain (expand_bridge hD hρ Γ Α hw' hcw).2)

theorem Forgettable.expand_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedL D Δ → Compat D τ (τ.expand gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.LCv []) :
    Forgettable D Δ Γ Α inside (v.expand gs gb) := by
  have hmain := ((subtypeBlock_expand hD hρ).2.2 h hw).change_alpha (Α' := Α)
    (fun β hβ => (LftSet.image_sanitize_sub Γ Α β hβ).elim
      (fun h => Or.inr (Or.inr ⟨β, h, LftLe.refl rfl⟩)) (fun h => Or.inr (Or.inl h)))
  exact Forgettable.of_subtypeRecV hD (namespace_wellFormedL hD hρ hw) (hc.expand gs gb)
    (expand_bridge hD hρ Γ Α hw hc).1 hmain

end ExpandTransport

private theorem cons_fields_compat' {D : DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {τs υs υs' : List Value}
    (hw : (Value.cons T n τs υs).WellFormedL D Δ)
    (hlen : υs'.length = υs.length)
    (hc : ∀ j (hj : j < υs'.length), Compat D υs'[j] (υs[j]'(by omega))) :
    Compat D (.cons T n τs υs') (.cons T n τs υs) := by
  obtain ⟨hargs, ⟨T_d, hd, hτ, hn, hf, hfields⟩, hwfields⟩ :=
    Value.WellFormedL.cons_iff.mp hw
  have hold : Compat D (.cons T n τs υs)
      (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
    refine .consAdt rfl rfl hd (by simp) rfl (fun j hj => .refl rfl) hn rfl hf.symm ?_
    intro j hj
    exact (hfields j (by omega) hj).symm
  have hnew : Compat D (.cons T n τs υs')
      (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
    refine .consAdt rfl rfl hd (by simp) rfl (fun j hj => .refl rfl)
      hn rfl (hlen.trans hf.symm) ?_
    intro j hj
    exact .trans (hc j hj) (hfields j (by omega) (by omega)).symm
  exact .trans hnew hold.symm

/-- Simplification only changes symbolic guards: it preserves layout. -/
theorem Value.compat_expandRec {D : DeclCtx} {Δ : TyVarCtx}
    (symbol : SymbolId) (b : Bool) (v : Value) (hw : v.WellFormedL D Δ) :
    Compat D (v.expand symbol b) v := by
  revert hw
  induction v using Value.induct_open with
  | lit | var | symbolic =>
    intros
    simp only [Value.expand]
    exact .refl rfl
  | bot =>
    intros
    simp only [Value.expand]
    exact .refl rfl
  | fnPtr n C τs τ _ _ hop =>
    intro hw
    obtain ⟨βs, hn, hC, hτs, hτ⟩ := Value.WellFormedL.fnPtr_iff.mp hw
    simp only [Value.expand]
    refine .fnPtr rfl rfl hn hn (List.length_map ..) hC hC ?_ ?_
    · intro k hk
      have hk' : k < τs.length := by simpa using hk
      simp only [List.getElem_map, Value.openBody]
      rw [← Value.openLft_expand]
      exact (hop 0 (βs.map some)).1 _ (List.getElem_mem hk') (hτs _ (List.getElem_mem hk'))
    · simp only [Value.openBody]
      rw [← Value.openLft_expand]
      exact (hop 0 (βs.map some)).2 hτ
  | tuple vs ih =>
    intro hw
    simp only [Value.WellFormedL] at hw
    simp only [Value.expand]
    refine .tuple rfl rfl (List.length_map ..) ?_
    intro i hi
    have hi' : i < vs.length := by simpa using hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi') (hw _ (List.getElem_mem hi'))
  | mutBorrow α p c ihp ihc =>
    intro hw
    simp only [Value.WellFormedL] at hw
    simp only [Value.expand]
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  | shrBorrow α v ih =>
    intro hw
    simp only [Value.WellFormedL] at hw
    simp only [Value.expand]
    exact .shrBorrow rfl rfl (ih hw)
  | mutLoan α v ih =>
    intro hw
    simp only [Value.WellFormedL] at hw
    simp only [Value.expand]
    exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan α v ih =>
    intro hw
    simp only [Value.WellFormedL] at hw
    simp only [Value.expand]
    exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  | resBorrow α p β f ihp ihf =>
    intro hw
    simp only [Value.WellFormedL] at hw
    simp only [Value.expand]
    exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hw.2.2) (ihp hw.2.1))).trans
      (Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan α p c β f ihp ihc ihf =>
    intro hw
    simp only [Value.WellFormedL] at hw
    have hp := ihp hw.2.2.1
    have hc := ihc hw.2.2.2.1
    have hf := ihf hw.2.2.2.2
    simp only [Value.expand]
    exact (Compat.resLoan rfl
      (hp.trans (hw.1.trans hc.symm))
      (hc.trans (hw.1.symm.trans (hw.2.1.trans hf.symm))) hc).trans
      (Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) (.refl rfl)).symm
  | box v ih =>
    intro hw
    simp only [Value.WellFormedL] at hw
    simp only [Value.expand]
    exact .box rfl rfl (ih hw)
  | adt T αs vs ih =>
    intro hw
    simp only [Value.WellFormedL] at hw
    simp only [Value.expand]
    refine .adt rfl rfl rfl (List.length_map ..) ?_
    intro i hi
    have hi' : i < vs.length := by simpa using hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi') (hw.2 _ (List.getElem_mem hi'))
  | cons T n ts vs iht ihv =>
    intro hw
    have hwf := Value.WellFormedL.cons_iff.mp hw
    simp only [Value.expand]
    apply cons_fields_compat' hw (List.length_map ..)
    intro i hi
    have hi' : i < vs.length := by simpa using hi
    simpa only [List.getElem_map] using
      ihv _ (List.getElem_mem hi') (hwf.2.2 _ (List.getElem_mem hi'))
  | ifThenElse s left right ihl ihr =>
    intro hw
    simp only [Value.WellFormedL] at hw
    have hl := ihl hw.2.1
    have hr := ihr hw.2.2
    by_cases hs : symbol = s
    · subst s
      cases b with
      | false =>
          simp only [Value.expand, ↓reduceIte, Bool.false_eq_true]
          exact hr.trans (Compat.ifThenElse rfl hw.1 (.refl rfl)).symm
      | true =>
          simp only [Value.expand, ↓reduceIte]
          exact hl.trans (Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm
    · simp only [Value.expand, hs, ↓reduceIte]
      exact .ifThenElse rfl
        (hl.trans (Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm)
        (hr.trans (Compat.ifThenElse rfl hw.1 (.refl rfl)).symm)

/-- Simplification only changes symbolic guards: it preserves layout. -/
theorem Value.compat_expand {D : DeclCtx} {Δ : TyVarCtx}
    (symbol : SymbolId) (b : Bool) (v : Value) (hw : v.WellFormed D Δ) :
    Compat D (v.expand symbol b) v :=
  Value.compat_expandRec symbol b v hw.toL


theorem Compat.expand {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (s : SymbolId) (b : Bool) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (h : Compat D v w) : Compat D (v.expand s b) (w.expand s b) :=
  (Value.compat_expand s b v hv).trans (h.trans (Value.compat_expand s b w hw).symm)


/-- **Simplification preserves shared subtyping** between structurally
    well-formed types closed outside their layout annotations. -/
theorem SharedSubtype.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value} (s : SymbolId) (b : Bool)
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormedL D Δ)
    (hcv : v.LCv []) (hcw : w.LCv []) :
    SharedSubtype D Δ Γ (v.expand s b) (w.expand s b) :=
  h.expand_of_compat hD (fun hw => (Value.compat_expandRec s b _ hw).symm) hw hcv hcw


/-- **Simplification preserves subtyping** between structurally well-formed
    types closed outside their layout annotations. -/
theorem Subtype.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value} (s : SymbolId) (b : Bool)
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormedL D Δ)
    (hcv : v.LCv []) (hcw : w.LCv []) :
    Subtype D Δ Γ Α (v.expand s b) (w.expand s b) :=
  h.expand_of_compat hD (fun hw => (Value.compat_expandRec s b _ hw).symm) hw hcv hcw


/-- **Simplification preserves forgettability** of structurally well-formed
    types closed outside their layout annotations. -/
theorem Forgettable.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (s : SymbolId) (b : Bool)
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.LCv []) :
    Forgettable D Δ Γ Α inside (v.expand s b) :=
  h.expand_of_compat hD (fun hw => (Value.compat_expandRec s b _ hw).symm) hw hc

/-- Field types instantiated at simplified arguments are subtypes, both ways, of
    the simplified field types. -/
theorem TypeDecl.fieldTypes_expand_subtypes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {αs : List (Option LftVar)}
    {τs : List Value} (s : SymbolId) (b : Bool)
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α ((T_d.fieldTypes n αs τs)[k].expand s b)
        ((T_d.fieldTypes n αs (τs.map (Value.expand s b)))[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) ∧
      Subtype D Δ Γ Α ((T_d.fieldTypes n αs (τs.map (Value.expand s b)))[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
        ((T_d.fieldTypes n αs τs)[k].expand s b) :=
  namespace_field_subtypes hD (fun hw => (Value.compat_expandRec s b _ hw).symm)
    hd hw.closed hw.toL hn k hk Γ Α

/-- `TypeDecl.fieldTypes_expand_subtypes` for type arguments that are only
    structurally well formed and closed outside their layout annotations, with
    closed lifetime arguments. -/
theorem TypeDecl.fieldTypes_expand_subtypesRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {αs : List (Option LftVar)}
    {τs : List Value} (s : SymbolId) (b : Bool)
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormedL D Δ)
    (hαs : ∀ α ∈ αs, LftVar.ClosedIn [] α) (hτs : Values.LCv [] τs)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α ((T_d.fieldTypes n αs τs)[k].expand s b)
        ((T_d.fieldTypes n αs (τs.map (Value.expand s b)))[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hρ : ∀ {Δ : TyVarCtx} {τ : Value}, τ.WellFormedL D Δ →
      Compat D τ (τ.expand s b) := fun hw => (Value.compat_expandRec s b _ hw).symm
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs⟩ := Value.WellFormedL.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ hargs
  have hfield := TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hw k hk
  have hw' : (Value.adt T αs (τs.map (Value.expand s b))).WellFormedL D Δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := TypeDecl.fieldTypes_wellFormedL hD hd hw' k
    (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
  have hlc := (TypeDecl.fieldTypes_LCv (n := n) hD hd hαs hτs k hk).expand s b
  exact ((TypeDecl.fieldTypes_expand_layoutEquivalent s b hok hd hn k hk).subtypeRecV
    hD Δ Γ Α hlc (namespace_wellFormedL hD hρ hfield) hfield').1

end BorrowCheck.BC
