/-
  BC typing judgements are preserved by conditional expansion
  (`Value.expandSymb`), following the namespace-transport proofs of
  `Proofs/SymbolsSubtyping.lean`.
-/
module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.ExpandSymb

@[expose] public section

namespace BorrowCheck.BC

private theorem symbols_empty_of_mem {vs : List Value}
    (hs : vs.foldl (fun acc v => acc ∪ v.symbols) ∅ = ∅)
    {v : Value} (hv : v ∈ vs) : v.symbols = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hmem
  have h : s ∈ vs.foldl (fun acc v => acc ∪ v.symbols) ∅ := by
    rw [mem_foldl_union]
    exact Or.inr ⟨v, hv, hmem⟩
  simp only [hs, Finset.notMem_empty] at h

private theorem tyArg_expandSymb (T_d : TypeDecl) (τs : List Value)
    (gs : SymbolId) (gb : Bool) (a : String) :
    ((T_d.tyArg τs a).getD (.var a)).expandSymb gs gb =
      (T_d.tyArg (τs.map (Value.expandSymb gs gb)) a).getD (.var a) := by
  unfold TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [Value.expandSymb]
  | some i =>
      simp only [List.getElem?_map]
      cases τs[i]? with
      | none => simp [Value.expandSymb]
      | some v => rfl

/-- Namespace substitution commutes with declaration instantiation up to
    compatible layout annotations, not as literal equality. -/
theorem Value.substDecl_expandSymb_layoutEquivalent
    {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expandSymb gs gb)))
    {τ : Value} (hw : τ.WellFormed D T_d.boundTyVarCtx)
    (hs : τ.symbols = ∅) :
    LayoutEquivalent D ((τ.substDecl T_d αs τs).expandSymb gs gb)
      (τ.substDecl T_d αs (τs.map (Value.expandSymb gs gb))) := by
  revert hw hs
  apply Value.rec
    (motive_1 := fun τ => τ.WellFormed D T_d.boundTyVarCtx →
      τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d αs τs).expandSymb gs gb)
        (τ.substDecl T_d αs (τs.map (Value.expandSymb gs gb))))
    (motive_2 := fun vs => ∀ v ∈ vs,
      v.WellFormed D T_d.boundTyVarCtx → v.symbols = ∅ →
      LayoutEquivalent D ((v.substDecl T_d αs τs).expandSymb gs gb)
        (v.substDecl T_d αs (τs.map (Value.expandSymb gs gb))))
    (t := τ)
  case lit =>
    intro l hw hs
    simp only [Value.substDecl, Value.expandSymb]
    exact .refl rfl
  case var =>
    intro a hw hs
    simp only [Value.substDecl, tyArg_expandSymb]
    exact .refl rfl
  case symbolic =>
    intro s l hw hs
    simp [Value.symbols] at hs
  case tuple =>
    intro vs ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandSymb]
    refine .tuple rfl rfl (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
        (symbols_empty_of_mem hs (List.getElem_mem hi))
  case mutBorrow =>
    intro α p c ihp ihc hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expandSymb]
    exact .mutBorrow rfl rfl (ihp hw.2.1 hs.1) (ihc hw.2.2 hs.2)
  case shrBorrow =>
    intro α v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandSymb]
    exact .shrBorrow rfl rfl (ih hw hs)
  case mutLoan =>
    intro α v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandSymb]
    exact .mutLoan rfl rfl (ih hw hs)
  case shrLoan =>
    intro α v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandSymb]
    exact .shrLoan rfl rfl (ih hw hs)
  case resBorrow =>
    intro α p β f ihp ihf hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expandSymb]
    exact .resBorrow rfl rfl (ihp hw.2.1 hs.1) (ihf hw.2.2 hs.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expandSymb]
    exact .resLoan rfl rfl (ihp hw.2.2.1 hs.1.1) (ihc hw.2.2.2.1 hs.1.2)
      (ihf hw.2.2.2.2 hs.2)
  case box =>
    intro v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandSymb]
    exact .box rfl rfl (ih hw hs)
  case adt =>
    intro T βs vs ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    obtain ⟨⟨U_d, hd, hα, hτ⟩, hw⟩ := hw
    simp only [Value.substDecl, Value.expandSymb]
    refine .adt rfl rfl hd (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
        (symbols_empty_of_mem hs (List.getElem_mem hi))
  case cons =>
    intro T n vs ws ihv ihw hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandSymb]
    refine .cons rfl rfl (by simp) ?_ (by simp) ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have hwi := hw.1 _ (List.getElem_mem hi)
      exact Value.compat_substDecl hok hwi hwi.arityOk
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihw ws[i] (List.getElem_mem hi) (hw.2.2 _ (List.getElem_mem hi))
          (symbols_empty_of_mem hs (List.getElem_mem hi))
  case bot =>
    intro v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl, Value.expandSymb]
    exact .bot rfl rfl (Value.compat_substDecl hok hw hw.arityOk)
  case ifThenElse =>
    intro s v w ihv ihw hw hs
    simp [Value.symbols] at hs
  case nil =>
    intro v hv
    simp at hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw

theorem TypeDecl.fieldTypes_expandSymb_layoutEquivalent
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expandSymb gs gb)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length) :
    Value.LayoutEquivalent D ((T_d.fieldTypes n αs τs)[k].expandSymb gs gb)
      ((T_d.fieldTypes n αs (τs.map (Value.expandSymb gs gb)))[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  obtain ⟨hconsistent, hctors, hvariance, hmove, hforget⟩ := hok.decls.1 T T_d hd
  have hw := hctors _ hctor k hk'
  obtain ⟨hbound, hnonempty, hlfts, hnames, htynames, hmoveLen, hforgetLen, hs⟩ :=
    hconsistent
  have hs' := hs _ hctor _ (List.getElem_mem hk')
  simpa only [TypeDecl.fieldTypes, List.getElem_map] using
    Value.substDecl_expandSymb_layoutEquivalent gs gb hok hw hs'

/-- The struct case may replace a renamed instantiated field with the field
    instantiated at renamed arguments; layout annotations need not coincide. -/
theorem TypeDecl.fieldTypes_expandSymb_forgettable
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expandSymb gs gb)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hw : ((T_d.fieldTypes n αs τs)[k].expandSymb gs gb).WellFormed D Δ)
    (hf : Forgettable D Δ Γ Α inside
      ((T_d.fieldTypes n αs τs)[k].expandSymb gs gb)) :
    Forgettable D Δ Γ Α inside
      ((T_d.fieldTypes n αs (τs.map (Value.expandSymb gs gb)))[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := (hok.decls.1 T T_d hd).2.1 _ hctor k hk'
  have hw' := Value.WellFormed.substDecl hok.decls hok.len' hok.args'
    hfield hfield.arityOk (αs := αs)
  exact (TypeDecl.fieldTypes_expandSymb_layoutEquivalent gs gb hok hd hn k hk).forgettable
    hok.decls hw (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using hw') hf

section ExpandSymbTransport

variable {D : DeclCtx} {gs : SymbolId} {gb : Bool}
  (hD : D.WellFormed)
  (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
    τ.WellFormed D Δ → Compat D τ (τ.expandSymb gs gb))

include hD hρ

private theorem namespace_wellFormed {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormed D Δ) : (τ.expandSymb gs gb).WellFormed D Δ :=
  (Compat.wellFormed_iff hD (hρ hw)).mp hw

omit hD in
private theorem namespace_compat {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (hc : Compat D v w) : Compat D (v.expandSymb gs gb) (w.expandSymb gs gb) :=
  (hρ hv).symm.trans (hc.trans (hρ hw))

private theorem namespace_substWfOk {Δ : TyVarCtx} {T_d : TypeDecl}
    {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    SubstWfOk D T_d Δ τs (τs.map (Value.expandSymb gs gb)) := by
  refine ⟨hD, hlen, by simpa using hlen, hw, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact namespace_wellFormed hD hρ (hw v hv)
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hρ (hw v hv)).toShape

private theorem namespace_field_subtypes {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) :
    let v := (T_d.fieldTypes n αs τs)[k].expandSymb gs gb
    let w := (T_d.fieldTypes n αs (τs.map (Value.expandSymb gs gb)))[k]'(by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ hargs
  have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw k hk
  have hw' : (Value.adt T αs (τs.map (Value.expandSymb gs gb))).WellFormed D Δ :=
    Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := TypeDecl.fieldTypes_wellFormed hD hd hw' k
    (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
  exact (TypeDecl.fieldTypes_expandSymb_layoutEquivalent gs gb hok hd hn k hk).subtype
    hD Δ Γ Α (namespace_wellFormed hD hρ hfield) hfield'

theorem SharedSubtype.expandSymb_of_compat
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormed D Δ) :
    SharedSubtype D Δ Γ (v.expandSymb gs gb) (w.expandSymb gs gb) := by
  have hw' := (h.wellFormed_iff hD).mp hw
  refine SharedSubtype.rec
    (motive_1 := fun Γ v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtype D Δ Γ (v.expandSymb gs gb) (w.expandSymb gs gb))
    (motive_2 := fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtypeV D Δ Γ p (v.expandSymb gs gb) (w.expandSymb gs gb))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant h hw hw'
  case refl =>
    intro Γ v w he hw hw'
    subst he
    exact .refl rfl
  case transRule =>
    intro Γ v u w h₀ h₁ ih₀ ih₁ hw hw'
    have hwu := (h₀.wellFormed_iff hD).mp hw
    exact .transRule (ih₀ hw hwu) (ih₁ hwu hw')
  case literalValue =>
    intro Γ v w lit he₀ he₁ hw hw'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.expandSymb]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.expandSymb]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.expandSymb]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ v w α β p p' c c' he₀ he₁ hl hp hc ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .mutBorrow rfl rfl hl (namespace_compat hρ hw.2.1 hw'.2.1 hp)
      (ih hw.2.2 hw'.2.2)
  case shrBorrow =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .shrBorrow rfl rfl hl (ih hw hw')
  case mutLoan =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .mutLoan rfl rfl hl (ih hw hw')
  case shrLoan =>
    intro Γ v w α β τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .shrLoan rfl rfl (ih hw hw')
  case resBorrow =>
    intro Γ v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1)
      (namespace_compat hρ hw.2.2 hw'.2.2 hf)
  case resBorrowActivate =>
    intro Γ v w α β p f he₀ he₁ hd hw hw'
    subst he₀; subst he₁
    simp only [Value.expandSymb]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowDeadRight =>
    intro Γ v w α β p f he₀ he₁ hd hw hw'
    subst he₀; subst he₁
    simp only [Value.expandSymb]
    exact .resBorrowDeadRight rfl rfl hd
  case resLoan =>
    intro Γ v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf ihc ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .resLoan rfl rfl hl₀ hl₁
      (namespace_compat hρ hw.2.2.1 hw'.2.2.1 hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1) (ihf hw.2.2.2.2 hw'.2.2.2.2)
  case resLoanActivate =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.1 hw.2.2.2.1 hpc)
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf)
  case resLoanDeadRight =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expandSymb]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case box =>
    intro Γ v w τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .box rfl rfl (ih hw hw')
  case tuple =>
    intro Γ v w vs ws he₀ he₁ hlen ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ v w τ τ_p he₀ he₁ hc hw hw'
    subst he₀; subst he₁
    simp only [Value.expandSymb]
    exact .bot rfl rfl ((hρ hw).symm.trans hc)
  case mutBorrowDeadRight =>
    intro Γ v w α p c he hd hc hw hw'
    subst he
    have hc' := namespace_compat hρ hw hw' hc
    simp only [Value.expandSymb] at hc' ⊢
    exact .mutBorrowDeadRight rfl hd hc'
  case shrBorrowDeadRight =>
    intro Γ v w α τ he hd hc hw hw'
    subst he
    have hc' := namespace_compat hρ hw hw' hc
    simp only [Value.expandSymb] at hc' ⊢
    exact .shrBorrowDeadRight rfl hd hc'
  case mutLoanDeadLeft =>
    intro Γ v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw')
  case shrLoanLeft =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .shrLoanLeft rfl rfl (ih hw hw')
  case mutLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expandSymb]
    exact .mutLoanRight rfl rfl (ih hw hw')
  case shrLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expandSymb]
    exact .shrLoanRight rfl rfl (ih hw hw')
  case adt =>
    intro Γ v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    refine .adt rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
  case cons =>
    intro Γ v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))
  case consAdt =>
    intro Γ v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hw hw'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormed.adt_iff.mp hw').2
    have hvals := (Value.WellFormed.cons_iff.mp hw).2.2
    simp only [Value.expandSymb]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw' i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield
      have hbridge := (namespace_field_subtypes hD hρ hd hw' hn i hk Γ ∅).1
      have hshared := hbridge.toShared hD (namespace_wellFormed hD hρ hfield)
      simpa only [List.getElem_map] using SharedSubtype.transRule hren hshared
  case adtStruct =>
    intro Γ v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hw hw'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormed.adt_iff.mp hw).2
    have hvals := (Value.WellFormed.cons_iff.mp hw').2.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expandSymb]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi))).symm.trans (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw i hk
      have hren := ih i hk hfield (hvals _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hw hn i hk Γ ∅).2
      have hfield' := (hbridge.wellFormed_iff hD).mpr
        (namespace_wellFormed hD hρ hfield)
      have hshared := hbridge.toShared hD hfield'
      simpa only [List.getElem_map] using SharedSubtype.transRule hshared hren
  case symbolicElim =>
    intro Γ v w s l he₀ he₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.expandSymb]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intro Γ v w s l l' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.expandSymb]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    intro Γ v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expandSymb, ↓reduceIte, Bool.false_eq_true] using
            ih₁ hw.2.2 hw'.2.2
      | true => simpa only [Value.expandSymb, ↓reduceIte] using ih₀ hw.2.1 hw'.2.1
    · simp only [Value.expandSymb, hs, ↓reduceIte]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1) (ih₁ hw.2.2 hw'.2.2)
  case covariant =>
    intro Γ v w ht ih hw hw'
    exact .covariant (ih hw hw')
  case contravariant =>
    intro Γ v w ht ih hw hw'
    exact .contravariant (ih hw' hw)
  case invariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw'
    exact .invariant (ih₀ hw hw') (ih₁ hw' hw)

omit hD hρ

theorem Subtype.expandSymb_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormed D Δ → Compat D τ (τ.expandSymb gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormed D Δ) :
    Subtype D Δ Γ Α (v.expandSymb gs gb) (w.expandSymb gs gb) := by
  have hw' := (h.wellFormed_iff hD).mp hw
  refine Subtype.rec
    (motive_1 := fun Γ Α v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      Subtype D Δ Γ Α (v.expandSymb gs gb) (w.expandSymb gs gb))
    (motive_2 := fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SubtypeV D Δ Γ p (v.expandSymb gs gb) (w.expandSymb gs gb))
    (motive_3 := fun Γ Α inside v _ => v.WellFormed D Δ →
      Forgettable D Δ Γ Α inside (v.expandSymb gs gb))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight
    ?adt ?cons ?consAdt ?adtStruct ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan ?fShrLoan
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fSymbolic ?fIfThenElse
    h hw hw'
  case refl =>
    intro Γ Α v w he hw hw'
    subst he
    exact .refl rfl
  case transRule =>
    intro Γ Α v u w h₀ h₁ ih₀ ih₁ hw hw'
    have hwu := (h₀.wellFormed_iff hD).mp hw
    exact .transRule (ih₀ hw hwu) (ih₁ hwu hw')
  case literalValue =>
    intro Γ Α v w lit he₀ he₁ hw hw'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.expandSymb]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.expandSymb]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.expandSymb]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc ihp ihc hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1) (ihc hw.2.2 hw'.2.2)
  case shrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .shrBorrow rfl rfl hl (ht.expandSymb_of_compat hD hρ hw)
  case mutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .mutLoan rfl rfl hl (ih hw hw')
  case shrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .shrLoan rfl rfl hl (ih hw hw')
  case resBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1) (ihf hw'.2.2 hw.2.2)
  case resBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw'
    subst he₀; subst he₁
    simp only [Value.expandSymb]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowDeadRight =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw'
    subst he₀; subst he₁
    simp only [Value.expandSymb]
    exact .resBorrowDeadRight rfl rfl hd
  case resLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf
      ihp ihc ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2)
  case resLoanActivate =>
    intro Γ Α v w α β p c f he₀ he₁ hd hc hf ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    have hf' := ih
      (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
    simp only [Value.expandSymb] at hf' ⊢
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hc) hf'
  case resLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expandSymb]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case shrLoanSubsumed =>
    intro Γ Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .shrLoanSubsumed rfl rfl hmem hl (ih hw hw')
  case box =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    exact .box rfl rfl (ih hw hw')
  case tuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hc ih hw hw'
    subst he₀; subst he₁
    simp only [Value.expandSymb]
    exact .bot rfl rfl (ih hw) (hc.trans (hρ hw))
  case mutBorrowDeadRight =>
    intro Γ Α v w α p c he hd hf hpc hc ih hw hw'
    subst he
    have hc' := namespace_compat hρ hw hw' hc
    have hwbc := Value.WellFormed.mutBorrow_iff.mp hw'
    simp only [Value.expandSymb] at hc' ⊢
    exact .mutBorrowDeadRight rfl hd (ih hw)
      (namespace_compat hρ hwbc.2.1 hwbc.2.2 hpc) hc'
  case shrBorrowDeadRight =>
    intro Γ Α v w α τ he hd hf hc ih hw hw'
    subst he
    have hc' := namespace_compat hρ hw hw' hc
    simp only [Value.expandSymb] at hc' ⊢
    exact .shrBorrowDeadRight rfl hd (ih hw) hc'
  case mutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw')
  case shrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .shrLoanDeadLeft rfl rfl hd (ih hw hw')
  case mutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht hf iht ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expandSymb]
    exact .mutLoanRight rfl rfl (iht hw hw') (ihf hw)
  case mutLoanSame =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expandSymb]
    exact .mutLoanSame rfl rfl (ih hw hw')
  case shrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expandSymb]
    exact .shrLoanRight rfl rfl (ih hw hw')
  case adt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    refine .adt rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
  case cons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expandSymb]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi))
        (hw'.2.2 _ (List.getElem_mem (by omega)))
  case consAdt =>
    intro Γ Α v w T T_d n αs ts us vs fs
      he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hw hw'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormed.adt_iff.mp hw').2
    have hvals := (Value.WellFormed.cons_iff.mp hw).2.2
    simp only [Value.expandSymb]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw' i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield
      have hbridge := (namespace_field_subtypes hD hρ hd hw' hn i hk Γ Α).1
      simpa only [List.getElem_map] using Subtype.transRule hren hbridge
  case adtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hw hw'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormed.adt_iff.mp hw).2
    have hvals := (Value.WellFormed.cons_iff.mp hw').2.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expandSymb]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi))).symm.trans (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw i hk
      have hren := ih i hk hfield (hvals _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hw hn i hk Γ Α).2
      simpa only [List.getElem_map] using Subtype.transRule hbridge hren
  case symbolicElim =>
    intro Γ Α v w s l he₀ he₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.expandSymb]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.expandSymb]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expandSymb, ↓reduceIte, Bool.false_eq_true] using
            ih₁ hw.2.2 hw'.2.2
      | true => simpa only [Value.expandSymb, ↓reduceIte] using ih₀ hw.2.1 hw'.2.1
    · simp only [Value.expandSymb, hs, ↓reduceIte]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1) (ih₁ hw.2.2 hw'.2.2)
  case covariant =>
    intro Γ v w ht ih hw hw'
    exact .covariant (ih hw hw')
  case contravariant =>
    intro Γ v w ht ih hw hw'
    exact .contravariant (ih hw' hw)
  case invariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw'
    exact .invariant (ih₀ hw hw') (ih₁ hw' hw)
  case fVar =>
    intro Γ Α inside v name he hf hw
    subst he
    simp only [Value.expandSymb]
    exact .var rfl hf
  case fBox =>
    intro Γ Α inside v τ he hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .box rfl (ih hw)
  case fTuple =>
    intro Γ Α inside v vs he hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    refine .tuple rfl ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi))
  case fLit =>
    intro Γ Α inside v l he hw
    subst he
    simp only [Value.expandSymb]
    exact .lit rfl
  case fMutBorrow =>
    intro Γ Α inside v β p c he ht hf iht ihf hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .mutBorrow rfl (iht hw.2.2 hw.2.1) (ihf hw.2.2)
  case fShrBorrow =>
    intro Γ Α inside v β τ he hw
    subst he
    simp only [Value.expandSymb]
    exact .shrBorrow rfl
  case fMutLoan =>
    intro Γ Α inside v β τ he hf hi ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .mutLoan rfl (ih hw) hi
  case fShrLoan =>
    intro Γ Α inside v β τ he hf hi ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .shrLoan rfl (ih hw) hi
  case fResBorrow =>
    intro Γ Α inside v α β p f he hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    have hf' := ih
      (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩)
    simp only [Value.expandSymb] at hf' ⊢
    exact .resBorrow rfl hf'
  case fResLoan =>
    intro Γ Α inside v α β p c f he hp hf ihp ihf hw
    subst he
    simp only [Value.WellFormed] at hw
    have hp' := ihp
      (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
    have hf' := ihf
      (Value.WellFormed.mutLoan_iff.mpr hw.2.2.2.2)
    simp only [Value.expandSymb] at hp' hf' ⊢
    exact .resLoan rfl hp' hf'
  case fAdt =>
    intro Γ Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    refine .adt rfl hd hlenα (by simpa using hlenτ) hl ?_
    intro i hi hc
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi hc (hw.2 _ (List.getElem_mem hi))
  case fCons =>
    intro Γ Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    refine .cons rfl hd hlenτ hn (by simpa using hlenυ) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi))
  case fStruct =>
    intro Γ Α inside v T T_d αs ts fs he hd hlenα hlenτ hone hefields hf ih hw
    subst he; subst hefields
    have hargs := (Value.WellFormed.adt_iff.mp hw).2
    have hok := namespace_substWfOk hD hρ hlenτ hargs
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expandSymb]
    refine .struct rfl hd hlenα (by simpa using hlenτ) hone rfl ?_
    intro i hi
    have hk : i < (T_d.fieldTypes 0 αs ts).length := by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hi
    have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw i hk
    have hren := ih i hk hfield
    exact TypeDecl.fieldTypes_expandSymb_forgettable gs gb hok hd hn i hk
      (namespace_wellFormed hD hρ hfield) hren
  case fBot =>
    intro Γ Α inside v τ he hw
    subst he
    simp only [Value.expandSymb]
    exact .bot rfl
  case fSymbolic =>
    intro Γ Α inside v s l he hw
    subst he
    simp only [Value.expandSymb]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ Α inside v v₀ v₁ s he h₀ h₁ ih₀ ih₁ hw
    subst he
    simp only [Value.WellFormed] at hw
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false => simpa only [Value.expandSymb, ↓reduceIte, Bool.false_eq_true] using ih₁ hw.2.2
      | true => simpa only [Value.expandSymb, ↓reduceIte] using ih₀ hw.2.1
    · simp only [Value.expandSymb, hs, ↓reduceIte]
      exact .ifThenElse rfl (ih₀ hw.2.1) (ih₁ hw.2.2)

theorem Forgettable.expandSymb_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormed D Δ → Compat D τ (τ.expandSymb gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormed D Δ) :
    Forgettable D Δ Γ Α inside (v.expandSymb gs gb) := by
  have outside : ∀ {τ : Value}, τ.WellFormed D Δ →
      Forgettable D Δ Γ Α false τ →
      Forgettable D Δ Γ Α false (τ.expandSymb gs gb) := by
    intro τ hwt hft
    have ht : Subtype D Δ Γ Α τ (.bot τ) := .bot rfl rfl hft (.refl rfl)
    have ht' := ht.expandSymb_of_compat hD hρ hwt
    simp only [Value.expandSymb] at ht'
    exact Forgettable.of_subtype hD (namespace_wellFormed hD hρ hwt)
      ht' (.bot rfl)
  cases inside with
  | false => exact outside hw h
  | true =>
    have hwbox : (Value.box v).WellFormed D Δ := Value.WellFormed.box_iff.mpr hw
    have hfbox := outside hwbox (Forgettable.box rfl h)
    simp only [Value.expandSymb] at hfbox
    cases hfbox with
    | box he hf =>
      cases Value.box.inj he
      exact hf
    | var he hf => cases he
    | tuple he hf => cases he
    | lit he => cases he
    | mutBorrow he ht hf => cases he
    | shrBorrow he => cases he
    | mutLoan he hf hi => cases he
    | shrLoan he hf hi => cases he
    | resBorrow he hf => cases he
    | resLoan he hp hf => cases he
    | adt he hd hlenα hlenτ hl hf => cases he
    | cons he hd hlenτ hn hlenυ hf => cases he
    | struct he hd hlenα hlenτ hone hfields hf => cases he
    | bot he => cases he
    | symbolic he => cases he
    | ifThenElse he h₀ h₁ => cases he

end ExpandSymbTransport

private theorem cons_fields_compat' {D : DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {τs υs υs' : List Value}
    (hw : (Value.cons T n τs υs).WellFormed D Δ)
    (hlen : υs'.length = υs.length)
    (hc : ∀ j (hj : j < υs'.length), Compat D υs'[j] (υs[j]'(by omega))) :
    Compat D (.cons T n τs υs') (.cons T n τs υs) := by
  obtain ⟨hargs, ⟨T_d, hd, hτ, hn, hf, hfields⟩, hwfields⟩ :=
    Value.WellFormed.cons_iff.mp hw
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

/-- Expansion only changes symbolic guards: it preserves layout. -/
theorem Value.compat_expandSymb {D : DeclCtx} {Δ : TyVarCtx}
    (symbol : SymbolId) (b : Bool) (v : Value) (hw : v.WellFormed D Δ) :
    Compat D (v.expandSymb symbol b) v := by
  revert hw
  apply Value.rec
    (motive_1 := fun v => v.WellFormed D Δ → Compat D (v.expandSymb symbol b) v)
    (motive_2 := fun vs => ∀ i (hi : i < vs.length),
      vs[i].WellFormed D Δ → Compat D (vs[i].expandSymb symbol b) vs[i])
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Value.expandSymb]
    exact .refl rfl
  case tuple =>
    intro vs ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    refine .tuple rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw _ (List.getElem_mem (by simpa using hi)))
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  case shrBorrow =>
    intro α v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .shrBorrow rfl rfl (ih hw)
  case mutLoan =>
    intro α v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  case shrLoan =>
    intro α v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hw.2.2) (ihp hw.2.1))).trans
      (Compat.resBorrow rfl (.refl rfl)).symm
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [Value.WellFormed] at hw
    have hp := ihp hw.2.2.1
    have hc := ihc hw.2.2.2.1
    have hf := ihf hw.2.2.2.2
    simp only [Value.expandSymb]
    exact (Compat.resLoan rfl
      (hp.trans (hw.1.trans hc.symm))
      (hc.trans (hw.1.symm.trans (hw.2.1.trans hf.symm))) hc).trans
      (Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) (.refl rfl)).symm
  case box =>
    intro v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    exact .box rfl rfl (ih hw)
  case adt =>
    intro T αs vs ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expandSymb]
    refine .adt rfl rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw.2 _ (List.getElem_mem (by simpa using hi)))
  case cons =>
    intro T n ts vs iht ihv hw
    have hwf := Value.WellFormed.cons_iff.mp hw
    simp only [Value.expandSymb]
    apply cons_fields_compat' hw (List.length_map ..)
    intro i hi
    simpa only [List.getElem_map] using
      ihv i (by simpa using hi) (hwf.2.2 _ (List.getElem_mem (by simpa using hi)))
  case ifThenElse =>
    intro s left right ihl ihr hw
    simp only [Value.WellFormed] at hw
    have hl := ihl hw.2.1
    have hr := ihr hw.2.2
    by_cases hs : symbol = s
    · subst s
      cases b with
      | false =>
          simp only [Value.expandSymb, ↓reduceIte, Bool.false_eq_true]
          exact hr.trans (Compat.ifThenElse rfl hw.1 (.refl rfl)).symm
      | true =>
          simp only [Value.expandSymb, ↓reduceIte]
          exact hl.trans (Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm
    · simp only [Value.expandSymb, hs, ↓reduceIte]
      exact .ifThenElse rfl
        (hl.trans (Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm)
        (hr.trans (Compat.ifThenElse rfl hw.1 (.refl rfl)).symm)
  case nil =>
    intro i hi
    simp at hi
  case cons =>
    intro v vs ih iht i hi hw
    cases i with
    | zero => exact ih hw
    | succ i => exact iht i (by simpa using hi) hw

theorem Value.WellFormed.expandSymb {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {v : Value} (s : SymbolId) (b : Bool) (hw : v.WellFormed D Δ) :
    (v.expandSymb s b).WellFormed D Δ :=
  ((Value.compat_expandSymb s b v hw).wellFormed_iff hD).mpr hw

theorem Compat.expandSymb {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (s : SymbolId) (b : Bool) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (h : Compat D v w) : Compat D (v.expandSymb s b) (w.expandSymb s b) :=
  (Value.compat_expandSymb s b v hv).trans (h.trans (Value.compat_expandSymb s b w hw).symm)

/-- **Expansion preserves shared subtyping** between well-formed types. -/
theorem SharedSubtype.expandSymb {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value} (s : SymbolId) (b : Bool)
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormed D Δ) :
    SharedSubtype D Δ Γ (v.expandSymb s b) (w.expandSymb s b) :=
  h.expandSymb_of_compat hD (fun hw => (Value.compat_expandSymb s b _ hw).symm) hw

/-- **Expansion preserves subtyping** between well-formed types. -/
theorem Subtype.expandSymb {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value} (s : SymbolId) (b : Bool)
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormed D Δ) :
    Subtype D Δ Γ Α (v.expandSymb s b) (w.expandSymb s b) :=
  h.expandSymb_of_compat hD (fun hw => (Value.compat_expandSymb s b _ hw).symm) hw

/-- **Expansion preserves forgettability** of well-formed types. -/
theorem Forgettable.expandSymb {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (s : SymbolId) (b : Bool)
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormed D Δ) :
    Forgettable D Δ Γ Α inside (v.expandSymb s b) :=
  h.expandSymb_of_compat hD (fun hw => (Value.compat_expandSymb s b _ hw).symm) hw

/-- Field types instantiated at expanded arguments are subtypes, both ways, of
    the expanded field types. -/
theorem TypeDecl.fieldTypes_expandSymb_subtypes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value} (s : SymbolId) (b : Bool)
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α ((T_d.fieldTypes n αs τs)[k].expandSymb s b)
        ((T_d.fieldTypes n αs (τs.map (Value.expandSymb s b)))[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) ∧
      Subtype D Δ Γ Α ((T_d.fieldTypes n αs (τs.map (Value.expandSymb s b)))[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
        ((T_d.fieldTypes n αs τs)[k].expandSymb s b) :=
  namespace_field_subtypes hD (fun hw => (Value.compat_expandSymb s b _ hw).symm)
    hd hw hn k hk Γ Α

end BorrowCheck.BC
