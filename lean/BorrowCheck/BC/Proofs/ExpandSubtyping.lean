/-
  BC typing judgements are preserved by conditional simplification
  (`Value.expand`), following the namespace-transport proofs of
  `Proofs/SymbolsSubtyping.lean`.
-/
module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.Expand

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

/-- Namespace substitution commutes with declaration instantiation up to
    compatible layout annotations, not as literal equality. -/
theorem Value.substDecl_expand_layoutEquivalent
    {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expand gs gb)))
    {τ : Value} (hw : τ.WellFormed D T_d.boundTyVarCtx)
    (hs : τ.symbols = ∅) :
    LayoutEquivalent D ((τ.substDecl T_d αs τs).expand gs gb)
      (τ.substDecl T_d αs (τs.map (Value.expand gs gb))) := by
  revert hw hs
  apply Value.rec
    (motive_1 := fun τ => τ.WellFormed D T_d.boundTyVarCtx →
      τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d αs τs).expand gs gb)
        (τ.substDecl T_d αs (τs.map (Value.expand gs gb))))
    (motive_2 := fun vs => ∀ v ∈ vs,
      v.WellFormed D T_d.boundTyVarCtx → v.symbols = ∅ →
      LayoutEquivalent D ((v.substDecl T_d αs τs).expand gs gb)
        (v.substDecl T_d αs (τs.map (Value.expand gs gb))))
    (t := τ)
  case lit =>
    intro l hw hs
    simp only [Value.substDecl, Value.expand]
    exact .refl rfl
  case var =>
    intro a hw hs
    simp only [Value.substDecl, tyArg_expand]
    exact .refl rfl
  case symbolic =>
    intro s l hw hs
    simp [Value.symbols] at hs
  case tuple =>
    intro vs ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expand]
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
    simp only [Value.substDecl, Value.expand]
    exact .mutBorrow rfl rfl (ihp hw.2.1 hs.1) (ihc hw.2.2 hs.2)
  case shrBorrow =>
    intro α v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expand]
    exact .shrBorrow rfl rfl (ih hw hs)
  case mutLoan =>
    intro α v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expand]
    exact .mutLoan rfl rfl (ih hw hs)
  case shrLoan =>
    intro α v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expand]
    exact .shrLoan rfl rfl (ih hw hs)
  case resBorrow =>
    intro α p β f ihp ihf hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expand]
    exact .resBorrow rfl rfl (ihp hw.2.1 hs.1) (ihf hw.2.2 hs.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expand]
    exact .resLoan rfl rfl (ihp hw.2.2.1 hs.1.1) (ihc hw.2.2.2.1 hs.1.2)
      (ihf hw.2.2.2.2 hs.2)
  case box =>
    intro v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expand]
    exact .box rfl rfl (ih hw hs)
  case adt =>
    intro T βs vs ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    obtain ⟨⟨U_d, hd, hα, hτ⟩, hw⟩ := hw
    simp only [Value.substDecl, Value.expand]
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
    simp only [Value.substDecl, Value.expand]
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
    simp only [Value.substDecl, Value.expand]
    exact .bot rfl rfl (Value.compat_substDecl hok hw hw.arityOk)
  case fnPtr =>
    intro vs v ihs ih hw hs
    simp only [Value.WellFormed.fnPtr_iff] at hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expand]
    refine .fnPtr rfl rfl (by simp) (fun i hi => ?_) (ih hw.2 hs.2)
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ihs vs[i] (List.getElem_mem hi) (hw.1 _ (List.getElem_mem hi))
        (symbols_empty_of_mem hs.1 (List.getElem_mem hi))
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

theorem TypeDecl.fieldTypes_expand_layoutEquivalent
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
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
  obtain ⟨hbound, hnonempty, hlfts, hnames, htynames, hmoveLen, hcallLen, hforgetLen, hs⟩ :=
    hconsistent
  have hs' := hs _ hctor _ (List.getElem_mem hk')
  simpa only [TypeDecl.fieldTypes, List.getElem_map] using
    Value.substDecl_expand_layoutEquivalent gs gb hok hw hs'

/-- The struct case may replace a renamed instantiated field with the field
    instantiated at renamed arguments; layout annotations need not coincide. -/
theorem TypeDecl.fieldTypes_expand_forgettable
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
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
  have hw' := Value.WellFormed.substDecl hok.decls hok.len' hok.args'
    hfield hfield.arityOk (αs := αs)
  exact (TypeDecl.fieldTypes_expand_layoutEquivalent gs gb hok hd hn k hk).forgettable
    hok.decls hw (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using hw') hf

section ExpandTransport

variable {D : DeclCtx} {gs : SymbolId} {gb : Bool}
  (hD : D.WellFormed)
  (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
    τ.WellFormed D Δ → Compat D τ (τ.expand gs gb))

include hD hρ

private theorem namespace_wellFormed {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormed D Δ) : (τ.expand gs gb).WellFormed D Δ :=
  (Compat.wellFormed_iff hD (hρ hw)).mp hw

omit hD in
private theorem namespace_compat {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (hc : Compat D v w) : Compat D (v.expand gs gb) (w.expand gs gb) :=
  (hρ hv).symm.trans (hc.trans (hρ hw))

private theorem namespace_substWfOk {Δ : TyVarCtx} {T_d : TypeDecl}
    {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    SubstWfOk D T_d Δ τs (τs.map (Value.expand gs gb)) := by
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
    let v := (T_d.fieldTypes n αs τs)[k].expand gs gb
    let w := (T_d.fieldTypes n αs (τs.map (Value.expand gs gb)))[k]'(by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ hargs
  have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw k hk
  have hw' : (Value.adt T αs (τs.map (Value.expand gs gb))).WellFormed D Δ :=
    Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := TypeDecl.fieldTypes_wellFormed hD hd hw' k
    (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
  exact (TypeDecl.fieldTypes_expand_layoutEquivalent gs gb hok hd hn k hk).subtype
    hD Δ Γ Α (namespace_wellFormed hD hρ hfield) hfield'


omit hD hρ

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_expand (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormed D Δ → Compat D τ (τ.expand gs gb))
    {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtype D Δ Γ (v.expand gs gb) (w.expand gs gb)) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      Subtype D Δ Γ Α (v.expand gs gb) (w.expand gs gb)) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtype D Δ Γ (v.expand gs gb) (w.expand gs gb))
      (fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtypeV D Δ Γ p (v.expand gs gb) (w.expand gs gb))
      (fun Γ Α v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      Subtype D Δ Γ Α (v.expand gs gb) (w.expand gs gb))
      (fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SubtypeV D Δ Γ p (v.expand gs gb) (w.expand gs gb))
      (fun Γ Α inside v _ => v.WellFormed D Δ →
      Forgettable D Δ Γ Α inside (v.expand gs gb))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun Γ v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtype D Δ Γ (v.expand gs gb) (w.expand gs gb))
      (fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtypeV D Δ Γ p (v.expand gs gb) (w.expand gs gb))
      (fun Γ Α v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      Subtype D Δ Γ Α (v.expand gs gb) (w.expand gs gb))
      (fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SubtypeV D Δ Γ p (v.expand gs gb) (w.expand gs gb))
      (fun Γ Α inside v _ => v.WellFormed D Δ →
      Forgettable D Δ Γ Α inside (v.expand gs gb))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sRefl =>
    intro Γ v w he hw hw'
    subst he
    exact .refl rfl
  case sTransRule =>
    intro Γ v u w h₀ h₁ ih₀ ih₁ hw hw'
    have hwu := (h₀.wellFormed_iff hD).mp hw
    exact .transRule (ih₀ hw hwu) (ih₁ hwu hw')
  case sLiteralValue =>
    intro Γ v w lit he₀ he₁ hw hw'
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
    intro Γ v w α β p p' c c' he₀ he₁ hl _ _ ihp ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .mutBorrow rfl rfl hl (ihp hw'.2.1 hw.2.1)
      (ih hw.2.2 hw'.2.2)
  case sShrBorrow =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .shrBorrow rfl rfl hl (ih hw hw')
  case sMutLoan =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .mutLoan rfl rfl hl (ih hw hw')
  case sShrLoan =>
    intro Γ v w α β τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .shrLoan rfl rfl (ih hw hw')
  case sResBorrow =>
    intro Γ v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ _ _ ih ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1)
      (ihf hw'.2.2 hw.2.2)
  case sResBorrowActivate =>
    intro Γ v w α β p f he₀ he₁ hd hw hw'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .resBorrowActivate rfl rfl hd
  case sResBorrowRight =>
    intro Γ v w α β p f he₀ he₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .resBorrowRight rfl rfl
  case sResLoan =>
    intro Γ v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf ihc ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .resLoan rfl rfl hl₀ hl₁
      (namespace_compat hρ hw.2.2.1 hw'.2.2.1 hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1) (ihf hw.2.2.2.2 hw'.2.2.2.2)
  case sResLoanActivate =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.1 hw.2.2.2.1 hpc)
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf)
  case sResLoanDeadRight =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expand]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case sBox =>
    intro Γ v w τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .box rfl rfl (ih hw hw')
  case sTuple =>
    intro Γ v w vs ws he₀ he₁ hlen ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
  case sBot =>
    intro Γ v w τ τ_p he₀ he₁ hc hw hw'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .bot rfl rfl ((hρ hw).symm.trans hc)
  case sMutLoanDeadLeft =>
    intro Γ v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw')
  case sShrLoanLeft =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .shrLoanLeft rfl rfl (ih hw hw')
  case sMutLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expand]
    exact .mutLoanRight rfl rfl (ih hw hw')
  case sShrLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expand]
    exact .shrLoanRight rfl rfl (ih hw hw')
  case sAdt =>
    intro Γ v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen htc ht ihc ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    refine .adt rfl rfl hd hlenα hl (by simpa using hlen) ?_ ?_
    · intro i hi hc
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihc i hi hc (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
    · intro i hi hc
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ih i hi hc (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
  case sCons =>
    intro Γ v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))
  case sConsAdt =>
    intro Γ v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hw hw'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormed.adt_iff.mp hw').2
    have hvals := (Value.WellFormed.cons_iff.mp hw).2.2
    simp only [Value.expand]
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
  case sAdtStruct =>
    intro Γ v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hw hw'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormed.adt_iff.mp hw).2
    have hvals := (Value.WellFormed.cons_iff.mp hw').2.2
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
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw i hk
      have hren := ih i hk hfield (hvals _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hw hn i hk Γ ∅).2
      have hfield' := (hbridge.wellFormed_iff hD).mpr
        (namespace_wellFormed hD hρ hfield)
      have hshared := hbridge.toShared hD hfield'
      simpa only [List.getElem_map] using SharedSubtype.transRule hshared hren
  case sSymbolicElim =>
    intro Γ v w s l he₀ he₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
    intro Γ v w s l l' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .symbolicSubtype rfl rfl ht
  case sIfThenElse =>
    intro Γ v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using
            ih₁ hw.2.2 hw'.2.2
      | true => simpa only [Value.expand, ↓reduceIte] using ih₀ hw.2.1 hw'.2.1
    · simp only [Value.expand, hs, ↓reduceIte]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1) (ih₁ hw.2.2 hw'.2.2)
  case sCovariant =>
    intro Γ v w ht ih hw hw'
    exact .covariant (ih hw hw')
  case sContravariant =>
    intro Γ v w ht ih hw hw'
    exact .contravariant (ih hw' hw)
  case sInvariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw'
    exact .invariant (ih₀ hw hw') (ih₁ hw' hw)
  case sFnPtr =>
    intro Γ v w τs τs' τ τ' he₀ he₁ hlen hs h ihs ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed.fnPtr_iff] at hw hw'
    simp only [Value.expand]
    refine .fnPtr rfl rfl (by simpa using hlen) (fun k hk => ?_) (ih hw.2 hw'.2)
    simp only [List.length_map] at hk
    simp only [List.getElem_map]
    exact ihs k hk (hw'.1 _ (List.getElem_mem (by omega))) (hw.1 _ (List.getElem_mem hk))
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
      simp only [Literal.Val.toType, Value.expand]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.expand]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.expand]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc ihp ihc hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1) (ihc hw.2.2 hw'.2.2)
  case shrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ihs hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .shrBorrow rfl rfl hl (ihs hw hw')
  case mutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .mutLoan rfl rfl hl (ih hw hw')
  case shrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .shrLoan rfl rfl hl (ih hw hw')
  case resBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1) (ihf hw'.2.2 hw.2.2)
  case resBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf
      ihp ihc ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2)
  case resLoanActivate =>
    intro Γ Α v w α β p c f he₀ he₁ hd hc hf ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    have hf' := ih
      (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
    simp only [Value.expand] at hf' ⊢
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hc) hf'
  case resLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expand]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case shrLoanSubsumed =>
    intro Γ Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .shrLoanSubsumed rfl rfl hmem hl (ih hw hw')
  case box =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    exact .box rfl rfl (ih hw hw')
  case tuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hc ih hw hw'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .bot rfl rfl (ih hw) (hc.trans (hρ hw))
  case mutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw')
  case shrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .shrLoanDeadLeft rfl rfl hd (ih hw hw')
  case mutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht hf iht ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expand]
    exact .mutLoanRight rfl rfl (iht hw hw') (ihf hw)
  case mutLoanSame =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expand]
    exact .mutLoanSame rfl rfl (ih hw hw')
  case shrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.expand]
    exact .shrLoanRight rfl rfl (ih hw hw')
  case adt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
    refine .adt rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
  case cons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.expand]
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
    simp only [Value.expand]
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
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw i hk
      have hren := ih i hk hfield (hvals _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hw hn i hk Γ Α).2
      simpa only [List.getElem_map] using Subtype.transRule hbridge hren
  case symbolicElim =>
    intro Γ Α v w s l he₀ he₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.expand]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using
            ih₁ hw.2.2 hw'.2.2
      | true => simpa only [Value.expand, ↓reduceIte] using ih₀ hw.2.1 hw'.2.1
    · simp only [Value.expand, hs, ↓reduceIte]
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
    simp only [Value.expand]
    exact .var rfl hf
  case fBox =>
    intro Γ Α inside v τ he hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .box rfl (ih hw)
  case fTuple =>
    intro Γ Α inside v vs he hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    refine .tuple rfl ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi))
  case fLit =>
    intro Γ Α inside v l he hw
    subst he
    simp only [Value.expand]
    exact .lit rfl
  case fMutBorrow =>
    intro Γ Α inside v β p c he ht hf iht ihf hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .mutBorrow rfl (iht hw.2.2 hw.2.1) (ihf hw.2.2)
  case fShrBorrow =>
    intro Γ Α inside v β τ he hw
    subst he
    simp only [Value.expand]
    exact .shrBorrow rfl
  case fMutLoan =>
    intro Γ Α inside v β τ he hf hi ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .mutLoan rfl (ih hw) hi
  case fShrLoan =>
    intro Γ Α inside v β τ he hf hi ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .shrLoan rfl (ih hw) hi
  case fResBorrow =>
    intro Γ Α inside v α β p f he hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    have hf' := ih
      (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩)
    simp only [Value.expand] at hf' ⊢
    exact .resBorrow rfl hf'
  case fResLoan =>
    intro Γ Α inside v α β p c f he hp hf ihp ihf hw
    subst he
    simp only [Value.WellFormed] at hw
    have hp' := ihp
      (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
    have hf' := ihf
      (Value.WellFormed.mutLoan_iff.mpr hw.2.2.2.2)
    simp only [Value.expand] at hp' hf' ⊢
    exact .resLoan rfl hp' hf'
  case fAdt =>
    intro Γ Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    refine .adt rfl hd hlenα (by simpa using hlenτ) hl ?_
    intro i hi hc
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi hc (hw.2 _ (List.getElem_mem hi))
  case fCons =>
    intro Γ Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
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
    simp only [Value.expand]
    refine .struct rfl hd hlenα (by simpa using hlenτ) hone rfl ?_
    intro i hi
    have hk : i < (T_d.fieldTypes 0 αs ts).length := by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hi
    have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw i hk
    have hren := ih i hk hfield
    exact TypeDecl.fieldTypes_expand_forgettable gs gb hok hd hn i hk
      (namespace_wellFormed hD hρ hfield) hren
  case fBot =>
    intro Γ Α inside v τ he hw
    subst he
    simp only [Value.expand]
    exact .bot rfl
  case fSymbolic =>
    intro Γ Α inside v s l he hw
    subst he
    simp only [Value.expand]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ Α inside v v₀ v₁ s he h₀ h₁ ih₀ ih₁ hw
    subst he
    simp only [Value.WellFormed] at hw
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false => simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using ih₁ hw.2.2
      | true => simpa only [Value.expand, ↓reduceIte] using ih₀ hw.2.1
    · simp only [Value.expand, hs, ↓reduceIte]
      exact .ifThenElse rfl (ih₀ hw.2.1) (ih₁ hw.2.2)
  case fnPtr =>
    intro Γ Α v w τs τs' τ τ' he₀ he₁ hlen hs h ihs ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed.fnPtr_iff] at hw hw'
    simp only [Value.expand]
    refine .fnPtr rfl rfl (by simpa using hlen) (fun k hk => ?_) (ih hw.2 hw'.2)
    simp only [List.length_map] at hk
    simp only [List.getElem_map]
    exact ihs k hk (hw'.1 _ (List.getElem_mem (by omega))) (hw.1 _ (List.getElem_mem hk))
  case fFnPtr =>
    intro Γ Α inside v τs τ he hw
    subst he
    simp only [Value.expand]
    exact .fnPtr rfl

theorem SharedSubtype.expand_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormed D Δ → Compat D τ (τ.expand gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormed D Δ) :
    SharedSubtype D Δ Γ (v.expand gs gb) (w.expand gs gb) := by
  have hw' := (h.wellFormed_iff hD).mp hw
  exact (subtypeBlock_expand hD hρ).1 h hw hw'

theorem Subtype.expand_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormed D Δ → Compat D τ (τ.expand gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormed D Δ) :
    Subtype D Δ Γ Α (v.expand gs gb) (w.expand gs gb) := by
  have hw' := (h.wellFormed_iff hD).mp hw
  exact (subtypeBlock_expand hD hρ).2 h hw hw'

theorem Forgettable.expand_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormed D Δ → Compat D τ (τ.expand gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormed D Δ) :
    Forgettable D Δ Γ Α inside (v.expand gs gb) := by
  have outside : ∀ {τ : Value}, τ.WellFormed D Δ →
      Forgettable D Δ Γ Α false τ →
      Forgettable D Δ Γ Α false (τ.expand gs gb) := by
    intro τ hwt hft
    have ht : Subtype D Δ Γ Α τ (.bot τ) := .bot rfl rfl hft (.refl rfl)
    have ht' := ht.expand_of_compat hD hρ hwt
    simp only [Value.expand] at ht'
    exact Forgettable.of_subtype hD (namespace_wellFormed hD hρ hwt)
      ht' (.bot rfl)
  cases inside with
  | false => exact outside hw h
  | true =>
    have hwbox : (Value.box v).WellFormed D Δ := Value.WellFormed.box_iff.mpr hw
    have hfbox := outside hwbox (Forgettable.box rfl h)
    simp only [Value.expand] at hfbox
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
    | fnPtr he => cases he
    | symbolic he => cases he
    | ifThenElse he h₀ h₁ => cases he

end ExpandTransport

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

/-- Simplification only changes symbolic guards: it preserves layout. -/
theorem Value.compat_expand {D : DeclCtx} {Δ : TyVarCtx}
    (symbol : SymbolId) (b : Bool) (v : Value) (hw : v.WellFormed D Δ) :
    Compat D (v.expand symbol b) v := by
  revert hw
  apply Value.rec
    (motive_1 := fun v => v.WellFormed D Δ → Compat D (v.expand symbol b) v)
    (motive_2 := fun vs => ∀ i (hi : i < vs.length),
      vs[i].WellFormed D Δ → Compat D (vs[i].expand symbol b) vs[i])
    (t := v)
  case lit | var | bot | symbolic =>
    intros
    simp only [Value.expand]
    exact .refl rfl
  case fnPtr =>
    intro vs v ihs ih hw
    simp only [Value.WellFormed.fnPtr_iff] at hw
    simp only [Value.expand]
    refine .fnPtr rfl rfl (List.length_map ..) (fun i hi => ?_) (ih hw.2)
    simpa only [List.getElem_map] using
      ihs i (by simpa using hi) (hw.1 _ (List.getElem_mem (by simpa using hi)))
  case tuple =>
    intro vs ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    refine .tuple rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw _ (List.getElem_mem (by simpa using hi)))
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  case shrBorrow =>
    intro α v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .shrBorrow rfl rfl (ih hw)
  case mutLoan =>
    intro α v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  case shrLoan =>
    intro α v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hw.2.2) (ihp hw.2.1))).trans
      (Compat.resBorrow rfl (.refl rfl)).symm
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [Value.WellFormed] at hw
    have hp := ihp hw.2.2.1
    have hc := ihc hw.2.2.2.1
    have hf := ihf hw.2.2.2.2
    simp only [Value.expand]
    exact (Compat.resLoan rfl
      (hp.trans (hw.1.trans hc.symm))
      (hc.trans (hw.1.symm.trans (hw.2.1.trans hf.symm))) hc).trans
      (Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) (.refl rfl)).symm
  case box =>
    intro v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    exact .box rfl rfl (ih hw)
  case adt =>
    intro T αs vs ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.expand]
    refine .adt rfl rfl rfl (List.length_map ..) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih i (by simpa using hi) (hw.2 _ (List.getElem_mem (by simpa using hi)))
  case cons =>
    intro T n ts vs iht ihv hw
    have hwf := Value.WellFormed.cons_iff.mp hw
    simp only [Value.expand]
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
          simp only [Value.expand, ↓reduceIte, Bool.false_eq_true]
          exact hr.trans (Compat.ifThenElse rfl hw.1 (.refl rfl)).symm
      | true =>
          simp only [Value.expand, ↓reduceIte]
          exact hl.trans (Compat.ifThenElse rfl (.refl rfl) hw.1.symm).symm
    · simp only [Value.expand, hs, ↓reduceIte]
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

theorem Value.WellFormed.expand {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {v : Value} (s : SymbolId) (b : Bool) (hw : v.WellFormed D Δ) :
    (v.expand s b).WellFormed D Δ :=
  ((Value.compat_expand s b v hw).wellFormed_iff hD).mpr hw

theorem Compat.expand {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (s : SymbolId) (b : Bool) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (h : Compat D v w) : Compat D (v.expand s b) (w.expand s b) :=
  (Value.compat_expand s b v hv).trans (h.trans (Value.compat_expand s b w hw).symm)

/-- **Simplification preserves shared subtyping** between well-formed types. -/
theorem SharedSubtype.expand {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value} (s : SymbolId) (b : Bool)
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormed D Δ) :
    SharedSubtype D Δ Γ (v.expand s b) (w.expand s b) :=
  h.expand_of_compat hD (fun hw => (Value.compat_expand s b _ hw).symm) hw

/-- **Simplification preserves subtyping** between well-formed types. -/
theorem Subtype.expand {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value} (s : SymbolId) (b : Bool)
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormed D Δ) :
    Subtype D Δ Γ Α (v.expand s b) (w.expand s b) :=
  h.expand_of_compat hD (fun hw => (Value.compat_expand s b _ hw).symm) hw

/-- **Simplification preserves forgettability** of well-formed types. -/
theorem Forgettable.expand {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (s : SymbolId) (b : Bool)
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormed D Δ) :
    Forgettable D Δ Γ Α inside (v.expand s b) :=
  h.expand_of_compat hD (fun hw => (Value.compat_expand s b _ hw).symm) hw

/-- Field types instantiated at simplified arguments are subtypes, both ways, of
    the simplified field types. -/
theorem TypeDecl.fieldTypes_expand_subtypes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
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
  namespace_field_subtypes hD (fun hw => (Value.compat_expand s b _ hw).symm)
    hd hw hn k hk Γ Α

end BorrowCheck.BC
