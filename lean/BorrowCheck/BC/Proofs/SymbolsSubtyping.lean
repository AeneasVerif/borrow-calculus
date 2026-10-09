module

public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.Transitivity

@[expose] public section

namespace BorrowCheck.BC

/- This proof-only relation changes layout annotations without changing semantic
   symbols, guards, lifetimes, or constructor selections. -/
inductive Value.LayoutEquivalent (D : DeclCtx) : Value → Value → Prop where
  | refl {v w} : v = w → LayoutEquivalent D v w
  | tuple {v w vs ws} :
      v = .tuple vs → w = .tuple ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] ws[i]) →
      LayoutEquivalent D v w
  | mutBorrow {v w α p p' c c'} :
      v = .mutBorrow α p c → w = .mutBorrow α p' c' →
      LayoutEquivalent D p p' → LayoutEquivalent D c c' →
      LayoutEquivalent D v w
  | shrBorrow {v w α a b} :
      v = .shrBorrow α a → w = .shrBorrow α b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | mutLoan {v w α a b} :
      v = .mutLoan α a → w = .mutLoan α b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | shrLoan {v w α a b} :
      v = .shrLoan α a → w = .shrLoan α b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | resBorrow {v w α β p p' f f'} :
      v = .resBorrow α p β f → w = .resBorrow α p' β f' →
      LayoutEquivalent D p p' → LayoutEquivalent D f f' →
      LayoutEquivalent D v w
  | resLoan {v w α β p p' c c' f f'} :
      v = .resLoan α p c β f → w = .resLoan α p' c' β f' →
      LayoutEquivalent D p p' → LayoutEquivalent D c c' →
      LayoutEquivalent D f f' →
      LayoutEquivalent D v w
  | box {v w a b} :
      v = .box a → w = .box b →
      LayoutEquivalent D a b → LayoutEquivalent D v w
  | adt {v w T T_d αs vs ws} :
      v = .adt T αs vs → w = .adt T αs ws →
      D.HasTypeDecl T T_d →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] ws[i]) →
      LayoutEquivalent D v w
  | cons {v w T n ts us vs ws} :
      v = .cons T n ts vs → w = .cons T n us ws →
      (hlenτ : ts.length = us.length) →
      (∀ i (hi : i < ts.length), Compat D ts[i] us[i]) →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), LayoutEquivalent D vs[i] ws[i]) →
      LayoutEquivalent D v w
  | bot {v w a b} :
      v = .bot a → w = .bot b →
      Compat D a b → LayoutEquivalent D v w
  | fnPtr {v w τs τs' τ τ'} :
      v = .fnPtr τs τ → w = .fnPtr τs' τ' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), LayoutEquivalent D τs[i] τs'[i]) →
      LayoutEquivalent D τ τ' → LayoutEquivalent D v w
  | ifThenElse {v w s v₀ v₁ w₀ w₁} :
      v = .ifThenElse s v₀ v₁ → w = .ifThenElse s w₀ w₁ →
      LayoutEquivalent D v₀ w₀ → LayoutEquivalent D v₁ w₁ →
      LayoutEquivalent D v w

theorem Value.LayoutEquivalent.subtype {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet),
      v.WellFormed D Δ → w.WellFormed D Δ →
      Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  induction h with
  | refl he =>
      subst he
      intro Δ Γ Α _ _
      exact ⟨.refl rfl, .refl rfl⟩
  | tuple he₀ he₁ hlen hs ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      constructor
      · refine .tuple rfl rfl hlen ?_
        intro i hi
        exact (ih i hi Δ Γ Α (hw _ (List.getElem_mem hi))
          (hw' _ (List.getElem_mem (by omega)))).1
      · refine .tuple rfl rfl hlen.symm ?_
        intro i hi
        exact (ih i (by omega) Δ Γ Α (hw _ (List.getElem_mem (by omega)))
          (hw' _ (List.getElem_mem hi))).2
  | mutBorrow he₀ he₁ hp hc ihp ihc =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      have hp' := ihp Δ Γ ∅ hw.2.1 hw'.2.1
      exact ⟨.mutBorrow rfl rfl (.refl rfl) hp'.2 (ihc Δ Γ _ hw.2.2 hw'.2.2).1,
        .mutBorrow rfl rfl (.refl rfl) hp'.1 (ihc Δ Γ _ hw.2.2 hw'.2.2).2⟩
  | shrBorrow he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      have hh := ih Δ Γ ∅ hw hw'
      exact ⟨.shrBorrow rfl rfl (.refl rfl) (hh.1.toShared hD hw),
        .shrBorrow rfl rfl (.refl rfl) (hh.2.toShared hD hw')⟩
  | mutLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      exact ⟨.mutLoan rfl rfl (.refl rfl) (ih Δ Γ Α hw hw').1,
        .mutLoan rfl rfl (.refl rfl) (ih Δ Γ Α hw hw').2⟩
  | shrLoan he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      exact ⟨.shrLoan rfl rfl (.refl rfl) (ih Δ Γ _ hw hw').1,
        .shrLoan rfl rfl (.refl rfl) (ih Δ Γ _ hw hw').2⟩
  | resBorrow he₀ he₁ hp hf ihp ihf =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      have hf' := ihf Δ Γ ∅ hw.2.2 hw'.2.2
      exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl)
          (ihp Δ Γ _ hw.2.1 hw'.2.1).1 hf'.2,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl)
          (ihp Δ Γ _ hw.2.1 hw'.2.1).2 hf'.1⟩
  | resLoan he₀ he₁ hp hc hf ihp ihc ihf =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      have hp' := ihp Δ Γ ∅ hw.2.2.1 hw'.2.2.1
      have hf' := ihf Δ Γ Α hw.2.2.2.2 hw'.2.2.2.2
      exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl)
          hp'.2 (ihc Δ Γ _ hw.2.2.2.1 hw'.2.2.2.1).1 hf'.1,
        .resLoan rfl rfl (.refl rfl) (.refl rfl)
          hp'.1 (ihc Δ Γ _ hw.2.2.2.1 hw'.2.2.2.1).2 hf'.2⟩
  | box he₀ he₁ hv ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      exact ⟨.box rfl rfl (ih Δ Γ Α hw hw').1,
        .box rfl rfl (ih Δ Γ Α hw hw').2⟩
  | @adt v w T T_d αs vs ws he₀ he₁ hd hlen hs ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      have hv : ∀ i (hi : i < vs.length), ∀ p,
          SubtypeV D Δ Γ p vs[i] ws[i] := by
        intro i hi p
        have hh := ih i hi Δ Γ ∅ (hw.2 _ (List.getElem_mem hi))
          (hw'.2 _ (List.getElem_mem (by omega)))
        cases p with
        | covariant => exact .covariant hh.1
        | contravariant => exact .contravariant hh.2
        | invariant => exact .invariant hh.1 hh.2
      have hl : ∀ p α, LftComp Γ p α α := by
        intro p α
        cases p with
        | covariant => exact .refl rfl
        | contravariant => exact .refl rfl
        | invariant => exact ⟨.refl rfl, .refl rfl⟩
      constructor
      · exact .adt rfl rfl hd rfl (fun i hi => hl _ _)
          hlen (fun i hi => hv i hi _)
      · apply Subtype.adt rfl rfl hd rfl (fun i hi => hl _ _) hlen.symm
        intro i hi
        have hh := ih i (by omega) Δ Γ ∅ (hw.2 _ (List.getElem_mem (by omega)))
          (hw'.2 _ (List.getElem_mem hi))
        cases T_d.tyVarVariance i with
        | covariant => exact .covariant hh.2
        | contravariant => exact .contravariant hh.1
        | invariant => exact .invariant hh.2 hh.1
  | cons he₀ he₁ hlent ht hlenv hv ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      constructor
      · refine .cons rfl rfl hlent ht
          hlenv ?_
        intro i hi
        exact (ih i hi Δ Γ Α (hw.2.2 _ (List.getElem_mem hi))
          (hw'.2.2 _ (List.getElem_mem (by omega)))).1
      · refine .cons rfl rfl hlent.symm
          (fun i hi => (ht i (by omega)).symm) hlenv.symm ?_
        intro i hi
        exact (ih i (by omega) Δ Γ Α (hw.2.2 _ (List.getElem_mem (by omega)))
          (hw'.2.2 _ (List.getElem_mem hi))).2
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro Δ Γ Α _ _
      exact ⟨.bot rfl rfl (.bot rfl) (.symm (.bot rfl hc)),
        .bot rfl rfl (.bot rfl) (.symm (.bot rfl hc.symm))⟩
  | fnPtr he₀ he₁ hlen hs h ihs ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed.fnPtr_iff] at hw hw'
      have hh := ih Δ Γ ∅ hw.2 hw'.2
      constructor
      · refine .fnPtr rfl rfl hlen (fun i hi => ?_) hh.1
        exact (ihs i hi Δ Γ ∅ (hw.1 _ (List.getElem_mem hi))
          (hw'.1 _ (List.getElem_mem (by omega)))).2
      · refine .fnPtr rfl rfl hlen.symm (fun i hi => ?_) hh.2
        exact (ihs i (by omega) Δ Γ ∅ (hw.1 _ (List.getElem_mem (by omega)))
          (hw'.1 _ (List.getElem_mem hi))).1
  | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro Δ Γ Α hw hw'
      simp only [Value.WellFormed] at hw hw'
      have hh₀ := ih₀ Δ Γ Α hw.2.1 hw'.2.1
      have hh₁ := ih₁ Δ Γ Α hw.2.2 hw'.2.2
      exact ⟨.ifThenElse rfl rfl hh₀.1 hh₁.1,
        .ifThenElse rfl rfl hh₀.2 hh₁.2⟩

theorem Value.LayoutEquivalent.forgettable {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w)
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w :=
  Forgettable.of_subtype hD hw (h.subtype hD Δ Γ Α hv hw).2 hf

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

/-- Namespace substitution commutes with declaration instantiation up to
    compatible layout annotations, not as literal equality. -/
theorem Value.substDecl_substSymbols_layoutEquivalent
    {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (ρ : SymbolId → SymbolId)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)))
    {τ : Value} (hw : τ.WellFormed D T_d.boundTyVarCtx)
    (hs : τ.symbols = ∅) :
    LayoutEquivalent D ((τ.substDecl T_d αs τs).substSymbols ρ)
      (τ.substDecl T_d αs (τs.map (Value.substSymbols ρ))) := by
  revert hw hs
  apply Value.rec
    (motive_1 := fun τ => τ.WellFormed D T_d.boundTyVarCtx →
      τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d αs τs).substSymbols ρ)
        (τ.substDecl T_d αs (τs.map (Value.substSymbols ρ))))
    (motive_2 := fun vs => ∀ v ∈ vs,
      v.WellFormed D T_d.boundTyVarCtx → v.symbols = ∅ →
      LayoutEquivalent D ((v.substDecl T_d αs τs).substSymbols ρ)
        (v.substDecl T_d αs (τs.map (Value.substSymbols ρ))))
    (t := τ)
  case lit =>
    intro l hw hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .refl rfl
  case var =>
    intro a hw hs
    simp only [Value.substDecl, tyArg_substSymbols]
    exact .refl rfl
  case symbolic =>
    intro s l hw hs
    simp [Value.symbols] at hs
  case tuple =>
    intro vs ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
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
    simp only [Value.substDecl, Value.substSymbols]
    exact .mutBorrow rfl rfl (ihp hw.2.1 hs.1) (ihc hw.2.2 hs.2)
  case shrBorrow =>
    intro α v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .shrBorrow rfl rfl (ih hw hs)
  case mutLoan =>
    intro α v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .mutLoan rfl rfl (ih hw hs)
  case shrLoan =>
    intro α v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .shrLoan rfl rfl (ih hw hs)
  case resBorrow =>
    intro α p β f ihp ihf hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .resBorrow rfl rfl (ihp hw.2.1 hs.1) (ihf hw.2.2 hs.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .resLoan rfl rfl (ihp hw.2.2.1 hs.1.1) (ihc hw.2.2.2.1 hs.1.2)
      (ihf hw.2.2.2.2 hs.2)
  case box =>
    intro v ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .box rfl rfl (ih hw hs)
  case adt =>
    intro T βs vs ih hw hs
    simp only [Value.WellFormed] at hw
    simp only [Value.symbols] at hs
    obtain ⟨⟨U_d, hd, hα, hτ⟩, hw⟩ := hw
    simp only [Value.substDecl, Value.substSymbols]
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
    simp only [Value.substDecl, Value.substSymbols]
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
    simp only [Value.substDecl, Value.substSymbols]
    exact .bot rfl rfl (Value.compat_substDecl hok hw hw.arityOk)
  case fnPtr =>
    intro vs v ihs ih hw hs
    simp only [Value.WellFormed.fnPtr_iff] at hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.substSymbols]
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

theorem TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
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
  obtain ⟨hbound, hnonempty, hlfts, hnames, htynames, hmoveLen, hcallLen, hforgetLen, hs⟩ :=
    hconsistent
  have hs' := hs _ hctor _ (List.getElem_mem hk')
  simpa only [TypeDecl.fieldTypes, List.getElem_map] using
    Value.substDecl_substSymbols_layoutEquivalent ρ hok hw hs'

/-- The struct case may replace a renamed instantiated field with the field
    instantiated at renamed arguments; layout annotations need not coincide. -/
theorem TypeDecl.fieldTypes_substSymbols_forgettable
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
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
  have hw' := Value.WellFormed.substDecl hok.decls hok.len' hok.args'
    hfield hfield.arityOk (αs := αs)
  exact (TypeDecl.fieldTypes_substSymbols_layoutEquivalent ρ hok hd hn k hk).forgettable
    hok.decls hw (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using hw') hf

section NamespaceTransport

variable {D : DeclCtx} {ρ : SymbolId → SymbolId}
  (hD : D.WellFormed)
  (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
    τ.WellFormed D Δ → Compat D τ (τ.substSymbols ρ))

include hD hρ

private theorem namespace_wellFormed {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormed D Δ) : (τ.substSymbols ρ).WellFormed D Δ :=
  (Compat.wellFormed_iff hD (hρ hw)).mp hw

omit hD in
private theorem namespace_compat {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (hc : Compat D v w) : Compat D (v.substSymbols ρ) (w.substSymbols ρ) :=
  (hρ hv).symm.trans (hc.trans (hρ hw))

private theorem namespace_substWfOk {Δ : TyVarCtx} {T_d : TypeDecl}
    {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)) := by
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
    let v := (T_d.fieldTypes n αs τs)[k].substSymbols ρ
    let w := (T_d.fieldTypes n αs (τs.map (Value.substSymbols ρ)))[k]'(by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ hargs
  have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw k hk
  have hw' : (Value.adt T αs (τs.map (Value.substSymbols ρ))).WellFormed D Δ :=
    Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := TypeDecl.fieldTypes_wellFormed hD hd hw' k
    (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
  exact (TypeDecl.fieldTypes_substSymbols_layoutEquivalent ρ hok hd hn k hk).subtype
    hD Δ Γ Α (namespace_wellFormed hD hρ hfield) hfield'


omit hD hρ

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_substSymbols (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormed D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtype D Δ Γ (v.substSymbols ρ) (w.substSymbols ρ)) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      Subtype D Δ Γ Α (v.substSymbols ρ) (w.substSymbols ρ)) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtype D Δ Γ (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtypeV D Δ Γ p (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ Α v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      Subtype D Δ Γ Α (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SubtypeV D Δ Γ p (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ Α inside v _ => v.WellFormed D Δ →
      Forgettable D Δ Γ Α inside (v.substSymbols ρ))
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
      SharedSubtype D Δ Γ (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SharedSubtypeV D Δ Γ p (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ Α v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      Subtype D Δ Γ Α (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      SubtypeV D Δ Γ p (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ Α inside v _ => v.WellFormed D Δ →
      Forgettable D Δ Γ Α inside (v.substSymbols ρ))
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
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
  case sMutBorrow =>
    intro Γ v w α β p p' c c' he₀ he₁ hl _ _ ihp ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .mutBorrow rfl rfl hl (ihp hw'.2.1 hw.2.1)
      (ih hw.2.2 hw'.2.2)
  case sShrBorrow =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .shrBorrow rfl rfl hl (ih hw hw')
  case sMutLoan =>
    intro Γ v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .mutLoan rfl rfl hl (ih hw hw')
  case sShrLoan =>
    intro Γ v w α β τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .shrLoan rfl rfl (ih hw hw')
  case sResBorrow =>
    intro Γ v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ _ _ ih ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1)
      (ihf hw'.2.2 hw.2.2)
  case sResBorrowActivate =>
    intro Γ v w α β p f he₀ he₁ hd hw hw'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowActivate rfl rfl hd
  case sResBorrowRight =>
    intro Γ v w α β p f he₀ he₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowRight rfl rfl
  case sResLoan =>
    intro Γ v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf ihc ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .resLoan rfl rfl hl₀ hl₁
      (namespace_compat hρ hw.2.2.1 hw'.2.2.1 hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1) (ihf hw.2.2.2.2 hw'.2.2.2.2)
  case sResLoanActivate =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.1 hw.2.2.2.1 hpc)
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf)
  case sResLoanDeadRight =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.substSymbols]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case sBox =>
    intro Γ v w τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .box rfl rfl (ih hw hw')
  case sTuple =>
    intro Γ v w vs ws he₀ he₁ hlen ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
  case sBot =>
    intro Γ v w τ τ_p he₀ he₁ hc hw hw'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .bot rfl rfl ((hρ hw).symm.trans hc)
  case sMutLoanDeadLeft =>
    intro Γ v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw')
  case sShrLoanLeft =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .shrLoanLeft rfl rfl (ih hw hw')
  case sMutLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.substSymbols]
    exact .mutLoanRight rfl rfl (ih hw hw')
  case sShrLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.substSymbols]
    exact .shrLoanRight rfl rfl (ih hw hw')
  case sAdt =>
    intro Γ v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen htc ht ihc ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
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
    simp only [Value.substSymbols]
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
    simp only [Value.substSymbols]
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
    simp only [Value.substSymbols]
    exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
    intro Γ v w s l l' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .symbolicSubtype rfl rfl ht
  case sIfThenElse =>
    intro Γ v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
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
    simp only [Value.substSymbols]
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
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc ihp ihc hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1) (ihc hw.2.2 hw'.2.2)
  case shrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ihs hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .shrBorrow rfl rfl hl (ihs hw hw')
  case mutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .mutLoan rfl rfl hl (ih hw hw')
  case shrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .shrLoan rfl rfl hl (ih hw hw')
  case resBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1) (ihf hw'.2.2 hw.2.2)
  case resBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc hf
      ihp ihc ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2)
  case resLoanActivate =>
    intro Γ Α v w α β p c f he₀ he₁ hd hc hf ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    have hf' := ih
      (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
    simp only [Value.substSymbols] at hf' ⊢
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hc) hf'
  case resLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.substSymbols]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case shrLoanSubsumed =>
    intro Γ Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .shrLoanSubsumed rfl rfl hmem hl (ih hw hw')
  case box =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    exact .box rfl rfl (ih hw hw')
  case tuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hc ih hw hw'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .bot rfl rfl (ih hw) (hc.trans (hρ hw))
  case mutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw')
  case shrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .shrLoanDeadLeft rfl rfl hd (ih hw hw')
  case mutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht hf iht ihf hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.substSymbols]
    exact .mutLoanRight rfl rfl (iht hw hw') (ihf hw)
  case mutLoanSame =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.substSymbols]
    exact .mutLoanSame rfl rfl (ih hw hw')
  case shrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw'
    simp only [Value.substSymbols]
    exact .shrLoanRight rfl rfl (ih hw hw')
  case adt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
    refine .adt rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
  case cons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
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
    simp only [Value.substSymbols]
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
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw i hk
      have hren := ih i hk hfield (hvals _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hw hn i hk Γ Α).2
      simpa only [List.getElem_map] using Subtype.transRule hbridge hren
  case symbolicElim =>
    intro Γ Α v w s l he₀ he₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed] at hw hw'
    simp only [Value.substSymbols]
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
    simp only [Value.substSymbols]
    exact .var rfl hf
  case fBox =>
    intro Γ Α inside v τ he hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .box rfl (ih hw)
  case fTuple =>
    intro Γ Α inside v vs he hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    refine .tuple rfl ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi))
  case fLit =>
    intro Γ Α inside v l he hw
    subst he
    simp only [Value.substSymbols]
    exact .lit rfl
  case fMutBorrow =>
    intro Γ Α inside v β p c he ht hf iht ihf hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .mutBorrow rfl (iht hw.2.2 hw.2.1) (ihf hw.2.2)
  case fShrBorrow =>
    intro Γ Α inside v β τ he hw
    subst he
    simp only [Value.substSymbols]
    exact .shrBorrow rfl
  case fMutLoan =>
    intro Γ Α inside v β τ he hf hi ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .mutLoan rfl (ih hw) hi
  case fShrLoan =>
    intro Γ Α inside v β τ he hf hi ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .shrLoan rfl (ih hw) hi
  case fResBorrow =>
    intro Γ Α inside v α β p f he hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    have hf' := ih
      (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩)
    simp only [Value.substSymbols] at hf' ⊢
    exact .resBorrow rfl hf'
  case fResLoan =>
    intro Γ Α inside v α β p c f he hp hf ihp ihf hw
    subst he
    simp only [Value.WellFormed] at hw
    have hp' := ihp
      (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
    have hf' := ihf
      (Value.WellFormed.mutLoan_iff.mpr hw.2.2.2.2)
    simp only [Value.substSymbols] at hp' hf' ⊢
    exact .resLoan rfl hp' hf'
  case fAdt =>
    intro Γ Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    refine .adt rfl hd hlenα (by simpa using hlenτ) hl ?_
    intro i hi hc
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi hc (hw.2 _ (List.getElem_mem hi))
  case fCons =>
    intro Γ Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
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
    simp only [Value.substSymbols]
    refine .struct rfl hd hlenα (by simpa using hlenτ) hone rfl ?_
    intro i hi
    have hk : i < (T_d.fieldTypes 0 αs ts).length := by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hi
    have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw i hk
    have hren := ih i hk hfield
    exact TypeDecl.fieldTypes_substSymbols_forgettable ρ hok hd hn i hk
      (namespace_wellFormed hD hρ hfield) hren
  case fBot =>
    intro Γ Α inside v τ he hw
    subst he
    simp only [Value.substSymbols]
    exact .bot rfl
  case fSymbolic =>
    intro Γ Α inside v s l he hw
    subst he
    simp only [Value.substSymbols]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ Α inside v v₀ v₁ s he h₀ h₁ ih₀ ih₁ hw
    subst he
    simp only [Value.WellFormed] at hw
    simp only [Value.substSymbols]
    exact .ifThenElse rfl (ih₀ hw.2.1) (ih₁ hw.2.2)
  case fnPtr =>
    intro Γ Α v w τs τs' τ τ' he₀ he₁ hlen hs h ihs ih hw hw'
    subst he₀; subst he₁
    simp only [Value.WellFormed.fnPtr_iff] at hw hw'
    simp only [Value.substSymbols]
    refine .fnPtr rfl rfl (by simpa using hlen) (fun k hk => ?_) (ih hw.2 hw'.2)
    simp only [List.length_map] at hk
    simp only [List.getElem_map]
    exact ihs k hk (hw'.1 _ (List.getElem_mem (by omega))) (hw.1 _ (List.getElem_mem hk))
  case fFnPtr =>
    intro Γ Α inside v τs τ he hw
    subst he
    simp only [Value.substSymbols]
    exact .fnPtr rfl

theorem SharedSubtype.substSymbols_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormed D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormed D Δ) :
    SharedSubtype D Δ Γ (v.substSymbols ρ) (w.substSymbols ρ) := by
  have hw' := (h.wellFormed_iff hD).mp hw
  exact (subtypeBlock_substSymbols hD hρ).1 h hw hw'

theorem Subtype.substSymbols_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormed D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormed D Δ) :
    Subtype D Δ Γ Α (v.substSymbols ρ) (w.substSymbols ρ) := by
  have hw' := (h.wellFormed_iff hD).mp hw
  exact (subtypeBlock_substSymbols hD hρ).2 h hw hw'

theorem Forgettable.substSymbols_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormed D Δ → Compat D τ (τ.substSymbols ρ))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormed D Δ) :
    Forgettable D Δ Γ Α inside (v.substSymbols ρ) := by
  have outside : ∀ {τ : Value}, τ.WellFormed D Δ →
      Forgettable D Δ Γ Α false τ →
      Forgettable D Δ Γ Α false (τ.substSymbols ρ) := by
    intro τ hwt hft
    have ht : Subtype D Δ Γ Α τ (.bot τ) := .bot rfl rfl hft (.refl rfl)
    have ht' := ht.substSymbols_of_compat hD hρ hwt
    simp only [Value.substSymbols] at ht'
    exact Forgettable.of_subtype hD (namespace_wellFormed hD hρ hwt)
      ht' (.bot rfl)
  cases inside with
  | false => exact outside hw h
  | true =>
    have hwbox : (Value.box v).WellFormed D Δ := Value.WellFormed.box_iff.mpr hw
    have hfbox := outside hwbox (Forgettable.box rfl h)
    simp only [Value.substSymbols] at hfbox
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

end NamespaceTransport

end BorrowCheck.BC
