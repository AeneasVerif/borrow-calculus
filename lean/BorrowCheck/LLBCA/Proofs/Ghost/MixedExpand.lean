/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedExpand — the mixed judgements `⊢_G` under conditional
  simplification (`Value.expandFn`, `Eval-Switch-Symbolic`).

  The mixed analogue of BC's `subtypeBlock_expand` (`BC/Proofs/ExpandSubtyping.lean`), by a
  direct induction on the mixed derivation between well-formed closed types (the `Trans`
  intermediate is well formed and closed through `toKill`). Function-pointer leaves are BC's
  judgements in `kill(Γ, G)`, simplified by BC's `expandRec`; forgettability premises are
  BC's, simplified by `Forgettable.expandRec`. The cases are BC's.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedForget
public import BorrowCheck.BC.Proofs.ExpandSubtyping

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SharedSubtypeMixed SharedSubtypeMixedV SubtypeMixed SubtypeMixedV)

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff, Value.WellFormedL.cons_iff] at $hs*)


/-- Layout-equivalent types have the same mixed forgettability (through the BC subtyping of
    layout equivalence and `ForgettableMixed.of_subtype`). -/
theorem _root_.BorrowCheck.BC.Value.LayoutEquivalent.forgettableMixed {D : DeclCtx}
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet}
    {inside : Bool} {v w : Value} (hD : D.WellFormed) (h : Value.LayoutEquivalent D v w)
    (hv : v.WellFormed D Δ.toBC) (hw : w.WellFormedL D Δ.toBC) (hcw : w.Closed)
    (hf : LLBCA.ForgettableMixed D Δ Γ G Α inside v) :
    LLBCA.ForgettableMixed D Δ Γ G Α inside w :=
  LLBCA.ForgettableMixed.of_subtype hD hw hcw
    (LLBCA.SubtypeMixed.of_bc (h.subtypeRecV hD Δ.toBC Γ.toLftCtx Α hv.closed hcw hv.toL hw).2) hf

/-- The mixed `TypeDecl.fieldTypes_expand_forgettable`. -/
theorem _root_.BorrowCheck.BC.TypeDecl.fieldTypes_expand_forgettableMixed
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : LLBCA.TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet} {inside : Bool}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ.toBC τs (τs.map (Value.expandFn gs gb)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hw : ((T_d.fieldTypes n αs τs)[k].expandFn gs gb).WellFormed D Δ.toBC)
    (hf : LLBCA.ForgettableMixed D Δ Γ G Α inside
      ((T_d.fieldTypes n αs τs)[k].expandFn gs gb)) :
    LLBCA.ForgettableMixed D Δ Γ G Α inside
      ((T_d.fieldTypes n αs (τs.map (Value.expandFn gs gb)))[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := (hok.decls.1 T T_d hd).2.1 _ hctor k hk'
  have hw' := Value.WellFormedL.substDecl hok.decls _ αs _ hok.len' hok.args'
    hfield.toL hok.closed' hfield.closed
  exact (TypeDecl.fieldTypes_expand_layoutEquivalent gs gb hok hd hn k hk).forgettableMixed
    hok.decls hw (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using hw')
    (TypeDecl.fieldTypes_getElem_closed hok.decls hd hok.closedArgs' k _) hf

section ExpandTransport

variable {D : DeclCtx} {gs : SymbolId} {gb : Bool}
  (hD : D.WellFormed)
  (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
    τ.WellFormedL D Δ → τ.LCv [] → Compat D τ (τ.expandFn gs gb))

include hD hρ

private theorem namespace_wellFormedL {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed) : (τ.expandFn gs gb).WellFormedL D Δ :=
  (Compat.wellFormedL_iff hD (hρ hw (Value.ClosedIn.toLCv hc)) hc).mp hw

private theorem namespace_wellFormed {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormed D Δ) : (τ.expandFn gs gb).WellFormed D Δ :=
  (namespace_wellFormedL hD hρ hw.toL hw.closed).toWF
    (Value.ClosedIn.expandFn gs gb hw.closed)

omit hD in
private theorem namespace_compat {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) (hlv : v.LCv []) (hlw : w.LCv [])
    (hc : Compat D v w) : Compat D (v.expandFn gs gb) (w.expandFn gs gb) :=
  (hρ hv hlv).symm.trans (hc.trans (hρ hw hlw))

private theorem namespace_substWfOk {Δ : TyVarCtx} {T_d : TypeDecl}
    {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormedL D Δ) (hc : ∀ τ ∈ τs, τ.Closed) :
    SubstWfOk D T_d Δ τs (τs.map (Value.expandFn gs gb)) := by
  refine ⟨hD, hlen, by simpa using hlen, hw, ?_, ?_, hc, ?_⟩
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact namespace_wellFormedL hD hρ (hw v hv) (hc v hv)
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hρ (hw v hv) (Value.ClosedIn.toLCv (hc v hv))).toShape
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact Value.ClosedIn.expandFn gs gb (hc v hv)

private theorem namespace_field_subtypes {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d) (hlc : (Value.adt T (αs.map LftVar.ofOpt) τs).ClosedIn [])
    (hwr : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) :
    let v := (T_d.fieldTypes n αs τs)[k].expandFn gs gb
    let w := (T_d.fieldTypes n αs (τs.map (Value.expandFn gs gb)))[k]'(by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
    Subtype D Δ Γ Α v w ∧ Subtype D Δ Γ Α w v := by
  have hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ := hwr.toWF hlc
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ (fun v hv => (hargs v hv).toL)
    (fun v hv => (hargs v hv).closed)
  have hfield := TypeDecl.fieldTypes_wellFormed hD hd hw k hk
  have hw' : (Value.adt T (αs.map LftVar.ofOpt) (τs.map (Value.expandFn gs gb))).WellFormedL D Δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := TypeDecl.fieldTypes_wellFormedL hD hd hw' k
    (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
  have hv := namespace_wellFormed hD hρ hfield
  exact (TypeDecl.fieldTypes_expand_layoutEquivalent gs gb hok hd hn k hk).subtypeRec
    hD Δ Γ Α hv.closed (TypeDecl.fieldTypes_getElem_closed hD hd hok.closedArgs' k _) hv.toL
    hfield'




private theorem sharedMixed_expand {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {v w : Value} (h : SharedSubtypeMixed D Δ Γ G v w) :
    v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] →
    SharedSubtypeMixed D Δ Γ G (v.expandFn gs gb) (w.expandFn gs gb) := by
  refine @SharedSubtypeMixed.rec D Δ
    (motive_1 := fun Γ G v w _ => v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] → SharedSubtypeMixed D Δ Γ G (v.expandFn gs gb) (w.expandFn gs gb))
    (motive_2 := fun Γ G p v w _ => v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC →
      v.ClosedIn [] → w.ClosedIn [] →
      SharedSubtypeMixedV D Δ Γ G p (v.expandFn gs gb) (w.expandFn gs gb))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?bot
    ?mutLoanDeadLeft ?shrLoanLeft ?mutLoanRight ?shrLoanRight ?tuple ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant ?contravariant
    ?invariant _ _ _ _ h
  case transRule =>
    intro Γ G u v w h₀ h₁ ih₀ ih₁ hu hw hcu hcw
    have hcv := (h₀.closed_iff hD).mp hcu
    have hv := (h₀.wellFormedL_iff hD hcu).mp hu
    exact .transRule (ih₀ hu hv hcu hcv) (ih₁ hv hw hcv hcw)
  case fnPtr =>
    intro Γ G v w n C C' τs τs' τ τ' he₀ he₁ hfn hw hw' hc hc'
    subst he₀ he₁
    have hK := hfn.expandRec hD gs gb hw hc
    simp only [Value.expandFn] at hK ⊢
    exact .fnPtr rfl rfl hK
  case refl =>
    intro Γ G v w he hw hw' hc hc'
    subst he
    exact .refl rfl
  case literalValue =>
    intro Γ G v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ G v w α β p p' c c' he₀ he₁ hl _ _ ihp ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutBorrow rfl rfl hl (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1)
      (ih hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case shrBorrow =>
    intro Γ G v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrBorrow rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case mutLoan =>
    intro Γ G v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case shrLoan =>
    intro Γ G v w α β τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrLoan rfl rfl (ih hw hw' hc.2 hc'.2)
  case resBorrow =>
    intro Γ G v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ _ _ ih ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1 hc.2.1 hc'.2.1)
      (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case resBorrowActivate =>
    intro Γ G v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowRight =>
    intro Γ G v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intro Γ G v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resLoan rfl rfl hl₀ hl₁
      (namespace_compat hρ hw.2.2.1 hw'.2.2.1 (Value.ClosedIn.toLCv hc.2.1)
        (Value.ClosedIn.toLCv hc'.2.1) hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case resLoanActivate =>
    intro Γ G v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.1 hw.2.2.2.1 (Value.ClosedIn.toLCv hc.2.1)
        (Value.ClosedIn.toLCv hc.2.2.1) hpc)
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 (Value.ClosedIn.toLCv hc.2.2.1)
        (Value.ClosedIn.toLCv hc.2.2.2.2) hcf)
  case resLoanDeadRight =>
    intro Γ G v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 (Value.ClosedIn.toLCv hc'.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.1) hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 (Value.ClosedIn.toLCv hc'.2.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.2.2) hcf)
  case box =>
    intro Γ G v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .box rfl rfl (ih hw hw' hc hc')
  case tuple =>
    intro Γ G v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ G v w τ τ_p he₀ he₁ hcp hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .bot rfl rfl ((hρ hw (Value.ClosedIn.toLCv hc)).symm.trans hcp)
  case mutLoanDeadLeft =>
    intro Γ G v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case shrLoanLeft =>
    intro Γ G v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoanLeft rfl rfl (ih hw hw' hc.2 hc')
  case mutLoanRight =>
    intro Γ G v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .mutLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case shrLoanRight =>
    intro Γ G v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .shrLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case adt =>
    intro Γ G v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hlen hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .adt rfl rfl hd hlenα (by simpa using hlen) hl ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case cons =>
    intro Γ G v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case consAdt =>
    intro Γ G v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih
      hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw').2
    have hargsc : ∀ x ∈ us, x.LCv [] := by
      have h := hc'
      simp only [Value.ClosedIn, Values.LC_iff] at h
      exact fun x hx => Value.ClosedIn.toLCv (h.2 x hx)
    have hvals := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.expandFn]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega)))
        (hargsc _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw'.toWF hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ ∅).1
      have hshared := hbridge.toSharedRec hD (namespace_wellFormedL hD hρ hfield.toL hfield.closed)
      simpa only [List.getElem_map] using SharedSubtypeMixed.transRule hren (LLBCA.SharedSubtypeMixed.of_bc hshared)
  case adtStruct =>
    intro Γ G v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih
      hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hargsc : ∀ x ∈ ts, x.LCv [] := by
      have h := hc
      simp only [Value.ClosedIn, Values.LC_iff] at h
      exact fun x hx => Value.ClosedIn.toLCv (h.2 x hx)
    have hvals := (Value.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expandFn]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (hargsc _ (List.getElem_mem hi))).symm.trans
        (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ ∅).2
      have hfield' := (hbridge.wellFormedL_iff hD).mpr
        (namespace_wellFormedL hD hρ hfield.toL hfield.closed)
      have hshared := hbridge.toSharedRec hD hfield'
      simpa only [List.getElem_map] using SharedSubtypeMixed.transRule (LLBCA.SharedSubtypeMixed.of_bc hshared) hren
  case symbolicElim =>
    intro Γ G v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intro Γ G v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    intro Γ G v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] using
            ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2
      | true => simpa only [Value.expandFn, ↓reduceIte] using ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1
    · simp only [Value.expandFn, hs, ↓reduceIte]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1) (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2)
  case covariant =>
    intro Γ G v w ht ih hw hw' hc hc'
    exact .covariant (ih hw hw' hc hc')
  case contravariant =>
    intro Γ G v w ht ih hw hw' hc hc'
    exact .contravariant (ih hw' hw hc' hc)
  case invariant =>
    intro Γ G v w h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    exact .invariant (ih₀ hw hw' hc hc') (ih₁ hw' hw hc' hc)

private theorem expandBlock {Δ : LLBCA.TyVarCtx} :
    (∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet} {v w : Value},
      SubtypeMixed D Δ Γ G Α v w →
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] → SubtypeMixed D Δ Γ G Α (v.expandFn gs gb) (w.expandFn gs gb)) ∧
    (∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet} {inside : Bool} {v : Value},
      LLBCA.ForgettableMixed D Δ Γ G Α inside v →
      v.WellFormedL D Δ.toBC → v.ClosedIn [] → LLBCA.ForgettableMixed D Δ Γ G Α inside (v.expandFn gs gb)) := by
  refine ⟨@SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G Α v w _ =>
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] → SubtypeMixed D Δ Γ G Α (v.expandFn gs gb) (w.expandFn gs gb))
    (motive_2 := fun Γ G p v w _ =>
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] → SubtypeMixedV D Δ Γ G p (v.expandFn gs gb) (w.expandFn gs gb))
    (motive_3 := fun Γ G Α inside v _ =>
      v.WellFormedL D Δ.toBC → v.ClosedIn [] → LLBCA.ForgettableMixed D Δ Γ G Α inside (v.expandFn gs gb))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse,
    @LLBCA.ForgettableMixed.rec D Δ
    (motive_1 := fun Γ G Α v w _ =>
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] → SubtypeMixed D Δ Γ G Α (v.expandFn gs gb) (w.expandFn gs gb))
    (motive_2 := fun Γ G p v w _ =>
      v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] → SubtypeMixedV D Δ Γ G p (v.expandFn gs gb) (w.expandFn gs gb))
    (motive_3 := fun Γ G Α inside v _ =>
      v.WellFormedL D Δ.toBC → v.ClosedIn [] → LLBCA.ForgettableMixed D Δ Γ G Α inside (v.expandFn gs gb))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow ?resBorrowActivate
    ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan ?shrLoanSubsumed ?box
    ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt
    ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan
    ?fShrLoan ?fMutBorrow ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse⟩
  case transRule =>
    intro Γ G Α u v w h₀ h₁ ih₀ ih₁ hu hw hcu hcw
    have hcv := (h₀.closed_iff hD).mp hcu
    have hv := (h₀.wellFormedL_iff hD hcu).mp hu
    exact .transRule (ih₀ hu hv hcu hcv) (ih₁ hv hw hcv hcw)
  case fnPtr =>
    intro Γ G Α v w n C C' τs τs' τ τ' he₀ he₁ hfn hw hw' hc hc'
    subst he₀ he₁
    have hK := hfn.expandRec hD gs gb hw hc
    simp only [Value.expandFn] at hK ⊢
    exact .fnPtr rfl rfl hK
  case refl =>
    intro Γ G Α v w he hw hw' hc hc'
    subst he
    exact .refl rfl
  case literalValue =>
    intro Γ G Α v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ G Α v w α β p p' c c' he₀ he₁ hl hp hc₀ ihp ihc hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case shrBorrow =>
    intro Γ G Α v w α β τ τ' he₀ he₁ hl ht hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrBorrow rfl rfl hl (sharedMixed_expand hD hρ ht hw hw' hc.2 hc'.2)
  case mutLoan =>
    intro Γ G Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case shrLoan =>
    intro Γ G Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case resBorrow =>
    intro Γ G Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1) (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case resBorrowActivate =>
    intro Γ G Α v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowRight =>
    intro Γ G Α v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intro Γ G Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf
      ihp ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case resLoanActivate =>
    intro Γ G Α v w α β p c f he₀ he₁ hd hcf _ ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hf' := ihf
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    simp only [Value.expandFn] at hf' ⊢
    exact .resLoanActivate rfl rfl hd
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 (Value.ClosedIn.toLCv hc.2.2.1)
        (Value.ClosedIn.toLCv hc.2.2.2.2) hcf) hf'
  case resLoanDeadRight =>
    intro Γ G Α v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .resLoanDeadRight rfl rfl hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 (Value.ClosedIn.toLCv hc'.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.1) hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 (Value.ClosedIn.toLCv hc'.2.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.2.2) hcf)
  case shrLoanSubsumed =>
    intro Γ G Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoanSubsumed rfl rfl hmem hl (ih hw hw' hc.2 hc')
  case box =>
    intro Γ G Α v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .box rfl rfl (ih hw hw' hc hc')
  case tuple =>
    intro Γ G Α v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ G Α v w τ τ_b he₀ he₁ _ hcb ihf hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .bot rfl rfl (ihf hw hc)
      (hcb.trans (hρ hw (Value.ClosedIn.toLCv hc)))
  case mutLoanDeadLeft =>
    intro Γ G Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case shrLoanDeadLeft =>
    intro Γ G Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoanDeadLeft rfl rfl hd (ih hw hw' hc.2 hc')
  case mutLoanRight =>
    intro Γ G Α v w α τ τ' he₀ he₁ ht _ iht ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .mutLoanRight rfl rfl (iht hw hw' hc hc'.2) (ihf hw hc)
  case mutLoanSame =>
    intro Γ G Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .mutLoanSame rfl rfl (ih hw hw' hc hc'.2)
  case shrLoanRight =>
    intro Γ G Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .shrLoanRight rfl rfl (ih hw hw' hc hc'.2)
  case adt =>
    intro Γ G Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hlen hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .adt rfl rfl hd hlenα (by simpa using hlen) hl ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case cons =>
    intro Γ G Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi))
        (hw'.2.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case consAdt =>
    intro Γ G Α v w T T_d n αs ts us vs fs
      he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw').2
    have hargsc : ∀ x ∈ us, x.LCv [] := by
      have h := hc'
      simp only [Value.ClosedIn, Values.LC_iff] at h
      exact fun x hx => Value.ClosedIn.toLCv (h.2 x hx)
    have hvals := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.expandFn]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega)))
        (hargsc _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw'.toWF hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ Α).1
      simpa only [List.getElem_map] using SubtypeMixed.transRule hren (LLBCA.SubtypeMixed.of_bc hbridge)
  case adtStruct =>
    intro Γ G Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hargsc : ∀ x ∈ ts, x.LCv [] := by
      have h := hc
      simp only [Value.ClosedIn, Values.LC_iff] at h
      exact fun x hx => Value.ClosedIn.toLCv (h.2 x hx)
    have hvals := (Value.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expandFn]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (hargsc _ (List.getElem_mem hi))).symm.trans
        (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ Α).2
      simpa only [List.getElem_map] using SubtypeMixed.transRule (LLBCA.SubtypeMixed.of_bc hbridge) hren
  case symbolicElim =>
    intro Γ G Α v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intro Γ G Α v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    intro Γ G Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] using
            ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2
      | true => simpa only [Value.expandFn, ↓reduceIte] using ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1
    · simp only [Value.expandFn, hs, ↓reduceIte]
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1) (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2)
  case covariant =>
    intro Γ G v w ht ih hw hw' hc hc'
    exact .covariant (ih hw hw' hc hc')
  case contravariant =>
    intro Γ G v w ht ih hw hw' hc hc'
    exact .contravariant (ih hw' hw hc' hc)
  case invariant =>
    intro Γ G v w h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    exact .invariant (ih₀ hw hw' hc hc') (ih₁ hw' hw hc' hc)
  case fVar =>
    intro Γ G Α inside v name he hf hw hc
    subst he
    simp only [Value.expandFn]
    exact .var rfl hf
  case fBox =>
    intro Γ G Α inside v τ he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .box rfl (ih hw hc)
  case fTuple =>
    intro Γ G Α inside v vs he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.expandFn]
    refine .tuple rfl ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hc _ (List.getElem_mem hi))
  case fLit =>
    intro Γ G Α inside v l he hw hc
    subst he
    simp only [Value.expandFn]
    exact .lit rfl
  case fMutBorrow =>
    intro Γ G Α inside v β p c he ht hf iht ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutBorrow rfl (iht hw.2.2 hw.2.1 hc.2.2 hc.2.1) (ihf hw.2.2 hc.2.2)
  case fShrBorrow =>
    intro Γ G Α inside v β τ he hw hc
    subst he
    simp only [Value.expandFn]
    exact .shrBorrow rfl
  case fMutLoan =>
    intro Γ G Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutLoan rfl (ih hw hc.2) hi
  case fShrLoan =>
    intro Γ G Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoan rfl (ih hw hc.2) hi
  case fResBorrow =>
    intro Γ G Α inside v α β p f he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hf' := ih
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩)
      ⟨hc.2.2.1, hc.2.2.2, hc.2.1⟩
    simp only [Value.expandFn] at hf' ⊢
    exact .resBorrow rfl hf'
  case fResLoan =>
    intro Γ G Α inside v α β p c f he hp hf ihp ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hp' := ihp
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have hf' := ihf
      (Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) ⟨hc.2.2.2.1, hc.2.2.2.2⟩
    simp only [Value.expandFn] at hp' hf' ⊢
    exact .resLoan rfl hp' hf'
  case fAdt =>
    intro Γ G Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.expandFn]
    refine .adt rfl hd hlenα (by simpa using hlenτ) hl ?_
    intro i hi hcf
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi hcf (hw.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fCons =>
    intro Γ G Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.expandFn]
    refine .cons rfl hd hlenτ hn (by simpa using hlenυ) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fStruct =>
    intro Γ G Α inside v T T_d αs ts fs he hd hlenα hlenτ hone hefields hf ih hw hc
    subst he; subst hefields
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hargsc : ∀ x ∈ ts, x.Closed := by
      have h := hc
      simp only [Value.ClosedIn, Values.LC_iff] at h
      exact h.2
    have hok := namespace_substWfOk hD hρ hlenτ hargs hargsc
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expandFn]
    refine .struct rfl hd hlenα (by simpa using hlenτ) hone rfl ?_
    intro i hi
    have hk : i < (T_d.fieldTypes 0 αs ts).length := by
      simpa only [TypeDecl.fieldTypes, List.length_map] using hi
    have hfieldWf := TypeDecl.fieldTypes_wellFormed hD hd (hw.toWF hc) i hk
    have hren := ih i hk hfieldWf.toL hfieldWf.closed
    exact TypeDecl.fieldTypes_expand_forgettableMixed gs gb hok hd hn i hk
      (namespace_wellFormed hD hρ hfieldWf) hren
  case fBot =>
    intro Γ G Α inside v τ he hw hc
    subst he
    simp only [Value.expandFn]
    exact .bot rfl
  case fFnPtr =>
    intro Γ G Α inside v n C τs τ he hw hc
    subst he
    simp only [Value.expandFn]
    exact .fnPtr rfl
  case fSymbolic =>
    intro Γ G Α inside v s l he hw hc
    subst he
    simp only [Value.expandFn]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ G Α inside v v₀ v₁ s he h₀ h₁ ih₀ ih₁ hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] using ih₁ hw.2.2 hc.2
      | true => simpa only [Value.expandFn, ↓reduceIte] using ih₀ hw.2.1 hc.1
    · simp only [Value.expandFn, hs, ↓reduceIte]
      exact .ifThenElse rfl (ih₀ hw.2.1 hc.1) (ih₁ hw.2.2 hc.2)

private theorem subMixed_expand {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {Α : LftSet} {v w : Value} (h : SubtypeMixed D Δ Γ G Α v w) :
    v.WellFormedL D Δ.toBC → w.WellFormedL D Δ.toBC → v.ClosedIn [] → w.ClosedIn [] →
    SubtypeMixed D Δ Γ G Α (v.expandFn gs gb) (w.expandFn gs gb) :=
  (expandBlock hD hρ).1 h

private theorem forgetMixed_expand {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {G : Finset Lifetime} {Α : LftSet} {inside : Bool} {v : Value}
    (h : LLBCA.ForgettableMixed D Δ Γ G Α inside v) :
    v.WellFormedL D Δ.toBC → v.ClosedIn [] →
    LLBCA.ForgettableMixed D Δ Γ G Α inside (v.expandFn gs gb) :=
  (expandBlock hD hρ).2 h

end ExpandTransport

/-- **Simplification preserves `⊢_G ≤&`** between structurally well-formed closed types. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {v w : Value}
    (s : SymbolId) (b : Bool)
    (h : SharedSubtypeMixed D Δ Γ G v w) (hw : v.WellFormedL D Δ.toBC) (hcv : v.Closed) :
    SharedSubtypeMixed D Δ Γ G (v.expandFn s b) (w.expandFn s b) :=
  sharedMixed_expand hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) h hw
    ((h.wellFormedL_iff hD hcv).mp hw) hcv ((h.closed_iff hD).mp hcv)

/-- **Simplification preserves `⊢_G ≤`** between structurally well-formed closed types. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet}
    {v w : Value} (s : SymbolId) (b : Bool)
    (h : SubtypeMixed D Δ Γ G Α v w) (hw : v.WellFormedL D Δ.toBC) (hcv : v.Closed) :
    SubtypeMixed D Δ Γ G Α (v.expandFn s b) (w.expandFn s b) :=
  subMixed_expand hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) h hw
    ((h.wellFormedL_iff hD hcv).mp hw) hcv ((h.closed_iff hD).mp hcv)


/-- **Simplification preserves `⊢_G^inside ≤ ⊥`** of a structurally well-formed closed type. -/
theorem _root_.BorrowCheck.LLBCA.ForgettableMixed.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {Α : LftSet}
    {inside : Bool} {v : Value} (s : SymbolId) (b : Bool)
    (h : LLBCA.ForgettableMixed D Δ Γ G Α inside v) (hw : v.WellFormedL D Δ.toBC)
    (hcv : v.Closed) :
    LLBCA.ForgettableMixed D Δ Γ G Α inside (v.expandFn s b) :=
  forgetMixed_expand hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) h hw hcv

end BorrowCheck.BC

end
