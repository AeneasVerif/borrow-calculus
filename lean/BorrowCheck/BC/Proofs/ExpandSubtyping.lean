/-
  BC typing judgements are preserved by conditional simplification
  (`Value.expandFn`), following the namespace-transport proofs of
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

/-- `expandFn` commutes with mapping the optional free lifetimes. -/
theorem Value.expandFn_mapOptLifetimes (s : SymbolId) (b : Bool)
    (g : Option Lifetime → Option Lifetime) (v : Value) :
    (v.mapOptLifetimes g).expandFn s b = (v.expandFn s b).mapOptLifetimes g := by
  induction v using Value.induct with
  | lit => simp only [Value.mapOptLifetimes, Value.expandFn]
  | var => simp only [Value.mapOptLifetimes, Value.expandFn]
  | tuple vs ih =>
      simp only [Value.mapOptLifetimes, Value.expandFn, List.map_map, Value.tuple.injEq]
      exact List.map_congr_left fun v hv => ih v hv
  | mutBorrow α p c ihp ihc => simp only [Value.mapOptLifetimes, Value.expandFn, ihp, ihc]
  | shrBorrow α v ih => simp only [Value.mapOptLifetimes, Value.expandFn, ih]
  | mutLoan α v ih => simp only [Value.mapOptLifetimes, Value.expandFn, ih]
  | shrLoan α v ih => simp only [Value.mapOptLifetimes, Value.expandFn, ih]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, Value.expandFn, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.expandFn, ihp, ihc, ihf]
  | box v ih => simp only [Value.mapOptLifetimes, Value.expandFn, ih]
  | adt T αs vs ih =>
      simp only [Value.mapOptLifetimes, Value.expandFn, List.map_map, Value.adt.injEq,
        true_and]
      exact List.map_congr_left fun v hv => ih v hv
  | cons T n ts vs iht ihv =>
      simp only [Value.mapOptLifetimes, Value.expandFn, List.map_map, Value.cons.injEq,
        true_and]
      exact List.map_congr_left fun v hv => ihv v hv
  | bot v _ => simp only [Value.mapOptLifetimes, Value.expandFn]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.expandFn, List.map_map, Value.fnPtr.injEq,
        true_and, ih]
      exact ⟨List.map_congr_left fun v hv => ihs v hv, trivial⟩
  | symbolic s' l => simp only [Value.mapOptLifetimes, Value.expandFn]
  | ifThenElse s' a c iha ihc =>
      by_cases hs : s = s'
      · subst hs
        cases b
        · simp only [Value.mapOptLifetimes, Value.expandFn, ↓reduceIte, Bool.false_eq_true, ihc]
        · simp only [Value.mapOptLifetimes, Value.expandFn, ↓reduceIte, iha]
      · simp only [Value.mapOptLifetimes, Value.expandFn, hs, if_false, iha, ihc]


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
    ((T_d.tyArg τs a).getD (.var a)).expandFn gs gb =
      (T_d.tyArg (τs.map (Value.expandFn gs gb)) a).getD (.var a) := by
  unfold TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [Value.expandFn]
  | some i =>
      simp only [List.getElem?_map]
      cases τs[i]? with
      | none => simp [Value.expandFn]
      | some v => rfl

private theorem Value.expand_shiftLft (gs : SymbolId) (gb : Bool) (τ : Value) :
    ∀ c, (τ.shiftLft c).expandFn gs gb = (τ.expandFn gs gb).shiftLft c := by
  apply Value.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).expandFn gs gb = (τ.expandFn gs gb).shiftLft c)
    (motive_2 := fun vs => ∀ c, (vs.map (Value.shiftLft c)).map (Value.expandFn gs gb) =
      (vs.map (Value.expandFn gs gb)).map (Value.shiftLft c))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft, Value.expandFn]
  case tuple =>
    intro vs ih c
    simp only [Value.shiftLft, Value.expandFn, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.expandFn, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih c
    simp only [Value.shiftLft, Value.expandFn, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.expandFn, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Value.shiftLft, Value.expandFn, ihp, ihq, ihf]
  case box =>
    intro v ih c
    simp only [Value.shiftLft, Value.expandFn, ih]
  case adt =>
    intro T αs vs ih c
    simp only [Value.shiftLft, Value.expandFn, ih]
  case cons =>
    intro T n vs ws ihv ihw c
    simp only [Value.shiftLft, Value.expandFn, ihw]
  case bot =>
    intro v ih c
    simp only [Value.shiftLft, Value.expandFn]
  case fnPtr =>
    intro n C vs v ihs ih c
    simp only [Value.shiftLft, Value.expandFn, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw c
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false => simp only [Value.shiftLft, Value.expandFn, ↓reduceIte, Bool.false_eq_true, ihw]
      | true => simp only [Value.shiftLft, Value.expandFn, ↓reduceIte, ihv]
    · simp only [Value.shiftLft, Value.expandFn, hs, ↓reduceIte, ihv, ihw]
  case nil => intro c; rfl
  case cons =>
    intro v vs ih ihs c
    simp only [List.map_cons, ih, ihs]

private theorem SubstWfOk.shiftLft {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs : List Value} {gs : SymbolId} {gb : Bool}
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expandFn gs gb))) (c : Nat) :
    SubstWfOk D T_d Δ (τs.map (Value.shiftLft c))
      ((τs.map (Value.shiftLft c)).map (Value.expandFn gs gb)) := by
  have hcomm : (τs.map (Value.shiftLft c)).map (Value.expandFn gs gb) =
      (τs.map (Value.expandFn gs gb)).map (Value.shiftLft c) := by
    simp only [List.map_map, Function.comp_def, Value.expand_shiftLft]
  rw [hcomm]
  refine ⟨hok.decls, by simpa using hok.len, by simpa using hok.len', ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedL.shiftLft hok.decls u c (hok.args u hu)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedL.shiftLft hok.decls u c (hok.args' u hu)
  · simp only [List.map_map, Function.comp_def, Value.shape_shiftLft]
    simpa only [List.map_map, Function.comp_def] using hok.shape
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rw [Value.shiftLft_of_LC u [] c (hok.closed u hu) (Nat.zero_le _)]
    exact hok.closed u hu
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rw [Value.shiftLft_of_LC u [] c (hok.closed' u hu) (Nat.zero_le _)]
    exact hok.closed' u hu

private theorem Value.expand_openBody (gs : SymbolId) (gb : Bool)
    (βs : List (Option Lifetime)) (τ : Value) :
    (τ.openBody βs).expandFn gs gb = (τ.expandFn gs gb).openBody βs :=
  Value.openLft_expand gs gb βs τ 0

/-- Namespace substitution commutes with declaration instantiation up to
    compatible layout annotations, not as literal equality. -/
theorem Value.substDecl_expand_layoutEquivalent
    {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expandFn gs gb)))
    {τ : Value} (hw : τ.WellFormedL D T_d.boundTyVarCtx) (hc : τ.Closed)
    (hs : τ.symbols = ∅) :
    LayoutEquivalent D ((τ.substDecl T_d (αs.map LftVar.ofOpt) τs).expandFn gs gb)
      (τ.substDecl T_d (αs.map LftVar.ofOpt) (τs.map (Value.expandFn gs gb))) := by
  suffices key : ∀ τ : Value, ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Value),
      SubstWfOk D T_d Δ τs (τs.map (Value.expandFn gs gb)) →
      τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed → τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d (αs.map LftVar.ofOpt) τs).expandFn gs gb)
        (τ.substDecl T_d (αs.map LftVar.ofOpt) (τs.map (Value.expandFn gs gb))) from
    key τ T_d αs τs hok hw hc hs
  intro τ
  refine Value.induct_open (motive := fun τ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Value),
      SubstWfOk D T_d Δ τs (τs.map (Value.expandFn gs gb)) →
      τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed → τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d (αs.map LftVar.ofOpt) τs).expandFn gs gb)
        (τ.substDecl T_d (αs.map LftVar.ofOpt) (τs.map (Value.expandFn gs gb))))
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt
    ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
  case lit =>
    intro l T_d αs τs hok hw hc hs
    simp only [Value.substDecl, Value.expandFn]
    exact .refl rfl
  case var =>
    intro a T_d αs τs hok hw hc hs
    simp only [Value.substDecl, tyArg_expand]
    exact .refl rfl
  case symbolic =>
    intro s l T_d αs τs hok hw hc hs
    simp [Value.symbols] at hs
  case tuple =>
    intro vs ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandFn]
    refine .tuple rfl rfl (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) _ _ _ hok (hw _ (List.getElem_mem hi))
        (hc _ (List.getElem_mem hi)) (symbols_empty_of_mem hs (List.getElem_mem hi))
  case mutBorrow =>
    intro α p c ihp ihc T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expandFn]
    exact .mutBorrow rfl rfl (ihp _ _ _ hok hw.2.1 hc.2.1 hs.1) (ihc _ _ _ hok hw.2.2 hc.2.2 hs.2)
  case shrBorrow =>
    intro α v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandFn]
    exact .shrBorrow rfl rfl (ih _ _ _ hok hw hc.2 hs)
  case mutLoan =>
    intro α v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandFn]
    exact .mutLoan rfl rfl (ih _ _ _ hok hw hc.2 hs)
  case shrLoan =>
    intro α v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandFn]
    exact .shrLoan rfl rfl (ih _ _ _ hok hw hc.2 hs)
  case resBorrow =>
    intro α p β f ihp ihf T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expandFn]
    exact .resBorrow rfl rfl (ihp _ _ _ hok hw.2.1 hc.2.1 hs.1) (ihf _ _ _ hok hw.2.2 hc.2.2.2 hs.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.substDecl, Value.expandFn]
    exact .resLoan rfl rfl (ihp _ _ _ hok hw.2.2.1 hc.2.1 hs.1.1)
      (ihc _ _ _ hok hw.2.2.2.1 hc.2.2.1 hs.1.2) (ihf _ _ _ hok hw.2.2.2.2 hc.2.2.2.2 hs.2)
  case box =>
    intro v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandFn]
    exact .box rfl rfl (ih _ _ _ hok hw hc hs)
  case adt =>
    intro T βs vs ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.symbols] at hs
    obtain ⟨⟨U_d, hd, hα, hτ⟩, hw⟩ := hw
    simp only [Value.substDecl, Value.expandFn]
    refine .adt rfl rfl hd (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) _ _ _ hok (hw _ (List.getElem_mem hi))
        (hc.2 _ (List.getElem_mem hi)) (symbols_empty_of_mem hs (List.getElem_mem hi))
  case cons =>
    intro T n vs ws ihv ihw T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.symbols] at hs
    simp only [Value.substDecl, Value.expandFn]
    refine .cons rfl rfl (by simp) ?_ (by simp) ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact hok.compat (hw.1 _ (List.getElem_mem hi)) (hc.1 _ (List.getElem_mem hi))
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihw ws[i] (List.getElem_mem hi) _ _ _ hok (hw.2.2 _ (List.getElem_mem hi))
          (hc.2 _ (List.getElem_mem hi)) (symbols_empty_of_mem hs (List.getElem_mem hi))
  case bot =>
    intro v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl, Value.expandFn]
    exact .bot rfl rfl (hok.compat hw hc)
  case fnPtr =>
    intro n C vs w _ _ ihopen T_d αs τs hok hw hc hs
    obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
      (T_d.boundLifetimes ∪ (Value.fnPtr n C vs w).fullLifetimes ∪
        (((Value.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt) τs).expandFn
          gs gb).fullLifetimes ∪
        ((Value.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt)
          (τs.map (Value.expandFn gs gb))).fullLifetimes) n
    have hT : ∀ β ∈ ηs, β ∉ T_d.boundLifetimes := fun β hβ hm =>
      hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
    have hcomp : ∀ x, (x ∈ vs ∨ x = w) → ∀ β ∈ ηs, β ∉ x.fullLifetimes := by
      intro x hx β hβ hm
      refine hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ?_)))
      simp only [Value.fullLifetimes, Finset.mem_union]
      rcases hx with hx | rfl
      · exact Or.inl (Or.inr (Values.mem_foldl_fullLifetimes hx hm))
      · exact Or.inr hm
    have hβs : (ηs.map some).length = n := by simpa using hlenη
    have hwo := Value.WellFormedL.fnPtr_open hok.decls hw hc (ηs.map some) hβs
    have hcl := hc
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcl
    have hok' : SubstWfOk D (T_d.extendLfts ηs) Δ τs (τs.map (Value.expandFn gs gb)) :=
      ⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩
    have hso : ∀ x, (x ∈ vs ∨ x = w) → (x.openBody (ηs.map some)).symbols = ∅ := by
      intro x hx
      rw [Value.openBody, Value.symbols_openLft]
      rcases hx with hx | rfl
      · simp only [Value.symbols] at hs
        exact symbols_empty_of_mem (Finset.union_eq_empty.mp hs).1 hx
      · simp only [Value.symbols] at hs
        exact (Finset.union_eq_empty.mp hs).2
    have hfr' := hfr
    simp only [Value.substDecl, Value.expandFn] at hfr'
    simp only [Value.substDecl, Value.expandFn]
    refine Value.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
      (fun a ha hm => ?_) (fun i hi => ?_) ?_
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hfr' a ha (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      · exact hfr' a ha (Finset.mem_union_right _ hm)
    · have hi' : i < vs.length := by simpa using hi
      have hm := List.getElem_mem hi'
      simp only [List.getElem_map]
      rw [← Value.expand_openBody,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs hok.closed,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs hok.closed']
      exact (ihopen 0 (ηs.map some)).1 _ hm (T_d.extendLfts ηs) (T_d.padArgs αs ηs) τs hok'
        (hwo.2.1 _ hm) (Value.LC_openBody hβs (hcl.2.1 _ hm)) (hso _ (Or.inl hm))
    · rw [← Value.expand_openBody,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs hok.closed,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs hok.closed']
      exact (ihopen 0 (ηs.map some)).2 (T_d.extendLfts ηs) (T_d.padArgs αs ηs) τs hok'
        hwo.2.2 (Value.LC_openBody hβs hcl.2.2) (hso _ (Or.inr rfl))
  case ifThenElse =>
    intro s v w ihv ihw T_d αs τs hok hw hc hs
    simp [Value.symbols] at hs

theorem TypeDecl.fieldTypes_expand_layoutEquivalent
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
    (gs : SymbolId) (gb : Bool)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.expandFn gs gb)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length) :
    Value.LayoutEquivalent D ((T_d.fieldTypes n αs τs)[k].expandFn gs gb)
      ((T_d.fieldTypes n αs (τs.map (Value.expandFn gs gb)))[k]'(by
        simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
  obtain ⟨hconsistent, hctors, hvariance, hmove, hcopy, hcall, hforget⟩ :=
    hok.decls.typeDecl hd
  have hw := hctors.types hctor k hk'
  obtain ⟨hbound, hnonempty, hlfts, hnames, htynames, hmoveLen, hcopyLen, hforgetLen,
    hcallLen, hs⟩ := hconsistent
  have hs' := hs _ hctor _ (List.getElem_mem hk')
  simpa only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map] using
    Value.substDecl_expand_layoutEquivalent gs gb hok hw.toLayoutBound.toL hw.closed hs'

/-- Simplification preserves local closure. -/
theorem Value.ClosedIn.expandFn (gs : SymbolId) (gb : Bool) {A : List Nat} {v : Value}
    (hv : v.ClosedIn A) : (v.expandFn gs gb).ClosedIn A := by
  suffices key : ∀ (A : List Nat), v.ClosedIn A → (v.expandFn gs gb).ClosedIn A from key A hv
  apply Value.rec
    (motive_1 := fun v => ∀ (A : List Nat), v.ClosedIn A → (v.expandFn gs gb).ClosedIn A)
    (motive_2 := fun vs => ∀ (A : List Nat), Values.ClosedIn A vs →
      Values.ClosedIn A (vs.map (Value.expandFn gs gb)))
    (t := v)
  case lit =>
    intro l A h
    simpa only [Value.expandFn] using h
  case var =>
    intro a A h
    simpa only [Value.expandFn] using h
  case symbolic =>
    intro s l A h
    simp only [Value.expandFn, Value.ClosedIn]
  case tuple =>
    intro vs ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ih _ h
  case mutBorrow =>
    intro α p c ihp ihc A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2⟩
  case shrBorrow =>
    intro α v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case mutLoan =>
    intro α v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case shrLoan =>
    intro α v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case resBorrow =>
    intro α p β f ihp ihf A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, h.2.2.1, ihf _ h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ⟨h.1, ihp _ h.2.1, ihc _ h.2.2.1, h.2.2.2.1, ihf _ h.2.2.2.2⟩
  case box =>
    intro v ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ih _ h
  case bot =>
    intro v ih A h
    simpa only [Value.expandFn] using h
  case adt =>
    intro T αs vs ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ⟨h.1, ih _ h.2⟩
  case cons =>
    intro T n ts vs iht ihv A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ⟨h.1, ihv _ h.2⟩
  case fnPtr =>
    intro n C τs τ ihs ih A h
    rw [Value.ClosedIn] at h
    rw [Value.expandFn, Value.ClosedIn]
    exact ⟨h.1, ihs _ h.2.1, ih _ h.2.2⟩
  case ifThenElse =>
    intro s a b iha ihb A h
    rw [Value.ClosedIn] at h
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simpa only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] using ihb _ h.2
      | true => simpa only [Value.expandFn, ↓reduceIte] using iha _ h.1
    · simp only [Value.expandFn, hs, ↓reduceIte, Value.ClosedIn]
      exact ⟨iha _ h.1, ihb _ h.2⟩
  case nil =>
    intro A h
    exact h
  case cons =>
    intro v vs ih iht A h
    rw [Values.ClosedIn] at h
    rw [List.map_cons, Values.ClosedIn]
    exact ⟨ih _ h.1, iht _ h.2⟩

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
    (hw : τ.WellFormedLayout D Δ) : (τ.expandFn gs gb).WellFormedLayout D Δ :=
  (namespace_wellFormedL hD hρ hw.toL (hw.closed _)).toLayout
    (Value.ClosedIn.expandFn gs gb (hw.closed _))

private theorem namespace_wellFormedWF {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormed D Δ) : (τ.expandFn gs gb).WellFormed D Δ :=
  (namespace_wellFormed hD hρ hw.toLayout).toWF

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
    (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode := .regular) :
    let v := (T_d.fieldTypes n αs τs)[k].expandFn gs gb
    let w := (T_d.fieldTypes n αs (τs.map (Value.expandFn gs gb)))[k]'(by
      simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)
    SubtypeM D Δ Γ Α m v w ∧ SubtypeM D Δ Γ Α m w v := by
  have hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedLayout D Δ := hwr.toLayout hlc
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs, -⟩ := Value.WellFormedLayout.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ (fun v hv => (hargs v hv).toL)
    (fun v hv => (hargs v hv).closed _)
  have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd hw k hk
  have hw' : (Value.adt T (αs.map LftVar.ofOpt) (τs.map (Value.expandFn gs gb))).WellFormedL D Δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := TypeDecl.fieldTypes_wellFormedL hD hd hw' k
    (by simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)
  have hv := namespace_wellFormed hD hρ hfield
  exact (TypeDecl.fieldTypes_expand_layoutEquivalent gs gb hok hd hn k hk).subtypeRecCS
    hD m Δ Γ Α hv.closed (TypeDecl.fieldTypes_getElem_closed hD hd hok.closedArgs' k _) hv.toL
    hfield'


omit hD hρ

/-- Simplification commutes with sanitizing. -/
theorem Value.expand_sanitize (gs : SymbolId) (gb : Bool) (τ : Value) :
    ∀ A, (τ.sanitize A).expandFn gs gb = (τ.expandFn gs gb).sanitize A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ A, (τ.sanitize A).expandFn gs gb = (τ.expandFn gs gb).sanitize A)
    (motive_2 := fun vs => ∀ A, (vs.map (Value.sanitize A)).map (Value.expandFn gs gb) =
      (vs.map (Value.expandFn gs gb)).map (Value.sanitize A))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.sanitize, Value.expandFn]
  case tuple =>
    intro vs ih A
    simp only [Value.sanitize, Value.expandFn, ih]
  case mutBorrow =>
    intro α p q ihp ihq A
    simp only [Value.sanitize, Value.expandFn, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih A
    simp only [Value.sanitize, Value.expandFn, ih]
  case resBorrow =>
    intro α p β f ihp ihf A
    simp only [Value.sanitize, Value.expandFn, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf A
    simp only [Value.sanitize, Value.expandFn, ihp, ihq, ihf]
  case box =>
    intro v ih A
    simp only [Value.sanitize, Value.expandFn, ih]
  case adt =>
    intro T αs vs ih A
    simp only [Value.sanitize, Value.expandFn, ih]
  case cons =>
    intro T n vs ws ihv ihw A
    simp only [Value.sanitize, Value.expandFn, ihw]
  case bot =>
    intro v ih A
    simp only [Value.sanitize, Value.expandFn]
  case fnPtr =>
    intro n C vs v ihs ih A
    simp only [Value.sanitize, Value.expandFn, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw A
    by_cases hs : gs = s
    · subst s
      cases gb with
      | false =>
          simp only [Value.sanitize, Value.expandFn, ↓reduceIte, Bool.false_eq_true, ihw]
      | true => simp only [Value.sanitize, Value.expandFn, ↓reduceIte, ihv]
    · simp only [Value.sanitize, Value.expandFn, hs, ↓reduceIte, ihv, ihw]
  case nil => intro A; rfl
  case cons =>
    intro v vs ih ihs A
    simp only [List.map_cons, ih, ihs]

/-- Eliminating an induction hypothesis of a split recursor at a mode index that is not a
    constructor, into a statement indexed by the mode. -/
private theorem SubtypeMode.casesOn_elimExp {Q : SubtypeMode → Prop} {M : SubtypeMode}
    {x : Q M} {pr : Q .regular → Prop} {ps : Q .shared → Prop} {pf : Q .fnptr → Prop}
    {R : SubtypeMode → Prop}
    (h : SubtypeMode.casesOn (motive := fun a => Q a → Prop) M pr ps pf x)
    (hr : ∀ x, pr x → R .regular) (hs : ∀ x, ps x → R .shared)
    (hf : ∀ x, pf x → R .fnptr) : R M := by
  cases M with
  | regular => exact hr x h
  | shared => exact hs x h
  | fnptr => exact hf x h

/-- Proven together: the two judgements are mutually defined. The induction is
    on derivations between locally closed values (`subtypeBlock_closedRec`):
    the bridge between instantiated field types needs local closure. -/
private theorem subtypeBlock_expand (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedL D Δ → τ.LCv [] → Compat D τ (τ.expandFn gs gb))
    {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v w : Value}, SharedSubtype D Δ Γ v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      SharedSubtype D Δ Γ ((v.sanitize []).expandFn gs gb) ((w.sanitize []).expandFn gs gb)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, Subtype D Δ Γ Α v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      Subtype D Δ Γ Α ((v.sanitize []).expandFn gs gb)
        ((w.sanitize []).expandFn gs gb)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, SubtypeM D Δ Γ Α .fnptr v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      SubtypeM D Δ Γ Α .fnptr ((v.sanitize []).expandFn gs gb)
        ((w.sanitize []).expandFn gs gb)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.Closed →
      Forgettable D Δ Γ Α inside
        ((v.sanitize []).expandFn gs gb)) := by
  have key := subtypeBlock_closedRecD (Δ := Δ) hD
      (fun Γ v w => SharedSubtype D Δ Γ (v.expandFn gs gb) (w.expandFn gs gb))
      (fun Γ p v w => SharedSubtypeV D Δ Γ p (v.expandFn gs gb) (w.expandFn gs gb))
      (fun Γ Α v w => Subtype D Δ Γ Α (v.expandFn gs gb) (w.expandFn gs gb))
      (fun Γ p v w => SubtypeV D Δ Γ p (v.expandFn gs gb) (w.expandFn gs gb))
      (fun Γ Α v w => SubtypeM D Δ Γ Α .fnptr (v.expandFn gs gb) (w.expandFn gs gb))
      (fun Γ p v w => SubtypeMV D Δ Γ .fnptr p (v.expandFn gs gb) (w.expandFn gs gb))
      (fun Γ Α inside v => Forgettable D Δ Γ Α inside (v.expandFn gs gb))
      (fun _ _ _ _ _ _ _ h₀ h₁ => .transRule h₀ h₁)
      (fun _ _ _ _ _ _ _ h₀ h₁ => .transRule h₀ h₁)
      (fun _ _ _ _ _ _ _ h₀ h₁ => .transRule h₀ h₁)
  dsimp only [SubtypeBlock.Cases] at key
  refine key
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoanDeadRight ?sBox ?sTuple ?sMutLoanDeadLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sSharedShrLoanLeft ?sSharedBot ?sSharedMutBorrowDeadRight ?sSharedShrBorrowDeadRight ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant
      ?fnRefl ?fnLiteralValue ?fnMutBorrow ?fnShrBorrow ?fnMutLoan ?fnShrLoan ?fnResBorrow
      ?fnResBorrowRight ?fnResLoan ?fnBox ?fnTuple ?fnBot ?fnMutLoanRight ?fnShrLoanRight ?fnAdt
      ?fnCons ?fnConsAdt ?fnAdtStruct ?fnFnPtr ?fnIfThenElse ?fnCovariant ?fnContravariant
      ?fnInvariant
      ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan
      ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic
      ?fIfThenElse
  case sRefl =>
    intro Γ _ v w he hw hw' hc hc'
    subst he
    exact .refl
  case sLiteralValue =>
    intro Γ _ v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | int τ_int n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
  case sMutBorrow =>
    intro Γ _ v w α β p p' c c' he₀ he₁ hl _ _ ihp ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutBorrow rfl rfl hl (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1)
      (ih hw.2.2 hw'.2.2 hc.2.2 hc'.2.2).of_empty_alpha
  case sShrBorrow =>
    intro Γ _ v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrBorrow rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case sMutLoan =>
    intro Γ _ v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case sShrLoan =>
    intro Γ _ v w α β τ τ' he₀ he₁ _ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact SubtypeM.shrLoan_shared (ih hw hw' hc.2 hc'.2)
  case sResBorrow =>
    intro Γ _ v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ _ _ ih ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1 hc.2.1 hc'.2.1).of_empty_alpha
      (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case sResBorrowActivate =>
    intro Γ _ v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowActivate rfl rfl (by decide) hd
  case sResBorrowRight =>
    intro Γ _ v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowRight rfl rfl
  case sSharedResLoan =>
    intro Γ _ v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .sharedResLoan rfl rfl rfl hl₀ hl₁
      (namespace_compat hρ hw.2.2.1 hw'.2.2.1 (Value.ClosedIn.toLCv hc.2.1)
        (Value.ClosedIn.toLCv hc'.2.1) hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1).of_empty_alpha
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case sSharedResLoanActivate =>
    intro Γ _ v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .sharedResLoanActivate rfl rfl rfl hd
      (namespace_compat hρ hw.2.2.1 hw.2.2.2.1 (Value.ClosedIn.toLCv hc.2.1)
        (Value.ClosedIn.toLCv hc.2.2.1) hpc)
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 (Value.ClosedIn.toLCv hc.2.2.1)
        (Value.ClosedIn.toLCv hc.2.2.2.2) hcf)
  case sResLoanDeadRight =>
    intro Γ _ v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .resLoanDeadRight rfl rfl (by decide) hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 (Value.ClosedIn.toLCv hc'.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.1) hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 (Value.ClosedIn.toLCv hc'.2.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.2.2) hcf)
  case sBox =>
    intro Γ _ v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .box rfl rfl (ih hw hw' hc hc')
  case sTuple =>
    intro Γ _ v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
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
  case sSharedBot =>
    intro Γ _ v w τ τ_p he₀ he₁ hcp hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .sharedBotOld rfl rfl rfl ((hρ hw (Value.ClosedIn.toLCv hc)).symm.trans hcp)
  case sSharedMutBorrowDeadRight =>
    intro Γ _ v w α τ_0 p c he₀ he₁ hd hcb hw hw' hc hc'
    subst he₀; subst he₁
    have hcb' := namespace_compat hρ hw hw' (Value.ClosedIn.toLCv hc)
      (Value.ClosedIn.toLCv hc') hcb
    simp only [Value.expandFn] at hcb' ⊢
    exact .sharedMutBorrowDeadRightOld rfl rfl rfl hd hcb'
  case sSharedShrBorrowDeadRight =>
    intro Γ _ v w α τ_0 τ he₀ he₁ hd hcb hw hw' hc hc'
    subst he₀; subst he₁
    have hcb' := namespace_compat hρ hw hw' (Value.ClosedIn.toLCv hc)
      (Value.ClosedIn.toLCv hc') hcb
    simp only [Value.expandFn] at hcb' ⊢
    exact .sharedShrBorrowDeadRightOld rfl rfl rfl hd hcb'
  case sMutLoanDeadLeft =>
    intro Γ _ v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutLoanDeadLeftOld rfl rfl (by decide) hd (ih hw hw' hc.2 hc')
  case sSharedShrLoanLeft =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .sharedShrLoanLeftOld rfl rfl rfl (ih hw hw' hc.2 hc')
  case sSharedMutLoanRight =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .sharedMutLoanRightOld rfl rfl rfl (ih hw hw' hc hc'.2)
  case sMutLoanRight =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .mutLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case sShrLoanRight =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .shrLoanRightOld rfl rfl (ih hw hw' hc hc'.2).of_empty_alpha
  case sAdt =>
    intro Γ _ v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .adtOld rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact SubtypeMode.casesOn_elimExp (R := fun a => SubtypeMV D Δ Γ a _ _ _)
      (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance i) vs[i] (ws[i]'(by omega)))
      (ih i hi)
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
  case sCons =>
    intro Γ _ v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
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
  case sConsAdt =>
    intro Γ _ v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hcar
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
    refine .consAdtOld rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega)))
        (hargsc _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hshared := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ ∅ .shared).1
      simpa only [List.getElem_map] using SubtypeM.transRule hren hshared
  case sAdtStruct =>
    intro Γ _ v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar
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
    refine .adtStructOld rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (hargsc _ (List.getElem_mem hi))).symm.trans
        (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hshared := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ ∅ .shared).2
      simpa only [List.getElem_map] using SubtypeM.transRule hshared hren
  case sSymbolicElim =>
    intro Γ _ v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicElim rfl rfl (by decide)
  case sSymbolicSubtype =>
    intro Γ _ v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicSubtype rfl rfl (by decide) (ht.shared_change_alpha ∅)
  case sIfThenElse =>
    intro Γ _ v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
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
    intro Γ Γ_fb Γ' Γ₃ _ v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen hfr
      hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hs h ihs ih
      hw hw' hc hc'
    subst hΓ_fb
    unfold Value.replaceDead at hv₀ hv₁
    have hcm := (Value.closedIn_mapOptLifetimes_iff (Γ.substDead γ) v).mpr hc
    have hcm' := (Value.closedIn_mapOptLifetimes_iff (Γ.substDead γ) w).mpr hc'
    have hwm := (Value.WellFormedL.mapOptLifetimes_iff hD v (Γ.substDead γ) hc).mpr hw
    have hwm' := (Value.WellFormedL.mapOptLifetimes_iff hD w (Γ.substDead γ) hc').mpr hw'
    rw [hv₀] at hcm hwm
    rw [hv₁] at hcm' hwm'
    have hβ : (βs.map some).length = n' := by rw [List.length_map]; exact hfr.1
    have hι : (ιs.map some).length = n := by rw [List.length_map]; exact hιlen
    obtain ⟨-, hwf, hw₀⟩ := (Value.WellFormedL.fnPtr_iff_at hD ιs hιlen hcm).mp hwm
    obtain ⟨-, hwf', hw₀'⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1 hcm').mp hwm'
    simp only [Value.ClosedIn, Values.LC_iff] at hcm hcm'
    have hsub : ∀ X : Finset Lifetime, ∀ x, x ∈ X ∪ (v.expandFn gs gb).lifetimes ∪
        (w.expandFn gs gb).lifetimes → x ∈ X ∪ v.lifetimes ∪ w.lifetimes := by
      intro X x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (Value.lifetimes_expand gs gb _ x hx))
      · exact Or.inr (Value.lifetimes_expand gs gb _ x hx)
    refine .fnPtrOld (n := n) (n' := n') (C := C) (C' := C') (τs := τs.map (Value.expandFn gs gb))
      (τs' := τs'.map (Value.expandFn gs gb)) (τ := τ.expandFn gs gb)
      (τ' := τ'.expandFn gs gb)
      (fun hx => hγ (hsub _ _ hx)) rfl ?_ ?_
      (by simpa only [List.length_map] using hlen) (hfr.mono (hsub _)) hC' hΓ'
      (fun hx => hδ (hsub _ _ hx)) hΓ₃ hιlen hιlive hC hsat ?_ ?_
    · unfold Value.replaceDead; rw [← Value.expandFn_mapOptLifetimes, hv₀]
      simp only [Value.expandFn]
    · unfold Value.replaceDead; rw [← Value.expandFn_mapOptLifetimes, hv₁]
      simp only [Value.expandFn]
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, Value.openBody, ← Value.openLft_expand]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Value.LC_openBody hβ (hcm'.2.1 _ (List.getElem_mem hk')))
        (Value.LC_openBody hι (hcm.2.1 _ (List.getElem_mem hk)))
    · simp only [Value.openBody, ← Value.openLft_expand]
      exact ih hw₀ hw₀' (Value.LC_openBody hι hcm.2.2) (Value.LC_openBody hβ hcm'.2.2)
  case refl =>
    intro Γ Α v w he hw hw' hc hc'
    subst he
    exact .refl
  case literalValue =>
    intro Γ Α v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | int τ_int n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc₀ ihp ihc hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case shrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ihs hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrBorrow rfl rfl hl (ihs hw hw' hc.2 hc'.2)
  case mutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case shrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrLoanOld rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case resBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1) (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)

  case resBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowActivate rfl rfl (by decide) hd
  case resBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf
      ihp ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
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
    simp only [Value.expandFn] at hf' ⊢
    exact .resLoanActivate rfl rfl (by decide) hd
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 (Value.ClosedIn.toLCv hc.2.2.1)
        (Value.ClosedIn.toLCv hc.2.2.2.2) hcf) hf'
  case resLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .resLoanDeadRight rfl rfl (by decide) hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 (Value.ClosedIn.toLCv hc'.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.1) hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 (Value.ClosedIn.toLCv hc'.2.2.1)
        (Value.ClosedIn.toLCv hc'.2.2.2.2) hcf)
  case shrLoanSubsumed =>
    intro Γ Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoanSubsumedOld rfl rfl (by decide) hmem hl (ih hw hw' hc.2 hc')
  case box =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .box rfl rfl (ih hw hw' hc hc')
  case tuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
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
    intro Γ Α v w τ τ_b he₀ he₁ hf hcb ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .botOld rfl rfl (ih hw hc) (hcb.trans (hρ hw (Value.ClosedIn.toLCv hc))) nofun
  case mutBorrowDeadRight =>
    intro Γ Α v w α τ_0 p c he₀ he₁ hd hf hpc hcb ih hw hw' hc hc'
    subst he₀; subst he₁
    have hcb' := namespace_compat hρ hw hw' (Value.ClosedIn.toLCv hc)
      (Value.ClosedIn.toLCv hc') hcb
    have hwb := hw'
    unfold_wfr hwb
    have hcl := hc'
    simp only [Value.ClosedIn] at hcl
    have hpc' := namespace_compat hρ hwb.2.1 hwb.2.2 (Value.ClosedIn.toLCv hcl.2.1)
      (Value.ClosedIn.toLCv hcl.2.2) hpc
    simp only [Value.expandFn] at hcb' ⊢
    exact .mutBorrowDeadRightOld rfl rfl (by decide) hd (ih hw hc) hpc' hcb'
  case shrBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ he₀ he₁ hd hf hcb ih hw hw' hc hc'
    subst he₀; subst he₁
    have hcb' := namespace_compat hρ hw hw' (Value.ClosedIn.toLCv hc)
      (Value.ClosedIn.toLCv hc') hcb
    simp only [Value.expandFn] at hcb' ⊢
    exact .shrBorrowDeadRightOld rfl rfl (by decide) hd (ih hw hc) hcb'
  case mutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutLoanDeadLeftOld rfl rfl (by decide) hd (ih hw hw' hc.2 hc')
  case shrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoanDeadLeftOld rfl rfl (by decide) hd (ih hw hw' hc.2 hc')
  case mutLoanRightForget =>
    intro Γ Α v w α τ τ' he₀ he₁ ht hf iht ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .mutLoanRightForgetOld rfl rfl (by decide) (iht hw hw' hc hc'.2) (ihf hw hc)
  case mutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .mutLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case shrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .shrLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case adt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .adtOld rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact SubtypeMode.casesOn_elimExp (R := fun a => SubtypeMV D Δ Γ a _ _ _)
      (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance i) vs[i] (ws[i]'(by omega)))
      (ih i hi)
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
  case cons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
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
    intro Γ Α v w T T_d n αs ts us vs fs
      he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hcar hw hw' hc hc'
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
    refine .consAdtOld rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega)))
        (hargsc _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw'
        hn i hk Γ Α).1
      simpa only [List.getElem_map] using SubtypeM.transRule hren hbridge
  case adtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar hw hw' hc hc'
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
    refine .adtStructOld rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (hargsc _ (List.getElem_mem hi))).symm.trans
        (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ Α).2
      simpa only [List.getElem_map] using SubtypeM.transRule hbridge hren
  case symbolicElim =>
    intro Γ Α v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicElim rfl rfl (by decide)
  case symbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .symbolicSubtype rfl rfl (by decide) ht
  case ifThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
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
    simp only [Value.expandFn]
    exact .var rfl hf
  case fBox =>
    intro Γ Α inside v τ he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .box rfl (ih hw hc)
  case fTuple =>
    intro Γ Α inside v vs he hf ih hw hc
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
    intro Γ Α inside v l he hw hc
    subst he
    simp only [Value.expandFn]
    exact .lit rfl
  case fMutBorrow =>
    intro Γ Α inside v β p c he ht hf iht ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutBorrow rfl (iht hw.2.2 hw.2.1 hc.2.2 hc.2.1) (ihf hw.2.2 hc.2.2)
  case fShrBorrow =>
    intro Γ Α inside v β τ he hw hc
    subst he
    simp only [Value.expandFn]
    exact .shrBorrow rfl
  case fMutLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .mutLoan rfl (ih hw hc.2) hi
  case fShrLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.expandFn]
    exact .shrLoanOld rfl (ih hw hc.2) hi
  case fResBorrow =>
    intro Γ Α inside v α β p f he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hf' := ih
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩)
      ⟨hc.2.2.1, hc.2.2.2, hc.2.1⟩
    simp only [Value.expandFn] at hf' ⊢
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
    simp only [Value.expandFn] at hp' hf' ⊢
    exact .resLoan rfl hp' hf'
  case fAdt =>
    intro Γ Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw hc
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
    intro Γ Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw hc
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
    intro Γ Α inside v T T_d αs ts fs he hd hlenα hlenτ hone hefields hf ih hw hc
    subst he; subst hefields
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.expandFn]
    refine .structOld rfl hd hlenα (by simpa using hlenτ) hone rfl ?_
    intro i hi
    have hk : i < (T_d.fieldTypes 0 αs ts).length := by
      simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hi
    have hfieldWf := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hc) i hk
    have hren := ih i hk hfieldWf.toL hfieldWf.closed
    have hbridge := namespace_field_subtypes hD hρ hd hc hw hn i hk Γ Α
    exact Forgettable.of_subtype hbridge.2 hren
  case fSubtype =>
    intro Γ Α inside τ τ' ht _ iht ihf hw hc
    have hc' := (ht.closed_iff hD).mp hc
    have hw' := (ht.wellFormedL_iff hD hc).mp hw
    exact .subtype (iht hw hw' hc hc') (ihf hw' hc')
  case fBot =>
    intro Γ Α inside v τ he hw hc
    subst he
    simp only [Value.expandFn]
    exact .bot rfl
  case fSymbolic =>
    intro Γ Α inside v s l he hw hc
    subst he
    simp only [Value.expandFn]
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
          simpa only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] using ih₁ hw.2.2 hc.2
      | true => simpa only [Value.expandFn, ↓reduceIte] using ih₀ hw.2.1 hc.1
    · simp only [Value.expandFn, hs, ↓reduceIte]
      exact .ifThenElse rfl (ih₀ hw.2.1 hc.1) (ih₁ hw.2.2 hc.2)
  case fnPtr =>
    intro Γ Γ_fb Γ' Γ₃ Α v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen hfr
      hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hs h ihs ih
      hw hw' hc hc'
    subst hΓ_fb
    unfold Value.replaceDead at hv₀ hv₁
    have hcm := (Value.closedIn_mapOptLifetimes_iff (Γ.substDead γ) v).mpr hc
    have hcm' := (Value.closedIn_mapOptLifetimes_iff (Γ.substDead γ) w).mpr hc'
    have hwm := (Value.WellFormedL.mapOptLifetimes_iff hD v (Γ.substDead γ) hc).mpr hw
    have hwm' := (Value.WellFormedL.mapOptLifetimes_iff hD w (Γ.substDead γ) hc').mpr hw'
    rw [hv₀] at hcm hwm
    rw [hv₁] at hcm' hwm'
    have hβ : (βs.map some).length = n' := by rw [List.length_map]; exact hfr.1
    have hι : (ιs.map some).length = n := by rw [List.length_map]; exact hιlen
    obtain ⟨-, hwf, hw₀⟩ := (Value.WellFormedL.fnPtr_iff_at hD ιs hιlen hcm).mp hwm
    obtain ⟨-, hwf', hw₀'⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1 hcm').mp hwm'
    simp only [Value.ClosedIn, Values.LC_iff] at hcm hcm'
    have hsub : ∀ X : Finset Lifetime, ∀ x, x ∈ X ∪ (v.expandFn gs gb).lifetimes ∪
        (w.expandFn gs gb).lifetimes → x ∈ X ∪ v.lifetimes ∪ w.lifetimes := by
      intro X x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (Value.lifetimes_expand gs gb _ x hx))
      · exact Or.inr (Value.lifetimes_expand gs gb _ x hx)
    refine .fnPtrOld (n := n) (n' := n') (C := C) (C' := C') (τs := τs.map (Value.expandFn gs gb))
      (τs' := τs'.map (Value.expandFn gs gb)) (τ := τ.expandFn gs gb)
      (τ' := τ'.expandFn gs gb)
      (fun hx => hγ (hsub _ _ hx)) rfl ?_ ?_
      (by simpa only [List.length_map] using hlen) (hfr.mono (hsub _)) hC' hΓ'
      (fun hx => hδ (hsub _ _ hx)) hΓ₃ hιlen hιlive hC hsat ?_ ?_
    · unfold Value.replaceDead; rw [← Value.expandFn_mapOptLifetimes, hv₀]
      simp only [Value.expandFn]
    · unfold Value.replaceDead; rw [← Value.expandFn_mapOptLifetimes, hv₁]
      simp only [Value.expandFn]
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, Value.openBody, ← Value.openLft_expand]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Value.LC_openBody hβ (hcm'.2.1 _ (List.getElem_mem hk')))
        (Value.LC_openBody hι (hcm.2.1 _ (List.getElem_mem hk)))
    · simp only [Value.openBody, ← Value.openLft_expand]
      exact ih hw₀ hw₀' (Value.LC_openBody hι hcm.2.2) (Value.LC_openBody hβ hcm'.2.2)
  case fFnPtr =>
    intro Γ Α inside v n C τs τ he hw hc
    subst he
    simp only [Value.expandFn]
    exact .fnPtr rfl
  case fnRefl =>
    intro Γ Α v w he hw hw' hc hc'
    subst he
    exact .refl
  case fnLiteralValue =>
    intro Γ Α v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
    | int τ_int n =>
      simp only [Literal.Val.toType, Value.expandFn]
      exact .literalValue rfl rfl
  case fnMutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc₀ ihp ihc hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case fnShrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ihs hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrBorrow rfl rfl hl (ihs hw hw' hc.2 hc'.2)
  case fnMutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case fnShrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .shrLoanOld rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case fnResBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1) (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)

  case fnResBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .resBorrowRight rfl rfl
  case fnResLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf
      ihp ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case fnBox =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.expandFn]
    exact .box rfl rfl (ih hw hw' hc hc')
  case fnTuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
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
  case fnBot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hcb hside ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.expandFn]
    exact .botOld rfl rfl (ih hw hc) (hcb.trans (hρ hw (Value.ClosedIn.toLCv hc)))
      (fun _ => by
        obtain ⟨τ'', h''⟩ := hside rfl
        exact ⟨τ'', by rw [h'']; simp only [Value.expandFn]⟩)
  case fnMutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .mutLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case fnShrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.expandFn]
    exact .shrLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case fnAdt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.expandFn]
    refine .adtOld rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact SubtypeMode.casesOn_elimExp (R := fun a => SubtypeMV D Δ Γ a _ _ _)
      (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance i) vs[i] (ws[i]'(by omega)))
      (ih i hi)
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
  case fnCons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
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
  case fnConsAdt =>
    intro Γ Α v w T T_d n αs ts us vs fs
      he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hcar hw hw' hc hc'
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
    refine .consAdtOld rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega)))
        (hargsc _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw'
        hn i hk Γ Α .fnptr).1
      simpa only [List.getElem_map] using SubtypeM.transRule hren hbridge
  case fnAdtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar hw hw' hc hc'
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
    refine .adtStructOld rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (hargsc _ (List.getElem_mem hi))).symm.trans
        (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ Α .fnptr).2
      simpa only [List.getElem_map] using SubtypeM.transRule hbridge hren
  case fnFnPtr =>
    intro Γ Γ_fb Γ' Γ₃ Α v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen hfr
      hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hs h ihs ih
      hw hw' hc hc'
    subst hΓ_fb
    unfold Value.replaceDead at hv₀ hv₁
    have hcm := (Value.closedIn_mapOptLifetimes_iff (Γ.substDead γ) v).mpr hc
    have hcm' := (Value.closedIn_mapOptLifetimes_iff (Γ.substDead γ) w).mpr hc'
    have hwm := (Value.WellFormedL.mapOptLifetimes_iff hD v (Γ.substDead γ) hc).mpr hw
    have hwm' := (Value.WellFormedL.mapOptLifetimes_iff hD w (Γ.substDead γ) hc').mpr hw'
    rw [hv₀] at hcm hwm
    rw [hv₁] at hcm' hwm'
    have hβ : (βs.map some).length = n' := by rw [List.length_map]; exact hfr.1
    have hι : (ιs.map some).length = n := by rw [List.length_map]; exact hιlen
    obtain ⟨-, hwf, hw₀⟩ := (Value.WellFormedL.fnPtr_iff_at hD ιs hιlen hcm).mp hwm
    obtain ⟨-, hwf', hw₀'⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1 hcm').mp hwm'
    simp only [Value.ClosedIn, Values.LC_iff] at hcm hcm'
    have hsub : ∀ X : Finset Lifetime, ∀ x, x ∈ X ∪ (v.expandFn gs gb).lifetimes ∪
        (w.expandFn gs gb).lifetimes → x ∈ X ∪ v.lifetimes ∪ w.lifetimes := by
      intro X x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (Value.lifetimes_expand gs gb _ x hx))
      · exact Or.inr (Value.lifetimes_expand gs gb _ x hx)
    refine .fnPtrOld (n := n) (n' := n') (C := C) (C' := C') (τs := τs.map (Value.expandFn gs gb))
      (τs' := τs'.map (Value.expandFn gs gb)) (τ := τ.expandFn gs gb)
      (τ' := τ'.expandFn gs gb)
      (fun hx => hγ (hsub _ _ hx)) rfl ?_ ?_
      (by simpa only [List.length_map] using hlen) (hfr.mono (hsub _)) hC' hΓ'
      (fun hx => hδ (hsub _ _ hx)) hΓ₃ hιlen hιlive hC hsat ?_ ?_
    · unfold Value.replaceDead; rw [← Value.expandFn_mapOptLifetimes, hv₀]
      simp only [Value.expandFn]
    · unfold Value.replaceDead; rw [← Value.expandFn_mapOptLifetimes, hv₁]
      simp only [Value.expandFn]
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, Value.openBody, ← Value.openLft_expand]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Value.LC_openBody hβ (hcm'.2.1 _ (List.getElem_mem hk')))
        (Value.LC_openBody hι (hcm.2.1 _ (List.getElem_mem hk)))
    · simp only [Value.openBody, ← Value.openLft_expand]
      exact ih hw₀ hw₀' (Value.LC_openBody hι hcm.2.2) (Value.LC_openBody hβ hcm'.2.2)
  case fnIfThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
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
  case fnCovariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .covariant (ih hw hw' hc hc')
  case fnContravariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .contravariant (ih hw' hw hc' hc)
  case fnInvariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    exact .invariant (ih₀ hw hw' hc hc') (ih₁ hw' hw hc' hc)

theorem SharedSubtype.expand_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedL D Δ → τ.LCv [] → Compat D τ (τ.expandFn gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormedL D Δ) (hcv : v.Closed) :
    SharedSubtype D Δ Γ (v.expandFn gs gb) (w.expandFn gs gb) := by
  have hcw := (h.closed_iff hD).mp hcv
  have hmain := (subtypeBlock_expand hD hρ).1 h hw ((h.wellFormedL_iff hD hcv).mp hw) hcv hcw
  rwa [Value.sanitize_of_LC v [] hcv, Value.sanitize_of_LC w [] hcw] at hmain

theorem Subtype.expand_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedL D Δ → τ.LCv [] → Compat D τ (τ.expandFn gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormedL D Δ) (hcv : v.Closed) :
    Subtype D Δ Γ Α (v.expandFn gs gb) (w.expandFn gs gb) := by
  have hcw := (h.closed_iff hD).mp hcv
  have hmain := (subtypeBlock_expand hD hρ).2.1 h hw ((h.wellFormedL_iff hD hcv).mp hw) hcv hcw
  rwa [Value.sanitize_of_LC v [] hcv, Value.sanitize_of_LC w [] hcw] at hmain

theorem Forgettable.expand_of_compat
    (hD : D.WellFormed)
    (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
      τ.WellFormedL D Δ → τ.LCv [] → Compat D τ (τ.expandFn gs gb))
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.Closed) :
    Forgettable D Δ Γ Α inside (v.expandFn gs gb) := by
  have hmain := (subtypeBlock_expand hD hρ).2.2.2 h hw hc
  rwa [Value.sanitize_of_LC v [] hc] at hmain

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
      (.adt T ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map
        LftVar.ofOpt) τs) := by
    refine .consAdtOld rfl rfl hd (by simp) rfl (fun _ _ => .refl) hn rfl hf.symm ?_ hτ.symm
    intro j hj
    exact (hfields j (by omega) hj).symm
  have hnew : Compat D (.cons T n τs υs')
      (.adt T ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map
        LftVar.ofOpt) τs) := by
    refine .consAdtOld rfl rfl hd (by simp) rfl (fun _ _ => .refl)
      hn rfl (hlen.trans hf.symm) ?_ hτ.symm
    intro j hj
    exact .trans (hc j hj) (hfields j (by omega) (by omega)).symm
  exact .trans hnew hold.symm

/-- Simplification only changes symbolic guards: it preserves layout. The type is
    closed outside its layout annotations: compatibility only relates free
    lifetimes. -/
theorem Value.compat_expandRec {D : DeclCtx} {Δ : TyVarCtx}
    (symbol : SymbolId) (b : Bool) (v : Value) (hw : v.WellFormedL D Δ) (hlc : v.LCv []) :
    Compat D (v.expandFn symbol b) v := by
  revert hw hlc
  induction v using Value.induct_open with
  | lit | var | symbolic =>
    intros
    simp only [Value.expandFn]
    exact .refl
  | bot =>
    intros
    simp only [Value.expandFn]
    exact .refl
  | fnPtr n C τs τ _ _ hop =>
    intro hw hlc
    obtain ⟨βs, hn, hC, hτs, hτ⟩ := Value.WellFormedL.fnPtr_iff.mp hw
    simp only [Value.LCv, Values.LCv_iff] at hlc
    have hl : (βs.map some).length = n := by simp [hn]
    simp only [Value.expandFn]
    refine .fnPtr rfl rfl hn hn (List.length_map ..) hC hC ?_ ?_
    · intro k hk
      have hk' : k < τs.length := by simpa using hk
      simp only [List.getElem_map, Value.openBody]
      rw [← Value.openLft_expand]
      exact (hop 0 (βs.map some)).1 _ (List.getElem_mem hk') (hτs _ (List.getElem_mem hk'))
        (Value.LCv_openBody hl (hlc.2.1 _ (List.getElem_mem hk')))
    · simp only [Value.openBody]
      rw [← Value.openLft_expand]
      exact (hop 0 (βs.map some)).2 hτ (Value.LCv_openBody hl hlc.2.2)
  | tuple vs ih =>
    intro hw hlc
    simp only [Value.WellFormedL] at hw
    simp only [Value.LCv, Values.LCv_iff] at hlc
    simp only [Value.expandFn]
    refine .tuple rfl rfl (List.length_map ..) ?_
    intro i hi
    have hi' : i < vs.length := by simpa using hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi') (hw _ (List.getElem_mem hi')) (hlc _ (List.getElem_mem hi'))
  | mutBorrow α p c ihp ihc =>
    intro hw hlc
    simp only [Value.WellFormedL] at hw
    simp only [Value.LCv] at hlc
    obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
    simp only [Value.expandFn]
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .mutBorrow rfl rfl (ihp hw.2.1 hlc.2.1) (ihc hw.2.2 hlc.2.2)
  | shrBorrow α v ih =>
    intro hw hlc
    simp only [Value.WellFormedL] at hw
    simp only [Value.LCv] at hlc
    obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
    simp only [Value.expandFn]
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .shrBorrow rfl rfl (ih hw hlc.2)
  | mutLoan α v ih =>
    intro hw hlc
    simp only [Value.WellFormedL] at hw
    simp only [Value.LCv] at hlc
    obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
    simp only [Value.expandFn]
    rw [← LftVar.monadLift_eq_ofOpt]
    exact (Compat.mutLoan rfl (ih hw hlc.2)).trans (Compat.mutLoan rfl (.refl)).symm
  | shrLoan α v ih =>
    intro hw hlc
    simp only [Value.WellFormedL] at hw
    simp only [Value.LCv] at hlc
    obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
    simp only [Value.expandFn]
    rw [← LftVar.monadLift_eq_ofOpt]
    exact (Compat.shrLoan rfl (ih hw hlc.2)).trans (Compat.shrLoan rfl (.refl)).symm
  | resBorrow α p β f ihp ihf =>
    intro hw hlc
    simp only [Value.WellFormedL] at hw
    simp only [Value.LCv] at hlc
    obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
    obtain ⟨b', rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.1
    simp only [Value.expandFn]
    rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
    exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hw.2.2 hlc.2.2.2)
      (ihp hw.2.1 hlc.2.1))).trans (Compat.resBorrow rfl (.refl)).symm
  | resLoan α p c β f ihp ihc ihf =>
    intro hw hlc
    simp only [Value.WellFormedL] at hw
    simp only [Value.LCv] at hlc
    obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.1
    obtain ⟨b', rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hlc.2.2.2.1
    have hp := ihp hw.2.2.1 hlc.2.1
    have hc := ihc hw.2.2.2.1 hlc.2.2.1
    have hf := ihf hw.2.2.2.2 hlc.2.2.2.2
    simp only [Value.expandFn]
    rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
    exact (Compat.resLoan rfl
      (hp.trans (hw.1.trans hc.symm))
      (hc.trans (hw.1.symm.trans (hw.2.1.trans hf.symm))) hc).trans
      (Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) (.refl)).symm
  | box v ih =>
    intro hw hlc
    simp only [Value.WellFormedL] at hw
    simp only [Value.LCv] at hlc
    simp only [Value.expandFn]
    exact .box rfl rfl (ih hw hlc)
  | adt T αs vs ih =>
    intro hw hlc
    simp only [Value.WellFormedL] at hw
    simp only [Value.LCv, Values.LCv_iff] at hlc
    simp only [Value.expandFn]
    rw [← LftVar.map_ofOpt_toFree?_of_closed hlc.1]
    refine .adt rfl rfl rfl (List.length_map ..) ?_
    intro i hi
    have hi' : i < vs.length := by simpa using hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi') (hw.2 _ (List.getElem_mem hi')) (hlc.2 _ (List.getElem_mem hi'))
  | cons T n ts vs iht ihv =>
    intro hw hlc
    have hwf := Value.WellFormedL.cons_iff.mp hw
    simp only [Value.LCv, Values.LCv_iff] at hlc
    simp only [Value.expandFn]
    apply cons_fields_compat' hw (List.length_map ..)
    intro i hi
    have hi' : i < vs.length := by simpa using hi
    simpa only [List.getElem_map] using
      ihv _ (List.getElem_mem hi') (hwf.2.2 _ (List.getElem_mem hi')) (hlc _ (List.getElem_mem hi'))
  | ifThenElse s left right ihl ihr =>
    intro hw hlc
    simp only [Value.WellFormedL] at hw
    simp only [Value.LCv] at hlc
    have hl := ihl hw.2.1 hlc.1
    have hr := ihr hw.2.2 hlc.2
    by_cases hs : symbol = s
    · subst s
      cases b with
      | false =>
          simp only [Value.expandFn, ↓reduceIte, Bool.false_eq_true]
          exact hr.trans (Compat.ifThenElse rfl hw.1 (.refl)).symm
      | true =>
          simp only [Value.expandFn, ↓reduceIte]
          exact hl.trans (Compat.ifThenElse rfl (.refl) hw.1.symm).symm
    · simp only [Value.expandFn, hs, ↓reduceIte]
      exact .ifThenElse rfl
        (hl.trans (Compat.ifThenElse rfl (.refl) hw.1.symm).symm)
        (hr.trans (Compat.ifThenElse rfl hw.1 (.refl)).symm)

/-- Simplification only changes symbolic guards: it preserves layout. -/
theorem Value.compat_expand {D : DeclCtx} {Δ : TyVarCtx}
    (symbol : SymbolId) (b : Bool) (v : Value) (hw : v.WellFormed D Δ) :
    Compat D (v.expandFn symbol b) v :=
  Value.compat_expandRec symbol b v hw.toL (Value.ClosedIn.toLCv hw.closed)


theorem Compat.expandFn {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (s : SymbolId) (b : Bool) (hv : v.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (h : Compat D v w) : Compat D (v.expandFn s b) (w.expandFn s b) :=
  (Value.compat_expand s b v hv).trans (h.trans (Value.compat_expand s b w hw).symm)


/-- **Simplification preserves shared subtyping** between structurally
    well-formed types closed outside their layout annotations. -/
theorem SharedSubtype.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value} (s : SymbolId) (b : Bool)
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormedL D Δ) (hcv : v.Closed) :
    SharedSubtype D Δ Γ (v.expandFn s b) (w.expandFn s b) :=
  h.expand_of_compat hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) hw hcv

/-- **Simplification preserves subtyping** between structurally well-formed
    types closed outside their layout annotations. -/
theorem Subtype.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value} (s : SymbolId) (b : Bool)
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormedL D Δ) (hcv : v.Closed) :
    Subtype D Δ Γ Α (v.expandFn s b) (w.expandFn s b) :=
  h.expand_of_compat hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) hw hcv

/-- **Simplification preserves forgettability** of structurally well-formed
    types closed outside their layout annotations. -/
theorem Forgettable.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (s : SymbolId) (b : Bool)
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.Closed) :
    Forgettable D Δ Γ Α inside (v.expandFn s b) :=
  h.expand_of_compat hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) hw hc

/-- Field types instantiated at simplified arguments are subtypes, both ways, of
    the simplified field types. -/
theorem TypeDecl.fieldTypes_expand_subtypes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value} (s : SymbolId) (b : Bool)
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α ((T_d.fieldTypes n αs τs)[k].expandFn s b)
        ((T_d.fieldTypes n αs (τs.map (Value.expandFn s b)))[k]'(by
          simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)) ∧
      Subtype D Δ Γ Α ((T_d.fieldTypes n αs (τs.map (Value.expandFn s b)))[k]'(by
          simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk))
        ((T_d.fieldTypes n αs τs)[k].expandFn s b) :=
  namespace_field_subtypes hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm)
    hd hw.closed hw.toL hn k hk Γ Α

/-- `TypeDecl.fieldTypes_expand_subtypes` for type arguments that are only
    structurally well formed and closed. -/
theorem TypeDecl.fieldTypes_expand_subtypesRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value} (s : SymbolId) (b : Bool)
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hτs : ∀ τ ∈ τs, τ.Closed)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α ((T_d.fieldTypes n αs τs)[k].expandFn s b)
        ((T_d.fieldTypes n αs (τs.map (Value.expandFn s b)))[k]'(by
          simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)) :=
  (namespace_field_subtypes hD (fun hw hlc => (Value.compat_expandRec s b _ hw hlc).symm) hd
    ⟨fun α hα => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
      exact LftVar.LC_ofOpt [] a, Values.LC_iff.mpr hτs⟩ hw hn k hk Γ Α).1

end BorrowCheck.BC
