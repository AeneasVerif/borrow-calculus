module

public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.HR.ClosedRec
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.Tactics.LCv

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

/-- Namespace substitution keeps a value locally closed. -/
theorem Value.closedIn_substSymbols (ρ : SymbolId → SymbolId) (τ : Value) :
    ∀ A, τ.ClosedIn A → (τ.substSymbols ρ).ClosedIn A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ A, τ.ClosedIn A → (τ.substSymbols ρ).ClosedIn A)
    (motive_2 := fun vs => ∀ A, Values.ClosedIn A vs →
      Values.ClosedIn A (vs.map (Value.substSymbols ρ)))
    (t := τ)
  case lit => intro _ A _; simp only [Value.substSymbols, Value.ClosedIn]
  case var => intro _ A _; simp only [Value.substSymbols, Value.ClosedIn]
  case symbolic => intro _ _ A _; simp only [Value.substSymbols, Value.ClosedIn]
  case tuple =>
    intro vs ih A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow =>
    intro α v ih A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case mutLoan =>
    intro α v ih A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case shrLoan =>
    intro α v ih A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ⟨h.1, ihp A h.2.1, h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2.1, h.2.2.2.1, ihf A h.2.2.2.2⟩
  case box =>
    intro v ih A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ih A h
  case adt =>
    intro T αs vs ih A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case cons =>
    intro T n vs ws _ ihw A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ⟨h.1, ihw A h.2⟩
  case bot =>
    intro v _ A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact h
  case fnPtr =>
    intro n C vs v ihs ih A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ⟨h.1, ihs (n :: A) h.2.1, ih (n :: A) h.2.2⟩
  case ifThenElse =>
    intro s v w ihv ihw A h
    simp only [Value.substSymbols, Value.ClosedIn] at h ⊢
    exact ⟨ihv A h.1, ihw A h.2⟩
  case nil => intro _ h; exact h
  case cons =>
    intro v vs ih ihs A h
    simp only [List.map_cons, Values.ClosedIn] at h ⊢
    exact ⟨ih A h.1, ihs A h.2⟩

private theorem SubstWfOk.shiftLft {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs : List Value} {ρ : SymbolId → SymbolId}
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ))) (c : Nat) :
    SubstWfOk D T_d Δ (τs.map (Value.shiftLft c))
      ((τs.map (Value.shiftLft c)).map (Value.substSymbols ρ)) := by
  have hcomm : (τs.map (Value.shiftLft c)).map (Value.substSymbols ρ) =
      (τs.map (Value.substSymbols ρ)).map (Value.shiftLft c) := by
    simp only [List.map_map, Function.comp_def, Value.substSymbols_shiftLft]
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

theorem SubstWfOk.compat {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Value} (hok : SubstWfOk D T_d Δ τs τs') {αs : List (Option Lifetime)}
    {τ : Value} (hwf : τ.WellFormedL D T_d.boundTyVarCtx) (hτc : τ.Closed) :
    Compat D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs.map LftVar.ofOpt) τs') :=
  Compat.ofShapeRec
    (Value.WellFormedL.substDecl hok.decls τ _ τs hok.len hok.args hwf hok.closed hτc)
    (Value.WellFormedL.substDecl hok.decls τ _ τs' hok.len' hok.args' hwf hok.closed' hτc)
    (Value.LC_substDecl τ [] _ τs hτc (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
      (Values.LC_iff.mpr hok.closed))
    (Value.LC_substDecl τ [] _ τs' hτc (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
      (Values.LC_iff.mpr hok.closed'))
    (Value.shape_substDecl hok.shape τ)

/-- Renaming symbols commutes with mapping the optional free lifetimes. -/
theorem Value.substSymbols_mapOptLifetimes (σ : SymbolId → SymbolId)
    (g : Option Lifetime → Option Lifetime) (v : Value) :
    (v.mapOptLifetimes g).substSymbols σ = (v.substSymbols σ).mapOptLifetimes g := by
  induction v using Value.induct with
  | lit => simp only [Value.mapOptLifetimes, Value.substSymbols]
  | var => simp only [Value.mapOptLifetimes, Value.substSymbols]
  | tuple vs ih =>
      simp only [Value.mapOptLifetimes, Value.substSymbols, List.map_map, Value.tuple.injEq]
      exact List.map_congr_left fun v hv => ih v hv
  | mutBorrow α p c ihp ihc => simp only [Value.mapOptLifetimes, Value.substSymbols, ihp, ihc]
  | shrBorrow α v ih => simp only [Value.mapOptLifetimes, Value.substSymbols, ih]
  | mutLoan α v ih => simp only [Value.mapOptLifetimes, Value.substSymbols, ih]
  | shrLoan α v ih => simp only [Value.mapOptLifetimes, Value.substSymbols, ih]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, Value.substSymbols, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.substSymbols, ihp, ihc, ihf]
  | box v ih => simp only [Value.mapOptLifetimes, Value.substSymbols, ih]
  | adt T αs vs ih =>
      simp only [Value.mapOptLifetimes, Value.substSymbols, List.map_map, Value.adt.injEq,
        true_and]
      exact List.map_congr_left fun v hv => ih v hv
  | cons T n ts vs iht ihv =>
      simp only [Value.mapOptLifetimes, Value.substSymbols, List.map_map, Value.cons.injEq,
        true_and]
      exact List.map_congr_left fun v hv => ihv v hv
  | bot v _ => simp only [Value.mapOptLifetimes, Value.substSymbols]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.substSymbols, List.map_map, Value.fnPtr.injEq,
        true_and, ih]
      exact ⟨List.map_congr_left fun v hv => ihs v hv, trivial⟩
  | symbolic s l => simp only [Value.mapOptLifetimes, Value.substSymbols]
  | ifThenElse s a b iha ihb => simp only [Value.mapOptLifetimes, Value.substSymbols, iha, ihb]

/-- Namespace substitution commutes with declaration instantiation up to
    compatible layout annotations, not as literal equality. -/
theorem Value.substDecl_substSymbols_layoutEquivalent
    {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (ρ : SymbolId → SymbolId)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)))
    {τ : Value} (hw : τ.WellFormedL D T_d.boundTyVarCtx) (hc : τ.Closed)
    (hs : τ.symbols = ∅) :
    LayoutEquivalent D ((τ.substDecl T_d (αs.map LftVar.ofOpt) τs).substSymbols ρ)
      (τ.substDecl T_d (αs.map LftVar.ofOpt) (τs.map (Value.substSymbols ρ))) := by
  suffices key : ∀ τ : Value, ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Value),
      SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)) →
      τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed → τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d (αs.map LftVar.ofOpt) τs).substSymbols ρ)
        (τ.substDecl T_d (αs.map LftVar.ofOpt) (τs.map (Value.substSymbols ρ))) from
    key τ T_d αs τs hok hw hc hs
  intro τ
  refine Value.induct_open (motive := fun τ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Value),
      SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)) →
      τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed → τ.symbols = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d (αs.map LftVar.ofOpt) τs).substSymbols ρ)
        (τ.substDecl T_d (αs.map LftVar.ofOpt) (τs.map (Value.substSymbols ρ))))
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt
    ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
  case lit =>
    intro l T_d αs τs hok hw hc hs
    simp only [Value.substDecl, Value.substSymbols]
    exact .refl rfl
  case var =>
    intro a T_d αs τs hok hw hc hs
    simp only [Value.substDecl, tyArg_substSymbols]
    exact .refl rfl
  case symbolic =>
    intro s l T_d αs τs hok hw hc hs
    simp [Value.symbols] at hs
  case tuple =>
    intro vs ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.substDecl, Value.substSymbols]
    refine .tuple rfl rfl (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) _ _ _ hok (hw _ (List.getElem_mem hi))
        (hc _ (List.getElem_mem hi)) (symbols_empty_of_mem hs (List.getElem_mem hi))
  case mutBorrow =>
    intro α p c ihp ihc T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl, Value.substSymbols]
    exact .mutBorrow rfl rfl (ihp _ _ _ hok hw.2.1 hc.2.1 hs.1) (ihc _ _ _ hok hw.2.2 hc.2.2 hs.2)
  case shrBorrow =>
    intro α v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl, Value.substSymbols]
    exact .shrBorrow rfl rfl (ih _ _ _ hok hw hc.2 hs)
  case mutLoan =>
    intro α v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl, Value.substSymbols]
    exact .mutLoan rfl rfl (ih _ _ _ hok hw hc.2 hs)
  case shrLoan =>
    intro α v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl, Value.substSymbols]
    exact .shrLoan rfl rfl (ih _ _ _ hok hw hc.2 hs)
  case resBorrow =>
    intro α p β f ihp ihf T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl, Value.substSymbols]
    exact .resBorrow rfl rfl (ihp _ _ _ hok hw.2.1 hc.2.1 hs.1)
      (ihf _ _ _ hok hw.2.2 hc.2.2.2 hs.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.symbols, Finset.union_eq_empty] at hs
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl, Value.substSymbols]
    exact .resLoan rfl rfl (ihp _ _ _ hok hw.2.2.1 hc.2.1 hs.1.1)
      (ihc _ _ _ hok hw.2.2.2.1 hc.2.2.1 hs.1.2) (ihf _ _ _ hok hw.2.2.2.2 hc.2.2.2.2 hs.2)
  case box =>
    intro v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl, Value.substSymbols]
    exact .box rfl rfl (ih _ _ _ hok hw hc hs)
  case adt =>
    intro T βs vs ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    obtain ⟨⟨U_d, hd, hα, hτ⟩, hw⟩ := hw
    simp only [Value.substDecl, Value.substSymbols]
    refine .adt rfl rfl hd (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) _ _ _ hok (hw _ (List.getElem_mem hi))
        (hc.2 _ (List.getElem_mem hi)) (symbols_empty_of_mem hs (List.getElem_mem hi))
  case cons =>
    intro T n vs ws ihv ihw T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Value.symbols] at hs
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.substDecl, Value.substSymbols]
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
    simp only [Value.substDecl, Value.substSymbols]
    exact .bot rfl rfl (hok.compat hw hc)
  case fnPtr =>
    intro n C vs w _ _ ihopen T_d αs τs hok hw hc hs
    obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
      (T_d.boundLifetimes ∪ (Value.fnPtr n C vs w).fullLifetimes ∪
        (((Value.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt) τs).substSymbols
          ρ).fullLifetimes ∪
        ((Value.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt)
          (τs.map (Value.substSymbols ρ))).fullLifetimes) n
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
    have hok' : SubstWfOk D (T_d.extendLfts ηs) Δ τs (τs.map (Value.substSymbols ρ)) :=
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
    simp only [Value.substDecl, Value.substSymbols] at hfr'
    simp only [Value.substDecl, Value.substSymbols]
    refine Value.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
      (fun a ha hm => ?_) (fun i hi => ?_) ?_
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hfr' a ha (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      · exact hfr' a ha (Finset.mem_union_right _ hm)
    · have hi' : i < vs.length := by simpa using hi
      have hm := List.getElem_mem hi'
      simp only [List.getElem_map]
      rw [← Value.substSymbols_openBody,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs hok.closed,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs hok.closed']
      exact (ihopen 0 (ηs.map some)).1 _ hm (T_d.extendLfts ηs) (T_d.padArgs αs ηs) τs hok'
        (hwo.2.1 _ hm) (Value.LC_openBody hβs (hcl.2.1 _ hm)) (hso _ (Or.inl hm))
    · rw [← Value.substSymbols_openBody,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs hok.closed,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs hok.closed']
      exact (ihopen 0 (ηs.map some)).2 (T_d.extendLfts ηs) (T_d.padArgs αs ηs) τs hok'
        hwo.2.2 (Value.LC_openBody hβs hcl.2.2) (hso _ (Or.inr rfl))
  case ifThenElse =>
    intro s v w ihv ihw T_d αs τs hok hw hc hs
    simp [Value.symbols] at hs

theorem TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value} {n : Nat}
    (ρ : SymbolId → SymbolId)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length) :
    Value.LayoutEquivalent D ((T_d.fieldTypes n αs τs)[k].substSymbols ρ)
      ((T_d.fieldTypes n αs (τs.map (Value.substSymbols ρ)))[k]'(by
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
    Value.substDecl_substSymbols_layoutEquivalent ρ hok hw.toLayoutBound.toL hw.closed hs'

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

theorem Value.LCv.substSymbols (σ : SymbolId → SymbolId) {τ : Value}
    (h : τ.LCv A) : (τ.substSymbols σ).LCv A :=
  Value.LCv_substSymbols' σ τ A h

/-- Eliminating an induction hypothesis of a split recursor at a mode index that is not a
    constructor, into a statement indexed by the mode. -/
private theorem SubtypeMode.casesOn_elimSym {Q : SubtypeMode → Prop} {M : SubtypeMode}
    {x : Q M} {pr : Q .regular → Prop} {ps : Q .shared → Prop} {pf : Q .fnptr → Prop}
    {R : SubtypeMode → Prop}
    (h : SubtypeMode.casesOn (motive := fun a => Q a → Prop) M pr ps pf x)
    (hr : ∀ x, pr x → R .regular) (hs : ∀ x, ps x → R .shared)
    (hf : ∀ x, pf x → R .fnptr) : R M := by
  cases M with
  | regular => exact hr x h
  | shared => exact hs x h
  | fnptr => exact hf x h

section NamespaceTransport

variable {D : DeclCtx} {ρ : SymbolId → SymbolId}
  (hD : D.WellFormed)
  (hρ : ∀ {Δ : TyVarCtx} {τ : Value},
    τ.WellFormedL D Δ → τ.LCv [] → Compat D τ (τ.substSymbols ρ))

include hD hρ

private theorem namespace_wellFormedL {Δ : TyVarCtx} {τ : Value}
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed) : (τ.substSymbols ρ).WellFormedL D Δ :=
  (Compat.wellFormedL_iff hD (hρ hw (Value.ClosedIn.toLCv hc)) hc).mp hw

omit hD in
private theorem namespace_compat {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ)
    (hc : Compat D v w)
    (hlv : v.LCv [] := by lcv_close) (hlw : w.LCv [] := by lcv_close) : Compat D (v.substSymbols ρ) (w.substSymbols ρ) :=
  (hρ hv hlv).symm.trans (hc.trans (hρ hw hlw))

private theorem namespace_substWfOk {Δ : TyVarCtx} {T_d : TypeDecl}
    {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormedL D Δ) (hc : ∀ τ ∈ τs, τ.Closed) :
    SubstWfOk D T_d Δ τs (τs.map (Value.substSymbols ρ)) := by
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
    exact Value.closedIn_substSymbols ρ v [] (hc v hv)


private theorem namespace_field_subtypes {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d) (hlc : (Value.adt T (αs.map LftVar.ofOpt) τs).ClosedIn [])
    (hwr : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode := .regular) :
    let v := (T_d.fieldTypes n αs τs)[k].substSymbols ρ
    let w := (T_d.fieldTypes n αs (τs.map (Value.substSymbols ρ)))[k]'(by
      simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)
    SubtypeM D Δ Γ Α m v w ∧ SubtypeM D Δ Γ Α m w v := by
  have hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedLayout D Δ := hwr.toLayout hlc
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs, -⟩ := Value.WellFormedLayout.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ (fun v hv => (hargs v hv).toL)
    (fun v hv => (hargs v hv).closed _)
  have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd hw k hk
  have hw' : (Value.adt T (αs.map LftVar.ofOpt) (τs.map (Value.substSymbols ρ))).WellFormedL D Δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hk' : k < (T_d.fieldTypes n αs (τs.map (Value.substSymbols ρ))).length := by
    simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
  have hcl' : Values.ClosedIn [] (τs.map (Value.substSymbols ρ)) := Values.LC_iff.mpr hok.closed'
  have hfield' := TypeDecl.fieldTypes_wellFormedL hD hd hw' k hk' hcl'
  have hv := hfield.substSymbols ρ
  exact (TypeDecl.fieldTypes_substSymbols_layoutEquivalent ρ hok hd hn k hk).subtypeRecCS
    hD m Δ Γ Α hv.closed (TypeDecl.fieldTypes_getElem_closed hD hd hcl' k hk') hv.toL hfield'

omit hD hρ in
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
private theorem subtypeBlock_substSymbols {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v w : Value}, SharedSubtype D Δ Γ v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      SharedSubtype D Δ Γ ((v.sanitize []).substSymbols ρ) ((w.sanitize []).substSymbols ρ)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, Subtype D Δ Γ Α v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      Subtype D Δ Γ Α ((v.sanitize []).substSymbols ρ)
        ((w.sanitize []).substSymbols ρ)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, SubtypeM D Δ Γ Α .fnptr v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      SubtypeM D Δ Γ Α .fnptr ((v.sanitize []).substSymbols ρ)
        ((w.sanitize []).substSymbols ρ)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.Closed →
      Forgettable D Δ Γ Α inside
        ((v.sanitize []).substSymbols ρ)) := by
  refine subtypeBlock_closedRecD (Δ := Δ) hD
      (fun Γ v w => SharedSubtype D Δ Γ (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ p v w => SharedSubtypeV D Δ Γ p (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ Α v w => Subtype D Δ Γ Α (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ p v w => SubtypeV D Δ Γ p (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ Α v w => SubtypeM D Δ Γ Α .fnptr (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ p v w => SubtypeMV D Δ Γ .fnptr p (v.substSymbols ρ) (w.substSymbols ρ))
      (fun Γ Α inside v => Forgettable D Δ Γ Α inside (v.substSymbols ρ))
      (fun _ _ _ _ _ _ _ h₀ h₁ => .transRule h₀ h₁)
      (fun _ _ _ _ _ _ _ h₀ h₁ => .transRule h₀ h₁)
      (fun _ _ _ _ _ _ _ h₀ h₁ => .transRule h₀ h₁)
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
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | int τ_int n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
  case sMutBorrow =>
    intro Γ _ v w α β p p' c c' he₀ he₁ hl _ _ ihp ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .mutBorrow rfl rfl hl (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1)
      (ih hw.2.2 hw'.2.2 hc.2.2 hc'.2.2).of_empty_alpha
  case sShrBorrow =>
    intro Γ _ v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .shrBorrow rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case sMutLoan =>
    intro Γ _ v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case sShrLoan =>
    intro Γ _ v w α β τ τ' he₀ he₁ _ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact SubtypeM.shrLoan_shared (ih hw hw' hc.2 hc'.2)
  case sResBorrow =>
    intro Γ _ v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ _ _ ih ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1 hc.2.1 hc'.2.1).of_empty_alpha
      (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case sResBorrowActivate =>
    intro Γ _ v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowActivate rfl rfl (by decide) hd
  case sResBorrowRight =>
    intro Γ _ v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowRight rfl rfl
  case sSharedResLoan =>
    intro Γ _ v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .sharedResLoan rfl rfl rfl hl₀ hl₁
      (namespace_compat hρ hw.2.2.1 hw'.2.2.1 hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1).of_empty_alpha
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case sSharedResLoanActivate =>
    intro Γ _ v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.substSymbols]
    exact .sharedResLoanActivate rfl rfl rfl hd
      (namespace_compat hρ hw.2.2.1 hw.2.2.2.1 hpc)
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf)
  case sResLoanDeadRight =>
    intro Γ _ v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.substSymbols]
    exact .resLoanDeadRight rfl rfl (by decide) hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case sBox =>
    intro Γ _ v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .box rfl rfl (ih hw hw' hc hc')
  case sTuple =>
    intro Γ _ v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case sSharedBot =>
    intro Γ _ v w τ τ_p he₀ he₁ hcp hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .sharedBotOld rfl rfl rfl ((hρ hw (by lcv_close)).symm.trans hcp)
  case sSharedMutBorrowDeadRight =>
    intro Γ _ v w α τ_0 τ_p τ_c he₀ he₁ hd hcb hw hw' hc hc'
    subst he₀; subst he₁
    have hρw := hρ hw' (by lcv_close)
    simp only [Value.substSymbols] at hρw ⊢
    exact .sharedMutBorrowDeadRightOld rfl rfl rfl hd ((hρ hw (by lcv_close)).symm.trans (hcb.trans hρw))
  case sSharedShrBorrowDeadRight =>
    intro Γ _ v w α τ_0 τ he₀ he₁ hd hcb hw hw' hc hc'
    subst he₀; subst he₁
    have hρw := hρ hw' (by lcv_close)
    simp only [Value.substSymbols] at hρw ⊢
    exact .sharedShrBorrowDeadRightOld rfl rfl rfl hd ((hρ hw (by lcv_close)).symm.trans (hcb.trans hρw))
  case sMutLoanDeadLeft =>
    intro Γ _ v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.substSymbols]
    exact .mutLoanDeadLeftOld rfl rfl (by decide) hd (ih hw hw' hc.2 hc')
  case sSharedShrLoanLeft =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.substSymbols]
    exact .sharedShrLoanLeftOld rfl rfl rfl (ih hw hw' hc.2 hc')
  case sSharedMutLoanRight =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.substSymbols]
    exact .sharedMutLoanRightOld rfl rfl rfl (ih hw hw' hc hc'.2)
  case sMutLoanRight =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.substSymbols]
    exact .mutLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case sShrLoanRight =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.substSymbols]
    exact .shrLoanRightOld rfl rfl (ih hw hw' hc hc'.2).of_empty_alpha
  case sAdt =>
    intro Γ _ v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .adtOld rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact SubtypeMode.casesOn_elimSym (R := fun a => SubtypeMV D Δ Γ a _ _ _)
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
    simp only [Value.substSymbols]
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
    have hvals := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.substSymbols]
    refine .consAdtOld rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))) (by lcv_close))
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ ∅ .shared).1
      have hshared := hbridge
      simpa only [List.getElem_map] using SubtypeM.transRule hren hshared
  case sAdtStruct =>
    intro Γ _ v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar
      hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hvals := (Value.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.substSymbols]
    refine .adtStructOld rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (by lcv_close)).symm.trans (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ ∅ .shared).2
      have hfield' := (hbridge.wellFormedL_iff hD).mpr
        (namespace_wellFormedL hD hρ hfield.toL hfield.closed)
      have hshared := hbridge
      simpa only [List.getElem_map] using SubtypeM.transRule hshared hren
  case sSymbolicElim =>
    intro Γ _ v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .symbolicElim rfl rfl (by decide)
  case sSymbolicSubtype =>
    intro Γ _ v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .symbolicSubtype rfl rfl (by decide) (ht.shared_change_alpha ∅)
  case sIfThenElse =>
    intro Γ _ v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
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
    intro Γ Γ_fb Γ' Γ₃ _ v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen hfr
      hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hs h ihs ih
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
    refine .fnPtrOld (n := n) (n' := n') (C := C) (C' := C') (τs := τs.map (Value.substSymbols ρ))
      (τs' := τs'.map (Value.substSymbols ρ)) (τ := τ.substSymbols ρ) (τ' := τ'.substSymbols ρ)
      ?_ rfl ?_ ?_ (by simpa only [List.length_map] using hlen) ?_ hC'cl hΓ' ?_ hΓ₃ hιlen hιlive
      hCcl hsat ?_ ?_
    · rw [Value.lifetimes_substSymbols, Value.lifetimes_substSymbols]
      exact hγ
    · unfold Value.replaceDead; rw [← Value.substSymbols_mapOptLifetimes, hv₀]
      simp only [Value.substSymbols]
    · unfold Value.replaceDead; rw [← Value.substSymbols_mapOptLifetimes, hv₁]
      simp only [Value.substSymbols]
    · rw [Value.lifetimes_substSymbols, Value.lifetimes_substSymbols]
      exact hfr
    · rw [Value.lifetimes_substSymbols, Value.lifetimes_substSymbols]
      exact hδ
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, ← Value.substSymbols_openBody ρ]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Value.LC_openBody hβ (hcm'.2.1 _ (List.getElem_mem hk')))
        (Value.LC_openBody hι (hcm.2.1 _ (List.getElem_mem hk)))
    · simp only [← Value.substSymbols_openBody ρ]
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
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | int τ_int n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc₀ ihp ihc hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case shrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ihs hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .shrBorrow rfl rfl hl (ihs hw hw' hc.2 hc'.2)
  case mutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case shrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .shrLoanOld rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case resBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1) (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case resBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowActivate rfl rfl (by decide) hd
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
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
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
      (by simp only [Value.ClosedIn]; exact ⟨hc.1, hc.2.1, hc.2.2.1⟩)
    simp only [Value.substSymbols] at hf' ⊢
    exact .resLoanActivate rfl rfl (by decide) hd
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf) hf'
  case resLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.substSymbols]
    exact .resLoanDeadRight rfl rfl (by decide) hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case shrLoanSubsumed =>
    intro Γ Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.substSymbols]
    exact .shrLoanSubsumedOld rfl rfl (by decide) hmem hl (ih hw hw' hc.2 hc')
  case box =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .box rfl rfl (ih hw hw' hc hc')
  case tuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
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
    exact .botOld rfl rfl (ih hw hc) (hcb.trans (hρ hw (by lcv_close))) nofun
  case mutBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ_p τ_c he₀ he₁ hd hf hpc hcb ih hw hw' hc hc'
    subst he₀; subst he₁
    have hw'' := namespace_wellFormedL hD hρ hw' hc'
    have hρw := hρ hw' (by lcv_close)
    simp only [Value.substSymbols] at hw'' hρw ⊢
    exact .mutBorrowDeadRightOld rfl rfl (by decide) hd (ih hw hc)
      (Value.WellFormedL.mutBorrow_iff.mp hw'').1
      ((hρ hw (by lcv_close)).symm.trans (hcb.trans hρw))
  case shrBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ he₀ he₁ hd hf hcb ih hw hw' hc hc'
    subst he₀; subst he₁
    have hρw := hρ hw' (by lcv_close)
    simp only [Value.substSymbols] at hρw ⊢
    exact .shrBorrowDeadRightOld rfl rfl (by decide) hd (ih hw hc)
      ((hρ hw (by lcv_close)).symm.trans (hcb.trans hρw))
  case mutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.substSymbols]
    exact .mutLoanDeadLeftOld rfl rfl (by decide) hd (ih hw hw' hc.2 hc')
  case shrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.substSymbols]
    exact .shrLoanDeadLeftOld rfl rfl (by decide) hd (ih hw hw' hc.2 hc')
  case mutLoanRightForget =>
    intro Γ Α v w α τ τ' he₀ he₁ ht hf iht ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.substSymbols]
    exact .mutLoanRightForgetOld rfl rfl (by decide) (iht hw hw' hc hc'.2) (ihf hw hc)
  case mutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.substSymbols]
    exact .mutLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case shrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.substSymbols]
    exact .shrLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case adt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .adtOld rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact SubtypeMode.casesOn_elimSym (R := fun a => SubtypeMV D Δ Γ a _ _ _)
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
      he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hcar hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw').2
    have hvals := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.substSymbols]
    refine .consAdtOld rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))) (by lcv_close))
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ Α).1
      simpa only [List.getElem_map] using SubtypeM.transRule hren hbridge
  case adtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hvals := (Value.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.substSymbols]
    refine .adtStructOld rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (by lcv_close)).symm.trans (ht i hi)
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
    simp only [Value.substSymbols]
    exact .symbolicElim rfl rfl (by decide)
  case symbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .symbolicSubtype rfl rfl (by decide) ht
  case ifThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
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
  case fnRefl =>
    intro Γ Α v w he hw hw' hc hc'
    subst he
    exact .refl
  case fnLiteralValue =>
    intro Γ Α v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
    | int τ_int n =>
      simp only [Literal.Val.toType, Value.substSymbols]
      exact .literalValue rfl rfl
  case fnMutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc₀ ihp ihc hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case fnShrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ihs hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .shrBorrow rfl rfl hl (ihs hw hw' hc.2 hc'.2)
  case fnMutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case fnShrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .shrLoanOld rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case fnResBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1) (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case fnResBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .resBorrowRight rfl rfl
  case fnResLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf
      ihp ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case fnBox =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
    exact .box rfl rfl (ih hw hw' hc hc')
  case fnTuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case fnBot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hcb hside ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Value.substSymbols]
    exact .botOld rfl rfl (ih hw hc) (hcb.trans (hρ hw (by lcv_close)))
      (fun _ => by
        obtain ⟨τ'', h''⟩ := hside rfl
        exact ⟨τ'', by rw [h'']; simp only [Value.substSymbols]⟩)
  case fnMutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.substSymbols]
    exact .mutLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case fnShrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Value.ClosedIn] at hc'
    simp only [Value.substSymbols]
    exact .shrLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case fnAdt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
    simp only [Value.substSymbols]
    refine .adtOld rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact SubtypeMode.casesOn_elimSym (R := fun a => SubtypeMV D Δ Γ a _ _ _)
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
    simp only [Value.substSymbols]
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
    have hvals := (Value.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact hc.2
    simp only [Value.substSymbols]
    refine .consAdtOld rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))) (by lcv_close))
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ Α .fnptr).1
      simpa only [List.getElem_map] using SubtypeM.transRule hren hbridge
  case fnAdtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Value.WellFormedL.adt_iff.mp hw).2
    have hvals := (Value.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.substSymbols]
    refine .adtStructOld rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_ (by simpa using hcar)
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (by lcv_close)).symm.trans (ht i hi)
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
      hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hs h ihs ih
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
    refine .fnPtrOld (n := n) (n' := n') (C := C) (C' := C') (τs := τs.map (Value.substSymbols ρ))
      (τs' := τs'.map (Value.substSymbols ρ)) (τ := τ.substSymbols ρ) (τ' := τ'.substSymbols ρ)
      ?_ rfl ?_ ?_ (by simpa only [List.length_map] using hlen) ?_ hC'cl hΓ' ?_ hΓ₃ hιlen hιlive
      hCcl hsat ?_ ?_
    · rw [Value.lifetimes_substSymbols, Value.lifetimes_substSymbols]
      exact hγ
    · unfold Value.replaceDead; rw [← Value.substSymbols_mapOptLifetimes, hv₀]
      simp only [Value.substSymbols]
    · unfold Value.replaceDead; rw [← Value.substSymbols_mapOptLifetimes, hv₁]
      simp only [Value.substSymbols]
    · rw [Value.lifetimes_substSymbols, Value.lifetimes_substSymbols]
      exact hfr
    · rw [Value.lifetimes_substSymbols, Value.lifetimes_substSymbols]
      exact hδ
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, ← Value.substSymbols_openBody ρ]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Value.LC_openBody hβ (hcm'.2.1 _ (List.getElem_mem hk')))
        (Value.LC_openBody hι (hcm.2.1 _ (List.getElem_mem hk)))
    · simp only [← Value.substSymbols_openBody ρ]
      exact ih hw₀ hw₀' (Value.LC_openBody hι hcm.2.2) (Value.LC_openBody hβ hcm'.2.2)
  case fnIfThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Value.ClosedIn] at hc hc'
    simp only [Value.substSymbols]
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
  case fVar =>
    intro Γ Α inside v name he hf hw hc
    subst he
    simp only [Value.substSymbols]
    exact .var rfl hf
  case fBox =>
    intro Γ Α inside v τ he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.substSymbols]
    exact .box rfl (ih hw hc)
  case fTuple =>
    intro Γ Α inside v vs he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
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
    simp only [Value.ClosedIn] at hc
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
    simp only [Value.ClosedIn] at hc
    simp only [Value.substSymbols]
    exact .mutLoan rfl (ih hw hc.2) hi
  case fShrLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    simp only [Value.substSymbols]
    exact .shrLoanOld rfl (ih hw hc.2) hi
  case fResBorrow =>
    intro Γ Α inside v α β p f he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn] at hc
    have hf' := ih
      (Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩)
      ⟨hc.2.2.1, hc.2.2.2, hc.2.1⟩
    simp only [Value.substSymbols] at hf' ⊢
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
    simp only [Value.substSymbols] at hp' hf' ⊢
    exact .resLoan rfl hp' hf'
  case fAdt =>
    intro Γ Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Value.ClosedIn, Values.LC_iff] at hc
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
    simp only [Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.substSymbols]
    refine .cons rfl hd hlenτ hn (by simpa using hlenυ) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fStruct =>
    intro Γ Α inside v T T_d αs ts fs he hd hlenα hlenτ hone hefields hf ih hw hc
    subst he; subst hefields
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Value.substSymbols]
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
    simp only [Value.ClosedIn] at hc
    simp only [Value.substSymbols]
    exact .ifThenElse rfl (ih₀ hw.2.1 hc.1) (ih₁ hw.2.2 hc.2)
  case fnPtr =>
    intro Γ Γ_fb Γ' Γ₃ Α v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen hfr
      hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hs h ihs ih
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
    refine .fnPtrOld (n := n) (n' := n') (C := C) (C' := C') (τs := τs.map (Value.substSymbols ρ))
      (τs' := τs'.map (Value.substSymbols ρ)) (τ := τ.substSymbols ρ) (τ' := τ'.substSymbols ρ)
      ?_ rfl ?_ ?_ (by simpa only [List.length_map] using hlen) ?_ hC'cl hΓ' ?_ hΓ₃ hιlen hιlive
      hCcl hsat ?_ ?_
    · rw [Value.lifetimes_substSymbols, Value.lifetimes_substSymbols]
      exact hγ
    · unfold Value.replaceDead; rw [← Value.substSymbols_mapOptLifetimes, hv₀]
      simp only [Value.substSymbols]
    · unfold Value.replaceDead; rw [← Value.substSymbols_mapOptLifetimes, hv₁]
      simp only [Value.substSymbols]
    · rw [Value.lifetimes_substSymbols, Value.lifetimes_substSymbols]
      exact hfr
    · rw [Value.lifetimes_substSymbols, Value.lifetimes_substSymbols]
      exact hδ
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, ← Value.substSymbols_openBody ρ]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Value.LC_openBody hβ (hcm'.2.1 _ (List.getElem_mem hk')))
        (Value.LC_openBody hι (hcm.2.1 _ (List.getElem_mem hk)))
    · simp only [← Value.substSymbols_openBody ρ]
      exact ih hw₀ hw₀' (Value.LC_openBody hι hcm.2.2) (Value.LC_openBody hβ hcm'.2.2)
  case fFnPtr =>
    intro Γ Α inside v n C τs τ he hw hc
    subst he
    simp only [Value.substSymbols]
    exact .fnPtr rfl

theorem SharedSubtype.substSymbols_of_compatRec
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormedL D Δ)
    (hcv : v.Closed) (hcw : w.Closed) :
    SharedSubtype D Δ Γ (v.substSymbols ρ) (w.substSymbols ρ) := by
  have hw' := (h.wellFormedL_iff hD hcv).mp hw
  have hmain := (subtypeBlock_substSymbols hD hρ).1 h hw hw' hcv hcw
  rwa [Value.sanitize_of_LC v [] hcv, Value.sanitize_of_LC w [] hcw] at hmain

theorem Subtype.substSymbols_of_compatRec
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormedL D Δ)
    (hcv : v.Closed) (hcw : w.Closed) :
    Subtype D Δ Γ Α (v.substSymbols ρ) (w.substSymbols ρ) := by
  have hw' := (h.wellFormedL_iff hD hcv).mp hw
  have hmain := (subtypeBlock_substSymbols hD hρ).2.1 h hw hw' hcv hcw
  rwa [Value.sanitize_of_LC v [] hcv, Value.sanitize_of_LC w [] hcw] at hmain

theorem Forgettable.substSymbols_of_compatRec
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.Closed) :
    Forgettable D Δ Γ Α inside (v.substSymbols ρ) := by
  have hmain := (subtypeBlock_substSymbols hD hρ).2.2.2 h hw hc
  rwa [Value.sanitize_of_LC v [] hc] at hmain

theorem Forgettable.substSymbols_of_compat
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormed D Δ) :
    Forgettable D Δ Γ Α inside (v.substSymbols ρ) :=
  h.substSymbols_of_compatRec hD hρ hw.toL hw.closed

end NamespaceTransport

end BorrowCheck.BC
