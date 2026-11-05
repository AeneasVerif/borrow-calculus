module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

@[expose] public section

namespace BorrowCheck.BC

open private BorrowCheck.LLBCA.Call.expand_eq_of_not_mem
  BorrowCheck.LLBCA.Call.expand_wellFormed
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

private theorem tyArg_layout {D : DeclCtx} (T_d : TypeDecl)
    {ts us : List Value} (hlen : ts.length = us.length)
    (hr : ∀ i (hi : i < ts.length), Value.LayoutEquivalent D ts[i] us[i])
    (a : String) :
    Value.LayoutEquivalent D ((T_d.tyArg ts a).getD (.var a))
      ((T_d.tyArg us a).getD (.var a)) := by
  unfold TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => exact .refl rfl
  | some i =>
      by_cases hi : i < ts.length
      · have hi' : i < us.length := by omega
        simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
          Option.getD_some] using hr i hi
      · have hi' : ¬ i < us.length := by omega
        simp only [List.getElem?_eq_none (Nat.le_of_not_gt hi),
          List.getElem?_eq_none (Nat.le_of_not_gt hi'), Option.getD_none]
        exact .refl rfl

theorem Value.LayoutEquivalent.shiftLft {D : DeclCtx} (hD : D.WellFormed) {v w : Value}
    (h : LayoutEquivalent D v w) (c : Nat) :
    LayoutEquivalent D (v.shiftLft c) (w.shiftLft c) := by
  induction h generalizing c with
  | refl he => exact .refl (congrArg (Value.shiftLft c) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi) c)
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .mutBorrow rfl rfl (ihp c) (ihc c)
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .shrBorrow rfl rfl (ih c)
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .mutLoan rfl rfl (ih c)
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .shrLoan rfl rfl (ih c)
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .resBorrow rfl rfl (ihp c) (ihf c)
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .resLoan rfl rfl (ihp c) (ihc c) (ihf c)
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .box rfl rfl (ih c)
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .adt rfl rfl hd (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi) c)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .cons rfl rfl (by simpa using hlent)
        (fun i hi => by
          simpa only [List.getElem_map] using (ht i (by simpa using hi)).shiftLft hD c)
        (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ih i (by simpa using hi) c)
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .bot rfl rfl (hc.shiftLft hD c)
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      exact .ifThenElse rfl rfl (iha c) (ihb c)
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Value.shiftLft]
      refine .fnPtr rfl rfl (by simpa using hlen) (fun βs hβ i hi => ?_) (fun βs hβ => ?_)
      · simp only [List.getElem_map, Value.openBody]
        rw [Value.openLft_shiftLft_succ _ _ (Nat.zero_le c),
          Value.openLft_shiftLft_succ _ _ (Nat.zero_le c)]
        exact ihs βs hβ i (by simpa using hi) (c + 1)
      · simp only [Value.openBody]
        rw [Value.openLft_shiftLft_succ _ _ (Nat.zero_le c),
          Value.openLft_shiftLft_succ _ _ (Nat.zero_le c)]
        exact ih βs hβ (c + 1)

/-- Two layout-equivalent instantiations of the type variables of `T_d`. -/
private structure LayoutArgs (D : DeclCtx) (Δ : TyVarCtx) (T_d : TypeDecl)
    (ts us : List Value) : Prop where
  len : T_d.typeVars.length = ts.length
  len' : ts.length = us.length
  args : ∀ v ∈ ts, v.WellFormedL D Δ
  args' : ∀ v ∈ us, v.WellFormedL D Δ
  closed : ∀ v ∈ ts, v.Closed
  closed' : ∀ v ∈ us, v.Closed
  shape : ts.map Value.shape = us.map Value.shape
  layout : ∀ i (hi : i < ts.length), Value.LayoutEquivalent D ts[i] us[i]

private theorem LayoutArgs.shift {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {ts us : List Value} (h : LayoutArgs D Δ T_d ts us) (hD : D.WellFormed) :
    LayoutArgs D Δ T_d (ts.map (Value.shiftLft 0)) (us.map (Value.shiftLft 0)) where
  len := by simpa only [List.length_map] using h.len
  len' := by simpa only [List.length_map] using h.len'
  args v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedL.shiftLft hD w 0 (h.args w hw)
  args' v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedL.shiftLft hD w 0 (h.args' w hw)
  closed v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [Value.shiftLft_of_LC w [] 0 (h.closed w hw) (Nat.zero_le _)]
    exact h.closed w hw
  closed' v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [Value.shiftLft_of_LC w [] 0 (h.closed' w hw) (Nat.zero_le _)]
    exact h.closed' w hw
  shape := by
    simpa only [List.map_map, Function.comp_def, Value.shape_shiftLft] using h.shape
  layout i hi := by
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using (h.layout i hi).shiftLft hD 0

private theorem LayoutArgs.compat {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ts us : List Value} (h : LayoutArgs D Δ T_d ts us)
    (hD : D.WellFormed) (v : Value) (hw : v.WellFormedL D T_d.boundTyVarCtx)
    (hv : v.Closed) :
    Compat D (v.substDecl T_d (αs.map LftVar.ofOpt) ts) (v.substDecl T_d (αs.map LftVar.ofOpt) us) :=
  Compat.ofShapeRec
    (Value.WellFormedL.substDecl hD v αs ts h.len h.args hw h.closed hv)
    (Value.WellFormedL.substDecl hD v αs us (h.len.trans h.len') h.args' hw h.closed' hv)
    (Value.Closed.substDecl_ofOpt hv (Values.LC_iff.mpr h.closed))
    (Value.Closed.substDecl_ofOpt hv (Values.LC_iff.mpr h.closed'))
    (Value.shape_substDecl h.shape v)

private theorem substDecl_layout_argsRec {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    (hD : D.WellFormed) (v : Value) :
    ∀ (αs : List (Option Lifetime)) (ts us : List Value), LayoutArgs D Δ T_d ts us →
      v.WellFormedL D T_d.boundTyVarCtx → v.Closed →
      Value.LayoutEquivalent D (v.substDecl T_d (αs.map LftVar.ofOpt) ts) (v.substDecl T_d (αs.map LftVar.ofOpt) us) := by
  suffices key : ∀ v : Value, ∀ (T_d : TypeDecl) (αs : List (Option Lifetime))
      (ts us : List Value), LayoutArgs D Δ T_d ts us → v.WellFormedL D T_d.boundTyVarCtx →
      v.Closed → Value.LayoutEquivalent D (v.substDecl T_d (αs.map LftVar.ofOpt) ts)
        (v.substDecl T_d (αs.map LftVar.ofOpt) us) from key v T_d
  intro v
  refine Value.induct_open (motive := fun v => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ts us : List Value),
      LayoutArgs D Δ T_d ts us → v.WellFormedL D T_d.boundTyVarCtx → v.Closed →
      Value.LayoutEquivalent D (v.substDecl T_d (αs.map LftVar.ofOpt) ts)
        (v.substDecl T_d (αs.map LftVar.ofOpt) us))
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt
    ?cons ?bot ?fnPtr ?symbolic ?ifThenElse v
  case lit | symbolic =>
    intros
    simp only [Value.substDecl]
    exact .refl rfl
  case var =>
    intro a T_d αs ts us ha hw hc
    simp only [Value.substDecl]
    exact tyArg_layout T_d ha.len' ha.layout a
  case tuple =>
    intro vs ih T_d αs ts us ha hw hc
    simp only [Value.WellFormedL] at hw
    simp only [Value.substDecl]
    refine .tuple rfl rfl (by simp only [List.length_map]) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi) T_d αs ts us ha (hw _ (List.getElem_mem hi)) (by lcv_close)
  case mutBorrow =>
    intro α p c ihp ihc T_d αs ts us ha hw hc
    simp only [Value.WellFormedL] at hw
    simp only [Value.substDecl]
    exact .mutBorrow rfl rfl (ihp T_d αs ts us ha hw.2.1 (by lcv_close))
      (ihc T_d αs ts us ha hw.2.2 (by lcv_close))
  case shrBorrow =>
    intro α v ih T_d αs ts us ha hw hc
    simp only [Value.WellFormedL] at hw
    simp only [Value.substDecl]
    exact .shrBorrow rfl rfl (ih T_d αs ts us ha hw (by lcv_close))
  case mutLoan =>
    intro α v ih T_d αs ts us ha hw hc
    simp only [Value.WellFormedL] at hw
    simp only [Value.substDecl]
    exact .mutLoan rfl rfl (ih T_d αs ts us ha hw (by lcv_close))
  case shrLoan =>
    intro α v ih T_d αs ts us ha hw hc
    simp only [Value.WellFormedL] at hw
    simp only [Value.substDecl]
    exact .shrLoan rfl rfl (ih T_d αs ts us ha hw (by lcv_close))
  case resBorrow =>
    intro α p β f ihp ihf T_d αs ts us ha hw hc
    simp only [Value.WellFormedL] at hw
    simp only [Value.substDecl]
    exact .resBorrow rfl rfl (ihp T_d αs ts us ha hw.2.1 (by lcv_close))
      (ihf T_d αs ts us ha hw.2.2 (by lcv_close))
  case resLoan =>
    intro α p c β f ihp ihc ihf T_d αs ts us ha hw hc
    simp only [Value.WellFormedL] at hw
    simp only [Value.substDecl]
    exact .resLoan rfl rfl (ihp T_d αs ts us ha hw.2.2.1 (by lcv_close))
      (ihc T_d αs ts us ha hw.2.2.2.1 (by lcv_close)) (ihf T_d αs ts us ha hw.2.2.2.2 (by lcv_close))
  case box =>
    intro v ih T_d αs ts us ha hw hc
    simp only [Value.WellFormedL] at hw
    simp only [Value.substDecl]
    exact .box rfl rfl (ih T_d αs ts us ha hw (by lcv_close))
  case adt =>
    intro T βs vs ih T_d αs ts us ha hw hc
    obtain ⟨⟨T_d', hd, hα, hτ⟩, hargs⟩ := Value.WellFormedL.adt_iff.mp hw
    simp only [Value.substDecl]
    refine .adt rfl rfl hd (by simp only [List.length_map]) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi) T_d αs ts us ha (hargs _ (List.getElem_mem hi)) (by lcv_close)
  case cons =>
    intro T n vs fs ihv ihf T_d αs ts us ha hw hc
    obtain ⟨hvs, hdecl, hfs⟩ := Value.WellFormedL.cons_iff.mp hw
    simp only [Value.substDecl]
    refine .cons rfl rfl (by simp only [List.length_map]) ?_
      (by simp only [List.length_map]) ?_
    · intro i hi
      simp only [List.length_map] at hi
      have hw := hvs _ (List.getElem_mem hi)
      simpa only [List.getElem_map] using
        ha.compat hD _ hw (by lcv_close)
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihf _ (List.getElem_mem hi) T_d αs ts us ha (hfs _ (List.getElem_mem hi)) (by lcv_close)
  case bot =>
    intro v ih T_d αs ts us ha hw hc
    simp only [Value.WellFormedL] at hw
    simp only [Value.substDecl]
    exact .bot rfl rfl (ha.compat hD _ hw (by lcv_close))
  case ifThenElse =>
    intro s left right ihl ihr T_d αs ts us ha hw hc
    simp only [Value.WellFormedL] at hw
    simp only [Value.substDecl]
    exact .ifThenElse rfl rfl (ihl T_d αs ts us ha hw.2.1 (by lcv_close))
      (ihr T_d αs ts us ha hw.2.2 (by lcv_close))
  case fnPtr =>
    intro n C vs w _ _ ihopen T_d αs ts us ha hw hc
    obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
      (T_d.boundLifetimes ∪ (Value.fnPtr n C vs w).allLifetimes ∪
        ((Value.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt) ts).allLifetimes ∪
        ((Value.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt) us).allLifetimes) n
    have hT : ∀ β ∈ ηs, β ∉ T_d.boundLifetimes := fun β hβ hm =>
      hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
    have hcomp : ∀ x, (x ∈ vs ∨ x = w) → ∀ β ∈ ηs, β ∉ x.allLifetimes := by
      intro x hx β hβ hm
      refine hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ?_)))
      simp only [Value.allLifetimes, Finset.mem_union]
      rcases hx with hx | rfl
      · exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes hx hm))
      · exact Or.inr hm
    have hβs : (ηs.map some).length = n := by simpa using hlenη
    have hwo := Value.WellFormedL.fnPtr_open hD hw hc (ηs.map some) hβs
    have hcl := hc
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcl
    have ha' : LayoutArgs D Δ (T_d.extendLfts ηs) ts us :=
      ⟨ha.len, ha.len', ha.args, ha.args', ha.closed, ha.closed', ha.shape, ha.layout⟩
    have hfr' := hfr
    simp only [Value.substDecl] at hfr'
    simp only [Value.substDecl]
    refine Value.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
      (fun a ha hm => ?_) (fun i hi => ?_) ?_
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hfr' a ha (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      · exact hfr' a ha (Finset.mem_union_right _ hm)
    · have hi' : i < vs.length := by simpa using hi
      have hm := List.getElem_mem hi'
      simp only [List.getElem_map]
      rw [Value.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs ha.closed,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs ha.closed']
      exact (ihopen 0 (ηs.map some)).1 _ hm (T_d.extendLfts ηs) (T_d.padArgs αs ηs) ts us ha'
        (hwo.2.1 _ hm) (Value.LC_openBody hβs (hcl.2.1 _ hm))
    · rw [Value.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs ha.closed,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs ha.closed']
      exact (ihopen 0 (ηs.map some)).2 (T_d.extendLfts ηs) (T_d.padArgs αs ηs) ts us ha'
        hwo.2.2 (Value.LC_openBody hβs hcl.2.2)


theorem Value.substDecl_layout_args
    {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ts us : List Value}
    (hD : D.WellFormed) (hlen : T_d.typeVars.length = ts.length)
    (hlen' : ts.length = us.length)
    (ht : ∀ v ∈ ts, v.WellFormedV D Δ)
    (hu : ∀ v ∈ us, v.WellFormedL D Δ)
    (hr : ∀ i (hi : i < ts.length), LayoutEquivalent D ts[i] us[i]) :
    ∀ v : Value, v.WellFormedLayout D T_d.boundTyVarCtx →
      LayoutEquivalent D (v.substDecl T_d (αs.map LftVar.ofOpt) ts) (v.substDecl T_d (αs.map LftVar.ofOpt) us) := by
  have hshape : ts.map Value.shape = us.map Value.shape := by
    apply List.ext_getElem (by simpa only [List.length_map] using hlen')
    intro i hi hi'
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact ((hr i hi).symm.compatV hD (hu _ (List.getElem_mem (hlen' ▸ hi)))
      (ht _ (List.getElem_mem hi))).symm.toShape
  intro v hv
  have hcu : ∀ w ∈ us, w.Closed := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ((hr i (hlen' ▸ hi)).closed_iff hD).mp (ht _ (List.getElem_mem _)).closed
  exact substDecl_layout_argsRec hD v _ ts us
    ⟨hlen, hlen', fun w hw => (ht w hw).toL, hu, fun w hw => (ht w hw).closed, hcu, hshape, hr⟩
    hv.toL (hv.closed _)

theorem TypeDecl.fieldTypes_layout_args
    {D : DeclCtx} {Δ : TyVarCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ts us : List Value} {n : Nat}
    {γs : List (Option Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length = ts.length) (hlen' : ts.length = us.length)
    (ht : ∀ v ∈ ts, v.WellFormedV D Δ) (hu : ∀ v ∈ us, v.WellFormedL D Δ)
    (hr : ∀ i (hi : i < ts.length), Value.LayoutEquivalent D ts[i] us[i])
    (k : Nat) (hk : k < (T_d.fieldTypes n αs ts γs).length) :
    Value.LayoutEquivalent D (T_d.fieldTypes n αs ts γs)[k]
      ((T_d.fieldTypes n αs us γs)[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  have hw := hD.ctor_wellFormedLayout hd n (List.getElem_mem hk')
  simpa only [TypeDecl.fieldTypes, List.getElem_map] using
    Value.substDecl_layout_args (T_d := T_d.ctorBinders n) hD hlen hlen' ht hu hr _ hw

theorem Value.LayoutEquivalent.cons_head
    {D : DeclCtx} {v : Value} {T : String} {n : Nat} {ts vs : List Value}
    (h : LayoutEquivalent D v (.cons T n ts vs)) :
    ∃ us ws, v = .cons T n us ws := by
  cases h with
  | refl he => exact ⟨ts, vs, he⟩
  | cons hv hw =>
      cases hw
      exact ⟨_, _, hv⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw => cases hw

theorem Value.LayoutEquivalent.adt_right
    {D : DeclCtx} {v : Value} {T : String} {αs : List (Option Lifetime)} {ts : List Value}
    (h : LayoutEquivalent D v (.adt T (αs.map BC.LftVar.ofOpt) ts)) :
    ∃ us, ∃ hlen : us.length = ts.length,
      v = .adt T (αs.map BC.LftVar.ofOpt) us ∧
        ∀ i (hi : i < us.length), LayoutEquivalent D us[i] ts[i] := by
  cases h with
  | refl he => exact ⟨ts, rfl, he, fun _ _ => .refl rfl⟩
  | adt hv hw hd hlen hs =>
      cases hw
      exact ⟨_, hlen, hv, hs⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw => cases hw

theorem Value.LayoutEquivalent.expandFn
    {D : DeclCtx} {v w : Value} (h : LayoutEquivalent D v w) (symbol : SymbolId) (b : Bool) :
    LayoutEquivalent D (v.expandFn symbol b) (w.expandFn symbol b) := by
  induction h with
  | refl he => exact .refl (congrArg (Value.expandFn symbol b) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Value.expandFn]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.expandFn]
      exact .mutBorrow rfl rfl ihp ihc
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expandFn]
      exact .shrBorrow rfl rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expandFn]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expandFn]
      exact .shrLoan rfl rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.expandFn]
      exact .resBorrow rfl rfl ihp ihf
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Value.expandFn]
      exact .resLoan rfl rfl ihp ihc ihf
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expandFn]
      exact .box rfl rfl ih
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Value.expandFn]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Value.expandFn]
      refine .cons rfl rfl hlent ht (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Value.expandFn]
      exact .bot rfl rfl hc
  | @ifThenElse v w s a b' c d hv hw ha hb iha ihb =>
      subst hv; subst hw
      by_cases hs : symbol = s
      · subst s
        cases b with
        | false => simpa only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] using ihb
        | true => simpa only [Value.expandFn, ↓reduceIte] using iha
      · simp only [Value.expandFn, hs, ↓reduceIte]
        exact .ifThenElse rfl rfl iha ihb
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Value.expandFn]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
        (fun βs hβ i hi => ?_) (fun βs hβ => ?_)
      · simpa only [List.getElem_map, Value.openBody, Value.openLft_expand] using
          ihs βs hβ i (by simpa only [List.length_map] using hi)
      · simpa only [Value.openBody, Value.openLft_expand] using ih βs hβ

theorem Env.LayoutEquivalent.expandFn
    {D : DeclCtx} {Ω Ω' : Env} (h : LayoutEquivalent D Ω Ω') (symbol : SymbolId) (b : Bool) :
    LayoutEquivalent D (Ω.expandFn symbol b) (Ω'.expandFn symbol b) := by
  unfold LayoutEquivalent Env.expandFn at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.expandFn symbol b⟩ ih

theorem Env.expand_wellFormed
    {D : DeclCtx} {Δ : TyVarCtx} {Ω : Env} (hD : D.WellFormed) (symbol : SymbolId) (b : Bool)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (Ω.expandFn symbol b).bindings, p.2.WellFormedV D Δ :=
  LLBCA.Call.expand_wellFormed hD symbol b Ω hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

open private expand_eq_of_not_mem
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

theorem instantiateRenamed_expand
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (s : SymbolId) (b : Bool) (v : BC.Value) :
    (instantiateValueWithSymbols ν σ (v.substSymbols ρ)).expandFn (ρ s) b =
      instantiateValueWithSymbols ν σ ((v.expandFn s b).substSymbols ρ) := by
  revert σ havoid
  apply BC.Value.rec
    (motive_1 := fun v => ∀ σ : BC.Subst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols) →
      (instantiateValueWithSymbols ν σ (v.substSymbols ρ)).expandFn (ρ s) b =
        instantiateValueWithSymbols ν σ ((v.expandFn s b).substSymbols ρ))
    (motive_2 := fun vs => ∀ σ : BC.Subst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols) →
      (((vs.map (BC.Value.substSymbols ρ)).map (instantiateValueWithSymbols ν σ)).map
        (BC.Value.expandFn (ρ s) b)) =
      (((vs.map (BC.Value.expandFn s b)).map (BC.Value.substSymbols ρ)).map
        (instantiateValueWithSymbols ν σ)))
    (t := v)
  case lit | symbolic | bot =>
    intros
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn]
  case var =>
    intro a σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn]
    exact expand_eq_of_not_mem _ _ _ (havoid s a)
  case tuple =>
    intro vs ih σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn,
      ih σ havoid]
  case mutBorrow =>
    intro α p c ihp ihc σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn,
      ihp σ havoid, ihc σ havoid]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn,
      ih σ havoid]
  case resBorrow =>
    intro α p β f ihp ihf σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn,
      ihp σ havoid, ihf σ havoid]
  case resLoan =>
    intro α p c β f ihp ihc ihf σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn,
      ihp σ havoid, ihc σ havoid, ihf σ havoid]
  case box =>
    intro v ih σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn,
      ih σ havoid]
  case adt =>
    intro T αs vs ih σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn,
      ih σ havoid]
  case cons =>
    intro T n ts vs iht ihv σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn,
      ihv σ havoid]
  case fnPtr =>
    intro n C τs τ ihs ih σ havoid
    have hshift : ∀ s a, ρ s ∉ ((σ.shift.applyTy a).substSymbols ν).symbols := by
      intro s a
      simpa only [BC.Subst.applyTy, BC.Subst.shift, BC.Value.substSymbols_shiftLft,
        BC.Value.symbols_shiftLft] using havoid s a
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn,
      ihs σ.shift hshift, ih σ.shift hshift]
  case ifThenElse =>
    intro t left right ihl ihr σ havoid
    by_cases hs : s = t
    · subst t
      cases b with
      | false =>
          simpa only [BC.Value.substSymbols, instantiateValueWithSymbols,
            BC.Value.expandFn, ↓reduceIte, Bool.false_eq_true] using ihr σ havoid
      | true =>
          simpa only [BC.Value.substSymbols, instantiateValueWithSymbols,
            BC.Value.expandFn, ↓reduceIte] using ihl σ havoid
    · have hne : ρ s ≠ ρ t := fun he => hs (hρ he)
      simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expandFn,
        hs, hne, ↓reduceIte, ihl σ havoid, ihr σ havoid]
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs σ havoid
    simp only [List.map_cons, ih σ havoid, ihs σ havoid]

theorem instantiateRenamedEnv_expand
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (s : SymbolId) (b : Bool) (Ω : BC.Env) :
    (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ)).expandFn (ρ s) b =
      instantiateEnvWithSymbols ν σ ((Ω.expandFn s b).substSymbols ρ) := by
  simp only [instantiateEnvWithSymbols, BC.Env.expandFn, BC.Env.substSymbols, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateRenamed_expand ν ρ σ hρ havoid s b p.2)

theorem unfold_cons_compat
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Value} {n : Nat}
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ) :
    BC.Compat D (.cons T n ts (T_d.fieldTypes n αs ts [])) (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormedV.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  exact .consAdt rfl rfl hd (by simpa only [List.length_map] using hα.symm) rfl
    (fun _ _ => .refl rfl) hn (BC.TypeDecl.fieldTypes_emptyExistsArgs _ _ _ _) rfl
    (fun _ _ => .refl rfl)

theorem unfold_cons_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts us : List BC.Value} {n : Nat}
    {γs : List (Option BC.Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hwt : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ)
    (hwu : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) us).WellFormedL D Δ)
    (hlen : ts.length = us.length)
    (hr : ∀ i (hi : i < ts.length), BC.Value.LayoutEquivalent D ts[i] us[i]) :
    BC.Value.LayoutEquivalent D (.cons T n ts (T_d.fieldTypes n αs ts γs))
      (.cons T n us (T_d.fieldTypes n αs us γs)) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs, -⟩ := BC.Value.WellFormedV.adt_iff.mp hwt
  have hU := hd.unique hu
  subst U_d
  have hargs' := (BC.Value.WellFormedL.adt_iff.mp hwu).2
  refine .cons rfl rfl hlen ?_ ?_ ?_
  · intro i hi
    exact ((hr i hi).symm.compatV hD (hargs' _ (List.getElem_mem (by omega)))
      (hargs _ (List.getElem_mem hi))).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    exact BC.TypeDecl.fieldTypes_layout_args hD hd hτ hlen hargs hargs' hr k hk

/-- `no_shared` is kept by a layout equivalence (it only looks at constructors). -/
theorem noShared_of_layout {D : BC.DeclCtx} {w : BC.Value} {P : BC.PathElems}
    (h : BC.NoShared w P) : ∀ {v : BC.Value}, BC.Value.LayoutEquivalent D v w →
      BC.NoShared v P := by
  induction h with
  | empty hP => exact fun _ => .empty hP
  | box hw hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .box rfl hP hn
      | box hv he ha => cases he; exact .box hv hP (ih ha)
      | _ => simp_all
  | mutBorrow hw hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .mutBorrow rfl hP hn
      | mutBorrow hv he hp hc => cases he; exact .mutBorrow hv hP (ih hc)
      | _ => simp_all
  | mutLoan hw hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .mutLoan rfl hP hn
      | mutLoan hv he ha => cases he; exact .mutLoan hv hP (ih ha)
      | _ => simp_all
  | resLoan hw hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .resLoan rfl hP hn
      | resLoan hv he hp hc hf => cases he; exact .resLoan hv hP (ih hc)
      | _ => simp_all
  | fieldTuple hw hi hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .fieldTuple rfl hi hP hn
      | tuple hv he hlen hs =>
          cases he
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
          exact .fieldTuple hv (List.getElem?_eq_getElem (by omega)) hP (ih (hs _ (by omega)))
      | _ => simp_all
  | fieldCons hw hi hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .fieldCons rfl hi hP hn
      | cons hv he hlent ht hlen hs =>
          cases he
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
          exact .fieldCons hv (List.getElem?_eq_getElem (by omega)) hP (ih (hs _ (by omega)))
      | _ => simp_all

/-- `no_shared` is kept by a renaming of the symbols. -/
theorem noShared_substSymbols {w : BC.Value} {P : BC.PathElems} (ρ : SymbolId → SymbolId)
    (h : BC.NoShared w P) : BC.NoShared (w.substSymbols ρ) P := by
  induction h with
  | empty hP => exact .empty hP
  | box hw hP hn ih =>
      subst hw
      simp only [BC.Value.substSymbols]
      exact .box rfl hP ih
  | mutBorrow hw hP hn ih =>
      subst hw
      simp only [BC.Value.substSymbols]
      exact .mutBorrow rfl hP ih
  | mutLoan hw hP hn ih =>
      subst hw
      simp only [BC.Value.substSymbols]
      exact .mutLoan rfl hP ih
  | resLoan hw hP hn ih =>
      subst hw
      simp only [BC.Value.substSymbols]
      exact .resLoan rfl hP ih
  | fieldTuple hw hi hP hn ih =>
      subst hw
      simp only [BC.Value.substSymbols]
      exact .fieldTuple rfl (by simp [hi]) hP ih
  | fieldCons hw hi hP hn ih =>
      subst hw
      simp only [BC.Value.substSymbols]
      exact .fieldCons rfl (by simp [hi]) hP ih

/-- `no_shared` at a path, through a renaming of the symbols and a layout equivalence. -/
theorem envNoShared_renamed_layout {D : BC.DeclCtx} {Ω Ω_a : BC.Env} {π : BC.Path}
    (ρ : SymbolId → SymbolId) (h : BC.EnvNoShared Ω π)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbols ρ)) : BC.EnvNoShared Ω_a π := by
  cases h with
  | @base τ hl hn =>
      have hl' : (Ω.substSymbols ρ).lookup π.pos = some (τ.substSymbols ρ) := by
        simp only [BC.Env.lookup_substSymbols, hl, Option.map_some]
      obtain ⟨w, hw, hrw⟩ := hr.symm.lookup hl'
      exact .base hw (noShared_of_layout (noShared_substSymbols ρ hn) hrw.symm)

/-- `unfold_cons_compat` at any existential lifetimes. -/
theorem unfold_cons_compat_exists
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Value} {n : Nat}
    {γs : List (Option BC.Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ) :
    BC.Compat D (.cons T n ts (T_d.fieldTypes n αs ts γs))
      (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs, -⟩ := BC.Value.WellFormedV.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  have hc : ∀ τ ∈ ts, τ.Closed := fun τ hτ' => (hargs τ hτ').1
  refine .consAdt rfl rfl hd (by simpa only [List.length_map] using hα.symm) rfl
    (fun _ _ => .refl rfl) hn rfl (by simp [BC.TypeDecl.fieldTypes]) (fun k hk => ?_)
  exact BC.TypeDecl.fieldTypes_compatRec hD hd hw.2 hw.2 rfl hc hc k
    (by simpa [BC.TypeDecl.fieldTypes] using hk) (by simpa [BC.TypeDecl.fieldTypes] using hk)

theorem folded_layout_front
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω_c Ω_a : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {αs αs_c : List (Option BC.Lifetime)}
    {ts ts_c : List BC.Value} {branches : BC.PartialMap Nat BC.Block}
    {Ωs : Nat → BC.Env} {γs : Nat → List (Option BC.Lifetime)} (Φ : BC.Env → BC.Env)
    (V : Nat → BC.Value)
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (ha : BC.EnvAccess Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) ts) π)
    (ha_c : BC.EnvAccess Γ Ω_c p .immut (.adt T (αs_c.map BC.LftVar.ofOpt) ts_c) π)
    (hbounds : ∀ k ∈ branches, k < T_d.constructors.length)
    (hwrites : ∀ k b, branches[k]? = some b →
      BC.EnvWrite Ω π (.cons T k ts (T_d.fieldTypes k αs ts (γs k))) (Ωs k))
    (hwrites_c : ∀ k b, branches[k]? = some b →
      BC.EnvWrite Ω_c π (V k) (Φ (Ωs k)))
    (hbridge : ∀ n < T_d.constructors.length,
      BC.Value.LayoutEquivalent D (.cons T n ts_c (T_d.fieldTypes n αs_c ts_c (γs n))) (V n))
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (hwc : ∀ p ∈ Ω_c.bindings, p.2.WellFormedV D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a Ω_c) :
    ∃ us, ∃ Es : Nat → BC.Env,
      BC.EnvAccess Γ Ω_a p .immut (.adt T (αs_c.map BC.LftVar.ofOpt) us) π ∧
      ∀ k b, branches[k]? = some b →
        BC.EnvWrite Ω_a π (.cons T k us (T_d.fieldTypes k αs_c us (γs k))) (Es k) ∧
        BC.Env.LayoutEquivalent D (Es k) (Φ (Ωs k)) ∧
        (∀ p ∈ (Es k).bindings, p.2.WellFormedV D Δ) ∧
        (∀ p ∈ (Ωs k).bindings, p.2.WellFormedV D Δ_s) := by
  classical
  obtain ⟨v, ha_a, hv⟩ := hr.access ha_c
  obtain ⟨us, hlen, rfl, hargs⟩ := hv.adt_right
  have hwroot := envAccess_wellFormed hw ha
  have hwroot_c := envAccess_wellFormed hwc ha_c
  have hwroot_a := envAccess_wellFormed hwa ha_a
  have hsteps : ∀ k : Nat, ∃ E, ∀ b, branches[k]? = some b →
      BC.EnvWrite Ω_a π (.cons T k us (T_d.fieldTypes k αs_c us (γs k))) E ∧
      BC.Env.LayoutEquivalent D E (Φ (Ωs k)) ∧
      (∀ p ∈ E.bindings, p.2.WellFormedV D Δ) ∧
      (∀ p ∈ (Ωs k).bindings, p.2.WellFormedV D Δ_s) := by
    intro k
    cases hget : branches[k]? with
    | none =>
        refine ⟨Ω_a, ?_⟩
        intro b hb
        cases hb
    | some b =>
        have hn := hbounds k (BC.PartialMap.mem_of_getElem? hget)
        have hnew := (unfold_cons_layout hD hd hwroot_a hwroot_c.toL hlen hargs).trans
          (hbridge _ hn)
        obtain ⟨E, he, hrE⟩ := hr.write hnew (hwrites_c k b hget)
        refine ⟨E, ?_⟩
        intro b' hb'
        exact ⟨he, hrE,
          envWrite_wellFormed hD he (envAccess_read ha_a) hwa
            (unfold_cons_compat_exists hD hd hn hwroot_a),
          envWrite_wellFormed hD (hwrites k b hget)
            (envAccess_read ha) hw (unfold_cons_compat_exists hD hd hn hwroot)⟩
  choose Es hEs using hsteps
  exact ⟨us, Es, ha_a, fun k b hget => hEs k b hget⟩

theorem substSymbols_wf_okRec
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl} {ts : List BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hlen : T_d.typeVars.length = ts.length)
    (hw : ∀ v ∈ ts, v.WellFormedL D Δ) (hcl : ∀ v ∈ ts, v.Closed) :
    BC.SubstWfOk D T_d Δ ts (ts.map (BC.Value.substSymbols ρ)) := by
  refine ⟨hD, hlen, by simpa only [List.length_map] using hlen, hw, ?_, ?_, hcl, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (hw u hu).substSymbols (BC.Value.ClosedIn.toLCv (hcl u hu)) ρ
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hw v hv).compat_substSymbols (BC.Value.ClosedIn.toLCv (hcl v hv)) ρ |>.toShape
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact BC.Value.ClosedIn.substSymbols ρ (hcl u hu)

theorem substSymbols_wf_ok
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl} {ts : List BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hlen : T_d.typeVars.length = ts.length)
    (hw : ∀ v ∈ ts, v.WellFormed D Δ) :
    BC.SubstWfOk D T_d Δ ts (ts.map (BC.Value.substSymbols ρ)) :=
  substSymbols_wf_okRec ρ hD hlen (fun v hv => (hw v hv).toL) (fun v hv => (hw v hv).closed)

theorem unfold_cons_rename_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Value} {n : Nat}
    {γs : List (Option BC.Lifetime)}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedL D Δ)
    (hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).Closed) :
    BC.Value.LayoutEquivalent D
      (.cons T n (ts.map (BC.Value.substSymbols ρ))
        (T_d.fieldTypes n αs (ts.map (BC.Value.substSymbols ρ)) γs))
      ((BC.Value.cons T n ts (T_d.fieldTypes n αs ts γs)).substSymbols ρ) := by
  obtain ⟨⟨U_d, hu, -, hτ⟩, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hcl
  have hok := substSymbols_wf_okRec ρ hD hτ hargs hcl.2
  simp only [BC.Value.substSymbols]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ((hargs _ (List.getElem_mem hi)).compat_substSymbols
        (BC.Value.ClosedIn.toLCv (hcl.2 _ (List.getElem_mem hi))) ρ).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypes n αs ts γs).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
    simpa only [List.getElem_map] using
      (BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent ρ hok hd hn k hk').symm

end BorrowCheck.LLBCA.Call
