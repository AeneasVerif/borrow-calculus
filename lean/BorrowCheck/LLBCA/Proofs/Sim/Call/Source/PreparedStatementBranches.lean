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
      exact .fnPtr rfl rfl (by simpa using hlen)
        (fun i hi => by simpa only [List.getElem_map] using ihs i (by simpa using hi) (c + 1))
        (ih (c + 1))

/-- Two layout-equivalent instantiations of the type variables of `T_d`. -/
private structure LayoutArgs (D : DeclCtx) (Δ : TyVarCtx) (T_d : TypeDecl)
    (ts us : List Value) : Prop where
  len : T_d.typeVars.length = ts.length
  len' : ts.length = us.length
  args : ∀ v ∈ ts, v.WellFormedRec D Δ
  args' : ∀ v ∈ us, v.WellFormedRec D Δ
  shape : ts.map Value.shape = us.map Value.shape
  layout : ∀ i (hi : i < ts.length), Value.LayoutEquivalent D ts[i] us[i]

private theorem LayoutArgs.shift {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {ts us : List Value} (h : LayoutArgs D Δ T_d ts us) (hD : D.WellFormed) :
    LayoutArgs D Δ T_d (ts.map (Value.shiftLft 0)) (us.map (Value.shiftLft 0)) where
  len := by simpa only [List.length_map] using h.len
  len' := by simpa only [List.length_map] using h.len'
  args v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedRec.shiftLft hD w 0 (h.args w hw)
  args' v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedRec.shiftLft hD w 0 (h.args' w hw)
  shape := by
    simpa only [List.map_map, Function.comp_def, Value.shape_shiftLft] using h.shape
  layout i hi := by
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using (h.layout i hi).shiftLft hD 0

private theorem LayoutArgs.compat {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ts us : List Value} (h : LayoutArgs D Δ T_d ts us)
    (hD : D.WellFormed) (v : Value) (hw : v.WellFormedRec D T_d.boundTyVarCtx) :
    Compat D (v.substDecl T_d αs ts) (v.substDecl T_d αs us) :=
  Compat.ofShapeRec
    (Value.WellFormedRec.substDecl hD v αs ts h.len h.args hw hw.arityOk)
    (Value.WellFormedRec.substDecl hD v αs us (h.len.trans h.len') h.args' hw hw.arityOk)
    (Value.shape_substDecl h.shape v)

private theorem substDecl_layout_argsRec {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    (hD : D.WellFormed) (v : Value) :
    ∀ (αs : List (Option LftVar)) (ts us : List Value), LayoutArgs D Δ T_d ts us →
      v.WellFormedRec D T_d.boundTyVarCtx →
      Value.LayoutEquivalent D (v.substDecl T_d αs ts) (v.substDecl T_d αs us) := by
  apply Value.rec
    (motive_1 := fun v => ∀ (αs : List (Option LftVar)) (ts us : List Value),
      LayoutArgs D Δ T_d ts us → v.WellFormedRec D T_d.boundTyVarCtx →
      Value.LayoutEquivalent D (v.substDecl T_d αs ts) (v.substDecl T_d αs us))
    (motive_2 := fun vs => ∀ v ∈ vs, ∀ (αs : List (Option LftVar)) (ts us : List Value),
      LayoutArgs D Δ T_d ts us → v.WellFormedRec D T_d.boundTyVarCtx →
      Value.LayoutEquivalent D (v.substDecl T_d αs ts) (v.substDecl T_d αs us))
    (t := v)
  case lit | symbolic =>
    intros
    simp only [Value.substDecl]
    exact .refl rfl
  case var =>
    intro a αs ts us ha hw
    simp only [Value.substDecl]
    exact tyArg_layout T_d ha.len' ha.layout a
  case tuple =>
    intro vs ih αs ts us ha hw
    simp only [Value.WellFormedRec] at hw
    simp only [Value.substDecl]
    refine .tuple rfl rfl (by simp only [List.length_map]) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi) αs ts us ha (hw _ (List.getElem_mem hi))
  case mutBorrow =>
    intro α p c ihp ihc αs ts us ha hw
    simp only [Value.WellFormedRec] at hw
    simp only [Value.substDecl]
    exact .mutBorrow rfl rfl (ihp αs ts us ha hw.2.1)
      (ihc αs ts us ha hw.2.2)
  case shrBorrow =>
    intro α v ih αs ts us ha hw
    simp only [Value.WellFormedRec] at hw
    simp only [Value.substDecl]
    exact .shrBorrow rfl rfl (ih αs ts us ha hw)
  case mutLoan =>
    intro α v ih αs ts us ha hw
    simp only [Value.WellFormedRec] at hw
    simp only [Value.substDecl]
    exact .mutLoan rfl rfl (ih αs ts us ha hw)
  case shrLoan =>
    intro α v ih αs ts us ha hw
    simp only [Value.WellFormedRec] at hw
    simp only [Value.substDecl]
    exact .shrLoan rfl rfl (ih αs ts us ha hw)
  case resBorrow =>
    intro α p β f ihp ihf αs ts us ha hw
    simp only [Value.WellFormedRec] at hw
    simp only [Value.substDecl]
    exact .resBorrow rfl rfl (ihp αs ts us ha hw.2.1)
      (ihf αs ts us ha hw.2.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf αs ts us ha hw
    simp only [Value.WellFormedRec] at hw
    simp only [Value.substDecl]
    exact .resLoan rfl rfl (ihp αs ts us ha hw.2.2.1)
      (ihc αs ts us ha hw.2.2.2.1) (ihf αs ts us ha hw.2.2.2.2)
  case box =>
    intro v ih αs ts us ha hw
    simp only [Value.WellFormedRec] at hw
    simp only [Value.substDecl]
    exact .box rfl rfl (ih αs ts us ha hw)
  case adt =>
    intro T βs vs ih αs ts us ha hw
    obtain ⟨⟨T_d', hd, hα, hτ⟩, hargs⟩ := Value.WellFormedRec.adt_iff.mp hw
    simp only [Value.substDecl]
    refine .adt rfl rfl hd (by simp only [List.length_map]) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi) αs ts us ha (hargs _ (List.getElem_mem hi))
  case cons =>
    intro T n vs fs ihv ihf αs ts us ha hw
    obtain ⟨hvs, hdecl, hfs⟩ := Value.WellFormedRec.cons_iff.mp hw
    simp only [Value.substDecl]
    refine .cons rfl rfl (by simp only [List.length_map]) ?_
      (by simp only [List.length_map]) ?_
    · intro i hi
      simp only [List.length_map] at hi
      have hw := hvs _ (List.getElem_mem hi)
      simpa only [List.getElem_map] using
        ha.compat hD _ hw
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihf _ (List.getElem_mem hi) αs ts us ha (hfs _ (List.getElem_mem hi))
  case bot =>
    intro v ih αs ts us ha hw
    simp only [Value.WellFormedRec] at hw
    simp only [Value.substDecl]
    exact .bot rfl rfl (ha.compat hD _ hw)
  case ifThenElse =>
    intro s left right ihl ihr αs ts us ha hw
    simp only [Value.WellFormedRec] at hw
    simp only [Value.substDecl]
    exact .ifThenElse rfl rfl (ihl αs ts us ha hw.2.1)
      (ihr αs ts us ha hw.2.2)
  case fnPtr =>
    intro n C τs τ ihs ih αs ts us ha hw
    rw [Value.WellFormedRec.fnPtr_iff] at hw
    have ha' := ha.shift hD
    simp only [Value.substDecl]
    refine .fnPtr rfl rfl (by simp only [List.length_map]) ?_ (ih _ _ _ ha' hw.2)
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ihs _ (List.getElem_mem hi) _ _ _ ha' (hw.1 _ (List.getElem_mem hi))
  case nil =>
    intro v hv
    cases hv
  case cons =>
    intro v vs ih ihs w hw αs ts us ha hwf
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih αs ts us ha hwf
    · exact ihs w hw αs ts us ha hwf


theorem Value.substDecl_layout_args
    {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ts us : List Value}
    (hD : D.WellFormed) (hlen : T_d.typeVars.length = ts.length)
    (hlen' : ts.length = us.length)
    (ht : ∀ v ∈ ts, v.WellFormedV D Δ)
    (hu : ∀ v ∈ us, v.WellFormedRec D Δ)
    (hr : ∀ i (hi : i < ts.length), LayoutEquivalent D ts[i] us[i]) :
    ∀ v : Value, v.WellFormed D T_d.boundTyVarCtx →
      LayoutEquivalent D (v.substDecl T_d αs ts) (v.substDecl T_d αs us) := by
  have hshape : ts.map Value.shape = us.map Value.shape := by
    apply List.ext_getElem (by simpa only [List.length_map] using hlen')
    intro i hi hi'
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact ((hr i hi).symm.compatV hD (hu _ (List.getElem_mem (hlen' ▸ hi)))
      (ht _ (List.getElem_mem hi))).symm.toShape
  intro v hv
  exact substDecl_layout_argsRec hD v _ ts us
    ⟨hlen, hlen', fun w hw => (ht w hw).toRec, hu, hshape, hr⟩ hv.toRec

theorem TypeDecl.fieldTypes_layout_args
    {D : DeclCtx} {Δ : TyVarCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ts us : List Value} {n : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hlen : T_d.typeVars.length = ts.length) (hlen' : ts.length = us.length)
    (ht : ∀ v ∈ ts, v.WellFormedV D Δ) (hu : ∀ v ∈ us, v.WellFormedRec D Δ)
    (hr : ∀ i (hi : i < ts.length), Value.LayoutEquivalent D ts[i] us[i])
    (k : Nat) (hk : k < (T_d.fieldTypes n αs ts).length) :
    Value.LayoutEquivalent D (T_d.fieldTypes n αs ts)[k]
      ((T_d.fieldTypes n αs us)[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  have hw := (hD.1 T T_d hd).2.1 _ hctor k hk'
  simpa only [TypeDecl.fieldTypes, List.getElem_map] using
    Value.substDecl_layout_args hD hlen hlen' ht hu hr _ hw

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
    {D : DeclCtx} {v : Value} {T : String} {αs : List (Option LftVar)} {ts : List Value}
    (h : LayoutEquivalent D v (.adt T αs ts)) :
    ∃ us, ∃ hlen : us.length = ts.length,
      v = .adt T αs us ∧ ∀ i (hi : i < us.length), LayoutEquivalent D us[i] ts[i] := by
  cases h with
  | refl he => exact ⟨ts, rfl, he, fun _ _ => .refl rfl⟩
  | adt hv hw hd hlen hs =>
      cases hw
      exact ⟨_, hlen, hv, hs⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw | cons hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw => cases hw

theorem Value.LayoutEquivalent.expand
    {D : DeclCtx} {v w : Value} (h : LayoutEquivalent D v w) (symbol : SymbolId) (b : Bool) :
    LayoutEquivalent D (v.expand symbol b) (w.expand symbol b) := by
  induction h with
  | refl he => exact .refl (congrArg (Value.expand symbol b) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Value.expand]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .mutBorrow rfl rfl ihp ihc
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .shrBorrow rfl rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .shrLoan rfl rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .resBorrow rfl rfl ihp ihf
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .resLoan rfl rfl ihp ihc ihf
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .box rfl rfl ih
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Value.expand]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Value.expand]
      refine .cons rfl rfl hlent ht (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .bot rfl rfl hc
  | @ifThenElse v w s a b' c d hv hw ha hb iha ihb =>
      subst hv; subst hw
      by_cases hs : symbol = s
      · subst s
        cases b with
        | false => simpa only [Value.expand, ↓reduceIte, Bool.false_eq_true] using ihb
        | true => simpa only [Value.expand, ↓reduceIte] using iha
      · simp only [Value.expand, hs, ↓reduceIte]
        exact .ifThenElse rfl rfl iha ihb
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Value.expand]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen) ?_ ih
      intro i hi
      simpa only [List.getElem_map] using ihs i (by simpa only [List.length_map] using hi)

theorem Env.LayoutEquivalent.expand
    {D : DeclCtx} {Ω Ω' : Env} (h : LayoutEquivalent D Ω Ω') (symbol : SymbolId) (b : Bool) :
    LayoutEquivalent D (Ω.expand symbol b) (Ω'.expand symbol b) := by
  unfold LayoutEquivalent Env.expand at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.expand symbol b⟩ ih

theorem Env.expand_wellFormed
    {D : DeclCtx} {Δ : TyVarCtx} {Ω : Env} (hD : D.WellFormed) (symbol : SymbolId) (b : Bool)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (Ω.expand symbol b).bindings, p.2.WellFormedV D Δ :=
  LLBCA.Call.expand_wellFormed hD symbol b Ω hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

open private expand_eq_of_not_mem
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

theorem instantiateRenamed_expand
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (s : SymbolId) (b : Bool) (v : BC.Value) :
    (instantiateValueWithSymbols ν σ (v.substSymbols ρ)).expand (ρ s) b =
      instantiateValueWithSymbols ν σ ((v.expand s b).substSymbols ρ) := by
  revert σ havoid
  apply BC.Value.rec
    (motive_1 := fun v => ∀ σ : BC.Subst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols) →
      (instantiateValueWithSymbols ν σ (v.substSymbols ρ)).expand (ρ s) b =
        instantiateValueWithSymbols ν σ ((v.expand s b).substSymbols ρ))
    (motive_2 := fun vs => ∀ σ : BC.Subst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols) →
      (((vs.map (BC.Value.substSymbols ρ)).map (instantiateValueWithSymbols ν σ)).map
        (BC.Value.expand (ρ s) b)) =
      (((vs.map (BC.Value.expand s b)).map (BC.Value.substSymbols ρ)).map
        (instantiateValueWithSymbols ν σ)))
    (t := v)
  case lit | symbolic | bot =>
    intros
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand]
  case var =>
    intro a σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand]
    exact expand_eq_of_not_mem _ _ _ (havoid s a)
  case tuple =>
    intro vs ih σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
      ih σ havoid]
  case mutBorrow =>
    intro α p c ihp ihc σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
      ihp σ havoid, ihc σ havoid]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
      ih σ havoid]
  case resBorrow =>
    intro α p β f ihp ihf σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
      ihp σ havoid, ihf σ havoid]
  case resLoan =>
    intro α p c β f ihp ihc ihf σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
      ihp σ havoid, ihc σ havoid, ihf σ havoid]
  case box =>
    intro v ih σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
      ih σ havoid]
  case adt =>
    intro T αs vs ih σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
      ih σ havoid]
  case cons =>
    intro T n ts vs iht ihv σ havoid
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
      ihv σ havoid]
  case fnPtr =>
    intro n C τs τ ihs ih σ havoid
    have hshift : ∀ s a, ρ s ∉ ((σ.shift.applyTy a).substSymbols ν).symbols := by
      intro s a
      simpa only [BC.Subst.applyTy, BC.Subst.shift, BC.Value.substSymbols_shiftLft,
        BC.Value.symbols_shiftLft] using havoid s a
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
      ihs σ.shift hshift, ih σ.shift hshift]
  case ifThenElse =>
    intro t left right ihl ihr σ havoid
    by_cases hs : s = t
    · subst t
      cases b with
      | false =>
          simpa only [BC.Value.substSymbols, instantiateValueWithSymbols,
            BC.Value.expand, ↓reduceIte, Bool.false_eq_true] using ihr σ havoid
      | true =>
          simpa only [BC.Value.substSymbols, instantiateValueWithSymbols,
            BC.Value.expand, ↓reduceIte] using ihl σ havoid
    · have hne : ρ s ≠ ρ t := fun he => hs (hρ he)
      simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
        hs, hne, ↓reduceIte, ihl σ havoid, ihr σ havoid]
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs σ havoid
    simp only [List.map_cons, ih σ havoid, ihs σ havoid]

theorem instantiateRenamedEnv_expand
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (s : SymbolId) (b : Bool) (Ω : BC.Env) :
    (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ)).expand (ρ s) b =
      instantiateEnvWithSymbols ν σ ((Ω.expand s b).substSymbols ρ) := by
  simp only [instantiateEnvWithSymbols, BC.Env.expand, BC.Env.substSymbols, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateRenamed_expand ν ρ σ hρ havoid s b p.2)

theorem unfold_cons_compat
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {ts : List BC.Value} {n : Nat}
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T αs ts).WellFormedV D Δ) :
    BC.Compat D (.cons T n ts (T_d.fieldTypes n αs ts)) (.adt T αs ts) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormedV.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  exact .consAdt rfl rfl hd hα.symm rfl (fun _ _ => .refl rfl) hn rfl rfl
    (fun _ _ => .refl rfl)

theorem unfold_cons_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {ts us : List BC.Value} {n : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hwt : (BC.Value.adt T αs ts).WellFormedV D Δ)
    (hwu : (BC.Value.adt T αs us).WellFormedRec D Δ)
    (hlen : ts.length = us.length)
    (hr : ∀ i (hi : i < ts.length), BC.Value.LayoutEquivalent D ts[i] us[i]) :
    BC.Value.LayoutEquivalent D (.cons T n ts (T_d.fieldTypes n αs ts))
      (.cons T n us (T_d.fieldTypes n αs us)) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs, -⟩ := BC.Value.WellFormedV.adt_iff.mp hwt
  have hU := hd.unique hu
  subst U_d
  have hargs' := (BC.Value.WellFormedRec.adt_iff.mp hwu).2
  refine .cons rfl rfl hlen ?_ ?_ ?_
  · intro i hi
    exact ((hr i hi).symm.compatV hD (hargs' _ (List.getElem_mem (by omega)))
      (hargs _ (List.getElem_mem hi))).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    exact BC.TypeDecl.fieldTypes_layout_args hD hd hn hτ hlen hargs hargs' hr k hk

theorem folded_layout_front
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω_c Ω_a : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {αs αs_c : List (Option BC.LftVar)}
    {ts ts_c : List BC.Value} {branches : BC.PartialMap Nat BC.Block}
    {Ωs : Nat → BC.Env} (Φ : BC.Env → BC.Env) (V : Nat → BC.Value)
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (ha : BC.EnvAccess Ξ Ω p .immut (.adt T αs ts) π)
    (ha_c : BC.EnvAccess Γ Ω_c p .immut (.adt T αs_c ts_c) π)
    (hbounds : ∀ k ∈ branches, k < T_d.constructors.length)
    (hwrites : ∀ k b, branches[k]? = some b →
      BC.EnvWrite Ω π (.cons T k ts (T_d.fieldTypes k αs ts)) (Ωs k))
    (hwrites_c : ∀ k b, branches[k]? = some b →
      BC.EnvWrite Ω_c π (V k) (Φ (Ωs k)))
    (hbridge : ∀ n < T_d.constructors.length,
      BC.Value.LayoutEquivalent D (.cons T n ts_c (T_d.fieldTypes n αs_c ts_c)) (V n))
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (hwc : ∀ p ∈ Ω_c.bindings, p.2.WellFormedV D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a Ω_c) :
    ∃ us, ∃ Es : Nat → BC.Env,
      BC.EnvAccess Γ Ω_a p .immut (.adt T αs_c us) π ∧
      ∀ k b, branches[k]? = some b →
        BC.EnvWrite Ω_a π (.cons T k us (T_d.fieldTypes k αs_c us)) (Es k) ∧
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
      BC.EnvWrite Ω_a π (.cons T k us (T_d.fieldTypes k αs_c us)) E ∧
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
        have hnew := (unfold_cons_layout hD hd hn hwroot_a hwroot_c.toRec hlen hargs).trans
          (hbridge _ hn)
        obtain ⟨E, he, hrE⟩ := hr.write hnew (hwrites_c k b hget)
        refine ⟨E, ?_⟩
        intro b' hb'
        exact ⟨he, hrE,
          envWrite_wellFormed hD he (envAccess_read ha_a) hwa (unfold_cons_compat hd hn hwroot_a)
            (adt_unfold_lcv hD hd hwroot_a),
          envWrite_wellFormed hD (hwrites k b hget)
            (envAccess_read ha) hw (unfold_cons_compat hd hn hwroot)
            (adt_unfold_lcv hD hd hwroot)⟩
  choose Es hEs using hsteps
  exact ⟨us, Es, ha_a, fun k b hget => hEs k b hget⟩

theorem substSymbols_wf_okRec
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl} {ts : List BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hlen : T_d.typeVars.length = ts.length)
    (hw : ∀ v ∈ ts, v.WellFormedRec D Δ) :
    BC.SubstWfOk D T_d Δ ts (ts.map (BC.Value.substSymbols ρ)) := by
  refine ⟨hD, hlen, by simpa only [List.length_map] using hlen, hw, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (hw u hu).substSymbols ρ
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hw v hv).compat_substSymbols ρ |>.toShape

theorem substSymbols_wf_ok
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl} {ts : List BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hlen : T_d.typeVars.length = ts.length)
    (hw : ∀ v ∈ ts, v.WellFormed D Δ) :
    BC.SubstWfOk D T_d Δ ts (ts.map (BC.Value.substSymbols ρ)) :=
  substSymbols_wf_okRec ρ hD hlen (fun v hv => (hw v hv).toRec)

theorem unfold_cons_rename_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {ts : List BC.Value} {n : Nat}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T αs ts).WellFormedRec D Δ) :
    BC.Value.LayoutEquivalent D
      (.cons T n (ts.map (BC.Value.substSymbols ρ))
        (T_d.fieldTypes n αs (ts.map (BC.Value.substSymbols ρ))))
      ((BC.Value.cons T n ts (T_d.fieldTypes n αs ts)).substSymbols ρ) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormedRec.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  have hok := substSymbols_wf_okRec ρ hD hτ hargs
  simp only [BC.Value.substSymbols]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ((hargs _ (List.getElem_mem hi)).compat_substSymbols ρ).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypes n αs ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
    simpa only [List.getElem_map] using
      (BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent ρ hok hd hn k hk').symm

theorem fieldTypes_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {ts : List BC.Value} {n : Nat}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T αs ts).WellFormedV D Δ_s)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs ts).length) :
    BC.Value.LayoutEquivalent D
      (instantiateValueWithSymbols ν σ ((T_d.fieldTypes n αs ts)[k].substSymbols ρ))
      ((T_d.fieldTypes n (αs.map (Option.map (BC.LftVar.rename σ.applyLft)))
        (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ))))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  let tsθ := ts.map (BC.Value.substSymbols θ)
  let tsσ := tsθ.map (BC.Value.subst σ)
  let αsσ := αs.map (Option.map (BC.LftVar.rename σ.lft))
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormedRec.adt_iff.mp hw.toRec
  have hU := hd.unique hu
  subst U_d
  have hargsθ : ∀ v ∈ tsθ, v.WellFormedRec D Δ_s := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (hargs u hu).substSymbols θ
  have hargsσ : ∀ v ∈ tsσ, v.WellFormedRec D Δ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact subst_wellFormedRec_of_full hD hσ _ (hargsθ u hu)
  have hwθ : (BC.Value.adt T αs tsθ).WellFormedRec D Δ_s := by
    simpa only [BC.Value.substSymbols] using hw.toRec.substSymbols θ
  have hkθ : k < (T_d.fieldTypes n αs tsθ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hkσ : k < (T_d.fieldTypes n αsσ tsσ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := BC.TypeDecl.fieldTypes_wellFormedRec hD hd hw.toRec k hk
  have hfieldθ := BC.TypeDecl.fieldTypes_wellFormedRec hD hd hwθ k hkθ
  have hrelθ := BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    θ (substSymbols_wf_okRec θ hD hτ hargs) hd hn k hk
  have hrelσ := hrelθ.substRec hD (σ := σ) (hfield.substSymbols θ) hfieldθ
  have hrelη := hrelσ.substSymbols η
  have hraw : (T_d.fieldTypes n αs tsθ).map (BC.Value.subst σ) =
      T_d.fieldTypes n αsσ tsσ :=
    fieldTypes_subst hD hd (by simpa only [tsθ, List.length_map] using Nat.le_of_eq hτ)
  have hrawAt : (T_d.fieldTypes n αs tsθ)[k].subst σ =
      (T_d.fieldTypes n αsσ tsσ)[k] := by
    have he := congrArg (fun vs : List BC.Value => vs[k]?) hraw
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hkθ,
      List.getElem?_eq_getElem hkσ, Option.map_some, Option.some.injEq] using he
  have hconj (v : BC.Value) :
      ((v.substSymbols θ).subst σ).substSymbols η =
        instantiateValueWithSymbols ν σ (v.substSymbols ρ) := by
    rw [← BC.Value.substSymbols_comp]
    exact instantiateValueWithSymbols_conjugate ν σ η hη (v.substSymbols ρ)
  change BC.Value.LayoutEquivalent D
    (((T_d.fieldTypes n αs ts)[k].substSymbols θ).subst σ |>.substSymbols η)
    (((T_d.fieldTypes n αs tsθ)[k].subst σ).substSymbols η) at hrelη
  rw [hrawAt, hconj] at hrelη
  have hrel_last := BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    η (substSymbols_wf_okRec η hD (by simpa only [tsσ, tsθ, List.length_map] using hτ) hargsσ)
    hd hn k hkσ
  have happ : σ.applyLft = σ.lft := rfl
  simpa only [tsσ, tsθ, αsσ, List.map_map, Function.comp_def, hconj, happ] using
    hrelη.trans hrel_last

theorem unfold_cons_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {ts : List BC.Value} {n : Nat}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T αs ts).WellFormedV D Δ_s) :
    BC.Value.LayoutEquivalent D
      (.cons T n (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))
        (T_d.fieldTypes n (αs.map (Option.map (BC.LftVar.rename σ.applyLft)))
          (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))))
      (instantiateValueWithSymbols ν σ
        ((BC.Value.cons T n ts (T_d.fieldTypes n αs ts)).substSymbols ρ)) := by
  have hargs := (BC.Value.WellFormedV.adt_iff.mp hw).2.1
  simp only [BC.Value.substSymbols, instantiateValueWithSymbols]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi
    simp only [List.length_map] at hi
    have hwv := hargs _ (List.getElem_mem hi)
    have h₀ := compat_subst (σ := σ) hD hwv.arityOk (hwv.compat_substSymbols ρ)
    have h₁ := instantiateValueWithSymbols_compat ν σ η hη hD hσ (hwv.substSymbols ρ).toRec
    simpa only [List.getElem_map] using (h₀.trans h₁).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypes n αs ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
    simpa only [List.getElem_map] using
      (fieldTypes_instantiateRenamed_layout ν ρ σ η hη hD hσ hd hn hw k hk').symm

end BorrowCheck.LLBCA.Call
