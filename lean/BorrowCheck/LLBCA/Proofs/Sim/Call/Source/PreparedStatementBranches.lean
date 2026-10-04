module

public import BorrowCheck.BC.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

@[expose] public section

namespace BorrowCheck.BC

open private BorrowCheck.LLBCA.Call.simpIfs_eq_of_not_mem
  BorrowCheck.LLBCA.Call.simpIfs_wellFormed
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

theorem Value.substDecl_layout_args
    {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ts us : List Value}
    (hD : D.WellFormed) (hlen : T_d.typeVars.length = ts.length)
    (hlen' : ts.length = us.length)
    (ht : ∀ v ∈ ts, v.WellFormed D Δ)
    (hu : ∀ v ∈ us, v.WellFormed D Δ)
    (hr : ∀ i (hi : i < ts.length), LayoutEquivalent D ts[i] us[i]) :
    ∀ v : Value, v.WellFormed D T_d.boundTyVarCtx →
      LayoutEquivalent D (v.substDecl T_d αs ts) (v.substDecl T_d αs us) := by
  have hwt (v : Value) (hw : v.WellFormed D T_d.boundTyVarCtx) :
      (v.substDecl T_d αs ts).WellFormed D Δ :=
    hw.substDecl hD hlen ht hw.arityOk
  have hwu (v : Value) (hw : v.WellFormed D T_d.boundTyVarCtx) :
      (v.substDecl T_d αs us).WellFormed D Δ :=
    hw.substDecl hD (hlen.trans hlen') hu hw.arityOk
  intro v
  apply Value.rec
    (motive_1 := fun v => v.WellFormed D T_d.boundTyVarCtx →
      LayoutEquivalent D (v.substDecl T_d αs ts) (v.substDecl T_d αs us))
    (motive_2 := fun vs => ∀ v ∈ vs, v.WellFormed D T_d.boundTyVarCtx →
      LayoutEquivalent D (v.substDecl T_d αs ts) (v.substDecl T_d αs us))
    (t := v)
  case lit | symbolic =>
    intros
    simp only [Value.substDecl]
    exact .refl rfl
  case var =>
    intro a hw
    simp only [Value.substDecl]
    exact tyArg_layout T_d hlen' hr a
  case tuple =>
    intro vs ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl]
    refine .tuple rfl rfl (by simp only [List.length_map]) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl]
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  case shrBorrow =>
    intro α v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl]
    exact .shrBorrow rfl rfl (ih hw)
  case mutLoan =>
    intro α v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl]
    exact .mutLoan rfl rfl (ih hw)
  case shrLoan =>
    intro α v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl]
    exact .shrLoan rfl rfl (ih hw)
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl]
    exact .resBorrow rfl rfl (ihp hw.2.1) (ihf hw.2.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl]
    exact .resLoan rfl rfl (ihp hw.2.2.1) (ihc hw.2.2.2.1) (ihf hw.2.2.2.2)
  case box =>
    intro v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl]
    exact .box rfl rfl (ih hw)
  case adt =>
    intro T βs vs ih hw
    obtain ⟨⟨T_d', hd, hα, hτ⟩, hargs⟩ := WellFormed.adt_iff.mp hw
    simp only [Value.substDecl]
    refine .adt rfl rfl hd (by simp only [List.length_map]) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
  case cons =>
    intro T n vs fs ihv ihf hw
    obtain ⟨hvs, hdecl, hfs⟩ := WellFormed.cons_iff.mp hw
    simp only [Value.substDecl]
    refine .cons rfl rfl (by simp only [List.length_map]) ?_
      (by simp only [List.length_map]) ?_
    · intro i hi
      simp only [List.length_map] at hi
      have hw := hvs _ (List.getElem_mem hi)
      simpa only [List.getElem_map] using
        (ihv _ (List.getElem_mem hi) hw).compat hD (hwt _ hw) (hwu _ hw)
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihf _ (List.getElem_mem hi) (hfs _ (List.getElem_mem hi))
  case bot =>
    intro v ih hw
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl]
    exact .bot rfl rfl ((ih hw).compat hD (hwt _ hw) (hwu _ hw))
  case ifThenElse =>
    intro s left right ihl ihr hw
    simp only [Value.WellFormed] at hw
    simp only [Value.substDecl]
    exact .ifThenElse rfl rfl (ihl hw.2.1) (ihr hw.2.2)
  case nil =>
    intro v hv
    cases hv
  case cons =>
    intro v vs ih ihs w hw hwf
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih hwf
    · exact ihs w hw hwf

theorem TypeDecl.fieldTypes_layout_args
    {D : DeclCtx} {Δ : TyVarCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ts us : List Value} {n : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hlen : T_d.typeVars.length = ts.length) (hlen' : ts.length = us.length)
    (ht : ∀ v ∈ ts, v.WellFormed D Δ) (hu : ∀ v ∈ us, v.WellFormed D Δ)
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
  | bot hv hw | ifThenElse hv hw => cases hw

theorem Value.LayoutEquivalent.adt_right
    {D : DeclCtx} {v : Value} {T : String} {αs : List (Option Lifetime)} {ts : List Value}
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
  | bot hv hw | ifThenElse hv hw => cases hw

theorem Value.LayoutEquivalent.simpIfs
    {D : DeclCtx} {v w : Value} (h : LayoutEquivalent D v w) (symbol : SymbolId) (b : Bool) :
    LayoutEquivalent D (v.simpIfs symbol b) (w.simpIfs symbol b) := by
  induction h with
  | refl he => exact .refl (congrArg (Value.simpIfs symbol b) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      exact .mutBorrow rfl rfl ihp ihc
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      exact .shrBorrow rfl rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      exact .shrLoan rfl rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      exact .resBorrow rfl rfl ihp ihf
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      exact .resLoan rfl rfl ihp ihc ihf
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      exact .box rfl rfl ih
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      refine .cons rfl rfl hlent ht (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Value.simpIfs]
      exact .bot rfl rfl hc
  | @ifThenElse v w s a b' c d hv hw ha hb iha ihb =>
      subst hv; subst hw
      by_cases hs : symbol = s
      · subst s
        cases b with
        | false => simpa only [Value.simpIfs, ↓reduceIte, Bool.false_eq_true] using ihb
        | true => simpa only [Value.simpIfs, ↓reduceIte] using iha
      · simp only [Value.simpIfs, hs, ↓reduceIte]
        exact .ifThenElse rfl rfl iha ihb

theorem Env.LayoutEquivalent.simpIfs
    {D : DeclCtx} {Ω Ω' : Env} (h : LayoutEquivalent D Ω Ω') (symbol : SymbolId) (b : Bool) :
    LayoutEquivalent D (Ω.simpIfs symbol b) (Ω'.simpIfs symbol b) := by
  unfold LayoutEquivalent Env.simpIfs at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.simpIfs symbol b⟩ ih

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
  | @mutBorrow v w α p p' c c' hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases α with
      | none =>
          simp only [Value.expand]
          exact .mutBorrow rfl rfl hp hc
      | some α =>
          simp only [Value.expand]
          exact .mutBorrow rfl rfl hp ihc
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .shrBorrow rfl rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .mutLoan rfl rfl h
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .shrLoan rfl rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .resBorrow rfl rfl hp hf
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .resLoan rfl rfl hp ihc hf
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .box rfl rfl ih
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .adt rfl rfl hd hlen hs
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
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      simp only [Value.expand]
      exact .ifThenElse rfl rfl iha ihb

theorem Env.LayoutEquivalent.expand
    {D : DeclCtx} {Ω Ω' : Env} (h : LayoutEquivalent D Ω Ω') (symbol : SymbolId) (b : Bool) :
    LayoutEquivalent D (Ω.expand symbol b) (Ω'.expand symbol b) := by
  unfold LayoutEquivalent Env.expand at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.expand symbol b⟩ ih

theorem Env.simpIfs_wellFormed
    {D : DeclCtx} {Δ : TyVarCtx} {Ω : Env} (hD : D.WellFormed) (symbol : SymbolId) (b : Bool)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∀ p ∈ (Ω.simpIfs symbol b).bindings, p.2.WellFormed D Δ :=
  LLBCA.Call.simpIfs_wellFormed hD symbol b Ω hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

open private simpIfs_eq_of_not_mem
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

theorem instantiateRenamed_simpIfs
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (s : SymbolId) (b : Bool) (v : BC.Value) :
    (instantiateValueWithSymbols ν σ (v.substSymbols ρ)).simpIfs (ρ s) b =
      instantiateValueWithSymbols ν σ ((v.simpIfs s b).substSymbols ρ) := by
  apply BC.Value.rec
    (motive_1 := fun v =>
      (instantiateValueWithSymbols ν σ (v.substSymbols ρ)).simpIfs (ρ s) b =
        instantiateValueWithSymbols ν σ ((v.simpIfs s b).substSymbols ρ))
    (motive_2 := fun vs =>
      (((vs.map (BC.Value.substSymbols ρ)).map (instantiateValueWithSymbols ν σ)).map
        (BC.Value.simpIfs (ρ s) b)) =
      (((vs.map (BC.Value.simpIfs s b)).map (BC.Value.substSymbols ρ)).map
        (instantiateValueWithSymbols ν σ)))
    (t := v)
  case lit | symbolic | bot =>
    intros
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs]
  case var =>
    intro a
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs]
    exact simpIfs_eq_of_not_mem _ _ _ (havoid s a)
  case tuple =>
    intro vs ih
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs,
      ihp, ihc, ihf]
  case box =>
    intro v ih
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs, ih]
  case adt =>
    intro T αs vs ih
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs, ihv]
  case ifThenElse =>
    intro t left right ihl ihr
    by_cases hs : s = t
    · subst t
      cases b with
      | false =>
          simpa only [BC.Value.substSymbols, instantiateValueWithSymbols,
            BC.Value.simpIfs, ↓reduceIte, Bool.false_eq_true] using ihr
      | true =>
          simpa only [BC.Value.substSymbols, instantiateValueWithSymbols,
            BC.Value.simpIfs, ↓reduceIte] using ihl
    · have hne : ρ s ≠ ρ t := fun he => hs (hρ he)
      simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.simpIfs,
        hs, hne, ↓reduceIte, ihl, ihr]
  case nil => rfl
  case cons =>
    intro v vs ih ihs
    simp only [List.map_cons, ih, ihs]

theorem instantiateRenamedEnv_simpIfs
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (s : SymbolId) (b : Bool) (Ω : BC.Env) :
    (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ)).simpIfs (ρ s) b =
      instantiateEnvWithSymbols ν σ ((Ω.simpIfs s b).substSymbols ρ) := by
  simp only [instantiateEnvWithSymbols, BC.Env.simpIfs, BC.Env.substSymbols, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateRenamed_simpIfs ν ρ σ hρ havoid s b p.2)

theorem instantiateRenamed_expand
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (s : SymbolId) (b : Bool) (v : BC.Value) :
    (instantiateValueWithSymbols ν σ (v.substSymbols ρ)).expand (ρ s) b =
      instantiateValueWithSymbols ν σ ((v.expand s b).substSymbols ρ) := by
  apply BC.Value.rec
    (motive_1 := fun v =>
      (instantiateValueWithSymbols ν σ (v.substSymbols ρ)).expand (ρ s) b =
        instantiateValueWithSymbols ν σ ((v.expand s b).substSymbols ρ))
    (motive_2 := fun vs =>
      (((vs.map (BC.Value.substSymbols ρ)).map (instantiateValueWithSymbols ν σ)).map
        (BC.Value.expand (ρ s) b)) =
      (((vs.map (BC.Value.expand s b)).map (BC.Value.substSymbols ρ)).map
        (instantiateValueWithSymbols ν σ)))
    (t := v)
  case lit | bot | mutLoan | resBorrow | adt =>
    intros
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand]
  case symbolic =>
    intro t τ
    by_cases hs : s = t ∧ τ.isBool = true
    · simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
        hs, and_self, ↓reduceIte]
    · have hne : ¬ (ρ s = ρ t ∧ τ.isBool = true) := fun he => hs ⟨hρ he.1, he.2⟩
      simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
        hs, hne, ↓reduceIte]
  case var =>
    intro a
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand]
    exact BC.Value.expand_eq_self _ _ _ (havoid s a)
  case tuple =>
    intro vs ih
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    cases α with
    | none =>
        simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
          Option.map_none]
    | some α =>
        simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand,
          Option.map_some, ihc]
  case shrBorrow | shrLoan =>
    intro α v ih
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand, ih]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand, ihc]
  case box =>
    intro v ih
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand, ihv]
  case ifThenElse =>
    intro t left right ihl ihr
    simp only [BC.Value.substSymbols, instantiateValueWithSymbols, BC.Value.expand, ihl, ihr]
  case nil => rfl
  case cons =>
    intro v vs ih ihs
    simp only [List.map_cons, ih, ihs]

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
    {αs : List (Option Lifetime)} {ts : List BC.Value} {n : Nat}
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T αs ts).WellFormed D Δ) :
    BC.Compat D (.cons T n ts (T_d.fieldTypes n αs ts)) (.adt T αs ts) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  exact .consAdt rfl rfl hd hα.symm rfl (fun _ _ => .refl rfl) hn rfl rfl
    (fun _ _ => .refl rfl)

theorem unfold_cons_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts us : List BC.Value} {n : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hwt : (BC.Value.adt T αs ts).WellFormed D Δ)
    (hwu : (BC.Value.adt T αs us).WellFormed D Δ)
    (hlen : ts.length = us.length)
    (hr : ∀ i (hi : i < ts.length), BC.Value.LayoutEquivalent D ts[i] us[i]) :
    BC.Value.LayoutEquivalent D (.cons T n ts (T_d.fieldTypes n αs ts))
      (.cons T n us (T_d.fieldTypes n αs us)) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hwt
  have hU := hd.unique hu
  subst U_d
  have hargs' := (BC.Value.WellFormed.adt_iff.mp hwu).2
  refine .cons rfl rfl hlen ?_ ?_ ?_
  · intro i hi
    exact (hr i hi).compat hD (hargs _ (List.getElem_mem hi))
      (hargs' _ (List.getElem_mem (by omega)))
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    exact BC.TypeDecl.fieldTypes_layout_args hD hd hn hτ hlen hargs hargs' hr k hk

theorem folded_layout_front
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω_c Ω_a : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {αs αs_c : List (Option Lifetime)}
    {ts ts_c : List BC.Value} {branches : List (Nat × BC.Block)}
    {Ωs : Nat → BC.Env} (Φ : BC.Env → BC.Env) (V : Nat → BC.Value)
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (ha : BC.EnvAccess Ξ Ω p .immut (.adt T αs ts) π)
    (ha_c : BC.EnvAccess Γ Ω_c p .immut (.adt T αs_c ts_c) π)
    (hbounds : ∀ br ∈ branches, br.1 < T_d.constructors.length)
    (hwrites : ∀ k br, branches[k]? = some br →
      BC.EnvWrite Ω π (.cons T br.1 ts (T_d.fieldTypes br.1 αs ts)) (Ωs k))
    (hwrites_c : ∀ k br, branches[k]? = some br →
      BC.EnvWrite Ω_c π (V br.1) (Φ (Ωs k)))
    (hbridge : ∀ n < T_d.constructors.length,
      BC.Value.LayoutEquivalent D (.cons T n ts_c (T_d.fieldTypes n αs_c ts_c)) (V n))
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_s)
    (hwc : ∀ p ∈ Ω_c.bindings, p.2.WellFormed D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormed D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a Ω_c) :
    ∃ us, ∃ Es : Nat → BC.Env,
      BC.EnvAccess Γ Ω_a p .immut (.adt T αs_c us) π ∧
      ∀ k br, branches[k]? = some br →
        BC.EnvWrite Ω_a π (.cons T br.1 us (T_d.fieldTypes br.1 αs_c us)) (Es k) ∧
        BC.Env.LayoutEquivalent D (Es k) (Φ (Ωs k)) ∧
        (∀ p ∈ (Es k).bindings, p.2.WellFormed D Δ) ∧
        (∀ p ∈ (Ωs k).bindings, p.2.WellFormed D Δ_s) := by
  classical
  obtain ⟨v, ha_a, hv⟩ := hr.access ha_c
  obtain ⟨us, hlen, rfl, hargs⟩ := hv.adt_right
  have hwroot := envAccess_wellFormed hw ha
  have hwroot_c := envAccess_wellFormed hwc ha_c
  have hwroot_a := envAccess_wellFormed hwa ha_a
  have hsteps : ∀ i : Fin branches.length, ∃ E,
      BC.EnvWrite Ω_a π (.cons T branches[i.val].1 us
        (T_d.fieldTypes branches[i.val].1 αs_c us)) E ∧
      BC.Env.LayoutEquivalent D E (Φ (Ωs i.val)) ∧
      (∀ p ∈ E.bindings, p.2.WellFormed D Δ) ∧
      (∀ p ∈ (Ωs i.val).bindings, p.2.WellFormed D Δ_s) := by
    intro i
    have hget := List.getElem?_eq_getElem i.isLt
    have hn := hbounds _ (List.getElem_mem i.isLt)
    have hnew := (unfold_cons_layout hD hd hn hwroot_a hwroot_c hlen hargs).trans
      (hbridge _ hn)
    obtain ⟨E, he, hrE⟩ := hr.write hnew (hwrites_c i.val branches[i.val] hget)
    exact ⟨E, he, hrE,
      envWrite_wellFormed hD he (envAccess_read ha_a) hwa (unfold_cons_compat hd hn hwroot_a),
      envWrite_wellFormed hD (hwrites i.val branches[i.val] hget)
        (envAccess_read ha) hw (unfold_cons_compat hd hn hwroot)⟩
  choose Es hEs using hsteps
  let E : Nat → BC.Env := fun k => if hk : k < branches.length then Es ⟨k, hk⟩ else Ω_a
  refine ⟨us, E, ha_a, ?_⟩
  intro k br hget
  obtain ⟨hk, hbr⟩ := List.getElem?_eq_some_iff.mp hget
  subst br
  simpa only [E, dif_pos hk] using hEs ⟨k, hk⟩

theorem substSymbols_wf_ok
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl} {ts : List BC.Value}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hlen : T_d.typeVars.length = ts.length)
    (hw : ∀ v ∈ ts, v.WellFormed D Δ) :
    BC.SubstWfOk D T_d Δ ts (ts.map (BC.Value.substSymbols ρ)) := by
  refine ⟨hD, hlen, by simpa only [List.length_map] using hlen, hw, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (hw u hu).substSymbols ρ
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hw v hv).compat_substSymbols ρ |>.toShape

theorem unfold_cons_rename_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Value} {n : Nat}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T αs ts).WellFormed D Δ) :
    BC.Value.LayoutEquivalent D
      (.cons T n (ts.map (BC.Value.substSymbols ρ))
        (T_d.fieldTypes n αs (ts.map (BC.Value.substSymbols ρ))))
      ((BC.Value.cons T n ts (T_d.fieldTypes n αs ts)).substSymbols ρ) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  have hok := substSymbols_wf_ok ρ hD hτ hargs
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
    {αs : List (Option Lifetime)} {ts : List BC.Value} {n : Nat}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T αs ts).WellFormed D Δ_s)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs ts).length) :
    BC.Value.LayoutEquivalent D
      (instantiateValueWithSymbols ν σ ((T_d.fieldTypes n αs ts)[k].substSymbols ρ))
      ((T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
        (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ))))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  let tsθ := ts.map (BC.Value.substSymbols θ)
  let tsσ := tsθ.map (BC.Value.subst σ)
  let αsσ := αs.map (Option.map σ.applyLft)
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  have hargsθ : ∀ v ∈ tsθ, v.WellFormed D Δ_s := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (hargs u hu).substSymbols θ
  have hargsσ : ∀ v ∈ tsσ, v.WellFormed D Δ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact hσ _ (hargsθ u hu)
  have hwθ : (BC.Value.adt T αs tsθ).WellFormed D Δ_s := by
    simpa only [BC.Value.substSymbols] using hw.substSymbols θ
  have hkθ : k < (T_d.fieldTypes n αs tsθ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hkσ : k < (T_d.fieldTypes n αsσ tsσ).length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hfield := BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hk
  have hfieldθ := BC.TypeDecl.fieldTypes_wellFormed hD hd hwθ k hkθ
  have hrelθ := BC.TypeDecl.fieldTypes_substSymbols_layoutEquivalent
    θ (substSymbols_wf_ok θ hD hτ hargs) hd hn k hk
  have hrelσ := hrelθ.subst hD σ (hfield.substSymbols θ) hfieldθ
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
    η (substSymbols_wf_ok η hD (by simpa only [tsσ, tsθ, List.length_map] using hτ) hargsσ)
    hd hn k hkσ
  simpa only [tsσ, tsθ, αsσ, List.map_map, Function.comp_def, hconj] using
    hrelη.trans hrel_last

theorem unfold_cons_instantiateRenamed_layout
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {ts : List BC.Value} {n : Nat}
    (ν ρ : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T αs ts).WellFormed D Δ_s) :
    BC.Value.LayoutEquivalent D
      (.cons T n (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))
        (T_d.fieldTypes n (αs.map (Option.map σ.applyLft))
          (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))))
      (instantiateValueWithSymbols ν σ
        ((BC.Value.cons T n ts (T_d.fieldTypes n αs ts)).substSymbols ρ)) := by
  have hargs := (BC.Value.WellFormed.adt_iff.mp hw).2
  simp only [BC.Value.substSymbols, instantiateValueWithSymbols]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi
    simp only [List.length_map] at hi
    have hwv := hargs _ (List.getElem_mem hi)
    have h₀ := compat_subst (σ := σ) hD hwv.arityOk (hwv.compat_substSymbols ρ)
    have h₁ := instantiateValueWithSymbols_compat ν σ η hη hD hσ (hwv.substSymbols ρ)
    simpa only [List.getElem_map] using (h₀.trans h₁).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypes n αs ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
    simpa only [List.getElem_map] using
      (fieldTypes_instantiateRenamed_layout ν ρ σ η hη hD hσ hd hn hw k hk').symm

end BorrowCheck.LLBCA.Call
