module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubstDecl
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

@[expose] public section

namespace BorrowCheck.BC

open private BorrowCheck.LLBCA.Call.expand_eq_of_not_mem
  BorrowCheck.LLBCA.Call.expand_wellFormed
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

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
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length) (hex : T_d.ctorExists n = [])
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ) :
    BC.Compat D (.cons T n ts (T_d.fieldTypes n αs ts [])) (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
  have hempty : T_d.emptyExistsArgs n = [] := by simp [BC.TypeDecl.emptyExistsArgs, hex]
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Value.WellFormedV.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  exact .consAdt rfl rfl hd (by simpa only [List.length_map] using hα.symm) rfl
    (fun _ _ => .refl rfl) hn (by rw [hempty]) rfl
    (fun _ _ => .refl rfl)

/-- `no_shared` is invariant under symbol renaming. -/
theorem bcNoShared_substSymbols {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.NoShared τ Pi) (ρ : SymbolId → SymbolId) :
    BC.NoShared (τ.substSymbols ρ) Pi := by
  induction h with
  | empty hp => exact .empty hp
  | box hv hp _ ih =>
      subst hv
      simp only [BC.Value.substSymbols]
      exact .box rfl hp ih
  | mutBorrow hv hp _ ih =>
      subst hv
      simp only [BC.Value.substSymbols]
      exact .mutBorrow rfl hp ih
  | mutLoan hv hp _ ih =>
      subst hv
      simp only [BC.Value.substSymbols]
      exact .mutLoan rfl hp ih
  | resLoan hv hp _ ih =>
      subst hv
      simp only [BC.Value.substSymbols]
      exact .resLoan rfl hp ih
  | fieldTuple hv hg hp _ ih =>
      subst hv
      simp only [BC.Value.substSymbols]
      exact .fieldTuple rfl (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih
  | fieldCons hv hg hp _ ih =>
      subst hv
      simp only [BC.Value.substSymbols]
      exact .fieldCons rfl (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih

theorem bcEnvNoShared_substSymbols {Ω : BC.Env} {π : BC.Path}
    (h : BC.EnvNoShared Ω π) (ρ : SymbolId → SymbolId) :
    BC.EnvNoShared (Ω.substSymbols ρ) π := by
  cases h with
  | base hl hns =>
      exact .base (by simp only [BC.Env.lookup_substSymbols, hl, Option.map_some])
        (bcNoShared_substSymbols hns ρ)

/-- `no_shared` is invariant under layout equivalence. -/
theorem bcNoShared_layoutEquivalent {D : BC.DeclCtx} {v w : BC.Value} {Pi : BC.PathElems}
    (hl : BC.Value.LayoutEquivalent D v w) (h : BC.NoShared w Pi) : BC.NoShared v Pi := by
  induction hl generalizing Pi with
  | refl he =>
      subst he
      exact h
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | fieldTuple he hg hp hns =>
          cases he
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hg
          have hns' : BC.NoShared _ _ := hget ▸ hns
          exact .fieldTuple rfl (List.getElem?_eq_getElem (by omega)) hp (ih _ (by omega) hns')
      | box he | mutBorrow he | mutLoan he | resLoan he | fieldCons he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | mutBorrow he hP hns =>
          cases he
          exact .mutBorrow rfl hP (ihc hns)
      | box he | mutLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | shrBorrow hv hw _ _ =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | box he | mutBorrow he | mutLoan he | resLoan he | fieldTuple he | fieldCons he =>
          cases he
  | mutLoan hv hw ha iha =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | mutLoan he hP hns =>
          cases he
          exact .mutLoan rfl hP (iha hns)
      | box he | mutBorrow he | resLoan he | fieldTuple he | fieldCons he => cases he
  | shrLoan hv hw _ _ =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | box he | mutBorrow he | mutLoan he | resLoan he | fieldTuple he | fieldCons he =>
          cases he
  | resBorrow hv hw _ _ _ _ =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | box he | mutBorrow he | mutLoan he | resLoan he | fieldTuple he | fieldCons he =>
          cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | resLoan he hP hns =>
          cases he
          exact .resLoan rfl hP (ihc hns)
      | box he | mutBorrow he | mutLoan he | fieldTuple he | fieldCons he => cases he
  | box hv hw ha iha =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | box he hP hns =>
          cases he
          exact .box rfl hP (iha hns)
      | mutBorrow he | mutLoan he | resLoan he | fieldTuple he | fieldCons he => cases he
  | adt hv hw _ _ _ _ =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | box he | mutBorrow he | mutLoan he | resLoan he | fieldTuple he | fieldCons he =>
          cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | fieldCons he hg hp hns =>
          cases he
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hg
          have hns' : BC.NoShared _ _ := hget ▸ hns
          exact .fieldCons rfl (List.getElem?_eq_getElem (by omega)) hp (ih _ (by omega) hns')
      | box he | mutBorrow he | mutLoan he | resLoan he | fieldTuple he => cases he
  | bot hv hw _ =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | box he | mutBorrow he | mutLoan he | resLoan he | fieldTuple he | fieldCons he =>
          cases he
  | fnPtr hv hw _ _ _ _ _ =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | box he | mutBorrow he | mutLoan he | resLoan he | fieldTuple he | fieldCons he =>
          cases he
  | ifThenElse hv hw _ _ _ _ =>
      subst hv; subst hw
      cases h with
      | empty hp => exact .empty hp
      | box he | mutBorrow he | mutLoan he | resLoan he | fieldTuple he | fieldCons he =>
          cases he

/-- `no_shared` on environments is invariant under layout equivalence. -/
theorem bcEnvNoShared_layoutEquivalent {D : BC.DeclCtx} {Ω Ω' : BC.Env} {π : BC.Path}
    (hl : BC.Env.LayoutEquivalent D Ω Ω') (h : BC.EnvNoShared Ω' π) : BC.EnvNoShared Ω π := by
  cases h with
  | base hlk hns =>
      obtain ⟨v, hv, hr⟩ := hl.symm.lookup hlk
      exact .base hv (bcNoShared_layoutEquivalent hr.symm hns)

/-- The constructor view of a well-formed ADT type, at any existential lifetimes, is
    compatible with it. -/
theorem unfold_cons_compat_at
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
  have hwl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedL D Δ := hw.2
  have hcl : ∀ τ ∈ ts, τ.Closed := fun τ hτ' => (hargs τ hτ').closed
  refine .consAdt rfl rfl hd (by simpa only [List.length_map] using hα.symm) rfl
    (fun _ _ => .refl rfl) hn rfl (by simp only [BC.TypeDecl.fieldTypes, List.length_map]) ?_
  intro k hk
  exact BC.TypeDecl.fieldTypes_compatRec hD hd hwl hwl rfl hcl hcl k hk
    (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)

theorem unfold_cons_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts us : List BC.Value} {n : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hwt : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ)
    (hwu : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) us).WellFormedL D Δ)
    (hlen : ts.length = us.length)
    (hr : ∀ i (hi : i < ts.length), BC.Value.LayoutEquivalent D ts[i] us[i]) :
    BC.Value.LayoutEquivalent D (.cons T n ts (T_d.fieldTypes n αs ts []))
      (.cons T n us (T_d.fieldTypes n αs us [])) :=
  unfold_cons_layout_at hD hd hwt hwu hlen hr

theorem folded_layout_front
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω_c Ω_a : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {αs αs_c : List (Option BC.Lifetime)}
    {ts ts_c : List BC.Value} {branches : BC.PartialMap Nat BC.Block}
    {Ωs : Nat → BC.Env} {γs : Nat → List BC.Lifetime} (Φ : BC.Env → BC.Env)
    (V : Nat → BC.Value)
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (ha : BC.EnvAccess Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) ts) π)
    (ha_c : BC.EnvAccess Γ Ω_c p .immut (.adt T (αs_c.map BC.LftVar.ofOpt) ts_c) π)
    (hbounds : ∀ k ∈ branches, k < T_d.constructors.length)
    (hwrites : ∀ k b, branches[k]? = some b →
      BC.EnvWrite Ω π (.cons T k ts (T_d.fieldTypes k αs ts ((γs k).map some))) (Ωs k))
    (hwrites_c : ∀ k b, branches[k]? = some b →
      BC.EnvWrite Ω_c π (V k) (Φ (Ωs k)))
    (hbridge : ∀ n < T_d.constructors.length,
      BC.Value.LayoutEquivalent D
        (.cons T n ts_c (T_d.fieldTypes n αs_c ts_c ((γs n).map some))) (V n))
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (hwc : ∀ p ∈ Ω_c.bindings, p.2.WellFormedV D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a Ω_c) :
    ∃ us, ∃ Es : Nat → BC.Env,
      BC.EnvAccess Γ Ω_a p .immut (.adt T (αs_c.map BC.LftVar.ofOpt) us) π ∧
      ∀ k b, branches[k]? = some b →
        BC.EnvWrite Ω_a π (.cons T k us (T_d.fieldTypes k αs_c us ((γs k).map some))) (Es k) ∧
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
      BC.EnvWrite Ω_a π (.cons T k us (T_d.fieldTypes k αs_c us ((γs k).map some))) E ∧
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
        have hnew := (unfold_cons_layout_at hD hd hwroot_a hwroot_c.toL hlen hargs).trans
          (hbridge _ hn)
        obtain ⟨E, he, hrE⟩ := hr.write hnew (hwrites_c k b hget)
        refine ⟨E, ?_⟩
        intro b' hb'
        exact ⟨he, hrE,
          envWrite_wellFormed hD he (envAccess_read ha_a) hwa
            (unfold_cons_compat_at hD hd hn hwroot_a),
          envWrite_wellFormed hD (hwrites k b hget)
            (envAccess_read ha) hw (unfold_cons_compat_at hD hd hn hwroot)⟩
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

/-- `unfold_cons_rename_layout` at any existential lifetimes. -/
theorem unfold_cons_rename_layout_at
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

theorem unfold_cons_rename_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Value} {n : Nat}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedL D Δ)
    (hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).Closed) :
    BC.Value.LayoutEquivalent D
      (.cons T n (ts.map (BC.Value.substSymbols ρ))
        (T_d.fieldTypes n αs (ts.map (BC.Value.substSymbols ρ)) []))
      ((BC.Value.cons T n ts (T_d.fieldTypes n αs ts [])).substSymbols ρ) :=
  unfold_cons_rename_layout_at ρ hD hd hn hw hcl

end BorrowCheck.LLBCA.Call
