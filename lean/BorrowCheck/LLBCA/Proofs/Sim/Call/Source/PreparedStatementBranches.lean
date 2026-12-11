module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutArgs
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.BC

open private BorrowCheck.LLBCA.Call.expand_eq_of_not_mem
  BorrowCheck.LLBCA.Call.expand_wellFormed
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

theorem Ty.LayoutEquivalent.cons_head
    {D : DeclCtx} {v : Ty} {T : String} {n : Nat} {ts vs : List Ty}
    (h : LayoutEquivalent D v (.cons T n ts vs)) :
    ∃ us ws, v = .cons T n us ws := by
  cases h with
  | refl he => exact ⟨ts, vs, he⟩
  | cons hv hw =>
      cases hw
      exact ⟨_, _, hv⟩
  | tuple hv hw | mutBorrow hv hw | shrBorrow hv hw | mutLoan hv hw
  | shrLoan hv hw | resBorrow hv hw | resLoan hv hw | box hv hw | adt hv hw
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw | variants hv hw => cases hw

theorem Ty.LayoutEquivalent.adt_right
    {D : DeclCtx} {v : Ty} {T : String} {αs : List (Option Lifetime)} {ts : List Ty}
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
  | bot hv hw | ifThenElse hv hw | fnPtr hv hw | variants hv hw => cases hw

theorem Ty.LayoutEquivalent.expandFn
    {D : DeclCtx} {v w : Ty} (h : LayoutEquivalent D v w) (symbol : SymbolicId) (b : Bool) :
    LayoutEquivalent D (v.expandFn symbol b) (w.expandFn symbol b) := by
  induction h with
  | refl he => exact .refl (congrArg (Ty.expandFn symbol b) he)
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .mutBorrow rfl rfl ihp ihc
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .shrBorrow rfl rfl ih
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .shrLoan rfl rfl ih
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .resBorrow rfl rfl ihp ihf
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .resLoan rfl rfl ihp ihc ihf
  | box hv hw h ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .box rfl rfl ih
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      refine .cons rfl rfl hlent ht (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      exact .bot rfl rfl hc
  | @ifThenElse v w s a b' c d hv hw ha hb iha ihb =>
      subst hv; subst hw
      by_cases hs : symbol = s
      · subst s
        cases b with
        | false => simpa only [Ty.expandFn, ↓reduceIte, Bool.false_eq_true] using ihb
        | true => simpa only [Ty.expandFn, ↓reduceIte] using iha
      · simp only [Ty.expandFn, hs, ↓reduceIte]
        exact .ifThenElse rfl rfl iha ihb
  | fnPtr hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      simp only [Ty.expandFn]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
        (fun βs hβ i hi => ?_) (fun βs hβ => ?_)
      · simpa only [List.getElem_map, Ty.openLft_expand] using
          ihs βs hβ i (by simpa only [List.length_map] using hi)
      · simpa only [Ty.openLft_expand] using ih βs hβ
  | variants hv hw hlenτ hτ hV hnone hlenυ hs ih =>
      subst hv; subst hw
      rw [Ty.expandFn_variants, Ty.expandFn_variants]
      refine .variants rfl rfl hlenτ hτ (by simpa using hV) (fun n => by
        rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none]
        exact hnone n) ?_ ?_
      · intro n ws ws' hm hm'
        obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm
        obtain ⟨υs', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm'
        simpa using hlenυ n υs υs' h₀ h₀'
      · intro n ws ws' hm hm' k hk hk'
        obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm
        obtain ⟨υs', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hm'
        simpa only [List.getElem_map] using
          ih n υs υs' h₀ h₀' k (by simpa using hk) (by simpa using hk')

theorem Env.LayoutEquivalent.expandFn
    {D : DeclCtx} {Ω Ω' : Env} (h : LayoutEquivalent D Ω Ω') (symbol : SymbolicId) (b : Bool) :
    LayoutEquivalent D (Ω.expandFn symbol b) (Ω'.expandFn symbol b) := by
  unfold LayoutEquivalent Env.expandFn at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.expandFn symbol b⟩ ih

theorem Env.expand_wellFormed
    {D : DeclCtx} {Δ : TyVarCtx} {Ω : Env} (hD : D.WellFormed) (symbol : SymbolicId) (b : Bool)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ p ∈ (Ω.expandFn symbol b).bindings, p.2.WellFormedV D Δ :=
  LLBCA.Call.expand_wellFormed hD symbol b Ω hw

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

open private expand_eq_of_not_mem
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

theorem instantiateRenamed_expand
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds)
    (s : SymbolicId) (b : Bool) (v : BC.Ty) :
    (instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ)).expandFn (ρ s) b =
      instantiateValueWithSymbolicIds ν σ ((v.expandFn s b).substSymbolicIds ρ) := by
  revert σ havoid
  apply BC.Ty.rec
    (motive_1 := fun v => ∀ σ : BC.RenSubst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds) →
      (instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ)).expandFn (ρ s) b =
        instantiateValueWithSymbolicIds ν σ ((v.expandFn s b).substSymbolicIds ρ))
    (motive_2 := fun vs => ∀ σ : BC.RenSubst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds) →
      (((vs.map (BC.Ty.substSymbolicIds ρ)).map (instantiateValueWithSymbolicIds ν σ)).map
        (BC.Ty.expandFn (ρ s) b)) =
      (((vs.map (BC.Ty.expandFn s b)).map (BC.Ty.substSymbolicIds ρ)).map
        (instantiateValueWithSymbolicIds ν σ)))
    (motive_3 := fun V => ∀ vs, some vs ∈ V → ∀ σ : BC.RenSubst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds) →
      (((vs.map (BC.Ty.substSymbolicIds ρ)).map (instantiateValueWithSymbolicIds ν σ)).map
        (BC.Ty.expandFn (ρ s) b)) =
      (((vs.map (BC.Ty.expandFn s b)).map (BC.Ty.substSymbolicIds ρ)).map
        (instantiateValueWithSymbolicIds ν σ)))
    (motive_4 := fun vs? => ∀ vs, vs? = some vs → ∀ σ : BC.RenSubst,
      (∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds) →
      (((vs.map (BC.Ty.substSymbolicIds ρ)).map (instantiateValueWithSymbolicIds ν σ)).map
        (BC.Ty.expandFn (ρ s) b)) =
      (((vs.map (BC.Ty.expandFn s b)).map (BC.Ty.substSymbolicIds ρ)).map
        (instantiateValueWithSymbolicIds ν σ)))
    (t := v)
  case lit | symbolic | bot =>
    intros
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn]
  case var =>
    intro a σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn]
    exact expand_eq_of_not_mem _ _ _ (havoid s a)
  case tuple =>
    intro vs ih σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ih σ havoid]
  case mutBorrow =>
    intro α p c ihp ihc σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ihp σ havoid, ihc σ havoid]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ih σ havoid]
  case resBorrow =>
    intro α p β f ihp ihf σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ihp σ havoid, ihf σ havoid]
  case resLoan =>
    intro α p c β f ihp ihc ihf σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ihp σ havoid, ihc σ havoid, ihf σ havoid]
  case box =>
    intro v ih σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ih σ havoid]
  case adt =>
    intro T αs vs ih σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ih σ havoid]
  case cons =>
    intro T n ts vs iht ihv σ havoid
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ihv σ havoid]
  case fnPtr =>
    intro n C τs τ ihs ih σ havoid
    have hshift : ∀ s a, ρ s ∉ ((σ.shift.applyTy a).substSymbolicIds ν).symbolicIds := by
      intro s a
      simpa only [BC.RenSubst.applyTy, BC.RenSubst.shift, BC.Ty.substSymbolicIds_shiftLft,
        BC.Ty.symbolicIds_shiftLft] using havoid s a
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
      ihs σ.shift hshift, ih σ.shift hshift]
  case ifThenElse =>
    intro t left right ihl ihr σ havoid
    by_cases hs : s = t
    · subst t
      cases b with
      | false =>
          simpa only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
            BC.Ty.expandFn, ↓reduceIte, Bool.false_eq_true] using ihr σ havoid
      | true =>
          simpa only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
            BC.Ty.expandFn, ↓reduceIte] using ihl σ havoid
    · have hne : ρ s ≠ ρ t := fun he => hs (hρ he)
      simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, BC.Ty.expandFn,
        hs, hne, ↓reduceIte, ihl σ havoid, ihr σ havoid]
  case variants =>
    intro T τs V _ ihV σ havoid
    have hinst : ∀ W, instantiateValueWithSymbolicIds ν σ (.variants T τs W) =
        .variants T (τs.map (BC.Ty.subst σ))
          (W.map (Option.map (List.map (instantiateValueWithSymbolicIds ν σ)))) := by
      intro W
      simp only [instantiateValueWithSymbolicIds, BC.Ty.variants.injEq, true_and]
      congr 1
      funext υs?
      cases υs? <;> rfl
    rw [BC.Ty.substSymbolicIds_variants, hinst, BC.Ty.expandFn_variants,
      BC.Ty.expandFn_variants, BC.Ty.substSymbolicIds_variants, hinst,
      BC.Variants.map_optMap_map, BC.Variants.map_optMap_map, BC.Variants.map_optMap_map,
      BC.Variants.map_optMap_map]
    congr 1
    apply BC.Variants.map_optMap_congr
    intro υs hυs
    have h := ihV υs hυs σ havoid
    simp only [List.map_map] at h ⊢
    exact h
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs σ havoid
    simp only [List.map_cons, ih σ havoid, ihs σ havoid]
  case nil => exact BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BC.Variants.forall_cons h₀ h
  case none => exact BC.OptTys.forall_none
  case some => intro υs h; exact BC.OptTys.forall_some h

theorem instantiateRenamedEnv_expand
    (ν ρ : SymbolicId → SymbolicId) (σ : BC.RenSubst) (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds)
    (s : SymbolicId) (b : Bool) (Ω : BC.Env) :
    (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ)).expandFn (ρ s) b =
      instantiateEnvWithSymbolicIds ν σ ((Ω.expandFn s b).substSymbolicIds ρ) := by
  simp only [instantiateEnvWithSymbolicIds, BC.Env.expandFn, BC.Env.substSymbolicIds, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateRenamed_expand ν ρ σ hρ havoid s b p.2)

theorem unfold_cons_compat
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Ty} {n : Nat}
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ) :
    BC.Compat D (.cons T n ts (T_d.fieldTypes n αs ts)) (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs⟩ := BC.Ty.WellFormedV.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  exact .consAdtOld rfl rfl hd (by simpa only [List.length_map] using hα.symm) rfl
    (fun _ _ => .refl) hn rfl rfl
    (fun _ _ => .refl) hτ.symm

theorem unfold_cons_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts us : List BC.Ty} {n : Nat}
    {γs : List (Option BC.Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hwt : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ)
    (hwu : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) us).WellFormedL D Δ)
    (hlen : ts.length = us.length)
    (hr : ∀ i (hi : i < ts.length), BC.Ty.LayoutEquivalent D ts[i] us[i]) :
    BC.Ty.LayoutEquivalent D (.cons T n ts (T_d.fieldTypesExists n αs ts γs))
      (.cons T n us (T_d.fieldTypesExists n αs us γs)) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hwt
  have hU := hd.unique hu
  subst U_d
  have hargs' := (BC.Ty.WellFormedL.adt_iff.mp hwu).2
  refine .cons rfl rfl hlen ?_ ?_ ?_
  · intro i hi
    exact ((hr i hi).symm.compatV hD (hargs' _ (List.getElem_mem (by omega)))
      (hargs _ (List.getElem_mem hi))).symm
  · simp only [BC.TypeDecl.length_fieldTypesExists]
  · intro k hk
    exact BC.TypeDecl.fieldTypes_layout_args hD hd hτ hlen hargs hargs' hr k hk

/-- `no_shared` is kept by a layout equivalence (it only looks at constructors). -/
theorem noShared_of_layout {D : BC.DeclCtx} {w : BC.Ty} {P : BC.PathElems}
    (h : BC.NoShared w P) : ∀ {v : BC.Ty}, BC.Ty.LayoutEquivalent D v w →
      BC.NoShared v P := by
  induction h with
  | empty hP => exact fun _ => .empty hP
  | box hw hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .box rfl hP hn
      | box hv he ha => cases he; exact .box hv hP (ih ha)
      | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | adt | cons
      | bot | fnPtr | ifThenElse | variants => simp_all
  | mutBorrow hw hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .mutBorrow rfl hP hn
      | mutBorrow hv he hp hc => cases he; exact .mutBorrow hv hP (ih hc)
      | tuple | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot
      | fnPtr | ifThenElse | variants => simp_all
  | mutLoan hw hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .mutLoan rfl hP hn
      | mutLoan hv he ha => cases he; exact .mutLoan hv hP (ih ha)
      | tuple | mutBorrow | shrBorrow | shrLoan | resBorrow | resLoan | box | adt | cons | bot
      | fnPtr | ifThenElse | variants => simp_all
  | resLoan hw hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .resLoan rfl hP hn
      | resLoan hv he hp hc hf => cases he; exact .resLoan hv hP (ih hc)
      | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | box | adt | cons | bot
      | fnPtr | ifThenElse | variants => simp_all
  | fieldTuple hw hi hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .fieldTuple rfl hi hP hn
      | tuple hv he hlen hs =>
          cases he
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
          exact .fieldTuple hv (List.getElem?_eq_getElem (by omega)) hP (ih (hs _ (by omega)))
      | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons
      | bot | fnPtr | ifThenElse | variants => simp_all
  | fieldCons hw hi hP hn ih =>
      intro v hr
      subst hw
      cases hr with
      | refl he => subst he; exact .fieldCons rfl hi hP hn
      | cons hv he hlent ht hlen hs =>
          cases he
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
          exact .fieldCons hv (List.getElem?_eq_getElem (by omega)) hP (ih (hs _ (by omega)))
      | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt
      | bot | fnPtr | ifThenElse | variants => simp_all

/-- `no_shared` is kept by a renaming of the symbols. -/
theorem noShared_substSymbols {w : BC.Ty} {P : BC.PathElems} (ρ : SymbolicId → SymbolicId)
    (h : BC.NoShared w P) : BC.NoShared (w.substSymbolicIds ρ) P := by
  induction h with
  | empty hP => exact .empty hP
  | box hw hP hn ih =>
      subst hw
      simp only [BC.Ty.substSymbolicIds]
      exact .box rfl hP ih
  | mutBorrow hw hP hn ih =>
      subst hw
      simp only [BC.Ty.substSymbolicIds]
      exact .mutBorrow rfl hP ih
  | mutLoan hw hP hn ih =>
      subst hw
      simp only [BC.Ty.substSymbolicIds]
      exact .mutLoan rfl hP ih
  | resLoan hw hP hn ih =>
      subst hw
      simp only [BC.Ty.substSymbolicIds]
      exact .resLoan rfl hP ih
  | fieldTuple hw hi hP hn ih =>
      subst hw
      simp only [BC.Ty.substSymbolicIds]
      exact .fieldTuple rfl (by simp [hi]) hP ih
  | fieldCons hw hi hP hn ih =>
      subst hw
      simp only [BC.Ty.substSymbolicIds]
      exact .fieldCons rfl (by simp [hi]) hP ih

/-- `no_shared` at a path, through a renaming of the symbols and a layout equivalence. -/
theorem envNoShared_renamed_layout {D : BC.DeclCtx} {Ω Ω_a : BC.Env} {π : BC.Path}
    (ρ : SymbolicId → SymbolicId) (h : BC.EnvNoShared Ω π)
    (hr : BC.Env.LayoutEquivalent D Ω_a (Ω.substSymbolicIds ρ)) : BC.EnvNoShared Ω_a π := by
  cases h with
  | @base τ hl hn =>
      have hl' : (Ω.substSymbolicIds ρ).lookup π.pos = some (τ.substSymbolicIds ρ) := by
        simp only [BC.Env.lookup_substSymbolicIds, hl, Option.map_some]
      obtain ⟨w, hw, hrw⟩ := hr.symm.lookup hl'
      exact .base hw (noShared_of_layout (noShared_substSymbols ρ hn) hrw.symm)

/-- `unfold_cons_compat` at any existential lifetimes. -/
theorem unfold_cons_compat_exists
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Ty} {n : Nat}
    {γs : List (Option BC.Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ) :
    BC.Compat D (.cons T n ts (T_d.fieldTypesExists n αs ts γs))
      (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  refine .consAdtOld rfl rfl hd (by simpa only [List.length_map] using hα.symm) rfl
    (fun _ _ => .reflOld rfl) hn rfl
    (by simp only [BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.length_fieldTypes,
      BC.Constructor.types, List.length_map]) (fun k hk => ?_)
    hτ.symm
  exact BC.TypeDecl.fieldTypesExists_compat_fieldTypes hD hd hτ
    (fun τ hτ' => (hargs τ hτ').toLayout) k hk
    (by simpa only [BC.TypeDecl.length_fieldTypes, BC.TypeDecl.length_fieldTypesExists,
      BC.Constructor.types, List.length_map] using hk)

theorem folded_layout_front
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω_c Ω_a : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {αs αs_c : List (Option BC.Lifetime)}
    {ts ts_c : List BC.Ty} {branches : BC.PartialMap Nat BC.Block}
    {Ωs : Nat → BC.Env} {γs : Nat → List (Option BC.Lifetime)} (Φ : BC.Env → BC.Env)
    (V : Nat → BC.Ty)
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (ha : BC.Env.PlaceProj Ξ Ω p .immut (.adt T (αs.map BC.LftVar.ofOpt) ts) π)
    (ha_c : BC.Env.PlaceProj Γ Ω_c p .immut (.adt T (αs_c.map BC.LftVar.ofOpt) ts_c) π)
    (hbounds : ∀ k ∈ branches, k < T_d.constructors.length)
    (hwrites : ∀ k b, branches[k]? = some b →
      BC.Env.Write Ω π (.cons T k ts (T_d.fieldTypesExists k αs ts (γs k))) (Ωs k))
    (hwrites_c : ∀ k b, branches[k]? = some b →
      BC.Env.Write Ω_c π (V k) (Φ (Ωs k)))
    (hbridge : ∀ n < T_d.constructors.length,
      BC.Ty.LayoutEquivalent D (.cons T n ts_c (T_d.fieldTypesExists n αs_c ts_c (γs n))) (V n))
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (hwc : ∀ p ∈ Ω_c.bindings, p.2.WellFormedV D Δ)
    (hwa : ∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a Ω_c) :
    ∃ us, ∃ Es : Nat → BC.Env,
      BC.Env.PlaceProj Γ Ω_a p .immut (.adt T (αs_c.map BC.LftVar.ofOpt) us) π ∧
      ∀ k b, branches[k]? = some b →
        BC.Env.Write Ω_a π (.cons T k us (T_d.fieldTypesExists k αs_c us (γs k))) (Es k) ∧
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
      BC.Env.Write Ω_a π (.cons T k us (T_d.fieldTypesExists k αs_c us (γs k))) E ∧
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

theorem substSymbolicIds_wf_okRec
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl} {ts : List BC.Ty}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hlen : T_d.typeVars.length = ts.length)
    (hw : ∀ v ∈ ts, v.WellFormedL D Δ) (hcl : ∀ v ∈ ts, v.Closed) :
    BC.SubstWfOk D T_d Δ ts (ts.map (BC.Ty.substSymbolicIds ρ)) := by
  refine ⟨hD, hlen, by simpa only [List.length_map] using hlen, hw, ?_, ?_, hcl, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (hw u hu).substSymbolicIds (BC.Ty.ClosedIn.toLCv (hcl u hu)) ρ
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hw v hv).compat_substSymbolicIds (BC.Ty.ClosedIn.toLCv (hcl v hv)) ρ |>.toShape
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact BC.Ty.ClosedIn.substSymbolicIds ρ (hcl u hu)

theorem substSymbolicIds_wf_ok
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl} {ts : List BC.Ty}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hlen : T_d.typeVars.length = ts.length)
    (hw : ∀ v ∈ ts, v.WellFormed D Δ) :
    BC.SubstWfOk D T_d Δ ts (ts.map (BC.Ty.substSymbolicIds ρ)) :=
  substSymbolicIds_wf_okRec ρ hD hlen (fun v hv => (hw v hv).toL) (fun v hv => (hw v hv).closed)

theorem unfold_cons_rename_layout
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Ty} {n : Nat}
    {γs : List (Option BC.Lifetime)}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedL D Δ)
    (hcl : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).Closed) :
    BC.Ty.LayoutEquivalent D
      (.cons T n (ts.map (BC.Ty.substSymbolicIds ρ))
        (T_d.fieldTypesExists n αs (ts.map (BC.Ty.substSymbolicIds ρ)) γs))
      ((BC.Ty.cons T n ts (T_d.fieldTypesExists n αs ts γs)).substSymbolicIds ρ) := by
  obtain ⟨⟨U_d, hu, -, hτ⟩, hargs⟩ := BC.Ty.WellFormedL.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Tys.LC_iff] at hcl
  have hok := substSymbolicIds_wf_okRec ρ hD hτ hargs hcl.2
  simp only [BC.Ty.substSymbolicIds]
  refine .cons rfl rfl (by simp only [List.length_map]) ?_ ?_ ?_
  · intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ((hargs _ (List.getElem_mem hi)).compat_substSymbolicIds
        (BC.Ty.ClosedIn.toLCv (hcl.2 _ (List.getElem_mem hi))) ρ).symm
  · simp only [BC.TypeDecl.length_fieldTypesExists, List.length_map]
  · intro k hk
    have hk' : k < (T_d.fieldTypesExists n αs ts γs).length := by
      simpa only [BC.TypeDecl.length_fieldTypesExists] using hk
    simpa only [List.getElem_map] using
      (BC.TypeDecl.fieldTypesExists_substSymbolicIds_layoutEquivalent ρ hok hd hn k hk').symm

end BorrowCheck.LLBCA.Call
