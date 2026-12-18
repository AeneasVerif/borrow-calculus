module

public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.BL.Typing.RuleCallI
public import BorrowCheck.BL.Typing.ClockPtrI
public import BorrowCheck.BL.Typing.CallStepPtr
public import BorrowCheck.BL.Typing.RuleFnPtrI
public import BorrowCheck.BL.Typing.RuleFnGenI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: Eval-CallPtr: the callee's interpretation read through the merged naming. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock

variable {D : DeclCtx} [AdtsDecls D] {Δ : TyVarCtx} {σ : Subst} {F : Iface}

/-- **Mismatch (b) settled.** A declared type read by the callee is the image, through the merged naming, of
    BC's instantiation `Ty.substFunDecl f_d lγ τv`. -/
theorem shareIn_ptrCallee {f_d : FunDecl} {ι : Interp CAtom} {lγ : List Lifetime} {τv : List Ty} {τ : Ty}
    (hτ : τ.WellFormed D f_d.tyVarCtx) :
    shareIn (ι.subst (f_d.substParams (lγ.map some) τv)) τ = shareIn ι (Ty.substFunDecl f_d lγ τv τ) := by
  rw [← Ty.subst_funSubstParams]; exact (shareIn_subst_wf hτ).symm

/-- The callee's naming is the bracket's: the merged atoms of its actuals. -/
theorem ptrCallee_lft {f_d : FunDecl} (hc : LftOk f_d) {ι : Interp CAtom} {lγ : List Lifetime} {τv : List Ty}
    (hα : lγ.length = f_d.lifetimes.length) :
    (ι.subst (f_d.substParams (lγ.map some) τv)).lft =
      atNaming (fun α => ι.lft (some (callAct f_d lγ α))) (ι.lft none) (f_d.lftCtx hc).live := by
  rw [subst_call_lft_eq hc hα, callLft_eq_atNaming]

end BorrowCheck.BL.RulesI

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI] [LeafLitI GF D] [LeafFnI GF D]

/-- **The operands of a call through a pointer.** The pointer is read first, to PL's pointer to an item `g` that
    serves its type from now on (a fact kept in the clock); the arguments follow, to values fitting the inputs of
    `g`'s declaration. -/
theorem callPtr_ops (hD : D.WellFormed) (hX : ClExists GF CI interpI) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {op_f : Operand} {ops : List Operand} {n : Nat} {C : List LftVarConstraint} {τs τs' : List Ty} {τ_out : Ty}
    {αs : List Lifetime} {υs : List Ty} {Ωs : List Env}
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed D Δ)
    (hΩs : Ωs.length = ops.length + 1) (hυs : υs.length = ops.length)
    (hev0 : EvalOp D Δ Γ Ω op_f (.fnPtr n C τs τ_out) (Ωs[0]'(by omega)))
    (hsem0 : SemOpI GF D Δ Γ Ω op_f (.fnPtr n C τs τ_out) (Ωs[0]'(by omega)))
    (hev : ∀ k (hk : k < ops.length),
      EvalOp D Δ Γ (Ωs[k]'(by omega)) ops[k] (υs[k]'(by omega)) (Ωs[k + 1]'(by omega)))
    (hsem : ∀ k (hk : k < ops.length),
      SemOpI GF D Δ Γ (Ωs[k]'(by omega)) ops[k] (υs[k]'(by omega)) (Ωs[k + 1]'(by omega)))
    (hτs' : τs'.length = τs.length) (hopen : ∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].open (αs.map some)))
    (hsub : ∀ k (h₁ : k < υs.length) (h₂ : k < τs'.length), Subtype D Δ Γ ∅ υs[k] τs'[k])
    (hlen : ops.length = τs.length)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ)
    {E : PL.Env} {σ : Subst} {ι : Interp CAtom} {F : Iface} {J : tProp GF CI}
    (hA : AgreeI D Δ ι σ F) (hok : EnvInv D Δ Γ Ω) (hn : ∀ x τ, (x, τ) ∈ Ω.bindings → (E.lookup x).isSome)
    (S : PL.State) :
    stateInterp D S ∗ curEnv E ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J) ⊢
      |==> ∃ (g : String) (f_d : FunDecl) (τp : List Ty) (vs : List PL.Value),
        ⌜PL.EvalOp D S (op_f.subst σ) (.fnPtr g τp) ∧ D.HasFunDecl g f_d ∧ PtrArgs D f_d τp ∧
          List.Forall₂ (PL.EvalOp D S) (ops.map (Operand.subst σ)) vs ∧ vs.length = f_d.inputs.length ∧
          ∀ k (h₁ : k < vs.length) (h₂ : k < f_d.inputs.length),
            Fits D vs[k] (layoutOf (f_d.inputs[k].2.subst (ptrSubst f_d τp)))⌝ ∗
        stateInterp D S ∗ curEnv E ∗
        ClG ι F Γ iprop(ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗
          envOwnI GF D (envLoc E) ι (Ωs[ops.length]'(by omega)) ∗
          (Timed.fact (servedNode ι (Ty.fnPtr n C τs τ_out) g (τp.map Ty.shape)) ∗ J)) := by
  have hok0 : EnvInv D Δ Γ (Ωs[0]'(by omega)) :=
    ⟨(Inv.evalOp_valid hev0 hok.1).1, (Inv.evalOp_formed hev0 hok.2.1).1, Inv.evalOp_wf hD hev0 hok.2.2⟩
  have hn0 : ∀ x τ, (x, τ) ∈ (Ωs[0]'(by omega)).bindings → (E.lookup x).isSome := fun x τ hx => by
    have : x ∈ Ω.bindings.map Prod.fst := Inv.evalOp_names hev0 ▸ List.mem_map_of_mem (f := Prod.fst) hx
    obtain ⟨⟨y, τ'⟩, hy, rfl⟩ := List.mem_map.1 this
    exact hn _ τ' hy
  set φ := servedNode ι (Ty.fnPtr n C τs τ_out) with hφ
  have hread : ∀ v, iprop(RawI.ownVI (GF := GF) (shareIn ι (Ty.fnPtr n C τs τ_out)) v ∗
      envOwnI GF D (envLoc E) ι (Ωs[0]'(by omega)) ∗ J) ⊢@{tProp GF CI}
      ∃ g τp, ⌜v = .fnPtr g τp ∧ ∀ τ ∈ τp, τ.WellFormed D .empty⌝ ∧
        (envOwnI GF D (envLoc E) ι (Ωs[0]'(by omega)) ∗ (Timed.fact (φ g (τp.map Ty.shape)) ∗ J)) := by
    intro v
    rw [Sound.shareIn_fnPtr']
    iintro ⟨Hv, He, HJ⟩
    ihave ⟨%g, %τp, H⟩ := (ownVI_fnPtr_read (GF := GF) (D := D)) $$ Hv
    icases H with ⟨%hg, Hf⟩
    iexists g, τp
    iapply (and_intro (pure_intro hg) .rfl)
    iframe
  iintro H
  imod (hsem0 E σ ι F J hA hok hn S) $$ H with ⟨%v, %hv, HS, Hcur, Hcl⟩
  ihave Hcl := ((clG_mono (hread v)).trans (clG_exists hX)) $$ Hcl
  icases Hcl with ⟨%g, Hcl⟩
  ihave Hcl := (clG_exists hX) $$ Hcl
  icases Hcl with ⟨%τp, Hcl⟩
  icases clG_pure (P := iprop(⌜v = .fnPtr g τp ∧ ∀ τ ∈ τp, τ.WellFormed D .empty⌝ ∧
    (envOwnI GF D (envLoc E) ι (Ωs[0]'(Nat.lt_of_lt_of_eq (Nat.succ_pos _) hΩs.symm)) ∗
    (Timed.fact (φ g (τp.map Ty.shape)) ∗ J)))) and_elim_l $$ Hcl with ⟨%⟨hvg, hτpw⟩, Hcl⟩
  subst hvg
  ihave Hcl := (clG_mono (P := iprop(⌜PL.Value.fnPtr g τp = .fnPtr g τp ∧ ∀ τ ∈ τp, τ.WellFormed D .empty⌝ ∧
    (envOwnI GF D (envLoc E) ι (Ωs[0]'(Nat.lt_of_lt_of_eq (Nat.succ_pos _) hΩs.symm)) ∗
    (Timed.fact (φ g (τp.map Ty.shape)) ∗ J)))) and_elim_r) $$ Hcl
  imod (call_ops (GF := GF) (D := D) (J := iprop(Timed.fact (φ g (τp.map Ty.shape)) ∗ J))
    (Ls := υs.map (ι.layoutOf)) hυs hΩs (by simp [hυs]) hev hsem (fun k h₁ h₂ => by simp)
    hA hok0 hn0 S) $$ [HS Hcur Hcl] with ⟨%vs, %⟨hvs, hvl, hfit⟩, HS, Hcur, Hcl⟩
  · iframe
  have hDw : Adts.decls.WellFormed := (AdtsDecls.decls_eq (D := D)) ▸ hD
  have hτ' : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls Δ := (AdtsDecls.decls_eq (D := D)) ▸ hτ
  icases clG_fact_pure (φ := φ g (τp.map Ty.shape))
    (p := ∃ (f_d : FunDecl) (τr : List Ty) (τor : Ty) (Γm : LftCtx) (c : Lifetime → Lifetime) (γ : Lifetime)
      (lγ : List Lifetime) (τv : List Ty), Adts.decls.HasFunDecl g f_d ∧ τv.map Ty.shape = τp.map Ty.shape ∧
      PtrInst Adts.decls f_d τv τr τor αs Γm c γ lγ ∧ τr.length = τs.length ∧
      ∀ k (h₁ : k < τs.length) (h₂ : k < τr.length),
        ι.shapeOf (τs[k].open (αs.map some)) = ι.shapeOf (τr[k].open (αs.map some)))
    (by iintro ⟨Ho, He, #Hf, HJ⟩; isplitl []; · iexact Hf
        · iframe; iexact Hf)
    (fun w hi _ _ _ _ hv hw => ptrInst_open hDw hA hτ' hαlen hαlive hsat hlivek hliveout hv hw) $$ Hcl
    with ⟨%hp, Hcl⟩
  obtain ⟨f_d, τr, τor, Γm, c, γ, lγ, τv, hf, hshs, ⟨hγ, hlγ, hl, hin, hcons, hargs, hout, hca⟩, hτrl, hshp⟩ := hp
  rw [AdtsDecls.decls_eq (D := D)] at hf hargs hca
  rw [hτrl] at hin
  have hτvl : τv.length = τp.length := by
    have := congrArg List.length hshs; simpa using this
  imodintro
  iexists g, f_d, τp, vs
  isplitr
  · ipureintro
    refine ⟨hv, hf, ⟨hτvl ▸ hca.1, hτpw⟩, hvs, by simp at hvl; omega, fun k h₁ h₂ => ?_⟩
    have hk₀ : k < ops.length := by simp at hvl; omega
    have hfk := hfit k h₁ (by simp; omega)
    simp only [List.getElem_map] at hfk
    have hwk : f_d.inputs[k].2.WellFormed D f_d.tyVarCtx := (hD.funDecl hf).typesWf _
      (List.mem_append_left _ (List.mem_map.2 ⟨f_d.inputs[k], List.mem_append_left _ (List.getElem_mem h₂), rfl⟩))
    have hk' : k < τs'.length := by omega
    have hs1 := (hsub k (by omega) hk').toShape
    have e : τs'[k] = τs[k].open (αs.map some) := by
      have := hopen k (by omega); rw [List.getElem?_eq_getElem hk'] at this; exact Option.some.inj this
    have hs2 := (hargs k (by omega) f_d.inputs[k].1 f_d.inputs[k].2 (by simp [List.getElem?_eq_getElem h₂])).toShape
    have hc := shape_call hA (τs := τv) (αs := lγ.map some) (αs' := (PL.FunDecl.erasedArgs f_d).map some)
      hca.1 (fun j hj => Ty.WellFormed.names_mono (fun a ha => by simp [TyVarCtx.empty] at ha) _
        (hca.2 j hj).1) hwk
    have hs' : (τv.map (Ty.subst σ)).map Ty.shape = τp.map Ty.shape := by
      rw [← hshs, List.map_map]
      exact List.map_congr_left fun t ht => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        exact shape_subst_closed (hca.2 j hj).1 σ
    have hc' := hc.trans (shape_subst_params (hD.funDecl hf).2.1 (by simpa using hca.1) hs'
      (fun a ha => allTypeVars_of_wellFormed hwk a ha) _ ((PL.FunDecl.erasedArgs f_d).map some))
    have hsh : ι.shapeOf υs[k] = (f_d.inputs[k].2.subst (ptrSubst f_d τp)).shape :=
      (shapeOf_eq hs1).trans <| by
        rw [e, hshp k (by omega) (by omega), shapeOf_eq (Ty.shape_substLifetimes c _).symm]
        rw [shapeOf_eq hs2, ← Ty.subst_funSubstParams]
        exact hc'
    rw [layoutOf, ← hsh]
    simpa [Interp.layoutOf] using hfk
  iframe

/-- The inputs of a declaration at other types. -/
def zipTy (ins : List (String × Ty)) (ts : List Ty) : List (String × Ty) := List.zipWith (fun q τ => (q.1, τ)) ins ts

theorem zipTy_cells {α : Type} : ∀ {ins : List (String × Ty)} {ts : List Ty} {vs : List α}, ins.length = ts.length →
    ((zipTy ins ts).zip vs).map (fun q => (q.1.1, q.2)) = (ins.zip vs).map (fun q => (q.1.1, q.2))
  | [], [], _, _ => by simp [zipTy]
  | _ :: _, _ :: _, [], _ => by simp [zipTy]
  | q :: ins, τ :: ts, v :: vs, h => by
    simp only [zipTy, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact zipTy_cells (ins := ins) (ts := ts) (vs := vs) (by simpa using h)

theorem forall₂_zipTy {R : Ty → Ty → Prop} : ∀ {ins : List (String × Ty)} {ts : List Ty}, ins.length = ts.length →
    (∀ k (h₁ : k < ts.length) (h₂ : k < ins.length), R ts[k] ins[k].2) →
    List.Forall₂ (fun p p' => p.1 = p'.1 ∧ R p.2 p'.2) (zipTy ins ts) ins
  | [], [], _, _ => by simp [zipTy]
  | q :: ins, τ :: ts, h, hR => by
    simp only [zipTy, List.zipWith_cons_cons]
    exact .cons ⟨rfl, hR 0 (by simp) (by simp)⟩
      (forall₂_zipTy (by simpa using h) fun k h₁ h₂ => hR (k + 1) (by simpa using h₁) (by simpa using h₂))

/-- The callee entered through a pointer: the interpretation of the instance chosen at the bracket, its naming
    the bracket's. -/
def ptrCallee (ι : Interp CAtom) (f_d : FunDecl) (hc : LftOk f_d) (k : PtrQ × Atom) : Interp CAtom :=
  { ({ ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ }.subst (f_d.substParams (k.1.lγ.map some) k.1.τv)) with
    lft := atNaming (ptrBs f_d k) (ι.lft none) (f_d.lftCtx hc).live }

theorem ptrCallee_eq {ι : Interp CAtom} {f_d : FunDecl} {hc : LftOk f_d} {k : PtrQ × Atom}
    (h0 : k.1.ρm none = ι.lft none) (hlen : k.1.lγ.length = f_d.lifetimes.length) :
    ptrCallee ι f_d hc k =
      { ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ }.subst (f_d.substParams (k.1.lγ.map some) k.1.τv) := by
  have e := ptrCallee_lft (τv := k.1.τv) (ι := { ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ }) hc hlen
  simp only [Function.update_of_ne (show (none : Option Lifetime) ≠ some k.1.γ by simp), h0] at e
  have e' : atNaming (ptrBs f_d k) (ι.lft none) (f_d.lftCtx hc).live =
      ({ ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ }.subst (f_d.substParams (k.1.lγ.map some) k.1.τv)).lft := by
    rw [e]; rfl
  unfold ptrCallee
  rw [e']

/-- What a choice `k` of a call through a pointer at PL's type arguments `τp` gives: the caller's atom of `∅`, BC's
    premises on the callee's type arguments in the merged context, of the layouts of `τp`. -/
def PtrFacts (ι : Interp CAtom) (f_d : FunDecl) (τp : List Ty) (k : PtrQ × Atom) : Prop :=
  k.1.ρm none = ι.lft none ∧ CallArgs Adts.decls .empty f_d (k.1.Γm.freshBelow k.1.γ) k.1.τv ∧
    k.1.τv.map Ty.shape = τp.map Ty.shape

/-- **The callee's agreement through a pointer**: `AgreeI.ptrCall` at the merged naming and the callee's type
    arguments, then PL's arguments put in (`subst_congr`). -/
theorem agreeI_ptrCallee (hD : D.WellFormed) (ts : TypeSound D) (ms : MoveSound D) {Δ : TyVarCtx} {Γ : LftCtx}
    {g : String} {f_d : FunDecl} (hf : D.HasFunDecl g f_d) (hc : LftOk f_d) {σ : Subst} {ι : Interp CAtom} {F : Iface}
    (hA : AgreeI D Δ ι σ F) {τp : List Ty} (hτp : PtrArgs D f_d τp) {k : PtrQ × Atom} (hk : PtrFacts ι f_d τp k)
    {F' : Iface} {bd : CallBracketData (GF := GF) (C := CI) (interp := interpI) ι F Γ}
    (hr : ReturnsAt (interp := interpI) ι Γ F (f_d.lftCtx hc) (ptrCallee ι f_d hc k) F' bd) (hpf : PtrFrame k F') :
    AgreeI D f_d.tyVarCtx (ptrCallee ι f_d hc k) (ptrSubst f_d τp) F' := by
  obtain ⟨h0, ⟨hτl, hca⟩, hsh⟩ := hk
  have hca' : ∀ j (hj : j < k.1.τv.length), k.1.τv[j].WellFormed D .empty ∧ k.1.τv[j].symbolicIds = ∅ ∧
      k.1.τv[j].LiveLifetimes (k.1.Γm.freshBelow k.1.γ) ∧ (f_d.varIsMove j = true → k.1.τv[j].Moveable D .empty) ∧
      (f_d.varIsCopy j = true → Copyable D .empty k.1.τv[j]) ∧
      (f_d.varIsForget j = true → Forgettable D .empty (k.1.Γm.freshBelow k.1.γ) ∅ false k.1.τv[j]) := by
    rw [← AdtsDecls.decls_eq (D := D)]; exact hca
  have hnd := (hD.funDecl hf).2.1
  have h1 := hA.ptrCall (αc := k.1.lγ.map some) (αp := (PL.FunDecl.erasedArgs f_d).map some) ts ms hnd hτl
    (fun j hj => (hca' j hj).2.2.1)
    (fun j hj => Ty.WellFormed.names_mono (fun a ha => by simp [TyVarCtx.empty] at ha) _ (hca' j hj).1)
    (fun j hj hm => (hca' j hj).2.2.2.1 hm |>.closed (hca' j hj).1)
    (fun j hj hfo => Forgettable.retarget hD ((hca' j hj).2.2.2.2.2 hfo) (hca' j hj).1 (vs := [])
      (fun a ha => by simp [TyVarCtx.empty] at ha) (fun a ha => by simp [TyVarForget, TyVarCtx.empty] at ha))
    (fun j hj hco => ((hca' j hj).2.2.2.2.1 hco).closed (hca' j hj).1) (fun j hj => (hca' j hj).2.1) h0 hr hpf
  have h2 := AgreeI.args_congr (ι₁ := { ι with lft := Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ }.subst
      (f_d.substParams (k.1.lγ.map some) k.1.τv)) (ι₂ := ptrCallee ι f_d hc k) rfl (by
    show Function.update k.1.ρm (some k.1.γ) ⟨k.2, 0⟩ none = atNaming (ptrBs f_d k) (ι.lft none) (f_d.lftCtx hc).live none
    rw [Function.update_of_ne (by simp)]; exact h0) h1
  refine AgreeI.subst_congr h2 (fun a ha => ?_) (fun a ha => ?_)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show a ∈ f_d.typeVars from ha)
    rw [callSubst_tyVars_get hnd hτp.1 hi, callSubst_tyVars_get hnd (by simpa using hτl) hi, List.getElem_map,
      shape_subst_closed (hca' i (hτl ▸ hi)).1]
    have := congrArg (·[i]?) hsh
    simpa [List.getElem?_map, List.getElem?_eq_getElem (hτl ▸ hi), List.getElem?_eq_getElem (hτp.1 ▸ hi)]
      using this.symm
  · exact hτp.2 _ (callSubst_tyVars_mem hτp.1 ha)

/-- **The entry of a call through a pointer.** The arguments are put in the callee's cells at the caller's types (to
    which they are below), the bracket opens at the instance the registry's served fact gives, and there the cells
    pass to the callee's types by the orders handed over. -/
theorem callPtr_entry (hD : D.WellFormed) (ts : TypeSound D) (ms : MoveSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {g : String} {f_d : FunDecl} (hf : D.HasFunDecl g f_d) {τp : List Ty}
    (hτp : PtrArgs D f_d τp)
    {n : Nat} {C : List LftVarConstraint} {τs τs' : List Ty} {τ_out : Ty} {αs : List Lifetime} {υs : List Ty}
    (hαlen : αs.length = n)
    {ι : Interp CAtom} {ρ : Option Lifetime → CAtom} {N : List Lifetime} {τr : List Ty} {τor : Ty}
    (h0 : ρ none = ι.lft none) (hNΓ : ∀ x ∈ N, x ∉ Γ.live) (hout : ∀ x, x ∉ N → ρ (some x) = ι.lft (some x))
    (hNa : ∀ x ∈ N, ∃ a, ρ (some x) ∈ ι.args.codeAtoms a)
    (hτr : (Ty.fnPtr n C τr τor).WellFormed Adts.decls TyVarCtx.empty)
    (hrc : (Ty.fnPtr n C τr τor).ReadsCode (((Ty.fnPtr n C τs τ_out).resolve ι.sym).skelIn ι.args.codeSk)
      (ι.shapeOf (Ty.fnPtr n C τs τ_out)))
    (hsl : (Ty.fnPtr n C τr τor).slots.map ρ =
      ((Ty.fnPtr n C τs τ_out).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms)
    (hτrl : τr.length = τs.length)
    (hαlive : ∀ α ∈ αs, LftLive (Γ.addLives N) α)
    (hsat : (Γ.addLives N).SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τr, (τ.open (αs.map some)).LiveLifetimes (Γ.addLives N))
    (hliveout : (τor.open (αs.map some)).LiveLifetimes (Γ.addLives N))
    (hshk : ∀ k (h₁ : k < τs.length) (h₂ : k < τr.length),
      shareIn ι (τs[k].open (αs.map some)) = shareIn { ι with lft := ρ } (τr[k].open (αs.map some)))
    (hsho : shareIn ι (τ_out.open (αs.map some)) = shareIn { ι with lft := ρ } (τor.open (αs.map some)))
    (hτs' : τs'.length = τs.length) (hopen : ∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].open (αs.map some)))
    (hsub : ∀ k (h₁ : k < υs.length) (h₂ : k < τs'.length), Subtype D Δ Γ ∅ υs[k] τs'[k])
    (hwυ : ∀ k (h₁ : k < υs.length), υs[k].WellFormed D Δ)
    (hυl : υs.length = f_d.inputs.length) (hτl : τs.length = f_d.inputs.length)
    {E E_f : PL.Env} {Ωm : Env} {σ : Subst} {F : Iface} {J : tProp GF CI}
    (hA : AgreeI D Δ ι σ F) (hJ : Adm F J) {vs : List PL.Value} (hvl : vs.length = f_d.inputs.length) :
    iprop(([∗list] q ∈ (f_d.inputs.zip vs).map (fun q => (q.1.1, q.2)), Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ∗
      ClG ι F Γ iprop(ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗ envOwnI GF D (envLoc E) ι Ωm ∗
        (Timed.fact (servedNode ι (Ty.fnPtr n C τs τ_out) g (τp.map Ty.shape)) ∗ J))) ⊢@{IProp GF}
      |==> ∃ (k : PtrQ × Atom) (F' : Iface)
          (bd : CallBracketData (GF := GF) (C := CI) (interp := interpI) ι F Γ)
          (σs : List (Share CAtom BCK BC.Shape)),
        ⌜PtrFacts ι f_d τp k ∧ ReturnsAt (interp := interpI) ι Γ F (f_d.lftCtx (hD.funDecl hf).validLftCtx)
            (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) F' bd ∧
          bd.H_halves = envExAtoms σs ∧ (σs.flatMap exAtoms).Nodup ∧
          Adm F' iprop(leS (GF := GF) (Loc := PLoc) (shareIn (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) f_d.output)
              (shareIn ι (τ_out.open (αs.map some))) ∗
            callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J)) ∧
          AgreeI D f_d.tyVarCtx (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) (ptrSubst f_d τp) F'⌝ ∗
        ClG (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) F' (f_d.lftCtx (hD.funDecl hf).validLftCtx)
          iprop(([∗list] q ∈ f_d.inputs, ownI (shareIn (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) q.2)
              (envLoc E_f q.1)) ∗
            (leS (GF := GF) (Loc := PLoc) (shareIn (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) f_d.output)
              (shareIn ι (τ_out.open (αs.map some))) ∗
            callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J))) := by
  have hc := (hD.funDecl hf).validLftCtx
  have hwfT := (hD.funDecl hf).typesWf
  have hDw : Adts.decls.WellFormed := (AdtsDecls.decls_eq (D := D)) ▸ hD
  have hf' : Adts.decls.HasFunDecl g f_d := (AdtsDecls.decls_eq (D := D)) ▸ hf
  have hτs'i : τs'.length = f_d.inputs.length := hτs'.trans hτl
  set ιc : Interp CAtom := { ι with lft := ρ } with hιc
  set φ := servedNode ι (Ty.fnPtr n C τs τ_out) g (τp.map Ty.shape) with hφ
  set φr := servedRd ιc (((Ty.fnPtr n C τs τ_out).resolve ι.sym).skelIn ι.args.codeSk)
    (ι.shapeOf (Ty.fnPtr n C τs τ_out)) (Ty.fnPtr n C τr τor) g (τp.map Ty.shape) with hφr
  have hφφ : ∀ w, φ w → φr w := fun w h => by
    simp only [hφ, hφr, servedNode, servedRd] at h ⊢; rw [hsl]; exact h
  have hFF : Timed.fact φ ⊢@{tProp GF CI} Timed.fact φr := Timed.fact_mono hφφ
  have hconv : iprop(□ (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
        leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗
      Timed.liftI ([∗list] q ∈ (f_d.inputs.zip vs).map (fun q => (q.1.1, q.2)),
        Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ∗
      (ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗ envOwnI GF D (envLoc E) ι Ωm ∗ (Timed.fact φ ∗ J))) ⊢@{tProp GF CI}
      iprop((Timed.fact φr ∗ envOwnI GF D (envLoc E_f) ι ⟨zipTy f_d.inputs τs'⟩) ∗
        envOwnI GF D (envLoc E) ι Ωm ∗ J) := by
    have hrel : iprop(□ (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
          leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2))) ⊢@{tProp GF CI}
        □ (∀ (x : Ty × Share CAtom BCK BC.Shape × PLoc),
          ⌜(fun υ s => ∃ τ', (Subtype D Δ Γ ∅ υ τ' ∧ υ.WellFormed D Δ) ∧ s = shareIn ι τ') x.1 x.2.1⌝ →
          leF (shareIn ι x.1, x.2.2) (x.2.1, x.2.2)) := by
      iintro #H
      imodintro
      iintro %x %hx
      obtain ⟨τ', hs, he⟩ := hx
      ispecialize H $$ %(x.1, τ', x.2.2) %hs
      rw [he]
      iexact H
    iintro ⟨#HS, Hc, Hov, He, #Hf, HJ⟩
    ihave ⟨%σs, Hle, Hv⟩ := (ownVsI_open (GF := GF) (Loc := PLoc) (τs := υs.map (shareIn ι)) (vs := vs)) $$ Hov
    have hin := call_inputs_ownI (GF := GF) (D := D) (ι := ι) (ι' := ι) (E_f := E_f)
      (Rel := fun υ s => ∃ τ', (Subtype D Δ Γ ∅ υ τ' ∧ υ.WellFormed D Δ) ∧ s = shareIn ι τ')
      (ins := zipTy f_d.inputs τs') (υs := υs) (σs := σs) (vs := vs) (by simp [zipTy, hυl, hτs'i]) (by simp [zipTy, hvl, hτs'i])
      (fun k h₁ h₂ => ⟨τs'[k]'(by simp [zipTy] at h₂; omega), ⟨hsub k h₁ (by simp [zipTy] at h₂; omega), hwυ k h₁⟩,
        by simp [zipTy]⟩)
    rw [zipTy_cells (by omega)] at hin
    ihave #HS' := hrel $$ HS
    isplitr [He HJ]
    · isplitl []
      · iapply hFF; iexact Hf
      · unfold envOwnI
        iapply hin
        isplitl []
        · iexact HS'
        isplitl [Hc]
        · iexact Hc
        isplitl [Hle]
        · iexact Hle
        · iexact Hv
    · iframe
  have hsplit : iprop((Timed.fact φr ∗ envOwnI GF D (envLoc E_f) ι ⟨zipTy f_d.inputs τs'⟩) ∗
      envOwnI GF D (envLoc E) ι Ωm ∗ J) ⊢@{tProp GF CI}
      ∃ σs : List (Share CAtom BCK BC.Shape), ⌜(σs.flatMap exAtoms).Nodup⌝ ∧
        (([∗list] a ∈ (envExAtoms σs).toList, Timed.liftI (IslandsExTok.ExHalf a)) ∗
          (Timed.fact φr ∗ envOwnI GF D (envLoc E_f) ι ⟨zipTy f_d.inputs τs'⟩) ∗
          (envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J)) := by
    iintro ⟨Hinp, Henv, HJ⟩
    icases envOwnI_lend_exHalf (GF := GF) (D := D) (envLoc E) ι Ωm $$ Henv with ⟨%σs, %hnd, Hhv, Hhalf⟩
    iexists σs
    isplit
    · ipureintro; exact hnd
    · iframe Hhv Hinp Hhalf HJ
  refine (sep_mono_right (clG_subtype ts hA)).trans ?_
  refine (clG_in' (sep_left_comm.1.trans hconv)).trans ?_
  iintro Hcl
  ihave Hcl := ((clG_mono hsplit).trans (clG_exists clExists)) $$ Hcl
  icases Hcl with ⟨%σs, Hcl⟩
  icases clG_pure and_elim_l $$ Hcl with ⟨%hndEx, Hcl⟩
  ihave Hcl := clG_mono and_elim_r $$ Hcl
  have hbind : IslandsI.BindsSub (envExAtoms σs) iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J) :=
    bindsSub_mono (by simp) (bindsSub_sep (envHalfI_bindsSub (GF := GF)) (adm_bindsSub (H' := ∅) hJ))
  imod (clG_callServed (GF := GF) (Loc := PLoc) ts hA.codes hA.reads (ιc := ιc) (Γc := Γ.addLives N) rfl h0
    (fun w hi _ _ _ _ hv => ptr_ctx_seen hA h0 hNΓ hout hNa hv)
    (J_rem := iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J)) (H_halves := envExAtoms σs)
    hDw hf' hc
    (P := envOwnI GF D (envLoc E_f) ι ⟨zipTy f_d.inputs τs'⟩)
    envOwnI_stable envOwnI_noBusy
    (Timed.stable_sep (envHalfI_stable (GF := GF)) hJ.1)
    (noBusyT_sep (envHalfI_noBusy (GF := GF)) (adm_noBusy hJ))
    hbind
    (mk := ptrCallee ι f_d hc) (fun _ => rfl) hrc hτr hαlen hαlive hsat hlivek hliveout) $$ Hcl
    with ⟨%k, %bd, %F', %⟨⟨⟨h0, -, hcl, hsh, hI⟩, hpf⟩, hr, hHv, hAdmP⟩, Hcl⟩
  have hk : PtrFacts ι f_d τp k := ⟨h0, hI.2.2.2.2.2.2.2, hsh⟩
  obtain ⟨hγ, hlen, -, hin, -, hargs, -, -⟩ := hI
  have heq := ptrCallee_eq (hc := hc) h0 hlen
  have hAf : AgreeI D f_d.tyVarCtx (ptrCallee ι f_d hc k) (ptrSubst f_d τp) F' :=
    agreeI_ptrCallee hD ts ms hf hc hA hτp hk hr hpf
  have hR : ∀ τ τ' ℓ, (∃ τρ, shareIn ι τ = shareIn ιc τρ ∧ τρ.LiveLifetimes (Γ.addLives N) ∧
      (τρ.substLifetimes k.1.c).WellFormed Adts.decls .empty ∧
      Subtype Adts.decls .empty (k.1.Γm.freshBelow k.1.γ) ∅ (τρ.substLifetimes k.1.c)
        (Ty.substFunDecl f_d k.1.lγ k.1.τv τ') ∧ τ'.WellFormed D f_d.tyVarCtx) →
      iprop(□ ∀ x : (Ty × Ty × PLoc) ⊕ PLoc, ⌜PtrOrd (Γ.addLives N) k x⌝ →
        leF (ptrOrdL ιc f_d k x) (ptrOrdR ιc τor αs k x)) ⊢@{tProp GF CI}
      leF (shareIn ι τ, ℓ) (shareIn (ptrCallee ι f_d hc k) τ', ℓ) := fun τ τ' ℓ ⟨τρ, e, h1, h1', h2, h3⟩ => by
    rw [heq, shareIn_ptrCallee h3, e]
    exact intuitionistically_elim.trans ((forall_elim (Sum.inl (τρ, Ty.substFunDecl f_d k.1.lγ k.1.τv τ', ℓ))).trans
      (pure_imp_elim (show PtrOrd (Γ.addLives N) k (Sum.inl (τρ, Ty.substFunDecl f_d k.1.lγ k.1.τv τ', ℓ)) from
        ⟨h1, h1', h2⟩)))
  have h2 : List.Forall₂ (fun p p' => p.1 = p'.1 ∧ (∃ τρ, shareIn ι p.2 = shareIn ιc τρ ∧
      τρ.LiveLifetimes (Γ.addLives N) ∧ (τρ.substLifetimes k.1.c).WellFormed Adts.decls .empty ∧
      Subtype Adts.decls .empty (k.1.Γm.freshBelow k.1.γ) ∅ (τρ.substLifetimes k.1.c)
        (Ty.substFunDecl f_d k.1.lγ k.1.τv p'.2) ∧ p'.2.WellFormed D f_d.tyVarCtx)) (zipTy f_d.inputs τs') f_d.inputs :=
    forall₂_zipTy (ins := f_d.inputs) (ts := τs') (R := fun τ τ' => ∃ τρ, shareIn ι τ = shareIn ιc τρ ∧
      τρ.LiveLifetimes (Γ.addLives N) ∧ (τρ.substLifetimes k.1.c).WellFormed Adts.decls .empty ∧
      Subtype Adts.decls .empty (k.1.Γm.freshBelow k.1.γ) ∅ (τρ.substLifetimes k.1.c)
        (Ty.substFunDecl f_d k.1.lγ k.1.τv τ') ∧ τ'.WellFormed D f_d.tyVarCtx) (by omega) fun j h₁ h₂ => by
      have hj : j < τs.length := by omega
      have hjr : j < τr.length := by omega
      have e : τs'[j] = τs[j].open (αs.map some) := by
        have := hopen j hj; rw [List.getElem?_eq_getElem h₁] at this; exact Option.some.inj this
      refine ⟨τr[j].open (αs.map some), by rw [e]; exact hshk j hj hjr, hlivek _ (List.getElem_mem hjr),
        Ty.WellFormed.substLifetimes _ ((Ty.WellFormed.fnPtr_at hDw hτr hαlen).2.1 _ (List.getElem_mem hjr)),
        hargs j hjr f_d.inputs[j].1 f_d.inputs[j].2
        (by simp [List.getElem?_eq_getElem h₂]), hwfT _ (List.mem_append_left _
          (List.mem_map.2 ⟨f_d.inputs[j], List.mem_append_left _ (List.getElem_mem h₂), rfl⟩))⟩
  have hwo : f_d.output.WellFormed D f_d.tyVarCtx := hwfT _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hout : iprop(□ ∀ x : (Ty × Ty × PLoc) ⊕ PLoc, ⌜PtrOrd (Γ.addLives N) k x⌝ →
      leF (ptrOrdL ιc f_d k x) (ptrOrdR ιc τor αs k x)) ⊢@{tProp GF CI}
      leS (GF := GF) (Loc := PLoc) (shareIn (ptrCallee ι f_d hc k) f_d.output) (shareIn ι (τ_out.open (αs.map some))) := by
    rw [heq, shareIn_ptrCallee hwo, hsho]
    exact intuitionistically_elim.trans ((forall_elim (Sum.inr (envLoc E_f outVar))).trans
      ((pure_imp_elim (show PtrOrd (Γ.addLives N) k (Sum.inr (envLoc E_f outVar)) from trivial)).trans
        (Timed.fact_mono fun _ h => h.2)))
  have hfin : iprop(((□ ∀ x : (Ty × Ty × PLoc) ⊕ PLoc, ⌜PtrOrd (Γ.addLives N) k x⌝ →
      leF (ptrOrdL ιc f_d k x) (ptrOrdR ιc τor αs k x)) ∗
      (Timed.fact φr ∗ envOwnI GF D (envLoc E_f) ι ⟨zipTy f_d.inputs τs'⟩)) ∗
      callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J)) ⊢@{tProp GF CI}
      iprop(([∗list] q ∈ f_d.inputs, ownI (shareIn (ptrCallee ι f_d hc k) q.2) (envLoc E_f q.1)) ∗
        (leS (GF := GF) (Loc := PLoc) (shareIn (ptrCallee ι f_d hc k) f_d.output)
          (shareIn ι (τ_out.open (αs.map some))) ∗
        callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J))) := by
    have hu : envOwnI GF D (envLoc E_f) (ptrCallee ι f_d hc k) ⟨f_d.inputs⟩ ⊢@{tProp GF CI}
        [∗list] q ∈ f_d.inputs, ownI (shareIn (ptrCallee ι f_d hc k) q.2) (envLoc E_f q.1) := by
      unfold envOwnI; exact .rfl
    have hconvI := (sep_mono_right (sep_elim_right (P := Timed.fact φr))).trans (envOwnI_rel (GF := GF) (D := D) (η := envLoc E_f) (ι := ι)
      (ι' := ptrCallee ι f_d hc k) hR h2)
    iintro ⟨⟨#HO, HP⟩, HF⟩
    isplitl [HP]
    · iapply hu
      iapply hconvI
      isplitl []
      · iexact HO
      · iexact HP
    · ihave #Hl := hout $$ HO
      isplitl []
      · iexact Hl
      · iexact HF
  imodintro
  iexists k, F', bd, σs
  isplitr
  · ipureintro
    exact ⟨hk, hr, hHv, hndEx, adm_sep adm_fact hAdmP, hAf⟩
  · iapply (clG_mono hfin)
    iexact Hcl

/-- **The entry of a call through a served pointer**, at any pointer type: the reading of the pointer type is taken
    on the clock's world (`ptr_read`), then `callPtr_entry`. -/
theorem callPtr_entry_served (hD : D.WellFormed) (ts : TypeSound D) (ms : MoveSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {g : String} {f_d : FunDecl} (hf : D.HasFunDecl g f_d) {τp : List Ty}
    (hτp : PtrArgs D f_d τp)
    {n : Nat} {C : List LftVarConstraint} {τs τs' : List Ty} {τ_out : Ty} {αs : List Lifetime} {υs : List Ty}
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed D Δ)
    (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ)
    (hτs' : τs'.length = τs.length) (hopen : ∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].open (αs.map some)))
    (hsub : ∀ k (h₁ : k < υs.length) (h₂ : k < τs'.length), Subtype D Δ Γ ∅ υs[k] τs'[k])
    (hwυ : ∀ k (h₁ : k < υs.length), υs[k].WellFormed D Δ)
    (hυl : υs.length = f_d.inputs.length) (hτl : τs.length = f_d.inputs.length)
    {E E_f : PL.Env} {Ωm : Env} {σ : Subst} {ι : Interp CAtom} {F : Iface} {J : tProp GF CI}
    (hA : AgreeI D Δ ι σ F) (hJ : Adm F J) {vs : List PL.Value} (hvl : vs.length = f_d.inputs.length) :
    iprop(([∗list] q ∈ (f_d.inputs.zip vs).map (fun q => (q.1.1, q.2)), Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ∗
      ClG ι F Γ iprop(ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗ envOwnI GF D (envLoc E) ι Ωm ∗
        (Timed.fact (servedNode ι (Ty.fnPtr n C τs τ_out) g (τp.map Ty.shape)) ∗ J))) ⊢@{IProp GF}
      |==> ∃ (k : PtrQ × Atom) (F' : Iface)
          (bd : CallBracketData (GF := GF) (C := CI) (interp := interpI) ι F Γ)
          (σs : List (Share CAtom BCK BC.Shape)),
        ⌜PtrFacts ι f_d τp k ∧ ReturnsAt (interp := interpI) ι Γ F (f_d.lftCtx (hD.funDecl hf).validLftCtx)
            (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) F' bd ∧
          bd.H_halves = envExAtoms σs ∧ (σs.flatMap exAtoms).Nodup ∧
          Adm F' iprop(leS (GF := GF) (Loc := PLoc) (shareIn (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) f_d.output)
              (shareIn ι (τ_out.open (αs.map some))) ∗
            callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J)) ∧
          AgreeI D f_d.tyVarCtx (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) (ptrSubst f_d τp) F'⌝ ∗
        ClG (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) F' (f_d.lftCtx (hD.funDecl hf).validLftCtx)
          iprop(([∗list] q ∈ f_d.inputs, ownI (shareIn (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) q.2)
              (envLoc E_f q.1)) ∗
            (leS (GF := GF) (Loc := PLoc) (shareIn (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k) f_d.output)
              (shareIn ι (τ_out.open (αs.map some))) ∗
            callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J))) := by
  have hDw : Adts.decls.WellFormed := (AdtsDecls.decls_eq (D := D)) ▸ hD
  have hτ' : (Ty.fnPtr n C τs τ_out).WellFormed Adts.decls Δ := (AdtsDecls.decls_eq (D := D)) ▸ hτ
  iintro ⟨Hp, Hcl⟩
  icases clG_fact_pure (φ := servedNode ι (Ty.fnPtr n C τs τ_out) g (τp.map Ty.shape))
    (p := PtrRead ι Γ n C τs τ_out αs)
    (by iintro ⟨Ho, He, #Hf, HJ⟩; isplitl []; · iexact Hf
        · iframe; iexact Hf)
    (fun w hi _ _ _ _ _ hw => ptr_read hDw hA hτ' hαlen hαlive hsat hlivek hliveout hw) $$ Hcl
    with ⟨%hpk, Hcl⟩
  obtain ⟨ρ, N, τr, τor, h0, hNΓ, hout, hNa, hτr, hrc, hsl, hτrl, hαl', hsat', hlk', hlo', hshk, hsho⟩ := hpk
  iapply (callPtr_entry hD ts ms hf hτp hαlen h0 hNΓ hout hNa hτr hrc hsl hτrl hαl' hsat' hlk' hlo' hshk hsho
    hτs' hopen hsub hwυ hυl hτl hA hJ hvl)
  isplitl [Hp]
  · iexact Hp
  · iexact Hcl

theorem ret_shape_mono {E E_f : PL.Env} {p : Place} {σp : Subst} {f_d : FunDecl} {vs : List PL.Value}
    {X Y : IProp GF} (h : X ⊢ Y) :
    iprop(|==> ∃ v_out, curEnv E_f ∗ Mem.pt (GF := GF) (envLoc E_f outVar) v_out ∗
        ([∗list] q ∈ (callVars f_d σp vs).tail, ∃ v, Mem.pt (GF := GF) (envLoc E_f q.1) v) ∗
        (|==> ∃ (ℓp : PLoc) (Lp : Layout BC.Shape) (Rp : IProp GF),
          ⌜Fits D v_out Lp ∧ ∀ S v', ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ Rp -∗
            pointsTo ℓp.kind ℓp.path v' -∗ ⌜PL.Place D S p v' ℓp.path⌝⌝ ∗
          Rp ∗ Mem.cell (GF := GF) ℓp Lp ∗ (curEnv E -∗ Rp -∗ Mem.pt (GF := GF) ℓp v_out -∗ |==> X))) ⊢
    iprop(|==> ∃ v_out, curEnv E_f ∗ Mem.pt (GF := GF) (envLoc E_f outVar) v_out ∗
        ([∗list] q ∈ (callVars f_d σp vs).tail, ∃ v, Mem.pt (GF := GF) (envLoc E_f q.1) v) ∗
        (|==> ∃ (ℓp : PLoc) (Lp : Layout BC.Shape) (Rp : IProp GF),
          ⌜Fits D v_out Lp ∧ ∀ S v', ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ Rp -∗
            pointsTo ℓp.kind ℓp.path v' -∗ ⌜PL.Place D S p v' ℓp.path⌝⌝ ∗
          Rp ∗ Mem.cell (GF := GF) ℓp Lp ∗ (curEnv E -∗ Rp -∗ Mem.pt (GF := GF) ℓp v_out -∗ |==> Y))) := by
  iintro H
  imod H with ⟨%v, Hc, Ho, Hcs, H⟩
  imodintro
  iexists v
  iframe Hc Ho Hcs
  imod H with ⟨%ℓp, %Lp, %Rp, %hf, HR, Hcell, Hw⟩
  imodintro
  iexists ℓp, Lp, Rp
  isplitr [HR Hcell Hw]
  · ipureintro; exact hf
  iframe HR Hcell
  iintro Hcur HR Hp
  imod Hw $$ Hcur HR Hp with HX
  imodintro
  iapply h
  iexact HX

theorem postI_dropJ {E : PL.Env} {F : Iface} {ι : Interp CAtom} {J X : tProp GF CI} [Affine X] {Out : Set Outcome}
    {res : Result} : postI GF D σ E F ι iprop(X ∗ J) Out res ⊢ postI GF D σ E F ι J Out res := by
  unfold postI
  iintro ⟨%Γ', %Ω', %ι', %h, Hf, Hcl⟩
  iexists Γ', Ω', ι'
  isplitr
  · ipureintro; exact h
  iframe Hf
  iapply (clG_mono (sep_mono_right (sep_elim_right (P := X))))
  iexact Hcl

theorem repack_sub {X Y Z W : Type} {P : X → Prop} {A : X → Y → Z → W → Prop} {Φ : X → Y → Z → W → IProp GF} :
    (∃ (k : X) (y : Y) (z : Z) (w : W), ⌜P k ∧ A k y z w⌝ ∗ Φ k y z w) ⊢@{IProp GF}
      ∃ (k : {k // P k}) (y : Y) (z : Z) (w : W), ⌜A k.1 y z w⌝ ∗ Φ k.1 y z w := by
  iintro ⟨%k, %F', %bd, %σs, %⟨hk, h⟩, H⟩
  iexists ⟨k, hk⟩, F', bd, σs
  isplitr
  · ipureintro; exact h
  · iexact H

/-- **Eval-CallPtr at a non-generic item**, in the form the induction calls (the meanings of the
    premises, a `PlaceOracle`): BC's premises and the well-formedness of the pointer type (from the environment's). -/
theorem stmtI_callPtr_node [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (hD : D.WellFormed) (O : PlaceOracle GF D) (hX : ClExists GF CI interpI)
    (ts : TypeSound D) (ms : MoveSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {op_f : Operand} {ops : List Operand} {m : Nat} {τ_out τ'_out τ_dest : Ty} {π_dest : Path} {Ω' : Env}
    {n : Nat} {C : List LftVarConstraint} {C_o : List LftOptConstraint} {αs : List Lifetime}
    {τs τs' : List Ty} {Ωs : List Env} {υs : List Ty}
    (h₁ : s = .callPtr p op_f αs ops) (hΩs : Ωs.length = m + 1)
    (hev0 : EvalOp D Δ Γ Ω op_f (.fnPtr n C τs τ_out) (Ωs[0]'(by omega)))
    (hαlen : αs.length = n) (hαl : ∀ i (hi : i < αs.length), LftLive Γ αs[i])
    (hτs'k : ∀ k (hk : k < τs.length), τs'[k]? = some (τs[k].open (αs.map some)))
    (hτ'out : τ'_out = τ_out.open (αs.map some))
    (hCo : LftVarConstraint.open (αs.map some) 0 C = C_o.map LftOptConstraint.toVar) (hsat : Γ.SatisfiesList C_o)
    (hlive' : ∀ k (hk : k < τs'.length), Ty.LiveLifetimes Γ τs'[k]) (hliveout : Ty.LiveLifetimes Γ τ'_out)
    (hm : m = ops.length) (hτs : ops.length = τs.length) (hτs' : τs.length = τs'.length) (hυs : υs.length = m)
    (hev : ∀ k (hk : k < ops.length), EvalOp D Δ Γ (Ωs[k]'(by omega)) ops[k] (υs[k]'(by omega)) (Ωs[k + 1]'(by omega)))
    (hsub : ∀ k (hk : k < ops.length), Subtype D Δ Γ ∅ (υs[k]'(by omega)) (τs'[k]'(by omega)))
    (hp : O.ok Γ (Ωs[m]'(by omega)) p .mut τ_dest π_dest) (hfg : Forgettable D Δ Γ ∅ false τ_dest)
    (hcd : Compat D τ'_out τ_dest) (hw : Env.Write (Ωs[m]'(by omega)) π_dest τ'_out Ω')
    (hOut : Out = {.state .unit Γ Ω'})
    (hsem0 : SemOpI GF D Δ Γ Ω op_f (.fnPtr n C τs τ_out) (Ωs[0]'(by omega)))
    (hsem : ∀ k (hk : k < ops.length),
      SemOpI GF D Δ Γ (Ωs[k]'(by omega)) ops[k] (υs[k]'(by omega)) (Ωs[k + 1]'(by omega)))
    (hτ : (Ty.fnPtr n C τs τ_out).WellFormed D Δ)
    (hwυ : ∀ k (hk : k < ops.length), (υs[k]'(by omega)).WellFormed D Δ) (hwd : τ_dest.WellFormed D Δ) :
    SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁ hOut hτ'out hm
  intro E σ ι F J hA hJ hok
  have hsat' : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C) := by
    rw [LftVarConstraint.openFree, hCo, LftOptConstraint.map_toVar_toFree]; exact hsat
  have hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ := fun τ hτm => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτm
    have e := hτs'k j hj
    rw [List.getElem?_eq_getElem (by omega)] at e
    rw [← Option.some.inj e]; exact hlive' j (by omega)
  have hαlive : ∀ α ∈ αs, LftLive Γ α := fun α hα => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα; exact hαl i hi
  have hok0 : EnvOk D Γ (Ωs[0]'(by omega)) :=
    ⟨(Inv.evalOp_valid hev0 hok.1).1, (Inv.evalOp_formed hev0 hok.2.1).1⟩
  have hokm : EnvOk D Γ (Ωs[ops.length]'(by omega)) :=
    Inv.chain (I := fun Ω => EnvOk D Γ Ω) hΩs hok0 (fun i hi h => ⟨(Inv.evalOp_valid (hev i hi) h.1).1,
      (Inv.evalOp_formed (hev i hi) h.2).1⟩) ops.length le_rfl
  have hwm : Env.WellFormed D Δ (Ωs[ops.length]'(by omega)) :=
    Inv.chain (I := Env.WellFormed D Δ) hΩs (Inv.evalOp_wf hD hev0 hok.wf)
      (fun i hi h => Inv.evalOp_wf hD (hev i hi) h) ops.length le_rfl
  have hnmc : (Ωs[ops.length]'(by omega)).bindings.map Prod.fst = Ω.bindings.map Prod.fst :=
    (Inv.chain (I := fun Ω => Ω.bindings.map Prod.fst = (Ωs[0]'(by omega)).bindings.map Prod.fst) hΩs rfl
      (fun i hi h => (Inv.evalOp_names (hev i hi)).trans h) ops.length le_rfl).trans (Inv.evalOp_names hev0)
  have hτv : (τ_out.open (αs.map some)).ValidLifetimes Γ := Ty.LiveLifetimes.allValid _ hliveout
  have hok' : EnvOk D Γ Ω' := ⟨Inv.envAll_write hokm.1 hτv hw, Inv.write_formed hD hokm.2 (O.toBC hp) hcd hw⟩
  have hυl : υs.length = ops.length := hυs
  have hτs'' : τs'.length = τs.length := hτs'.symm
  have hsub' : ∀ k (h₁ : k < υs.length) (h₂ : k < τs'.length), Subtype D Δ Γ ∅ υs[k] τs'[k] :=
    fun k h₁ h₂ => hsub k (by omega)
  have hdecl : ∀ g f_d τp, D.HasFunDecl g f_d → PtrArgs D f_d τp →
      (∀ vs : List PL.Value, vs.length = f_d.inputs.length →
        ((callVars f_d (ptrSubst f_d τp) vs).map Prod.fst).Nodup) ∧
      ∀ τ ∈ f_d.output :: (f_d.inputs ++ f_d.locals).map Prod.snd, (τ.subst (ptrSubst f_d τp)).WellFormed D .empty :=
    fun g f_d τp hf htv => by
      have hwfd := hD.funDecl hf
      refine ⟨fun vs hl => by rw [callVars_names' hl]; exact names_nodup hwfd, fun τ hτm => ?_⟩
      have hground : ∀ a ∈ f_d.tyVarCtx.names, ((ptrSubst f_d τp).tyVars a).WellFormed D .empty := fun a ha =>
        htv.2 _ (callSubst_tyVars_mem htv.1 ha)
      exact (hwfd.typesWf τ (by
        rcases List.mem_cons.1 hτm with rfl | h
        · exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ h)).subst_ground PLDecls.wf hground
  simp only [Statement.subst]
  unfold plFrame
  iintro ⟨HC, ⟨Hcur, %hn, #HLf⟩, Hcl⟩
  have hshm : Ω.SameShapes (Ωs[ops.length]'(by omega)) :=
    Inv.chain (I := fun Ω₁ => Env.SameShapes Ω Ω₁) hΩs (Inv.evalOp_shapes hev0)
      (fun i hi h => Inv.sameShapes_trans h (Inv.evalOp_shapes (hev i hi))) ops.length le_rfl
  ihave #HLm := frameLaid_mono hshm $$ HLf
  have hnm : ∀ x τ, (x, τ) ∈ (Ωs[ops.length]'(by omega)).bindings → (E.lookup x).isSome := fun x τ hx => by
    have : x ∈ Ω.bindings.map Prod.fst := hnmc ▸ List.mem_map_of_mem (f := Prod.fst) hx
    obtain ⟨⟨y, τ'⟩, hy, rfl⟩ := List.mem_map.1 this
    exact hn _ τ' hy
  let φ := servedNode ι (Ty.fnPtr n C τs τ_out)
  let Jk : (f_d : FunDecl) → LftOk f_d → PtrQ × Atom → tProp GF CI := fun f_d hc k =>
    iprop(leS (GF := GF) (Loc := PLoc) (shareIn (ptrCallee ι f_d hc k) f_d.output)
      (shareIn ι (τ_out.open (αs.map some))) ∗ J)
  iapply (BorrowCheck.PL.Logic.wp_post_state (D := D)
    (Φ := fun r => iprop(|==> postI GF D σ E F ι J {.state .unit Γ Ω'} r)) fun res S => by
      iintro ⟨HS, HP⟩
      imod HP
      imodintro
      iframe)
  iapply (wp_callPtr_ex (P := ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι Ω ∗ J))
    (P' := fun g f_d τp vs => iprop(⌜ops.length = f_d.inputs.length⌝ ∗ ClG ι F Γ iprop(ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗
      envOwnI GF D (envLoc E) ι (Ωs[ops.length]'(by omega)) ∗ (Timed.fact (φ g (τp.map Ty.shape)) ∗ J))))
    (R := fun g f_d τp E_f => iprop(∃ (hf : D.HasFunDecl g f_d) (k : {k : PtrQ × Atom // PtrFacts ι f_d τp k}),
      callRetAt GF D E ι F Γ (f_d.lftCtx (hD.funDecl hf).validLftCtx) (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k.1)
        (Ωs[ops.length]'(by omega)) (Jk f_d (hD.funDecl hf).validLftCtx k.1) f_d (hD.funDecl hf).validLftCtx E_f))
    (Q := iprop(|==> postI GF D σ E F ι J {.state .unit Γ Ω'} .unit))
    (Φ := fun r => iprop(|==> postI GF D σ E F ι J {.state .unit Γ Ω'} r))
    hdecl fun S => by
      refine (callPtr_ops hD hX hτ hΩs hυl hev0 hsem0 hev hsem hτs'' hτs'k hsub' hτs hαlen hαlive hsat'
        hlivek hliveout hA hok hn S).trans (BIUpdate.mono ?_)
      iintro ⟨%g, %f_d, %τp, %vs, %⟨h1, h2, h3, h4, h5, h6⟩, HS, Hcur, Hcl⟩
      iexists g, f_d, τp, vs
      isplitr
      · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6⟩
      iframe
      ipureintro
      have := h4.length_eq
      simp at this; omega)
  isplitl [Hcur]
  · iexact Hcur
  isplitl [Hcl]
  · iexact Hcl
  isplitl [HC]
  · iintro %g %f_d %τp %vs %⟨hf, htv, hlv⟩ !> %E_f %hfr Hcurf ⟨%hlo, HP⟩ #HFL Hcells
    have hc := (hD.funDecl hf).validLftCtx
    iapply (wpB_monoI (D := D) (b := Block.subst (ptrSubst f_d τp) f_d.body) (Φ := fun res => iprop(⌜res = .return⌝ ∗
      ∃ k : {k : PtrQ × Atom // PtrFacts ι f_d τp k}, callRetAt GF D E ι F Γ (f_d.lftCtx (hD.funDecl hf).validLftCtx)
        (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k.1) (Ωs[ops.length]'(by omega))
        (Jk f_d (hD.funDecl hf).validLftCtx k.1) f_d (hD.funDecl hf).validLftCtx E_f)) fun res => by
      iintro ⟨%hr, %k, H⟩
      isplitr
      · ipureintro; exact hr
      iexists hf, k
      iexact H)
    iapply (call_body_entered hD hf (Qt := {k : PtrQ × Atom // PtrFacts ι f_d τp k})
      (ιk := fun k => ptrCallee ι f_d (hD.funDecl hf).validLftCtx k.1) (Ωm := Ωs[ops.length]'(hΩs ▸ Nat.lt_succ_self _))
      (Jk := fun k => Jk f_d (hD.funDecl hf).validLftCtx k.1)
      (Jp := fun k => leS (GF := GF) (Loc := PLoc)
        (shareIn (ptrCallee ι f_d (hD.funDecl hf).validLftCtx k.1) f_d.output)
        (shareIn ι (τ_out.open (αs.map some))))
      (J_base := J) hJ.1 (fun _ => .rfl) hlv hfr
      ((callPtr_entry_served hD ts ms hf htv hτ hαlen hαlive hsat' hlivek hliveout hτs'' hτs'k hsub'
        (fun k h₁ => hwυ k (by omega)) (by omega) (by omega) hA hJ hlv).trans (BIUpdate.mono repack_sub)))
    iframe
    iexact HFL
  isplitl []
  · iintro %g %f_d %τp %vs %⟨hf, htv, hlv⟩ %E_f ⟨%hf', %kk, HR⟩
    have hc := (hD.funDecl hf').validLftCtx
    obtain ⟨k, hk⟩ := kk
    iapply (ret_shape_mono (D := D) (postI_dropJ (D := D) (J := J)
      (X := leS (GF := GF) (Loc := PLoc) (shareIn (ptrCallee ι f_d hc k) f_d.output)
        (shareIn ι (τ_out.open (αs.map some))))))
    have hout : Jk f_d hc k ⊢@{tProp GF CI} iprop(leS (GF := GF) (Loc := PLoc) (shareIn (ptrCallee ι f_d hc k) f_d.output)
        (shareIn ι (τ_out.open (αs.map some))) ∗ Jk f_d hc k) :=
      (sep_mono_left persistent_sep_dup_mp).trans sep_assoc.1
    iapply (call_ret_gen hD O hX ts ms hf' (ι' := ptrCallee ι f_d hc k) (τ_w := τ_out.open (αs.map some))
      (σp := ptrSubst f_d τp) hp hfg hcd hw hwd hok' (J := Jk f_d hc k) hout hA (hokm.inv hwm) hnm hlv)
    isplitl []
    · iexact HLm
    · iexact HR
  · iintro HQ
    iexact HQ

/-- **Rv-FnPtr**, in the form the induction calls: BC's premises. The witness is the item at the shapes of
    the arguments read through `ι`, served (at the clock's worlds) by the signature at the readings of the arguments,
    in the clock's context joined with the readings' contexts. -/
theorem rvI_fnPtr_node [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (hD : D.WellFormed) (hX : ClExists GF CI interpI) (ts : TypeSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : Rvalue} {Γ' : LftCtx} {f : String} {f_d : FunDecl} {n : Nat}
    {αs : List LftVar} {τs : List Ty} {βs : List Lifetime} {τ_fn : Ty} {C : List LftVarConstraint}
    {C_o : List LftOptConstraint} {τs' : List Ty} {τ' : Ty}
    (h₁ : rv = .fnPtr f n αs τs) (hf : D.HasFunDecl f f_d) (hα : αs.length = f_d.lifetimes.length)
    (hτl : τs.length = f_d.typeVars.length) (hfr : Fresh n βs (Γ.lifetimes ∪ LftVar.lifetimesOf αs ∪ Tys.lifetimes τs))
    (hτfn : τ_fn = D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs)
    (hsig : D.fnSig f βs (LftVar.openFreeList (βs.map some) αs) τs = .fnPtr n C τs' τ')
    (hlv : ∀ i (hi : i < αs.length), LftLiveOpt (Γ.addLives βs) (LftVar.openFree (βs.map some) αs[i]))
    (hCo : LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar) (hΓ' : Γ' = Γ.extend βs C_o)
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ' ∅ false τs[j])
    (hsym : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅) :
    SemRvI GF D hD Δ Γ Ω rv τ_fn Ω := by
  have hev : EvalRv D Δ Γ Ω rv τ_fn Ω :=
    .fnPtr h₁ hf hα hτl hfr hτfn hsig hlv hCo hΓ' hlive hwf hmove hcopy hforget hsym
  refine assign_tail hD hX ts hev ?_
  subst h₁ hΓ'
  have hDA : Adts.decls = D := AdtsDecls.decls_eq
  have hsigτ : τ_fn = f_d.sig βs (LftVar.openFreeList (βs.map some) αs) τs := by
    rw [hτfn]; unfold DeclCtx.fnSig; rw [hf]
  have eτ : τ_fn = .fnPtr n C τs' τ' := hτfn.trans hsig
  intro E σ ι F J hA hok hn S
  set τp := τs.map (Ty.subst σ) with hτp
  have hτpw : ∀ τ ∈ τp, τ.WellFormed D .empty := fun τ hτm => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hτm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    exact (hwf j hj).subst_ground PLDecls.wf hA.ground
  have hτps : τp.map Ty.shape = τs.map ι.shapeOf := by
    rw [hτp, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    rw [Function.comp_apply, Interp.shapeOf, Ty.shape_subst]
    exact (shapeSubst_shape_congr _ fun a ha => hA.shape a (allTypeVars_of_wellFormed (hwf j hj) a ha)).symm
  have hshape : ι.shapeOf τ_fn = (f_d.sig (PL.FunDecl.erasedArgs f_d) (PL.FunDecl.erasedLayoutArgs f_d) τp).shape := by
    rw [Interp.shapeOf, hsigτ]
    exact FunDecl.shapeSubst_sig hD hf ι.args.shp _ _ _ _ hτl (by rw [hτps]; rfl)
  have h0 : PL.EvalRv D S ((Rvalue.fnPtr f n αs τs).subst σ) (.fnPtr f τp) S :=
    .fnPtr rfl hf (by simp [hα]) (by simp [hτl]) rfl rfl
  have hτpl : τp.length = f_d.typeVars.length := by simp [hτp, hτl]
  have hfits : Fits D (.fnPtr f τp) (.base (ι.shapeOf τ_fn)) := by
    refine ⟨f_d.sig (PL.FunDecl.erasedArgs f_d) (PL.FunDecl.erasedLayoutArgs f_d) τp,
      ⟨f_d.sig (PL.FunDecl.erasedArgs f_d) (PL.FunDecl.erasedLayoutArgs f_d) τp, ?_, ?_⟩,
      FunDecl.sig_wellFormed hD hf _ _ hτpl hτpw, ?_⟩
    · simp [PL.Value.HasLayout, PL.Value.layout, show D.funs.find? (·.name = f) = some f_d from hf]
    · exact FunDecl.sig_compat (Δ := .empty) hD hf _ _ _ _ hτpl hτpl hτpw hτpw rfl
    · rw [hshape, FunDecl.sig_eq]; simp [layoutOf, Ty.shape, Layout.ofShape]
  have hval : emp ⊢@{tProp GF CI} RawI.valI (GF := GF) (Loc := PLoc)
      (Share.fn (.decl (.item f (τs.map ι.shapeOf))) [] (ι.shapeOf τ_fn) : Share CAtom BCK BC.Shape)
      (.fnPtr f τp) := by
    rw [RawI.valI]
    exact Timed.liftI_mono (LeafFnI.make (GF := GF) (D := D) _ _ _
      ⟨⟨τp, rfl, hτps, hτpw⟩, ⟨f, τp, f_d, rfl, hf⟩, hfits⟩)
  have hsh : shareIn ι τ_fn = .fn (.ty (.ty ((τ_fn.resolve ι.sym).skelIn ι.args.codeSk) (ι.shapeOf τ_fn)))
      ((τ_fn.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms) (ι.shapeOf τ_fn) := by
    rw [eτ]; rfl
  have hle : Timed.fact (servedNode ι τ_fn f (τs.map ι.shapeOf)) ⊢@{tProp GF CI} leS (GF := GF) (Loc := PLoc)
      (Share.fn (.decl (.item f (τs.map ι.shapeOf))) [] (ι.shapeOf τ_fn) : Share CAtom BCK BC.Shape)
      (shareIn ι τ_fn) := by
    rw [hsh]
    exact Timed.fact_mono fun w h => leHf_of_le_leafy (fnDecl_le_fnTy fun v hv => servesBC_mono hv h)
      (.inr (.inr ⟨_, _, _, rfl⟩)) (.inr (.inr ⟨_, _, _, rfl⟩))
  have hown' : iprop(Timed.fact (servedNode ι τ_fn f (τs.map ι.shapeOf)) ∗ (envOwnI GF D (envLoc E) ι Ω ∗ J))
      ⊢@{tProp GF CI}
      iprop(RawI.ownVI (GF := GF) (Loc := PLoc) (shareIn ι τ_fn) (.fnPtr f τp) ∗ envOwnI GF D (envLoc E) ι Ω ∗ J) := by
    refine sep_mono_left ?_
    refine (emp_sep.2.trans (sep_comm.1.trans (sep_mono hle hval))).trans ?_
    exact (sep_mono_left (leS_satV (GF := GF) (Loc := PLoc))).trans RawI.ownVI_mk
  obtain ⟨vs, hvs⟩ := hA.fin
  iintro ⟨HS, Hcur, Hcl⟩
  imodintro
  isplitr
  · ipureintro; exact .inr ⟨_, _, h0⟩
  · iintro %v %S₁ %hv
    obtain ⟨rfl, rfl⟩ := PL.EvalRv.deterministic (fun _ h => by cases h) h0 hv
    imodintro
    iframe HS Hcur
    iapply (clG_mono hown')
    iapply (clG_fact (φ := servedNode ι τ_fn f (τs.map ι.shapeOf)) (fun w hi _ _ _ _ hv => by
      have hl := view_live hv
      have h := served_of_readings (S := fun v => FrameOf F.base F.level F.unprot v) hD hDA hvs hA.forgetNames hA.readOk hf
        hα hτl hfr hsig hlv hCo hlive hwf hmove hcopy hforget hsym (view_frame hv) hl.1 hl.2
      rw [← hτfn] at h
      exact h) fun w v hwv h => servesBC_mono hwv h)
    iexact Hcl
