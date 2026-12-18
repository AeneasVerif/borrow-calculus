module

public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.BL.Typing.RuleCallOpsI
public import BorrowCheck.BL.Typing.RuleCallBodyI
public import BorrowCheck.BL.Typing.RuleCallRetI
public import BorrowCheck.BL.Spec.CallValid
public import BorrowCheck.BL.Typing.InvFormed

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: Eval-Call, assembled: the operands, the callee's body under its contract, the return. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI] [LeafLitI GF D]

theorem callVars_names' {f_d : FunDecl} {σ : Subst} {vs : List PL.Value} (hlen : vs.length = f_d.inputs.length) :
    (callVars f_d σ vs).map Prod.fst = outVar :: (f_d.inputs ++ f_d.locals).map Prod.fst := by
  have hz : ((f_d.inputs.zip vs).map (fun q => (q.1.1, q.2))).map Prod.fst = f_d.inputs.map Prod.fst := by
    rw [List.map_map]
    change List.map (Prod.fst ∘ Prod.fst) _ = _
    rw [← List.map_map, List.map_fst_zip (by omega)]
  simp only [callVars, List.map_cons, List.map_append, hz, List.map_map, Function.comp_def, List.cons_append]

/-- A declared type of the callee, instantiated by the call, has under `ι` the shape of its PL instance. -/
theorem shape_call {Δ : TyVarCtx} {ι : Interp CAtom} {σ : Subst} {F : Iface} (hA : AgreeI D Δ ι σ F)
    {f_d : FunDecl} {αs αs' : List (Option Lifetime)} {τs : List Ty} (hτl : τs.length = f_d.typeVars.length)
    (hwf : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ) {τ : Ty} (hτ : τ.WellFormed D f_d.tyVarCtx) :
    ι.shapeOf (τ.subst (f_d.substParams αs τs)) = (τ.subst (f_d.substParams αs' (τs.map (Ty.subst σ)))).shape := by
  rw [Interp.shapeOf, Ty.shape_subst, shapeSubst_comp, Ty.shape_subst]
  refine shapeSubst_shape_congr τ fun a ha => ?_
  have ha' : a ∈ f_d.typeVars := allTypeVars_of_wellFormed hτ a ha
  rw [callSubst_tyVars_map (αs := αs) _ hτl ha']
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem (callSubst_tyVars_mem (αs := αs) hτl ha')
  rw [← e]
  exact shapeOf_agree hA (hwf j hj)

/-- Eval-Call, every type argument with a cell at its head and without symbol;
    the callee entered at the atoms of the actuals, the bracket atom left alive at the return. -/
theorem stmtI_call [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (hD : D.WellFormed) (O : PlaceOracle GF D) (hX : ClExists GF CI interpI)
    (ts : TypeSound D) (ms : MoveSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {p : Place}
    {f : String} {αs : List Lifetime} {τs : List Ty} {ops : List Operand} {f_d : FunDecl} {m : Nat}
    {τ_out τ_dest : Ty} {π_dest : Path} {Ω' : Env} {σ : Subst} {Ωs : List Env} {υs : List Ty}
    (h₁ : s = .call p f αs τs ops) (hf : D.HasFunDecl f f_d) (hα : αs.length = f_d.lifetimes.length)
    (hτl : τs.length = f_d.typeVars.length) (hm : m = ops.length) (hinputs : ops.length = f_d.inputs.length)
    (hσ : σ = f_d.substParams (αs.map some) τs) (hαl : ∀ i (hi : i < αs.length), LftLive Γ αs[i])
    (hlive : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j])
    (hwf : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j])
    (hcons : ∀ c ∈ f_d.lifetimeConstraints, LftLe Γ (σ.lftVars c.shorter) (σ.lftVars c.longer))
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true → Copyable D Δ τs[j])
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j])
    (hΩs : Ωs.length = m + 1) (h0 : Ωs[0] = Ω) (hυs : υs.length = m)
    (hev : ∀ k (hk : k < ops.length), EvalOp D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1])
    (hsub : ∀ k (hk : k < ops.length), Subtype D Δ Γ ∅ υs[k] (Ty.subst σ f_d.inputs[k].2))
    (hout : τ_out = Ty.subst σ f_d.output) (hp : O.ok Γ Ωs[m] p .mut τ_dest π_dest)
    (hfg : Forgettable D Δ Γ ∅ false τ_dest) (hcd : Compat D τ_out τ_dest) (hw : Env.Write Ωs[m] π_dest τ_out Ω')
 (hOut : Out = {.state .unit Γ Ω'})
    (hwυ : ∀ k (hk : k < ops.length), υs[k].WellFormed D Δ) (hwd : τ_dest.WellFormed D Δ)
    (hsem : ∀ k (hk : k < ops.length), SemOpI GF D Δ Γ Ωs[k] ops[k] υs[k] Ωs[k + 1])
    (hsy : ∀ j (hj : j < τs.length), τs[j].symbolicIds = ∅) : SemSI GF D hD Δ Γ Ω s Out := by
  subst h₁ hOut hout hσ hm h0
  intro E σ ι F J hA hJ hok
  have hwfd := hD.funDecl hf
  have hokm : EnvOk D Γ (Ωs[ops.length]'(by omega)) :=
    Inv.chain (I := fun Ω => EnvOk D Γ Ω) hΩs hok.ok (fun i hi h => ⟨(Inv.evalOp_valid (hev i hi) h.1).1, (Inv.evalOp_formed (hev i hi) h.2).1⟩)
      ops.length le_rfl
  have hwm : Env.WellFormed D Δ (Ωs[ops.length]'(by omega)) :=
    Inv.chain (I := Env.WellFormed D Δ) hΩs hok.wf (fun i hi h => Inv.evalOp_wf hD (hev i hi) h) ops.length le_rfl
  have hnmc : (Ωs[ops.length]'(by omega)).bindings.map Prod.fst = (Ωs[0]'(by omega)).bindings.map Prod.fst :=
    Inv.chain (I := fun Ω => Ω.bindings.map Prod.fst = (Ωs[0]'(by omega)).bindings.map Prod.fst) hΩs rfl
      (fun i hi h => (Inv.evalOp_names (hev i hi)).trans h) ops.length le_rfl
  have hτv : (Ty.subst (f_d.substParams (αs.map some) τs) f_d.output).ValidLifetimes Γ :=
    validLifetimes_subst_call hα hαl hlive (hwfd.2.2.2.2.1 f_d.output (by simp)).1
  have hok' : EnvOk D Γ Ω' := ⟨Inv.envAll_write hokm.1 hτv hw, Inv.write_formed hD hokm.2 (O.toBC hp) hcd hw⟩
  have hAf : ∀ F' (bd : CallBracketData (GF := GF) (C := CI) (interp := interpI) ι F Γ),
      ReturnsAt (interp := interpI) ι Γ F (f_d.lftCtx hwfd.validLftCtx) (ι.subst (f_d.substParams (αs.map some) τs)) F' bd →
      AgreeI D f_d.tyVarCtx (ι.subst (f_d.substParams (αs.map some) τs))
        (f_d.substParams ((αs.map σ.renameLft).map some) (τs.map (Ty.subst σ))) F' := fun _ _ hr =>
    AgreeI.callAt_of_returnsAt ts ms hA hwfd.2.1 hτl hlive hwf hmove hforget hcopy hsy hr
  have hα' : (αs.map σ.renameLft).length = f_d.lifetimes.length := by simp [hα]
  have hτ' : (τs.map (Ty.subst σ)).length = f_d.typeVars.length := by simp [hτl]
  have hυl : υs.length = f_d.inputs.length := by omega
  have hground : ∀ a ∈ f_d.tyVarCtx.names,
      ((f_d.substParams ((αs.map σ.renameLft).map some) (τs.map (Ty.subst σ))).tyVars a).WellFormed D .empty :=
    fun a ha => by
      rw [callSubst_tyVars_map (αs := αs.map some) _ hτl ha]
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem (callSubst_tyVars_mem (αs := αs.map some) hτl ha)
      rw [← e]
      exact (hwf j hj).subst_ground PLDecls.wf hA.ground
  have hin : ∀ k (hk : k < f_d.inputs.length), f_d.inputs[k].2.WellFormed D f_d.tyVarCtx := fun k hk =>
    hwfd.typesWf _ (List.mem_append_left _ (List.mem_map.2 ⟨f_d.inputs[k], List.mem_append_left _
      (List.getElem_mem hk), rfl⟩))
  simp only [Statement.subst]
  unfold plFrame
  iintro ⟨HC, ⟨Hcur, %hn, #HLf⟩, Hcl⟩
  have hshm : (Ωs[0]'(by omega)).SameShapes (Ωs[ops.length]'(by omega)) :=
    Inv.chain (I := fun Ω₁ => Env.SameShapes (Ωs[0]'(by omega)) Ω₁) hΩs (Inv.sameShapes_refl _)
      (fun i hi h => Inv.sameShapes_trans h (Inv.evalOp_shapes (hev i hi))) ops.length le_rfl
  ihave #HLm := frameLaid_mono hshm $$ HLf
  have hops := fun S => (call_ops (GF := GF) (D := D) (E := E) (J := J) (Ls := f_d.inputs.map
      fun q => layoutOf (q.2.subst (f_d.substParams ((αs.map σ.renameLft).map some) (τs.map (Ty.subst σ)))))
    (by omega) hΩs (by simp [hinputs]) hev hsem (fun k h₁ h₂ => by
      rw [List.getElem_map, Interp.layoutOf, layoutOf,
        shapeOf_eq (hsub k (by omega)).toShape, shape_call hA hτl hwf (hin k (by omega))]) hA hok hn S)
  have hnm : ∀ x τ, (x, τ) ∈ (Ωs[ops.length]'(by omega)).bindings → (E.lookup x).isSome := fun x τ hx => by
    have : x ∈ (Ωs[0]'(by omega)).bindings.map Prod.fst := hnmc ▸ List.mem_map_of_mem (f := Prod.fst) hx
    obtain ⟨⟨y, τ'⟩, hy, rfl⟩ := List.mem_map.1 this
    exact hn _ τ' hy
  have hnd : ∀ vs : List PL.Value, vs.length = f_d.inputs.length →
      ((callVars f_d (f_d.substParams ((αs.map σ.renameLft).map some) (τs.map (Ty.subst σ))) vs).map
        Prod.fst).Nodup := fun vs hl => by rw [callVars_names' hl]; exact names_nodup hwfd
  have hwfcv : ∀ τ ∈ f_d.output :: (f_d.inputs ++ f_d.locals).map Prod.snd,
      (τ.subst (f_d.substParams ((αs.map σ.renameLft).map some) (τs.map (Ty.subst σ)))).WellFormed D .empty :=
    fun τ hτ => (hwfd.typesWf τ (by
      rcases List.mem_cons.1 hτ with rfl | h
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ h)).subst_ground PLDecls.wf hground
  iapply (BorrowCheck.PL.Logic.wp_post_state (D := D)
    (Φ := fun r => iprop(|==> postI GF D σ E F ι J {.state .unit Γ Ω'} r)) fun res S => by
      iintro ⟨HS, HP⟩
      imod HP
      imodintro
      iframe)
  iapply (wp_call_at (P := ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι (Ωs[0]'(by omega)) ∗ J))
    (P' := fun vs => ClG ι F Γ iprop(ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗
      envOwnI GF D (envLoc E) ι (Ωs[ops.length]'(by omega)) ∗ J))
    (R := fun E_f => iprop(callRetAt GF D E ι F Γ (f_d.lftCtx hwfd.validLftCtx)
      (ι.subst (f_d.substParams (αs.map some) τs)) (Ωs[ops.length]'(by omega)) J f_d hwfd.validLftCtx E_f))
    (Q := iprop(|==> postI GF D σ E F ι J {.state .unit Γ Ω'} .unit))
    (Φ := fun r => iprop(|==> postI GF D σ E F ι J {.state .unit Γ Ω'} r))
    hf hα' hτ' hnd hwfcv fun S => (hops S).trans (BIUpdate.mono (exists_mono fun vs =>
      sep_mono_left (pure_mono fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, by simpa using h₂, fun k k₁ k₂ => by
        simpa using h₃ k k₁ (by simpa using k₂)⟩))))
  isplitl [Hcur]
  · iexact Hcur
  isplitl [Hcl]
  · iexact Hcl
  isplitl [HC]
  · iintro %vs %hlv !> %E_f %hfr Hcurf HP #HFL Hcells
    iapply (call_body_viaAt hD ts hf hα hαl hcons hυl (fun k h₁ h₂ => hsub k (by omega)) (fun k h => hwυ k (by omega)) hA hJ hAf hlv hfr)
    iframe
    iexact HFL
  isplitl []
  · iintro %vs %hlv %E_f HR
    iapply (call_ret_gen hD O hX ts ms hf hp hfg hcd hw hwd hok' (by
      rw [← shareIn_subst_wf (hwfd.typesWf f_d.output (by simp))]
      exact emp_sep.2.trans (sep_mono_left leS_refl)) hA (hokm.inv hwm) hnm hlv)
    isplitl []
    · iexact HLm
    · iexact HR
  · iintro HQ
    iexact HQ

end BorrowCheck.BL.RulesI
