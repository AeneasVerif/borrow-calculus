module

public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.BL.Typing.RuleCallDefI
public import BorrowCheck.BL.Typing.RuleSymI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

theorem lookupVar_of_nodup : ∀ {l : List (String × Ty)} {x : String} {τ : Ty}, (l.map Prod.fst).Nodup →
    (x, τ) ∈ l → Env.lookupVar ⟨l⟩ x = some τ
  | [], _, _, _, hm => by simp at hm
  | (y, σ) :: l, x, τ, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [Env.lookupVar, List.find?_cons]
    rcases List.mem_cons.1 hm with e | hm
    · cases e; simp
    · have hxy : x ≠ y := fun e => hnd.1 ⟨(x, τ), hm, e⟩
      have := lookupVar_of_nodup (x := x) hnd.2 hm
      simp only [Env.lookupVar] at this
      simp [hxy, this]

theorem callVars_tail_names {f_d : FunDecl} {σ : Subst} {vs : List PL.Value} (hlen : vs.length = f_d.inputs.length) :
    (callVars f_d σ vs).tail.map Prod.fst = (f_d.inputs ++ f_d.locals).map Prod.fst := by
  have hz : ((f_d.inputs.zip vs).map (fun q => (q.1.1, q.2))).map Prod.fst = f_d.inputs.map Prod.fst := by
    rw [List.map_map]
    change List.map (Prod.fst ∘ Prod.fst) _ = _
    rw [← List.map_map, List.map_fst_zip (by omega)]
  simp only [callVars, List.cons_append, List.tail_cons, List.map_append, hz, List.map_map, Function.comp_def]

/-- The place of `x` in `Ω`, at the type `Ω` gives it. -/
def ownAt (η : String → PLoc) (ι : Interp CAtom) (Ω : Env) (x : String) : tProp GF CI :=
  iprop(∃ τ, ⌜Ω.lookupVar x = some τ⌝ ∧ RawI.ownI (GF := GF) (shareIn ι τ) (η x))

theorem envOwnI_split {η : String → PLoc} {ι : Interp CAtom} {Ω : Env} {x₀ : String} {xs : List String}
    (hp : (Ω.bindings.map Prod.fst).Perm (x₀ :: xs)) (hnd : (x₀ :: xs).Nodup) :
    envOwnI GF D η ι Ω ⊢ ownAt η ι Ω x₀ ∗ [∗list] x ∈ xs, ownAt η ι Ω x := by
  obtain ⟨l⟩ := Ω
  have hnd' : (l.map Prod.fst).Nodup := hp.nodup_iff.2 hnd
  unfold envOwnI
  refine (BigSepL.bigSepL_mono (Ψ := fun _ p => ownAt η ι ⟨l⟩ p.1) fun {k p} hk => ?_).trans ?_
  · unfold ownAt
    iintro H
    iexists p.2
    isplit
    · ipureintro; exact lookupVar_of_nodup hnd' (List.mem_of_getElem? hk)
    · iexact H
  · rw [← BigSepL.bigSepL_map (Φ := fun _ x => ownAt (GF := GF) η ι ⟨l⟩ x) Prod.fst]
    exact (BigSepL.bigSepL_perm hp).1

theorem cells_forget [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {η : String → PLoc} {ι : Interp CAtom} {Ω : Env} : ∀ {xs : List String},
    (∀ x ∈ xs, ∃ τ', Ω.lookupVar x = some (.bot τ')) →
    ([∗list] x ∈ xs, ownAt (GF := GF) η ι Ω x) ⊢
      upd (Timed.liftI ([∗list] x ∈ xs, ∃ v, Mem.pt (GF := GF) (η x) v))
  | [], _ => by
    iintro -
    imodintro
    iempintro
  | x :: xs, h => by
    obtain ⟨τ', hτ'⟩ := h x List.mem_cons_self
    have hhead : ownAt (GF := GF) η ι Ω x ⊢ upd (Timed.liftI iprop(∃ v, Mem.pt (GF := GF) (η x) v)) := by
      unfold ownAt
      refine exists_elim fun τ => pure_elim_left fun hτ => ?_
      rw [hτ'] at hτ
      cases hτ
      refine (emp_sep.2.trans (sep_mono_left IslandsI.leF_refl)).trans
        (forget.trans (IslandsG.upd_mono (Timed.liftI_mono ?_)))
      unfold Mem.cell
      exact exists_mono fun _ => sep_elim_left
    exact (sep_mono hhead (cells_forget fun y hy => h y (List.mem_cons_of_mem _ hy))).trans
      (upd_sep.trans (IslandsG.upd_mono Timed.liftI_sep.2))

theorem callee_exit [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] {η : String → PLoc} {ι : Interp CAtom} {Ω : Env} {f_d : FunDecl} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ_out : Ty} {R : tProp GF CI} (hwf : f_d.WellFormed D)
    (hnm : Ω.bindings.map Prod.fst = f_d.env.bindings.map Prod.fst)
    (hbot : ∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals → ∃ τ', Ω.lookupVar x = some (.bot τ'))
    (hτo : Ω.lookupVar outVar = some τ_out) (hsub : Subtype D Δ Γ ∅ τ_out f_d.output) (hwo : τ_out.WellFormed D Δ) :
    iprop(completeN (GF := GF) (Loc := PLoc) (shareIn ι f_d.output) ∗
      (□ (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
        leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗ (envOwnI GF D η ι Ω ∗ R))) ⊢
      upd iprop(∃ v, Timed.liftI (Mem.pt (GF := GF) (η outVar) v) ∗
        (Timed.liftI ([∗list] x ∈ (f_d.inputs ++ f_d.locals).map Prod.fst, ∃ v, Mem.pt (GF := GF) (η x) v) ∗
          (ownVI (GF := GF) (shareIn ι f_d.output) v ∗ R))) := by
  have hp : (Ω.bindings.map Prod.fst).Perm (outVar :: (f_d.inputs ++ f_d.locals).map Prod.fst) :=
    hnm ▸ env_names_perm f_d
  have hb : ∀ x ∈ (f_d.inputs ++ f_d.locals).map Prod.fst, ∃ τ', Ω.lookupVar x = some (.bot τ') := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact hbot q.1 q.2 hq
  iintro ⟨#HC, #HS, HE, HR⟩
  ihave ⟨HO, Hs⟩ := envOwnI_split hp (names_nodup hwf) $$ HE
  imod (cells_forget hb) $$ Hs with Hs
  ihave HO := (show ownAt (GF := GF) η ι Ω outVar ⊢
    iprop(∃ τ, ⌜Ω.lookupVar outVar = some τ⌝ ∧ RawI.ownI (GF := GF) (shareIn ι τ) (η outVar)) from .rfl) $$ HO
  icases HO with ⟨%τ, %hτ, HO⟩
  have e : τ_out = τ := Option.some.inj (hτo.symm.trans hτ)
  subst e
  ihave #Hle := HS $$ %(τ_out, f_d.output, η outVar) %(And.intro hsub hwo)
  ihave HO := sub (GF := GF) (τ := shareIn ι τ_out) (τ' := shareIn ι f_d.output) (ℓ := η outVar) $$ [HO]
  · isplitl []
    · iexact Hle
    · iexact HO
  imod (move (GF := GF) (τ := shareIn ι f_d.output) (ℓ := η outVar)) $$ [HO] with ⟨%v, Hp, Hv⟩
  · isplitl []
    · iexact HC
    · iexact HO
  imodintro
  iexists v
  iframe

/-! L6: Eval-Call, the return: the callee's cells dropped, its output value written to the caller's destination. -/

/-- The return of a call, the callee's interpretation any whose agreement the return gives. -/
theorem call_ret_gen [IslandsFin GF (LCode PLoc BCLeaf Shape) interpI] (hD : D.WellFormed) (O : PlaceOracle GF D) (hX : ClExists GF CI interpI) (ts : TypeSound D)
    (ms : MoveSound D) {Δ : TyVarCtx} {Γ : LftCtx} {f : String} {f_d : FunDecl} (hf : D.HasFunDecl f f_d)
    {ι' : Interp CAtom} {τ_w : Ty}
    {Ωm Ω' : Env} {σp : Subst} {p : Place} {τ_dest : Ty} {π_dest : Path}
    {ι : Interp CAtom}
    (hp : O.ok Γ Ωm p .mut τ_dest π_dest) (hfg : Forgettable D Δ Γ ∅ false τ_dest)
    (hcd : Compat D τ_w τ_dest) (hw : Env.Write Ωm π_dest τ_w Ω')
    (hwd : τ_dest.WellFormed D Δ)
    (hok' : EnvOk D Γ Ω')
    {E : PL.Env} {σ : Subst} {F : Iface} {J : tProp GF CI}
    (hout : J ⊢ leS (GF := GF) (Loc := PLoc) (shareIn ι' f_d.output) (shareIn ι τ_w) ∗ J)
    (hA : AgreeI D Δ ι σ F) (hok : EnvInv D Δ Γ Ωm) (hn : ∀ x τ, (x, τ) ∈ Ωm.bindings → (E.lookup x).isSome)
    {vs : List PL.Value} (hvl : vs.length = f_d.inputs.length) {E_f : PL.Env} :
    frameLaid D σ E Ωm ∗ callRetAt GF D E ι F Γ (f_d.lftCtx (hD.funDecl hf).validLftCtx) ι' Ωm J f_d (hD.funDecl hf).validLftCtx E_f ⊢
      |==> ∃ v_out, curEnv E_f ∗ Mem.pt (GF := GF) (envLoc E_f outVar) v_out ∗
        ([∗list] q ∈ (callVars f_d σp vs).tail, ∃ v, Mem.pt (GF := GF) (envLoc E_f q.1) v) ∗
        (|==> ∃ (ℓp : PLoc) (Lp : Layout BC.Shape) (Rp : IProp GF),
          ⌜Fits D v_out Lp ∧ ∀ S v', ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ Rp -∗
            pointsTo ℓp.kind ℓp.path v' -∗ ⌜PL.Place D S p v' ℓp.path⌝⌝ ∗
          Rp ∗ Mem.cell (GF := GF) ℓp Lp ∗
          (curEnv E -∗ Rp -∗ Mem.pt (GF := GF) ℓp v_out -∗ |==> postI GF D σ E F ι J {.state .unit Γ Ω'} .unit)) := by
  have hwf := hD.funDecl hf
  have hc := hwf.validLftCtx
  unfold callRetAt postI plFrame
  iintro ⟨#HLf, %F', %bd, %σf, %σs, %J_post, %J_base, %⟨hr, hAfr, hHv, hndEx, hJbS, hJent⟩,
    %Γ'', %Ωf, %ι'', %⟨hm, hk, -⟩, ⟨Hcur, -, -⟩, Hcl⟩
  obtain ⟨Γ₂, Ω₂, e, hbot, ⟨τ_out, hτo, hsubo⟩, hle, hnm⟩ := hm
  cases e
  have hA'' := hAfr.keeps hk
  have hnF : F'.names = f_d.lifetimes.toFinset := by
    obtain ⟨_, rfl, -⟩ := hr
    rfl
  have hsh : shareIn ι'' f_d.output = shareIn ι' f_d.output := by
    have e : shareIn ι'' f_d.output = shareIn { ι' with lft := ι''.lft } f_d.output := by
      rcases ι'' with ⟨l, a, s⟩
      obtain ⟨h1, -, -⟩ := hk
      simp only at h1
      subst h1
      exact shareR_sym f_d.output fun x hx => by
        simp [(hwf.2.2.2.2.2.2.2.1 f_d.output (by simp))] at hx
    have hsig := hwf.2.2.2.2.1
    refine e.trans ?_
    rw [shareIn_lft_congr_all hk.2.2 fun α hαm => hk.2.1 α (hnF ▸ (hsig f_d.output (by simp)).1 hαm)]
  have hconv : ∀ v, iprop(ownVI (GF := GF) (shareIn ι' f_d.output) v ∗ (envOwnI GF D (envLoc E) ι Ωm ∗ J)) ⊢@{tProp GF CI}
      iprop(ownVI (GF := GF) (shareIn ι τ_w) v ∗ envOwnI GF D (envLoc E) ι Ωm ∗ J) := fun v => by
    unfold RawI.ownVI
    iintro ⟨⟨%σ₀, Hl0, Hv⟩, He, Hj⟩
    ihave ⟨Hl, Hj⟩ := hout $$ Hj
    iframe He Hj
    iexists σ₀
    iframe Hv
    iapply (satV_mono (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (σ := σ₀) (τ := shareIn ι' f_d.output))
    iframe
  ihave Hcl := clG_subtype ts hA'' $$ Hcl
  ihave Hcl := clG_complete ms hA'' hwf.outputMoveable $$ Hcl
  imod clG_updEOut2 hX (callee_exit (η := envLoc E_f) hwf hnm hbot hτo hsubo
    (hsubo.wf_bwd hD (FunDecl.WellFormed.typesWf hwf _ (by simp)))) $$ Hcl with ⟨%v, Hpt, Hcells, Hcl⟩
  ihave Hcl := clG_mono (show iprop(ownVI (GF := GF) (shareIn ι'' f_d.output) v ∗
        (J_post ∗ callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J_base))) ⊢@{tProp GF CI}
      iprop((ownVI (GF := GF) (shareIn ι'' f_d.output) v ∗ J_post) ∗
        callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J_base)) from
    sep_assoc.2) $$ Hcl
  imod (clG_retAt (interpR := interpI) (J_rem := iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J_base)) hr
    (Timed.stable_sep (envHalfI_stable (GF := GF)) hJbS) hle
    (fun α hαm => hk.2.1 α (hnF ▸ hαm))) $$ Hcl with Hcl
  rw [hsh, hHv]
  have hrest : iprop(([∗list] a ∈ (envExAtoms σs).toList, Timed.liftI (IslandsExTok.ExHalf a)) ∗
      (ownVI (GF := GF) (shareIn ι' f_d.output) v ∗ J_post) ∗
      (envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J_base)) ⊢@{tProp GF CI}
      iprop(ownVI (GF := GF) (shareIn ι' f_d.output) v ∗ (envOwnI GF D (envLoc E) ι Ωm ∗ J)) := by
    iintro ⟨Hhv, ⟨Hov, Hjp⟩, ⟨Hhalf, Hjb⟩⟩
    iframe Hov
    isplitl [Hhv Hhalf]
    · iapply (envOwnI_restore_exHalf hndEx); iframe Hhv Hhalf
    · iapply hJent; iframe Hjp Hjb
  ihave Hcl := clG_mono (hrest.trans (hconv v)) $$ Hcl
  have hcv : ([∗list] x ∈ (f_d.inputs ++ f_d.locals).map Prod.fst, ∃ v, Mem.pt (GF := GF) (envLoc E_f x) v) ⊢
      [∗list] q ∈ (callVars f_d σp vs).tail, ∃ v, Mem.pt (GF := GF) (envLoc E_f q.1) v := by
    rw [← callVars_tail_names (σ := σp) hvl, BigSepL.bigSepL_map]
  imodintro
  iexists v
  iframe Hcur Hpt
  isplitl [Hcells]
  · iapply hcv; iexact Hcells
  imod (dest_write O hX ts hp hfg hcd hw hwd hA hok hn) $$ Hcl with ⟨%ℓp, %Lp, %Rp, %hfact, HR, Hcell, Hw⟩
  imodintro
  iexists ℓp, Lp, Rp
  isplitr [HR Hcell Hw]
  · ipureintro; exact hfact
  iframe HR Hcell
  iintro Hcur HR Hp
  ihave Hcl := Hw $$ HR Hp
  imod Hcl
  imodintro
  iexists Γ, Ω', ι
  isplitr
  · ipureintro; exact ⟨rfl, Iface.Keeps.refl, hok'⟩
  iframe
  isplitr
  · ipureintro
    intro x τ hxτ
    have hx : x ∈ Ωm.bindings.map Prod.fst := Inv.write_names hw ▸ List.mem_map_of_mem (f := Prod.fst) hxτ
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact hn q.1 q.2 hq
  · iapply (frameLaid_mono (Inv.write_shapes (O.toBC hp) hcd.toShape hw)) $$ HLf


end BorrowCheck.BL.RulesI
