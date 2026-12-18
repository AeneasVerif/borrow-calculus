module

public import BorrowCheck.BL.Typing.RuleCallDefI
public import BorrowCheck.BL.Typing.InvFormed

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI Timed

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

/-! L6: Eval-Call, the body: the callee's frame entered from the caller's clock, its contract applied. -/

local notation "T" => tProp GF CI

private theorem callVars_fst {f_d : FunDecl} {σ : Subst} {vs : List PL.Value} (hlen : vs.length = f_d.inputs.length) :
    (callVars f_d σ vs).map Prod.fst = outVar :: (f_d.inputs ++ f_d.locals).map Prod.fst := by
  have hz : ((f_d.inputs.zip vs).map (fun q => (q.1.1, q.2))).map Prod.fst = f_d.inputs.map Prod.fst := by
    rw [List.map_map]
    change List.map (Prod.fst ∘ Prod.fst) _ = _
    rw [← List.map_map, List.map_fst_zip (by omega)]
  simp only [callVars, List.map_cons, List.map_append, hz, List.map_map, Function.comp_def, List.cons_append]

private theorem pt_bot {ℓ : PLoc} {τ : Ty} :
    Mem.pt (GF := GF) ℓ (PL.Value.bot τ) = pointsTo ℓ.kind ℓ.path (.bot τ) := by
  show spt _ _ _ = _
  simp only [spt]

private theorem cell_bot_ownI {ℓ : PLoc} {τ : Ty} {ι' : Interp CAtom} {σp : Subst}
    (hwf : (τ.subst σp).WellFormed D .empty) (hL : layoutOf (τ.subst σp) = ι'.layoutOf τ) :
    liftI (Mem.pt (GF := GF) ℓ (.bot (τ.subst σp))) ⊢@{T} ownI (shareIn ι' (.bot τ)) ℓ := by
  rw [shareIn_bot, pt_bot]
  exact cell_ownI_empty hwf hL

private theorem locals_bot_ownI {E_f : PL.Env} {ι' : Interp CAtom} {σp : Subst} : ∀ {l : List (String × Ty)},
    (∀ q ∈ l, (q.2.subst σp).WellFormed D .empty ∧ layoutOf (q.2.subst σp) = ι'.layoutOf q.2) →
    liftI ([∗list] q ∈ l, Mem.pt (GF := GF) (envLoc E_f q.1) (.bot (q.2.subst σp))) ⊢@{T}
      [∗list] q ∈ l, ownI (shareIn ι' (.bot q.2)) (envLoc E_f q.1)
  | [], _ => .rfl
  | q :: _, hw => liftI_sep.mp.trans (sep_mono (cell_bot_ownI (hw q List.mem_cons_self).1 (hw q List.mem_cons_self).2)
      (locals_bot_ownI fun r hr => hw r (List.mem_cons_of_mem _ hr)))

theorem call_inputs_ownI {ι ι' : Interp CAtom} {Rel : Ty → Share CAtom BCK BC.Shape → Prop} {E_f : PL.Env} :
    ∀ {ins : List (String × Ty)} {υs : List Ty} {σs : List (Share CAtom BCK BC.Shape)} {vs : List PL.Value},
      υs.length = ins.length → vs.length = ins.length →
      (∀ k (h₁ : k < υs.length) (h₂ : k < ins.length), Rel υs[k] (shareIn ι' ins[k].2)) →
      iprop(□ (∀ (x : Ty × Share CAtom BCK BC.Shape × PLoc), ⌜Rel x.1 x.2.1⌝ →
          leF (shareIn ι x.1, x.2.2) (x.2.1, x.2.2)) ∗
        liftI ([∗list] q ∈ (ins.zip vs).map (fun q => (q.1.1, q.2)), Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ∗
        ([∗list] σ;τ ∈ σs;υs.map (shareIn ι), SatV (GF := GF) (Loc := PLoc) σ τ) ∗ valsI (GF := GF) σs vs) ⊢@{T}
      [∗list] q ∈ ins, ownI (shareIn ι' q.2) (envLoc E_f q.1)
  | [], _, [], [], _, _, _ => by
    have e : valsI (GF := GF) ([] : List (Share CAtom BCK BC.Shape)) ([] : List PL.Value) = iprop(emp) := by
      rw [valsI]
    rw [e]
    iintro ⟨#-, -, -, -⟩
    iempintro
  | [], _, σ :: σs, [], _, _, _ => by
    have e : valsI (GF := GF) (σ :: σs) ([] : List PL.Value) = iprop(False) := by
      rw [valsI] <;> simp
    rw [e]
    iintro ⟨-, -, -, H⟩
    iexfalso
    iexact H
  | [], _, _, _ :: _, _, hv, _ => by simp at hv
  | _ :: _, [], _, _, hυ, _, _ => by simp at hυ
  | _ :: _, _, _, [], _, hv, _ => by simp at hv
  | _ :: _, _ :: _, [], v :: vs, _, _, _ => by
    have e : valsI (GF := GF) ([] : List (Share CAtom BCK BC.Shape)) (v :: vs) = iprop(False) := by
      rw [valsI] <;> simp
    rw [e]
    iintro ⟨-, -, -, H⟩
    iexfalso
    iexact H
  | q :: ins, υ :: υs, σ :: σs, v :: vs, hυ, hv, hsub => by
    have hle : (∀ (x : Ty × Share CAtom BCK BC.Shape × PLoc), ⌜Rel x.1 x.2.1⌝ →
        leF (shareIn ι x.1, x.2.2) (x.2.1, x.2.2)) ⊢@{T}
        leF (shareIn ι υ, envLoc E_f q.1) (shareIn ι' q.2, envLoc E_f q.1) :=
      (forall_elim (υ, shareIn ι' q.2, envLoc E_f q.1)).trans (pure_imp_elim (hsub 0 (by simp) (by simp)))
    have hcell : liftI ([∗list] q ∈ ((q :: ins).zip (v :: vs)).map (fun q => (q.1.1, q.2)),
        Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ⊢@{T}
        liftI (Mem.pt (GF := GF) (envLoc E_f q.1) v) ∗
          liftI ([∗list] q ∈ (ins.zip vs).map (fun q => (q.1.1, q.2)), Mem.pt (GF := GF) (envLoc E_f q.1) q.2) :=
      (liftI_mono BigSepL.bigSepL_cons.1).trans liftI_sep.1
    have hown : SatV (GF := GF) (Loc := PLoc) σ (shareIn ι υ) ∗ valI (GF := GF) σ v ⊢@{T} ownVI (shareIn ι υ) v :=
      ownVI_mk
    have ih := call_inputs_ownI (ι := ι) (E_f := E_f) (ins := ins) (υs := υs) (σs := σs) (vs := vs) (by simpa using hυ)
      (by simpa using hv) (fun k h₁ h₂ => hsub (k + 1) (by simpa using h₁) (by simpa using h₂))
    rw [valsI, List.map_cons]
    iintro ⟨#HS, Hc, Hle, Hv, Hvs⟩
    ihave ⟨Hh, Ht⟩ := (BigSepL2.bigSepL2_cons (Φ := fun _ σ τ => SatV (GF := GF) (Loc := PLoc) σ τ)).1 $$ Hle
    ihave ⟨Hp, Hc⟩ := hcell $$ Hc
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hp Hv Hh]
    · ihave #Hl := hle $$ HS
      ihave Hv := hown $$ [Hh Hv]
      · isplitl [Hh]
        · iexact Hh
        · iexact Hv
      iapply (sub (GF := GF) (Loc := PLoc) (K := BCK) (B := BC.Shape) (τ := shareIn ι υ) (τ' := shareIn ι' q.2)
        (ℓ := envLoc E_f q.1))
      isplitl []
      · iexact Hl
      iapply (own_put (GF := GF) (Loc := PLoc) (Val := PL.Value) (K := BCK) (B := BC.Shape) (τ := shareIn ι υ)
        (ℓ := envLoc E_f q.1) (v := v))
      iframe
    · iapply ih
      isplitl []
      · iexact HS
      isplitl [Hc]
      · iexact Hc
      isplitl [Ht]
      · iexact Ht
      · iexact Hvs

theorem callLft_eq_atNaming {ι : Interp CAtom} {act : Lifetime → Lifetime} {L : Finset Lifetime} :
    callLft ι act L = atNaming (fun α => ι.lft (some (act α))) (ι.lft none) L := by
  funext a
  rcases a with _ | γ
  · rfl
  · by_cases h : γ ∈ L <;> simp [callLft, callNaming, atNaming, h]

/-- **The body, from an entry made elsewhere.** The callee's clock is entered by `hentry` from the caller's, at an
    interpretation `ιk k` chosen by the entry, holding the inputs at the callee's types; the contract runs the body.
    The return is the direct call's, at the chosen interpretation. -/
theorem call_body_entered (hD : D.WellFormed)
    {Γ : LftCtx} {f : String} {f_d : FunDecl} (hf : D.HasFunDecl f f_d)
    {Qt : Type} {ιk : Qt → Interp CAtom} {ι : Interp CAtom} {Pin : T} {Ωm : Env} {σp : Subst}
    {E : PL.Env} {F : Iface} {Jk Jp : Qt → T} {J_base : T}
    (hJbS : Stable J_base) (hJp : ∀ k, iprop(Jp k ∗ J_base) ⊢@{T} Jk k)
    {vs : List PL.Value} (hvl : vs.length = f_d.inputs.length) {E_f : PL.Env}
    (hfr : FrameOn E ((callVars f_d σp vs).map Prod.fst) E_f)
    (hentry : iprop(([∗list] q ∈ (f_d.inputs.zip vs).map (fun q => (q.1.1, q.2)),
        Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ∗ ClG ι F Γ Pin) ⊢@{IProp GF}
      |==> ∃ (k : Qt) (F' : Iface)
          (bd : CallBracketData (GF := GF) (C := CI) (interp := interpI) ι F Γ)
          (σs : List (Share CAtom BCK BC.Shape)),
        ⌜ReturnsAt (interp := interpI) ι Γ F (f_d.lftCtx (hD.funDecl hf).validLftCtx) (ιk k) F' bd ∧
          bd.H_halves = envExAtoms σs ∧ (σs.flatMap exAtoms).Nodup ∧
          Adm F' iprop(Jp k ∗ callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J_base)) ∧
          AgreeI D f_d.tyVarCtx (ιk k) σp F'⌝ ∗
        ClG (ιk k) F' (f_d.lftCtx (hD.funDecl hf).validLftCtx)
          iprop(([∗list] q ∈ f_d.inputs, ownI (shareIn (ιk k) q.2) (envLoc E_f q.1)) ∗
            (Jp k ∗ callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J_base)))) :
    ContractsI GF D hD ∗ curEnv E_f ∗ frameLaid D σp E_f f_d.env ∗ ClG ι F Γ Pin ∗
      ([∗list] q ∈ callVars f_d σp vs, Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ⊢
    wpB D (Block.subst σp f_d.body) (fun res => iprop(⌜res = .return⌝ ∗ ∃ k,
      callRetAt GF D E ι F Γ (f_d.lftCtx (hD.funDecl hf).validLftCtx) (ιk k) Ωm (Jk k) f_d (hD.funDecl hf).validLftCtx E_f)) := by
  have hwf := hD.funDecl hf
  have hwfT := hwf.typesWf
  have hwfl : ∀ q ∈ f_d.locals, q.2.WellFormed D f_d.tyVarCtx := fun q hq =>
    hwfT _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hq)))
  have hwfo : f_d.output.WellFormed D f_d.tyVarCtx := hwfT _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hnd : ((callVars f_d σp vs).map Prod.fst).Nodup := by rw [callVars_fst hvl]; exact names_nodup hwf
  have hnf : ∀ x τ, (x, τ) ∈ f_d.env.bindings → (E_f.lookup x).isSome := fun x τ hm =>
    frameOn_lookup hfr hnd (by
      rw [callVars_fst hvl]
      exact (env_names_perm f_d).subset (List.mem_map_of_mem (f := Prod.fst) hm))
  have hcv : ([∗list] q ∈ callVars f_d σp vs, Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ⊣⊢
      iprop(Mem.pt (GF := GF) (envLoc E_f outVar) (.bot (f_d.output.subst σp)) ∗
        ([∗list] q ∈ (f_d.inputs.zip vs).map (fun q => (q.1.1, q.2)), Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ∗
        [∗list] q ∈ f_d.locals, Mem.pt (GF := GF) (envLoc E_f q.1) (.bot (q.2.subst σp))) := by
    unfold callVars
    exact BigSepL.bigSepL_cons.trans (sep_congr .rfl (BigSepL.bigSepL_append.trans
      (sep_congr .rfl (BiEntails.of_eq (BigSepL.bigSepL_map _)))))
  iintro ⟨HC, Hcur, #HFL, Hcl, Hcells⟩
  icases hcv.1 $$ Hcells with ⟨Ho, Hi, Hl⟩
  iapply (BorrowCheck.PL.Logic.bupd_wpB (D := D))
  ihave Hst := hentry $$ [Hi Hcl]
  · isplitl [Hi]
    · iexact Hi
    · iexact Hcl
  imod Hst with ⟨%k, %F', %bd, %σs, %⟨hr, hHv, hndEx, hJ', hAf'⟩, Hcl⟩
  have henv : envOwnI GF D (envLoc E_f) (ιk k) f_d.env ⊣⊢
      iprop((([∗list] q ∈ f_d.locals,
          ownI (shareIn (ιk k) (Ty.bot q.2)) (envLoc E_f q.1)) ∗
        ([∗list] q ∈ f_d.inputs, ownI (shareIn (ιk k) q.2) (envLoc E_f q.1))) ∗
        ownI (shareIn (ιk k) (Ty.bot f_d.output)) (envLoc E_f outVar)) := by
    unfold envOwnI FunDecl.env
    exact BigSepL.bigSepL_append.trans (sep_congr (BigSepL.bigSepL_append.trans
      (sep_congr ((BiEntails.of_eq (BigSepL.bigSepL_map _)).trans (BigSepL.bigSepL_perm (List.reverse_perm _)))
        (BigSepL.bigSepL_perm (List.reverse_perm _)))) BigSepL.bigSepL_singleton)
  have hLay : ∀ τ : Ty, τ.WellFormed D f_d.tyVarCtx → (τ.subst σp).WellFormed D .empty ∧
      layoutOf (τ.subst σp) = (ιk k).layoutOf τ := fun τ hw =>
    ⟨hw.subst_ground hD hAf'.ground, by rw [Interp.layoutOf, shapeOf_agree hAf' hw]; rfl⟩
  let Jcal : T := iprop(Jp k ∗ callParked (interp := interpI) bd iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J_base))
  have hfin : iprop(liftI iprop(Mem.pt (GF := GF) (envLoc E_f outVar) (.bot (f_d.output.subst σp)) ∗
        [∗list] q ∈ f_d.locals, Mem.pt (GF := GF) (envLoc E_f q.1) (.bot (q.2.subst σp))) ∗
      (([∗list] q ∈ f_d.inputs, ownI (shareIn (ιk k) q.2) (envLoc E_f q.1)) ∗ Jcal)) ⊢@{T}
      iprop(envOwnI GF D (envLoc E_f) (ιk k) f_d.env ∗ Jcal) := by
    refine (sep_mono_left liftI_sep.1).trans ?_
    refine Entails.trans ?_ (sep_mono_left henv.2)
    iintro ⟨⟨Ho, Hl⟩, Hi, HJ⟩
    isplitr [HJ]
    · isplitr [Ho]
      · isplitl [Hl]
        · iapply (locals_bot_ownI fun q hq => hLay q.2 (hwfl q hq))
          iexact Hl
        · iexact Hi
      · iapply (cell_bot_ownI (hLay _ hwfo).1 (hLay _ hwfo).2)
        iexact Ho
    · iexact HJ
  ihave Hcl := clG_inC (interpR := interpI) hfin $$ [Ho Hl] Hcl
  · iframe
  imodintro
  iapply (wpB_monoI (D := D) (b := Block.subst σp f_d.body) fun res => ?_)
  rotate_left
  · iapply (contractI_apply hD hf hAf' hJ' ⟨Inv.fnEnv_valid hwf, Inv.fnEnv_formed hwf⟩)
    isplitl [HC]
    · iexact HC
    isplitl [Hcur]
    · unfold plFrame
      iframe Hcur
      isplitr
      · ipureintro
        exact hnf
      · iexact HFL
    · iexact Hcl
  · unfold callRetAt
    iintro H
    icases +keep (show postI GF D σp E_f F' (ιk k) Jcal (retOutB D f_d (hD.funDecl hf).validLftCtx) res ⊢
        ⌜res = .return⌝ by
      unfold postI
      iintro ⟨%Γ', %Ω', %ι'', %⟨hm, -, -⟩, -⟩
      obtain ⟨_, _, e, -⟩ := hm
      cases e
      ipureintro
      rfl) $$ H with %e
    subst e
    isplitr
    · ipureintro
      rfl
    iexists k, F', bd, σp, σs, Jp k, J_base
    isplitr
    · ipureintro
      exact ⟨hr, hAf', hHv, hndEx, hJbS, hJp k⟩
    · iexact H


theorem call_body_at (hD : D.WellFormed)
    {Γ : LftCtx} {f : String} {f_d : FunDecl} (hf : D.HasFunDecl f f_d)
    {act : Lifetime → Lifetime} {ι' : Interp CAtom}
    (hact : ∀ α ∈ (f_d.lftCtx (hD.funDecl hf).validLftCtx).live, act α ∈ Γ.live)
    (hcon : ∀ c ∈ (f_d.lftCtx (hD.funDecl hf).validLftCtx).constraints,
      LftLe Γ (some (act c.shorter)) (some (act c.longer)))
    {ι : Interp CAtom} (hι : ι'.lft = callLft ι act (f_d.lftCtx (hD.funDecl hf).validLftCtx).live)
    {υs : List Ty} {Ωm : Env} {σp : Subst} {Rel : Ty → Share CAtom BCK BC.Shape → Prop}
    (hυl : υs.length = f_d.inputs.length)
    (hsub : ∀ k (h₁ : k < υs.length) (h₂ : k < f_d.inputs.length), Rel υs[k] (shareIn ι' f_d.inputs[k].2))
    {E : PL.Env} {F : Iface} {J : tProp GF CI} (hJ : Adm F J)
    (hAf : ∀ F' (bd : CallBracketData (GF := GF) (C := CI) (interp := interpI) ι F Γ),
      ReturnsAt (interp := interpI) ι Γ F (f_d.lftCtx (hD.funDecl hf).validLftCtx) ι' F' bd →
      AgreeI D f_d.tyVarCtx ι' σp F')
    {vs : List PL.Value} (hvl : vs.length = f_d.inputs.length) {E_f : PL.Env}
    (hfr : FrameOn E ((callVars f_d σp vs).map Prod.fst) E_f) :
    ContractsI GF D hD ∗ curEnv E_f ∗ frameLaid D σp E_f f_d.env ∗
      ClG ι F Γ iprop(□ (∀ (x : Ty × Share CAtom BCK BC.Shape × PLoc), ⌜Rel x.1 x.2.1⌝ →
          leF (shareIn ι x.1, x.2.2) (x.2.1, x.2.2)) ∗
        ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗ envOwnI GF D (envLoc E) ι Ωm ∗ J) ∗
      ([∗list] q ∈ callVars f_d σp vs, Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ⊢
    wpB D (Block.subst σp f_d.body) (fun res => iprop(⌜res = .return⌝ ∗
      callRetAt GF D E ι F Γ (f_d.lftCtx (hD.funDecl hf).validLftCtx) ι' Ωm J f_d (hD.funDecl hf).validLftCtx E_f)) := by
  refine (call_body_entered (Qt := Unit) (ιk := fun _ => ι') (Jk := fun _ => J) (Jp := fun _ => emp) (J_base := J)
    hD hf hJ.1 (fun _ => emp_sep.1) hvl hfr ?_).trans
    (wpB_monoI fun _ => sep_mono_right (exists_elim fun _ => .rfl))
  have hin : iprop(liftI ([∗list] q ∈ (f_d.inputs.zip vs).map (fun q => (q.1.1, q.2)),
        Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ∗
      (□ (∀ (x : Ty × Share CAtom BCK BC.Shape × PLoc), ⌜Rel x.1 x.2.1⌝ →
          leF (shareIn ι x.1, x.2.2) (x.2.1, x.2.2)) ∗
        (ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗ envOwnI GF D (envLoc E) ι Ωm ∗ J))) ⊢@{T}
      iprop(([∗list] q ∈ f_d.inputs, ownI (shareIn (ι') q.2) (envLoc E_f q.1)) ∗
        envOwnI GF D (envLoc E) ι Ωm ∗ J) := by
    iintro ⟨Hc, #HS, Hov, HR⟩
    ihave ⟨%σs, Hle, Hv⟩ := (ownVsI_open (GF := GF) (Loc := PLoc) (τs := υs.map (shareIn ι)) (vs := vs)) $$ Hov
    isplitr [HR]
    · iapply (call_inputs_ownI hυl hvl hsub)
      isplitl []
      · iexact HS
      isplitl [Hc]
      · iexact Hc
      isplitl [Hle]
      · iexact Hle
      · iexact Hv
    · iexact HR
  have hsplit : iprop(([∗list] q ∈ f_d.inputs, ownI (shareIn ι' q.2) (envLoc E_f q.1)) ∗
      envOwnI GF D (envLoc E) ι Ωm ∗ J) ⊢@{T}
      ∃ σs : List (Share CAtom BCK BC.Shape), ⌜(σs.flatMap exAtoms).Nodup⌝ ∧
        (([∗list] a ∈ (envExAtoms σs).toList, liftI (IslandsExTok.ExHalf a)) ∗
          envOwnI GF D (envLoc E_f) ι' ⟨f_d.inputs⟩ ∗
          (envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J)) := by
    refine (sep_mono_right (sep_mono_left (envOwnI_lend_exHalf (GF := GF) (D := D) (envLoc E) ι Ωm))).trans ?_
    refine (sep_mono_right sep_exists_right.1).trans (sep_exists_left.1.trans (exists_mono fun σs => ?_))
    unfold envOwnI
    iintro ⟨Hin, ⟨%hnd, Hhv, Hhalf⟩, HJ⟩
    isplit
    · ipureintro; exact hnd
    · iframe Hhv Hin Hhalf HJ
  refine (clG_in' (interpR := interpI) hin).trans ?_
  refine ((clG_mono hsplit).trans (clG_exists clExists)).trans (exists_elim fun σs => ?_)
  refine (clG_pure and_elim_l).trans ?_
  refine (sep_mono_right (clG_mono and_elim_r)).trans ?_
  refine sep_and.trans (pure_elim_left fun hndEx => ?_)
  have hbind : IslandsI.BindsSub (envExAtoms σs) iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J) :=
    bindsSub_mono (by simp) (bindsSub_sep (envHalfI_bindsSub (GF := GF)) (adm_bindsSub (H' := ∅) hJ))
  have hcall := @clG_callAtAct _ GF PLoc BCK BC.Shape _ _ _ _ _ _ _ _ _ _ interpI _ _
    ι ι' F Γ (f_d.lftCtx (hD.funDecl hf).validLftCtx)
    (envOwnI GF D (envLoc E_f) ι' ⟨f_d.inputs⟩)
    act iprop(envHalfI (GF := GF) (envLoc E) ι Ωm σs ∗ J) (envExAtoms σs)
    rfl hact hcon (hι.trans callLft_eq_atNaming)
    (envOwnI_stable (GF := GF) (D := D) (η := envLoc E_f) (ι := ι') (l := f_d.inputs))
    (envOwnI_noBusy (GF := GF) (D := D) (η := envLoc E_f) (ι := ι') (l := f_d.inputs))
    (stable_sep (envHalfI_stable (GF := GF)) hJ.1)
    (noBusyT_sep (envHalfI_noBusy (GF := GF)) (adm_noBusy hJ))
    hbind
  refine hcall.trans (BIUpdate.mono ?_)
  refine exists_elim fun bd => exists_elim fun F' => sep_and.trans (pure_elim_left fun ⟨hr, hHv, hAdmP⟩ => ?_)
  refine Entails.trans ?_ (exists_intro ())
  refine Entails.trans ?_ (exists_intro F')
  refine Entails.trans ?_ (exists_intro bd)
  refine Entails.trans ?_ (exists_intro σs)
  exact emp_sep.2.trans (sep_mono
    (pure_intro ⟨hr, hHv, hndEx, adm_sep adm_emp hAdmP, hAf F' bd hr⟩)
    (clG_mono (sep_mono (by unfold envOwnI; exact .rfl) emp_sep.2)))

theorem call_body_viaAt (hD : D.WellFormed) (ts : TypeSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {f : String} {f_d : FunDecl} (hf : D.HasFunDecl f f_d)
    {αs : List Lifetime} {τs : List Ty} {υs : List Ty} {Ωm : Env} {σp : Subst}
    (hα : αs.length = f_d.lifetimes.length)
    (hαl : ∀ i (hi : i < αs.length), LftLive Γ αs[i])
    (hcons : ∀ c ∈ f_d.lifetimeConstraints, LftLe Γ ((f_d.substParams (αs.map some) τs).lftVars c.shorter)
      ((f_d.substParams (αs.map some) τs).lftVars c.longer))
    (hυl : υs.length = f_d.inputs.length)
    (hsub : ∀ k (h₁ : k < υs.length) (h₂ : k < f_d.inputs.length),
      Subtype D Δ Γ ∅ υs[k] (Ty.subst (f_d.substParams (αs.map some) τs) f_d.inputs[k].2))
    (hwυ : ∀ k (h : k < υs.length), υs[k].WellFormed D Δ)
    {E : PL.Env} {σ : Subst} {ι : Interp CAtom} {F : Iface} {J : tProp GF CI}
    (hA : AgreeI D Δ ι σ F) (hJ : Adm F J)
    (hAf : ∀ F' (bd : CallBracketData (GF := GF) (C := CI) (interp := interpI) ι F Γ),
      ReturnsAt (interp := interpI) ι Γ F (f_d.lftCtx (hD.funDecl hf).validLftCtx)
        (ι.subst (f_d.substParams (αs.map some) τs)) F' bd →
      AgreeI D f_d.tyVarCtx (ι.subst (f_d.substParams (αs.map some) τs)) σp F')
    {vs : List PL.Value} (hvl : vs.length = f_d.inputs.length) {E_f : PL.Env}
    (hfr : FrameOn E ((callVars f_d σp vs).map Prod.fst) E_f) :
    ContractsI GF D hD ∗ curEnv E_f ∗ frameLaid D σp E_f f_d.env ∗
      ClG ι F Γ iprop(ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗ envOwnI GF D (envLoc E) ι Ωm ∗ J) ∗
      ([∗list] q ∈ callVars f_d σp vs, Mem.pt (GF := GF) (envLoc E_f q.1) q.2) ⊢
    wpB D (Block.subst σp f_d.body) (fun res => iprop(⌜res = .return⌝ ∗
      callRetAt GF D E ι F Γ (f_d.lftCtx (hD.funDecl hf).validLftCtx) (ι.subst (f_d.substParams (αs.map some) τs))
        Ωm J f_d (hD.funDecl hf).validLftCtx E_f)) := by
  have hc := (hD.funDecl hf).validLftCtx
  have hwfT := (hD.funDecl hf).typesWf
  have hact : ∀ α ∈ (f_d.lftCtx hc).live, callAct f_d αs α ∈ Γ.live := fun α hm => by
    obtain ⟨i, hi, e⟩ := callAct_mem hα (List.mem_toFinset.1 hm)
    rw [e]
    exact hαl i hi
  have hcon : ∀ c ∈ (f_d.lftCtx hc).constraints,
      LftLe Γ (some (callAct f_d αs c.shorter)) (some (callAct f_d αs c.longer)) := fun c hm => by
    have hm' := List.mem_toFinset.1 hm
    have h := hcons c hm'
    obtain ⟨h₁, h₂⟩ := hc c hm'
    simpa [callSubst_lftVars hα, h₁, h₂] using h
  have hconv : iprop(□ (∀ (x : Ty × Ty × PLoc), ⌜Subtype D Δ Γ ∅ x.1 x.2.1 ∧ x.1.WellFormed D Δ⌝ →
        leF (shareIn ι x.1, x.2.2) (shareIn ι x.2.1, x.2.2)) ∗
      (ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗ envOwnI GF D (envLoc E) ι Ωm ∗ J)) ⊢@{T}
      iprop(□ (∀ (x : Ty × Share CAtom BCK BC.Shape × PLoc),
          ⌜(fun υ s => ∃ τ', (Subtype D Δ Γ ∅ υ τ' ∧ υ.WellFormed D Δ) ∧ s = shareIn ι τ') x.1 x.2.1⌝ →
          leF (shareIn ι x.1, x.2.2) (x.2.1, x.2.2)) ∗
        ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗ envOwnI GF D (envLoc E) ι Ωm ∗ J) := by
    iintro ⟨#H, HP⟩
    iframe HP
    imodintro
    iintro %x %hx
    obtain ⟨τ', hs, he⟩ := hx
    ispecialize H $$ %(x.1, τ', x.2.2) %hs
    rw [he]
    iexact H
  refine (sep_mono_right (sep_mono_right (sep_mono_right (sep_mono_left ((clG_subtype ts hA).trans (clG_mono hconv)))))).trans ?_
  refine call_body_at hD hf (act := callAct f_d αs) (ι' := ι.subst (f_d.substParams (αs.map some) τs))
    hact hcon (subst_call_lft_eq hc hα) (Rel := fun υ s => ∃ τ', (Subtype D Δ Γ ∅ υ τ' ∧ υ.WellFormed D Δ) ∧ s = shareIn ι τ') hυl
    (fun k h₁ h₂ => ⟨_, ⟨hsub k h₁ h₂, hwυ k h₁⟩, (shareIn_subst_wf (hwfT _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_append_left _ (List.getElem_mem h₂)))))).symm⟩) hJ hAf hvl hfr

end BorrowCheck.BL.RulesI
