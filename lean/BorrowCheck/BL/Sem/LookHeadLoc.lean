module

public import BorrowCheck.BL.Sem.LookLoc
public import BorrowCheck.BL.Sem.LookExactLoc

@[expose] public noncomputable section

/-! L4, located: THE LOOK re-founded on the head chase (I-18). At each position one chase (`chase_round`: through
    the ended claims and show keys at the reader's head, `Acc` of the silent moves), then one structural move, which
    consumes a step of the bound's path. Measure: the path, the size of the code inside one island, `Acc` along the
    chain. No unfolding premise. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI rawI rawsI rawAltsI interpI ownerK keep_reads ReadsPLG)
open Islands2 (Codes)
open Worlds (dead dead_mono)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

variable {n : Nat} {w : World} {S : Mem.St GF} {L₀ : Slot → (Share CAtom K B × Loc) → Prop} {D₀ : Atom → Prop}

/-- A node the look does not pass, its moves at the tail of the bound path. -/
theorem look_nodeR [RdrSwitch GF Loc Val K B interpI]
    {σ : Share CAtom K B} {ℓ : Loc} {U : Share CAtom K B} {ss : List SStepG} (hT : ¬ Transp w σ)
    (hstep : ∀ c', LookSub c' (σ, ℓ) → ∀ U' s ss', ss = s :: ss' → LookGoal L₀ D₀ n w S c' U' ss')
    (hss : ∀ ss', ss ≠ .loan :: ss' ∧ ss ≠ .shr :: ss') : LookGoal L₀ D₀ n w S (σ, ℓ) U ss := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  iintro ⟨HR, #Hw, HS, #Ha, #Hc, #Hl⟩
  imod (nav_nodeOk (GF := GF) (n := n) (w := w) (u := u) (σ := σ) (ℓ := ℓ)) $$ [HR Ha Hc Hw] with ⟨%hno, HR, -⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; isplitl []; iexact Hc; iexact Hw
  have hok : NodeOk w σ := hno.resolve_left hT
  have key : LookGoal L₀ D₀ n w S (σ, ℓ) U ss := by
    cases hG with
    | nil => exact look_end hok hT
    | tup hu _ =>
      exact look_tup hok hT fun σs u' hi e _ => hstep _ (by subst e; exact .tup hi) _ _ _ rfl
    | con hu _ =>
      exact look_con hok hT fun σs u' hj e _ => hstep _ (by subst e; exact .con hj) _ _ _ rfl
    | box =>
      exact look_box hok hT fun y X ℓ' e hy => hstep _ (by subst e; exact .ptr hy) _ _ _ rfl
    | ref =>
      exact look_ref hok hT fun y X ℓ' e hy => hstep _ (by subst e; exact .ptr hy) _ _ _ rfl
    | loan => exact absurd rfl (hss _).1
    | shr => exact absurd rfl (hss _).2
    | key =>
      exact look_key hok hT fun C P e Lk e' _ => hstep _ (by subst e'; exact .content) _ _ _ rfl
    | own =>
      exact look_own hok hT fun C P κ e e' _ => hstep _ (by subst e'; exact .content) _ _ _ rfl
  iapply (key old u Zs Ds hG hl hE hk hI h0 d0)
  isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha
  isplitl []; iexact Hc; iexact Hl

/-- The witness side: the silent nodes (pin, lender, dead owner) by `hsil`, a dead claim by `hclm`. -/
theorem look_witR [RdrSwitch GF Loc Val K B interpI]
    {σ : Share CAtom K B} {ℓ : Loc} {U : Share CAtom K B} {ss : List SStepG}
    (hsil : ∀ c', SilR w L₀ c' (σ, ℓ) → (∀ t P, σ ≠ .life .none t P) → LookGoal L₀ D₀ n w S c' U ss)
    (hclm : ∀ t P, σ = .life .none t P → dead w t = true → LookGoal L₀ D₀ n w S (σ, ℓ) U ss)
    (hstep : ∀ c', LookSub c' (σ, ℓ) → ∀ U' s ss', ss = s :: ss' → LookGoal L₀ D₀ n w S c' U' ss')
    (hss : ∀ ss', ss ≠ .loan :: ss' ∧ ss ≠ .shr :: ss') : LookGoal L₀ D₀ n w S (σ, ℓ) U ss := by
  by_cases hT : Transp w σ
  · match σ, hT, hsil, hclm with
    | .pin y σ', _, hsil, _ => exact look_pin (hsil _ .pin fun _ _ h => nomatch h)
    | .life .show s X, _, hsil, _ => exact look_lend (hsil _ .lend fun _ _ h => nomatch h)
    | .life .none t P, ht, _, hclm => exact hclm t P rfl ht
    | .life (.edit C P) e κ, he, hsil, _ => exact look_cont he (hsil _ (.cont he) fun _ _ h => nomatch h)
    | .life (.read _) _ _, h, _, _ => exact h.elim
    | .val _, h, _, _ | .empty _, h, _, _ | .none _, h, _, _ | .tuple _, h, _, _ | .variant _ _, h, _, _
    | .ptr _ _, h, _, _ | .nom _ _ _ _, h, _, _ | .fn _ _ _, h, _, _ => exact h.elim
  · exact look_nodeR hT hstep hss

/-- One position: the bound's own steps (loan, shared) and the structural moves by the shorter path `hO`. -/
theorem look_stepR [RdrSwitch GF Loc Val K B interpI]
    {σ : Share CAtom K B} {ℓ : Loc} {U : Share CAtom K B} {ss : List SStepG}
    (hO : ∀ ss' : List SStepG, ss'.length < ss.length → ∀ c U', LookGoal L₀ D₀ n w S c U' ss')
    (hsil : ∀ c', SilR w L₀ c' (σ, ℓ) → (∀ t P, σ ≠ .life .none t P) → LookGoal L₀ D₀ n w S c' U ss)
    (hclm : ∀ t P, σ = .life .none t P → dead w t = true → LookGoal L₀ D₀ n w S (σ, ℓ) U ss) :
    LookGoal L₀ D₀ n w S (σ, ℓ) U ss := by
  have hst : ∀ c', LookSub c' (σ, ℓ) → ∀ U' s ss', ss = s :: ss' → LookGoal L₀ D₀ n w S c' U' ss' :=
    fun c' _ U' s ss' h => hO ss' (by subst h; simp) c' U'
  cases ss with
  | nil => exact look_witR hsil hclm hst fun _ => ⟨nofun, nofun⟩
  | cons s ss' =>
    cases s with
    | loan =>
      intro old u Zs Ds hG hl hE hk hI h0 d0
      cases hG with
      | loan hG' => exact look_loan (hO ss' (by simp) _ _) old u Zs Ds (.loan hG') hl hE hk hI h0 d0
    | shr =>
      intro old u Zs Ds hG hl hE hk hI h0 d0
      cases hG with
      | shr hG' => exact look_shr (hO ss' (by simp) _ _) old u Zs Ds (.shr hG') hl hE hk hI h0 d0
    | _ => exact look_witR hsil hclm hst fun _ => ⟨nofun, nofun⟩

theorem look_claimR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {t : Slot} {P U : Share CAtom K B} {ℓ : Loc} {ss : List SStepG} (ht : dead w t = true)
    (hnone : ∀ (L₀ : Layout B) (ℓ₀ : Loc) (Lx : Slot → (Share CAtom K B × Loc) → Prop) (Dx : Atom → Prop),
      ¬ LookInv Lx Dx w (.none L₀, ℓ₀) U)
    (ih : ∀ (c' : Share CAtom K B × Loc) (Zr : SLog Loc K B), c'.2 = ℓ → Acc (SilR w (finOf Zr)) c' →
      LookGoal (fun t' c₀ => L₀ t' c₀ ∨ finOf Zr t' c₀) D₀ n w S c' U ss) :
    LookGoal L₀ D₀ n w S (.life .none t P, ℓ) U ss := by
  intro old u Zs Ds hG hl hE hk hI h0 d0
  have hd : t.atom ∈ w.dead := World.dead_iff.1 ht
  have hdt : now (· = w) ⊢@{T} dead t.atom := now_mono fun _ e => e ▸ hd
  iintro ⟨HR, #Hw, HS, #Ha, #Hc, #Hl⟩
  ihave #Hd := hdt $$ Hw
  imod (chase_round (GF := GF) (Val := Val) (n := n) (w := w) (u := u) (ℓ := ℓ) (t := t) (P := P)) $$ [HR Hw Ha Hd Hc]
    with ⟨HR, %c_t, %f_t, %Zr, %Dr, %⟨hloc, hacc⟩, #HF, HSat, #Hr⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hd; iexact Hc
  unfold SatF
  icases HSat with ⟨%R, %Zs₂, %Ds₂, %hu, #Hl₂, #Hle⟩
  have hfe : leF (GF := GF) R ((P, ℓ) : LCode Loc K B) ⊢@{T}
      now (fun w' => Codes.le (W := World) w' R ((P, ℓ) : LCode Loc K B)) := fact_elim
  ihave #Hle' := hfe $$ Hle
  ihave %hw := ((log_now_sep_now (GF := GF) (C := LCode Loc K B) (ν := (· = w))
    (μ := fun w' => Codes.le (W := World) w' R ((P, ℓ) : LCode Loc K B))).trans (now_elim fun w' h => by
      obtain ⟨e', h⟩ := h; exact e' ▸ h)) $$ [Hw Hle']
  · isplitl []; iexact Hw; iexact Hle'
  obtain ⟨-, hRu⟩ := (RdrSwitch.hU (GF := GF) (Val := Val) (interp := interpI) _ _ _ _).1 hu
  ihave #H1 := (evLog_one (GF := GF) (t := t) (c := c_t) (f := f_t) (a := t.atom)) $$ [HF Hd]
  · isplitl []; iexact HF; iexact Hd
  ihave #H2₀ := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl Hl₂]
  · isplitl []; iexact Hl; iexact Hl₂
  ihave #H2 := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [H2₀ Hr]
  · isplitl []; iexact H2₀; iexact Hr
  ihave #Hl₁ := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [H2 H1]
  · isplitl []; iexact H2; iexact H1
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc K B)) $$ Hl₁ with #Hf
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) fun _ h => h) $$ Hf
  ihave #Hn := (evLog_now (GF := GF) (C := LCode Loc K B)) $$ Hl₁
  ihave %hD₁ := ((log_now_sep_now (GF := GF) (C := LCode Loc K B) (ν := (· = w))).trans (now_elim fun w' h => by
      obtain ⟨e', h⟩ := h; exact e' ▸ h)) $$ [Hw Hn]
  · isplitl []; iexact Hw; iexact Hn
  have hZ : ∀ t' c', finOf Zs t' c' → finOf (Zs ++ Zs₂ ++ Zr ++ [(t, c_t, f_t)]) t' c' :=
    fun _ _ ⟨f, h⟩ => ⟨f, by simp [h]⟩
  have hZ₂ : ∀ t' c', finOf Zs₂ t' c' → finOf (Zs ++ Zs₂ ++ Zr ++ [(t, c_t, f_t)]) t' c' :=
    fun _ _ ⟨f, h⟩ => ⟨f, by simp [h]⟩
  have hZr : ∀ t' c', finOf Zr t' c' → finOf (Zs ++ Zs₂ ++ Zr ++ [(t, c_t, f_t)]) t' c' :=
    fun _ _ ⟨f, h⟩ => ⟨f, by simp [h]⟩
  have hc : finOf (Zs ++ Zs₂ ++ Zr ++ [(t, c_t, f_t)]) t c_t := ⟨f_t, by simp⟩
  have hDD : ∀ a ∈ Ds, a ∈ Ds ++ Ds₂ ++ Dr ++ [t.atom] := fun _ h => by simp [h]
  have hDD₂ : ∀ a ∈ Ds₂, a ∈ Ds ++ Ds₂ ++ Dr ++ [t.atom] := fun _ h => by simp [h]
  have hsat : SatH (finOf (Zs ++ Zs₂ ++ Zr ++ [(t, c_t, f_t)])) (· ∈ Ds ++ Ds₂ ++ Dr ++ [t.atom]) w c_t P :=
    ⟨R.1, hRu.mono hZ₂ hDD₂, hw.2⟩
  have hI' : LookInv (finOf (Zs ++ Zs₂ ++ Zr ++ [(t, c_t, f_t)])) (· ∈ Ds ++ Ds₂ ++ Dr ++ [t.atom]) w c_t U :=
    LookInv.claim hfun ht hc hsat.lookInv (hI.mono hZ hDD)
  have hN : c_t.1.isNone = false := by
    cases e : c_t.1 with
    | none L₀ =>
      obtain ⟨c₁, c₂⟩ := c_t
      simp only at e; subst e
      exact absurd hI' (hnone _ _ _ _)
    | _ => rfl
  have hL : c_t.1.layout = P.layout := (ResF.layout hRu).trans (layout_eq_of_leHf hw.2)
  have hRes : Res (finOf (Zs ++ Zs₂ ++ Zr ++ [(t, c_t, f_t)])) (· ∈ Ds ++ Ds₂ ++ Dr ++ [t.atom]) (.life .none t P, ℓ) c_t.1 :=
    .claim (by simp) hc hloc hL hN .keep
  ihave #Hc' := (cert_resT (interp := interpI) (n? := some n) (u := u) hRes) $$ [Ha Hl₁ Hc]
  · isplitl []; iexact Ha; isplitl []; iexact Hl₁; iexact Hc
  have hk' : KeyRP c_t ss := fun l r h => (hk l r h).imp_right fun ⟨_, e⟩ => by simp [Share.RefPointee] at e
  have hgoal := ih c_t Zr hloc hacc old u _ _ hG hl hE hk' hI'
    (fun t' c' h => h.elim (fun h => hZ _ _ (h0 _ _ h)) (hZr _ _)) (fun a h => hDD a (d0 a h))
  rw [hloc] at hgoal
  ihave Hg := hgoal $$ [HR Hw HS Ha Hc' Hl₁]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha
    isplitl []; iexact Hc'; iexact Hl₁
  imod Hg with ⟨HR, HS, %Zs', %Ds', %v, %ce, %u', %⟨h₁, h₂, h₃, h₄⟩, Hl'⟩
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists Zs', Ds', v, ce, u'
  isplit
  · ipureintro
    refine ⟨.claim (h₄ _ (by simp)) (h₃ _ _ hc) hloc ⟨R.1, (hRu.mono hZ₂ hDD₂).mono h₃ h₄, hw.2⟩ h₁, ?_,
      fun t' c' h => h₃ t' c' (hZ t' c' h), fun a h => h₄ a (hDD a h)⟩
    exact h₂
  · iexact Hl'

theorem silR_acc_mono {Lg L' : Slot → (Share CAtom K B × Loc) → Prop} (hL : ∀ t c, Lg t c → L' t c)
    {c : Share CAtom K B × Loc} (h : Acc (SilR w Lg) c) : Acc (SilR w L') c :=
  Subrelation.accessible (fun {_ _} hs => by
    cases hs with
    | pin => exact .pin
    | lend => exact .lend
    | cont he => exact .cont he
    | claim ht hl hu => exact .claim ht hl fun c₀ h => hu c₀ (hL _ _ h)) h

/-- The look's run, re-founded: on the bound path; at one path, `Acc` of the silent moves along a chase's chain
    (`pacc`), else on the size of the code (`pfresh`), a dead claim starting a chase (`look_claimR`). -/
theorem look_goR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI] :
    ∀ (N : Nat) (ss : List SStepG), ss.length < N → ∀ (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop)
      (σ : Share CAtom K B) (ℓ : Loc) (U : Share CAtom K B), LookGoal L D n w S (σ, ℓ) U ss := by
  intro N
  induction N with
  | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ihN =>
  intro ss hss
  have hO : ∀ (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (ss' : List SStepG),
      ss'.length < ss.length → ∀ (c : Share CAtom K B × Loc) U', LookGoal L D n w S c U' ss' :=
    fun L D ss' h c U' => ihN ss' (by omega) L D c.1 c.2 U'
  have pacc : ∀ (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (c : Share CAtom K B × Loc),
      Acc (SilR w L) c → ∀ U, LookGoal L D n w S c U ss := by
    intro L D c ha
    induction ha with
    | intro c _ ihc =>
    intro U
    obtain ⟨σ, ℓ⟩ := c
    refine look_stepR (hO L D) (fun c' h _ => ihc c' h U) fun t P e ht => ?_
    subst e
    intro old u Zs Ds hG hl hE hk hI h0 d0
    exact look_claim ht (fun _ _ _ _ => lookInv_none_false hG hl hE)
      (fun c' hloc hu => ihc c' (.claim ht hloc hu) U) old u Zs Ds hG hl hE hk hI h0 d0
  intro L D σ
  induction σ using (measure (fun σ : Share CAtom K B => σ.size)).wf.induction with
  | h σ ihσ =>
  intro ℓ U
  refine look_stepR (hO L D) (fun c' hs hne => ?_) fun t P e ht => ?_
  · cases hs with
    | pin => exact ihσ _ (by show Share.size _ < Share.size _; simp only [Share.size]; omega) _ U
    | lend => exact ihσ _ (by show Share.size _ < Share.size _; simp only [Share.size, Access.size]; omega) _ U
    | cont _ => exact ihσ _ (by show Share.size _ < Share.size _; simp only [Share.size, Access.size]; omega) _ U
    | claim _ _ _ => exact absurd rfl (hne _ _)
  · subst e
    intro old u Zs Ds hG hl hE hk hI h0 d0
    exact look_claimR ht (fun _ _ _ _ => lookInv_none_false hG hl hE)
      (fun c' Zr _ hacc => pacc _ D c' (silR_acc_mono (fun _ _ h => Or.inr h) hacc) U) old u Zs Ds hG hl hE hk hI h0 d0

end BorrowCheck.BL.ResCore
