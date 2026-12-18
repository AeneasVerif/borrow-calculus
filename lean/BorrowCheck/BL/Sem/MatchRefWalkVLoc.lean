module

public import BorrowCheck.BL.Sem.MatchOwnHandRLoc
public import BorrowCheck.BL.Sem.MatchRefHandSLoc
public import BorrowCheck.BL.Sem.MatchRefRootPayLoc

@[expose] public noncomputable section

/-! L4, located: case 4's walk in hand on the resource, at the real unfolding (`WalkG`): the code in hand is deeply
    normal and carries an unfolding through a held log, read-below the bound; the cell at the end of the path and a
    live lender give `RefHOutS`. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Worlds (dead dead_mono)

section WalkR

open BorrowCheck.BC FromBC

variable [Adts] {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc BCK Shape)] [LeafI GF BCK]
  [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [IslandsEx GF (LCode Loc BCK Shape) interpI]
  [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]
  [IslandsOpenTriv GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- A live lender met in hand, paid, through the held log: the look from its root token to the reference cell, NEST's step at the pinned
    pointer, the run through `run_pay`. -/
theorem ref_lookL [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {n : Nat} {w : World} {S : Mem.St GF}
    {b : Shape} {U₁ : Share CAtom BCK Shape} {β : CAtom} {L₁ : Layout Shape}
    (hb : Leaf.isRef (K := BCK) b = true) (hβ : dead w β = false)
    {s : CAtom} {X U : Share CAtom BCK Shape} {ss : List SStepG} {ℓ : Loc} {pk : LCode Loc BCK Shape}
    {Zs : SLog Loc BCK Shape} {Ds : List Atom}
    (hk : KeyRP (X, ℓ) ss) (hG : GetAtG (.ptr b (.life (.read U₁) β (.none L₁))) U ss) (hl : LiveP w U ss)
    (hI : LookInv (finOf Zs) (· ∈ Ds) w (X, ℓ) U) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ alive s.atom ∗
      evLog (GF := GF) Zs Ds ∗ IslandsI.Key (GF := GF) s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      IslandsI.Key (GF := GF) s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk ∗
      RefHOutS (Val := Val) w S (X, ℓ) U ss (.ptr b (.life (.read U₁) β (.none L₁))) b) := by
  have hEk : EndOk w (.ptr b (.life (.read U₁) β (.none L₁))) := .inr ⟨b, U₁, β, L₁, hb, hβ, rfl⟩
  have hal : alive s.atom ⊢@{TP} aliveD {s.atom} := now_mono fun _ h e he => by
    rw [Finset.mem_singleton] at he; subst he; exact h
  have hcov : (emp : TP) ⊢ coversF (GF := GF) {s.atom} (insert s.atom ∅) :=
    coversF_intro (GF := GF) (C := LCode Loc BCK Shape) (by simp)
  iintro ⟨HR, #Hw, HS, #Ha, #Hl, HK⟩
  have r0 := IslandsIdxW.fz_rootK (GF := GF) (interp := interpI) (n := n) (K := .rdI n) (s := s)
    (c := ((X, ℓ) : LCode Loc BCK Shape)) (p := pk) rfl
  simp only [Cap.tok] at r0
  imod r0 $$ [HR HK] with ⟨HR, HK, %f, #Hr⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HK
  ihave #Hc := (cert_root (interp := interpI) (tol := false) (n := n) (s := s) (X := X) (ℓ := ℓ) (f := f)) $$ Hr
  ihave #HaD := hal $$ Ha
  ihave #Hcv := hcov $$ []
  · iempintro
  ihave Hg := (look_goR (n := n) (w := w) (S := S) (ss.length + 1) ss (Nat.lt_succ_self _)
    (finOf Zs) (· ∈ Ds) X ℓ U _ {s.atom} Zs Ds hG hl hEk hk hI
    (fun _ _ h => h) (fun _ h => h)) $$ [HR HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact HaD
    isplitl []; iexact Hc; iexact Hl
  imod Hg with ⟨HR, HS, %Zs', %Ds', %v, %ce, %u', %⟨hd, hrd, hZ, hDD⟩, #Hl', #Ha', #Hce⟩
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc BCK Shape)) $$ Hl' with #Hf'
  ihave %hfun' := (now_elim (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF) fun _ h => h) $$ Hf'
  ihave %hD' := (hD_of (GF := GF) (w := w) (Zs := Zs') (Ds := Ds')) $$ [Hw Hl']
  · isplitl []; iexact Hw; iexact Hl'
  have hE : ∀ c : Share CAtom BCK Shape × Loc, c = ce ∧ LookEndV (GF := GF) S v c → c.1.isNone = false := by
    rintro c ⟨-, ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩⟩ <;> rw [e] <;> rfl
  obtain ⟨-, z, ℓz, -, -, hz, rfl, he⟩ := hd.look (fun a h => hD' a h) hfun' hE hG hEk.hollow (hI.mono hZ hDD)
  obtain ⟨y, Y, ℓ', L', rfl, h1, h2, h3⟩ : ∃ y Y ℓ' L', z = .ptr b (.pin y Y) ∧ Mem.reads S ℓz v ∧
      Mem.IsPtr (GF := GF) v b ℓ' L' ∧ LocGeom.addr ℓ' = y := by
    obtain ⟨y, Y, _, ℓ', L', rfl, -⟩ := LookInv.end_ref hβ hz he.endS
    rcases he with ⟨_, _, _, _, e, -⟩ | ⟨b', y', Y', ℓ', L', e, h1, h2, h3⟩
    · cases e
    · simp only [Share.ptr.injEq, Share.pin.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨_, _, ℓ', L', rfl, h1, h2, h3⟩
  have hrunE : LookDom w (finOf Zs') (· ∈ Ds') (fun c => c = (.ptr b (.pin y Y), ℓz)) (X, ℓ) U ss :=
    LookDom.monoE (fun c h => h.1) hd
  imod (nest_step (n := n) (w := w) (S := S) h3 hb hβ hz) $$ [HR HS]
    with ⟨HR, HS, %ρ₁, %ρ_c, %a₀, %L₀, %Zs₁, %Ds₁, %⟨hY, hρ, ha₀, -⟩, #Hc₀, #Hl₁⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha'
    isplitl []; iexact Hce; iexact Hl'
  have hp := run_pay (GF := GF) (Val := Val) (n := n) (w := w) (s := s) (X := X) (ℓ := ℓ) (f := f) hrunE
    (d₀ := ∅) (u := {s.atom}) .here
  unfold PayOut at hp
  imod hp $$ [HR Hw HaD Hcv Hr Hl'] with ⟨HR, %Zp, %Dp, %⟨hZp, hDp, hpay⟩, #Hlp⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact HaD; isplitl []; iexact Hcv
    isplitl []; iexact Hr; iexact Hl'
  ihave #Hl2 := (evLog_app (GF := GF) (C := LCode Loc BCK Shape)) $$ [Hlp Hl₁]
  · isplitl []; iexact Hlp; iexact Hl₁
  have hZ2 : ∀ t c, finOf Zs' t c → finOf (Zp ++ Zs₁) t c := fun t c h => by rw [finOf_app]; exact .inl (hZp t c h)
  have hD2 : ∀ e, e ∈ Ds' → e ∈ Dp ++ Ds₁ := fun e h => List.mem_append_left _ (hDp e h)
  obtain ⟨ys, hys⟩ := unpin_pinsR (Y := Y)
  rw [hY] at hys
  subst hys
  have hst : Res (finOf (Zp ++ Zs₁)) (· ∈ Dp ++ Ds₁) (ρ_c, ℓ') ρ₁ := by
    rcases hρ with rfl | hρ
    · exact ResF.refl
    · exact hρ.mono (fun t c h => by rw [finOf_app]; exact .inr h) (fun e h => List.mem_append_right _ h)
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS; isplitl [HK]; iexact HK
  unfold RefHOutS
  iexists Zp ++ Zs₁, Dp ++ Ds₁, y, ys, ρ₁, ρ_c, a₀, L₀, ℓz, ℓ', v, L'
  isplit
  · ipureintro
    exact ⟨hrd, h1, h2, h3, ha₀, hz.mono hZ2 hD2, hst,
      hpay.mono (fun t c h => by rw [finOf_app]; exact .inl h) (fun e h => List.mem_append_left _ h)⟩
  · isplitl []; iexact Hc₀; iexact Hl2

variable {n : Nat} {w : World} {S : Mem.St GF} {Zs : SLog Loc BCK Shape} {Ds : List Atom}
  {b : Shape} {U₁ : Share CAtom BCK Shape} {β : CAtom} {L₁ : Layout Shape}

/-- The reference cell at the end of the path. -/
theorem walkG_cellV (hβ : dead w β = false) {b0 : Shape} {y : Nat} {Y R : Share CAtom BCK Shape} {ℓ : Loc}
    (hR : Res (finOf Zs) (· ∈ Ds) (.ptr b0 (.pin y Y), ℓ) R) (hle : w ⊩ R ≤ʳ .ptr b (.life (.read U₁) β (.none L₁)))
    (hD : ∀ a ∈ Ds, a ∈ w.dead) (hb : Leaf.isRef (K := BCK) b = true) :
    WalkG (Val := Val) n w S Zs Ds R (.ptr b0 (.pin y Y), ℓ)
      (fun c => RefHOutS (Val := Val) w S c (.ptr b (.life (.read U₁) β (.none L₁))) []
        (.ptr b (.life (.read U₁) β (.none L₁))) b) := by
  have hI : LookInv (finOf Zs) (· ∈ Ds) w (.ptr b0 (.pin y Y), ℓ) (.ptr b (.life (.read U₁) β (.none L₁))) :=
    ⟨R, hR, hle⟩
  refine walkG_of_B hR ⟨?_, fun e he => by cases he⟩
  iintro ⟨HR, #Hw, HS, #Hl, HX⟩
  ihave ⟨%ℓ', %hy, HX⟩ := (rawI_ptr_locR (GF := GF) (b := b0) (y := y) (σ := Y) (ℓ := ℓ)) $$ HX
  have hhol : (Share.life (.read U₁) β (.none L₁)).hollow (dead w) = false := by simp [Share.hollow, hβ]
  obtain ⟨rfl, hI'⟩ := LookInv.ptr_live hy hhol hI
  ihave ⟨%hrp, HX⟩ := (and_intro (rawI_ptr_refPointee (GF := GF) (Val := Val) (b := b0) (σ := .pin y Y) (ℓ := ℓ))
    .rfl) $$ HX
  obtain ⟨ρ, a₀, L₀, hY⟩ := LookInv.rd_pointee (fun a h => hD a h) hβ (show Y.RefPointee = true from hrp hb) hI'
  have hrd : LookInv (finOf Zs) (· ∈ Ds) w
      (.life (.read ρ) a₀ (.none L₀), ℓ') (.life (.read U₁) β (.none L₁)) := hY ▸ LookInv.unpin hI'
  have ha₀ := (LookInv.rd hβ hrd).1
  obtain ⟨ys, hys⟩ := unpin_pinsR (Y := Y)
  rw [hY] at hys
  subst hys
  ihave ⟨Hp, HX, HQ⟩ := (rawI_ptr_cell (GF := GF) (b := b0) (ℓ := ℓ) (ℓ' := ℓ')
    (σ₂ := pinsR ys (.life (.read ρ) a₀ (.none L₀))) hy) $$ HX
  ihave ⟨HX, HQ'⟩ := (rawI_pin_acc (GF := GF) (x := y) (σ := pinsR ys (.life (.read ρ) a₀ (.none L₀)))
    (ℓ := ℓ')) $$ HX
  ihave ⟨HX, HQ''⟩ := (rawI_pinsR_acc (GF := GF) (ys := ys) (σ := .life (.read ρ) a₀ (.none L₀)) (ℓ := ℓ'))
    $$ HX
  ihave ⟨#Hc, HX⟩ := (rawI_read_keep (GF := GF) (Val := Val) (ρ := ρ) (a := a₀) (L := L₀) (ℓ := ℓ')) $$ HX
  ihave ⟨%hφ, HS, Hp⟩ := (obs_keep (K := BCK) (B := Shape) (RawI.obs_ptrP (GF := GF) (Loc := Loc) (S := S) (ℓ := ℓ)
    (ℓ' := ℓ') (b := b0) (L := (pinsR ys (.life (.read ρ) a₀ (.none L₀))).layout))) $$ [HS Hp]
  · isplitl [HS]; iexact HS; iexact Hp
  obtain ⟨v₀, hrd0, hp, -⟩ := hφ
  icases Hc with (#Hd | #Hc)
  · ihave %h := (dead_now_true (GF := GF) (Loc := Loc) (w := w) (a := a₀)) $$ [Hd Hw]
    · isplitl []; iexact Hd; iexact Hw
    rw [ha₀] at h; cases h
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  isplitl [HQ HQ' HQ'' HX Hp]
  · ispecialize HQ'' $$ HX; ispecialize HQ' $$ HQ''; ispecialize HQ $$ HQ' Hp; iexact HQ
  unfold RefHOutS
  iexists Zs, Ds, y, ys, ρ, ρ, a₀, L₀, ℓ, ℓ', v₀, _
  isplit
  · ipureintro
    exact ⟨.nil hrd0, hrd0, hp, hy, ha₀, hI, ResF.refl, .stop rfl⟩
  · isplitl []; iexact Hc; iexact Hl

/-- A live lender in hand: the look, paid. -/
theorem walkG_lendV [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    (hb : Leaf.isRef (K := BCK) b = true) (hβ : dead w β = false)
    {s : CAtom} {X U R : Share CAtom BCK Shape} {ss : List SStepG} {ℓ : Loc}
    (hs : dead w s = false) (hk : KeyRP (X, ℓ) ss) (hG : GetAtG (.ptr b (.life (.read U₁) β (.none L₁))) U ss)
    (hl : LiveP w U ss) (hR : Res (finOf Zs) (· ∈ Ds) (.life .show s X, ℓ) R) (hle : w ⊩ R ≤ʳ U) :
    WalkG (Val := Val) n w S Zs Ds R (.life .show s X, ℓ)
      (fun c => RefHOutS (Val := Val) w S c U ss (.ptr b (.life (.read U₁) β (.none L₁))) b) := by
  have hI : LookInv (finOf Zs) (· ∈ Ds) w (X, ℓ) U := LookInv.lend ⟨R, hR, hle⟩
  have hal : now (· = w) ⊢@{TP} alive s.atom := alive_at (GF := GF) (Loc := Loc) (K := BCK) (B := Shape)
    (fun h => by have := World.dead_iff.2 h; rw [hs] at this; cases this)
  refine walkG_of_B hR ⟨?_, fun e₀ hH => ?_⟩
  · have hsk := rawO_showKey (GF := GF) (Loc := Loc) (Val := Val) (g := none) (a := s) (R := X) (ℓ := ℓ)
    rw [rawO_none] at hsk
    dsimp only
    iintro ⟨HR, #Hw, HS, #Hl, HO⟩
    ihave ⟨%pk, HK, HB⟩ := hsk $$ HO
    ihave #Ha := hal $$ Hw
    imod (ref_lookL (Val := Val) (n := n) (S := S) hb hβ hk hG hl hI) $$ [HR HS HK] with ⟨HR, HS, HK, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha
      isplitl []; iexact Hl; iexact HK
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    isplitl [HB HK]; iapply HB; iexact HK
    iapply (refHOutS_map (Val := Val) (c := (X, ℓ)) (c' := (.life .show s X, ℓ)) (fun _ _ _ hR => .lend hR)
      fun _ hr => hr)
    iexact HO
  · dsimp only
    iintro ⟨HR, #Hw, HS, #Hl, HE⟩
    ihave ⟨%pk, HK, HB⟩ := (rawI_showKeyE (Val := Val) (e := e₀) (s := s) (X := X) (ℓ := ℓ)) $$ HE
    ihave #Ha := hal $$ Hw
    imod (ref_lookL (Val := Val) (n := n) (S := S) hb hβ hk hG hl hI) $$ [HR HS HK] with ⟨HR, HS, HK, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha
      isplitl []; iexact Hl; iexact HK
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    isplitl [HB HK]; iapply HB; iexact HK
    iapply (refHOutS_map (Val := Val) (c := (X, ℓ)) (c' := (.life .show s X, ℓ)) (fun _ _ _ hR => .lend hR)
      fun _ hr => hr)
    iexact HO

/-- Pins and live lenders in hand are walked through, a dead key over `none` is excluded by the bound. -/
theorem walkG_stripV [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    (hb : Leaf.isRef (K := BCK) b = true) (hβ : dead w β = false)
    {U : Share CAtom BCK Shape} {ss : List SStepG} (hG : GetAtG (.ptr b (.life (.read U₁) β (.none L₁))) U ss)
    (hl : LiveP w U ss)
    (H : ∀ (σ : Share CAtom BCK Shape) (ℓ : Loc) (R : Share CAtom BCK Shape), NodeOk w σ → ¬ Transp w σ →
      Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R → w ⊩ R ≤ʳ U → σ.dnf (dead w) = true → KeyRP (σ, ℓ) ss →
      WalkG (Val := Val) n w S Zs Ds R (σ, ℓ)
        (fun c => RefHOutS (Val := Val) w S c U ss (.ptr b (.life (.read U₁) β (.none L₁))) b)) :
    ∀ (σ : Share CAtom BCK Shape) (ℓ : Loc) (R : Share CAtom BCK Shape), Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R →
      w ⊩ R ≤ʳ U → σ.dnf (dead w) = true → KeyRP (σ, ℓ) ss →
      WalkG (Val := Val) n w S Zs Ds R (σ, ℓ)
        (fun c => RefHOutS (Val := Val) w S c U ss (.ptr b (.life (.read U₁) β (.none L₁))) b) := by
  have hh : (Share.ptr b (.life (.read U₁) β (.none L₁))).hollow (dead w) = false := by
    simp [Share.hollow, hβ]
  have hU := LiveP.hollow hl hG hh
  intro σ
  induction hsz : σ.size using Nat.strong_induction_on generalizing σ with
  | _ k ih =>
  intro ℓ R hR hle hdn hK
  refine walkG_of_nodeOk fun hok => ?_
  by_cases hT : Transp w σ
  swap
  · exact H σ ℓ R hok hT hR hle hdn hK
  match σ, hT, ih, hsz, hR, hle, hdn, hK with
  | .pin y σ', _, ih, hsz, hR, hle, hdn, hK =>
    obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_pin hR
    exact walkG_pin (ih σ'.size (by subst hsz; simp only [Share.size]; omega) σ' rfl ℓ ρ hρ (pin_leR_iff.1 hle)
      (dnf_pin hdn) hK.pin) fun σ₁ => refHOutS_map (Val := Val) (c := (σ₁, ℓ)) (c' := (.pin y σ₁, ℓ))
        (fun _ _ _ hR => .pin hR) fun _ hr => hr
  | .life .show s X, _, _, _, hR, hle, hdn, hK =>
    exact walkG_lendV hb hβ (dnf_lend hdn) hK.lend hG hl hR hle
  | .life .none t P, ht, _, _, _, _, hdn, _ =>
    have ht' : dead w t = true := ht
    rw [dnf_claim hdn] at ht'; cases ht'
  | .life (.edit C P) e κ, he, _, _, hR, hle, hdn, _ =>
    have he' : dead w e = true := he
    cases κ with
    | none L₀ =>
      exfalso
      obtain ⟨R', hR', hle'⟩ := LookInv.cont he' ⟨R, hR, hle⟩
      cases hR'
      have h1 := hollow_of_leR hle' (by simp [Share.hollow])
      rw [hU] at h1; cases h1
    | _ => rw [(dnf_owner (by intro L h; cases h) hdn).1] at he'; cases he'
  | .life (.read _) _ _, h, _, _, _, _, _, _ => exact h.elim
  | .val _, h, _, _, _, _, _, _ | .empty _, h, _, _, _, _, _, _ | .none _, h, _, _, _, _, _, _
  | .tuple _, h, _, _, _, _, _, _ | .variant _ _, h, _, _, _, _, _, _ | .ptr _ _, h, _, _, _, _, _, _
  | .nom _ _ _ _, h, _, _, _, _, _, _ | .fn _ _ _, h, _, _, _, _, _, _ => exact h.elim

/-- THE WALK IN HAND OF CASE 4 AT THE REAL UNFOLDING. -/
theorem ref_walkR [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    (hb : Leaf.isRef (K := BCK) b = true) (hβ : dead w β = false) :
    ∀ (ss : List SStepG) (σ : Share CAtom BCK Shape) (ℓ : Loc) (U : Share CAtom BCK Shape)
      (Zs : SLog Loc BCK Shape) (Ds : List Atom) (R : Share CAtom BCK Shape),
      GetAtG (.ptr b (.life (.read U₁) β (.none L₁))) U ss → LiveP w U ss → OpenP w U ss → (∀ a ∈ Ds, a ∈ w.dead) →
      Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R → w ⊩ R ≤ʳ U → σ.dnf (dead w) = true → KeyRP (σ, ℓ) ss →
      WalkG (Val := Val) n w S Zs Ds R (σ, ℓ)
        (fun c => RefHOutS (Val := Val) w S c U ss (.ptr b (.life (.read U₁) β (.none L₁))) b) := by
  have hh : (Share.ptr b (.life (.read U₁) β (.none L₁))).hollow (dead w) = false := by
    simp [Share.hollow, hβ]
  intro ss
  induction ss with
  | nil =>
    intro σ ℓ U Zs Ds R hG hl _ hD hR hle hdn hK
    refine walkG_stripV hb hβ hG hl (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR hle hdn hK
    cases hG
    rcases LookInv.shape_ptr (fun a h => hD a h) hok hh ⟨R, hR, hle⟩ with h | ⟨y, X, rfl⟩
    · exact absurd h hT
    exact walkG_cellV hβ hR hle hD hb
  | cons s ss ih =>
    intro σ ℓ U Zs Ds R hG hl hop hD hR hle hdn hK
    cases s with
    | loan =>
      cases hG with | loan hG' =>
      cases hl with | loan hm hl' =>
      cases hop with | loan hop' =>
      have hd : dead w _ = true := World.dead_iff.2 hm
      exact walkG_mapO (ih σ ℓ _ Zs Ds R hG' hl' hop' hD hR ((leR_dead_right_iff hd).1 hle) hdn
        (hK.tail (by intro h; cases h))) fun σ₁ => refHOutS_map (Val := Val) (c := (σ₁, ℓ)) (c' := (σ₁, ℓ))
          (fun _ _ _ hR => .loan hd hR) fun _ hr => .loan hr
    | shr =>
      cases hG with | shr hG' =>
      cases hl with | shr hl' =>
      cases hop with | shr hop' =>
      exact walkG_mapO (ih σ ℓ _ Zs Ds R hG' hl' hop' hD hR (leR_show_iff.1 hle) hdn (hK.tail (by intro h; cases h)))
        fun σ₁ => refHOutS_map (Val := Val) (c := (σ₁, ℓ)) (c' := (σ₁, ℓ)) (fun _ _ _ hR => .shr hR)
          fun _ hr => .shr hr
    | tup i =>
      cases hG with | @tup Us _ u _ hu hG' =>
      cases hl with | tup hu' hl' =>
      cases hop with | tup hu'' hop' =>
      rw [hu] at hu'; cases hu'
      rw [hu] at hu''; cases hu''
      refine walkG_stripV hb hβ (.tup hu hG') (.tup hu hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR hle
        hdn hK
      rcases LookInv.shape_tuple (fun a h => hD a h) hok ⟨R, hR, hle⟩ with h | ⟨σs, rfl⟩
      · exact absurd h hT
      obtain ⟨ρs, rfl, hlρ, hs⟩ := ResF.inv_tuple hR
      obtain ⟨hlU, hf⟩ := List.forall₂_iff_get.1 (leR_tuple_tuple hle)
      obtain ⟨hiU, e⟩ := List.getElem?_eq_some_iff.1 hu
      have hi : i < σs.length := by omega
      have hiρ : i < ρs.length := by omega
      exact walkG_tup hi hlρ (List.getElem?_eq_getElem hiρ) hs
        (ih _ _ _ Zs Ds _ hG' hl' hop' hD (hs i hi hiρ) (e ▸ hf i hiρ (by omega)) (dnf_tup hi hdn)
          (hK.tail (by intro h; cases h)))
        fun vs hvs hrd σ₁ => refHOutS_map (Val := Val) (c := (σ₁, LocGeom.field ℓ i))
          (c' := (.tuple (σs.set i σ₁), ℓ))
          (fun _ _ _ hR => .tup (by simpa using hi) hu (by simpa using hR)) fun _ hr => .tup hrd (hvs ▸ hi) hu hr
    | con k j =>
      cases hG with | @con b' _ us _ u _ hu hG' =>
      cases hl with | con hu' hl' =>
      cases hop with | con hu'' hop' =>
      rw [hu] at hu'; cases hu'
      rw [hu] at hu''; cases hu''
      refine walkG_stripV hb hβ (.con hu hG') (.con hu hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR hle
        hdn hK
      rcases LookInv.shape_con (fun a h => hD a h) hok ⟨R, hR, hle⟩ with h | ⟨σs, rfl⟩
      · exact absurd h hT
      obtain ⟨ρs, rfl, hlρ, hs⟩ := ResF.inv_con hR
      obtain ⟨-, hall⟩ := leR_variant_variant (by simp) hle
      obtain ⟨⟨k', τs⟩, hm, hk', f⟩ := hall (k, ρs) (by simp)
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      obtain ⟨hlU, hf⟩ := List.forall₂_iff_get.1 f
      obtain ⟨hjU, e⟩ := List.getElem?_eq_some_iff.1 hu
      have hj : j < σs.length := by simp only at hlU; omega
      have hjρ : j < ρs.length := by omega
      exact walkG_con hj hlρ (List.getElem?_eq_getElem hjρ) hs
        (ih _ _ _ Zs Ds _ hG' hl' hop' hD (hs j hj hjρ) (e ▸ hf j hjρ (by simp only at hlU; omega)) (dnf_con hj hdn)
          (hK.tail (by intro h; cases h)))
        fun v vs hvs hc hrd σ₁ => refHOutS_map (Val := Val) (c := (σ₁, LocGeom.cfield ℓ k j))
          (c' := (.variant b' [(k, σs.set j σ₁)], ℓ))
          (fun _ _ _ hR => .con (by simpa using hj) hu (by simpa using hR)) fun _ hr => .con hrd hc (hvs ▸ hj) hu hr
    | box =>
      cases hG with | @box b' u _ hb' hpn hG' =>
      cases hl with | box hl' =>
      cases hop with | box hop' =>
      have hτ := LiveP.hollow hl' hG' hh
      have hh' : (Share.ptr b' u : Share CAtom BCK Shape).hollow (dead w) = false := by simp [Share.hollow, hb']
      refine walkG_stripV hb hβ (.box hb' hpn hG') (.box hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR
        hle hdn hK
      rcases LookInv.shape_ptr (fun a h => hD a h) hok hh' ⟨R, hR, hle⟩ with h | ⟨y, X, rfl⟩
      · exact absurd h hT
      obtain ⟨ρ, rfl, hρ⟩ : ∃ ρ, R = .ptr b' (.pin y ρ) ∧
          ∀ ℓ', LocGeom.addr ℓ' = y → Res (finOf Zs) (· ∈ Ds) (X, ℓ') ρ := by
        rcases ResF.inv_ptr hR with rfl | ⟨y', X', ℓ₀, ρ, e, hy₀, rfl, hρ⟩
        · exact ⟨X, rfl, fun _ _ => .keep⟩
        · simp only [Share.pin.injEq] at e; obtain ⟨rfl, rfl⟩ := e
          exact ⟨ρ, rfl, fun ℓ' hy => by rw [LocGeom.addr_inj (hy.trans hy₀.symm)]; exact hρ⟩
      have hρu := (leR_ptr_live hτ hle).2
      exact walkG_ptr hρ (fun ℓ' hy _ => ih X ℓ' u Zs Ds ρ hG' hl' hop' hD (hρ ℓ' hy) hρu (dnf_pin (dnf_ptr hdn))
          (hK.tail (by intro h; cases h)))
        fun ℓ' hy v₀ hrd hp hf σ₁ => refHOutS_map (Val := Val) (c := (σ₁, ℓ')) (c' := (.ptr b' (.pin y σ₁), ℓ))
          (fun _ _ _ hR => .box hb' hy hR) fun _ hr => .box hrd hp hf hr
    | ref =>
      cases hG with | @ref b' u _ hb' hpn hG' =>
      cases hl with | ref hl' =>
      cases hop with | ref hop' =>
      have hτ := LiveP.hollow hl' hG' hh
      have hh' : (Share.ptr b' u : Share CAtom BCK Shape).hollow (dead w) = false := by simp [Share.hollow, hτ]
      refine walkG_stripV hb hβ (.ref hb' hpn hG') (.ref hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR
        hle hdn hK
      rcases LookInv.shape_ptr (fun a h => hD a h) hok hh' ⟨R, hR, hle⟩ with h | ⟨y, X, rfl⟩
      · exact absurd h hT
      obtain ⟨ρ, rfl, hρ⟩ : ∃ ρ, R = .ptr b' (.pin y ρ) ∧
          ∀ ℓ', LocGeom.addr ℓ' = y → Res (finOf Zs) (· ∈ Ds) (X, ℓ') ρ := by
        rcases ResF.inv_ptr hR with rfl | ⟨y', X', ℓ₀, ρ, e, hy₀, rfl, hρ⟩
        · exact ⟨X, rfl, fun _ _ => .keep⟩
        · simp only [Share.pin.injEq] at e; obtain ⟨rfl, rfl⟩ := e
          exact ⟨ρ, rfl, fun ℓ' hy => by rw [LocGeom.addr_inj (hy.trans hy₀.symm)]; exact hρ⟩
      have hρu := (leR_ptr_live hτ hle).2
      exact walkG_ptr hρ (fun ℓ' hy hr => ih X ℓ' u Zs Ds ρ hG' hl' hop' hD (hρ ℓ' hy) hρu (dnf_pin (dnf_ptr hdn))
          (hK.ref (hr hb')))
        fun ℓ' hy v₀ hrd hp hf σ₁ => refHOutS_map (Val := Val) (c := (σ₁, ℓ')) (c' := (.ptr b' (.pin y σ₁), ℓ))
          (fun _ _ _ hR => .ref hb' hy hR) fun _ hr => .ref hrd hp hf hr
    | key =>
      cases hG with | @key a' C_U P_U L _ hG' =>
      cases hl with | key ha' hl' =>
      cases hop with | key ha'h hop' =>
      have hda' : dead w a' = false := Bool.eq_false_iff.2 fun h => ha' (World.dead_iff.1 h)
      refine walkG_stripV hb hβ (.key hG') (.key ha' hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR hle
        hdn hK
      rcases LookInv.shape_edit (fun a h => hD a h) hok hda' ⟨R, hR, hle⟩ with h | ⟨C, P, e, κ, rfl, he, hκ⟩
      · exact absurd h hT
      have hr := hK.key
      cases κ with
      | none L₀ =>
        obtain ⟨R_C, rfl, hRC⟩ := res_edit_live hD he hR
        obtain ⟨hCU, hdom⟩ := edit_leR_content he hκ hda' hle
        have heh : e.atom ∉ w.hid := not_hid_of_dead_imp ha' ha'h hdom
        exact walkG_edit he heh hRC (fun C₀ R₀ Zs₀ Ds₀ hD₀ hR₀ h₀ hd₀ => ih C₀ ℓ C_U Zs₀ Ds₀ R₀ hG' hl' hop' hD₀ hR₀
            (leR_trans (leHf_leR h₀) hCU) hd₀ (hK.tail (by intro h; cases h)))
          fun C₁ => refHOutS_map (Val := Val) (c := (C₁, ℓ)) (c' := (.life (.edit C₁ P) e (.none L₀), ℓ))
            (fun _ _ _ hR => .key he hda' hR) fun _ hr => .key hr
      | _ => simp [Share.RefPointee] at hr
    | own =>
      cases hG with | @own a' m' C_U P_U F _ hG' =>
      cases hl with | own ha' hl' =>
      cases hop with | own ha'h hop' =>
      have hda' : dead w a' = false := Bool.eq_false_iff.2 fun h => ha' (World.dead_iff.1 h)
      refine walkG_stripV hb hβ (.own hG') (.own ha' hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR hle
        hdn hK
      rcases LookInv.shape_edit (fun a h => hD a h) hok hda' ⟨R, hR, hle⟩ with h | ⟨C, P, e, κ, rfl, he, hκ⟩
      · exact absurd h hT
      obtain ⟨R_C, rfl, hRC⟩ := res_edit_live hD he hR
      obtain ⟨hCU, hdom⟩ := edit_leR_content he hκ hda' hle
      have heh : e.atom ∉ w.hid := not_hid_of_dead_imp ha' ha'h hdom
      exact walkG_edit he heh hRC (fun C₀ R₀ Zs₀ Ds₀ hD₀ hR₀ h₀ hd₀ => ih C₀ ℓ C_U Zs₀ Ds₀ R₀ hG' hl' hop' hD₀ hR₀
          (leR_trans (leHf_leR h₀) hCU) hd₀ (hK.tail (by intro h; cases h)))
        fun C₁ => refHOutS_map (Val := Val) (c := (C₁, ℓ)) (c' := (.life (.edit C₁ P) e κ, ℓ))
          (fun _ _ _ hR => .own he hda' hκ hR) fun _ hr => .own hr

/-- Case (B) of case 4 at the stop node: the walk in hand at the real unfolding, then `match_ref_cellS` at the
    merged log. -/
theorem matchRef_rootBV [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {g : Option ℚ} {A : CAtom} {σ₀ T₀ U R : Share CAtom BCK Shape} {ℓ : Loc} {ss : List SStepG}
    {p : List NStep}
    (hG : GetAtG (.ptr b (.life (.read U) β (.none L₁))) T₀ ss) (hl : LiveP w T₀ ss) (hop : OpenP w T₀ ss)
    (hb : Leaf.isRef (K := BCK) b = true) (hβ : dead w β = false) (hKR : KeyAfterRef ss)
    (hn : U.NarrowPathL p) (hlv : U.LiveOn p w)
    (hR : Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show A T₀) (hd : σ₀.dnf (dead w) = true) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      evLog (GF := GF) Zs Ds ∗ rawO g σ₀ ℓ ⊢@{TP}
    upd (interp := interpI) (RefOut (Val := Val) n S g A β T₀ U ℓ ss b L₁ p) := by
  iintro ⟨HR, #Hw, HS, #Hl, HO⟩
  ihave %hD := (hD_of (GF := GF) (w := w) (Zs := Zs) (Ds := Ds)) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  have hw := hand_walkONR (Val := Val) (g := g) (c := (σ₀, ℓ))
    (ref_walkR (Val := Val) (n := n) (S := S) hb hβ ss σ₀ ℓ T₀ Zs Ds R hG hl hop hD hR
      (leR_show_iff.1 (leHf_leR hle)) hd (KeyRP.of_keyAfterRef hKR))
  imod hw $$ [HR HS HO] with ⟨HR, HS, %σ₁, -, Ho, HO, HOut⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HO
  unfold RefHOutS OutR
  icases HOut with ⟨%Zh, %Dh, %y, %ys, %ρ, %ρ_c, %a₀, %L₀, %ℓz, %ℓ_y, %v, %Ly,
    %⟨hr, h1, h2, h3, ha₀, hz, hst, hrun⟩, HC, #Hlh⟩
  icases Ho with ⟨%R₁, %Zo, %Do, %⟨hR₁, hle₁⟩, #Hlo⟩
  ihave #Hlm := (evLog_app (GF := GF) (C := LCode Loc BCK Shape)) $$ [Hlh Hlo]
  · isplitl []; iexact Hlh; iexact Hlo
  have hL : ∀ t c, finOf Zh t c → finOf (Zh ++ Zo) t c := fun t c h => by rw [finOf_app]; exact .inl h
  have hL' : ∀ t c, finOf Zo t c → finOf (Zh ++ Zo) t c := fun t c h => by rw [finOf_app]; exact .inr h
  have hDh : ∀ e, e ∈ Dh → e ∈ Dh ++ Do := fun e h => List.mem_append_left _ h
  have hDo : ∀ e, e ∈ Do → e ∈ Dh ++ Do := fun e h => List.mem_append_right _ h
  have hal₀ : now (· = w) ⊢@{TP} aliveD {a₀.atom} :=
    now_mono fun _ e x hx h => by
      rw [Finset.mem_singleton] at hx; subst hx; rw [e] at h; rw [World.dead_iff.2 h] at ha₀; cases ha₀
  ihave #Ha₀ := hal₀ $$ Hw
  imod (match_ref_cellS (n := n) (w := w) (S := S) (Zs₀ := Zh ++ Zo) (Ds₀ := Dh ++ Do) (X := σ₁) (R := R₁)
      (s := A) (ρ_c := ρ_c) (hR₁.mono hL' hDo) (leHf_trans hle₁ hle) (hrun.mono hL hDh) (hz.mono hL hDh) h3 hβ
      (hst.mono hL hDh) hn hlv) $$ [HR HS HC Hlm]
    with ⟨HR, HS, %U', %ρo, %k, %Zs', %Ds', %ℓk, %vk, %bk, %vs, %⟨hA, hR', hrk, hc, -, -, hfin⟩, -, #Hl'⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha₀
    isplitl [HC]; iexact HC; iexact Hlm
  unfold RefOut
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  iexists v, ℓz, ℓ_y, Ly, U', k, ℓk, vk, bk, vs
  isplit
  · ipureintro; exact ⟨hr, h1, h2, hA, hR', hrk, hc⟩
  iintro %T₀' %hS
  obtain ⟨R'', hR'', hle''⟩ := hfin T₀' hS
  iapply (ownOR_ownO (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (Val := Val))
  unfold ownOR
  iexists σ₁
  isplitl []
  · iapply (satFR_of_res (GF := GF) (Loc := Loc) hR'' hle''); isplitl []; iexact Hw; iexact Hl'
  · iexact HO

/-- THE ROOT OF CASE 4 with no residual: the split at the real unfolding, (A) by `matchRef_rootAS`, (B) by
    `matchRef_rootBV`. -/
theorem matchRef_rootV [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {g : Option ℚ} {A : CAtom} {T₀ U : Share CAtom BCK Shape} {ℓ : Loc} {ss : List SStepG}
    {p : List NStep}
    (hG : GetAtG (.ptr b (.life (.read U) β (.none L₁))) T₀ ss) (hl : LiveP w T₀ ss) (hop : OpenP w T₀ ss)
    (hb : Leaf.isRef (K := BCK) b = true) (hβ : dead w β = false) (hKR : KeyAfterRef ss)
    (hn : U.NarrowPathL p) (hlv : U.LiveOn p w) (hU : T₀.hollow (dead w) = false) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      ownO g (.life .show A T₀) ℓ ⊢@{TP}
    upd (interp := interpI) (RefOut (Val := Val) n S g A β T₀ U ℓ ss b L₁ p) := by
  iintro ⟨HR, #Hw, HS, HO⟩
  imod (matchOwn_split (GF := GF) (g := g) (A := A) (ℓ := ℓ) hU) $$ [HO] with
    (⟨%s, %X, %R, %Zs, %Ds, %⟨-, hR, hle⟩, #Hl, Ha, HX⟩ | ⟨%σ₀, %R, %Zs, %Ds, %⟨-, hdn, hR, hle⟩, #Hl, HX⟩)
  · isplitl []; iexact Hw; iexact HO
  · iapply (matchRef_rootAS (Val := Val) (n := n) (S := S) (g := g) hR hle hG hl hb hβ hKR hn hlv)
    isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl [Ha]; iexact Ha
    isplitl []; iexact Hl; iexact HX
  · iapply (matchRef_rootBV (Val := Val) (n := n) (S := S) (g := g) hG hl hop hb hβ hKR hn hlv hR hle hdn)
    isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HX

/-- `matchRef_rootL` with no residual. -/
theorem matchRef_rootLV [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {n : Nat} {S : Mem.St GF}
    {g : Option ℚ} {A β : CAtom} {T₀ U : Share CAtom BCK Shape} {ℓ : Loc} {ss : List SStepG} {b : Shape}
    {L₁ : Layout Shape} {p : List NStep} {dl lv : CAtom → Prop}
    (hG : GetAtG (.ptr b (.life (.read U) β (.none L₁))) T₀ ss) (hPA : PathAts dl lv T₀ ss) (hβ : lv β)
    (hb : Leaf.isRef (K := BCK) b = true) (hKR : KeyAfterRef ss) (hn : U.NarrowPathL p)
    (hrd : ∀ e, U.ReadAtom p e → lv e) (hln : ∀ e, U.LoanAtom p e → dl e) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ DeadAll (GF := GF) (Loc := Loc) dl ∗
      OpenableAll (GF := GF) (Loc := Loc) lv ∗ liftI (Mem.state S) ∗ ownO g (.life .show A T₀) ℓ ⊢@{TP}
    upd (interp := interpI) (RefOut (Val := Val) n S g A β T₀ U ℓ ss b L₁ p) := by
  unfold DeadAll OpenableAll
  iintro ⟨HR, #Hd, #Hl, HS, HO⟩
  ihave ⟨%w, %⟨hdl, hlv⟩, #Hw⟩ := (facts_at_open (GF := GF) (Loc := Loc) (dl := dl) (lv := lv)) $$ [Hd Hl]
  · isplitl []; iexact Hd; iexact Hl
  have hl : LiveP w T₀ ss := hPA.liveP hdl (fun a h => (hlv a h).1)
  have hop : OpenP w T₀ ss := hPA.openP (fun a h => (hlv a h).2)
  have hU : T₀.hollow (dead w) = false := LiveP.hollow hl hG (by simp [Share.hollow, (hlv β hβ).1])
  have hlvn : U.LiveOn p w := by
    refine ⟨fun e he hm => ?_, fun e he => World.dead_iff.1 (hdl e (hln e he))⟩
    have := (hlv e (hrd e he)).1
    rw [World.dead_iff.2 hm] at this; cases this
  iapply (matchRef_rootV (Val := Val) (n := n) (S := S) (g := g) hG hl hop hb (hlv β hβ).1 hKR hn hlvn hU)
  isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; iexact HO

end WalkR

end BorrowCheck.BL.ResCore
