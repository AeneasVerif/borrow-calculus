module

public import BorrowCheck.BL.Sem.MatchRefLoc
public import BorrowCheck.BL.Sem.MatchRefPayPureLoc
public import BorrowCheck.BL.Sem.RunPayLoc

@[expose] public noncomputable section

/-! L4, located: case 4 with the pay pass. The root token is kept; level 1 of the look goes through `run_pay`, and
    OWN-SIDE (`own_side_revealS`) needs no (DEAD-SELF) hypothesis. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI interpI ReadsPLG)
open Worlds (dead dead_mono)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

/-- `match_ref_cell` on the paid run: no (DEAD-SELF) hypothesis. -/
theorem match_ref_cellS [RdrSwitch GF Loc Val K B interpI] {n : Nat} {w : World} {S : Mem.St GF}
    {Zs₀ : SLog Loc K B} {Ds₀ : List Atom}
    {X R T₀ U ρ ρ_c : Share CAtom K B} {s : CAtom} {ℓ ℓz ℓ_y : Loc} {ss : List SStepG} {b b' : B}
    {y : Nat} {ys : List Nat} {a₀ β : Slot} {L₀ L₁ : Layout B} {p : List NStep}
    (hsat : Res (finOf Zs₀) (· ∈ Ds₀) (X, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show s T₀)
    (hrun : LookDomS w (finOf Zs₀) (· ∈ Ds₀)
      (fun c => c = (.ptr b (.pin y (pinsR ys (.life (.read ρ) a₀ (.none L₀)))), ℓz)) (X, ℓ) T₀ ss)
    (hz : LookInv (finOf Zs₀) (· ∈ Ds₀) w (.ptr b (.pin y (pinsR ys (.life (.read ρ) a₀ (.none L₀)))), ℓz)
      (.ptr b' (.life (.read U) β (.none L₁))))
    (hy : LocGeom.addr ℓ_y = y) (hβ : dead w β = false) (hst : Res (finOf Zs₀) (· ∈ Ds₀) (ρ_c, ℓ_y) ρ)
    (hn : U.NarrowPathL p) (hlv : U.LiveOn p w) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ aliveD {a₀.atom} ∗
      CertAtR (interp := interpI) {a₀.atom} ℓ_y ρ_c ∗ evLog (GF := GF) Zs₀ Ds₀ ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      ∃ (U' ρo : Share CAtom K B) (k : Nat) (Zs' : SLog Loc K B) (Ds' : List Atom) (ℓk : Loc) (v : Val) (bk : B)
        (vs : List Val),
        ⌜U.NarrowAt p k U' ∧ RawI.Reach S ℓ_y p ℓk ∧ Mem.reads S ℓk v ∧ Mem.IsCon (GF := GF) (Loc := Loc) v bk k vs ∧
          (∀ t c, finOf Zs₀ t c → finOf Zs' t c) ∧ (∀ e ∈ Ds₀, e ∈ Ds') ∧
          ∀ T₀', SetAtG (.ptr b' (.life (.read U) β (.none L₁))) (.ptr b' (.life (.read U') β (.none L₁))) T₀ ss T₀' →
            ∃ R'', Res (finOf Zs') (· ∈ Ds') (X, ℓ) R'' ∧ w ⊩ R'' ≤ₕ .life .show s T₀'⌝ ∧
        (CertAtRN (interp := interpI) n {a₀.atom} ℓ_y ρo ∗ evLog (GF := GF) Zs' Ds')) := by
  obtain ⟨-, ha₀, hLI⟩ := cell_lookInvP hy hβ hz hst
  refine (reveal hn hlv hLI).trans (IslandsG.upd_mono ?_)
  iintro ⟨HRd, HS, %ρo, %Wo, %r₁, %U', %k, %Zs', %Ds', %ℓk, %v, %bk, %vs,
    %⟨hA, hR, hr, hc, h₁, he, hW, -, hE, hDs, hZ, hDD, hfun⟩, HC⟩
  iframe HRd HS
  iexists U', ρo, k, Zs', Ds', ℓk, v, bk, vs
  isplit
  · ipureintro
    refine ⟨hA, hR, hr, hc, hZ, hDD, fun T₀' hS => ?_⟩
    exact own_side_revealS (L := finOf Zs₀) (D := (· ∈ Ds₀)) hZ hDD hDs hfun hsat hle (hrun.mono hZ hDD) hy hS
      ha₀ hβ hst h₁ he hW hE hDs hA
  · iexact HC

local notation "T" => tProp GF (LCode Loc K B)

/-- `match_ref` with the pay pass: the root token is kept, level 1's run goes through `run_pay`, then
    `match_ref_cellS`. No (DEAD-SELF) hypothesis. -/
theorem match_refS [IslandsIdxW GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI]
    [IslandsIdxDead GF (LCode Loc K B) interpI] {n : Nat}
    {w : World} {S : Mem.St GF} {Zs : SLog Loc K B} {Ds : List Atom}
    {X R T₀ U : Share CAtom K B} {s A β : Slot} {ℓ : Loc} {ss : List SStepG} {b : B} {L₁ : Layout B}
    {p : List NStep} {pk : LCode Loc K B}
    (hsat : Res (finOf Zs) (· ∈ Ds) (X, ℓ) R) (hle : w ⊩ R ≤ₕ .life .show A T₀)
    (hG : GetAtG (.ptr b (.life (.read U) β (.none L₁))) T₀ ss) (hl : LiveP w T₀ ss)
    (hb : Leaf.isRef (K := K) b = true) (hβ : dead w β = false) (hk : KeyRP (X, ℓ) ss)
    (hn : U.NarrowPathL p) (hlv : U.LiveOn p w) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗ alive s.atom ∗
      IslandsI.Key (GF := GF) s KMode.show ((X, ℓ) : LCode Loc K B) pk ∗ evLog (GF := GF) Zs Ds ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      IslandsI.Key (GF := GF) s KMode.show ((X, ℓ) : LCode Loc K B) pk ∗
      ∃ (Zs' : SLog Loc K B) (Ds' : List Atom) (v : Val) (ℓz ℓ_y : Loc) (Ly : Layout B) (U' : Share CAtom K B)
        (k : Nat) (ℓk : Loc) (vk : Val) (bk : B) (vs : List Val),
        ⌜ReadsPLG S ℓ T₀ ss v ∧ Mem.reads S ℓz v ∧ Mem.IsPtr (GF := GF) v b ℓ_y Ly ∧
          U.NarrowAt p k U' ∧ RawI.Reach S ℓ_y p ℓk ∧ Mem.reads S ℓk vk ∧ Mem.IsCon (GF := GF) (Loc := Loc) vk bk k vs ∧
          (∀ t c, finOf Zs t c → finOf Zs' t c) ∧ (∀ e ∈ Ds, e ∈ Ds') ∧
          ∀ T₀', SetAtG (.ptr b (.life (.read U) β (.none L₁))) (.ptr b (.life (.read U') β (.none L₁))) T₀ ss T₀' →
            ∃ R'', Res (finOf Zs') (· ∈ Ds') (X, ℓ) R'' ∧ w ⊩ R'' ≤ₕ .life .show A T₀'⌝ ∧
        evLog (GF := GF) Zs' Ds') := by
  have hEk : EndOk w (.ptr b (.life (.read U) β (.none L₁))) := .inr ⟨b, U, β, L₁, hb, hβ, rfl⟩
  have hI : LookInv (finOf Zs) (· ∈ Ds) w (X, ℓ) T₀ := ⟨R, hsat, leR_show_iff.1 (leHf_leR hle)⟩
  have hal : alive s.atom ⊢@{T} aliveD {s.atom} := now_mono fun _ h e he => by
    rw [Finset.mem_singleton] at he; subst he; exact h
  have hcov : (emp : T) ⊢ coversF (GF := GF) {s.atom} (insert s.atom ∅) :=
    coversF_intro (GF := GF) (C := LCode Loc K B) (by simp)
  iintro ⟨HR, #Hw, HS, #Ha, HK, #Hl⟩
  have r0 := IslandsIdxW.fz_rootK (GF := GF) (interp := interpI) (n := n) (K := .rdI n) (s := s)
    (c := ((X, ℓ) : LCode Loc K B)) (p := pk) rfl
  simp only [Cap.tok] at r0
  imod r0 $$ [HR HK] with ⟨HR, HK, %f, #Hr⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HK
  ihave #Hc := (cert_root (interp := interpI) (tol := false) (n := n) (s := s) (X := X) (ℓ := ℓ) (f := f)) $$ Hr
  ihave #HaD := hal $$ Ha
  ihave #Hcv := hcov $$ []
  · iempintro
  ihave Hg := (look_goR (n := n) (w := w) (S := S) (ss.length + 1) ss (Nat.lt_succ_self _) (finOf Zs) (· ∈ Ds) X ℓ
    T₀ _ {s.atom} Zs Ds hG hl hEk hk hI (fun _ _ h => h) (fun _ h => h)) $$ [HR HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact HaD
    isplitl []; iexact Hc; iexact Hl
  imod Hg with ⟨HR, HS, %Zs', %Ds', %v, %ce, %u', %⟨hd, hrd, hZ, hDD⟩, #Hl', #Ha', #Hce⟩
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc K B)) $$ Hl' with #Hf'
  ihave %hfun' := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) fun _ h => h) $$ Hf'
  ihave %hD' := (hD_of (GF := GF) (w := w) (Zs := Zs') (Ds := Ds')) $$ [Hw Hl']
  · isplitl []; iexact Hw; iexact Hl'
  have hE : ∀ c : Share CAtom K B × Loc, c = ce ∧ LookEndV (GF := GF) S v c → c.1.isNone = false := by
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
  have hrunE : LookDom w (finOf Zs') (· ∈ Ds') (fun c => c = (.ptr b (.pin y Y), ℓz)) (X, ℓ) T₀ ss :=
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
  ihave #Hl2 := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hlp Hl₁]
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
  have hal₀ : now (· = w) ⊢@{T} aliveD {a₀.atom} :=
    now_mono fun _ e x hx h => by
      rw [Finset.mem_singleton] at hx; subst hx; rw [e] at h; rw [World.dead_iff.2 h] at ha₀; cases ha₀
  ihave #Ha₀ := hal₀ $$ Hw
  ihave Hc := (match_ref_cellS (n := n) (w := w) (S := S) (Zs₀ := Zp ++ Zs₁) (Ds₀ := Dp ++ Ds₁)
    (hsat.mono (fun t c h => hZ2 t c (hZ t c h)) (fun e h => hD2 e (hDD e h))) hle
    (hpay.mono (fun t c h => by rw [finOf_app]; exact .inl h) (fun e h => List.mem_append_left _ h))
    (hz.mono hZ2 hD2) h3 hβ hst hn hlv) $$ [HR HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Ha₀
    isplitl []; iexact Hc₀; iexact Hl2
  imod Hc with ⟨HR, HS, %U', %ρo, %k, %Zs'', %Ds'', %ℓk, %vk, %bk, %vs, %⟨hA, hR, hr, hc, hZ3, hD3, hfin⟩, -, #Hl''⟩
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS; isplitl [HK]; iexact HK
  iexists Zs'', Ds'', v, ℓz, ℓ', L', U', k, ℓk, vk, bk, vs
  isplit
  · ipureintro
    exact ⟨hrd, h1, h2, hA, hR, hr, hc, fun t c h => hZ3 t c (hZ2 t c (hZ t c h)),
      fun e h => hD3 e (hD2 e (hDD e h)), hfin⟩
  · iexact Hl''

end BorrowCheck.BL.ResCore
