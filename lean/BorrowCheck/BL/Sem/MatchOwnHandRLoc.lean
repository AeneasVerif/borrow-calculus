module

public import BorrowCheck.BL.Sem.MatchOwnWalkGLoc
public import BorrowCheck.BL.Sem.MatchOwnDnfLoc
public import BorrowCheck.BL.Sem.MatchOwnRootLoc

@[expose] public noncomputable section

/-! L4, located: case 3's walk in hand on the resource, at the real unfolding. The code in hand is deeply normal and
    carries an unfolding `R` through a held log, read-below the bound (`WalkG`); its head is classified through the
    unfolding (`LookInv.shape_*`); an opened content is normalised with its own `SatF` (`walkG_edit`). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section KeyRP

variable {Loc K B : Type} [Leaf K B]

theorem KeyRP.tail {c c' : Share CAtom K B × Loc} {s : SStepG} {ss : List SStepG} (h : KeyRP c (s :: ss))
    (hs : s ≠ .ref) : KeyRP c' ss := by
  intro l r e
  rcases h (s :: l) r (by rw [e]; rfl) with h | ⟨h, -⟩
  · cases l with
    | nil => exact absurd (by simpa using h) hs
    | cons x l => exact .inl (by simpa [List.getLast?_cons_cons] using h)
  · cases h

theorem KeyRP.ref {c c' : Share CAtom K B × Loc} {ss : List SStepG} (h : KeyRP c (.ref :: ss))
    (hr : c'.1.RefPointee = true) : KeyRP c' ss := by
  intro l r e
  cases l with
  | nil => exact .inr ⟨rfl, hr⟩
  | cons x l =>
    rcases h (.ref :: x :: l) r (by rw [e]; rfl) with h | ⟨h, -⟩
    · exact .inl (by simpa [List.getLast?_cons_cons] using h)
    · cases h

theorem KeyRP.key {c : Share CAtom K B × Loc} {ss : List SStepG} (h : KeyRP c (.key :: ss)) :
    c.1.RefPointee = true := by
  rcases h [] ss rfl with h | ⟨-, h⟩
  · cases h
  · exact h

theorem KeyRP.pin {y : Nat} {σ : Share CAtom K B} {ℓ : Loc} {ss : List SStepG} (h : KeyRP (.pin y σ, ℓ) ss) :
    KeyRP (σ, ℓ) ss := h

theorem KeyRP.lend {s : CAtom} {X : Share CAtom K B} {ℓ ℓ' : Loc} {ss : List SStepG}
    (h : KeyRP (.life .show s X, ℓ) ss) : KeyRP (X, ℓ') ss := by
  intro l r e
  rcases h l r e with h | ⟨-, h⟩
  · exact .inl h
  · simp [Share.RefPointee] at h

theorem KeyRP.of_keyAfterRef {c : Share CAtom K B × Loc} {ss : List SStepG} (h : KeyAfterRef ss) : KeyRP c ss :=
  fun l r e => .inl (h l r e)

end KeyRP

section HandR

open BorrowCheck.BC FromBC

variable [Adts]
variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF]
  [IslandsTokBind GF (LCode Loc BCK Shape)] [LeafI GF BCK]
  [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [IslandsEx GF (LCode Loc BCK Shape) interpI]
  [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

/-- The switch at a live lender met in hand, paid, through the held log. -/
theorem lend_lookL [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {n : Nat} {w : World} {S : Mem.St GF}
    {old : Share CAtom BCK Shape} {b₀ : Shape} {alts₀ : List (Nat × List (Share CAtom BCK Shape))}
    (ho : old.hdR (dead w) = .variant b₀ alts₀) (hh : old.hollow (dead w) = false)
    {s : CAtom} {X U : Share CAtom BCK Shape} {ss : List SStepG} {ℓ : Loc} {pk : LCode Loc BCK Shape}
    {Zs : SLog Loc BCK Shape} {Ds : List Atom}
    (hs : dead w s = false) (hk : KeyRP (X, ℓ) ss) (hG : GetAtG old U ss) (hl : LiveP w U ss)
    (hI : LookInv (finOf Zs) (· ∈ Ds) w (X, ℓ) U) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ liftI (Mem.state S) ∗
      evLog (GF := GF) Zs Ds ∗ IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ liftI (Mem.state S) ∗
      IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc BCK Shape) pk ∗
      HandOutS (Val := Val) w S (.life .show s X, ℓ) U ss old) := by
  have hEk : EndOk w old := .inl ⟨⟨b₀, alts₀, ho⟩, hh⟩
  have hcov : (emp : TP) ⊢ coversF (GF := GF) {s.atom} (insert s.atom ∅) :=
    coversF_intro (GF := GF) (C := LCode Loc BCK Shape) (by simp)
  iintro ⟨HR, #Hw, HS, #Hl, HK⟩
  ihave #Ha := (alive_at (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (a := s.atom) (w := w)
    (fun h => by have := World.dead_iff.2 h; rw [hs] at this; cases this)) $$ Hw
  have r0 := IslandsIdxW.fz_rootK (GF := GF) (interp := interpI) (n := n) (K := .rdI n) (s := s)
    (c := ((X, ℓ) : LCode Loc BCK Shape)) (p := pk) rfl
  simp only [Cap.tok] at r0
  imod r0 $$ [HR HK] with ⟨HR, HK, %f, #Hr⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HK
  ihave #Hc := (cert_root (interp := interpI) (tol := false) (n := n) (s := s) (X := X) (ℓ := ℓ) (f := f)) $$ Hr
  ihave #Hu := (alive_aliveDR (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (a := s.atom)) $$ Ha
  ihave #Hcv := hcov $$ []
  · iempintro
  ihave Hg := (look_goR (n := n) (w := w) (S := S) (ss.length + 1) ss (Nat.lt_succ_self _)
    (finOf Zs) (· ∈ Ds) X ℓ U _ {s.atom} Zs Ds hG hl hEk hk hI
    (fun _ _ h => h) (fun _ h => h)) $$ [HR HS]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hu
    isplitl []; iexact Hc; iexact Hl
  imod Hg with ⟨HR, HS, %Zs', %Ds', %v, %ce, %u', %⟨hrun, hrd, hZ1, hD1⟩, #Hl', -, -⟩
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc BCK Shape)) $$ Hl' with #Hf
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF) fun _ h => h) $$ Hf
  ihave %hD := (hD_of (GF := GF) (w := w) (Zs := Zs') (Ds := Ds')) $$ [Hw Hl']
  · isplitl []; iexact Hw; iexact Hl'
  have hE : ∀ c : Share CAtom BCK Shape × Loc, c = ce ∧ LookEndV (GF := GF) S v c → c.1.isNone = false := by
    rintro c ⟨-, ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩⟩ <;> rw [e] <;> rfl
  obtain ⟨R', z, ℓz, -, -, hz, rfl, he⟩ := hrun.look (fun a h => hD a h) hfun hE hG hEk.hollow (hI.mono hZ1 hD1)
  obtain ⟨b', m, σs, -, -, rfl, -, -, -⟩ := LookInv.end_cell ho hz he.endS
  obtain ⟨vs, hc⟩ : ∃ vs, Mem.IsCon (GF := GF) (Loc := Loc) v b' m vs := by
    rcases he with ⟨b'', m', σs', vs, e, -, hc, -⟩ | ⟨_, _, _, _, _, e, -⟩
    · simp only [Share.variant.injEq, List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, ⟨rfl, rfl⟩, -⟩ := e
      exact ⟨vs, hc⟩
    · cases e
  have hrunE : LookDom w (finOf Zs') (· ∈ Ds') (fun c => ∃ b xs, c.1 = .con b m xs) (X, ℓ) U ss :=
    LookDom.monoE (fun c h => ⟨b', σs, by rw [h.1]⟩) hrun
  have hp := run_pay (GF := GF) (Val := Val) (n := n) (w := w) (s := s) (X := X) (ℓ := ℓ) (f := f) hrunE
    (d₀ := ∅) (u := {s.atom}) .here
  unfold PayOut at hp
  imod hp $$ [HR Hw Hu Hcv Hr Hl'] with ⟨HR, %Zs'', %Ds'', %⟨-, -, hpay⟩, #Hl''⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Hu; isplitl []; iexact Hcv
    isplitl []; iexact Hr; iexact Hl'
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS; isplitl [HK]; iexact HK
  unfold HandOutS
  iexists Zs'', Ds'', b', m, v, vs
  isplit
  · ipureintro; exact ⟨.lend hpay, hrd, hc, hz.tagAt⟩
  · iexact Hl''

variable {n : Nat} {w : World} {S : Mem.St GF} {Zs : SLog Loc BCK Shape} {Ds : List Atom}

/-- The cell at the end of the path. -/
theorem walkG_cellR {old R : Share CAtom BCK Shape} {b : Shape} {k : Nat} {σs : List (Share CAtom BCK Shape)}
    {ℓ : Loc} (hR : Res (finOf Zs) (· ∈ Ds) (.variant b [(k, σs)], ℓ) R) (hle : w ⊩ R ≤ʳ old) :
    WalkG (Val := Val) n w S Zs Ds R (.variant b [(k, σs)], ℓ) (fun c => HandOutS (Val := Val) w S c old [] old) := by
  refine walkG_of_B hR ⟨?_, fun e₀ hH => by cases hH⟩
  iintro ⟨HR, #Hw, HS, -, HX⟩
  ihave ⟨Hn, HQ⟩ := (rawI_con_expose (GF := GF) (b := b) (σs := σs) (n := k) (ℓ := ℓ)) $$ HX
  ihave ⟨%hφ, HS, Hn⟩ := (obs_keep (K := BCK) (B := Shape) (obs_cnode (GF := GF) (Loc := Loc) (K := BCK)
    (B := Shape) (S := S) (ℓ := ℓ) (b := b) (n := k) (m := σs.length))) $$ [HS Hn]
  · isplitl [HS]; iexact HS; iexact Hn
  obtain ⟨v, vs, -, hc, hr⟩ := hφ
  imodintro
  isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
  isplitl [HQ Hn]; iapply HQ; iexact Hn
  unfold HandOutS
  iexists [], [], b, k, v, vs
  isplit
  · ipureintro
    exact ⟨.stop ⟨b, σs, rfl⟩, .nil hr, hc,
      LookInv.tagAt (⟨R, hR, hle⟩ : LookInv (finOf Zs) (· ∈ Ds) w (.variant b [(k, σs)], ℓ) old)⟩
  · iapply (evLog_nil (GF := GF) (C := LCode Loc BCK Shape)); iempintro

/-- A live lender in hand: the switch, paid. -/
theorem walkG_lendR [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {old : Share CAtom BCK Shape} {b₀ : Shape} {alts₀ : List (Nat × List (Share CAtom BCK Shape))}
    (ho : old.hdR (dead w) = .variant b₀ alts₀) (hh : old.hollow (dead w) = false)
    {s : CAtom} {X U R : Share CAtom BCK Shape} {ss : List SStepG} {ℓ : Loc}
    (hs : dead w s = false) (hk : KeyRP (X, ℓ) ss) (hG : GetAtG old U ss) (hl : LiveP w U ss)
    (hR : Res (finOf Zs) (· ∈ Ds) (.life .show s X, ℓ) R) (hle : w ⊩ R ≤ʳ U) :
    WalkG (Val := Val) n w S Zs Ds R (.life .show s X, ℓ) (fun c => HandOutS (Val := Val) w S c U ss old) := by
  have hI : LookInv (finOf Zs) (· ∈ Ds) w (X, ℓ) U := LookInv.lend ⟨R, hR, hle⟩
  refine walkG_of_B hR ⟨?_, fun e₀ hH => ?_⟩
  · have hsk := rawO_showKey (GF := GF) (Loc := Loc) (Val := Val) (g := none) (a := s) (R := X) (ℓ := ℓ)
    rw [rawO_none] at hsk
    dsimp only
    iintro ⟨HR, #Hw, HS, #Hl, HO⟩
    ihave ⟨%pk, HK, HB⟩ := hsk $$ HO
    imod (lend_lookL (Val := Val) (n := n) (S := S) ho hh hs hk hG hl hI) $$ [HR HS HK] with ⟨HR, HS, HK, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HK
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    isplitl [HB HK]; iapply HB; iexact HK
    iexact HO
  · dsimp only
    iintro ⟨HR, #Hw, HS, #Hl, HE⟩
    ihave ⟨%pk, HK, HB⟩ := (rawI_showKeyE (Val := Val) (e := e₀) (s := s) (X := X) (ℓ := ℓ)) $$ HE
    imod (lend_lookL (Val := Val) (n := n) (S := S) ho hh hs hk hG hl hI) $$ [HR HS HK] with ⟨HR, HS, HK, HO⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl [HS]; iexact HS; isplitl []; iexact Hl; iexact HK
    imodintro
    isplitl [HR]; iexact HR; isplitl [HS]; iexact HS
    isplitl [HB HK]; iapply HB; iexact HK
    iexact HO

/-- Pins and live lenders in hand are walked through, a dead key over `none` is excluded by the bound; the rest
    is asked of realised codes with neither on top. -/
theorem walkG_stripR [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    {old : Share CAtom BCK Shape} {b₀ : Shape} {alts₀ : List (Nat × List (Share CAtom BCK Shape))}
    (ho : old.hdR (dead w) = .variant b₀ alts₀) (hh : old.hollow (dead w) = false)
    {U : Share CAtom BCK Shape} {ss : List SStepG} (hG : GetAtG old U ss) (hl : LiveP w U ss)
    (H : ∀ (σ : Share CAtom BCK Shape) (ℓ : Loc) (R : Share CAtom BCK Shape), NodeOk w σ → ¬ Transp w σ →
      Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R → w ⊩ R ≤ʳ U → σ.dnf (dead w) = true → KeyRP (σ, ℓ) ss →
      WalkG (Val := Val) n w S Zs Ds R (σ, ℓ) (fun c => HandOutS (Val := Val) w S c U ss old)) :
    ∀ (σ : Share CAtom BCK Shape) (ℓ : Loc) (R : Share CAtom BCK Shape), Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R →
      w ⊩ R ≤ʳ U → σ.dnf (dead w) = true → KeyRP (σ, ℓ) ss →
      WalkG (Val := Val) n w S Zs Ds R (σ, ℓ) (fun c => HandOutS (Val := Val) w S c U ss old) := by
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
      (dnf_pin hdn) hK.pin) fun σ₁ => handOutS_map (Val := Val) (c := (σ₁, ℓ)) (c' := (.pin y σ₁, ℓ))
        fun _ _ _ _ hR hr => ⟨.pin hR, hr⟩
  | .life .show s X, _, _, _, hR, hle, hdn, hK =>
    exact walkG_lendR ho hh (dnf_lend hdn) hK.lend hG hl hR hle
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

/-- THE WALK IN HAND ON THE RESOURCE AT THE REAL UNFOLDING: the code in hand is deeply normal and some unfolding of
    it through the held log is read-below the bound; no flat order. -/
theorem hand_walkR [RdrSwitch GF Loc Val BCK Shape interpI] [IslandsIdxDead GF (LCode Loc BCK Shape) interpI]
    [IslandsOpenTriv GF (LCode Loc BCK Shape) interpI]
    {old : Share CAtom BCK Shape} {b₀ : Shape} {alts₀ : List (Nat × List (Share CAtom BCK Shape))}
    (ho : old.hdR (dead w) = .variant b₀ alts₀) (hh : old.hollow (dead w) = false) :
    ∀ (ss : List SStepG) (σ : Share CAtom BCK Shape) (ℓ : Loc) (U : Share CAtom BCK Shape)
      (Zs : SLog Loc BCK Shape) (Ds : List Atom) (R : Share CAtom BCK Shape),
      GetAtG old U ss → LiveP w U ss → OpenP w U ss → (∀ a ∈ Ds, a ∈ w.dead) → Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R →
      w ⊩ R ≤ʳ U → σ.dnf (dead w) = true → KeyRP (σ, ℓ) ss →
      WalkG (Val := Val) n w S Zs Ds R (σ, ℓ) (fun c => HandOutS (Val := Val) w S c U ss old) := by
  intro ss
  induction ss with
  | nil =>
    intro σ ℓ U Zs Ds R hG hl _ hD hR hle hdn hK
    refine walkG_stripR ho hh hG hl (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR hle hdn hK
    cases hG
    obtain ⟨b, alts, rfl⟩ := LookInv.shape_cell (fun a h => hD a h) hok hT ⟨R, hR, hle⟩ ho
    obtain ⟨k, σs, rfl⟩ := hok
    exact walkG_cellR hR hle
  | cons s ss ih =>
    intro σ ℓ U Zs Ds R hG hl hop hD hR hle hdn hK
    cases s with
    | loan =>
      cases hG with | loan hG' =>
      cases hl with | loan hm hl' =>
      cases hop with | loan hop' =>
      have hd : dead w _ = true := World.dead_iff.2 hm
      exact walkG_mapO (ih σ ℓ _ Zs Ds R hG' hl' hop' hD hR ((leR_dead_right_iff hd).1 hle) hdn
        (hK.tail (by intro h; cases h))) fun σ₁ => handOutS_map (Val := Val) (c := (σ₁, ℓ)) (c' := (σ₁, ℓ))
          fun _ _ _ _ hR hr => ⟨.loan hd hR, .loan hr⟩
    | shr =>
      cases hG with | shr hG' =>
      cases hl with | shr hl' =>
      cases hop with | shr hop' =>
      exact walkG_mapO (ih σ ℓ _ Zs Ds R hG' hl' hop' hD hR (leR_show_iff.1 hle) hdn (hK.tail (by intro h; cases h)))
        fun σ₁ => handOutS_map (Val := Val) (c := (σ₁, ℓ)) (c' := (σ₁, ℓ)) fun _ _ _ _ hR hr => ⟨.shr hR, .shr hr⟩
    | tup i =>
      cases hG with | @tup Us _ u _ hu hG' =>
      cases hl with | tup hu' hl' =>
      cases hop with | tup hu'' hop' =>
      rw [hu] at hu'; cases hu'
      rw [hu] at hu''; cases hu''
      refine walkG_stripR ho hh (.tup hu hG') (.tup hu hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR hle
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
        fun vs hvs hrd σ₁ => handOutS_map (Val := Val) (c := (σ₁, LocGeom.field ℓ i))
          (c' := (.tuple (σs.set i σ₁), ℓ))
          fun _ _ _ _ hR hr => ⟨.tup (by simpa using hi) hu (by simpa using hR), .tup hrd (hvs ▸ hi) hu hr⟩
    | con k j =>
      cases hG with | @con b _ us _ u _ hu hG' =>
      cases hl with | con hu' hl' =>
      cases hop with | con hu'' hop' =>
      rw [hu] at hu'; cases hu'
      rw [hu] at hu''; cases hu''
      refine walkG_stripR ho hh (.con hu hG') (.con hu hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR hle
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
        fun v vs hvs hc hrd σ₁ => handOutS_map (Val := Val) (c := (σ₁, LocGeom.cfield ℓ k j))
          (c' := (.variant b [(k, σs.set j σ₁)], ℓ))
          fun _ _ _ _ hR hr => ⟨.con (by simpa using hj) hu (by simpa using hR), .con hrd hc (hvs ▸ hj) hu hr⟩
    | box =>
      cases hG with | @box b u _ hb hpn hG' =>
      cases hl with | box hl' =>
      cases hop with | box hop' =>
      have hτ := LiveP.hollow hl' hG' hh
      have hh' : (Share.ptr b u : Share CAtom BCK Shape).hollow (dead w) = false := by simp [Share.hollow, hb]
      refine walkG_stripR ho hh (.box hb hpn hG') (.box hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR
        hle hdn hK
      rcases LookInv.shape_ptr (fun a h => hD a h) hok hh' ⟨R, hR, hle⟩ with h | ⟨y, X, rfl⟩
      · exact absurd h hT
      obtain ⟨ρ, rfl, hρ⟩ : ∃ ρ, R = .ptr b (.pin y ρ) ∧ ∀ ℓ', LocGeom.addr ℓ' = y → Res (finOf Zs) (· ∈ Ds) (X, ℓ') ρ := by
        rcases ResF.inv_ptr hR with rfl | ⟨y', X', ℓ₀, ρ, e, hy₀, rfl, hρ⟩
        · exact ⟨X, rfl, fun _ _ => .keep⟩
        · simp only [Share.pin.injEq] at e; obtain ⟨rfl, rfl⟩ := e
          exact ⟨ρ, rfl, fun ℓ' hy => by rw [LocGeom.addr_inj (hy.trans hy₀.symm)]; exact hρ⟩
      have hρu := (leR_ptr_live hτ hle).2
      exact walkG_ptr hρ (fun ℓ' hy _ => ih X ℓ' u Zs Ds ρ hG' hl' hop' hD (hρ ℓ' hy) hρu (dnf_pin (dnf_ptr hdn))
          (hK.tail (by intro h; cases h)))
        fun ℓ' hy v₀ hrd hp hf σ₁ => handOutS_map (Val := Val) (c := (σ₁, ℓ')) (c' := (.ptr b (.pin y σ₁), ℓ))
          fun _ _ _ _ hR hr => ⟨.box hb hy hR, .box hrd hp hf hr⟩
    | ref =>
      cases hG with | @ref b u _ hb hpn hG' =>
      cases hl with | ref hl' =>
      cases hop with | ref hop' =>
      have hτ := LiveP.hollow hl' hG' hh
      have hh' : (Share.ptr b u : Share CAtom BCK Shape).hollow (dead w) = false := by simp [Share.hollow, hτ]
      refine walkG_stripR ho hh (.ref hb hpn hG') (.ref hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR
        hle hdn hK
      rcases LookInv.shape_ptr (fun a h => hD a h) hok hh' ⟨R, hR, hle⟩ with h | ⟨y, X, rfl⟩
      · exact absurd h hT
      obtain ⟨ρ, rfl, hρ⟩ : ∃ ρ, R = .ptr b (.pin y ρ) ∧ ∀ ℓ', LocGeom.addr ℓ' = y → Res (finOf Zs) (· ∈ Ds) (X, ℓ') ρ := by
        rcases ResF.inv_ptr hR with rfl | ⟨y', X', ℓ₀, ρ, e, hy₀, rfl, hρ⟩
        · exact ⟨X, rfl, fun _ _ => .keep⟩
        · simp only [Share.pin.injEq] at e; obtain ⟨rfl, rfl⟩ := e
          exact ⟨ρ, rfl, fun ℓ' hy => by rw [LocGeom.addr_inj (hy.trans hy₀.symm)]; exact hρ⟩
      have hρu := (leR_ptr_live hτ hle).2
      exact walkG_ptr hρ (fun ℓ' hy hr => ih X ℓ' u Zs Ds ρ hG' hl' hop' hD (hρ ℓ' hy) hρu (dnf_pin (dnf_ptr hdn))
          (hK.ref (hr hb)))
        fun ℓ' hy v₀ hrd hp hf σ₁ => handOutS_map (Val := Val) (c := (σ₁, ℓ')) (c' := (.ptr b (.pin y σ₁), ℓ))
          fun _ _ _ _ hR hr => ⟨.ref hb hy hR, .ref hrd hp hf hr⟩
    | key =>
      cases hG with | @key a' C_U P_U L _ hG' =>
      cases hl with | key ha' hl' =>
      cases hop with | key ha'h hop' =>
      have hda' : dead w a' = false := Bool.eq_false_iff.2 fun h => ha' (World.dead_iff.1 h)
      refine walkG_stripR ho hh (.key hG') (.key ha' hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR hle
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
          fun C₁ => handOutS_map (Val := Val) (c := (C₁, ℓ)) (c' := (.life (.edit C₁ P) e (.none L₀), ℓ))
            fun _ _ _ _ hR hr => ⟨.key he hda' hR, .key hr⟩
      | _ => simp [Share.RefPointee] at hr
    | own =>
      cases hG with | @own a' m' C_U P_U F _ hG' =>
      cases hl with | own ha' hl' =>
      cases hop with | own ha'h hop' =>
      have hda' : dead w a' = false := Bool.eq_false_iff.2 fun h => ha' (World.dead_iff.1 h)
      refine walkG_stripR ho hh (.own hG') (.own ha' hl') (fun σ ℓ R hok hT hR hle hdn hK => ?_) σ ℓ R hR hle
        hdn hK
      rcases LookInv.shape_edit (fun a h => hD a h) hok hda' ⟨R, hR, hle⟩ with h | ⟨C, P, e, κ, rfl, he, hκ⟩
      · exact absurd h hT
      obtain ⟨R_C, rfl, hRC⟩ := res_edit_live hD he hR
      obtain ⟨hCU, hdom⟩ := edit_leR_content he hκ hda' hle
      have heh : e.atom ∉ w.hid := not_hid_of_dead_imp ha' ha'h hdom
      exact walkG_edit he heh hRC (fun C₀ R₀ Zs₀ Ds₀ hD₀ hR₀ h₀ hd₀ => ih C₀ ℓ C_U Zs₀ Ds₀ R₀ hG' hl' hop' hD₀ hR₀
          (leR_trans (leHf_leR h₀) hCU) hd₀ (hK.tail (by intro h; cases h)))
        fun C₁ => handOutS_map (Val := Val) (c := (C₁, ℓ)) (c' := (.life (.edit C₁ P) e κ, ℓ))
          fun _ _ _ _ hR hr => ⟨.own he hda' hκ hR, .own hr⟩

end HandR

end BorrowCheck.BL.ResCore
