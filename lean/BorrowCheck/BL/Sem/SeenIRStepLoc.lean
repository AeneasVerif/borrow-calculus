module

public import BorrowCheck.BL.Sem.RevealLoc
public import BorrowCheck.BL.Sem.SeenIRLoc

@[expose] public noncomputable section

/-! L4, located: B9's SHR-STEP at a tuple / constructor node (`readnode-r10.md` §3.6, steps 1, 2, 4): the look's head
    cases on the tolerant certificate until the witness faces the bound's head, then *part₀* at the field and
    `cert_res`; the twins of `shrI_field`, `shrI_cfield` (`SeenI:127`, `:139`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI interpI)
open Islands2 (Codes)
open Worlds (dead dead_mono)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

section Head

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

variable {n : Nat} {w : World}

/-- The head run's statement: from the tolerant certificate of `c` and LOOK-INV against `U`, a realised node `z` at
    `c.2` that the look does not pass, with its certificate and LOOK-INV; `L₀` is a base log the log contains. -/
def HeadGoal (L₀ : Slot → (Share CAtom K B × Loc) → Prop) (n : Nat) (w : World) (c : Share CAtom K B × Loc)
    (U : Share CAtom K B) : Prop :=
  ∀ (u : Finset Atom) (Zs : SLog Loc K B) (Ds : List Atom), LookInv (finOf Zs) (· ∈ Ds) w c U →
    (∀ t c', L₀ t c' → finOf Zs t c') →
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ aliveD u ∗
      CertAtRN (interp := interpI) n u c.2 c.1 ∗ evLog (GF := GF) Zs Ds ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      ∃ (Zs' : SLog Loc K B) (Ds' : List Atom) (z : Share CAtom K B),
        ⌜¬ Transp w z ∧ NodeOk w z ∧ LookInv (finOf Zs') (· ∈ Ds') w (z, c.2) U⌝ ∧
        (evLog (GF := GF) Zs' Ds' ∗ CertAtRN (interp := interpI) n u c.2 z))

/-- The head run's dead claim: (NAV) at the claim, its final code joins the log, `cert_res` moves the certificate. -/
theorem head_claim [RdrSwitch GF Loc Val K B interpI] {L₀ : Slot → (Share CAtom K B × Loc) → Prop}
    {t : Slot} {P U : Share CAtom K B} {ℓ : Loc} (ht : dead w t = true)
    (hnone : ∀ (L₀ : Layout B) (ℓ₀ : Loc) (Lx : Slot → (Share CAtom K B × Loc) → Prop) (Dx : Atom → Prop),
      ¬ LookInv Lx Dx w (.none L₀, ℓ₀) U)
    (ih : ∀ c', (∀ c₀, L₀ t c₀ → c₀ = c') → c'.2 = ℓ → HeadGoal (GF := GF) (Val := Val) L₀ n w c' U) :
    HeadGoal (GF := GF) (Val := Val) L₀ n w (.life .none t P, ℓ) U := by
  intro u Zs Ds hI hZ0
  have hd : t.atom ∈ w.dead := World.dead_iff.1 ht
  have hdt : now (· = w) ⊢@{T} dead t.atom := now_mono fun _ e => e ▸ hd
  iintro ⟨HR, #Hw, #Ha, #Hc, #Hl⟩
  ihave #Hd := hdt $$ Hw
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := .life .none t P)) $$ Hc
  imod (nav_claim_dead (GF := GF) (n := n) (u := u) (ℓ := ℓ) (t := t) (P := P)) $$ [HR Ha Hd HcT]
    with ⟨HR, %c_t, %f_t, %hloc, #HF, HSat⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; isplitl []; iexact Hd; iexact HcT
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
  ihave #H2 := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [Hl Hl₂]
  · isplitl []; iexact Hl; iexact Hl₂
  ihave #Hl₁ := (evLog_app (GF := GF) (C := LCode Loc K B)) $$ [H2 H1]
  · isplitl []; iexact H2; iexact H1
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc K B)) $$ Hl₁ with #Hf
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) fun _ h => h) $$ Hf
  have hZ : ∀ t' c', finOf Zs t' c' → finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)]) t' c' :=
    fun _ _ ⟨f, h⟩ => ⟨f, by simp [h]⟩
  have hZ₂ : ∀ t' c', finOf Zs₂ t' c' → finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)]) t' c' :=
    fun _ _ ⟨f, h⟩ => ⟨f, by simp [h]⟩
  have hc : finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)]) t c_t := ⟨f_t, by simp⟩
  have hDD : ∀ a ∈ Ds, a ∈ Ds ++ Ds₂ ++ [t.atom] := fun _ h => by simp [h]
  have hDD₂ : ∀ a ∈ Ds₂, a ∈ Ds ++ Ds₂ ++ [t.atom] := fun _ h => by simp [h]
  have hsat : SatH (finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)])) (· ∈ Ds ++ Ds₂ ++ [t.atom]) w c_t P :=
    ⟨R.1, hRu.mono hZ₂ hDD₂, hw.2⟩
  have hI' : LookInv (finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)])) (· ∈ Ds ++ Ds₂ ++ [t.atom]) w c_t U :=
    LookInv.claim hfun ht hc hsat.lookInv (hI.mono hZ hDD)
  have hN : c_t.1.isNone = false := by
    cases e : c_t.1 with
    | none L₀ =>
      obtain ⟨c₁, c₂⟩ := c_t
      simp only at e; subst e
      exact absurd hI' (hnone _ _ _ _)
    | _ => rfl
  have hL : c_t.1.layout = P.layout := (ResF.layout hRu).trans (layout_eq_of_leHf hw.2)
  have hRes : Res (finOf (Zs ++ Zs₂ ++ [(t, c_t, f_t)])) (· ∈ Ds ++ Ds₂ ++ [t.atom]) (.life .none t P, ℓ) c_t.1 :=
    .claim (by simp) hc hloc hL hN .keep
  ihave #Hc' := (cert_res (interp := interpI) (n? := some n) (u := u) hRes) $$ [Ha Hl₁ Hc]
  · isplitl []; iexact Ha; isplitl []; iexact Hl₁; iexact Hc
  have hgoal := ih c_t (fun c₀ h => hfun t c₀ c_t (hZ t c₀ (hZ0 t c₀ h)) hc) hloc u _ _ hI'
    (fun t' c' h => hZ t' c' (hZ0 t' c' h))
  rw [hloc] at hgoal
  iapply hgoal
  isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hc'; iexact Hl₁

theorem head_step {L₀ : Slot → (Share CAtom K B × Loc) → Prop} {σ σ' U : Share CAtom K B} {ℓ : Loc} {u : Finset Atom} {Zs Zs₁ : SLog Loc K B}
    {Ds Ds₁ : List Atom} (ih : HeadGoal (GF := GF) (Val := Val) L₀ n w (σ', ℓ) U)
    (hI : LookInv (finOf Zs₁) (· ∈ Ds₁) w (σ', ℓ) U) (hZ₁ : ∀ t c', L₀ t c' → finOf Zs₁ t c')
    (hc : aliveD u ∗ now (· = w) ∗ CertAtRN (interp := interpI) n u ℓ σ ∗ evLog (GF := GF) Zs Ds ⊢@{T}
      CertAtRN (interp := interpI) n u ℓ σ' ∗ evLog (GF := GF) Zs₁ Ds₁) :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ now (· = w) ∗ aliveD u ∗
      CertAtRN (interp := interpI) n u ℓ σ ∗ evLog (GF := GF) Zs Ds ⊢
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      ∃ (Zs' : SLog Loc K B) (Ds' : List Atom) (z : Share CAtom K B),
        ⌜¬ Transp w z ∧ NodeOk w z ∧ LookInv (finOf Zs') (· ∈ Ds') w (z, ℓ) U⌝ ∧
        (evLog (GF := GF) Zs' Ds' ∗ CertAtRN (interp := interpI) n u ℓ z)) := by
  iintro ⟨HR, #Hw, #Ha, #Hc, #Hl⟩
  ihave H := hc $$ [Ha Hw Hc Hl]
  · isplitl []; iexact Ha; isplitl []; iexact Hw; isplitl []; iexact Hc; iexact Hl
  icases H with ⟨Hc', Hl'⟩
  iapply (ih u Zs₁ Ds₁ hI hZ₁)
  isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl [Hc']; iexact Hc'; iexact Hl'

/-- The head run at one node: the silent moves by `hsil`, a dead claim by `hclm`, a node it does not pass ends. -/
theorem head_witR [RdrSwitch GF Loc Val K B interpI] {L₀ : Slot → (Share CAtom K B × Loc) → Prop} {σ U : Share CAtom K B} {ℓ : Loc}
    (hsil : ∀ c', SilR w L₀ c' (σ, ℓ) → (∀ t P, σ ≠ .life .none t P) → HeadGoal (GF := GF) (Val := Val) L₀ n w c' U)
    (hclm : ∀ t P, σ = .life .none t P → dead w t = true → HeadGoal (GF := GF) (Val := Val) L₀ n w (σ, ℓ) U) :
    HeadGoal (GF := GF) (Val := Val) L₀ n w (σ, ℓ) U := by
  by_cases hT : Transp w σ
  · match σ, hT, hsil, hclm with
    | .pin y σ', _, hsil, _ =>
      intro u Zs Ds hI hZ0
      refine head_step (hsil _ .pin fun _ _ h => nomatch h) hI.pin hZ0 ?_
      have h0 : CertAtRN (interp := interpI) n u ℓ (.pin y σ') ⊢@{T} CertAtRN (interp := interpI) n u ℓ σ' :=
        cert_part0 (tol := true) (D := fun _ => False) (π := [.pin]) (SubP.pin .here)
          (noOpenR (by intro h; cases h) (by intro h; cases h))
      exact (sep_elim_right.trans sep_elim_right).trans (sep_mono_left h0)
    | .life .show s X, _, hsil, _ =>
      intro u Zs Ds hI hZ0
      refine head_step (hsil _ .lend fun _ _ h => nomatch h) hI.lend hZ0 ?_
      have h0 : CertAtRN (interp := interpI) n u ℓ (.life .show s X) ⊢@{T} CertAtRN (interp := interpI) n u ℓ X :=
        cert_part0 (tol := true) (D := fun _ => False) (π := [.shw]) (SubP.shw .here)
          (noOpenR (by intro h; cases h) (by intro h; cases h))
      exact (sep_elim_right.trans sep_elim_right).trans (sep_mono_left h0)
    | .life .none t P, ht, _, hclm => exact hclm t P rfl ht
    | .life (.edit C P) e κ, he, hsil, _ =>
      intro u Zs Ds hI hZ0
      have hd : e.atom ∈ w.dead := World.dead_iff.1 he
      refine head_step (Zs₁ := Zs) (Ds₁ := Ds ++ [e.atom]) (hsil _ (.cont he) fun _ _ h => nomatch h)
        ((hI.cont he).mono (fun _ _ h => h) fun _ h => List.mem_append_left _ h) hZ0 ?_
      have hdd : now (· = w) ⊢@{T} [∗list] m ∈ [e.atom], dead m :=
        now_eq_deaths (GF := GF) (C := LCode Loc K B) fun m hm => by simp at hm; subst hm; exact hd
      have hc : aliveD (u ∪ ∅) ∗ ([∗list] m ∈ [e.atom], dead m) ∗
          CertAtRN (interp := interpI) n u ℓ (.life (.edit C P) e κ) ⊢@{T} CertAtRN (interp := interpI) n (u ∪ ∅) ℓ κ :=
        cert_part (tol := true) (π := [.cont]) (SubP.cont (by simp) .here)
      rw [Finset.union_empty] at hc
      iintro ⟨#Ha, #Hw, #Hc, #Hl⟩
      ihave #HD := hdd $$ Hw
      isplitl []
      · iapply hc; isplitl []; iexact Ha; isplitl []; iexact HD; iexact Hc
      · iapply (evLog_deaths (GF := GF) (C := LCode Loc K B)); isplitl []; iexact Hl; iexact HD
    | .life (.read _) _ _, h, _, _ => exact h.elim
    | .val _, h, _, _ | .empty _, h, _, _ | .none _, h, _, _ | .tuple _, h, _, _ | .variant _ _, h, _, _
    | .ptr _ _, h, _, _ | .nom _ _ _ _, h, _, _ | .fn _ _ _, h, _, _ => exact h.elim
  · intro u Zs Ds hI _
    iintro ⟨HR, #Hw, #Ha, #Hc, #Hl⟩
    ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
      (ℓ := ℓ) (r := σ)) $$ Hc
    imod (nav_nodeOk (GF := GF) (n := n) (w := w) (u := u) (σ := σ) (ℓ := ℓ)) $$ [HR Ha HcT Hw]
      with ⟨%hno, HR, -⟩
    · isplitl [HR]; iexact HR; isplitl []; iexact Ha; isplitl []; iexact HcT; iexact Hw
    imodintro
    isplitl [HR]; iexact HR
    iexists Zs, Ds, σ
    isplit
    · ipureintro; exact ⟨hT, hno.resolve_left hT, hI⟩
    · isplitl []; iexact Hl; iexact Hc

/-- The head run's dead claim on the chase: `chase_round`, its log and the claim's final code join the log. -/
theorem head_claimR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {L₀ : Slot → (Share CAtom K B × Loc) → Prop} 
    {t : Slot} {P U : Share CAtom K B} {ℓ : Loc} (ht : dead w t = true)
    (hnone : ∀ (L₀ : Layout B) (ℓ₀ : Loc) (Lx : Slot → (Share CAtom K B × Loc) → Prop) (Dx : Atom → Prop),
      ¬ LookInv Lx Dx w (.none L₀, ℓ₀) U)
    (ih : ∀ (c' : Share CAtom K B × Loc) (Zr : SLog Loc K B), c'.2 = ℓ → Acc (SilR w (finOf Zr)) c' →
      HeadGoal (GF := GF) (Val := Val) (fun t' c₀ => L₀ t' c₀ ∨ finOf Zr t' c₀) n w c' U) :
    HeadGoal (GF := GF) (Val := Val) L₀ n w (.life .none t P, ℓ) U := by
  intro u Zs Ds hI hZ0
  have hd : t.atom ∈ w.dead := World.dead_iff.1 ht
  have hdt : now (· = w) ⊢@{T} dead t.atom := now_mono fun _ e => e ▸ hd
  iintro ⟨HR, #Hw, #Ha, #Hc, #Hl⟩
  ihave #Hd := hdt $$ Hw
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := .life .none t P)) $$ Hc
  imod (chase_round (GF := GF) (Val := Val) (n := n) (w := w) (u := u) (ℓ := ℓ) (t := t) (P := P)) $$ [HR Hw Ha Hd HcT]
    with ⟨HR, %c_t, %f_t, %Zr, %Dr, %⟨hloc, hacc⟩, #HF, HSat, #Hr⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hd; iexact HcT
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
  have hRes : Res (finOf (Zs ++ Zs₂ ++ Zr ++ [(t, c_t, f_t)])) (· ∈ Ds ++ Ds₂ ++ Dr ++ [t.atom])
      (.life .none t P, ℓ) c_t.1 :=
    .claim (by simp) hc hloc hL hN .keep
  ihave #Hc' := (cert_res (interp := interpI) (n? := some n) (u := u) hRes) $$ [Ha Hl₁ Hc]
  · isplitl []; iexact Ha; isplitl []; iexact Hl₁; iexact Hc
  have hgoal := ih c_t Zr hloc hacc u _ _ hI'
    (fun t' c' h => h.elim (fun h => hZ _ _ (hZ0 _ _ h)) (hZr _ _))
  rw [hloc] at hgoal
  iapply hgoal
  isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hc'; iexact Hl₁

/-- The head run, re-founded: `Acc` of the silent moves along a chase's chain, else the size of the code; a dead
    claim starts a chase (`head_claimR`). -/
theorem head_goR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI] {U : Share CAtom K B}
    (hnone : ∀ (L₀ : Layout B) (ℓ₀ : Loc) (Lx : Slot → (Share CAtom K B × Loc) → Prop) (Dx : Atom → Prop),
      ¬ LookInv Lx Dx w (.none L₀, ℓ₀) U) :
    ∀ (L : Slot → (Share CAtom K B × Loc) → Prop) (c : Share CAtom K B × Loc),
      HeadGoal (GF := GF) (Val := Val) L n w c U := by
  have pacc : ∀ (L : Slot → (Share CAtom K B × Loc) → Prop) (c : Share CAtom K B × Loc),
      Acc (SilR w L) c → HeadGoal (GF := GF) (Val := Val) L n w c U := by
    intro L c ha
    induction ha with
    | intro c _ ihc =>
    obtain ⟨σ, ℓ⟩ := c
    refine head_witR (fun c' h _ => ihc c' h) fun t P e ht => ?_
    subst e
    exact head_claim ht hnone fun c' hu hloc => ihc c' (.claim ht hloc hu)
  intro L c
  obtain ⟨σ, ℓ⟩ := c
  induction σ using (measure (fun σ : Share CAtom K B => σ.size)).wf.induction generalizing ℓ with
  | h σ ihσ =>
  refine head_witR (fun c' hs hne => ?_) fun t P e ht => ?_
  · cases hs with
    | pin => exact ihσ _ (by show Share.size _ < Share.size _; simp only [Share.size]; omega) _
    | lend => exact ihσ _ (by show Share.size _ < Share.size _; simp only [Share.size, Access.size]; omega) _
    | cont _ => exact ihσ _ (by show Share.size _ < Share.size _; simp only [Share.size, Access.size]; omega) _
    | claim _ _ _ => exact absurd rfl (hne _ _)
  · subst e
    exact head_claimR ht hnone fun c' Zr _ hacc => pacc _ c' (silR_acc_mono (fun _ _ h => Or.inr h) hacc)

/-- A bound whose head is not hollow faces no final code `none`. -/
theorem lookInv_none_of {U : Share CAtom K B} (hU : (U.hdR (dead w)).hollow (dead w) = false)
    {L₀ : Layout B} {ℓ₀ : Loc} {Lx : Slot → (Share CAtom K B × Loc) → Prop} {Dx : Atom → Prop} :
    ¬ LookInv Lx Dx w (.none L₀, ℓ₀) U := by
  intro ⟨R, hR, hle⟩
  rw [ResF.inv_noneLeaf hR] at hle
  rcases leR_iff.1 hle w le_rfl with ⟨h, -⟩ | m
  · rw [hU] at h; cases h
  · revert m hU; generalize (Share.hdR (dead w) U : Head CAtom K B) = h
    cases h <;> simp [Share.hdR, Head.MatchS, Head.isAbsurd, Head.hollow]

/-- Steps 1 – 2 of SHR-STEP: (REFRESH)⁺, LOOK-INV by `keep` and TRANSPORT, the head run. -/
theorem shrD_head [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI] {U : Share CAtom K B} {u u' : Finset Atom} {ℓ : Loc}
    (hU : ∀ w : World, (∀ b ∈ u', b ∉ w.dead) → (U.hdR (dead w)).hollow (dead w) = false) :
    aliveD u' ∗ aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) U u ℓ ⊢@{T}
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      ∃ (w : World) (Zs' : SLog Loc K B) (Ds' : List Atom) (z : Share CAtom K B),
        ⌜¬ Transp w z ∧ NodeOk w z ∧ LookInv (finOf Zs') (· ∈ Ds') w (z, ℓ) U ∧ (∀ a ∈ Ds', a ∈ w.dead) ∧
          ∀ b ∈ u, b ∉ w.dead⌝ ∧
        (now (· = w) ∗ evLog (GF := GF) Zs' Ds' ∗ CertAtRN (interp := interpI) n u ℓ z)) := by
  rw [shrD_switch (Val := Val)]
  unfold shrDR
  iintro ⟨#Ha', #Ha, HR, %r, #Hc, #Hle⟩
  have htag : aliveD u ⊢@{T} ∃ w : World, ⌜∀ b ∈ u, b ∉ w.dead⌝ ∧ now (· = w) := by
    unfold aliveD; exact nowTagR (GF := GF) (Loc := Loc) (K := K) (B := B)
  ihave ⟨%w, %hw, #Hw⟩ := htag $$ Ha
  have hfa : now (· = w) ∗ lerR (GF := GF) (Loc := Loc) u r U ⊢@{T}
      ⌜(∀ b ∈ u, b ∉ w.dead) → w ⊩ r ≤ʳ U⌝ := factAtR
  ihave %hle := hfa $$ [Hw Hle]
  · isplitl []; iexact Hw; iexact Hle
  have hal : now (· = w) ∗ aliveD u' ⊢@{T} ⌜∀ b ∈ u', b ∉ w.dead⌝ := by unfold aliveD; exact nowAtR
  ihave %hw' := hal $$ [Hw Ha']
  · isplitl []; iexact Hw; iexact Ha'
  have hr := refresh (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n := n) (Kc := .rdI n) (u := u)
    (ℓ := ℓ) (r := r) ⟨rfl, rfl⟩
  simp only [Cap.tok] at hr
  imod hr $$ [HR] with ⟨HR, %r', %r₁, %Zs, %Ds, %her, #Hc', #Hl, #Hf⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact Hc
  ihave %hR1 := (factAtR (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)) $$ [Hw Hf]
  · isplitl []; iexact Hw; iexact Hf
  imod (evLog_fun (GF := GF) (interp := interpI) (C := LCode Loc K B)) $$ Hl with #Hfu
  ihave %hfun := (now_elim (ι := Islands2.End (LCode Loc K B)) (PROP := IProp GF) fun _ h => h) $$ Hfu
  ihave %hD := (hD_of (GF := GF) (w := w) (Zs := Zs) (Ds := Ds)) $$ [Hw Hl]
  · isplitl []; iexact Hw; iexact Hl
  have hI : LookInv (finOf Zs) (· ∈ Ds) w (r', ℓ) U :=
    LookInv.transport (fun a h => hD a h) hfun hR1 her ⟨r, .keep, hle hw⟩
  ihave Hg := (head_goR (n := n) (w := w) (U := U) (fun _ _ _ _ => lookInv_none_of (hU w hw')) (finOf Zs) (r', ℓ)
    u Zs Ds hI (fun _ _ h => h)) $$ [HR]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hc'; iexact Hl
  imod Hg with ⟨HR, %Zs', %Ds', %z, %⟨hT, hok, hI'⟩, #Hl', #Hc''⟩
  ihave %hD' := (hD_of (GF := GF) (w := w) (Zs := Zs') (Ds := Ds')) $$ [Hw Hl']
  · isplitl []; iexact Hw; iexact Hl'
  imodintro
  isplitl [HR]; iexact HR
  iexists w, Zs', Ds', z
  isplit
  · ipureintro; exact ⟨hT, hok, hI', hD', hw⟩
  · isplitl []; iexact Hw; isplitl []; iexact Hl'; iexact Hc''

/-- Step 4 of SHR-STEP: from LOOK-INV at a child with its certificate, the child's switched share. -/
theorem shrD_of_lookInv [RdrSwitch GF Loc Val K B interpI] {U : Share CAtom K B} {u : Finset Atom} {ℓ : Loc}
    {σ : Share CAtom K B} {Zs : SLog Loc K B} {Ds : List Atom} (hI : LookInv (finOf Zs) (· ∈ Ds) w (σ, ℓ) U) :
    now (· = w) ∗ aliveD u ∗ evLog (GF := GF) Zs Ds ∗ CertAtRN (interp := interpI) n u ℓ σ ⊢@{T}
      RawI.shrD (GF := GF) U u ℓ := by
  obtain ⟨R, hR, hle⟩ := hI
  rw [shrD_switch (Val := Val)]
  unfold shrDR
  have hfact : now (· = w) ⊢@{T} lerR (GF := GF) (Loc := Loc) u R U := by
    unfold lerR
    exact (now_mono fun _ e => e ▸ le_rfl).trans ((fact_of_stable (ν := fun v : World => w ≤ v)
      fun _ _ h₁ h₂ => _root_.le_trans h₂ h₁).trans (fact_mono fun v hv _ => leR_mono hle hv))
  iintro ⟨#Hw, #Ha, #Hl, #Hc⟩
  ihave #Hc1 := (cert_res (interp := interpI) (n? := some n) (u := u) hR) $$ [Ha Hl Hc]
  · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact Hc
  ihave #Hc2 := (certAtG_forget (interp := interpI) (tol := true) (n? := some n) (u := u) (ℓ := ℓ) (r := R)) $$ Hc1
  iexists R
  isplitl []; iexact Hc2
  iapply hfact; iexact Hw

/-- SHR-STEP's tuple row without the cell: the twin of `shrD_field` (`SeenZCrossLoc:546`), `RdI` at index `n`. -/
theorem shrD_fieldR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {τs : List (Share CAtom K B)} {i : Nat} {u : Finset Atom} {ℓ : Loc}
    (hi : i < τs.length) :
    aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) (.tuple τs) u ℓ ⊢@{T}
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      RawI.shrD (GF := GF) τs[i] u (Mem.field GF ℓ i)) := by
  iintro ⟨#Ha, HR, #HD⟩
  imod (shrD_head (GF := GF) (Val := Val) (n := n) (U := .tuple τs) (u := u) (u' := u) (ℓ := ℓ)
    (fun _ _ => by simp [Share.hdR, Head.hollow])) $$ [Ha HR HD]
    with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT, hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Ha; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  rcases LookInv.shape_tuple (fun a h => hD a h) hok hI with h | ⟨σs, rfl⟩
  · exact absurd h hT
  obtain ⟨hlen, hf⟩ := LookInv.tuple hI
  have hi' : i < σs.length := hlen ▸ hi
  have h0 : CertAtRN (interp := interpI) n u ℓ (.tuple σs) ⊢@{T}
      CertAtRN (interp := interpI) n u (LocGeom.field ℓ i) σs[i] :=
    cert_part0 (tol := true) (D := fun _ => False) (π := [.fld i]) (SubP.fld hi' .here)
      (noOpenR (by intro h; cases h) (by intro h; cases h))
  ihave #Hc' := h0 $$ Hc
  imodintro
  isplitl [HR]; iexact HR
  iapply (shrD_of_lookInv (n := n) (u := u) (hf i hi' hi))
  isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hl; iexact Hc'

/-- SHR-STEP's constructor row without the cell: the twin of `shrD_cfield` (`SeenZCrossLoc:551`), `RdI` at index
    `n`. -/
theorem shrD_cfieldR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {b : B} {k : Nat} {σs : List (Share CAtom K B)} {i : Nat} {u : Finset Atom}
    {ℓ : Loc} (hi : i < σs.length) :
    aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) (.con b k σs) u ℓ ⊢@{T}
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      RawI.shrD (GF := GF) σs[i] u (Mem.cfield GF ℓ k i)) := by
  iintro ⟨#Ha, HR, #HD⟩
  imod (shrD_head (GF := GF) (Val := Val) (n := n) (U := .con b k σs) (u := u) (u' := u) (ℓ := ℓ)
    (fun _ _ => by simp [Share.hdR, Head.hollow])) $$ [Ha HR HD]
    with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT, hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Ha; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  rcases LookInv.shape_con (fun a h => hD a h) hok hI with h | ⟨ρs, rfl⟩
  · exact absurd h hT
  obtain ⟨-, τs, hmem, hlen, hf⟩ := LookInv.con hI
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨-, rfl⟩ := hmem
  have hi' : i < ρs.length := hlen ▸ hi
  have h0 : CertAtRN (interp := interpI) n u ℓ (.variant b [(k, ρs)]) ⊢@{T}
      CertAtRN (interp := interpI) n u (LocGeom.cfield ℓ k i) ρs[i] :=
    cert_part0 (tol := true) (D := fun _ => False) (π := [.cfld i]) (SubP.cfld hi' .here)
      (noOpenR (by intro h; cases h) (by intro h; cases h))
  ihave #Hc' := h0 $$ Hc
  imodintro
  isplitl [HR]; iexact HR
  iapply (shrD_of_lookInv (n := n) (u := u) (hf i hi' hi))
  isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hl; iexact Hc'

/-- SHR-STEP's owner row (FACE-C, part `content`, COVER): the twin of `shrD_owner` (`SeenZCrossLoc:562`), `RdI` at
    index `n`. -/
theorem shrD_ownerR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {C P σ : Share CAtom K B} {m : CAtom} {u : Finset Atom} {ℓ : Loc} :
    alive m.atom ∗ aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      RawI.shrD (GF := GF) (.life (.edit C P) m σ) u ℓ ⊢@{T}
    upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      RawI.shrD (GF := GF) C (insert m.atom u) ℓ) := by
  have hU : ∀ w : World, (∀ b ∈ ({m.atom} : Finset Atom), b ∉ w.dead) →
      ((Share.life (.edit C P) m σ).hdR (dead w)).hollow (dead w) = false := fun w h => by
    have hm : dead w m = false :=
      Bool.eq_false_iff.2 fun hd => h m.atom (Finset.mem_singleton_self _) (World.dead_iff.1 hd)
    rw [Share.hdR_life (by simp)]
    simp only [hm, Bool.false_eq_true, ↓reduceIte, Access.headR]
    split_ifs <;> rfl
  iintro ⟨#Hm, #Ha, HR, #HD⟩
  ihave #Hm' := (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := m.atom)) $$ Hm
  imod (shrD_head (GF := GF) (Val := Val) (n := n) (U := .life (.edit C P) m σ) (u := u) (u' := {m.atom}) (ℓ := ℓ) hU)
    $$ [Hm' Ha HR HD] with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT, hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Hm'; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  have hal : now (· = w) ∗ alive m.atom ⊢@{T} ⌜m.atom ∉ w.dead⌝ := nowAtR
  ihave %hmw := hal $$ [Hw Hm]
  · isplitl []; iexact Hw; iexact Hm
  have ha' : dead w m = false := Bool.eq_false_iff.2 fun hd => hmw (World.dead_iff.1 hd)
  rcases LookInv.shape_edit (fun a h => hD a h) hok ha' hI with h | ⟨C', P', e, κ, rfl, he, hκ⟩
  · exact absurd h hT
  obtain ⟨hcov, hI'⟩ := LookInv.own (fun a h => hD a h) he hκ ha' hI
  have hc : aliveD (u ∪ {e.atom}) ∗ ([∗list] x ∈ ([] : List Atom), dead x) ∗
      CertAtRN (interp := interpI) n u ℓ (.life (.edit C' P') e κ) ⊢@{T}
      CertAtRN (interp := interpI) n (u ∪ {e.atom}) ℓ C' :=
    cert_part (tol := true) (π := [.content]) (SubP.content (by simp) .here)
  have hnil : (emp : T) ⊢ [∗list] x ∈ ([] : List Atom), dead x := BigSepL.bigSepL_nil.2
  have hae : aliveD u ∗ now (· = w) ⊢@{T} aliveD (u ∪ {e.atom}) :=
    (log_now_sep_now (GF := GF) (C := LCode Loc K B)).trans (now_mono fun w' ⟨h, e'⟩ a ha => by
      subst e'
      rcases Finset.mem_union.1 ha with ha | ha
      · exact h a ha
      · rw [Finset.mem_singleton.1 ha]; intro hd; rw [World.dead_iff.2 hd] at he; cases he)
  have hcv : now (· = w) ⊢@{T} coversF (GF := GF) (C := LCode Loc K B) (insert m.atom u) (u ∪ {e.atom}) := by
    unfold coversF
    refine (now_mono fun _ e' => e' ▸ le_rfl).trans ((fact_of_stable (ν := fun v : World => w ≤ v)
      fun _ _ h₁ h₂ => _root_.le_trans h₂ h₁).trans (fact_mono fun v hv hu x hx => ?_))
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hu x (Finset.mem_insert_of_mem hx)
    · rw [Finset.mem_singleton.1 hx]
      intro hd
      exact hu m.atom (Finset.mem_insert_self _ _) (World.dead_iff.1 (hcov v hv (World.dead_iff.2 hd)))
  ihave #Hae := hae $$ [Ha Hw]
  · isplitl []; iexact Ha; iexact Hw
  ihave #Hc' := ((sep_mono_right (emp_sep.2.trans (sep_mono_left hnil))).trans hc) $$ [Hae Hc]
  · isplitl []; iexact Hae; iexact Hc
  ihave #HS := (shrD_of_lookInv (n := n) (u := u ∪ {e.atom}) hI') $$ [Hw Hae Hl Hc']
  · isplitl []; iexact Hw; isplitl []; iexact Hae; isplitl []; iexact Hl; iexact Hc'
  ihave #Hcv := hcv $$ Hw
  imodintro
  isplitl [HR]; iexact HR
  iapply (shrD_coversR (Val := Val) (GF := GF) (U := C) (u := u ∪ {e.atom}) (u' := insert m.atom u) (ℓ := ℓ))
  isplitl []; iexact Hcv; iexact HS

theorem subP_unpin {D : Atom → Prop} {p : Bool} : ∀ {σ : Share CAtom K B} {ℓ : Loc} {π : List SubStep}
    {d : Finset Atom} {c₀ : Share CAtom K B × Loc}, SubP D p (σ.unpin, ℓ) π d c₀ → ∃ π', SubP D p (σ, ℓ) π' d c₀
  | .pin _ σ', _, _, _, _, h => let ⟨π', h'⟩ := subP_unpin (σ := σ') h; ⟨.pin :: π', .pin h'⟩
  | .val _, _, π, _, _, h | .empty _, _, π, _, _, h | .tuple _, _, π, _, _, h | .variant _ _, _, π, _, _, h
  | .ptr _ _, _, π, _, _, h | .none _, _, π, _, _, h | .life _ _ _, _, π, _, _, h | .nom _ _ _ _, _, π, _, _, h
  | .fn _ _ _, _, π, _, _, h | .ex _ _, _, π, _, _, h => ⟨π, h⟩

theorem unpin_ne_pinR : ∀ (σ : Share CAtom K B) (y : Nat) (τ : Share CAtom K B), σ.unpin ≠ .pin y τ
  | .pin _ σ', y, τ, h => unpin_ne_pinR σ' y τ h
  | .val _, _, _, h | .empty _, _, _, h | .tuple _, _, _, h | .variant _ _, _, _, h
  | .ptr _ _, _, _, h | .none _, _, _, h | .life _ _ _, _, _, h | .nom _ _ _ _, _, _, h
  | .fn _ _ _, _, _, h | .ex _ _, _, _, h => by simp [Share.unpin] at h

theorem refKey_cases {Y : Share CAtom K B} (hY : Y.RefPointee = true) (hnp : ∀ y τ, Y ≠ .pin y τ) :
    (∃ C P e L₀, Y = .life (.edit C P) e (.none L₀)) ∨ (∃ Tr a L₀, Y = .life (.read Tr) a (.none L₀)) ∨
      ∃ L₀, Y = .none L₀ := by
  cases Y
  all_goals first
    | (exfalso; simp [Share.RefPointee] at hY; done)
    | exact (hnp _ _ rfl).elim
    | exact .inr (.inr ⟨_, rfl⟩)
    | (rename_i π a κ; cases π <;> cases κ <;> simp_all [Share.RefPointee])

/-- SHR-STEP's box row ((NAV-P), part `deref`, `LookInv.ptr`): the twin of `shrD_box` (`SeenZCrossLoc:556`), `RdI`
    at index `n`. -/
theorem shrD_boxR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {b : B} {τ : Share CAtom K B} {u : Finset Atom} {ℓ : Loc}
    (hb : Leaf.isRef (K := K) b = false) :
    aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) (.ptr b τ) u ℓ ⊢@{T}
    upd (interp := interpI) iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ (liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        RawI.shrD (GF := GF) τ u ℓ'))) := by
  have hh : ∀ w : World, (Share.ptr b τ).hollow (dead w) = false := fun _ => by simp [Share.hollow, hb]
  iintro ⟨#Ha, HR, #HD⟩
  imod (shrD_head (GF := GF) (Val := Val) (n := n) (U := .ptr b τ) (u := u) (u' := u) (ℓ := ℓ)
    (fun _ _ => by simp [Share.hdR, Head.hollow, hb])) $$ [Ha HR HD]
    with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT, hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Ha; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  rcases LookInv.shape_ptr (fun a h => hD a h) hok (hh w) hI with h | ⟨y, X, rfl⟩
  · exact absurd h hT
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := .ptr b (.pin y X))) $$ Hc
  imod (nav (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := .ptr b (.pin y X))) $$ [HR Ha HcT]
    with ⟨%g, %r_c, %Zs₀, %Ds₀, %⟨hr, hn⟩, #Hl₀, HS, HW⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HcT
  ihave ⟨%X_c, %ℓ', %⟨-, hlX, hy⟩, Hp, Hb⟩ := (row_ptr (GF := GF) hr hn) $$ HS
  have hI' : LookInv (finOf Zs) (· ∈ Ds) w (X, ℓ') τ := by
    rcases LookInv.ptr hy hI with h | ⟨-, h | ⟨h, -⟩⟩
    · rw [hh w] at h; cases h
    · exact h
    · rw [hb] at h; cases h
  have hL : (Share.pin y X_c).layout = τ.layout := by
    obtain ⟨R, hR, hle⟩ := hI'
    rw [Share.layout_pin, hlX]
    exact (ResF.layout hR).trans (layout_eq_of_leR hle)
  have h0 : CertAtRN (interp := interpI) n u ℓ (.ptr b (.pin y X)) ⊢@{T} CertAtRN (interp := interpI) n u ℓ' X :=
    cert_part0 (tol := true) (D := fun _ => False) (π := [.deref]) (SubP.deref hy (by rw [hb]; exact SubP.here))
      (noOpenR (by intro h; cases h) (by intro h; cases h))
  ihave #Hc' := h0 $$ Hc
  ihave #HS' := (shrD_of_lookInv (n := n) (u := u) hI') $$ [Hw Ha Hl Hc']
  · isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hl; iexact Hc'
  rw [hL]
  imodintro
  iexists ℓ'
  iframe Hp
  iintro Hp
  ihave HS := Hb $$ Hp
  imod HW $$ HS with HR
  imodintro
  isplitl [HR]; iexact HR; iexact HS'

/-- SHR-STEP's `&mut` row through a reference ((NAV-P), the pointee a key by `RefPointee`, part `deref·content`, a
    `Sub⁺ D false` path, `LookInv.key`, COVER). -/
theorem shrD_editRefR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {b : B} {C P : Share CAtom K B} {m : CAtom} {L : Layout B} {u : Finset Atom}
    {ℓ : Loc} (hk : Leaf.isRef (K := K) b = true) :
    alive m.atom ∗ aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      RawI.shrD (GF := GF) (.ptr b (.life (.edit C P) m (.none L))) u ℓ ⊢@{T}
    upd (interp := interpI) iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        RawI.shrD (GF := GF) C (insert m.atom u) ℓ'))) := by
  have hdm : ∀ w : World, m.atom ∉ w.dead → dead w m = false := fun w h =>
    Bool.eq_false_iff.2 fun hd => h (World.dead_iff.1 hd)
  iintro ⟨#Hm, #Ha, HR, #HD⟩
  ihave #Hm' := (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := m.atom)) $$ Hm
  imod (shrD_head (GF := GF) (Val := Val) (n := n) (U := .ptr b (.life (.edit C P) m (.none L))) (u := u) (u' := {m.atom}) (ℓ := ℓ)
    (fun w h => by simp [Share.hdR, Head.hollow, Share.hollow, hdm w (h m.atom (Finset.mem_singleton_self _))]))
    $$ [Hm' Ha HR HD] with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT, hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Hm'; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  have hal : now (· = w) ∗ alive m.atom ⊢@{T} ⌜m.atom ∉ w.dead⌝ := nowAtR
  ihave %hmw := hal $$ [Hw Hm]
  · isplitl []; iexact Hw; iexact Hm
  have ha' := hdm w hmw
  have hτ : (Share.life (.edit C P) m (.none L) : Share CAtom K B).hollow (dead w) = false := by
    simp [Share.hollow, ha']
  have hh : (Share.ptr b (.life (.edit C P) m (.none L)) : Share CAtom K B).hollow (dead w) = false := by
    simp [Share.hollow, ha']
  rcases LookInv.shape_ptr (fun a h => hD a h) hok hh hI with h | ⟨y, X, rfl⟩
  · exact absurd h hT
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := .ptr b (.pin y X))) $$ Hc
  imod (nav (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := .ptr b (.pin y X))) $$ [HR Ha HcT]
    with ⟨%g, %r_c, %Zs₀, %Ds₀, %⟨hr, hn⟩, #Hl₀, HS, HW⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HcT
  obtain ⟨X_c, rfl, -⟩ := ResF.head_ptr hr hn
  have hrp : stripAt g (RawI.rawI (GF := GF) (.ptr b (.pin y X_c)) ℓ) ⊢@{T}
      ⌜Leaf.isRef (K := K) b = true → (Share.pin y X_c).RefPointee = true⌝ ∧
        stripAt g (RawI.rawI (GF := GF) (.ptr b (.pin y X_c)) ℓ) :=
    (stripAt_mono (and_intro RawI.rawI_ptr_refPointee .rfl)).trans stripAt_pure_and.1
  ihave ⟨%hp, HS⟩ := hrp $$ HS
  ihave ⟨%X_c', %ℓ', %⟨he, hlX, hy⟩, Hp, Hb⟩ := (row_ptr (GF := GF) hr hn) $$ HS
  simp only [Share.ptr.injEq, Share.pin.injEq, true_and] at he
  subst he
  obtain ⟨ρ, e', hρ⟩ := ResF.inv_ptrAt hy hr
  simp only [Share.ptr.injEq, Share.pin.injEq, true_and] at e'
  subst e'
  have hXrp : X.RefPointee = true := ResF.refPointee hρ (by simpa [Share.RefPointee] using hp hk)
  have hIX : LookInv (finOf Zs) (· ∈ Ds) w (X, ℓ') (.life (.edit C P) m (.none L)) := by
    rcases LookInv.ptr hy hI with h | ⟨-, h | ⟨-, h⟩⟩
    · rw [hh] at h; cases h
    · exact h
    · rw [hτ] at h; cases h
  have hIY := LookInv.unpin hIX
  have hYrp : X.unpin.RefPointee = true := (Share.refPointee_unpin X) ▸ hXrp
  have hnone : ∀ (L₀ : Layout B), ¬ LookInv (finOf Zs) (· ∈ Ds) w (.none L₀, ℓ') (.life (.edit C P) m (.none L)) :=
    fun _ => lookInv_none_of (by
      rw [Share.hdR_life (by simp)]
      simp only [ha', Bool.false_eq_true, ↓reduceIte, Access.headR]
      split_ifs <;> rfl)
  rcases refKey_cases hYrp (unpin_ne_pinR X) with ⟨C', P', e, L₀, hY⟩ | ⟨Tr, a₀, L₀, hY⟩ | ⟨L₀, hY⟩
  rotate_left
  · rw [hY] at hIY
    rcases LookInv.shape_edit (fun a h => hD a h)
      (show NodeOk w (Share.life (.read Tr) a₀ (.none L₀) : Share CAtom K B) from ⟨L₀, rfl⟩) ha' hIY with h | ⟨_, _, _, _, h, -⟩
    · exact h.elim
    · cases h
  · rw [hY] at hIY; exact absurd hIY (hnone L₀)
  rw [hY] at hIY
  obtain ⟨he, hcov, hIC⟩ := LookInv.key ha' hIY
  have hsY : SubP (· ∈ ([] : List Atom)) true (X.unpin, ℓ') [.content] {e.atom} (C', ℓ') := by
    rw [hY]; exact SubP.content (by simp) .here
  obtain ⟨π', hsX⟩ := subP_unpin hsY
  have hs : SubP (· ∈ ([] : List Atom)) false (.ptr b (.pin y X), ℓ) (.deref :: π') {e.atom} (C', ℓ') :=
    SubP.deref hy (by rw [hk]; exact hsX)
  have hc : aliveD (u ∪ {e.atom}) ∗ ([∗list] x ∈ ([] : List Atom), dead x) ∗
      CertAtRN (interp := interpI) n u ℓ (.ptr b (.pin y X)) ⊢@{T}
      CertAtRN (interp := interpI) n (u ∪ {e.atom}) ℓ' C' :=
    cert_part (tol := true) (π := .deref :: π') hs
  have hnil : (emp : T) ⊢ [∗list] x ∈ ([] : List Atom), dead x := BigSepL.bigSepL_nil.2
  have hae : aliveD u ∗ now (· = w) ⊢@{T} aliveD (u ∪ {e.atom}) :=
    (log_now_sep_now (GF := GF) (C := LCode Loc K B)).trans (now_mono fun w' ⟨h, e'⟩ a ha => by
      subst e'
      rcases Finset.mem_union.1 ha with ha | ha
      · exact h a ha
      · rw [Finset.mem_singleton.1 ha]; intro hd; rw [World.dead_iff.2 hd] at he; cases he)
  have hcv : now (· = w) ⊢@{T} coversF (GF := GF) (C := LCode Loc K B) (insert m.atom u) (u ∪ {e.atom}) := by
    unfold coversF
    refine (now_mono fun _ e' => e' ▸ le_rfl).trans ((fact_of_stable (ν := fun v : World => w ≤ v)
      fun _ _ h₁ h₂ => _root_.le_trans h₂ h₁).trans (fact_mono fun v hv hu x hx => ?_))
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hu x (Finset.mem_insert_of_mem hx)
    · rw [Finset.mem_singleton.1 hx]
      intro hd
      exact hu m.atom (Finset.mem_insert_self _ _) (World.dead_iff.1 (hcov v hv (World.dead_iff.2 hd)))
  have hL : (Share.pin y X_c).layout = L := by
    obtain ⟨R, hR, hle⟩ := hIX
    rw [Share.layout_pin]
    exact (ResF.layout hρ).trans ((ResF.layout hR).trans (layout_eq_of_leR hle))
  ihave #Hae := hae $$ [Ha Hw]
  · isplitl []; iexact Ha; iexact Hw
  ihave #Hc' := ((sep_mono_right (emp_sep.2.trans (sep_mono_left hnil))).trans hc) $$ [Hae Hc]
  · isplitl []; iexact Hae; iexact Hc
  ihave #HS' := (shrD_of_lookInv (n := n) (u := u ∪ {e.atom}) hIC) $$ [Hw Hae Hl Hc']
  · isplitl []; iexact Hw; isplitl []; iexact Hae; isplitl []; iexact Hl; iexact Hc'
  ihave #Hcv := hcv $$ Hw
  ihave #HS'' := (shrD_coversR (Val := Val) (GF := GF) (U := C) (u := u ∪ {e.atom}) (u' := insert m.atom u)
    (ℓ := ℓ')) $$ [Hcv HS']
  · isplitl []; iexact Hcv; iexact HS'
  rw [hL]
  imodintro
  iexists ℓ'
  iframe Hp
  iintro Hp
  ihave HS := Hb $$ Hp
  imod HW $$ HS with HR
  imodintro
  isplitl [HR]; iexact HR; iexact HS''

/-- SHR-STEP's `&mut` row: the twin of `shrD_edit` (`SeenZCrossLoc:567`), `RdI` at index `n`; a box pointer by the
    box row then the owner row, a reference by `shrD_editRefR`. -/
theorem shrD_editR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {b : B} {C P : Share CAtom K B} {m : CAtom} {L : Layout B} {u : Finset Atom}
    {ℓ : Loc} :
    alive m.atom ∗ aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      RawI.shrD (GF := GF) (.ptr b (.life (.edit C P) m (.none L))) u ℓ ⊢@{T}
    upd (interp := interpI) iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        RawI.shrD (GF := GF) C (insert m.atom u) ℓ'))) := by
  cases hk : Leaf.isRef (K := K) b
  · have hbox := shrD_boxR (GF := GF) (Val := Val) (n := n) (b := b) (τ := .life (.edit C P) m (.none L)) (u := u) (ℓ := ℓ) hk
    have hlay : (Share.life (.edit C P) m (.none L) : Share CAtom K B).layout = L := rfl
    rw [hlay] at hbox
    iintro ⟨#Hm, #Ha, HR, #HD⟩
    imod hbox $$ [Ha HR HD] with ⟨%ℓ', Hp, HW⟩
    · isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
    imodintro
    iexists ℓ'
    iframe Hp
    iintro Hp
    imod HW $$ Hp with ⟨HR, #HD'⟩
    iapply (shrD_ownerR (GF := GF) (Val := Val) (n := n) (C := C) (P := P) (σ := .none L) (m := m) (u := u) (ℓ := ℓ'))
    isplitl []; iexact Hm; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD'
  · exact shrD_editRefR (GF := GF) (Val := Val) hk

/-- A step of the switched share at `{x}` is a step of `shrZ` at `x`, `RdI` read as `∃ n, RdI n`. -/
theorem shrZ_lift {x : Atom} {U U' : Share CAtom K B} {ℓ ℓ' : Loc}
    (h : ∀ n, aliveD {x} ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) U {x} ℓ ⊢@{T}
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        RawI.shrD (GF := GF) U' {x} ℓ')) :
    alive x ∗ RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ RawI.shrZ (GF := GF) U x ℓ ⊢@{T}
      upd (interp := interpI) iprop(RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ RawI.shrZ (GF := GF) U' x ℓ') := by
  iintro ⟨#Ha, ⟨%n, HR⟩, #HS⟩
  ihave #HD := (shrZ_enterR (GF := GF) (U := U) (a := x) (ℓ := ℓ)) $$ [Ha HS]
  · isplitl []; iexact Ha; iexact HS
  ihave #Hu := (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := x)) $$ Ha
  imod (h n) $$ [Hu HR HD] with ⟨HR, HD'⟩
  · isplitl []; iexact Hu; isplitl [HR]; iexact HR; iexact HD
  imodintro
  isplitl [HR]
  · iexists n; iexact HR
  · unfold RawI.shrZ; iright; iexact HD'

/-- The twin of `shrI_field` (`SeenI:127`); no premise beyond its own. -/
theorem shrI_fieldR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {a : CAtom} {ℓ : Loc} {σs : List (Share CAtom K B)} {i : Nat}
    (hi : i < σs.length) :
    alive a.atom ∗ RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ RawI.shrZ (GF := GF) (.tuple σs) a.atom ℓ ⊢@{T}
      upd (interp := interpI) iprop(RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗
        RawI.shrZ (GF := GF) σs[i] a.atom (Mem.field GF ℓ i)) :=
  shrZ_lift fun _ => shrD_fieldR (Val := Val) hi

/-- The twin of `shrI_cfield` (`SeenI:139`); no premise beyond its own. -/
theorem shrI_cfieldR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {x : Atom} {b : B} {ℓ : Loc} {σs : List (Share CAtom K B)} {k i : Nat}
    (hi : i < σs.length) :
    alive x ∗ RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ RawI.shrZ (GF := GF) (.con b k σs) x ℓ ⊢@{T}
      upd (interp := interpI) iprop(RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗
        RawI.shrZ (GF := GF) σs[i] x (Mem.cfield GF ℓ k i)) :=
  shrZ_lift fun _ => shrD_cfieldR (Val := Val) hi

/-- The twin of `shrI_owner` (`SeenI:176`); no premise beyond its own. -/
theorem shrI_ownerR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {a m : CAtom} {C P τ : Share CAtom K B} {ℓ : Loc} :
    incl a.atom m.atom ∗ alive a.atom ∗ alive m.atom ∗ RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗
      RawI.shrZ (GF := GF) (.life (.edit C P) m τ) a.atom ℓ ⊢@{T}
      upd (interp := interpI) iprop(RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ RawI.shrZ (GF := GF) C a.atom ℓ) := by
  iintro ⟨#Hi, #Ha, #Hm, ⟨%n, HR⟩, #HS⟩
  ihave #Hc := (coversF_incl1R (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom) (m := m.atom)) $$ Hi
  ihave #HD := (shrZ_enterR (GF := GF) (U := .life (.edit C P) m τ) (a := a.atom) (ℓ := ℓ)) $$ [Ha HS]
  · isplitl []; iexact Ha; iexact HS
  ihave #Hu := (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom)) $$ Ha
  imod (shrD_ownerR (GF := GF) (Val := Val) (n := n) (C := C) (P := P) (σ := τ) (m := m) (u := {a.atom}) (ℓ := ℓ))
    $$ [Hm Hu HR HD] with ⟨HR, #HD'⟩
  · isplitl []; iexact Hm; isplitl []; iexact Hu; isplitl [HR]; iexact HR; iexact HD
  ihave #HD'' := (shrD_coversR (Val := Val) (GF := GF) (U := C) (u := insert m.atom {a.atom}) (u' := {a.atom})
    (ℓ := ℓ)) $$ [Hc HD']
  · isplitl []; iexact Hc; iexact HD'
  imodintro
  isplitl [HR]
  · iexists n; iexact HR
  · unfold RawI.shrZ; iright; iexact HD''

/-- The twin of `shrI_box` (`SeenI:151`); no premise beyond its own. -/
theorem shrI_boxR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {a : CAtom} {b : B} {τ : Share CAtom K B} {ℓ : Loc}
    (hk : Leaf.isRef (K := K) b = false) :
    alive a.atom ∗ RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ RawI.shrZ (GF := GF) (.ptr b τ) a.atom ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ (liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗
        upd (interp := interpI) iprop(RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗
          RawI.shrZ (GF := GF) τ a.atom ℓ'))) := by
  iintro ⟨#Ha, ⟨%n, HR⟩, #HS⟩
  ihave #HD := (shrZ_enterR (GF := GF) (U := .ptr b τ) (a := a.atom) (ℓ := ℓ)) $$ [Ha HS]
  · isplitl []; iexact Ha; iexact HS
  ihave #Hu := (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom)) $$ Ha
  imod (shrD_boxR (GF := GF) (Val := Val) (n := n) (b := b) (τ := τ) (u := {a.atom}) (ℓ := ℓ) hk) $$ [Hu HR HD]
    with ⟨%ℓ', Hp, HW⟩
  · isplitl []; iexact Hu; isplitl [HR]; iexact HR; iexact HD
  imodintro
  iexists ℓ'
  iframe Hp
  iintro Hp
  imod HW $$ Hp with ⟨HR, #HD'⟩
  imodintro
  isplitl [HR]
  · iexists n; iexact HR
  · unfold RawI.shrZ; iright; iexact HD'

/-- The twin of `shrI_edit` (`SeenI:192`); no premise beyond its own. -/
theorem shrI_editR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {a m : CAtom} {b : B} {C P : Share CAtom K B} {L : Layout B} {ℓ : Loc} :
    incl a.atom m.atom ∗ alive a.atom ∗ alive m.atom ∗ RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗
      RawI.shrZ (GF := GF) (.ptr b (.life (.edit C P) m (.none L))) a.atom ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' L) ∗ (liftI (Mem.ptr ℓ b ℓ' L) -∗
        upd (interp := interpI) iprop(RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗
          RawI.shrZ (GF := GF) C a.atom ℓ'))) := by
  iintro ⟨#Hi, #Ha, #Hm, ⟨%n, HR⟩, #HS⟩
  ihave #Hc := (coversF_incl1R (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom) (m := m.atom)) $$ Hi
  ihave #HD := (shrZ_enterR (GF := GF) (U := .ptr b (.life (.edit C P) m (.none L))) (a := a.atom) (ℓ := ℓ))
    $$ [Ha HS]
  · isplitl []; iexact Ha; iexact HS
  ihave #Hu := (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom)) $$ Ha
  imod (shrD_editR (GF := GF) (Val := Val) (n := n) (b := b) (C := C) (P := P) (m := m) (L := L) (u := {a.atom}) (ℓ := ℓ))
    $$ [Hm Hu HR HD] with ⟨%ℓ', Hp, HW⟩
  · isplitl []; iexact Hm; isplitl []; iexact Hu; isplitl [HR]; iexact HR; iexact HD
  imodintro
  iexists ℓ'
  iframe Hp
  iintro Hp
  imod HW $$ Hp with ⟨HR, #HD'⟩
  ihave #HD'' := (shrD_coversR (Val := Val) (GF := GF) (U := C) (u := insert m.atom {a.atom}) (u' := {a.atom})
    (ℓ := ℓ')) $$ [Hc HD']
  · isplitl []; iexact Hc; iexact HD'
  imodintro
  isplitl [HR]
  · iexists n; iexact HR
  · unfold RawI.shrZ; iright; iexact HD''

end Head

end BorrowCheck.BL.ResCore
