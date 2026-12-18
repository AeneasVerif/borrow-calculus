module

public import BorrowCheck.BL.Sem.NavRLoc
public import BorrowCheck.BL.Sem.NoBusyLoc
public import BorrowCheck.BL.Logic.IslandsQuietBy

@[expose] public noncomputable section

/-! L4, located: B10 on the new reader (`complete-proof-final.md` §1.8, `readnode-r10.md` §3.7). Along the tolerant
    path of `CertAt⁺ₙ`, the navigation keeps: with the flag clear, the place is the seat of the island at hand or is
    already read (a field, a constructor field, a box's pointee: the parent's cell). At the end, the seat case is
    I-16 `fz_lvl` and I-17 `seat_live_fz` with the judgement's `RdI n`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI (LCode LeafI rawI rawsI rawAltsI interpI NoBusy ClI)
open Islands2 (Codes)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

section Expose

theorem stripX {g : Finset (Islands2.End (LCode Loc K B))} {A : IProp GF} {P : T}
    (h : P ⊢ iprop(liftI A ∗ (liftI A -∗ P))) : stripAt g P ⊢@{T} liftI A ∗ (liftI A -∗ stripAt g P) := by
  iintro H
  ihave H := (stripAt_mono (f := g) h) $$ H
  ihave ⟨HA, HW⟩ := (IslandsI.stripAt_cell (GF := GF) (C := LCode Loc K B) (f := g) (A := A)
    (R := iprop(liftI A -∗ P))).1 $$ H
  iframe HA
  iintro HA
  ihave H := (IslandsI.stripAt_cell (GF := GF) (C := LCode Loc K B) (f := g) (A := A)
    (R := iprop(liftI A -∗ P))).2 $$ [HA HW]
  · isplitl [HA]; iexact HA; iexact HW
  iapply (stripAt_mono (f := g) (wand_elim_right (P := liftI A) (Q := P)))
  iexact H

theorem exposeX_tuple {σs : List (Share CAtom K B)} {ℓ : Loc} :
    rawI (GF := GF) (.tuple σs) ℓ ⊢@{T}
      iprop(liftI (Mem.node ℓ σs.length) ∗ (liftI (Mem.node ℓ σs.length) -∗ rawI (.tuple σs) ℓ)) := by
  rw [RawI.rawI_tuple]
  iintro ⟨Hn, HRs⟩
  iframe Hn
  iintro Hn
  iframe Hn HRs

theorem exposeX_con {σs : List (Share CAtom K B)} {b : B} {m : Nat} {ℓ : Loc} :
    rawI (GF := GF) (.variant b [(m, σs)]) ℓ ⊢@{T} iprop(liftI (Mem.cnode ℓ b m σs.length) ∗
      (liftI (Mem.cnode ℓ b m σs.length) -∗ rawI (.variant b [(m, σs)]) ℓ)) := by
  rw [rawI, rawAltsI]
  iintro ⟨Hn, HRs⟩
  iframe Hn
  iintro Hn
  iframe Hn HRs

theorem exposeX_blk {b : B} {y : Nat} {σ : Share CAtom K B} {ℓ ℓ' : Loc} (hk : Leaf.isRef (K := K) b = false)
    (hy : LocGeom.addr ℓ' = y) :
    rawI (GF := GF) (.ptr b (.pin y σ)) ℓ ⊢@{T}
      iprop(liftI (Mem.blk ℓ') ∗ (liftI (Mem.blk ℓ') -∗ rawI (.ptr b (.pin y σ)) ℓ)) := by
  have hb : RawI.boxTok (GF := GF) (K := K) b ℓ' = liftI (Mem.blk ℓ') := by unfold RawI.boxTok; simp [hk]
  rw [RawI.rawI_ptr]
  iintro ⟨%ℓ'', Hp, Htk, %hp, HR⟩
  have e : ℓ'' = ℓ' := Mem.addr_inj (GF := GF) (by
    simp only [Share.pinOf, Option.some.injEq] at hp; exact hp.1.symm.trans hy.symm)
  subst e
  rw [hb]
  iframe Htk
  iintro Htk
  iexists ℓ''
  iframe Hp
  rw [hb]
  iframe Htk
  isplit; ipureintro; exact hp; iexact HR

end Expose

/-- With the flag clear, the island's seat is the place or the place is read. -/
def OkJ (S : Mem.St GF) (p : Bool) (ℓ : Loc) (c : LCode Loc K B) : Prop :=
  p = false → c.2 = ℓ ∨ ∃ v : Val, Mem.reads S ℓ v

theorem okJ_here {S : Mem.St GF} {p : Bool} {ℓ : Loc} (c : LCode Loc K B) (h : c.2 = ℓ) : OkJ (Val := Val) S p ℓ c :=
  fun _ => .inl h

theorem okJ_read {S : Mem.St GF} {p : Bool} {ℓ : Loc} (h : ∃ v : Val, Mem.reads S ℓ v) (c : LCode Loc K B) :
    OkJ (Val := Val) S p ℓ c :=
  fun _ => .inr h

theorem okJ_true {S : Mem.St GF} {ℓ : Loc} (c : LCode Loc K B) : OkJ (Val := Val) S true ℓ c :=
  fun h => by cases h

section Nav

variable [IslandsG GF (LCode Loc K B) interpI] [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

/-- `NavSt` whose island's code satisfies `J`. -/
def NvJ (J : LCode Loc K B → Prop) (n : Nat) (u : Finset Atom) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop(∃ (t : Slot) (d : Finset Atom) (c : LCode Loc K B) (f g : Finset (Islands2.End (LCode Loc K B))),
    ⌜g ⊆ f ∧ J c⌝ ∧ (liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ coversF (GF := GF) u d ∗
      stripAt g (rawI σ ℓ) ∗ (stripAt g (rawI σ ℓ) -∗ upd (interp := interpI) (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n))))

theorem nvJ_unfold {J : LCode Loc K B → Prop} {n : Nat} {u : Finset Atom} {σ : Share CAtom K B} {ℓ : Loc} :
    NvJ (GF := GF) J n u σ ℓ ⊣⊢ iprop(∃ (t : Slot) (d : Finset Atom) (c : LCode Loc K B)
      (f g : Finset (Islands2.End (LCode Loc K B))),
      ⌜g ⊆ f ∧ J c⌝ ∧ (liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ coversF (GF := GF) u d ∗
        stripAt g (rawI σ ℓ) ∗
        (stripAt g (rawI σ ℓ) -∗ upd (interp := interpI) (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n)))) := by
  unfold NvJ; exact .rfl

theorem nvJ_lens {J : LCode Loc K B → Prop} {n : Nat} {u : Finset Atom} {σ σ₁ : Share CAtom K B} {ℓ ℓ₁ : Loc}
    (h : LensI (rawI (GF := GF) σ ℓ) (rawI σ₁ ℓ₁)) : NvJ (GF := GF) J n u σ ℓ ⊢ NvJ J n u σ₁ ℓ₁ := by
  unfold NvJ
  iintro ⟨%t, %d, %c, %f, %g, %⟨hg, hJ⟩, #Hf, #Hc, HS, HW⟩
  ihave HS := (stripAt_mono h) $$ HS
  ihave HS := (IslandsI.stripAt_acc (GF := GF) (C := LCode Loc K B)) $$ HS
  icases HS with ⟨%g', %hg', HQ, HB⟩
  iexists t, d, c, f, g'
  isplit
  · ipureintro; exact ⟨hg'.trans hg, hJ⟩
  isplitl []; iexact Hf
  isplitl []; iexact Hc
  isplitl [HQ]; iexact HQ
  iintro HQ; iapply HW; iapply HB; iexact HQ

theorem nvJ_mono {J J' : LCode Loc K B → Prop} {n : Nat} {u : Finset Atom} {σ : Share CAtom K B} {ℓ : Loc}
    (h : ∀ c, J c → J' c) : NvJ (GF := GF) J n u σ ℓ ⊢ NvJ J' n u σ ℓ := by
  unfold NvJ
  iintro ⟨%t, %d, %c, %f, %g, %⟨hg, hJ⟩, H⟩
  iexists t, d, c, f, g
  isplit
  · ipureintro; exact ⟨hg, h c hJ⟩
  iexact H

/-- A cell exposed at the position: a fact of the state read off it. -/
theorem nvJ_obs {J : LCode Loc K B → Prop} {n : Nat} {u : Finset Atom} {σ : Share CAtom K B} {ℓ : Loc}
    {S : Mem.St GF} {A : IProp GF} {φ : Prop} (hs : rawI (GF := GF) σ ℓ ⊢ iprop(liftI A ∗ (liftI A -∗ rawI σ ℓ)))
    (hA : Mem.state S ∗ A ⊢ ⌜φ⌝) :
    liftI (Mem.state S) ∗ NvJ (GF := GF) J n u σ ℓ ⊢ ⌜φ⌝ ∧ (liftI (Mem.state S) ∗ NvJ J n u σ ℓ) := by
  have hO : liftI (Mem.state S) ∗ liftI A ⊢@{T} ⌜φ⌝ ∧ (liftI (Mem.state S) ∗ liftI A) :=
    and_intro (liftI_sep.2.trans ((liftI_mono hA).trans (liftI_pure_out (GF := GF) (C := LCode Loc K B)))) .rfl
  unfold NvJ
  iintro ⟨Hs, %t, %d, %c, %f, %g, %hJ, #Hf, #Hc, HS, HW⟩
  ihave ⟨HA, HB⟩ := (stripX (g := g) hs) $$ HS
  ihave ⟨%hr, Hs, HA⟩ := hO $$ [Hs HA]
  · isplitl [Hs]; iexact Hs; iexact HA
  ihave HS := HB $$ HA
  isplit
  · ipureintro; exact hr
  isplitl [Hs]; iexact Hs
  iexists t, d, c, f, g
  isplit
  · ipureintro; exact hJ
  isplitl []; iexact Hf
  isplitl []; iexact Hc
  isplitl [HS]; iexact HS
  iexact HW


theorem nvJ_jump {J : LCode Loc K B → Prop} {n : Nat} {u : Finset Atom} {t : Slot} {k : LCode Loc K B} (hk : J k) :
    aliveD u ∗ upd (interp := interpI) (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n) ∗
      (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n -∗ upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        ∃ (d : Finset Atom) (ft : Finset (Islands2.End (LCode Loc K B))),
          liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d k ft) ∗ coversF (GF := GF) u d)) ⊢
      upd (interp := interpI) (NvJ J n u k.1 k.2) := by
  iintro ⟨#Ha, HU, HW⟩
  imod HU
  ispecialize HW $$ HU
  imod HW with ⟨HR, %d, %ft, #Hf, #Hc⟩
  imod ((IslandsIdx.isl_open (GF := GF) (interp := interpI) (n := n) (t := t) (u := u) (c := k) (f := ft))) $$ [HR Ha Hf Hc]
    with ⟨HS, HB⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; unfold FzN; iexists d; isplitl []; iexact Hf; iexact Hc
  imodintro
  unfold NvJ
  iexists t, d, k, ft, ft
  isplit
  · ipureintro; exact ⟨subset_rfl, hk⟩
  isplitl []; iexact Hf
  isplitl []; iexact Hc
  isplitl [HS]; iexact HS
  iexact HB

theorem nvJ_claim {J J₀ : LCode Loc K B → Prop} {n : Nat} {u : Finset Atom} {Zs : SLog Loc K B} {Ds : List Atom}
    {t : Slot} {P : Share CAtom K B} {ℓ : Loc} {c' : LCode Loc K B} (hd : t.atom ∈ Ds) (hc : finOf Zs t c')
    (hJ : J c') :
    aliveD u ∗ evLog (GF := GF) Zs Ds ∗ NvJ (GF := GF) J₀ n u (.life .none t P) ℓ ⊢ upd (interp := interpI) (NvJ J n u c'.1 c'.2) := by
  obtain ⟨f', hf'⟩ := hc
  iintro ⟨#Ha, #Hl, HN⟩
  ihave HN := (nvJ_unfold (GF := GF) (J := J₀) (n := n) (u := u) (σ := .life .none t P) (ℓ := ℓ)).1 $$ HN
  icases HN with ⟨%t₀, %d, %c, %f, %g, %⟨hg, -⟩, #Hf, #Hc, HS, HW⟩
  ihave ⟨%he, HS⟩ := (pure_keep (strip_claim_mem (GF := GF) (g := g) (t := t) (P := P) (ℓ := ℓ))) $$ HS
  ihave #Hd := (evLog_dead (GF := GF) (Zs := Zs) hd) $$ Hl
  ihave #Hfin := (evLog_fin (GF := GF) (Zs := Zs) (Ds := Ds) hf') $$ Hl
  ihave #Had := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ispecialize HW $$ HS
  iapply (nvJ_jump (GF := GF) (t := t) (k := c') hJ)
  isplitl []; iexact Ha
  isplitl [HW]; iexact HW
  iintro HR
  have hl := IslandsIdx.fz_claimS (GF := GF) (interp := interpI) (n := n) (s := t₀) (d := d) (c := c) (K := .rdI n) (hg he) rfl
  simp only [Cap.tok] at hl
  imod hl $$ [HR Hd Had Hf]
    with ⟨HR, %ct, %ft, -, #HFin, #Hz⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hd; isplitl []; iexact Had; iexact Hf
  imod (IslandsFin.fin_agree (GF := GF) (interp := interpI) (t := t) (c := ct) (c' := c') (f := ft) (f' := f'))
    $$ [HFin Hfin] with Hag
  · isplitl []; iexact HFin; iexact Hfin
  ihave %hag := (liftI_pure_out (GF := GF) (C := LCode Loc K B)) $$ Hag
  obtain ⟨e₁, -⟩ := hag
  subst e₁
  imodintro
  isplitl [HR]; iexact HR
  iexists d, ft
  isplitl []; iexact Hz; iexact Hc

theorem nvJ_show [RdrSwitch GF Loc Val K B interpI] {J J₀ : LCode Loc K B → Prop} {n : Nat} {u : Finset Atom}
    {s : Slot} {X : Share CAtom K B} {ℓ : Loc} (hJ : J (X, ℓ)) :
    aliveD u ∗ NvJ (GF := GF) J₀ n u (.life .show s X) ℓ ⊢ upd (interp := interpI) (NvJ J n u X ℓ) := by
  iintro ⟨#Ha, HN⟩
  ihave HN := (nvJ_unfold (GF := GF) (J := J₀) (n := n) (u := u) (σ := .life .show s X) (ℓ := ℓ)).1 $$ HN
  icases HN with ⟨%t₀, %d, %c, %f, %g, %⟨hg, -⟩, #Hf, #Hc, HS, HW⟩
  ihave ⟨%he, HS⟩ := (pure_keep (strip_show_mem (GF := GF) (Val := Val) (g := g) (s := s) (X := X) (ℓ := ℓ))) $$ HS
  ihave #Had := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ispecialize HW $$ HS
  iapply (nvJ_jump (GF := GF) (t := s) (k := (X, ℓ)) hJ)
  isplitl []; iexact Ha
  isplitl [HW]; iexact HW
  iintro HR
  have hl := IslandsIdx.fz_show (GF := GF) (interp := interpI) (n := n) (s := t₀) (d := d) (c := c) (K := .rdI n) (hg he) rfl
  simp only [Cap.tok] at hl
  imod hl $$ [HR Had Hf]
    with ⟨HR, %ft, #Hz⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Had; iexact Hf
  imodintro
  isplitl [HR]; iexact HR
  iexists d, ft
  isplitl []; iexact Hz; iexact Hc

theorem nvJ_key {J J₀ : LCode Loc K B → Prop} {n : Nat} {u d₁ : Finset Atom} {C P κ : Share CAtom K B} {e : Slot}
    {ℓ : Loc} (hJ : J (C, ℓ)) :
    aliveD u ∗ coversF (GF := GF) u (insert e.atom d₁) ∗ NvJ J₀ n u (.life (.edit C P) e κ) ℓ ⊢
      upd (interp := interpI) (NvJ J n u C ℓ) := by
  iintro ⟨#Ha, #He, HN⟩
  ihave HN := (nvJ_unfold (GF := GF) (J := J₀) (n := n) (u := u) (σ := .life (.edit C P) e κ) (ℓ := ℓ)).1 $$ HN
  icases HN with ⟨%t₀, %d, %c, %f, %g, %⟨hg, -⟩, #Hf, #Hc, HS, HW⟩
  ihave ⟨%he, HS⟩ := (pure_keep (strip_edit_mem (GF := GF) (g := g) (C := C) (P := P) (κ := κ) (e := e) (ℓ := ℓ))) $$ HS
  obtain ⟨m, he⟩ := he
  ihave #Had := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha Hc]
  · isplitl []; iexact Ha; iexact Hc
  ihave #Hae := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Ha He]
  · isplitl []; iexact Ha; iexact He
  ihave #Hal := (aliveD_alive (GF := GF) (C := LCode Loc K B) (Finset.mem_insert_self e.atom d₁)) $$ Hae
  have hci : coversF u d ∗ coversF u (insert e.atom d₁) ⊢@{T} coversF u (insert e.atom d) := coversF_insert
  ihave #Hc' := hci $$ [Hc He]
  · isplitl []; iexact Hc; iexact He
  ispecialize HW $$ HS
  iapply (nvJ_jump (GF := GF) (t := e) (k := (C, ℓ)) hJ)
  isplitl []; iexact Ha
  isplitl [HW]; iexact HW
  iintro HR
  have hl := IslandsIdx.fz_key (GF := GF) (interp := interpI) (n := n) (s := t₀) (d := d) (c := c) (K := .rdI n) (hg he) rfl
  simp only [Cap.tok] at hl
  imod hl $$ [HR Hal Had Hf]
    with ⟨HR, %ft, #Hz⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hal; isplitl []; iexact Had; iexact Hf
  imodintro
  isplitl [HR]; iexact HR
  iexists insert e.atom d, ft
  isplitl []; iexact Hz; iexact Hc'

theorem nvJ_stay {J : LCode Loc K B → Prop} {n : Nat} {u : Finset Atom} {Zs : SLog Loc K B} {Ds : List Atom}
    {c : Share CAtom K B × Loc} {W : Share CAtom K B} (h : Res (finOf Zs) (· ∈ Ds) c W) (hn : NoClaimTop c.1 W) :
    aliveD u ∗ evLog (GF := GF) Zs Ds ∗ NvJ J n u c.1 c.2 ⊢ upd (interp := interpI)
      iprop(∃ σ, ⌜Res (finOf Zs) (· ∈ Ds) (σ, c.2) W ∧ NoClaimTop σ W⌝ ∧ NvJ J n u σ c.2) := by
  iintro ⟨-, -, HN⟩
  imodintro
  iexists c.1
  isplit
  · ipureintro; exact ⟨h, hn⟩
  · iexact HN

/-- Dead claims at the position crossed; each island entered there has its seat at the position. -/
theorem nvJ_norm {J : LCode Loc K B → Prop} {n : Nat} {u : Finset Atom} {Zs : SLog Loc K B} {Ds : List Atom} :
    ∀ {c : Share CAtom K B × Loc} {W : Share CAtom K B}, Res (finOf Zs) (· ∈ Ds) c W →
    (∀ c' : LCode Loc K B, c'.2 = c.2 → J c') →
    aliveD u ∗ evLog (GF := GF) Zs Ds ∗ NvJ J n u c.1 c.2 ⊢ upd (interp := interpI)
      iprop(∃ σ, ⌜Res (finOf Zs) (· ∈ Ds) (σ, c.2) W ∧ NoClaimTop σ W⌝ ∧ NvJ J n u σ c.2) := by
  intro c W h
  have h₂ := h
  induction h with
  | @claim t P R₁ c' ℓ hd hc hl _ _ _ ih =>
    subst hl
    intro hJ
    iintro ⟨#Ha, #Hl, HN⟩
    imod (nvJ_claim (GF := GF) (n := n) (u := u) (P := P) (ℓ := c'.2) hd hc (hJ c' rfl)) $$ [Ha Hl HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    iapply (ih (by assumption) hJ)
    isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
  | keep => exact fun _ => nvJ_stay h₂ fun _ _ e => e
  | _ => exact fun _ => nvJ_stay h₂ fun _ _ e => by cases e


/-- The tolerant path induction: the reader reaches the place with `OkJ` at the island at hand. -/
theorem navJ_sub [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {Zs : SLog Loc K B} {Ds : List Atom}
    {S : Mem.St GF} :
    ∀ {p : Bool} {c : Share CAtom K B × Loc} {π : List SubStep} {d₀ : Finset Atom} {c₀ : Share CAtom K B × Loc},
    SubP (· ∈ Ds) p c π d₀ c₀ → ∀ σ, Res (finOf Zs) (· ∈ Ds) (σ, c.2) c.1 →
    aliveD u ∗ evLog (GF := GF) Zs Ds ∗ coversF (GF := GF) u d₀ ∗ liftI (Mem.state S) ∗
      NvJ (GF := GF) (OkJ (Val := Val) S p c.2) n u σ c.2 ⊢ upd (interp := interpI)
      iprop(∃ r_c, ⌜Res (finOf Zs) (· ∈ Ds) (r_c, c₀.2) c₀.1⌝ ∧
        (liftI (Mem.state S) ∗ NvJ (GF := GF) (OkJ (Val := Val) S false c₀.2) n u r_c c₀.2)) := by
  intro p c π d₀ c₀ hs
  induction hs with
  | here =>
    intro σ h
    iintro ⟨#Ha, #Hl, -, Hs, HN⟩
    imod (nvJ_norm (GF := GF) (n := n) (u := u) (J := OkJ (Val := Val) S false _) h okJ_here) $$ [Ha Hl HN] with ⟨%σ', %⟨h', -⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    imodintro
    iexists σ'
    isplit
    · ipureintro; exact h'
    isplitl [Hs]; iexact Hs; iexact HN
  | @fld σs ℓ i π d c₀ hi _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, Hs, HN⟩
    imod (nvJ_norm (GF := GF) (n := n) (u := u) (J := OkJ (Val := Val) S false _) h okJ_here) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨ρs, rfl, hρ⟩ := ResF.step_tuple h' hn
    obtain ⟨hi', hr⟩ := hρ _ hi
    ihave ⟨%hrd, Hs, HN⟩ := (nvJ_obs (GF := GF) (S := S) (φ := ∃ v : Val, Mem.reads S (LocGeom.field ℓ i) v)
      (exposeX_tuple (GF := GF) (σs := ρs) (ℓ := ℓ))
      (Mem.node_reads.trans (pure_mono fun ⟨_, hl, hr⟩ => ⟨_, Mem.reads_field (hl ▸ hi') hr⟩))) $$ [Hs HN]
    · isplitl [Hs]; iexact Hs; iexact HN
    ihave HN := (nvJ_lens (GF := GF) (lens_tuple (GF := GF) (ℓ := ℓ) hi')) $$ HN
    ihave HN := (nvJ_mono (GF := GF) (n := n) (u := u) (σ := ρs[i]) (ℓ := LocGeom.field ℓ i) (J := OkJ (Val := Val) S false ℓ) (J' := OkJ (Val := Val) S false (LocGeom.field ℓ i)) (fun c _ => okJ_read hrd c)) $$ HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; isplitl [Hs]; iexact Hs; iexact HN
  | @pin p σ₀ y ℓ π d c₀ _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, Hs, HN⟩
    imod (nvJ_norm (GF := GF) (n := n) (u := u) (J := OkJ (Val := Val) S p _) h okJ_here) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨σ₁, rfl, hr⟩ := ResF.step_pin h' hn
    ihave HN := (nvJ_lens (GF := GF) (lens_pin (GF := GF) (σ := σ₁) (y := y) (ℓ := ℓ))) $$ HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; isplitl [Hs]; iexact Hs; iexact HN
  | @cfld σs b m ℓ i π d c₀ hi _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, Hs, HN⟩
    imod (nvJ_norm (GF := GF) (n := n) (u := u) (J := OkJ (Val := Val) S false _) h okJ_here) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨ρs, rfl, hρ⟩ := ResF.step_con h' hn
    obtain ⟨hi', hr⟩ := hρ _ hi
    ihave ⟨%hrd, Hs, HN⟩ := (nvJ_obs (GF := GF) (S := S) (φ := ∃ v : Val, Mem.reads S (LocGeom.cfield ℓ m i) v)
      (exposeX_con (GF := GF) (σs := ρs) (b := b) (m := m) (ℓ := ℓ))
      (Mem.cnode_reads.trans (pure_mono fun ⟨_, _, hl, hc, hr⟩ => ⟨_, Mem.reads_cfield (hl ▸ hi') hc hr⟩))) $$ [Hs HN]
    · isplitl [Hs]; iexact Hs; iexact HN
    ihave HN := (nvJ_lens (GF := GF) (lens_con (GF := GF) (b := b) (m := m) (ℓ := ℓ) hi')) $$ HN
    ihave HN := (nvJ_mono (GF := GF) (n := n) (u := u) (σ := ρs[i]) (ℓ := LocGeom.cfield ℓ m i) (J := OkJ (Val := Val) S false ℓ) (J' := OkJ (Val := Val) S false (LocGeom.cfield ℓ m i)) (fun c _ => okJ_read hrd c)) $$ HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; isplitl [Hs]; iexact Hs; iexact HN
  | @deref σ₀ b y ℓ ℓ' π d c₀ hy _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, Hs, HN⟩
    imod (nvJ_norm (GF := GF) (n := n) (u := u) (J := OkJ (Val := Val) S false _) h okJ_here) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨X_c, rfl, hr⟩ := ResF.step_ptr hy h' hn
    cases hb : Leaf.isRef (K := K) b with
    | false =>
      ihave ⟨%hrd, Hs, HN⟩ := (nvJ_obs (GF := GF) (S := S) (φ := ∃ v : Val, Mem.reads S ℓ' v)
        (exposeX_blk (GF := GF) (σ := X_c) (ℓ := ℓ) hb hy) Mem.blk_reads) $$ [Hs HN]
      · isplitl [Hs]; iexact Hs; iexact HN
      ihave HN := (nvJ_lens (GF := GF) (lens_ptr (GF := GF) (σ := X_c) (b := b) (ℓ := ℓ) hy)) $$ HN
      ihave HN := (nvJ_mono (GF := GF) (n := n) (u := u) (σ := X_c) (ℓ := ℓ') (J := OkJ (Val := Val) S false ℓ) (J' := OkJ (Val := Val) S (Leaf.isRef (K := K) b) ℓ')
        (fun c _ => okJ_read hrd c)) $$ HN
      iapply (ih _ hr)
      isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; isplitl [Hs]; iexact Hs; iexact HN
    | true =>
      ihave HN := (nvJ_lens (GF := GF) (lens_ptr (GF := GF) (σ := X_c) (b := b) (ℓ := ℓ) hy)) $$ HN
      ihave HN := (nvJ_mono (GF := GF) (n := n) (u := u) (σ := X_c) (ℓ := ℓ') (J := OkJ (Val := Val) S false ℓ) (J' := OkJ (Val := Val) S (Leaf.isRef (K := K) b) ℓ')
        (fun c _ => by rw [hb]; exact okJ_true c)) $$ HN
      iapply (ih _ hr)
      isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; isplitl [Hs]; iexact Hs; iexact HN
  | @shw p s X₀ ℓ π d c₀ _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, Hs, HN⟩
    imod (nvJ_norm (GF := GF) (n := n) (u := u) (J := OkJ (Val := Val) S p _) h okJ_here) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨X, rfl, hr⟩ := ResF.step_show h' hn
    imod (nvJ_show (GF := GF) (Val := Val) (n := n) (u := u) (s := s) (X := X) (ℓ := ℓ)
      (J := OkJ (Val := Val) S p ℓ) (fun _ => .inl rfl)) $$ [Ha HN] with HN
    · isplitl []; iexact Ha; iexact HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; isplitl [Hs]; iexact Hs; iexact HN
  | @content p C P κ e ℓ π d c₀ hne _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, Hs, HN⟩
    imod (nvJ_norm (GF := GF) (n := n) (u := u) (J := OkJ (Val := Val) S p _) h okJ_here) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨C_c, rfl, hr⟩ := ResF.head_edit h' hn hne
    imod (nvJ_key (GF := GF) (n := n) (u := u) (d₁ := d) (C := C_c) (P := P) (κ := κ) (e := e) (ℓ := ℓ)
      (J := OkJ (Val := Val) S false ℓ) (fun _ => .inl rfl)) $$ [Ha Hc HN] with HN
    · isplitl []; iexact Ha; isplitl []; iexact Hc; iexact HN
    have hc' : coversF u (insert e.atom d) ⊢@{T} coversF u d := coversF_sub (Finset.subset_insert _ _)
    ihave #Hc' := hc' $$ Hc
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc'; isplitl [Hs]; iexact Hs; iexact HN
  | @cont C P κ e ℓ π d c₀ _ _ ih =>
    intro σ h
    iintro ⟨#Ha, #Hl, #Hc, Hs, HN⟩
    imod (nvJ_norm (GF := GF) (n := n) (u := u) (J := OkJ (Val := Val) S false _) h okJ_here) $$ [Ha Hl HN] with ⟨%σ', %⟨h', hn⟩, HN⟩
    · isplitl []; iexact Ha; isplitl []; iexact Hl; iexact HN
    obtain ⟨C_c, κ_c, rfl, hr⟩ := ResF.step_cont h' hn
    ihave HN := (nvJ_lens (GF := GF) (lens_cont (GF := GF) (C := C_c) (P := P) (κ := κ_c) (e := e) (ℓ := ℓ))) $$ HN
    iapply (ih _ hr)
    isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hc; isplitl [Hs]; iexact Hs; iexact HN

/-- (NAV) along `CertAt⁺ₙ`, ending with the island at hand: its seat is the place, or the place is read. -/
theorem navJ [RdrSwitch GF Loc Val K B interpI] {n : Nat} {u : Finset Atom} {ℓ : Loc} {r : Share CAtom K B}
    {S : Mem.St GF} :
    IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ aliveD u ∗ CertAtRN (interp := interpI) n u ℓ r ∗
      liftI (Mem.state S) ⊢
      upd (interp := interpI) iprop(∃ (t : Slot) (d : Finset Atom) (c : LCode Loc K B)
        (f : Finset (Islands2.End (LCode Loc K B))),
        ⌜c.2 = ℓ ∨ ∃ v : Val, Mem.reads S ℓ v⌝ ∧
          (liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ coversF (GF := GF) u d ∗
            liftI (Mem.state S) ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n)) := by
  unfold CertAtRN CertAtG
  iintro ⟨HR, #Ha, ⟨%r₀, %m, %q, %f, %Zs, %Ds, %d₀, %⟨hm, hR⟩, #Hr, #Hc, #Hl⟩, Hs⟩
  obtain rfl := hm n rfl
  obtain ⟨W, π, hW, hs⟩ := hR
  have hz : (liftI (IslandsIdxTok.FzRoot (GF := GF) (interp := interpI) m r₀ q f) : T) ⊢
      liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) m r₀ {r₀.atom} q f) :=
    liftI_mono (IslandsIdx.root_cert (interp := interpI))
  ihave #Hz := hz $$ Hr
  have hc₀ : coversF u (insert r₀.atom d₀) ⊢@{T} coversF u {r₀.atom} := coversF_sub (by simp)
  have hd₀ : coversF u (insert r₀.atom d₀) ⊢@{T} coversF u d₀ := coversF_sub (Finset.subset_insert _ _)
  ihave #Hc₀ := hc₀ $$ Hc
  ihave #Hd₀ := hd₀ $$ Hc
  imod (IslandsIdx.isl_open (GF := GF) (interp := interpI) (n := m) (t := r₀) (u := u) (c := q) (f := f)) $$ [HR Ha Hz Hc₀]
    with ⟨HS, HB⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; unfold FzN; iexists {r₀.atom}; isplitl []; iexact Hz; iexact Hc₀
  imod (navJ_sub (GF := GF) (Val := Val) (S := S) (n := m) (u := u) hs q.1 hW) $$ [Ha Hl Hd₀ Hs HS HB]
    with ⟨%r_c, %-, Hs, HN⟩
  · isplitl []; iexact Ha; isplitl []; iexact Hl; isplitl []; iexact Hd₀; isplitl [Hs]; iexact Hs
    iapply (nvJ_unfold (GF := GF) (J := OkJ (Val := Val) S false q.2) (n := m) (u := u) (σ := q.1) (ℓ := q.2)).2
    iexists r₀, {r₀.atom}, q, f, f
    isplit
    · ipureintro; exact ⟨subset_rfl, fun _ => .inl rfl⟩
    isplitl []; iexact Hz; isplitl []; iexact Hc₀; isplitl [HS]; iexact HS; iexact HB
  ihave HN := (nvJ_unfold (GF := GF) (J := OkJ (Val := Val) S false ℓ) (n := m) (u := u) (σ := r_c) (ℓ := ℓ)).1 $$ HN
  icases HN with ⟨%t, %d, %c, %f₁, %g, %⟨-, hok⟩, #Hf, #Hc', HS, HW⟩
  ispecialize HW $$ HS
  imod HW with HR
  imodintro
  iexists t, d, c, f₁
  isplit
  · ipureintro; exact hok rfl
  isplitl []; iexact Hf
  isplitl []; iexact Hc'
  isplitl [Hs]; iexact Hs
  iexact HR

end Nav

section B10

variable [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]
  [IslandsIdx GF (LCode Loc K B) interpI] [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsG.lvl_persistent

instance shrDR_affineR {n? : Option Nat} {U : Share CAtom K B} {u : Finset Atom} {ℓ : Loc} :
    Affine (shrDR (GF := GF) (interp := interpI) n? U u ℓ) := by unfold shrDR; infer_instance

theorem shrI_enterR [RdrSwitch GF Loc Val K B interpI] {U : Share CAtom K B} {a : Atom} {ℓ : Loc} :
    alive a ∗ RawI.shrI (GF := GF) U a ℓ ⊢@{T} shrDR (interp := interpI) none U {a} ℓ := by
  rw [← shrD_switch (GF := GF) (Val := Val) (interp := interpI)]
  unfold RawI.shrI RawI.shrZ
  exact sep_or_left.1.trans (or_elim ((sep_comm.1.trans dead_alive).trans false_elim) sep_elim_right)

theorem cl_pure_outR {w : World} {p : Prop} {X : T} : ClI w iprop(⌜p⌝ ∧ X) ⊢ ⌜p⌝ ∗ ClI w X := by
  have h1 : iprop(⌜p⌝ ∧ X) ⊢@{T} ∃ Q, ⌜p ∧ Q = X⌝ ∧ Q :=
    pure_elim_left fun hp => (and_intro (pure_intro ⟨hp, rfl⟩) .rfl).trans
      (exists_intro (Ψ := fun Q => iprop(⌜p ∧ Q = X⌝ ∧ Q)) X)
  refine (IslandsG.cl_mono h1).trans (IslandsG.cl_existsP.trans (exists_elim fun Q => pure_elim_left fun ⟨hp, e⟩ => ?_))
  subst e
  exact emp_sep.2.trans (sep_mono_left (pure_intro hp))

theorem alive_aliveDS {a : Atom} : alive a ⊢@{T} aliveD {a} := now_mono fun _ h b hb => by
  rw [Finset.mem_singleton] at hb; subst hb; exact h

theorem quietAbove_of_noBusyR {l : ℚ} {x : Loc} {P : T} (h : NoBusy P) : P ⊢@{T} quietAbove l x P :=
  h.trans ((quietBy_of_only (φ := fun _ : Loc => False) (g := none)).trans
    (quietBy_quietAbove (φ := fun _ : Loc => False) (g := none) id (fun _ h => by cases h)))

/-- B10 inside the closure: the judgement's token returned, the place read or the island at hand seated there. -/
theorem shr_stepR [RdrSwitch GF Loc Val K B interpI] {S : Mem.St GF} {U : Share CAtom K B} {a : Atom} {ℓ : Loc}
    {R : T} {n : Nat} :
    liftI (Mem.state S) ∗ iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
      (alive a ∗ RawI.shrI (GF := GF) U a ℓ) ∗ R) ⊢
      upd (interp := interpI) iprop(∃ (t : Slot) (d : Finset Atom) (c : LCode Loc K B)
        (f : Finset (Islands2.End (LCode Loc K B))),
        ⌜c.2 = ℓ ∨ ∃ v : Val, Mem.reads S ℓ v⌝ ∧ (liftI (Mem.state S) ∗
          ((IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
            liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ aliveD d) ∗
          ((alive a ∗ RawI.shrI (GF := GF) U a ℓ) ∗ R)))) := by
  have hb := ref_bound (GF := GF) (interp := interpI) (Kc := .rdI n) (U := U) (u := {a}) (ℓ := ℓ)
    (n := n) ⟨rfl, rfl⟩
  simp only [Cap.tok] at hb
  have hD : shrDR (interp := interpI) (some n) U {a} ℓ ⊢@{T} ∃ r, CertAtRN (interp := interpI) n {a} ℓ r := by
    unfold shrDR; exact exists_mono fun _ => sep_elim_left
  iintro ⟨Hs, HR, ⟨#Ha, #HSh⟩, HQ⟩
  ihave #Hu := (alive_aliveDS (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a)) $$ Ha
  ihave #HD := (shrI_enterR (GF := GF) (Val := Val) (U := U) (a := a) (ℓ := ℓ)) $$ [Ha HSh]
  · isplitl []; iexact Ha; iexact HSh
  imod hb $$ [HR Hu HD] with ⟨HR, HD'⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hu; iexact HD
  ihave ⟨%r, #Hc⟩ := hD $$ HD'
  imod (navJ (GF := GF) (Val := Val) (n := n) (u := {a}) (ℓ := ℓ) (r := r) (S := S)) $$ [HR Hu Hc Hs]
    with ⟨%t, %d, %c, %f, %hφ, #Hf, #Hcv, Hs, HR⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Hu; isplitl []; iexact Hc; iexact Hs
  ihave #Hd := (aliveD_covers (GF := GF) (C := LCode Loc K B)) $$ [Hu Hcv]
  · isplitl []; iexact Hu; iexact Hcv
  imodintro
  iexists t, d, c, f
  isplit
  · ipureintro; exact hφ
  isplitl [Hs]; iexact Hs
  isplitl [HR]
  · isplitl [HR]; iexact HR; isplitl []; iexact Hf; iexact Hd
  isplitl []
  · isplitl []; iexact Ha; iexact HSh
  iexact HQ

/-- **B10**, the twin of `shr_readsI` (`Sem/ShrReadsLoc.lean:24`) on the new reader, `RdI` read as `∃ n, RdI n`. -/
theorem shr_readsR [RdrSwitch GF Loc Val K B interpI] {w : World} {S : Mem.St GF} {U : Share CAtom K B}
    {a : Atom} {ℓ : Loc} {R : T} (hR : NoBusy R) :
    ClI w iprop((∃ n, IslandsIdxTok.RdI (GF := GF) (interp := interpI) n) ∗ (alive a ∗ RawI.shrI U a ℓ) ∗ R) ∗
        Mem.state S ⊢
      |==> (⌜∃ v, Mem.reads S ℓ v⌝ ∗
        ClI w iprop((∃ n, IslandsIdxTok.RdI (GF := GF) (interp := interpI) n) ∗ (alive a ∗ RawI.shrI U a ℓ) ∗ R) ∗
        Mem.state S) := by
  have hin : iprop((∃ n, IslandsIdxTok.RdI (GF := GF) (interp := interpI) n) ∗ (alive a ∗ RawI.shrI U a ℓ) ∗ R) ⊢@{T}
      ∃ n, iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ (alive a ∗ RawI.shrI U a ℓ) ∗ R) := by
    iintro ⟨⟨%n, HR⟩, HQ⟩; iexists n; isplitl [HR]; iexact HR; iexact HQ
  have hout : ∀ (n : Nat) (t : Slot) (d : Finset Atom) (c : LCode Loc K B) (f : Finset (Islands2.End (LCode Loc K B))),
      iprop((IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ aliveD d) ∗
        ((alive a ∗ RawI.shrI (GF := GF) U a ℓ) ∗ R)) ⊢@{T}
      iprop((∃ n, IslandsIdxTok.RdI (GF := GF) (interp := interpI) n) ∗ (alive a ∗ RawI.shrI U a ℓ) ∗ R) := by
    intro n t d c f
    iintro ⟨⟨HR, -, -⟩, HQ⟩; isplitl [HR]; iexists n; iexact HR; iexact HQ
  iintro ⟨HC, HS⟩
  ihave HC := IslandsG.cl_mono (interp := interpI) hin $$ HC
  ihave ⟨%n, HC⟩ := IslandsI.cl_exists (interp := interpI) $$ HC
  ihave HC := (IslandsG.cl_embed (interp := interpI) (R := Mem.state S)).2 $$ [HS HC]
  · isplitl [HS]; iexact HS; iexact HC
  ihave HC := IslandsG.cl_mono (interp := interpI) (shr_stepR (GF := GF) (Val := Val) (S := S) (U := U) (a := a)
    (ℓ := ℓ) (R := R) (n := n)) $$ HC
  imod IslandsG.run (interp := interpI) $$ HC with HC
  ihave ⟨%t, HC⟩ := IslandsI.cl_exists (interp := interpI) $$ HC
  ihave ⟨%d, HC⟩ := IslandsI.cl_exists (interp := interpI) $$ HC
  ihave ⟨%c, HC⟩ := IslandsI.cl_exists (interp := interpI) $$ HC
  ihave ⟨%f, HC⟩ := IslandsI.cl_exists (interp := interpI) $$ HC
  ihave ⟨%hφ, HC⟩ := cl_pure_outR $$ HC
  ihave ⟨HS, HC⟩ := (IslandsG.cl_embed (interp := interpI)).1 $$ HC
  rcases hφ with hℓ | hr
  · have hnb : NoBusy (GF := GF) (Loc := Loc) (K := K) (B := B) iprop((IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ aliveD d) ∗
        ((alive a ∗ RawI.shrI (GF := GF) U a ℓ) ∗ R)) :=
      RawI.noBusy_sep (RawI.noBusy_sep (IslandsIdxTok.rdI_nobusy n) (RawI.noBusy_sep RawI.noBusy_liftI RawI.noBusy_affine))
        (RawI.noBusy_sep (RawI.noBusy_sep RawI.noBusy_affine RawI.noBusy_affine) hR)
    ihave HC := IslandsG.cl_mono (interp := interpI) (Q := upd (interp := interpI) iprop(∃ (l : ℚ) (p' : LCode Loc K B),
        liftI (IslandsTok.LvlR (GF := GF) t l p') ∗ ((IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
          liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ aliveD d) ∗
          ((alive a ∗ RawI.shrI (GF := GF) U a ℓ) ∗ R)))) (by
      iintro ⟨⟨HR, #Hf, #Hd⟩, HQ⟩
      ihave H := (IslandsIdx.fz_lvl (interp := interpI) (n := n) (t := t) (d := d) (c := c) (f := f)) $$ [Hd Hf]
      · isplitl []; iexact Hd; iexact Hf
      imod H with ⟨%l, %p', #Hl⟩
      imodintro
      iexists l, p'
      isplitl []; iexact Hl
      isplitl [HR]
      · isplitl [HR]; iexact HR; isplitl []; iexact Hf; iexact Hd
      iexact HQ) $$ HC
    imod IslandsG.run (interp := interpI) $$ HC with HC
    ihave ⟨%l, HC⟩ := IslandsI.cl_exists (interp := interpI) $$ HC
    ihave ⟨%p', HC⟩ := IslandsI.cl_exists (interp := interpI) $$ HC
    ihave ⟨#Hl, HC⟩ := (IslandsG.cl_embed (interp := interpI)).1 $$ HC
    ihave HC := IslandsG.cl_mono (interp := interpI) (quietAbove_of_noBusyR (l := l) (x := c.2) hnb) $$ HC
    have hl : ClI w (quietAbove l c.2 iprop((IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
          liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ aliveD d) ∗
          ((alive a ∗ RawI.shrI (GF := GF) U a ℓ) ∗ R))) ∗ Mem.state S ∗ IslandsTok.LvlR t l p' ⊢
        |==> (⌜∃ v : Val, Mem.reads S c.2 v⌝ ∗ ClI w (quietAbove l c.2 iprop((IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
          liftI (IslandsIdxTok.FzRN (GF := GF) (interp := interpI) n t d c f) ∗ aliveD d) ∗
          ((alive a ∗ RawI.shrI (GF := GF) U a ℓ) ∗ R))) ∗ Mem.state S) :=
      IslandsIdx.seat_live_fz (interp := interpI) (n := n) (K := .rdI n) (P := iprop((alive a ∗ RawI.shrI (GF := GF) U a ℓ) ∗ R)) (w := w) (t := t) (d := d) (c := c) (p' := p') (f := f)
        (l := l) (S := S) rfl
    ihave H := hl $$ [HC HS Hl]
    · isplitl [HC]; iexact HC; isplitl [HS]; iexact HS; iexact Hl
    imod H with ⟨%hr, HC, HS⟩
    imodintro
    isplitl []
    · ipureintro; rw [← hℓ]; exact hr
    isplitl [HC]
    · iapply (IslandsG.cl_mono (interp := interpI) (RawI.quietAbove_elim.trans (hout n t d c f))); iexact HC
    · iexact HS
  · imodintro
    isplitl []
    · ipureintro; exact hr
    isplitl [HC]
    · iapply (IslandsG.cl_mono (interp := interpI) (hout n t d c f)); iexact HC
    · iexact HS

end B10

end BorrowCheck.BL.ResCore
