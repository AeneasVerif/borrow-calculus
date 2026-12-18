module

public import BorrowCheck.BL.Sem.LdWalkNPLoc
public import BorrowCheck.BL.Sem.LdNormHLoc
public import BorrowCheck.BL.Sem.LdHeadLLoc
public import BorrowCheck.BL.Sem.LdFreshNowLoc

@[expose] public noncomputable section

/-! L4, located: the segmented walk on resources. Each `TyCLS` node normalises its code over the head spine; the
    spine is peeled (pins, dead-owner wraps), a live lender crossed by a bracket whose content is normalised through
    live lenders (`normSLA`), and the node's end handled by its row. The order side is `ResN` on unfoldings. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore
open Worlds (dead)

section Res

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [IslandsOpenTriv GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsFin GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsIdxW GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI]
  [IslandsIdxA GF (LCode Loc K B) interpI] [IslandsIdxUA GF (LCode Loc K B) interpI]
  [IslandsIdxLA GF (LCode Loc K B) interpI]
  {St : Mem.St GF} {w : World} {b : CAtom} {kt : Share CAtom K B} {r : Bool} {p : List WStep}
  {τ τ' : Share CAtom K B}

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] IslandsG.fin_persistent Classical.propDecidable

abbrev WOutN (St : Mem.St GF) (w : World) (b : CAtom) (kt τ' : Share CAtom K B) (Zs : SLog Loc K B) (Ds : List Atom)
    (σ : Share CAtom K B) (ℓ : Loc) (p : List WStep) (R τ : Share CAtom K B) (g : Option ℚ) (S : List Slot) : T :=
  iprop(∃ (Zs' : SLog Loc K B) (Ds' : List Atom) (σ' R' ρ : Share CAtom K B) (ℓb : Loc),
    ⌜Zs ⊆ Zs' ∧ Ds ⊆ Ds' ∧ (∀ m ∈ Ds', m ∈ w.dead) ∧ FunL (finOf Zs') ∧
      ResCore.same (finOf Zs') (· ∈ Ds') (σ, ℓ) (σ', ℓ) ∧ ResCore.Res (finOf Zs') (· ∈ Ds') (σ', ℓ) R' ∧
      ResN b w R τ R' τ' ∧ LeF LeHf w ρ kt ∧ MLeads St ℓ p ℓb ∧ σ'.isNone = false ∧
      (σ.RefPointee = true → σ'.RefPointee = true)⌝ ∧
    (evLog Zs' Ds' ∗ TokT (Val := Val) St S ∗ PosR g σ' ℓ ∗ shrI ρ b.atom ℓb))

/-- The walk's statement at a code, under a side condition `pre`, at every unfolding below the node's type. -/
def WK (St : Mem.St GF) (w : World) (b : CAtom) (kt : Share CAtom K B) (r : Bool) (p : List WStep)
    (τ τ' : Share CAtom K B) (pre : Prop) (σ : Share CAtom K B) (ℓ : Loc) : Prop :=
  ∀ (R : Share CAtom K B) (Zs : SLog Loc K B) (Ds : List Atom) (g : Option ℚ) (S : List Slot),
    pre → FunL (finOf Zs) → ResCore.Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R → (∀ m ∈ Ds, m ∈ w.dead) →
    LeF LeHf w R τ → SolidLe w R τ → (r = true → σ.RefPointee = true) →
    now (· = w) ∗ evLog Zs Ds ∗ TokT (Val := Val) St S ∗ PosR g σ ℓ ⊢@{T}
      upd (WOutN (GF := GF) (Val := Val) St w b kt τ' Zs Ds σ ℓ p R τ g S)

theorem leF_lower {R₀ R : Share CAtom K B} (h : w ⊩ R₀ ≤ₕ R) (hF : LeF LeHf w R τ) : LeF LeHf w R₀ τ :=
  leFz_trans (fun _ _ _ _ => leHf_trans) (leHf_leF h) hF

include Val in
theorem evLog_ext1 {Zs : SLog Loc K B} {Ds : List Atom} {m : Atom} (h : m ∈ w.dead) :
    now (· = w) ∗ evLog Zs Ds ⊢@{T} evLog Zs (Ds ++ [m]) := by
  have e : deadsAt [m] w = [m] := by simp [deadsAt, h]
  have h1 := evLog_of_now (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w) (A := [m])
  rw [e] at h1
  exact (sep_mono_left h1).trans (sep_comm.1.trans (evLog_app_nil (GF := GF) (Loc := Loc) (K := K) (B := B)))

include Val in
theorem alive_of_at {a : Atom} (h : a ∉ w.dead) : now (· = w) ⊢@{T} alive a :=
  now_mono fun _ e => e ▸ h

theorem openable_of_at {a : Atom} (h : a ∉ w.dead) (hh : a ∉ w.hid) : now (· = w) ⊢@{T} openable a :=
  now_mono fun _ e => e ▸ ⟨h, hh⟩

theorem rowN_pin {pre pre' : Prop} {y : Nat} {σ : Share CAtom K B} {ℓ : Loc} (hpre : pre → pre')
    (ih : WK (GF := GF) (Val := Val) St w b kt r p τ τ' pre' σ ℓ) :
    WK (GF := GF) (Val := Val) St w b kt r p τ τ' pre (.pin y σ) ℓ := by
  intro R Zs Ds g S hp hf hR hd hF hS hr
  obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_pin hR
  have hdec : PosR g (.pin y σ) ℓ ⊢@{T} ⌜Mem.addr GF ℓ = y⌝ ∧ PosR g σ ℓ := by
    cases g with
    | none => exact (show rawI (.pin y σ) ℓ ⊢@{T} ⌜Mem.addr GF ℓ = y⌝ ∧ rawI σ ℓ by rw [rawI_pin])
    | some l => exact seatR_pin_dec
  have hmk : ∀ σ' : Share CAtom K B, Mem.addr GF ℓ = y → PosR g σ' ℓ ⊢@{T} PosR g (.pin y σ') ℓ := by
    intro σ' hy
    cases g with
    | none => exact (and_intro (pure_intro hy) .rfl).trans rawI_pin_intro
    | some l => exact seatR_pin_mk hy
  iintro ⟨#Hw, #HE, HT, HP⟩
  ihave ⟨%hy, HP⟩ := hdec $$ HP
  imod (ih ρ Zs Ds g S (hpre hp) hf hρ hd (leF_lower leHf_pin hF) hS.pin
    (fun h => by simpa [Share.RefPointee] using hr h)) $$ [HT HP]
    with ⟨%Zs', %Ds', %σ', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, hnn, hrp⟩, #HE', HT, HP, HZ⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HT]; iexact HT; iexact HP
  imodintro
  iexists Zs', Ds', .pin y σ', .pin y R', ρb, ℓb
  isplit
  · ipureintro
    exact ⟨hz, hd', hdd, hfun, ResCore.same_pin hsm, .pin hR', hN.pin, hkt, hld, rfl,
      fun h => by simpa [Share.RefPointee] using hrp (by simpa [Share.RefPointee] using h)⟩
  isplitl []; iexact HE'
  isplitl [HT]; iexact HT
  isplitl [HP]
  · iapply (hmk σ' hy); iexact HP
  iexact HZ

theorem res_edit_parts {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {C P κ R : Share CAtom K B}
    {e : Slot} {ℓ : Loc} (h : ResCore.Res L D (.life (.edit C P) e κ, ℓ) R) :
    ∃ R_C R_κ, R = .life (.edit R_C P) e R_κ ∧ ResCore.Res L D (C, ℓ) R_C ∧ ResCore.Res L D (κ, ℓ) R_κ := by
  rcases ResF.inv_edit h with rfl | ⟨R_C, rfl, hC⟩ | ⟨R_C, R_κ, rfl, -, hC, hκ⟩
  · exact ⟨C, κ, rfl, .keep, .keep⟩
  · exact ⟨R_C, κ, rfl, hC, .keep⟩
  · exact ⟨R_C, R_κ, rfl, hC, hκ⟩

theorem rowN_wrap {pre pre' : Prop} {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} (he : dead w e = true)
    (hnn : ∀ L, κ ≠ .none L) (hpre : pre → pre')
    (ih : WK (GF := GF) (Val := Val) St w b kt r p τ τ' pre' κ ℓ) :
    WK (GF := GF) (Val := Val) St w b kt r p τ τ' pre (.life (.edit C P) e κ) ℓ := by
  intro R Zs Ds g S hp hf hR hd hF hS hr
  obtain ⟨R_C, R_κ, rfl, hC, hκ⟩ := res_edit_parts hR
  have heD : e.atom ∈ w.dead := World.dead_iff.1 he
  have hκn : R_κ.isNone = false := by
    cases h : R_κ.isNone
    · rfl
    · have := ResF.none_inv hκ h
      cases κ <;> simp_all [Share.isNone]
  have hrκ : r = true → κ.RefPointee = true := fun h => by
    have := hr h
    cases κ with
    | none L => exact (hnn L rfl).elim
    | _ => simp [Share.RefPointee] at this
  have hκ₁ : ResCore.Res (finOf Zs) (· ∈ Ds ++ [e.atom]) (κ, ℓ) R_κ :=
    ResF.mono (fun _ _ h => h) (fun _ h => List.mem_append_left _ h) hκ
  have hd₁ : ∀ m ∈ Ds ++ [e.atom], m ∈ w.dead := fun m hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact hd m hm
    · simp at hm; exact hm ▸ heD
  have hF' : LeF LeHf w R_κ τ := leF_lower (leHf_edit_dead he (leHf_refl _ _)) hF
  have hfin : ∀ {Zs' : SLog Loc K B} {Ds' : List Atom} {κ' R' : Share CAtom K B}, Zs ⊆ Zs' → Ds ++ [e.atom] ⊆ Ds' →
      ResCore.Res (finOf Zs') (· ∈ Ds') (κ', ℓ) R' →
      ResCore.Res (finOf Zs') (· ∈ Ds') (.life (.edit C P) e κ', ℓ) (.life (.edit R_C P) e R') :=
    fun hz hd' hR' => .editD (hd' (List.mem_append_right _ (List.mem_singleton_self _)))
      (ResF.mono (fun _ _ h => finOf_sub hz h) (fun _ h => hd' (List.mem_append_left _ h)) hC) hR'
  cases g with
  | none =>
    iintro ⟨#Hw, #HE, HT, HP⟩
    ihave #HE₁ := (evLog_ext1 (GF := GF) (Val := Val) (Zs := Zs) (Ds := Ds) heD) $$ [Hw HE]
    · isplitl []; iexact Hw; iexact HE
    ihave #Hd := (ResCore.evLog_dead (GF := GF) (Zs := Zs) (List.mem_append_right Ds (List.mem_singleton_self e.atom)))
      $$ HE₁
    ihave ⟨#HL, HK, HO⟩ := (show PosR none (.life (.edit C P) e κ) ℓ ⊢@{T} liftI (Mem.laid ℓ κ.layout) ∗
      IslandsI.KeyO e ((C, ℓ) : LCode Loc K B) ((P, ℓ) : LCode Loc K B) ∗ ownerK e.atom e P κ ℓ by
        simp only [PosR]; rw [rawI_owner hnn]) $$ HP
    ihave ⟨-, HR⟩ := (ownerK_split (GF := GF) (a := e.atom) (s := e) (P := P) (σ := κ) (ℓ := ℓ)) $$ HO
    ihave HR := (show rawI κ ℓ ⊢@{T} PosR none κ ℓ from .rfl) $$ HR
    imod (ih R_κ Zs (Ds ++ [e.atom]) none S (hpre hp) hf hκ₁ hd₁ hF' (hS.wrap he) hrκ) $$ [HT HR]
      with ⟨%Zs', %Ds', %κ', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, hnn', -⟩, #HE', HT, HR, HZ⟩
    · isplitl []; iexact Hw; isplitl []; iexact HE₁; isplitl [HT]; iexact HT; iexact HR
    have hnn'' : ∀ L, κ' ≠ .none L := fun L h => by subst h; simp [Share.isNone] at hnn'
    have hlay := same_layout hsm
    ihave #HL := (show liftI (Mem.laid ℓ κ.layout) ⊢@{T} liftI (Mem.laid ℓ κ'.layout) by rw [hlay]) $$ HL
    ihave HR := (show PosR none κ' ℓ ⊢@{T} rawI κ' ℓ from .rfl) $$ HR
    imodintro
    iexists Zs', Ds', .life (.edit C P) e κ', .life (.edit R_C P) e R', ρb, ℓb
    isplit
    · ipureintro
      exact ⟨fun _ h => hz h, fun _ h => hd' (List.mem_append_left _ h), hdd, hfun,
        same_editD (hd' (List.mem_append_right _ (List.mem_singleton_self _))) hsm, hfin hz hd' hR',
        hN.wrap he hκn, hkt, hld, rfl, fun h => by
          cases κ with
          | none L => exact (hnn L rfl).elim
          | _ => simp [Share.RefPointee] at h⟩
    isplitl []; iexact HE'
    isplitl [HT]; iexact HT
    isplitl [HK HR]
    · iapply (show †e.atom ∗ liftI (Mem.laid ℓ κ'.layout) ∗ IslandsI.KeyO e ((C, ℓ) : LCode Loc K B)
        ((P, ℓ) : LCode Loc K B) ∗ rawI κ' ℓ ⊢@{T} PosR none (.life (.edit C P) e κ') ℓ from
        rawI_owner_introD (GF := GF) rfl hnn'')
      isplitl []; iexact Hd; isplitl []; iexact HL; isplitl [HK]; iexact HK; iexact HR
    iexact HZ
  | some l =>
    iintro ⟨#Hw, #HE, HT, HP⟩
    ihave #HE₁ := (evLog_ext1 (GF := GF) (Val := Val) (Zs := Zs) (Ds := Ds) heD) $$ [Hw HE]
    · isplitl []; iexact Hw; iexact HE
    ihave #Hd := (ResCore.evLog_dead (GF := GF) (Zs := Zs) (List.mem_append_right Ds (List.mem_singleton_self e.atom)))
      $$ HE₁
    ihave HP := (show PosR (some l) (.life (.edit C P) e κ) ℓ ⊢@{T} SeatR l (.life (.edit C P) e κ) ℓ from .rfl) $$ HP
    ihave ⟨⟨#HL, -, HK⟩, HO⟩ := (seatR_owner_dec' (GF := GF) (l := l) (C := C) (P := P) (σ' := κ) (a := e) (ℓ := ℓ)
      hnn) $$ HP
    ihave HR := (seatK_rawI (GF := GF) (l := l) (a := e.atom) (s := e) (P := P) (σ := κ) (ℓ := ℓ)) $$ HO
    ihave HR := (show SeatR l κ ℓ ⊢@{T} PosR (some l) κ ℓ from .rfl) $$ HR
    imod (ih R_κ Zs (Ds ++ [e.atom]) (some l) S (hpre hp) hf hκ₁ hd₁ hF' (hS.wrap he) hrκ) $$ [HT HR]
      with ⟨%Zs', %Ds', %κ', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, hnn', -⟩, #HE', HT, HR, HZ⟩
    · isplitl []; iexact Hw; isplitl []; iexact HE₁; isplitl [HT]; iexact HT; iexact HR
    have hnn'' : ∀ L, κ' ≠ .none L := fun L h => by subst h; simp [Share.isNone] at hnn'
    have hlay := same_layout hsm
    ihave #HL := (show liftI (Mem.laid ℓ κ.layout) ⊢@{T} liftI (Mem.laid ℓ κ'.layout) by rw [hlay]) $$ HL
    ihave #HG := (show †e.atom ⊢@{T} ownerGuard e.atom κ' by unfold ownerGuard; exact or_intro_l) $$ Hd
    ihave HR := (show PosR (some l) κ' ℓ ⊢@{T} SeatR l κ' ℓ from .rfl) $$ HR
    imodintro
    iexists Zs', Ds', .life (.edit C P) e κ', .life (.edit R_C P) e R', ρb, ℓb
    isplit
    · ipureintro
      exact ⟨fun _ h => hz h, fun _ h => hd' (List.mem_append_left _ h), hdd, hfun,
        same_editD (hd' (List.mem_append_right _ (List.mem_singleton_self _))) hsm, hfin hz hd' hR',
        hN.wrap he hκn, hkt, hld, rfl, fun h => by
          cases κ with
          | none L => exact (hnn L rfl).elim
          | _ => simp [Share.RefPointee] at h⟩
    isplitl []; iexact HE'
    isplitl [HT]; iexact HT
    isplitl [HK HR]
    · iapply (show SeatR l (.life (.edit C P) e κ') ℓ ⊢@{T} PosR (some l) (.life (.edit C P) e κ') ℓ from .rfl)
      iapply (seatR_owner_mk (GF := GF) (l := l) (C := C) (P := P) (σ' := κ') (a := e) (ℓ := ℓ) hnn'')
      isplitl [HK]
      · isplitl []; iexact HL; isplitl []; iexact HG; iexact HK
      iapply (seatK_dead (GF := GF) (l := l) (a := e.atom) (s := e) (P := P) (σ := κ') (ℓ := ℓ))
      isplitl []; iexact Hd; iexact HR
    iexact HZ

/-- A live lender crossed without normalisation (the content's head spine is normal through live lenders). -/
theorem rowN_lendLive {pre pre' : Prop} {s : Slot} {X : Share CAtom K B} {ℓ : Loc} (hs : dead w s = false)
    (hpre : pre → pre') (ih : WK (GF := GF) (Val := Val) St w b kt r p τ τ' pre' X ℓ) :
    WK (GF := GF) (Val := Val) St w b kt r p τ τ' pre (.life .show s X) ℓ := by
  intro R Zs Ds g S hp hf hR hd hF hS hr
  obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_show hR
  have hsa : s.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at hs
  have hrX : r = true → X.RefPointee = true := fun h => absurd (hr h) (by simp [Share.RefPointee])
  iintro ⟨#Hw, #HE, ⟨⟨%n, HW⟩, HSt⟩, HP⟩
  ihave #Ha := (alive_of_at (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) hsa) $$ Hw
  imod (show_open (GF := GF) (Val := Val) (g := g) (s := s) (X := X) (ℓ := ℓ)) $$ HP with ⟨%pk, %p', %l', %hl, HK, #Hl⟩
  imod (IslandsIdxW.show_out (interp := interpI) (n := n) (S := S) (s := s) (c := ((X, ℓ) : LCode Loc K B)) (p := pk)
    (p' := p') (l := l')) $$ [HW HK] with ⟨HS, HH, HW⟩
  · isplitl [HW]; iexact HW; isplitl []; iexact Ha; isplitl [HK]; iexact HK; iexact Hl
  ihave HS := (show SeatedC l' (Islands2.Seat.SeatCodes.seat ((X, ℓ) : LCode Loc K B)) ((X, ℓ) : LCode Loc K B)
    (interpI (X, ℓ)) ⊢@{T} PosR (some l') X ℓ from .rfl) $$ HS
  imod (ih ρ Zs Ds (some l') (s :: S) (hpre hp) hf hρ hd
    (leF_lower (leHf_show_of_le (leHf_refl _ _)) hF) hS.showL hrX) $$ [HS HW HSt]
    with ⟨%Zs', %Ds', %X', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, hnn', -⟩, #HE', ⟨⟨%n', HW⟩, HSt⟩, HS, HZ⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HW HSt]
    · isplitl [HW]; iexists n + 1; iexact HW; iexact HSt
    iexact HS
  ihave HS := (show PosR (some l') X' ℓ ⊢@{T} GuardC l' (Islands2.Seat.SeatCodes.seat ((X, ℓ) : LCode Loc K B))
    ((X', ℓ) : LCode Loc K B) (interpI (X', ℓ)) from seatR_guardR) $$ HS
  imod (IslandsIdxW.show_in (interp := interpI) (n := n') (S := S) (s := s) (c := ((X, ℓ) : LCode Loc K B))
    (c' := (X', ℓ)) (p := pk) (p' := p') (l := l') (Zs := Zs') (Ds := Ds') hsm) $$ [HH HS HW] with ⟨HK, HW⟩
  · isplitl []; iexact HE'; isplitl [HH]; iexact HH; isplitl []; iexact Hl; isplitl [HS]; iexact HS; iexact HW
  imodintro
  iexists Zs', Ds', .life .show s X', .life .show s R', ρb, ℓb
  isplit
  · ipureintro
    exact ⟨hz, hd', hdd, hfun, same_lend hsm, .lend hR', hN.lend, hkt, hld, rfl,
      fun h => absurd h (by simp [Share.RefPointee])⟩
  isplitl []; iexact HE'
  isplitl [HW HSt]
  · isplitl [HW]; iexists n'; iexact HW; iexact HSt
  isplitl [HK]
  · iapply (show_close (GF := GF) (Val := Val) (X := X') (pk := pk) (p' := p') hl); isplitl [HK]; iexact HK; iexact Hl
  iexact HZ

/-- THE BRACKET ROW: a live lender's content checked out, normalised through live lenders with the segment's payload,
    resolved below the content's unfolding, walked through, checked in `same` by composition. -/
theorem rowN_br {pre : Prop} {s : Slot} {X : Share CAtom K B} {ℓ : Loc} (hs : dead w s = false)
    (hT : τ.hollow (dead w) = false)
    (hthru : ∀ X₀ : Share CAtom K B, WK (GF := GF) (Val := Val) St w b kt r p τ τ' (HeadG w true X₀) X₀ ℓ) :
    WK (GF := GF) (Val := Val) St w b kt r p τ τ' pre (.life .show s X) ℓ := by
  intro R Zs Ds g S _ hf hR hd hF hS hr
  have : ∀ (Z : SLog Loc K B) (D : List Atom), Persistent (evLog (GF := GF) Z D : T) := fun _ _ => by
    unfold evLog evFin; infer_instance
  obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_show hR
  have hsa : s.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at hs
  have hrX : r = true → ∀ X₀ : Share CAtom K B, X₀.RefPointee = true := fun h => absurd (hr h) (by simp [Share.RefPointee])
  have hFρ : LeF LeHf w ρ τ := leF_lower (leHf_show_of_le (leHf_refl _ _)) hF
  iintro ⟨#Hw, #HE, ⟨⟨%n, HW⟩, HSt⟩, HP⟩
  ihave #Ha := (alive_of_at (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) hsa) $$ Hw
  imod (show_open (GF := GF) (Val := Val) (g := g) (s := s) (X := X) (ℓ := ℓ)) $$ HP with ⟨%pk, %p', %l', %hl, HK, #Hl⟩
  imod (IslandsIdxW.show_out (interp := interpI) (n := n) (S := S) (s := s) (c := ((X, ℓ) : LCode Loc K B)) (p := pk)
    (p' := p') (l := l')) $$ [HW HK] with ⟨HS, HH, HW⟩
  · isplitl [HW]; iexact HW; isplitl []; iexact Ha; isplitl [HK]; iexact HK; iexact Hl
  ihave HA := (payA_start (GF := GF) (w := w) (τ := τ) hρ hFρ) $$ [Hw HE]
  · isplitl []; iexact Hw; iexact HE
  imod (IslandsIdxLA.normSLA (interp := interpI) (A := PayA (GF := GF) w τ)
    (G₀ := fun v c => HeadG v false c.1) (G := fun v c => HeadG v true c.1)
    (fun l u => rawI_headSUA_split (GF := GF) (Val := Val) hT l) (fun l => rawI_headLA_split (GF := GF) (Val := Val) l)
    (fun l c => by
      obtain ⟨σ₀, ℓ₀⟩ := c
      exact (rawI_seated_celled (GF := GF) (Val := Val) (σ := σ₀) (ℓ := ℓ₀) (l := l) (ℓ' := ℓ₀)).trans and_elim_l)
    (fun L D c c' h => (same_loc h).symm) (n := n + 1) (S := s :: S) (l := l') (u := ((X, ℓ) : LCode Loc K B))
    (c := ((X, ℓ) : LCode Loc K B))) $$ [HW HA HS] with ⟨%c₀, %Zs₁, %Ds₁, %n₁, %h₁, #HE₁, #HG, HA, HS, HW⟩
  · isplitl [HW]; iexact HW; isplitl [HA]; iexact HA; iexact HS
  obtain ⟨X₀, ℓ₀⟩ := c₀
  have e₀ : ℓ₀ = ℓ := (same_loc h₁).symm
  subst e₀
  ihave %hG := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
    (ν := fun v => HeadG v true X₀)) $$ [Hw HG]
  · isplitl []; iexact Hw; iexact HG
  imod (payA_resolve (GF := GF) (Val := Val) (w := w) (τ := τ) (Zs := Zs) (Ds := Ds) (Zs₁ := Zs₁) (Ds₁ := Ds₁) hρ)
    $$ [HA] with ⟨%Zs₂, %Ds₂, %R₀, %⟨hfun₂, hz₂, hd₂, hdd₂, hR₀, hle⟩, #HE₂⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl []; iexact HE₁; iexact HA
  ihave HS := (show SeatedC l' (Islands2.Seat.SeatCodes.seat ((X₀, ℓ₀) : LCode Loc K B)) ((X₀, ℓ₀) : LCode Loc K B)
    (interpI (X₀, ℓ₀)) ⊢@{T} PosR (some l') X₀ ℓ₀ from .rfl) $$ HS
  imod (hthru X₀ R₀ Zs₂ Ds₂ (some l') (s :: S) hG hfun₂ hR₀ hdd₂ (leF_lower (hle w le_rfl) hFρ)
    (hS.showL.left (hle w le_rfl)) (fun h => hrX h X₀)) $$ [HS HW HSt]
    with ⟨%Zs₃, %Ds₃, %X', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, hnn', -⟩, #HE', ⟨⟨%n', HW⟩, HSt⟩, HS, HZ⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE₂; isplitl [HW HSt]
    · isplitl [HW]; iexists n₁; iexact HW; iexact HSt
    iexact HS
  have hsame : ResCore.same (finOf Zs₃) (· ∈ Ds₃) (X, ℓ₀) (X', ℓ₀) :=
    ResCore.same_trans hfun
      (ResCore.same_mono (fun _ _ h => finOf_sub (fun _ hx => hz (hz₂ _ (List.mem_append_right _ hx))) h)
        (fun _ h => hd' (hd₂ _ (List.mem_append_right _ h))) h₁) hsm
  ihave HS := (show PosR (some l') X' ℓ₀ ⊢@{T} GuardC l' (Islands2.Seat.SeatCodes.seat ((X, ℓ₀) : LCode Loc K B))
    ((X', ℓ₀) : LCode Loc K B) (interpI (X', ℓ₀)) from seatR_guardR) $$ HS
  imod (IslandsIdxW.show_in (interp := interpI) (n := n') (S := S) (s := s) (c := ((X, ℓ₀) : LCode Loc K B))
    (c' := (X', ℓ₀)) (p := pk) (p' := p') (l := l') (Zs := Zs₃) (Ds := Ds₃) hsame) $$ [HH HS HW] with ⟨HK, HW⟩
  · isplitl []; iexact HE'; isplitl [HH]; iexact HH; isplitl []; iexact Hl; isplitl [HS]; iexact HS; iexact HW
  imodintro
  iexists Zs₃, Ds₃, .life .show s X', .life .show s R', ρb, ℓb
  isplit
  · ipureintro
    exact ⟨fun _ h => hz (hz₂ _ (List.mem_append_left _ h)), fun _ h => hd' (hd₂ _ (List.mem_append_left _ h)), hdd, hfun,
      same_lend hsame, .lend hR', (hN.lower hle).lend, hkt, hld, rfl, fun h => absurd h (by simp [Share.RefPointee])⟩
  isplitl []; iexact HE'
  isplitl [HW HSt]
  · isplitl [HW]; iexists n'; iexact HW; iexact HSt
  isplitl [HK]
  · iapply (show_close (GF := GF) (Val := Val) (X := X') (pk := pk) (p' := p') hl); isplitl [HK]; iexact HK; iexact Hl
  iexact HZ

/-- The end of a head spine: not a pin, not a lender, not a dead-owner wrap over a continuation. -/
def SpineEndN (w : World) (σ : Share CAtom K B) : Prop :=
  (∀ y X, σ ≠ .pin y X) ∧ (∀ s X, σ ≠ .life .show s X) ∧
    ∀ C P e κ, σ = .life (.edit C P) e κ → dead w e = true → (∀ L, κ ≠ .none L) →
      (∀ s L, κ ≠ .life .show s (.none L)) → False

theorem spineEndN_of {σ : Share CAtom K B}
    (h : ∀ C P e κ, σ = .life (.edit C P) e κ → dead w e = true → (∀ L, κ ≠ .none L) →
      (∀ s L, κ ≠ .life .show s (.none L)) → False)
    (hp : ∀ y X, σ ≠ .pin y X) (hs : ∀ s X, σ ≠ .life .show s X) : SpineEndN w σ := ⟨hp, hs, h⟩

variable (St w b kt r p τ τ') in
/-- The end rows of a node, at every spine end. -/
def EndN : Prop := ∀ (σ : Share CAtom K B) (ℓ : Loc),
  WK (GF := GF) (Val := Val) St w b kt r p τ τ' (SpineEndN w σ ∧ HeadG w false σ) σ ℓ

theorem endN_apply {σ : Share CAtom K B} {ℓ : Loc} {pre : Prop} (hE : EndN (GF := GF) (Val := Val) St w b kt r p τ τ')
    (h : pre → SpineEndN w σ ∧ HeadG w false σ) :
    WK (GF := GF) (Val := Val) St w b kt r p τ τ' pre σ ℓ :=
  fun R Zs Ds g S hp => hE σ ℓ R Zs Ds g S (h hp)

/-- The walk through live lenders, on a head spine normal through them. -/
theorem walkThru (hE : EndN (GF := GF) (Val := Val) St w b kt r p τ τ') :
    ∀ (σ : Share CAtom K B) (ℓ : Loc), WK (GF := GF) (Val := Val) St w b kt r p τ τ' (HeadG w true σ) σ ℓ
  | .pin y X, ℓ => rowN_pin (fun h => by simpa [HeadG] using h) (walkThru hE X ℓ)
  | .life .show s X, ℓ => fun R Zs Ds g S hp =>
    rowN_lendLive (pre := HeadG w true (.life .show s X)) (by simpa [HeadG] using hp.1)
      (fun h => by simp only [HeadG] at h; exact h.2 (by trivial)) (walkThru hE X ℓ) R Zs Ds g S hp
  | .life (.edit C P) e κ, ℓ => fun R Zs Ds g S hp => by
    by_cases hc : dead w e = true ∧ (∀ L, κ ≠ .none L) ∧ (∀ s L, κ ≠ .life .show s (.none L))
    · exact rowN_wrap (pre := HeadG w true (.life (.edit C P) e κ)) hc.1 hc.2.1
        (fun h => by simp only [HeadG] at h; exact h hc.1 hc.2.1 hc.2.2) (walkThru hE κ ℓ) R Zs Ds g S hp
    · refine endN_apply hE (fun h => ⟨spineEndN_of ?_ (by simp) (by simp), headG_mono h⟩) R Zs Ds g S hp
      intro C' P' e' κ' he hd hn hns
      cases he
      exact hc ⟨hd, hn, hns⟩
  | .life .none t X, ℓ => endN_apply hE fun h =>
    ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩
  | .life (.read U) a X, ℓ => endN_apply hE fun h =>
    ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩
  | .val k, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩
  | .empty L, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩
  | .tuple σs, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩
  | .variant bt alts, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩
  | .ptr bt x, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩
  | .none L, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩
  | .nom a1 a2 a3 a4, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩
  | .fn a1 a2 a3, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩
  | .ex ats x, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), headG_mono h⟩

/-- The walk at a head spine normal up to its first live lender, which is crossed by the bracket. -/
theorem walkStop (hT : τ.hollow (dead w) = false) (hE : EndN (GF := GF) (Val := Val) St w b kt r p τ τ') :
    ∀ (σ : Share CAtom K B) (ℓ : Loc), WK (GF := GF) (Val := Val) St w b kt r p τ τ' (HeadG w false σ) σ ℓ
  | .pin y X, ℓ => rowN_pin (fun h => by simpa [HeadG] using h) (walkStop hT hE X ℓ)
  | .life .show s X, ℓ => fun R Zs Ds g S hp =>
    rowN_br (pre := HeadG w false (.life .show s X)) (by simpa [HeadG] using hp.1) hT
      (fun X₀ => walkThru hE X₀ ℓ) R Zs Ds g S hp
  | .life (.edit C P) e κ, ℓ => fun R Zs Ds g S hp => by
    by_cases hc : dead w e = true ∧ (∀ L, κ ≠ .none L) ∧ (∀ s L, κ ≠ .life .show s (.none L))
    · exact rowN_wrap (pre := HeadG w false (.life (.edit C P) e κ)) hc.1 hc.2.1
        (fun h => by simp only [HeadG] at h; exact h hc.1 hc.2.1 hc.2.2) (walkStop hT hE κ ℓ) R Zs Ds g S hp
    · refine endN_apply hE (fun h => ⟨spineEndN_of ?_ (by simp) (by simp), h⟩) R Zs Ds g S hp
      intro C' P' e' κ' he hd hn hns
      cases he
      exact hc ⟨hd, hn, hns⟩
  | .life .none t X, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩
  | .life (.read U) a X, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩
  | .val k, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩
  | .empty L, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩
  | .tuple σs, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩
  | .variant bt alts, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩
  | .ptr bt x, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩
  | .none L, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩
  | .nom a1 a2 a3 a4, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩
  | .fn a1 a2 a3, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩
  | .ex ats x, ℓ => endN_apply hE fun h => ⟨spineEndN_of (by simp) (by simp) (by simp), h⟩

theorem headG_of_refP : ∀ {σ : Share CAtom K B}, σ.RefPointee = true → HeadG w false σ
  | .pin _ σ, h => headG_of_refP (σ := σ) (by simpa [Share.RefPointee] using h)
  | .life (.edit _ _) _ κ, h => by
    cases κ with
    | none L => exact fun _ hn _ => (hn L rfl).elim
    | _ => simp [Share.RefPointee] at h
  | .life (.read _) _ _, _ | .val _, _ | .empty _, _ | .tuple _, _ | .variant _ _, _ | .ptr _ _, _
  | .none _, _ | .nom _ _ _ _, _ | .fn _ _ _, _ | .ex _ _, _ => trivial
  | .life .show _ _, h | .life .none _ _, h => by simp [Share.RefPointee] at h

/-- THE NODE: the code normalised over its head spine (unless already normal), resolved below the unfolding in hand,
    walked by the spine rows. -/
theorem walkNode (hT : τ.hollow (dead w) = false) (hE : EndN (GF := GF) (Val := Val) St w b kt r p τ τ') :
    ∀ (σ : Share CAtom K B) (ℓ : Loc), WK (GF := GF) (Val := Val) St w b kt r p τ τ' True σ ℓ := by
  intro σ ℓ R Zs Ds g S _ hf hR hd hF hS hr
  by_cases hG : HeadG w false σ
  · exact walkStop hT hE σ ℓ R Zs Ds g S hG hf hR hd hF hS hr
  have : ∀ (Z : SLog Loc K B) (D : List Atom), Persistent (evLog (GF := GF) Z D : T) := fun _ _ => by
    unfold evLog evFin; infer_instance
  have hnr : σ.RefPointee = false := by
    cases h : σ.RefPointee
    · rfl
    · exact absurd (headG_of_refP h) hG
  iintro ⟨#Hw, #HE, HT, HP⟩
  ihave HA := (payA_start (GF := GF) (w := w) (τ := τ) hR hF) $$ [Hw HE]
  · isplitl []; iexact Hw; iexact HE
  imod (normH (GF := GF) (Val := Val) hT g) $$ [HA HP] with ⟨%σ₀, %Zs₁, %Ds₁, %⟨h₁, hG₀⟩, #HE₁, HA, HP⟩
  · isplitl [HA]; iexact HA; iexact HP
  imod (payA_resolve (GF := GF) (Val := Val) (w := w) (τ := τ) (Zs := Zs) (Ds := Ds) (Zs₁ := Zs₁) (Ds₁ := Ds₁) hR)
    $$ [HA] with ⟨%Zs₂, %Ds₂, %R₀, %⟨hfun₂, hz₂, hd₂, hdd₂, hR₀, hle⟩, #HE₂⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl []; iexact HE₁; iexact HA
  imod (walkStop hT hE σ₀ ℓ R₀ Zs₂ Ds₂ g S hG₀ hfun₂ hR₀ hdd₂ (leF_lower (hle w le_rfl) hF) (hS.left (hle w le_rfl))
    (fun h => by rw [hr h] at hnr; cases hnr)) $$ [HT HP]
    with ⟨%Zs₃, %Ds₃, %σ', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, hnn', -⟩, #HE', HT, HP, HZ⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE₂; isplitl [HT]; iexact HT; iexact HP
  imodintro
  iexists Zs₃, Ds₃, σ', R', ρb, ℓb
  isplit
  · ipureintro
    exact ⟨fun _ h => hz (hz₂ _ (List.mem_append_left _ h)), fun _ h => hd' (hd₂ _ (List.mem_append_left _ h)), hdd,
      hfun, ResCore.same_trans hfun
        (ResCore.same_mono (fun _ _ h => finOf_sub (fun _ hx => hz (hz₂ _ (List.mem_append_right _ hx))) h)
          (fun _ h => hd' (hd₂ _ (List.mem_append_right _ h))) h₁) hsm,
      hR', hN.lower hle, hkt, hld, hnn', fun h => by rw [h] at hnr; cases hnr⟩
  isplitl []; iexact HE'
  isplitl [HT]; iexact HT
  isplitl [HP]; iexact HP
  iexact HZ

section EndPure

variable {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

/-- The spine ends a node meets: a cell, an absurd code, or a live owner; the rest is hollow below a type that is
    not, or a live reader the type does not admit. -/
theorem endN_cases {σ R : Share CAtom K B} {ℓ : Loc} (hE : SpineEndN w σ) (hG : HeadG w false σ)
    (hR : ResCore.Res L D (σ, ℓ) R) (hD : ∀ a, D a → a ∈ w.dead) (hF : LeF LeHf w R τ)
    (hT : τ.hollow (dead w) = false)
    (hRd : ∀ U a L₀, σ = .life (.read U) a (.none L₀) → dead w a = false → False) :
    EndCell σ ∨ RawVoid σ ∨ ∃ C P e κ, σ = .life (.edit C P) e κ ∧ dead w e = false := by
  have hol : R.hollow (dead w) = true → False := fun h => not_leF_hollow hF h hT
  match σ, hE, hG, hR, hRd with
  | .pin y X, hE, _, _, _ => exact (hE.1 y X rfl).elim
  | .life .show s X, hE, _, _, _ => exact (hE.2.1 s X rfl).elim
  | .val k, _, _, _, _ => exact .inl (.val k)
  | .tuple σs, _, _, _, _ => exact .inl (.tuple σs)
  | .variant bt [], _, _, _, _ => exact .inr (.inl (.void (by simp [Share.Void])))
  | .variant bt [(n, σs)], _, _, _, _ => exact .inl (.variant bt n σs)
  | .variant bt (_ :: _ :: _), _, _, _, _ => exact .inr (.inl .alts)
  | .ptr bt x, _, _, _, _ => exact .inl (.ptr bt x)
  | .fn (.decl k) ats bt, _, _, _, _ => exact .inl (.fn k ats bt)
  | .fn (.ty k) ats bt, _, _, _, _ => exact .inr (.inl .fnTy)
  | .nom _ _ _ _, _, _, _, _ => exact .inr (.inl (.void (by simp [Share.Void])))
  | .ex ats τ, _, _, _, _ =>
    match τ with
    | .variant bt [] => exact .inr (.inl (.void (by simp [Share.Void])))
    | .variant bt [(n, σs)] => exact .inl (.ex ats bt n σs)
    | .variant bt (_ :: _ :: _) => exact .inr (.inl .exAlts)
    | .val _ | .empty _ | .tuple _ | .ptr _ _ | .none _ | .life _ _ _ | .pin _ _ | .nom _ _ _ _ | .fn _ _ _
    | .ex _ _ => exact .inr (.inl (.void (by simp [Share.Void])))
  | .empty L₀, _, _, hR, _ =>
    have e : R = .empty L₀ := by cases hR; rfl
    exact (hol (by rw [e]; rfl)).elim
  | .none L₀, _, _, hR, _ => exact (hol (by rw [ResF.inv_noneLeaf hR]; rfl)).elim
  | .life .none t X, _, hG, hR, _ =>
    have ht : dead w t = false := hG
    rcases ResF.inv_none hR with rfl | ⟨_, hdt, -⟩
    · exact (hol (by simp [Share.hollow, ht])).elim
    · simp [World.dead_iff.2 (hD _ hdt)] at ht
  | .life (.read U) a X, _, _, hR, hRd =>
    by_cases hX : ∃ L₀, X = .none L₀
    · obtain ⟨L₀, rfl⟩ := hX
      cases ha : dead w a
      · exact (hRd U a L₀ rfl ha).elim
      · rcases ResF.inv_read hR with rfl | ⟨ρ', L₁, -, e, rfl, -⟩
        · exact (hol (by simp [Share.hollow, ha])).elim
        · exact (hol (by simp [Share.hollow, ha])).elim
    · exact .inr (.inl (.void (by cases X <;> simp_all [Share.Void])))
  | .life (.edit C P) e κ, hE, _, hR, _ =>
    cases he : dead w e
    · exact .inr (.inr ⟨C, P, e, κ, rfl, he⟩)
    · have hκ : (∃ L₀, κ = .none L₀) ∨ ∃ s L₀, κ = .life .show s (.none L₀) := by
        by_contra hc
        exact hE.2.2 C P e κ rfl he (fun L₀ h => hc (.inl ⟨L₀, h⟩)) (fun s L₀ h => hc (.inr ⟨s, L₀, h⟩))
      obtain ⟨R_C, R_κ, rfl, -, hRκ⟩ := res_edit_parts hR
      have hh : R_κ.hollow (dead w) = true := by
        rcases hκ with ⟨L₀, rfl⟩ | ⟨s, L₀, rfl⟩
        · rw [ResF.inv_noneLeaf hRκ]; rfl
        · obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_show hRκ
          rw [ResF.inv_noneLeaf hρ]; rfl
      exact (hol (by simp [Share.hollow, he, hh])).elim

end EndPure

include Val in
theorem satF_of_res {σ R : Share CAtom K B} {ℓ : Loc} {Zs : SLog Loc K B} {Ds : List Atom}
    (hR : ResCore.Res (finOf Zs) (· ∈ Ds) (σ, ℓ) R) :
    evLog Zs Ds ⊢@{T} SatF ((σ, ℓ) : LCode Loc K B) (R, ℓ) := by
  unfold SatF
  iintro HE
  iexists (R, ℓ), Zs, Ds
  isplit
  · ipureintro; exact (RdrSwitch.hU (GF := GF) (Val := Val) _ _ _ _).2 ⟨rfl, hR⟩
  · isplitl [HE]; iexact HE
    iapply (leF_refl (GF := GF) (c := ((R, ℓ) : LCode Loc K B)))
    iempintro

theorem rowN_void {pre : Prop} {σ : Share CAtom K B} {ℓ : Loc} (hv : RawVoid σ) :
    WK (GF := GF) (Val := Val) St w b kt r p τ τ' pre σ ℓ := by
  intro R Zs Ds g S _ _ _ _ _ _ _
  have hf : PosR (GF := GF) (Val := Val) g σ ℓ ⊢@{T} ⌜False⌝ := by
    cases g with
    | none => exact (rawI_rawVoid hv).trans false_elim
    | some l => exact (seatR_false (rawI_rawVoid hv)).trans false_elim
  iintro ⟨_, _, _, HP⟩
  ihave %f := hf $$ HP
  exact f.elim

include Val in
/-- A live owner's continuation is hollow: it is a loan at an atom outliving the owner's. -/
theorem hollow_of_guardN {e : Atom} {κ : Share CAtom K B} :
    alive e ∗ ownerGuard e κ ⊢@{T} now (fun w => κ.hollow (Worlds.dead w) = true) := by
  unfold ownerGuard
  iintro ⟨#Ha, (#Hd | ⟨%b, %U, %hκ, #Hi⟩)⟩
  · ihave %f := ((Timed.dead_alive (a := e)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [Hd Ha]
    · isplitl []; iexact Hd; iexact Ha
    exact f.elim
  · subst hκ
    iapply (show iprop(alive e ∗ Timed.incl e b.atom) ⊢@{T}
        now (fun w => (Share.life .none b U).hollow (Worlds.dead w) = true) from
      (now_sep_now).trans (now_mono fun w h => by
        have hb : Worlds.dead w b = false := by
          cases hh : Worlds.dead w b
          · rfl
          · exact absurd (w.dead_down h.2 (World.dead_iff.1 hh)) h.1
        simp [Share.hollow, hb]))
    isplitl []; iexact Ha; iexact Hi

/-- A live owner over a continuation that is not hollow is not held: its guard makes the continuation hollow. -/
theorem rowN_ownS {pre : Prop} {C P κ : Share CAtom K B} {e : Slot} {ℓ : Loc} (he : dead w e = false)
    (hk : κ.isNone = false) (hns : κ.hollow (dead w) = false) :
    WK (GF := GF) (Val := Val) St w b kt r p τ τ' pre (.life (.edit C P) e κ) ℓ := by
  have hnn : ∀ L, κ ≠ .none L := by intro L h; subst h; simp [Share.isNone] at hk
  have hea : e.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at he
  intro R Zs Ds g S _ _ _ _ _ _ _
  have hgd : PosR g (.life (.edit C P) e κ) ℓ ⊢@{T} ownerGuard e.atom κ ∗ True := by
    cases g with
    | none =>
      refine (show PosR none (.life (.edit C P) e κ) ℓ ⊢@{T} liftI (Mem.laid ℓ κ.layout) ∗
        IslandsI.KeyO e ((C, ℓ) : LCode Loc K B) ((P, ℓ) : LCode Loc K B) ∗ ownerK e.atom e P κ ℓ by
          simp only [PosR]; rw [rawI_owner hnn]).trans ?_
      iintro ⟨_, _, HO⟩
      ihave ⟨#HG, _⟩ := (ownerK_guard (GF := GF) (Loc := Loc) (K := K) (B := B) (a := e.atom) (s := e) (P := P)
        (σ := κ) (ℓ := ℓ)) $$ HO
      isplitl []; iexact HG; itrivial
    | some l =>
      refine (show PosR (some l) (.life (.edit C P) e κ) ℓ ⊢@{T} SeatR l (.life (.edit C P) e κ) ℓ from .rfl).trans ?_
      iintro HP
      ihave ⟨⟨_, #HG, _⟩, _⟩ := (seatR_owner_dec' (GF := GF) (l := l) (C := C) (P := P) (σ' := κ) (a := e) (ℓ := ℓ)
        hnn) $$ HP
      isplitl []; iexact HG; itrivial
  iintro ⟨#Hw, _, _, HP⟩
  ihave ⟨#HG, _⟩ := hgd $$ HP
  ihave #Ha := (alive_of_at (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) hea) $$ Hw
  ihave #Hh := (hollow_of_guardN (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) (e := e.atom) (κ := κ)) $$ [Ha HG]
  · isplitl []; iexact Ha; iexact HG
  ihave %hh := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
    (ν := fun w => κ.hollow (Worlds.dead w) = true)) $$ [Hw Hh]
  · isplitl []; iexact Hw; iexact Hh
  exact absurd hh (by simp [hns])

theorem unpin_isNone_of_solid : ∀ {R : Share CAtom K B}, R.silent (fun _ => true) = false → R.unpin.isNone = false
  | .pin _ R, h => unpin_isNone_of_solid (R := R) (by simpa [Share.silent] using h)
  | .none _, h => by simp [Share.silent] at h
  | .val _, _ | .empty _, _ | .tuple _, _ | .variant _ _, _ | .ptr _ _, _ | .life _ _ _, _ | .nom _ _ _ _, _
  | .fn _ _ _, _ | .ex _ _, _ => rfl

/-- THE BASE ROW: a seatable code or a live owner, seated, lent at the type's own atom, its unfolding shared. -/
theorem rowN_base {pre : Prop} {σ : Share CAtom K B} {ℓ : Loc} (hb : b.atom ∉ w.dead)
    (hk : kt.silent (fun _ => true) = false)
    (hc : (Seatable σ ∧ σ.pinOf = Option.none) ∨
      ∃ C P e κ, σ = .life (.edit C P) e κ ∧ dead w e = false ∧ ∀ L, κ ≠ .none L) :
    WK (GF := GF) (Val := Val) St w b kt r [] kt (.life .show b kt) pre σ ℓ := by
  intro R Zs Ds g S _ hf hR hd hF hS _
  have hunp : R.unpin.isNone = false := unpin_isNone_of_solid ((hS hk).solid hk)
  have hrp : σ.RefPointee = false := by
    rcases hc with ⟨h, -⟩ | ⟨C, P, e, κ, rfl, -, hnn⟩
    · exact h.refPointee_false
    · cases κ with
      | none L => exact (hnn L rfl).elim
      | _ => rfl
  have hseat : now (· = w) ∗ evLog Zs Ds ∗ PosR g σ ℓ ⊢@{T} upd iprop(∃ l : ℚ, GuardR l σ ℓ ∗
      (∀ σ' : Share CAtom K B, GuardR l σ' ℓ -∗ PosR g σ' ℓ)) := by
    cases g with
    | none =>
      iintro ⟨#Hw, _, HP⟩
      ihave HP := (show PosR none σ ℓ ⊢@{T} rawI σ ℓ from .rfl) $$ HP
      rcases hc with ⟨h, -⟩ | ⟨C, P, e, κ, rfl, he, hnn⟩
      · imod (rawI_seat (GF := GF) (Val := Val) h) $$ HP with ⟨%l, HP⟩
        imodintro; iexists l
        isplitl [HP]
        · iapply (seatR_guardR (GF := GF) (Val := Val) (l := l) (σ := σ) (ℓ := ℓ)); iexact HP
        iintro %σ' HG
        iapply (show rawI σ' ℓ ⊢@{T} PosR none σ' ℓ from .rfl)
        iapply (guardR_rawI (GF := GF) (l := l) (σ := σ') (ℓ := ℓ)); iexact HG
      · have hea : e.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at he
        ihave #Ha := (alive_of_at (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) hea) $$ Hw
        imod (seat_liveOwner (GF := GF) (Val := Val) hnn) $$ [HP] with ⟨%l, HP⟩
        · isplitl []; iexact Ha; iexact HP
        imodintro; iexists l
        isplitl [HP]
        · iapply (seatR_guardR (GF := GF) (Val := Val) (l := l) (σ := .life (.edit C P) e κ) (ℓ := ℓ)); iexact HP
        iintro %σ' HG
        iapply (show rawI σ' ℓ ⊢@{T} PosR none σ' ℓ from .rfl)
        iapply (guardR_rawI (GF := GF) (l := l) (σ := σ') (ℓ := ℓ)); iexact HG
    | some l =>
      iintro ⟨_, _, HP⟩
      ihave HP := (show PosR (some l) σ ℓ ⊢@{T} GuardR l σ ℓ from seatR_guardR) $$ HP
      imodintro; iexists l
      isplitl [HP]; iexact HP
      iintro %σ' HG
      iapply (show GuardR l σ' ℓ ⊢@{T} PosR (some l) σ' ℓ from and_elim_r); iexact HG
  iintro ⟨#Hw, #HE, HT, HP⟩
  imod (hseat) $$ [HP] with ⟨%l, HG, Hback⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE; iexact HP
  ihave #Ha := (alive_of_at (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) hb) $$ Hw
  ihave HSat := (satF_of_res (GF := GF) (Val := Val) (Loc := Loc) hR) $$ HE
  imod (lend_guardR (GF := GF) (Val := Val) (σ := σ) (ρ := R) (a := b) (ℓ := ℓ) (l := l)) $$ [HSat HG]
    with ⟨%s, %hs, -, HG, HZ⟩
  · isplitl []; iexact Ha; isplitl [HSat]; iexact HSat; iexact HG
  have hds : ∀ v : World, dead v s = dead v b := fun v => by
    apply Bool.eq_iff_iff.2
    simp only [World.dead_iff, hs]
  imodintro
  iexists Zs, Ds, .life .show s σ, .life .show s R, R, ℓ
  isplit
  · ipureintro
    exact ⟨List.Subset.refl _, List.Subset.refl _, hd, hf, same_base σ ℓ s, .lend hR, resN_baseP hds R hunp,
      hF, .nil, rfl, fun h => by rw [hrp] at h; cases h⟩
  isplitl []; iexact HE
  isplitl [HT]; iexact HT
  isplitl [HG Hback]
  · iapply Hback; iexact HG
  iexact HZ

/-- THE NODE OF BC's PLACE: no normalisation; addresses and dead-owner wraps peeled, lent at the first seatable
    head; what cannot be seated is silent, below a type that is not. -/
theorem walkHere (hb : b.atom ∉ w.dead) (hk : kt.silent (fun _ => true) = false) :
    ∀ (σ : Share CAtom K B) (ℓ : Loc), WK (GF := GF) (Val := Val) St w b kt r [] kt (.life .show b kt) True σ ℓ
  | .pin y X, ℓ => rowN_pin (fun _ => trivial) (walkHere hb hk X ℓ)
  | .life (.edit C P) e κ, ℓ => fun R Zs Ds g S hp hf hR hd hF hS hr => by
    by_cases hn : ∃ L, κ = .none L
    · obtain ⟨L, rfl⟩ := hn
      exfalso
      have hsR := (hS hk).solid hk
      obtain ⟨R_C, R_κ, rfl, -, hRκ⟩ := res_edit_parts hR
      rw [ResF.inv_noneLeaf hRκ] at hsR
      simp [Share.silent] at hsR
    · cases he : dead w e
      · exact rowN_base hb hk (.inr ⟨C, P, e, κ, rfl, he, fun L h => hn ⟨L, h⟩⟩) R Zs Ds g S hp hf hR hd hF hS hr
      · exact rowN_wrap he (fun L h => hn ⟨L, h⟩) (fun _ => trivial) (walkHere hb hk κ ℓ) R Zs Ds g S hp hf hR hd
          hF hS hr
  | .life .show s X, ℓ => rowN_base hb hk (.inl ⟨.show, rfl⟩)
  | .life .none t X, ℓ => rowN_base hb hk (.inl ⟨.claim, rfl⟩)
  | .life (.read U) a X, ℓ => fun R Zs Ds g S hp hf hR hd hF hS hr => by
    by_cases hX : ∃ L, X = .none L
    · obtain ⟨L, rfl⟩ := hX
      exfalso
      have hsR := (hS hk).solid hk
      rcases ResF.inv_read hR with rfl | ⟨ρ', L₁, -, e, rfl, -⟩
      · simp [Share.silent] at hsR
      · simp [Share.silent] at hsR
    · exact rowN_void (.void (by cases X <;> simp_all [Share.Void])) R Zs Ds g S hp hf hR hd hF hS hr
  | .val k, ℓ => rowN_base hb hk (.inl ⟨.cell (.val k), rfl⟩)
  | .empty L, ℓ => rowN_base hb hk (.inl ⟨.cell (.empty L), rfl⟩)
  | .tuple σs, ℓ => rowN_base hb hk (.inl ⟨.cell (.tuple σs), rfl⟩)
  | .variant bt [], ℓ => rowN_void (.void (by simp [Share.Void]))
  | .variant bt [(n, σs)], ℓ => rowN_base hb hk (.inl ⟨.cell (.variant bt n σs), rfl⟩)
  | .variant bt (_ :: _ :: _), ℓ => rowN_void .alts
  | .ptr bt x, ℓ => rowN_base hb hk (.inl ⟨.cell (.ptr bt x), rfl⟩)
  | .none L, ℓ => fun R Zs Ds g S hp hf hR hd hF hS hr => by
    exfalso
    have hsR := (hS hk).solid hk
    rw [ResF.inv_noneLeaf hR] at hsR
    simp [Share.silent] at hsR
  | .nom _ _ _ _, ℓ => rowN_void (.void (by simp [Share.Void]))
  | .fn (.decl k) ats bt, ℓ => rowN_base hb hk (.inl ⟨.cell (.fn k ats bt), rfl⟩)
  | .fn (.ty k) ats bt, ℓ => rowN_void .fnTy
  | .ex ats τ, ℓ =>
    match τ with
    | .variant bt [] => rowN_void (.void (by simp [Share.Void]))
    | .variant bt [(n, σs)] => rowN_base hb hk (.inl ⟨.cell (.ex (.variant bt n σs)), rfl⟩)
    | .variant bt (_ :: _ :: _) => rowN_void .exAlts
    | .val _ | .empty _ | .tuple _ | .ptr _ _ | .none _ | .life _ _ _ | .pin _ _ | .nom _ _ _ _ | .fn _ _ _
    | .ex _ _ => rowN_void (.void (by simp [Share.Void]))

theorem res_list_set {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {σs ρs : List (Share CAtom K B)}
    {f : Nat → Loc} {i : Nat} {σ' R' : Share CAtom K B}
    (hall : ∀ j (h₁ : j < σs.length) (h₂ : j < ρs.length), ResCore.Res L D (σs[j], f j) ρs[j])
    (h : ResCore.Res L D (σ', f i) R') :
    ∀ j (h₁ : j < (σs.set i σ').length) (h₂ : j < (ρs.set i R').length),
      ResCore.Res L D ((σs.set i σ')[j], f j) (ρs.set i R')[j] := by
  intro j h₁ h₂
  rw [List.getElem_set, List.getElem_set]
  split_ifs with hij
  · subst hij; exact h
  · exact hall j (by simpa using h₁) (by simpa using h₂)

variable (St w b kt r p τ τ') in
abbrev WN : Prop := ∀ (σ : Share CAtom K B) (ℓ : Loc), WK (GF := GF) (Val := Val) St w b kt r p τ τ' True σ ℓ

theorem rowN_fld {pre : Prop} {σs τs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat} {τ₀ τ₀' : Share CAtom K B}
    {p₀ : List WStep} (hτi : τs[i]? = some τ₀) (ih : WN (GF := GF) (Val := Val) St w b kt false p₀ τ₀ τ₀') :
    WK (GF := GF) (Val := Val) St w b kt r (.fld i :: p₀) (.tuple τs) (.tuple (τs.set i τ₀')) pre (.tuple σs) ℓ := by
  intro R Zs Ds g S _ hf hR hd hF hS _
  obtain ⟨ρs, rfl, hl, hall⟩ := ResF.inv_tuple hR
  have m := leF_iff.1 hF w le_rfl
  simp only [Share.hdR, Head.MatchRfQ, Head.hollow, Bool.false_eq_true, false_and, false_or, Head.MatchSfQ] at m
  obtain ⟨ρi, hρi⟩ : ∃ ρi, ρs[i]? = some ρi := by
    rcases hq : ρs[i]? with _ | ρi
    · rw [List.getElem?_eq_none_iff, m.length_eq] at hq
      rw [List.getElem?_eq_none hq] at hτi; cases hτi
    · exact ⟨ρi, rfl⟩
  have hSi : SolidLe w ρi τ₀ := fun _ => (hS (by simp [Share.silent])).fld hρi hτi
  obtain ⟨_, hb', hFi⟩ := forall₂_getElem? m hρi
  rw [hτi] at hb'; cases hb'
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hρi
  have hiσ : i < σs.length := hl ▸ hi
  have hs := rawsI_set (GF := GF) (f := Mem.field GF ℓ) (k := 0) hiσ
  simp only [Nat.zero_add] at hs
  iintro ⟨#Hw, #HE, HT, HP⟩
  ihave HP := (posR_cell_dec (GF := GF) (Val := Val) (g := g) (σ := .tuple σs) (ℓ := ℓ)) $$ HP
  ihave ⟨Hn, HRs⟩ := (show rawI (.tuple σs) ℓ ⊢@{T} liftI (Mem.node ℓ σs.length) ∗ rawsI σs (Mem.field GF ℓ) 0 by
    rw [rawI_tuple]) $$ HP
  ihave ⟨HY, HB⟩ := hs $$ HRs
  icases HT with ⟨HT, HSt⟩
  ihave ⟨%hrd, HSt, Hn⟩ := (liftI_obs (GF := GF) (Loc := Loc) (K := K) (B := B)
    (Mem.node_reads (S := St) (ℓ := ℓ) (n := σs.length))) $$ [HSt Hn]
  · isplitl [HSt]; iexact HSt; iexact Hn
  ihave HY := (show rawI σs[i] (Mem.field GF ℓ i) ⊢@{T} PosR none σs[i] (LocGeom.field ℓ i) from .rfl) $$ HY
  imod (ih σs[i] (LocGeom.field ℓ i) ρs[i] Zs Ds none S trivial hf (hall i hiσ hi) hd hFi hSi (fun h => by cases h))
    $$ [HT HSt HY] with ⟨%Zs', %Ds', %σ', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, -, -⟩, #HE', HT, HY, HZ⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HT HSt]; isplitl [HT]; iexact HT
    iexact HSt; iexact HY
  ihave HY := (show PosR none σ' (LocGeom.field ℓ i) ⊢@{T} rawI σ' (Mem.field GF ℓ i) from .rfl) $$ HY
  ihave HRs := HB $$ %σ' HY
  imodintro
  iexists Zs', Ds', .tuple (σs.set i σ'), .tuple (ρs.set i R'), ρb, ℓb
  isplit
  · ipureintro
    obtain ⟨vs, hlen, hr⟩ := hrd
    exact ⟨hz, hd', hdd, hfun, same_tuple_set hiσ hsm,
      .tuple (by simp [hl]) (res_list_set (fun j h₁ h₂ => ResF.mono (fun _ _ h => finOf_sub hz h) (fun _ h => hd' h)
        (hall j h₁ h₂)) hR'),
      resN_tuple hi hτi hN, hkt, .fld hr (by omega) hld, rfl, fun h => by simp [Share.RefPointee] at h⟩
  isplitl []; iexact HE'
  isplitl [HT]; iexact HT
  isplitl [Hn HRs]
  · iapply (posR_cell_mk (GF := GF) (Val := Val) (g := g) (σ := .tuple (σs.set i σ')) (ℓ := ℓ) (.tuple _))
    iapply (show liftI (Mem.node ℓ σs.length) ∗ rawsI (σs.set i σ') (Mem.field GF ℓ) 0 ⊢@{T}
      rawI (.tuple (σs.set i σ')) ℓ by rw [rawI_tuple, List.length_set])
    isplitl [Hn]; iexact Hn; iexact HRs
  iexact HZ

theorem rowN_cfld {pre : Prop} {bt t : B} {n n' : Nat} {σs τs : List (Share CAtom K B)} {ℓ : Loc} {i : Nat}
    {τ₀ τ₀' : Share CAtom K B} {p₀ : List WStep} (hτi : τs[i]? = some τ₀)
    (ih : WN (GF := GF) (Val := Val) St w b kt false p₀ τ₀ τ₀') :
    WK (GF := GF) (Val := Val) St w b kt r (.cfld n i :: p₀) (.con t n τs) (.con t n (τs.set i τ₀')) pre
      (.variant bt [(n', σs)]) ℓ := by
  intro R Zs Ds g S _ hf hR hd hF hS _
  obtain ⟨ρs, rfl, hl, hall⟩ := ResF.inv_con hR
  have m := leF_iff.1 hF w le_rfl
  simp only [Share.hdR, Head.MatchRfQ, Head.hollow, Bool.false_eq_true, false_and, false_or,
    Head.MatchSfQ, List.mem_singleton, forall_eq, exists_eq_left] at m
  obtain ⟨rfl, rfl, m⟩ := m
  obtain ⟨ρi, hρi⟩ : ∃ ρi, ρs[i]? = some ρi := by
    rcases hq : ρs[i]? with _ | ρi
    · rw [List.getElem?_eq_none_iff, m.length_eq] at hq
      rw [List.getElem?_eq_none hq] at hτi; cases hτi
    · exact ⟨ρi, rfl⟩
  have hSi : SolidLe w ρi τ₀ := fun _ => (hS (by simp [Share.silent])).cfld hρi hτi
  obtain ⟨_, hb', hFi⟩ := forall₂_getElem? m hρi
  rw [hτi] at hb'; cases hb'
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hρi
  have hiσ : i < σs.length := hl ▸ hi
  have hs := rawsI_set (GF := GF) (f := Mem.cfield GF ℓ n') (k := 0) hiσ
  simp only [Nat.zero_add] at hs
  iintro ⟨#Hw, #HE, HT, HP⟩
  ihave HP := (posR_cell_dec (GF := GF) (Val := Val) (g := g) (σ := .variant bt [(n', σs)]) (ℓ := ℓ)) $$ HP
  ihave ⟨Hn, HRs⟩ := (show rawI (.variant bt [(n', σs)]) ℓ ⊢@{T} liftI (Mem.cnode ℓ bt n' σs.length) ∗
    rawsI σs (Mem.cfield GF ℓ n') 0 by rw [rawI, rawAltsI]) $$ HP
  ihave ⟨HY, HB⟩ := hs $$ HRs
  icases HT with ⟨HT, HSt⟩
  ihave ⟨%hrd, HSt, Hn⟩ := (liftI_obs (GF := GF) (Loc := Loc) (K := K) (B := B)
    (Mem.cnode_reads (S := St) (ℓ := ℓ) (b := bt) (n := n') (m := σs.length))) $$ [HSt Hn]
  · isplitl [HSt]; iexact HSt; iexact Hn
  ihave HY := (show rawI σs[i] (Mem.cfield GF ℓ n' i) ⊢@{T} PosR none σs[i] (LocGeom.cfield ℓ n' i) from .rfl) $$ HY
  imod (ih σs[i] (LocGeom.cfield ℓ n' i) ρs[i] Zs Ds none S trivial hf (hall i hiσ hi) hd hFi hSi
    (fun h => by cases h))
    $$ [HT HSt HY] with ⟨%Zs', %Ds', %σ', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, -, -⟩, #HE', HT, HY, HZ⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HT HSt]; isplitl [HT]; iexact HT
    iexact HSt; iexact HY
  ihave HY := (show PosR none σ' (LocGeom.cfield ℓ n' i) ⊢@{T} rawI σ' (Mem.cfield GF ℓ n' i) from .rfl) $$ HY
  ihave HRs := HB $$ %σ' HY
  imodintro
  iexists Zs', Ds', .variant bt [(n', σs.set i σ')], .variant bt [(n', ρs.set i R')], ρb, ℓb
  isplit
  · ipureintro
    obtain ⟨v, vs, hlen, hc, hr⟩ := hrd
    exact ⟨hz, hd', hdd, hfun, same_con_set hiσ hsm,
      .con (by simp [hl]) (res_list_set (fun j h₁ h₂ => ResF.mono (fun _ _ h => finOf_sub hz h) (fun _ h => hd' h)
        (hall j h₁ h₂)) hR'),
      resN_con hi hτi hN, hkt, .cfld hr hc (by omega) hld, rfl, fun h => by simp [Share.RefPointee] at h⟩
  isplitl []; iexact HE'
  isplitl [HT]; iexact HT
  isplitl [Hn HRs]
  · iapply (posR_cell_mk (GF := GF) (Val := Val) (g := g) (σ := .variant bt [(n', σs.set i σ')]) (ℓ := ℓ)
      (.variant _ _ _))
    iapply (show liftI (Mem.cnode ℓ bt n' σs.length) ∗ rawsI (σs.set i σ') (Mem.cfield GF ℓ n') 0 ⊢@{T}
      rawI (.variant bt [(n', σs.set i σ')]) ℓ by rw [rawI, rawAltsI, List.length_set])
    isplitl [Hn]; iexact Hn; iexact HRs
  iexact HZ

theorem rowN_deref_pin {pre : Prop} {bt t : B} {y : Nat} {X : Share CAtom K B} {ℓ ℓ' : Loc}
    {τ₀ τ₀' : Share CAtom K B} {p₀ : List WStep} (hy : LocGeom.addr ℓ' = y)
    (hτh : Leaf.isRef (K := K) t = true → τ₀.hollow (dead w) = false)
    (ih : WN (GF := GF) (Val := Val) St w b kt (Leaf.isRef (K := K) t) p₀ τ₀ τ₀') :
    WK (GF := GF) (Val := Val) St w b kt r (.deref :: p₀) (.ptr t τ₀) (.ptr t τ₀') pre (.ptr bt (.pin y X)) ℓ := by
  intro R Zs Ds g S _ hf hR hd hF hS _
  obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_ptrAt hy hR
  have hτ' : (Head.ptr t τ₀ : Head CAtom K B).hollow (dead w) = false := by
    cases hr : Leaf.isRef (K := K) t
    · simp [Head.hollow, hr]
    · simp [Head.hollow, hr, hτh hr]
  have m := leF_iff.1 hF w le_rfl
  simp only [Share.hdR, Head.MatchRfQ, hτ', Bool.false_eq_true, false_and, false_or, Head.MatchSfQ] at m
  obtain ⟨rfl, -, hr⟩ := m
  have hr : LeF LeHf w (.pin y ρ) τ₀ := hr.resolve_right fun ⟨hr1, hr2, _⟩ => by simp [hτh hr1] at hr2
  have hFρ : LeF LeHf w ρ τ₀ := (PeelW.pin .refl).leF hr
  have hSρ : SolidLe w ρ τ₀ := fun hτ₀ => ((hS (by simp [Share.silent])).ptr hτ₀).pin
  have hy' : Mem.addr GF ℓ' = y := hy
  iintro ⟨#Hw, #HE, HT, HP⟩
  ihave HP := (posR_cell_dec (GF := GF) (Val := Val) (g := g) (σ := .ptr bt (.pin y X)) (ℓ := ℓ)) $$ HP
  ihave ⟨%ℓ'', Hp, Htk, %hq, HR⟩ := (show rawI (.ptr bt (.pin y X)) ℓ ⊢@{T} iprop(∃ ℓ'' : Loc,
    liftI (Mem.ptr ℓ bt ℓ'' (Share.pin y X).layout) ∗ boxTok bt ℓ'' ∗
      (⌜(Share.pin y X).pinOf = some (Mem.addr GF ℓ'') ∧
        (Leaf.isRef (K := K) bt = true → (Share.pin y X).RefPointee = true)⌝ ∧ rawI (.pin y X) ℓ'')) by
    rw [rawI_ptr]) $$ HP
  have hℓ : ℓ'' = ℓ' := Mem.addr_inj (GF := GF) (by simp [Share.pinOf] at hq; rw [← hq.1, hy'])
  subst hℓ
  icases HT with ⟨HT, HSt⟩
  ihave ⟨%hrd, HSt, Hp⟩ := (liftI_obs (GF := GF) (Loc := Loc) (K := K) (B := B)
    (ptr_obs (St := St) (ℓ := ℓ) (ℓ' := ℓ'') (bt := bt) (L := (Share.pin y X).layout))) $$ [HSt Hp]
  · isplitl [HSt]; iexact HSt; iexact Hp
  ihave ⟨-, HR⟩ := (show rawI (.pin y X) ℓ'' ⊢@{T} ⌜Mem.addr GF ℓ'' = y⌝ ∧ rawI X ℓ'' by rw [rawI_pin]) $$ HR
  ihave HR := (show rawI X ℓ'' ⊢@{T} PosR none X ℓ'' from .rfl) $$ HR
  have hXr : Leaf.isRef (K := K) bt = true → X.RefPointee = true := fun h => by
    simpa [Share.RefPointee] using hq.2 h
  imod (ih X ℓ'' ρ Zs Ds none S trivial hf hρ hd hFρ hSρ hXr) $$ [HT HSt HR]
    with ⟨%Zs', %Ds', %σ', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, -, hrp⟩, #HE', HT, HR, HZ⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HT HSt]; isplitl [HT]; iexact HT
    iexact HSt; iexact HR
  ihave HR := (show PosR none σ' ℓ'' ⊢@{T} rawI σ' ℓ'' from .rfl) $$ HR
  have hl : σ'.layout = X.layout := same_layout hsm
  have hr' : Leaf.isRef (K := K) bt = true → σ'.RefPointee = true := fun h => hrp (hXr h)
  imodintro
  iexists Zs', Ds', .ptr bt (.pin y σ'), .ptr bt (.pin y R'), ρb, ℓb
  isplit
  · ipureintro
    obtain ⟨v, h1, h2, h3⟩ := hrd
    exact ⟨hz, hd', hdd, hfun, same_ptr hy hsm, .ptr hy hR', resN_ptr hτh hN, hkt, .deref h1 h2 h3 hld, rfl,
      fun h => by simp [Share.RefPointee] at h⟩
  isplitl []; iexact HE'
  isplitl [HT]; iexact HT
  isplitl [Hp Htk HR]
  · iapply (posR_cell_mk (GF := GF) (Val := Val) (g := g) (σ := .ptr bt (.pin y σ')) (ℓ := ℓ) (.ptr _ _))
    iapply (show rawI (.ptr bt (.pin (Mem.addr GF ℓ'') σ')) ℓ ⊢@{T} rawI (.ptr bt (.pin y σ')) ℓ by rw [hy'])
    iapply (rawI_ptr_pin (GF := GF) (σ := σ') (L := X.layout) (b := bt) (ℓ := ℓ) (ℓ' := ℓ'') hl hr')
    isplitl [Hp]
    · iapply (show liftI (Mem.ptr ℓ bt ℓ'' (Share.pin y X).layout) ⊢@{T} liftI (Mem.ptr ℓ bt ℓ'' X.layout) by
        rw [Share.layout_pin]); iexact Hp
    isplitl [Htk]; iexact Htk; iexact HR
  iexact HZ

theorem rowN_deref {pre : Prop} {bt t : B} {x : Share CAtom K B} {ℓ : Loc} {τ₀ τ₀' : Share CAtom K B}
    {p₀ : List WStep} (hτh : Leaf.isRef (K := K) t = true → τ₀.hollow (dead w) = false)
    (ih : WN (GF := GF) (Val := Val) St w b kt (Leaf.isRef (K := K) t) p₀ τ₀ τ₀') :
    WK (GF := GF) (Val := Val) St w b kt r (.deref :: p₀) (.ptr t τ₀) (.ptr t τ₀') pre (.ptr bt x) ℓ := by
  intro R Zs Ds g S hp hf hR hd hF hS hr
  have hx : PosR g (.ptr bt x) ℓ ⊢@{T} ⌜∃ (y : Nat) (X₂ : Share CAtom K B) (ℓ' : Loc), x = .pin y X₂ ∧
      Mem.addr GF ℓ' = y⌝ :=
    (posR_cell_dec (GF := GF) (Val := Val)).trans (by
      rw [rawI_ptr]
      refine exists_elim fun ℓ' => sep_elim_right.trans <| sep_elim_right.trans <| and_elim_l.trans <|
        pure_mono fun h => ?_
      cases x with
      | pin y X₂ => exact ⟨y, X₂, ℓ', rfl, (Option.some.inj h.1).symm⟩
      | _ => cases h.1)
  have hx' := and_intro hx (.rfl : PosR g (.ptr bt x) ℓ ⊢@{T} PosR g (.ptr bt x) ℓ)
  iintro ⟨#Hw, #HE, HT, HP⟩
  ihave ⟨%hφ, HP⟩ := hx' $$ HP
  obtain ⟨y, X₂, ℓ', e, hy⟩ := hφ
  subst e
  iapply (rowN_deref_pin (pre := pre) hy hτh ih R Zs Ds g S hp hf hR hd hF hS hr)
  isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HT]; iexact HT; iexact HP

/-- The content of an openable key taken, walked as a node of its own at the key's level, put back. -/
theorem editN_core {C P R_C Cτ Cτ' : Share CAtom K B} {e : Slot} {ℓ : Loc} {Zs : SLog Loc K B} {Ds : List Atom}
    {S : List Slot} {p₀ : List WStep} (he : e.atom ∉ w.dead) (heh : e.atom ∉ w.hid)
    (ih : WN (GF := GF) (Val := Val) St w b kt false p₀ Cτ Cτ')
    (hf : FunL (finOf Zs)) (hRC : ResCore.Res (finOf Zs) (· ∈ Ds) (C, ℓ) R_C) (hd : ∀ m ∈ Ds, m ∈ w.dead)
    (hF : LeF LeHf w R_C Cτ) (hS : SolidLe w R_C Cτ) :
    now (· = w) ∗ evLog Zs Ds ∗ TokT (Val := Val) St S ∗
      IslandsI.Key e KMode.edit ((C, ℓ) : LCode Loc K B) ((P, ℓ) : LCode Loc K B) ⊢@{T}
      upd iprop(∃ (Zs' : SLog Loc K B) (Ds' : List Atom) (C' R' ρb : Share CAtom K B) (ℓb : Loc),
        ⌜Zs ⊆ Zs' ∧ Ds ⊆ Ds' ∧ (∀ m ∈ Ds', m ∈ w.dead) ∧ FunL (finOf Zs') ∧
          ResCore.same (finOf Zs') (· ∈ Ds') (C, ℓ) (C', ℓ) ∧ ResCore.Res (finOf Zs') (· ∈ Ds') (C', ℓ) R' ∧
          ResN b w R_C Cτ R' Cτ' ∧ LeF LeHf w ρb kt ∧ MLeads St ℓ p₀ ℓb⌝ ∧
        (evLog Zs' Ds' ∗ TokT (Val := Val) St S ∗
          IslandsI.Key e KMode.edit ((C', ℓ) : LCode Loc K B) ((P, ℓ) : LCode Loc K B) ∗ shrI ρb b.atom ℓb)) := by
  iintro ⟨#Hw, #HE, HT, HK⟩
  ihave #Ha := (openable_of_at (GF := GF) (Loc := Loc) (K := K) (B := B) he heh) $$ Hw
  imod (IslandsG.key_lvl (interp := interpI) (s := e) (c := ((C, ℓ) : LCode Loc K B)) (p := ((P, ℓ) : LCode Loc K B)))
    $$ HK with ⟨HK, %l₁, #Hl⟩
  imod (IslandsOpenTriv.take (interp := interpI) (s := e) (c := ((C, ℓ) : LCode Loc K B)) (p := ((P, ℓ) : LCode Loc K B))
    (l := l₁)) $$ [HK] with ⟨HS, HH⟩
  · isplitl []; iexact Ha; isplitl [HK]; iexact HK; iexact Hl
  ihave HS := (show SeatedC l₁ (Islands2.Seat.SeatCodes.seat ((P, ℓ) : LCode Loc K B)) ((C, ℓ) : LCode Loc K B)
    (interpI (C, ℓ)) ⊢@{T} PosR (some l₁) C ℓ from .rfl) $$ HS
  imod (ih C ℓ R_C Zs Ds (some l₁) S trivial hf hRC hd hF hS (fun h => by cases h)) $$ [HT HS]
    with ⟨%Zs', %Ds', %C', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, -, -⟩, #HE', HT, HS, HZ⟩
  · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HT]; iexact HT; iexact HS
  ihave HS := (show PosR (some l₁) C' ℓ ⊢@{T} GuardC l₁ (Islands2.Seat.SeatCodes.seat ((P, ℓ) : LCode Loc K B))
    ((C', ℓ) : LCode Loc K B) (interpI (C', ℓ)) from seatR_guardR) $$ HS
  imod (IslandsG.put (interp := interpI) (s := e) (c := ((C, ℓ) : LCode Loc K B)) (p := ((P, ℓ) : LCode Loc K B))
    (c' := ((C', ℓ) : LCode Loc K B)) (l := l₁)) $$ [HH HS] with HK
  · isplitl [HH]; iexact HH; isplitl []; iexact Hl; iexact HS
  imodintro
  iexists Zs', Ds', C', R', ρb, ℓb
  isplit
  · ipureintro; exact ⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld⟩
  isplitl []; iexact HE'
  isplitl [HT]; iexact HT
  isplitl [HK]; iexact HK; iexact HZ

/-- An openable key at the node: its content walked; the order law of the node's type is asked for. -/
theorem rowN_key {pre : Prop} {C P Cτ Cτ' : Share CAtom K B} {e : Slot} {L₀ : Layout B} {ℓ : Loc} {p₀ : List WStep}
    (he : dead w e = false) (heh : e.atom ∉ w.hid) (ih : WN (GF := GF) (Val := Val) St w b kt false p₀ Cτ Cτ')
    (hlaw : ∀ {R_C : Share CAtom K B}, LeF LeHf w (.life (.edit R_C P) e (.none L₀)) τ →
      SolidLe w (.life (.edit R_C P) e (.none L₀)) τ →
      LeF LeHf w R_C Cτ ∧ SolidLe w R_C Cτ ∧ ∀ R' : Share CAtom K B, ResN b w R_C Cτ R' Cτ' →
        ResN b w (.life (.edit R_C P) e (.none L₀)) τ (.life (.edit R' P) e (.none L₀)) τ') :
    WK (GF := GF) (Val := Val) St w b kt r p₀ τ τ' pre (.life (.edit C P) e (.none L₀)) ℓ := by
  intro R Zs Ds g S _ hf hR hd hF hS _
  have hea : e.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at he
  obtain ⟨R_C, rfl, hRC⟩ := ResF.kinds_live (fun h => hea (hd _ h)) hR
  obtain ⟨hFC, hSC, hN'⟩ := hlaw hF hS
  cases g with
  | some l =>
    iintro ⟨_, _, _, HP⟩
    ihave %hf := (show PosR (some l) (.life (.edit C P) e (.none L₀)) ℓ ⊢@{T} ⌜False⌝ from
      (seatR_keyOnly_false (GF := GF) (l := l) (C := C) (P := P) (a := e) (L := L₀) (ℓ := ℓ)).trans false_elim) $$ HP
    exact hf.elim
  | none =>
    iintro ⟨#Hw, #HE, HT, HP⟩
    ihave ⟨#HL, HK⟩ := (show PosR none (.life (.edit C P) e (.none L₀)) ℓ ⊢@{T} liftI (Mem.laid ℓ L₀) ∗
      IslandsI.Key e KMode.edit ((C, ℓ) : LCode Loc K B) ((P, ℓ) : LCode Loc K B) by
        simp only [PosR]; rw [rawI_edit]) $$ HP
    imod (editN_core (GF := GF) (Val := Val) (S := S) hea heh ih hf hRC hd hFC hSC) $$ [HT HK]
      with ⟨%Zs', %Ds', %C', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld⟩, #HE', HT, HK, HZ⟩
    · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HT]; iexact HT; iexact HK
    imodintro
    iexists Zs', Ds', .life (.edit C' P) e (.none L₀), .life (.edit R' P) e (.none L₀), ρb, ℓb
    isplit
    · ipureintro
      exact ⟨hz, hd', hdd, hfun, same_edit hsm, .edit hR', hN' R' hN, hkt, hld, rfl, fun _ => rfl⟩
    isplitl []; iexact HE'
    isplitl [HT]; iexact HT
    isplitl [HK]
    · iapply (show liftI (Mem.laid ℓ L₀) ∗ IslandsI.Key e KMode.edit ((C', ℓ) : LCode Loc K B) ((P, ℓ) : LCode Loc K B)
        ⊢@{T} PosR none (.life (.edit C' P) e (.none L₀)) ℓ by simp only [PosR]; rw [rawI_edit])
      isplitl []; iexact HL; iexact HK
    iexact HZ

/-- An openable owner at the node: its continuation is hollow by its guard; its content walked. -/
theorem rowN_own {pre : Prop} {C P κ Cτ Cτ' : Share CAtom K B} {e : Slot} {ℓ : Loc} {p₀ : List WStep}
    (he : dead w e = false) (hk : κ.isNone = false) (ih : WN (GF := GF) (Val := Val) St w b kt false p₀ Cτ Cτ')
    (hlaw : ∀ {R_C : Share CAtom K B}, κ.hollow (dead w) = true → LeF LeHf w (.life (.edit R_C P) e κ) τ →
      SolidLe w (.life (.edit R_C P) e κ) τ →
      e.atom ∉ w.hid ∧ LeF LeHf w R_C Cτ ∧ SolidLe w R_C Cτ ∧ ∀ R' : Share CAtom K B, ResN b w R_C Cτ R' Cτ' →
        ResN b w (.life (.edit R_C P) e κ) τ (.life (.edit R' P) e κ) τ') :
    WK (GF := GF) (Val := Val) St w b kt r p₀ τ τ' pre (.life (.edit C P) e κ) ℓ := by
  have hnn : ∀ L, κ ≠ .none L := by intro L h; subst h; simp [Share.isNone] at hk
  intro R Zs Ds g S _ hf hR hd hF hS _
  have hea : e.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at he
  obtain ⟨R_C, rfl, hRC⟩ := ResF.kinds_live (fun h => hea (hd _ h)) hR
  have hrun : κ.hollow (dead w) = true → now (· = w) ∗ evLog Zs Ds ∗ TokT (Val := Val) St S ∗
      IslandsI.KeyO e ((C, ℓ) : LCode Loc K B) ((P, ℓ) : LCode Loc K B) ⊢@{T}
      upd iprop(∃ (Zs' : SLog Loc K B) (Ds' : List Atom) (C' R' ρb : Share CAtom K B) (ℓb : Loc),
        ⌜Zs ⊆ Zs' ∧ Ds ⊆ Ds' ∧ (∀ m ∈ Ds', m ∈ w.dead) ∧ FunL (finOf Zs') ∧
          ResCore.same (finOf Zs') (· ∈ Ds') (.life (.edit C P) e κ, ℓ) (.life (.edit C' P) e κ, ℓ) ∧
          ResCore.Res (finOf Zs') (· ∈ Ds') (.life (.edit C' P) e κ, ℓ) (.life (.edit R' P) e κ) ∧
          ResN b w (.life (.edit R_C P) e κ) τ (.life (.edit R' P) e κ) τ' ∧ LeF LeHf w ρb kt ∧ MLeads St ℓ p₀ ℓb⌝ ∧
        (evLog Zs' Ds' ∗ TokT (Val := Val) St S ∗
          IslandsI.KeyO e ((C', ℓ) : LCode Loc K B) ((P, ℓ) : LCode Loc K B) ∗ shrI ρb b.atom ℓb)) := by
    intro hh
    obtain ⟨heh, hFC, hSC, hN'⟩ := hlaw hh hF hS
    iintro ⟨#Hw, #HE, HT, HK⟩
    ihave #Ha := (alive_of_at (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) hea) $$ Hw
    ihave #HOp := (openable_of_at (GF := GF) (Loc := Loc) (K := K) (B := B) hea heh) $$ Hw
    imod (IslandsO.own_unmark (interp := interpI) (s := e) (c := ((C, ℓ) : LCode Loc K B))
      (p := ((P, ℓ) : LCode Loc K B))) $$ [HK] with HK
    · isplitl []; iexact Ha; iexact HK
    imod (editN_core (GF := GF) (Val := Val) (S := S) hea heh ih hf hRC hd hFC hSC) $$ [HT HK]
      with ⟨%Zs', %Ds', %C', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld⟩, #HE', HT, HK, HZ⟩
    · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HT]; iexact HT; iexact HK
    imod (IslandsOpenTriv.own_mark (interp := interpI) (s := e) (c := ((C', ℓ) : LCode Loc K B))
      (p := ((P, ℓ) : LCode Loc K B))) $$ [HK] with HK
    · isplitl []; iexact HOp; iexact HK
    imodintro
    iexists Zs', Ds', C', R', ρb, ℓb
    isplit
    · ipureintro; exact ⟨hz, hd', hdd, hfun, same_edit hsm, .edit hR', hN' R' hN, hkt, hld⟩
    isplitl []; iexact HE'
    isplitl [HT]; iexact HT
    isplitl [HK]; iexact HK; iexact HZ
  have hrp : (Share.life (.edit C P) e κ).RefPointee = false := by
    cases κ with
    | none L => exact (hnn L rfl).elim
    | _ => rfl
  cases g with
  | none =>
    iintro ⟨#Hw, #HE, HT, HP⟩
    ihave #Ha := (alive_of_at (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) hea) $$ Hw
    ihave ⟨#HL, HK, HO⟩ := (show PosR none (.life (.edit C P) e κ) ℓ ⊢@{T} liftI (Mem.laid ℓ κ.layout) ∗
      IslandsI.KeyO e ((C, ℓ) : LCode Loc K B) ((P, ℓ) : LCode Loc K B) ∗ ownerK e.atom e P κ ℓ by
        simp only [PosR]; rw [rawI_owner hnn]) $$ HP
    ihave ⟨#HG, HO⟩ := (ownerK_guard (GF := GF) (Loc := Loc) (K := K) (B := B) (a := e.atom) (s := e) (P := P)
      (σ := κ) (ℓ := ℓ)) $$ HO
    ihave #Hh := (hollow_of_guardN (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) (e := e.atom) (κ := κ))
      $$ [Ha HG]
    · isplitl []; iexact Ha; iexact HG
    ihave %hh := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
      (ν := fun w => κ.hollow (Worlds.dead w) = true)) $$ [Hw Hh]
    · isplitl []; iexact Hw; iexact Hh
    imod (hrun hh) $$ [HT HK] with ⟨%Zs', %Ds', %C', %R', %ρb, %ℓb, %hok, #HE', HT, HK, HZ⟩
    · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HT]; iexact HT; iexact HK
    obtain ⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld⟩ := hok
    imodintro
    iexists Zs', Ds', .life (.edit C' P) e κ, .life (.edit R' P) e κ, ρb, ℓb
    isplit
    · ipureintro
      exact ⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, rfl, fun h => by rw [hrp] at h; cases h⟩
    isplitl []; iexact HE'
    isplitl [HT]; iexact HT
    isplitl [HK HO]
    · iapply (show liftI (Mem.laid ℓ κ.layout) ∗ IslandsI.KeyO e ((C', ℓ) : LCode Loc K B) ((P, ℓ) : LCode Loc K B) ∗
        ownerK e.atom e P κ ℓ ⊢@{T} PosR none (.life (.edit C' P) e κ) ℓ by simp only [PosR]; rw [rawI_owner hnn])
      isplitl []; iexact HL; isplitl [HK]; iexact HK; iexact HO
    iexact HZ
  | some l =>
    iintro ⟨#Hw, #HE, HT, HP⟩
    ihave #Ha := (alive_of_at (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) hea) $$ Hw
    ihave HP := (show PosR (some l) (.life (.edit C P) e κ) ℓ ⊢@{T} SeatR l (.life (.edit C P) e κ) ℓ from .rfl) $$ HP
    ihave ⟨⟨#HL, #HG, HK⟩, HO⟩ := (seatR_owner_dec' (GF := GF) (l := l) (C := C) (P := P) (σ' := κ) (a := e) (ℓ := ℓ)
      hnn) $$ HP
    ihave #Hh := (hollow_of_guardN (GF := GF) (Val := Val) (Loc := Loc) (K := K) (B := B) (e := e.atom) (κ := κ))
      $$ [Ha HG]
    · isplitl []; iexact Ha; iexact HG
    ihave %hh := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
      (ν := fun w => κ.hollow (Worlds.dead w) = true)) $$ [Hw Hh]
    · isplitl []; iexact Hw; iexact Hh
    imod (hrun hh) $$ [HT HK] with ⟨%Zs', %Ds', %C', %R', %ρb, %ℓb, %hok, #HE', HT, HK, HZ⟩
    · isplitl []; iexact Hw; isplitl []; iexact HE; isplitl [HT]; iexact HT; iexact HK
    obtain ⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld⟩ := hok
    imodintro
    iexists Zs', Ds', .life (.edit C' P) e κ, .life (.edit R' P) e κ, ρb, ℓb
    isplit
    · ipureintro
      exact ⟨hz, hd', hdd, hfun, hsm, hR', hN, hkt, hld, rfl, fun h => by rw [hrp] at h; cases h⟩
    isplitl []; iexact HE'
    isplitl [HT]; iexact HT
    isplitl [HK HO]
    · iapply (show SeatR l (.life (.edit C' P) e κ) ℓ ⊢@{T} PosR (some l) (.life (.edit C' P) e κ) ℓ from .rfl)
      iapply (seatR_owner_mk (GF := GF) (l := l) (C := C') (P := P) (σ' := κ) (a := e) (ℓ := ℓ) hnn)
      isplitl [HK]
      · isplitl []; iexact HL; isplitl []; iexact HG; iexact HK
      iexact HO
    iexact HZ

theorem endCell_res {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {σ R : Share CAtom K B} {ℓ : Loc}
    (hc : EndCell σ) (hR : ResCore.Res L D (σ, ℓ) R) : EndCell R := by
  cases hc with
  | val k => cases hR; exact .val k
  | tuple σs => obtain ⟨ρs, rfl, -⟩ := ResF.inv_tuple hR; exact .tuple ρs
  | variant bt n σs => obtain ⟨ρs, rfl, -⟩ := ResF.inv_con hR; exact .variant bt n ρs
  | ptr bt x =>
    rcases ResF.inv_ptr hR with rfl | ⟨y, X, ℓ', ρ, -, -, rfl, -⟩
    · exact .ptr bt x
    · exact .ptr bt _
  | fn k ats bt => cases hR; exact .fn k ats bt
  | ex ats bt n σs => obtain ⟨ρs, rfl, -⟩ := ResF.inv_exCon hR; exact .ex ats bt n ρs

theorem wOutN_mono {τ₁ τ₁' τ₂ τ₂' : Share CAtom K B} {Zs : SLog Loc K B} {Ds : List Atom} {σ R : Share CAtom K B}
    {ℓ : Loc} {g : Option ℚ} {S : List Slot}
    (hN : ∀ R' : Share CAtom K B, ResN b w R τ₁ R' τ₁' → ResN b w R τ₂ R' τ₂') :
    WOutN (GF := GF) (Val := Val) St w b kt τ₁' Zs Ds σ ℓ p R τ₁ g S ⊢@{T}
      WOutN (GF := GF) (Val := Val) St w b kt τ₂' Zs Ds σ ℓ p R τ₂ g S := by
  iintro ⟨%Zs', %Ds', %σ', %R', %ρb, %ℓb, %⟨hz, hd', hdd, hfun, hsm, hR', hN', hkt, hld, hnn, hrp⟩, H⟩
  iexists Zs', Ds', σ', R', ρb, ℓb
  isplit
  · ipureintro; exact ⟨hz, hd', hdd, hfun, hsm, hR', hN R' hN', hkt, hld, hnn, hrp⟩
  iexact H

theorem endCell_kind {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {σ R : Share CAtom K B} {ℓ : Loc}
    (hc : EndCell σ) (hR : ResCore.Res L D (σ, ℓ) R) :
    (∃ k, σ = .val k ∧ R = .val k) ∨ (∃ σs ρs, σ = .tuple σs ∧ R = .tuple ρs) ∨
      (∃ bt n σs ρs, σ = .variant bt [(n, σs)] ∧ R = .variant bt [(n, ρs)]) ∨
      (∃ bt x x', σ = .ptr bt x ∧ R = .ptr bt x') ∨ (∃ k ats bt, σ = .fn (.decl k) ats bt ∧ R = σ) ∨
      (∃ ats bt n σs ρs, σ = .ex ats (.variant bt [(n, σs)]) ∧ R = .ex ats (.variant bt [(n, ρs)])) := by
  cases hc with
  | val k => cases hR; exact .inl ⟨k, rfl, rfl⟩
  | tuple σs => obtain ⟨ρs, rfl, -⟩ := ResF.inv_tuple hR; exact .inr (.inl ⟨σs, ρs, rfl, rfl⟩)
  | variant bt n σs => obtain ⟨ρs, rfl, -⟩ := ResF.inv_con hR; exact .inr (.inr (.inl ⟨bt, n, σs, ρs, rfl, rfl⟩))
  | ptr bt x =>
    rcases ResF.inv_ptr hR with rfl | ⟨y, X, ℓ', ρ, -, -, rfl, -⟩
    · exact .inr (.inr (.inr (.inl ⟨bt, x, x, rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inl ⟨bt, _, _, rfl, rfl⟩)))
  | fn k ats bt => cases hR; exact .inr (.inr (.inr (.inr (.inl ⟨k, ats, bt, rfl, rfl⟩))))
  | ex ats bt n σs =>
    obtain ⟨ρs, rfl, -⟩ := ResF.inv_exCon hR
    exact .inr (.inr (.inr (.inr (.inr ⟨ats, bt, n, σs, ρs, rfl, rfl⟩))))

private theorem leF_edit_not_hid {C P κ Cτ Pτ κτ : Share CAtom K B} {e a' : CAtom}
    (ha' : dead w a' = false) (ha'h : a'.atom ∉ w.hid) (he : dead w e = false)
    (hκ : κ.hollow (dead w) = true) (hF : LeF LeHf w (.life (.edit C P) e κ) (.life (.edit Cτ Pτ) a' κτ)) :
    e.atom ∉ w.hid := by
  have m := leF_iff.1 hF w le_rfl
  simp only [Share.hdR, he, ha', Bool.false_eq_true, ite_false, Access.headR, hκ, ite_true, Head.MatchRfQ] at m
  rcases m with ⟨h, -⟩ | m
  · split at h <;> simp [Head.hollow] at h
  · have hdom : ∀ u, w ≤ u → dead u e → dead u a' := by
      split at m
      · exact m.2.2.2.2.1
      · simp [Head.MatchSfQ, Head.isAbsurd] at m
    intro heh
    have hda' : a'.atom ∈ (w.kill {e.atom}).dead :=
      IslandsReal.dead_iff.1 (hdom (w.kill {e.atom}) (w.le_kill {e.atom})
        (IslandsReal.dead_iff.2 ⟨e.atom, .inr rfl, w.le_refl _⟩))
    obtain ⟨c, hc | hc, hac⟩ := hda'
    · exact absurd (IslandsReal.dead_iff.2 (w.dead_down hac hc)) (by simp [ha'])
    · exact ha'h (w.hid_down hac (hc ▸ heh))

/-- THE WALK ALONG BC's PATH: every `TyCLS` node walks, at every unfolding below its type. -/
theorem walkTyCLS (hb : b.atom ∉ w.dead) (hk : kt.silent (fun _ => true) = false)
    {ix : List Nat} {r : Bool} {p : List WStep} {τ τ' : Share CAtom K B}
    (h : TyCLS (fun a => a.atom ∉ w.hid) b w kt ix r p τ τ') :
    WN (GF := GF) (Val := Val) St w b kt r p τ τ' := by
  induction h with
  | here => exact walkHere hb hk
  | @tuple ix₀ r₀ τs i τ₀ τ₀' p₀ hτi _ ih =>
    have hτ : (Share.tuple τs : Share CAtom K B).hollow (dead w) = false := by simp [Share.hollow]
    refine walkNode hτ ?_
    intro σ ℓ R Zs Ds g S hp hf hR hd hF hS hr
    have ⟨hE, hG⟩ := hp
    rcases endN_cases hE hG hR (fun a h => hd a h) hF hτ (fun U a L₀ e ha => by
        subst e
        rcases ResF.inv_read hR with rfl | ⟨ρ', L₁, -, e, rfl, -⟩
        · exact not_leF_read ha hF hτ (fun _ _ h => by simp [Share.hdR] at h)
        · exact not_leF_read ha hF hτ (fun _ _ h => by simp [Share.hdR] at h)) with hc | hv | ⟨C, P, e, κ, rfl, he⟩
    · have m := leF_iff.1 hF w le_rfl
      rcases endCell_kind hc hR with ⟨k, rfl, rfl⟩ | ⟨σs, ρs, rfl, rfl⟩ | ⟨bt, n, σs, ρs, rfl, rfl⟩ |
          ⟨bt, x, x', rfl, rfl⟩ | ⟨k, ats, bt, rfl, rfl⟩ | ⟨ats, bt, n, σs, ρs, rfl, rfl⟩
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
      · exact rowN_fld hτi ih _ Zs Ds g S hp hf hR hd hF hS hr
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
      · simp [Share.hdR, Head.ofEx, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
    · exact rowN_void hv _ Zs Ds g S hp hf hR hd hF hS hr
    · have hea : e.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at he
      obtain ⟨R_C, rfl, -⟩ := ResF.kinds_live (fun h => hea (hd _ h)) hR
      cases hh : κ.hollow (dead w)
      · have hk' : κ.isNone = false := by cases κ <;> simp_all [Share.isNone, Share.hollow]
        exact rowN_ownS he hk' hh _ Zs Ds g S hp hf hR hd hF hS hr
      · obtain ⟨_, _, _, _, _, h, -⟩ := leF_edit_match he hh hF hτ
        simp [Share.hdR] at h
  | @con ix₀ r₀ t n τs i τ₀ τ₀' p₀ hτi _ ih =>
    have hτ : (Share.con t n τs : Share CAtom K B).hollow (dead w) = false := by simp [Share.hollow]
    refine walkNode hτ ?_
    intro σ ℓ R Zs Ds g S hp hf hR hd hF hS hr
    have ⟨hE, hG⟩ := hp
    rcases endN_cases hE hG hR (fun a h => hd a h) hF hτ (fun U a L₀ e ha => by
        subst e
        rcases ResF.inv_read hR with rfl | ⟨ρ', L₁, -, e, rfl, -⟩
        · exact not_leF_read ha hF hτ (fun _ _ h => by simp [Share.hdR] at h)
        · exact not_leF_read ha hF hτ (fun _ _ h => by simp [Share.hdR] at h)) with hc | hv | ⟨C, P, e, κ, rfl, he⟩
    · have m := leF_iff.1 hF w le_rfl
      rcases endCell_kind hc hR with ⟨k, rfl, rfl⟩ | ⟨σs, ρs, rfl, rfl⟩ | ⟨bt, n', σs, ρs, rfl, rfl⟩ |
          ⟨bt, x, x', rfl, rfl⟩ | ⟨k, ats, bt, rfl, rfl⟩ | ⟨ats, bt, n', σs, ρs, rfl, rfl⟩
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
      · exact rowN_cfld hτi ih _ Zs Ds g S hp hf hR hd hF hS hr
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
      · simp [Share.hdR, Head.ofEx, Head.MatchRfQ, Head.MatchSfQ, Head.hollow] at m
    · exact rowN_void hv _ Zs Ds g S hp hf hR hd hF hS hr
    · have hea : e.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at he
      obtain ⟨R_C, rfl, -⟩ := ResF.kinds_live (fun h => hea (hd _ h)) hR
      cases hh : κ.hollow (dead w)
      · have hk' : κ.isNone = false := by cases κ <;> simp_all [Share.isNone, Share.hollow]
        exact rowN_ownS he hk' hh _ Zs Ds g S hp hf hR hd hF hS hr
      · obtain ⟨_, _, _, _, _, h, -⟩ := leF_edit_match he hh hF hτ
        simp [Share.hdR] at h
  | @ptr ix₀ r₀ t τ₀ τ₀' p₀ hτh _ ih =>
    have hτ' : (Head.ptr t τ₀ : Head CAtom K B).hollow (dead w) = false := by
      cases hr : Leaf.isRef (K := K) t
      · simp [Head.hollow, hr]
      · simp [Head.hollow, hr, hτh hr]
    have hτ : (Share.ptr t τ₀ : Share CAtom K B).hollow (dead w) = false := by
      simpa [Head.hollow, Share.hollow] using hτ'
    refine walkNode hτ ?_
    intro σ ℓ R Zs Ds g S hp hf hR hd hF hS hr
    have ⟨hE, hG⟩ := hp
    rcases endN_cases hE hG hR (fun a h => hd a h) hF hτ (fun U a L₀ e ha => by
        subst e
        rcases ResF.inv_read hR with rfl | ⟨ρ', L₁, -, e, rfl, -⟩
        · exact not_leF_read ha hF hτ (fun _ _ h => by simp [Share.hdR] at h)
        · exact not_leF_read ha hF hτ (fun _ _ h => by simp [Share.hdR] at h)) with hc | hv | ⟨C, P, e, κ, rfl, he⟩
    · have m := leF_iff.1 hF w le_rfl
      rcases endCell_kind hc hR with ⟨k, rfl, rfl⟩ | ⟨σs, ρs, rfl, rfl⟩ | ⟨bt, n', σs, ρs, rfl, rfl⟩ |
          ⟨bt, x, x', rfl, rfl⟩ | ⟨k, ats, bt, rfl, rfl⟩ | ⟨ats, bt, n', σs, ρs, rfl, rfl⟩
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, hτ'] at m
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, hτ'] at m
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, hτ'] at m
      · exact rowN_deref hτh ih _ Zs Ds g S hp hf hR hd hF hS hr
      · simp [Share.hdR, Head.MatchRfQ, Head.MatchSfQ, hτ'] at m
      · simp [Share.hdR, Head.ofEx, Head.MatchRfQ, Head.MatchSfQ, hτ'] at m
    · exact rowN_void hv _ Zs Ds g S hp hf hR hd hF hS hr
    · have hea : e.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at he
      obtain ⟨R_C, rfl, -⟩ := ResF.kinds_live (fun h => hea (hd _ h)) hR
      cases hh : κ.hollow (dead w)
      · have hk' : κ.isNone = false := by cases κ <;> simp_all [Share.isNone, Share.hollow]
        exact rowN_ownS he hk' hh _ Zs Ds g S hp hf hR hd hF hS hr
      · obtain ⟨_, _, _, _, _, h, -⟩ := leF_edit_match he hh hF hτ
        simp [Share.hdR] at h
  | @key ix₀ Cτ Pτ Cτ' a' L p₀ ha' ha'h _ ih =>
    have hτ : (Share.life (.edit Cτ Pτ) a' (.none L) : Share CAtom K B).hollow (dead w) = false := by
      simp [Share.hollow, ha']
    refine walkNode hτ ?_
    intro σ ℓ R Zs Ds g S hp hf hR hd hF hS hr
    have ⟨hE, hG⟩ := hp
    rcases endN_cases hE hG hR (fun a h => hd a h) hF hτ (fun U a L₀ e ha => by
        subst e
        rcases ResF.inv_read hR with rfl | ⟨ρ', L₁, -, e, rfl, -⟩
        · exact not_leF_read ha hF hτ (fun T₀ L' h => by rcases edit_hdR_cases ha' h with h | h <;> cases h)
        · exact not_leF_read ha hF hτ (fun T₀ L' h => by rcases edit_hdR_cases ha' h with h | h <;> cases h))
      with hc | hv | ⟨C, P, e, κ, rfl, he⟩
    · exact (leF_cell_edit ha' (endCell_res hc hR) hF).elim
    · exact rowN_void hv _ Zs Ds g S hp hf hR hd hF hS hr
    · by_cases hn : ∃ L₀, κ = .none L₀
      · obtain ⟨L₀, rfl⟩ := hn
        have hea : e.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at he
        obtain ⟨R_C, rfl, hRC⟩ := ResF.kinds_live (fun h => hea (hd _ h)) hR
        have heh : e.atom ∉ w.hid := leF_edit_not_hid ha' ha'h he rfl hF
        refine rowN_key he heh ih (fun {R_C} hF' _ => ⟨leF_edit_edit ha' he rfl hF',
          fun _ => evLe_of_leF_edit he ha' rfl rfl hF', fun R' hN => resN_own ha' rfl rfl (fun _ => rfl) hN⟩)
          _ Zs Ds g S hp hf hR hd hF hS hr
      · have := hr rfl
        cases κ with
        | none L₀ => exact (hn ⟨L₀, rfl⟩).elim
        | _ => simp [Share.RefPointee] at this
  | @own ix₀ r₀ Cτ Pτ κτ Cτ' a' p₀ ha' ha'h hκτn _ ih =>
    have hτ : (Share.life (.edit Cτ Pτ) a' κτ : Share CAtom K B).hollow (dead w) = false := by
      simp [Share.hollow, ha']
    refine walkNode hτ ?_
    intro σ ℓ R Zs Ds g S hp hf hR hd hF hS hr
    have ⟨hE, hG⟩ := hp
    rcases endN_cases hE hG hR (fun a h => hd a h) hF hτ (fun U a L₀ e ha => by
        subst e
        rcases ResF.inv_read hR with rfl | ⟨ρ', L₁, -, e, rfl, -⟩
        · exact not_leF_read ha hF hτ (fun T₀ L' h => by rcases edit_hdR_cases ha' h with h | h <;> cases h)
        · exact not_leF_read ha hF hτ (fun T₀ L' h => by rcases edit_hdR_cases ha' h with h | h <;> cases h))
      with hc | hv | ⟨C, P, e, κ, rfl, he⟩
    · exact (leF_cell_edit ha' (endCell_res hc hR) hF).elim
    · exact rowN_void hv _ Zs Ds g S hp hf hR hd hF hS hr
    · have hlaw : ∀ {R_C : Share CAtom K B}, κ.hollow (dead w) = true →
          LeF LeHf w (.life (.edit R_C P) e κ) (.life (.edit Cτ Pτ) a' κτ) →
          SolidLe w (.life (.edit R_C P) e κ) (.life (.edit Cτ Pτ) a' κτ) →
          e.atom ∉ w.hid ∧ LeF LeHf w R_C Cτ ∧ SolidLe w R_C Cτ ∧ ∀ R' : Share CAtom K B, ResN b w R_C Cτ R' Cτ' →
            ResN b w (.life (.edit R_C P) e κ) (.life (.edit Cτ Pτ) a' κτ) (.life (.edit R' P) e κ)
              (.life (.edit Cτ' Pτ) a' κτ) := fun {R_C} hh hF' _ => by
        obtain ⟨_, _, _, _, _, hhd, -⟩ := leF_edit_match he hh hF' hτ
        have hκτh := edit_hdR_hollow ha' hhd
        exact ⟨leF_edit_not_hid ha' ha'h he hh hF', leF_edit_edit ha' he hh hF',
          fun _ => evLe_of_leF_edit he ha' hh hκτh hF',
          fun R' hN => resN_own ha' hh hκτh (fun h => by rw [hκτn] at h; cases h) hN⟩
      by_cases hn : ∃ L₀, κ = .none L₀
      · obtain ⟨L₀, rfl⟩ := hn
        have hea : e.atom ∉ w.dead := fun h => by simp [World.dead_iff.2 h] at he
        obtain ⟨R_C, rfl, hRC⟩ := ResF.kinds_live (fun h => hea (hd _ h)) hR
        have heh : e.atom ∉ w.hid := leF_edit_not_hid ha' ha'h he rfl hF
        exact rowN_key he heh ih (fun hF' hS' => (hlaw rfl hF' hS').2) _ Zs Ds g S hp hf hR hd hF hS hr
      · have hk' : κ.isNone = false := by cases κ <;> simp_all [Share.isNone]
        exact rowN_own he hk' ih hlaw _ Zs Ds g S hp hf hR hd hF hS hr
  | @lendR ix₀ r₀ s τ₀ τ₀' p₀ _ ih =>
    intro σ ℓ R Zs Ds g S hp hf hR hd hF hS hr
    exact (ih σ ℓ R Zs Ds g S hp hf hR hd
      (leF_iff.2 fun v hv => by simpa [Share.hdR] using leF_iff.1 hF v hv) hS.showR hr).trans
      (IslandsG.upd_mono (wOutN_mono fun R' h => h.lendR))
  | @loanR ix₀ r₀ t τ₀ τ₀' p₀ ht _ ih =>
    intro σ ℓ R Zs Ds g S hp hf hR hd hF hS hr
    exact (ih σ ℓ R Zs Ds g S hp hf hR hd
      (leF_iff.2 fun v hv => by simpa [Share.hdR, Worlds.dead_mono hv ht] using leF_iff.1 hF v hv) (hS.loanR ht)
      hr).trans (IslandsG.upd_mono (wOutN_mono fun R' h => h.loanR ht))

end Res

end BorrowCheck.BL.RawI
