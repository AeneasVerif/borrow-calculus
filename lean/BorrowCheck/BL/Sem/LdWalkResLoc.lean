module

public import BorrowCheck.BL.Sem.ShareRLoc
public import BorrowCheck.BL.Sem.NavRLoc
public import BorrowCheck.BL.Sem.LdWalkLoc
public import BorrowCheck.BL.Sem.CellLoc
public import BorrowCheck.BL.Sem.SeatSolidLoc

@[expose] public noncomputable section

/-! L4, located: the custody walk on resources (`lodger-r12.md` §7.2, §7.3; `complete-proof-final.md` §2.3,
    "Enter-SharedLoan at `noDerefShr`"). One law per row of the pure walk `ResCore.Walk` over the interface
    classes; `walk_res` by induction on the walk: the owner's raw form at the witness code (`PosR g`, `g = some l`
    the guarded form) and the writer's token give the raw form at a walked code, the share of the base content and
    the token back with its stack. `walk_res_rdI`: the same for the judgement's token `∃ n, RdI n`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B]

/-- A content that can be seated: a cell, a claim, a lender, under pins. -/
inductive Seatable : Share CAtom K B → Prop
  | cell {σ : Share CAtom K B} : CellHead σ → Seatable σ
  | claim {t : CAtom} {P : Share CAtom K B} : Seatable (.life .none t P)
  | «show» {s : CAtom} {X : Share CAtom K B} : Seatable (.life .show s X)
  | pin {y : Nat} {σ : Share CAtom K B} : Seatable σ → Seatable (.pin y σ)

theorem CellHead.refPointee_false : {σ : Share CAtom K B} → CellHead σ → σ.RefPointee = false
  | _, .val _ | _, .empty _ | _, .tuple _ | _, .variant _ _ _ | _, .ptr _ _ | _, .fn _ _ _ | _, .ex _ => rfl
  | _, .edit h => by cases h <;> rfl
  | _, .pin h => by simp only [Share.RefPointee]; exact CellHead.refPointee_false h

theorem Seatable.refPointee_false {σ : Share CAtom K B} (h : Seatable σ) : σ.RefPointee = false := by
  induction h with
  | cell h => exact h.refPointee_false
  | claim | «show» => rfl
  | pin _ ih => simpa [Share.RefPointee] using ih

/-- A code whose raw form is absurd: nobody holds such a base. -/
inductive RawVoid : Share CAtom K B → Prop
  | void {σ : Share CAtom K B} : σ.Void → RawVoid σ
  | alts {b : B} {x y : Nat × List (Share CAtom K B)} {zs : List (Nat × List (Share CAtom K B))} :
      RawVoid (.variant b (x :: y :: zs))
  | fnTy {k : K} {ats : List CAtom} {b : B} : RawVoid (.fn (.ty k) ats b)
  | pin {y : Nat} {σ : Share CAtom K B} : RawVoid σ → RawVoid (.pin y σ)
  | exAlts {ats : List CAtom} {b : B} {x y : Nat × List (Share CAtom K B)} {zs : List (Nat × List (Share CAtom K B))} :
      RawVoid (.ex ats (.variant b (x :: y :: zs)))

variable {D : Atom → Prop}

end Pure

section Res

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsFin GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsIdxW GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI]
  {Q : Share CAtom K B → Prop} {St : Mem.St GF}

local notation "T" => tProp GF (LCode Loc K B)

/-- The owner's raw form at a position: unguarded (`none`), or seated above `l`. -/
def PosR (g : Option ℚ) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  match g with
  | none => rawI σ ℓ
  | some l => SeatR l σ ℓ

/-- The writer's token at the stack `S`, at some epoch. -/
abbrev TokS (S : List Slot) : T := iprop(∃ n : Nat, IslandsIdxTok.WrN (interp := interpI) n S)

/-- The writer's token with the machine's state. -/
abbrev TokT (St : Mem.St GF) (S : List Slot) : T := iprop(TokS (Val := Val) S ∗ liftI (Mem.state St))

/-- The machine's place evaluation along a walk's path, read off the cells the walk crosses. -/
inductive MLeads (St : Mem.St GF) : Loc → List WStep → Loc → Prop
  | nil {ℓ : Loc} : MLeads St ℓ [] ℓ
  | fld {ℓ ℓb : Loc} {vs : List Val} {i : Nat} {p : List WStep} : Mem.reads St ℓ (Mem.tup (GF := GF) vs) →
      i < vs.length → MLeads St (LocGeom.field ℓ i) p ℓb → MLeads St ℓ (.fld i :: p) ℓb
  | cfld {ℓ ℓb : Loc} {v : Val} {bt : B} {n : Nat} {vs : List Val} {i : Nat} {p : List WStep} : Mem.reads St ℓ v →
      Mem.IsCon (GF := GF) v bt n vs → i < vs.length → MLeads St (LocGeom.cfield ℓ n i) p ℓb →
      MLeads St ℓ (.cfld n i :: p) ℓb
  | deref {ℓ ℓ' ℓb : Loc} {v : Val} {bt : B} {L : Layout B} {p : List WStep} : Mem.reads St ℓ v →
      Mem.IsPtr (GF := GF) v bt ℓ' L → (∀ v', Mem.reads St ℓ' v' → Mem.Fits (GF := GF) v' L) →
      MLeads St ℓ' p ℓb → MLeads St ℓ (.deref :: p) ℓb

theorem liftI_obs {A A' : IProp GF} {φ : Prop} (h : A ∗ A' ⊢ ⌜φ⌝) :
    liftI A ∗ liftI A' ⊢@{T} ⌜φ⌝ ∧ (liftI A ∗ liftI A') :=
  and_intro (liftI_sep.2.trans ((liftI_mono h).trans (liftI_pure_out (GF := GF) (C := LCode Loc K B)))) .rfl

theorem ptr_obs {ℓ ℓ' : Loc} {bt : B} {L : Layout B} :
    Mem.state St ∗ Mem.ptr (GF := GF) ℓ bt ℓ' L ⊢ ⌜∃ v, Mem.reads St ℓ v ∧ Mem.IsPtr (GF := GF) v bt ℓ' L ∧
      ∀ v', Mem.reads St ℓ' v' → Mem.Fits (GF := GF) v' L⌝ := by
  unfold Mem.ptr
  iintro ⟨HS, %v, Hp, %hp, #Hl⟩
  ihave ⟨%h1, HS, -⟩ := (and_intro (Mem.pt_reads (S := St) (ℓ := ℓ) (v := v)) .rfl) $$ [HS Hp]
  · isplitl [HS]; iexact HS; iexact Hp
  ihave %h2 := (Mem.laid_fits (S := St) (ℓ := ℓ') (L := L)) $$ [HS Hl]
  · isplitl [HS]; iexact HS; iexact Hl
  ipureintro
  exact ⟨v, h1, hp, h2⟩

theorem seatR_guardR {l : ℚ} {σ : Share CAtom K B} {ℓ : Loc} : SeatR l σ ℓ ⊢@{T} GuardR l σ ℓ :=
  rawI_seated_celled.trans (and_mono_left (pure_mono fun h => ⟨h, rfl⟩))

/-- A seatable content is seated at some level. -/
theorem rawI_seat {σ : Share CAtom K B} {ℓ : Loc} (hS : Seatable σ) :
    rawI σ ℓ ⊢@{T} upd iprop(∃ l : ℚ, SeatR l σ ℓ) := by
  induction hS with
  | cell h =>
    iintro H; imodintro; iexists 0; iapply (seatR_cell (GF := GF) (l := 0) h); iexact H
  | @claim t P =>
    rw [rawI_loan]
    iintro ⟨#HL, HC⟩
    imod (IslandsG.claim_lvl (interp := interpI) (s := t) (p := ((P, ℓ) : LCode Loc K B))) $$ HC with ⟨HC, %l, #Hl⟩
    imodintro
    iexists l - 1
    iapply (seatR_loan_mk (GF := GF) (l := l - 1) (l' := l) (a := t) (P := P) (ℓ := ℓ) (p' := (P, ℓ)) (by linarith))
    isplitl []; iexact HL; isplitl [HC]; iexact HC; iexact Hl
  | @«show» s X =>
    rw [RdrSwitch.hX (GF := GF) (Val := Val) (interp := interpI)]
    iintro ⟨%pk, HK⟩
    imod (IslandsG.show_lvl (interp := interpI) (s := s) (c := ((X, ℓ) : LCode Loc K B)) (p := pk)) $$ HK
      with ⟨HK, %l, %p', #Hl⟩
    imodintro
    iexists l - 1
    iapply (show GuardR (l - 1) (.life .show s X) ℓ ⊢@{T} SeatR (l - 1) (.life .show s X) ℓ from and_elim_r)
    iapply (guardR_show_key (GF := GF) (Val := Val) (l := l - 1) (l₁ := l) (s := s) (σ := X) (ℓ := ℓ) (pk := pk)
      (p' := p') (by linarith))
    isplitl [HK]; iexact HK; iexact Hl
  | @pin y σ _ ih =>
    rw [rawI_pin]
    iintro ⟨%hy, H⟩
    imod ih $$ H with ⟨%l, H⟩
    imodintro
    iexists l
    iapply (seatR_pin_mk (GF := GF) (l := l) (x := y) (σ₁ := σ) (ℓ := ℓ) hy); iexact H

theorem show_open {g : Option ℚ} {s : Slot} {X : Share CAtom K B} {ℓ : Loc} :
    PosR g (.life .show s X) ℓ ⊢@{T} upd iprop(∃ (pk p' : LCode Loc K B) (l' : ℚ), ⌜∀ l, g = some l → l < l'⌝ ∧
      (IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc K B) pk ∗ liftI (IslandsTok.LvlR s l' p'))) := by
  have hX : rawI (.life .show s X) ℓ ⊢@{T} ∃ pk, IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc K B) pk := by
    rw [RdrSwitch.hX (GF := GF) (Val := Val) (interp := interpI)]
  cases g with
  | none =>
    refine ((show PosR none (.life .show s X) ℓ ⊢@{T} rawI (.life .show s X) ℓ from .rfl).trans hX).trans ?_
    iintro ⟨%pk, HK⟩
    imod (IslandsG.show_lvl (interp := interpI) (s := s) (c := ((X, ℓ) : LCode Loc K B)) (p := pk)) $$ HK
      with ⟨HK, %l, %p', #Hl⟩
    imodintro
    iexists pk, p', l
    isplit
    · ipureintro; intro _ h; cases h
    isplitl [HK]; iexact HK; iexact Hl
  | some l =>
    refine (show PosR (some l) (.life .show s X) ℓ ⊢@{T} SeatR l (.life .show s X) ℓ from .rfl).trans ?_
    refine (seatR_ev (GF := GF) (fun h => by cases h)).trans ?_
    iintro ⟨%e, %l', %p', %⟨hh, -, hl⟩, HE, #Hl⟩
    have he : e.slot = s := by cases hh; rfl
    ihave #Hl := (show liftI (IslandsTok.LvlR e.slot l' p') ⊢@{T} liftI (IslandsTok.LvlR s l' p') by rw [he]) $$ Hl
    ihave HR := (holdsE_elim (P := rawI (GF := GF) (Val := Val) (.life .show s X) ℓ)) $$ HE
    ihave ⟨%pk, HK⟩ := hX $$ HR
    imodintro
    iexists pk, p', l'
    isplit
    · ipureintro; intro _ h; cases h; exact hl
    isplitl [HK]; iexact HK; iexact Hl

theorem show_close {g : Option ℚ} {s : Slot} {X : Share CAtom K B} {ℓ : Loc} {pk p' : LCode Loc K B} {l' : ℚ}
    (hl : ∀ l, g = some l → l < l') :
    IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc K B) pk ∗ liftI (IslandsTok.LvlR s l' p') ⊢@{T}
      PosR g (.life .show s X) ℓ := by
  cases g with
  | none =>
    have hX : (∃ pk, IslandsI.Key s KMode.show ((X, ℓ) : LCode Loc K B) pk) ⊢@{T} rawI (.life .show s X) ℓ := by
      rw [RdrSwitch.hX (GF := GF) (Val := Val) (interp := interpI)]
    refine (sep_elim_left.trans ?_).trans (hX.trans (show rawI (.life .show s X) ℓ ⊢@{T} PosR none (.life .show s X) ℓ from .rfl))
    exact exists_intro (Ψ := fun pk => IslandsI.Key (GF := GF) s KMode.show ((X, ℓ) : LCode Loc K B) pk) pk
  | some l =>
    exact (guardR_show_key (GF := GF) (Val := Val) (hl l rfl)).trans and_elim_r

theorem rawI_rawVoid : ∀ {σ : Share CAtom K B} {ℓ : Loc}, RawVoid σ → rawI σ ℓ ⊢@{T} False
  | _, _, .void h => rawI_void h
  | _, _, .alts => by rw [rawI, rawAltsI]
  | _, _, .fnTy => rawI_fnTy
  | _, _, .pin h => by rw [rawI]; exact and_elim_r.trans (rawI_rawVoid h)
  | _, _, .exAlts => by rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right

/-- A live owner is seated by its live claim (its dead branch meets the owner's life). -/
theorem seat_liveOwner {C P κ : Share CAtom K B} {a : CAtom} {ℓ : Loc} (hnn : ∀ L, κ ≠ .none L) :
    alive a.atom ∗ rawI (.life (.edit C P) a κ) ℓ ⊢@{T} upd iprop(∃ l : ℚ, SeatR l (.life (.edit C P) a κ) ℓ) := by
  rw [rawI_owner hnn]
  iintro ⟨#Ha, #HL, HK, HO⟩
  unfold ownerK
  icases HO with (⟨#Hd, HR⟩ | ⟨%t, %U, %lt, %ls, %⟨e, hlt⟩, #Hi, #HLU, HC, #Ht, #Hs⟩)
  · ihave %f := ((Timed.dead_alive (a := a.atom)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ [Hd Ha]
    · isplitl []; iexact Hd; iexact Ha
    exact f.elim
  subst e
  imodintro
  iexists lt - 1
  iapply (seatR_owner_mk (GF := GF) (l := lt - 1) (C := C) (P := P) (σ' := .life .none t U) (a := a) (ℓ := ℓ)
    (fun _ e => by cases e))
  isplitr [HC]
  · isplitl []; iexact HL
    isplitl []
    · unfold ownerGuard; iright; iexists t, U; isplit; ipureintro; rfl; iexact Hi
    iexact HK
  · iapply (seatK_mk_live (GF := GF) (l := lt - 1) (a := a.atom) (s := a) (t := t) (P := P) (U := U) (ℓ := ℓ)
      ⟨hlt, by linarith⟩)
    iframe HC; iframe Hi HLU Ht Hs

theorem posR_cell_dec {g : Option ℚ} {σ : Share CAtom K B} {ℓ : Loc} : PosR g σ ℓ ⊢@{T} rawI σ ℓ := by
  cases g with
  | none => exact .rfl
  | some l => exact seatedC_elim

theorem posR_cell_mk {g : Option ℚ} {σ : Share CAtom K B} {ℓ : Loc} (h : CellHead σ) : rawI σ ℓ ⊢@{T} PosR g σ ℓ := by
  cases g with
  | none => exact .rfl
  | some l => exact seatR_cell h

end Res

end BorrowCheck.BL.RawI
