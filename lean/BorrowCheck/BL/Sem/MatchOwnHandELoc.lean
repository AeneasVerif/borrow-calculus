module

public import BorrowCheck.BL.Sem.MatchOwnHandLoc

@[expose] public noncomputable section

/-! L4, located: the walk in hand with owner nodes at the head of a content held at an evidence end. The owner's key
    `KeyO` is never the end at the head, so it is taken out of the end; the continuation stays held at the end (in
    the hole when the owner is opened, `ownerR_openQE`). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Islands2 (Codes)
open Worlds (dead dead_mono)

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

theorem _root_.BorrowCheck.BL.RawI.HeadL.not_key {σ : Share CAtom K B} {ℓ : Loc} {e : Islands2.End (LCode Loc K B)}
    (h : HeadL σ ℓ e) : ∀ s m c p, e ≠ Islands2.End.key s m c p := by
  induction h with
  | pin _ ih => exact ih
  | owner _ ih => exact ih
  | claim => intro _ _ _ _ h; cases h
  | «show» => intro _ _ _ _ h; cases h

end Pure

section HandE

open BorrowCheck.BC FromBC

variable [Adts]
variable {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [IslandsOpenTriv GF (LCode Loc BCK Shape) interpI]
  [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

local notation "TP" => tProp GF (LCode Loc BCK Shape)

theorem holdsE_owner_out {e : EndL Loc BCK Shape} {C P σ : Share CAtom BCK Shape} {a : CAtom} {ℓ : Loc}
    (hσ : ∀ L, σ ≠ .none L) (he : ∀ s m c p, e ≠ Islands2.End.key s m c p) :
    holdsE e (rawI (.life (.edit C P) a σ) ℓ) ⊢@{TP}
      liftI (Mem.laid ℓ σ.layout) ∗ IslandsI.KeyO a ((C, ℓ) : LCode Loc BCK Shape) (P, ℓ) ∗
        holdsE e (ownerK a.atom a P σ ℓ) := by
  rw [rawI_owner hσ]
  iintro HE
  ihave ⟨#HL, HE⟩ := holdsE_peel (GF := GF) (e := e) (A := liftI (Mem.laid ℓ σ.layout)) only_liftI $$ HE
  ihave HE := holdsE_keyO (GF := GF) (e := e) $$ HE
  icases HE with (⟨%h, _⟩ | ⟨HK, HE⟩)
  · exact (he _ _ _ _ h).elim
  · isplitl []; iexact HL; isplitl [HK]; iexact HK; iexact HE

theorem holdsE_owner_in {e : EndL Loc BCK Shape} {C P σ : Share CAtom BCK Shape} {a : CAtom} {ℓ : Loc}
    (hσ : ∀ L, σ ≠ .none L) :
    liftI (Mem.laid ℓ σ.layout) ∗ IslandsI.KeyO a ((C, ℓ) : LCode Loc BCK Shape) (P, ℓ) ∗
        holdsE e (ownerK a.atom a P σ ℓ) ⊢@{TP} holdsE e (rawI (.life (.edit C P) a σ) ℓ) := by
  rw [rawI_owner hσ]
  iintro ⟨HL, HK, HE⟩
  iapply (holdsE_frame (GF := GF) (C := LCode Loc BCK Shape) (e := e)); isplitl [HL]; iexact HL
  iapply (holdsE_frame (GF := GF) (C := LCode Loc BCK Shape) (e := e)); isplitl [HK]; iexact HK; iexact HE

/-- A live owner at the head of a content held at an evidence end: opened as `ownerR_openQ`, the continuation stays
    held at the end in the hole. -/
theorem ownerR_openQE {e : EndL Loc BCK Shape} {C P σ : Share CAtom BCK Shape} {a : CAtom} {ℓ : Loc}
    (hσ : ∀ L, σ ≠ .none L) (he : ∀ s m c p, e ≠ Islands2.End.key s m c p) :
    openable a.atom ∗ holdsE e (rawI (.life (.edit C P) a σ) ℓ) ⊢@{TP}
    upd (interp := interpI) iprop(∃ l, GuardR l C ℓ ∗ HoleQ l ℓ iprop(∀ C', GuardR l C' ℓ -∗
      upd (interp := interpI) (holdsE e (rawI (.life (.edit C' P) a σ) ℓ)))) := by
  iintro ⟨#Ha, HE⟩
  ihave #Hal := (Timed.openable_alive (a := a.atom) : _ ⊢@{TP} _) $$ Ha
  ihave ⟨#HL, HK, HC⟩ := (holdsE_owner_out (GF := GF) hσ he) $$ HE
  imod IslandsO.own_unmark (interp := interpI) (s := a) (c := ((C, ℓ) : LCode Loc BCK Shape)) (p := (P, ℓ)) $$ [HK]
    with HK
  · isplitl []; iexact Hal; iexact HK
  imod IslandsG.key_lvl (interp := interpI) (s := a) (c := ((C, ℓ) : LCode Loc BCK Shape)) (p := (P, ℓ)) $$ HK
    with ⟨HK, %l, #Hl⟩
  ihave HD := deref_rawS (GF := GF) (a := a) (C := C) (P := P) (L := σ.layout) (ℓ := ℓ) (l := l) $$ [HK]
  · isplitl []; iexact Ha; iframe HL HK Hl
  imod HD with ⟨HH, HO⟩
  imodintro
  iexists l
  isplitl [HO]; iexact HO
  iapply (holeQ_intro (R := holdsE e (ownerK a.atom a P σ ℓ)) (noBusy_holdsE ownerK_noBusy))
  isplitl [HH]; iexact HH
  isplitl [HC]; iexact HC
  imodintro
  iintro ⟨HH, HC⟩ %C' HO'
  ihave HK := reref_rawS (GF := GF) (C' := C') (a := a) (C := C) (P := P) (L := σ.layout) (ℓ := ℓ) (l := l)
    $$ [HH HO']
  · isplitl [HH] <;> iassumption
  imod HK with ⟨-, HK, -⟩
  imod IslandsOpenTriv.own_mark (interp := interpI) (s := a) (c := ((C', ℓ) : LCode Loc BCK Shape)) (p := (P, ℓ)) $$ [HK]
    with HK
  · isplitl []; iexact Ha; iexact HK
  imodintro
  iapply (holdsE_owner_in (GF := GF) hσ)
  isplitl []; iexact HL
  isplitl [HK]; iexact HK
  iexact HC

end HandE

end BorrowCheck.BL.ResCore
