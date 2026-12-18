module

public import BorrowCheck.BL.Sem.MatchRefShowLoc
public import BorrowCheck.BL.Sem.MatchOwnRootLoc
public import BorrowCheck.BL.Sem.OwnShowNarrowZPureLoc
public import BorrowCheck.BL.Sem.ObsPtrPLoc
public import BorrowCheck.BL.Sem.SeenI
public import BorrowCheck.BL.Spec.PlainCode
public import BorrowCheck.BL.Sem.NarrowHPureLoc
public import BorrowCheck.BL.Sem.ResOwnerI
public import BorrowCheck.BL.Sem.MatchOwnHandLoc

@[expose] public noncomputable section

/-! L4, located: case (B) of case 4, the walk in hand to the reference cell (pins, tuple and constructor fields, pinned
    pointers, the bound's `loan` / `shr` steps); at the cell the read node in hand gives `CertAt⁺` of its pointee. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Worlds (dead dead_mono)

section Hand

open BorrowCheck.BC FromBC

variable [Adts] {GF : BundledGFunctors} {Loc Val : Type} [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [IslandsExTok GF] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI]
  [IslandsO GF (LCode Loc BCK Shape) interpI] [SeatReads GF (LCode Loc BCK Shape) Loc interpI]
  [IslandsIdxTok GF (LCode Loc BCK Shape) interpI] [IslandsIdx GF (LCode Loc BCK Shape) interpI]
  [IslandsFin GF (LCode Loc BCK Shape) interpI] [IslandsIdxW GF (LCode Loc BCK Shape) interpI]
  [IslandsIdxHead GF (LCode Loc BCK Shape) interpI]

local notation "TP" => tProp GF (LCode Loc BCK Shape)

theorem dead_now_true {w : World} {a : CAtom} : Timed.dead a.atom ∗ now (· = w) ⊢@{TP} ⌜dead w a = true⌝ := by
  unfold Timed.dead
  iintro ⟨#H1, #H2⟩
  iapply (now_elim (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF)
    (ν := fun v => a.atom ∈ v.dead ∧ v = w) fun v ⟨h1, h2⟩ => by subst h2; exact World.dead_iff.2 h1)
  iapply (now_and (ι := Islands2.End (LCode Loc BCK Shape)) (PROP := IProp GF)
    (ν := fun v => a.atom ∈ v.dead) (μ := (· = w))).2
  isplit
  · iexact H1
  · iexact H2

theorem rawI_ptr_locR {b : Shape} {y : Nat} {σ : Share CAtom BCK Shape} {ℓ : Loc} :
    rawI (.ptr b (.pin y σ)) ℓ ⊢@{TP} ∃ ℓ', ⌜Mem.addr GF ℓ' = y⌝ ∧ rawI (.ptr b (.pin y σ)) ℓ := by
  rw [rawI_ptr]
  iintro ⟨%ℓ', Hp, Htk, %hq, HR⟩
  iexists ℓ'
  isplit
  · ipureintro; simp [Share.pinOf] at hq; exact hq.1.symm
  · iexists ℓ'; iframe Hp Htk; isplit; ipureintro; exact hq; iexact HR

theorem rawI_pinsR_acc : ∀ {ys : List Nat} {σ : Share CAtom BCK Shape} {ℓ : Loc},
    rawI (pinsR ys σ) ℓ ⊢@{TP} iprop(rawI σ ℓ ∗ (rawI σ ℓ -∗ rawI (pinsR ys σ) ℓ))
  | [], _, _ => by
    simp only [pinsR, List.foldr_nil]
    iintro HX; iframe HX; iintro HX; iexact HX
  | y :: ys, σ, ℓ => by
    have e : pinsR (y :: ys) σ = .pin y (pinsR ys σ) := rfl
    rw [e]
    iintro HX
    ihave ⟨HX, HQ⟩ := (rawI_pin_acc (GF := GF) (x := y) (σ := pinsR ys σ) (ℓ := ℓ)) $$ HX
    ihave ⟨HX, HQ'⟩ := (rawI_pinsR_acc (ys := ys) (σ := σ) (ℓ := ℓ)) $$ HX
    iframe HX
    iintro HX
    iapply HQ; iapply HQ'; iexact HX

theorem rawI_read_keep [RdrSwitch GF Loc Val BCK Shape interpI] {ρ : Share CAtom BCK Shape} {a : CAtom}
    {L : Layout Shape} {ℓ : Loc} :
    rawI (.life (.read ρ) a (.none L)) ℓ ⊢@{TP}
      □ iprop(Timed.dead a.atom ∨ CertAtR (interp := interpI) {a.atom} ℓ ρ) ∗ rawI (.life (.read ρ) a (.none L)) ℓ := by
  rw [rawI_read, RdrSwitch.hC (GF := GF) (Val := Val)]
  iintro #H
  isplitl []
  · imodintro; iexact H
  · iexact H

end Hand

end BorrowCheck.BL.ResCore
