module

public import BorrowCheck.BL.Sem.LdWalkResLoc
public import BorrowCheck.BL.Sem.LdFreshLinkLoc

@[expose] public noncomputable section

/-! L4, located: the resource walk at the world in hand (`ld5c`, decision (a)). The deaths the walk reads are those
    of the finitely many atoms `A` of the witness code and of BC's atom, taken from `now (· = w)`; the log is empty
    since no dead claim is crossed. `Walk.congr`: a walk only reads its dead predicate on the code's atoms and its
    base slot. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open ResCore

section Res

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsFin GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsIdxW GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI]

local notation "T" => tProp GF (LCode Loc K B)

open Classical in
/-- The dead ones among `A` at `w`. -/
def deadsAt (A : List Atom) (w : World) : List Atom := A.filter fun m => decide (m ∈ w.dead)

theorem mem_deadsAt {A : List Atom} {w : World} {m : Atom} : m ∈ deadsAt A w ↔ m ∈ A ∧ m ∈ w.dead := by
  simp [deadsAt]

theorem evLog_of_now {w : World} {A : List Atom} : now (· = w) ⊢@{T} evLog [] (deadsAt A w) :=
  emp_sep.2.trans (sep_mono evFin_nil (now_eq_deaths fun _ h => (mem_deadsAt.1 h).2))

