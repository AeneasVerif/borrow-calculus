module

public import BorrowCheck.BL.Sem.MatchRefLoc
public import BorrowCheck.BL.Sem.SeenIROwnLoc

@[expose] public noncomputable section

/-! L4, located: case 4, case (A) of the owner's split: a live witness lender `s` whose unfolding lies below the
    type's lender `A`; the look runs at the bound `.life .show A T₀` and the witness is put back. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI
open Worlds (dead dead_mono)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsIdx GF (LCode Loc K B) interpI]
  [IslandsFin GF (LCode Loc K B) interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]

theorem show_leHf_left {s : CAtom} {X τ : Share CAtom K B} {w : World} (h : w ⊩ .life .show s X ≤ₕ τ) :
    w ⊩ X ≤ₕ τ :=
  leHf_trans (leHf_show_of_le (leHf_refl _ _)) h

end BorrowCheck.BL.ResCore
