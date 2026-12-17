module

public import BorrowCheck.BL.Sem.DnfSeatULoc
public import BorrowCheck.BL.Logic.IslandsIdxA

@[expose] public noncomputable section

/-! L4: the seated deep normalisation keeps the owner's order: its output is below its input (`own_dnfSU_le`),
    hence below whatever the input was below (`own_dnfSU_below`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)
open Islands2.Seat (SeatCodes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C]
  {X : Type} [SeatCodes C X]

theorem normSplitSUA_exh {interp A : C → tProp GF C} {G : World → C → Prop} {l : ℚ}
    (h : ∀ c, A c ∗ SeatedC l (SeatCodes.seat c) c (interp c) ⊢ iprop(∃ d, SameU c d ∗
      ((now (G · d) ∗ A d ∗ SeatedC l (SeatCodes.seat d) d (interp d)) ∨
        ∃ t q, dead t.atom ∗ ExhSU interp t q (AnsSUA interp A l d)))) : NormSplitSUA interp A G l := by
  intro c
  iintro H
  ihave ⟨%d, Hd, H⟩ := h c $$ H
  iexists d
  iframe Hd
  unfold ExhSU
  icases H with (HN | ⟨%t, %q, #Ht, (HC | HK)⟩)
  · ileft; iexact HN
  · iright; iexists t, q; iframe Ht; ileft; iexact HC
  · iright; iexists t, q; iframe Ht; iright; iexact HK

end BorrowCheck.BL.IslandsI

