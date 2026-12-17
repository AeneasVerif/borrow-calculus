module

public import BorrowCheck.BL.Sem.DnfIULoc
public import BorrowCheck.BL.Logic.IslandsIdxUA
public import BorrowCheck.BL.Spec.LdFreshWalk

@[expose] public noncomputable section

/-! L4: the unseated deep normalisation keeps the owner's order: its output is below its input (`own_dnfU_le`),
    hence below whatever the input was below (`own_dnfU_below`). The root of a place is normalised by it. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed
open Islands2 (Codes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IdxCodes C] [IslandsTok GF C]

theorem normSplitUA_exh {interp A : C → tProp GF C} {G : World → C → Prop}
    (h : ∀ c, A c ∗ interp c ⊢ iprop(∃ d, SameU c d ∗ ((now (G · d) ∗ A d ∗ interp d) ∨
      ∃ t q, dead t.atom ∗ ExhU interp t q (AnsUA interp A d)))) : NormSplitUA interp A G := by
  intro c
  iintro H
  ihave ⟨%d, Hd, H⟩ := h c $$ H
  iexists d
  iframe Hd
  unfold ExhU
  icases H with (HN | ⟨%t, %q, #Ht, (HC | HK)⟩)
  · ileft; iexact HN
  · iright; iexists t, q; iframe Ht; ileft; iexact HC
  · iright; iexists t, q; iframe Ht; iright; iexact HK

end BorrowCheck.BL.IslandsI

