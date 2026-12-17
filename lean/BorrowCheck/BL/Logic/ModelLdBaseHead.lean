module

public import BorrowCheck.BL.Logic.ModelLdBaseSeatReg
public import BorrowCheck.BL.Logic.RegIHead
public import BorrowCheck.BL.Logic.IslandsHop
public import BorrowCheck.BL.Logic.RegIFz
public import BorrowCheck.BL.Logic.IslandsFz
public import BorrowCheck.BL.Logic.IslandsLog
public import BorrowCheck.BL.Logic.RegIFin

@[expose] public noncomputable section

/-! L3: the seats give the reader's head order (`RegXHead` at `regXSeat`): an island at the reader's head of a stored
    content is its head end, of strictly higher level (s2); a strictly increasing level on the finitely many islands
    of the table is well founded. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Seat SeatCodes

variable {W C X L : Type} [Islands.IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [LinearOrder L]
  [HeadCodes W C] [SeatHeadCodes W C]

/-- A head successor is an island of the table of strictly higher level. -/
theorem headSucc_lvl {lvl : Slot → L} {st : St W C} (hI : InvSeat2 lvl st) {t s : Slot} (h : HeadSucc st t s) :
    lvl s < lvl t ∧ st.get t ≠ none := by
  obtain ⟨i, c, f, e, hi, hs, he, hat, hk⟩ := h
  obtain ⟨hhd, hnc⟩ := SeatHeadCodes.atHead_seat hat
  have het : e.slot = t := by
    rcases hk with ⟨p, rfl, -⟩ | ⟨d, rfl⟩ <;> rfl
  rcases hI.s2 s i c f hi hs with hc | ⟨-, hall⟩
  · exact absurd hc (hnc _)
  · obtain ⟨-, hlt, j, hj, -, -⟩ := hall e he hhd
    rw [het] at hlt hj
    exact ⟨hlt, by rw [hj]; nofun⟩

theorem headSucc_wf {lvl : Slot → L} {st : St W C} (hI : InvSeat2 lvl st) : WellFounded (HeadSucc st) := by
  classical
  let T : Finset Slot := (st.tab.map (·.1)).toFinset
  let μ : Slot → Nat := fun s => (T.filter (fun u => lvl s < lvl u)).card
  refine Subrelation.wf (r := InvImage (· < ·) μ) (fun {t s} h => ?_) (InvImage.wf μ Nat.lt_wfRel.wf)
  obtain ⟨hlt, hne⟩ := headSucc_lvl hI h
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
  have hT : t ∈ T := List.mem_toFinset.2 (mem_of_lookup hj)
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun u hu => ?_).2 ⟨t, ?_, ?_⟩)
  · simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, lt_trans hlt hu.2⟩
  · simp only [Finset.mem_filter]; exact ⟨hT, hlt⟩
  · simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true]

end BorrowCheck.BL.Islands2

/-! L3: the seats order the structural head (`RegXHeadE` at `regXSeat`): an end at the structural head of a stored
    content has no cell beside it (`SeatHeadE`), so by (s2) its island is of strictly higher level; a strictly
    increasing level on the finitely many islands of the table is well founded. -/

set_option linter.unusedSectionVars false

