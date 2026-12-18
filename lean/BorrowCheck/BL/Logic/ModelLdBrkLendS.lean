module

public import BorrowCheck.BL.Logic.ModelLdBrkLend
public import BorrowCheck.BL.Logic.ModelLdBrkSeat

@[expose] public noncomputable section

/-! (lendShow) with the seats (`regXSeat`): the obligation read on the table without views, the views restored
    (the new view at the new island's seat, the old ones at islands other than the fresh slot); `hX` discharged. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded Seat SeatCodes
open Islands (IWorld)
open Islands.IWorld (dead)
open Codes (fits)

namespace Lodger

variable {W C X : Type} [IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [DecidableEq X]
  [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [Liens W C] {GF : BundledGFunctors} [RegG GF W C]
  [RegXExtra GF W C]

/-- The obligation of (lendShow) at the seats: the new island gets the level `l` with its promise `c`. -/
theorem seat_lendShow_obl (l : ℚ) {ls : LSt W C} {a : Atom} {c : C} {f : Finset (End C)} (hL : LInvV ls)
    (hpre : ls.st.LendPre a c c f) (hc : celled c) (hU : HeadUniq c f) :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ∗ SeatG0 (GF := GF) l (seat c) c f ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat (ls.st.lendShow a c f)) ∗ LvlM ⟨a, ls.st.next⟩ l c) := by
  have hX0 : InvXR ls.nv.st := ⟨hL.inv, hL.base.exactAll⟩
  have hpre0 : ls.nv.st.LendPre a c c f := hpre
  set s : Slot := ⟨a, ls.st.next⟩
  have hnone : ls.st.get s = none := by
    by_contra h; exact absurd (hX0.inv.part.ids_lt _ h) (lt_irrefl _)
  set i₀ : Isl C := ⟨.key .edit, c, c, .stored c f, true⟩
  set st₁ := ls.nv.st.lend a c c c f
  have hi₀' : (ls.st.lend a c c c f).get s = some i₀ := by rw [St.get_lend, ite_eq_left rfl]
  have hi₀ : st₁.get s = some i₀ := hi₀'
  have hpre1 : st₁.SharePre s i₀ := ⟨hi₀, rfl, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), rfl⟩
  have hget : ∀ t, t ≠ s → (ls.st.lendShow a c f).get t = ls.st.get t := fun t ht => by
    rw [St.get_upd (st' := ls.st.lendShow a c f) hi₀' (i' := { i₀ with kind := .show }) rfl, ite_eq_right ht,
      St.get_lend, ite_eq_right ht]
  have hgs : (ls.st.lendShow a c f).get s = some { i₀ with kind := .show } := by
    rw [St.get_upd (st' := ls.st.lendShow a c f) hi₀' (i' := { i₀ with kind := .show }) rfl, ite_eq_left rfl]
  rw [regXSeat_X]
  iintro ⟨⟨%m, Hm, %⟨hI, hD⟩, #HL⟩, HG⟩
  have hI0 : InvSeat2 (lvlOf m) ls.nv.st := ⟨hI.s1, hI.s2, hI.s3, fun _ _ h => by cases h⟩
  ihave HX0 : (@RegX.X GF W C _ _ _ regXSeat ls.nv.st) $$ [Hm]
  · rw [regXSeat_X]; iexists m; iframe Hm HL; ipureintro; exact ⟨hI0, hD⟩
  imod (seat_lend_obl l hX0 hpre0 ⟨hc, rfl⟩ hU) $$ [HX0 HG] with ⟨HX1, Hl⟩
  · iframe
  imod ((@RegX.x_step GF W C _ _ _ regXSeat LTop _ _ (hX0.lend hpre0) (.share _ _ hpre1))) $$ HX1 with HX2
  have hl : LvlM (GF := GF) (W := W) (⟨a, ls.nv.st.next⟩ : Slot) l c ⊢ LvlM (GF := GF) (W := W) s l c := .rfl
  icases hl $$ Hl with Hl
  rw [regXSeat_X (st := ls.st.lendShow a c f)]
  rw [regXSeat_X] at *
  icases HX2 with ⟨%m', Hm', %⟨hI', hD'⟩, #HL'⟩
  imodintro
  iframe Hl
  iexists m'
  iframe Hm' HL'
  ipureintro
  refine ⟨⟨hI'.s1, hI'.s2, hI'.s3, fun t q hq => ?_⟩, hD'⟩
  rcases List.mem_cons.1 hq with h | h
  · cases h; exact ⟨_, hgs, rfl⟩
  · obtain ⟨j, hj, hs⟩ := hI.s4 t q h
    have ht : t ≠ s := fun e => by rw [e, hnone] at hj; cases hj
    exact ⟨j, by rw [hget t ht]; exact hj, hs⟩

theorem seat_lendShow_oblP (l : ℚ) {P_O : Finset (End C)} {ls : LSt W C} {a : Atom} {c : C}
    {f : Finset (End C)} {P_in : IProp GF} (hL : LInvV ls) (hpre : ls.st.LendPre a c c f) (hc : celled c)
    (hU : HeadUniq c f) (hdfP : Disjoint f P_O) (hPO : P_O ⊆ ls.st.O)
    (hbind : P_in ⊢ RegXExtra.StoreFact (GF := GF) (W := W) c f ∗ True) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O ls.st) ∗ SeatG0 (GF := GF) l (seat c) c f ∗ P_in ⊢
      |==> ((@RegX.XP GF W C _ _ _ regXSeat P_O (ls.st.lendShow a c f)) ∗
        (RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) ⟨a, ls.st.next⟩ ∗ LvlM ⟨a, ls.st.next⟩ l c) ∗ P_in) := by
  rw [regXSeat_XP, regXSeat_XP]
  iintro ⟨⟨HX, HE⟩, HG, HPin⟩
  imod (seat_lendShow_obl l hL hpre hc hU) $$ [HX HG] with ⟨HX, Hl⟩
  · iframe
  have h1 : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
  have h2 : RegXExtra.EP (GF := GF) P_O ((ls.nv.st.lend a c c c f).share ⟨a, ls.nv.st.next⟩
      ⟨.key .edit, c, c, .stored c f, true⟩) =
      RegXExtra.EP P_O (ls.st.lendShow a c f) :=
    RegXExtra.ep_views P_O (ls.st.lendShow a c f) _
  rw [← h1]
  imod (RegXExtra.ep_lendShow ⟨hL.inv, hL.base.exactAll⟩ hpre hdfP hPO hbind) $$ [HE HPin] with ⟨HE, HKe, HPin⟩
  · iframe
  have hke : RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) ⟨a, ls.nv.st.next⟩ ⊢
      RegXExtra.KeyExtra (GF := GF) (W := W) (C := C) ⟨a, ls.st.next⟩ := .rfl
  icases hke $$ HKe with HKe
  rw [h2]; imodintro; iframe

variable [RegLG GF C] [LienLaws W C]

variable {interp : C → W → LPropI GF C}

end Lodger

end BorrowCheck.BL.Islands2
