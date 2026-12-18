module

public import BorrowCheck.BL.Logic.ModelLdRegFin
public import BorrowCheck.BL.Logic.ModelLdRegLaws
public import BorrowCheck.BL.Logic.ModelLdBaseSeatReg

@[expose] public noncomputable section

/-! The seats as the extra invariant of the lodger's registry (`regXSeat`): `InvSeat2` is kept by `take` under
    `LInvV`, read on the table without views; with it the hypotheses `hX` of I-14 `pull` / `done` and of I-16
    `fz_lvl` are discharged, as in `ModelFinS` / `ModelFz`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded Seat SeatCodes
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C X : Type} [IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [DecidableEq X]
  [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [Liens W C]

theorem invSeat2_take {lvl : Slot → ℚ} {ls : LSt W C} (hI : InvSeat2 lvl ls.st) (hL : LInvV ls) {s : Slot}
    {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)} (hp : ls.st.TakePre s i P c₀ f) :
    InvSeat2 lvl (ls.st.take s i P c₀ f) := by
  have h0 : InvSeat2 lvl ls.st.noViews := ⟨hI.s1, hI.s2, hI.s3, fun _ _ h => by cases h⟩
  have h1 := h0.step (L₀ := LTop) ⟨hL.inv, hL.base.exactAll⟩ (.take _ _ _ _ _ hp)
  exact ⟨h1.s1, h1.s2, h1.s3, s4_upd hI hp.2.1
    (St.get_upd (i' := { i with stage := P.after c₀ f, keyed := P.keyedAfter i.keyed }) hp.2.1 rfl) rfl rfl⟩

variable {GF : BundledGFunctors} [RegG GF W C] [RegXExtra GF W C]

/-- The obligation of a `take` at the seats on the lodger's model. -/
theorem seat_take_oblL (l : ℚ) {ls : LSt W C} {s : Slot} {i : Isl C} {P : Port C} {c₀ : C} {f : Finset (End C)}
    {p : C} {x : X} (hL : LInvV ls) (hpre : ls.st.TakePre s i P c₀ f) (hx : x = seat i.prom ∨ x = seat i.code) :
    (@RegX.X GF W C _ _ _ regXSeat ls.st) ∗ LvlM (GF := GF) (W := W) s l p ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat (ls.st.take s i P c₀ f)) ∗ SeatG0 (GF := GF) l x c₀ f) := by
  rw [regXSeat_X, regXSeat_X]
  iintro ⟨⟨%m, Hm, %⟨hI, hD⟩, #HL⟩, #Hl⟩
  have hxp : x = seat i.prom := by
    rcases hx with h | h
    · exact h
    · rw [h]; exact (hI.s1 s i hpre.2.1 (by rw [hpre.2.2.1]; nofun)).1
  subst hxp
  unfold LvlM
  icases (ghost_map_lookup (GF := GF) (V := ℚ × C) (H := NMap)) $$ Hm Hl with %hml
  have hs2 := hI.s2 s i c₀ f hpre.2.1 (.inl hpre.2.2.1)
  imodintro
  isplitl [Hm]
  · iexists m
    iframe Hm HL
    ipureintro; exact ⟨invSeat2_take hI hL hpre, hD.step (L₀ := LTop) (.take _ _ _ _ _ hpre)⟩
  · unfold SeatG0
    rcases hs2 with hc | ⟨⟨e, he, hh⟩, hall⟩
    · ileft; ipureintro; exact hc
    · obtain ⟨hev, hlt, j, hj, -, -⟩ := hall e he hh
      iright
      obtain ⟨lp, hlp⟩ : ∃ lp, get? m e.slot.nat = some lp := by
        cases h : get? m e.slot.nat with
        | none => exact absurd h (hD.2 _ (by rw [hj]; nofun))
        | some lp => exact ⟨lp, rfl⟩
      iexists e, lp.1, lp.2
      isplitr
      · ipureintro
        refine ⟨he, hh, hev, ?_⟩
        rw [lvlOf_of hml, lvlOf_of hlp] at hlt; exact hlt
      · iapply (lvlAll_elim (p := lp.2) (l := lp.1) hlp)
        iexact HL

/-- The level of a slot of the table, read off the seats. -/
theorem lvl_of_getL {st : St W C} {s : Slot} {i : Isl C} (hi : st.get s = some i) :
    (@RegX.X GF W C _ _ _ regXSeat st) ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat st) ∗ ∃ lp : ℚ × C, LvlM (GF := GF) (W := W) s lp.1 lp.2) := by
  rw [regXSeat_X]
  iintro ⟨%m, Hm, %⟨hI, hD⟩, #HL⟩
  obtain ⟨lp, hlp⟩ := Option.ne_none_iff_exists'.1 (hD.2 s (by rw [hi]; nofun))
  imodintro
  isplitl [Hm]
  · iexists m; iframe Hm; isplitr
    · ipureintro; exact ⟨hI, hD⟩
    · iexact HL
  · iexists lp; iapply (lvlAll_elim (GF := GF) (l := lp.1) (p := lp.2) hlp); iexact HL

/-- `lvl_of_getL` lifted to `XP`. -/
theorem lvl_of_getLP {P_O : Finset (End C)} {st : St W C} {s : Slot} {i : Isl C} (hi : st.get s = some i) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O st) ⊢
      |==> ((@RegX.XP GF W C _ _ _ regXSeat P_O st) ∗ ∃ lp : ℚ × C, LvlM (GF := GF) (W := W) s lp.1 lp.2) := by
  rw [regXSeat_XP]
  iintro ⟨HX, HE⟩
  imod (lvl_of_getL hi) $$ HX with ⟨HX, Hl⟩
  imodintro
  iframe HX HE Hl

variable [RegLG GF C] [LienLaws W C]

variable (interp : C → W → LPropI GF C)

end Lodger

end BorrowCheck.BL.Islands2
