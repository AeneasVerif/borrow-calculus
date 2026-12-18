module

public import BorrowCheck.BL.Logic.ModelLdOwnSeat

@[expose] public noncomputable section

/-! The levels read off the seats on `RegLR` (no step): `claim_lvl`, `key_lvl`, `show_lvl`, `hole_lvl`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded Seat SeatCodes
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C : Type} [IWorld W] [Codes W C] [DecidableEq C] {GF : BundledGFunctors} [RegG GF W C]

/-- A held end reads the extra invariant: what it gives comes out beside the end. -/
theorem tok_readXLR [RegX GF W C] [RegLG GF C] [Liens W C] (interp : C → W → LPropI GF C) {w : W} {e : End C}
    {R0 G : IProp GF}
    (hX : ∀ (P_O : Finset (End C)) (ls : LSt W C), ls.st.w = w → e ∈ ls.st.O → LInvV ls →
      RegX.XP (GF := GF) P_O ls.st ⊢ |==> (RegX.XP P_O ls.st ∗ G)) :
    (tok e R0 : LPropI GF C) ⊢ updLR interp w (tok e iprop(R0 ∗ G)) := by
  refine UpdG_of fun o g hd => ?_
  rw [tok_at]
  unfold RegLR
  iintro ⟨⟨%ls, %P_O, %H, %V, %Z, %J, %E, %hh, HH, HV, HZ, HJ, HE, HGR, Hc, HX⟩, %hg, HR0⟩
  subst hg
  ihave HX := hX P_O ls hh.1 (by rw [hh.2.1]; simp) hh.2.2.2.1 $$ HX
  imod HX with ⟨HX, HGv⟩
  imodintro
  iexists {e}
  isplitl []
  · ipureintro; exact hd
  isplitl [HH HV HZ HJ HE HGR Hc HX]
  · iexists ls, P_O, H, V, Z, J, E
    isplitr
    · ipureintro; exact hh
    iframe
  · rw [tok_at]
    isplit
    · ipureintro; rfl
    · iframe HR0 HGv

variable {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C]
  [RegXExtra GF W C]

theorem lvl_of_getP {st : St W C} {s : Slot} {i : Isl C} (hi : st.get s = some i) :
    (@RegX.X GF W C _ _ _ regXSeat st) ⊢
      |==> ((@RegX.X GF W C _ _ _ regXSeat st) ∗ ∃ l : ℚ, LvlM (GF := GF) (W := W) s l i.prom) := by
  rw [regXSeat_X]
  iintro ⟨%m, Hm, %⟨hI, hD⟩, #HL⟩
  obtain ⟨lp, hlp⟩ := Option.ne_none_iff_exists'.1 (hD.2 s (by rw [hi]; nofun))
  obtain ⟨i', hi', hp'⟩ := hD.1 s lp.1 lp.2 hlp
  rw [hi] at hi'; cases hi'
  imodintro
  isplitl [Hm]
  · iexists m; iframe Hm; isplitr
    · ipureintro; exact ⟨hI, hD⟩
    · iexact HL
  · iexists lp.1; rw [hp']; iapply (lvlAll_elim (GF := GF) (l := lp.1) (p := lp.2) hlp); iexact HL

theorem lvl_of_getPP {P_O : Finset (End C)} {st : St W C} {s : Slot} {i : Isl C} (hi : st.get s = some i) :
    (@RegX.XP GF W C _ _ _ regXSeat P_O st) ⊢
      |==> ((@RegX.XP GF W C _ _ _ regXSeat P_O st) ∗ ∃ l : ℚ, LvlM (GF := GF) (W := W) s l i.prom) := by
  rw [regXSeat_XP]
  iintro ⟨HX, HE⟩
  imod (lvl_of_getP hi) $$ HX with ⟨HX, Hl⟩
  imodintro; iframe

variable [Liens W C] [RegLG GF C]

local instance regXSeatOwnL : RegX GF W C := regXSeat

variable (interp : C → W → LPropI GF C)

theorem claim_lvl_lawLR {w : W} {s : Slot} {p : C} {R0 : IProp GF} :
    (tok (End.claim s p) R0 : LPropI GF C) ⊢
      updLR interp w (tok (End.claim s p) iprop(R0 ∗ ∃ l : ℚ, LvlM (GF := GF) (W := W) s l p)) :=
  tok_readXLR interp fun _ ls _ he hL => by
    obtain ⟨i, hi, hp, -, -⟩ := hL.inv.part.claim_agree s p (.inl he)
    subst hp; exact lvl_of_getPP hi

theorem key_lvl_lawLR {w : W} {s : Slot} {m : Mode} {c p : C} {R0 : IProp GF} :
    (tok (End.key s m c p) R0 : LPropI GF C) ⊢
      updLR interp w (tok (End.key s m c p) iprop(R0 ∗ ∃ l : ℚ, LvlM (GF := GF) (W := W) s l p)) :=
  tok_readXLR interp fun _ ls _ he hL => by
    obtain ⟨i, hi, -, hke, -⟩ := hL.inv.part.key_agree s m c p (.inl he)
    have hp : i.prom = p := by
      unfold Isl.keyEnd at hke
      rcases hk : i.kind with (_ | _ | _) | _ <;> rw [hk] at hke <;> simp_all
    subst hp; exact lvl_of_getPP hi

theorem show_lvl_lawLR {w : W} {s : Slot} {c : C} {R0 : IProp GF} :
    (tok (End.show s c) R0 : LPropI GF C) ⊢
      updLR interp w (tok (End.show s c) iprop(R0 ∗ ∃ lp : ℚ × C, LvlM (GF := GF) (W := W) s lp.1 lp.2)) :=
  tok_readXLR interp fun _ ls _ he hL => by
    obtain ⟨i, _, _, hi, -⟩ := show_stored hL.inv he
    exact lvl_of_getLP (GF := GF) hi

end Lodger

end BorrowCheck.BL.Islands2
