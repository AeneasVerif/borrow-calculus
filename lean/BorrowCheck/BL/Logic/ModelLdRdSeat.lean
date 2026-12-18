module

public import BorrowCheck.BL.Logic.ModelLdRdCap

@[expose] public section

/-! The registry with reads at the seats (`regXSeat`): the extra invariant is kept by the read steps (`RegXRd`,
    discharging the hypothesis of the reads), and I-17's model side with any capability. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.Islands2

open Iris Iris.BI Iris.Std Graded Seat SeatCodes
open Islands (IWorld)
open Islands.IWorld (dead)

namespace Lodger

variable {W C X : Type} [IWorld W] [Codes W C] [DecidableEq C] [SeatCodes C X] [DecidableEq X]
  [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)] [Laws W C] [Liens W C]

theorem invSeat2_putV {lvl : Slot → ℚ} {ls : LSt W C} (hI : InvSeat2 lvl ls.st) (hL : LInvV ls) {s : Slot}
    {i : Isl C} {q c : C} {f : Finset (End C)} (hp : ls.st.PutPreX ls.Lg s i (.view q) c f c c f) :
    InvSeat2 lvl (ls.st.put s i (.view q) c c f) := by
  have h0 : InvSeat2 lvl ls.st.noViews := ⟨hI.s1, hI.s2, hI.s3, fun _ _ h => by cases h⟩
  have hpu : ls.st.noViews.PutPreX ls.Lg s i (.view q) c f c c f := ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  have h1 := h0.step (L₀ := ls.Lg) ⟨hL.inv, hL.base.exactAll⟩ (.unread _ _ _ _ _ _ _ hpu)
  exact ⟨h1.s1, h1.s2, h1.s3, s4_upd hI hp.1
    (St.get_upd (i' := { i with code := Port.newCode c i.code (Port.view q), stage := .stored c f }) hp.1 rfl) rfl rfl⟩

variable {GF : BundledGFunctors} [RegG GF W C] [RegXExtra GF W C]

instance regXRdSeat : @RegXRd GF W C _ _ _ regXSeat _ :=
  @RegXRd.mk GF W C _ _ _ regXSeat _
    (fun {P_O ls s i q c f} hL hp hPO => by
      rw [regXSeat_XP, regXSeat_XP, regXSeat_X, regXSeat_X]
      iintro ⟨⟨%m, H, %hh, #HL⟩, HE⟩
      have hhe : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
      have hhe' : RegXExtra.EP (GF := GF) P_O (ls.nv.st.take s i (.view q) c f) =
          RegXExtra.EP P_O (ls.st.take s i (.view q) c f) := RegXExtra.ep_views P_O (ls.st.take s i (.view q) c f) []
      rw [← hhe]
      imod (RegXExtra.ep_take_other (P := .view q) (by simp) ⟨hL.inv, hL.base.exactAll⟩ hp (by simp [Port.toks]) hPO) $$ [HE] with HE
      · isplitl [HE]; iexact HE; iempintro
      rw [hhe']
      imodintro
      iframe HE
      iexists m
      iframe H HL
      ipureintro; exact ⟨invSeat2_take hh.1 hL hp, hh.2.step (L₀ := LTop) (.take _ _ _ _ _ hp)⟩)
    (fun {P_O ls s i q c f} hL hp hPO => by
      rw [regXSeat_XP, regXSeat_XP, regXSeat_X, regXSeat_X]
      iintro ⟨⟨%m, H, %hh, #HL⟩, HE⟩
      have hhe : RegXExtra.EP (GF := GF) P_O ls.nv.st = RegXExtra.EP P_O ls.st := RegXExtra.ep_views _ _ _
      have hhe' : RegXExtra.EP (GF := GF) P_O (ls.nv.st.put s i (.view q) c c f) =
          RegXExtra.EP P_O (ls.st.put s i (.view q) c c f) := RegXExtra.ep_views P_O (ls.st.put s i (.view q) c c f) []
      rw [← hhe]
      imod (RegXExtra.ep_unread ⟨hL.inv, hL.base.exactAll⟩ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩ hPO) $$ HE with HE
      rw [hhe']
      imodintro
      iframe HE
      iexists m
      iframe H HL
      ipureintro
      exact ⟨invSeat2_putV hh.1 hL hp,
        hh.2.step (L₀ := ls.Lg) (.unread _ _ _ _ _ _ _ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩)⟩)

variable [RegLG GF C] [LienLaws W C]

variable (interp : C → W → LPropI GF C)

end Lodger

end BorrowCheck.BL.Islands2
