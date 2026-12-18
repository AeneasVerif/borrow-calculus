module

public import BorrowCheck.BL.Logic.ModelLdTLG

@[expose] public noncomputable section

/-! L3: the laws that read a final certificate, over the lodger's registry: `done` / `pull` of `IslandsG`, I-10
    `fin_show`, I-14 `pull` / `done`, and `fin_claimS`, `fin_agree`, `doneX`, `pullX0` of `IslandsFin`. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands (IWorld Newly)
open Islands2 (Codes Laws Pin RegG IReq UpdG UpdG_mono UpdG_intro UpdG_trans UpdG_frame_r LvlM regXSeat withG FinM)
open Islands2.Lodger (RegLR updLR RegLG LSt LInvV Liens LienLaws)
open Islands2.Seat (SeatCodes)
open Islands2.Seat.SeatCodes (seat celled cellAt)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C] [Islands2.RegXExtra GF World C]
  {X : Type} [SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLRF : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

theorem tok_lift_in {w : World} {e : Islands2.End C} {R0 R : IProp GF} :
    (iprop(tokT e R0 ∗ liftI R) : tProp GF C) w ⊢ (Graded.tok e iprop(R0 ∗ R) : LP GF C) := fun _ =>
  Graded.sep_elim_at fun f₁ f₂ hf _ => Graded.pure_and_sep_elim₂ fun h₁ h₂ => by
    subst h₂; rw [Finset.union_empty] at hf; subst hf h₁; exact and_intro (pure_intro rfl) .rfl

/-- `fin_agree` of `IslandsFin`. -/
theorem finLR_agree {t : Slot} {c c' : C} {f f' : Finset (Islands2.End C)} :
    (iprop(liftI (IslandsTok.FinR (GF := GF) t c f) ∗ liftI (IslandsTok.FinR t c' f')) : tProp GF C) ⊢
      updOf (UMLR interp) (liftI iprop(⌜c' = c ∧ f' = f⌝)) := fun w =>
  (liftI_sep (A := FinM (GF := GF) (W := World) t c f) (B := FinM (GF := GF) (W := World) t c' f')).2 w |>.trans
    (Islands2.Lodger.fin_agree_lawLR (ii interp) (w := w))

theorem sep_ex_l {α : Type} {R0 : IProp GF} {A : α → IProp GF} : iprop(R0 ∗ ∃ a, A a) ⊢ ∃ a, iprop(R0 ∗ A a) := by
  iintro ⟨H, %a, HA⟩
  iexists a
  iframe

end BorrowCheck.BL.IslandsI
