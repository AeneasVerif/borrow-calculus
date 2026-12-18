module

public import BorrowCheck.BL.Logic.ModelLdAlloc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

/-! L7: the sealed state at a world from the lodger's start (`regLR_alloc`, `Logic/ModelLdAlloc`) with the judgement's
    token `RdILR 0` (`clLR_initRdI`). -/

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Iris.Std Timed
open Islands2 (Codes Laws Pin RegG NMap regXSeat)
open Islands2.Lodger (RegLG Liens LienLaws Ct)

section Init

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [RegG GF World C] [RegLG GF C]
  [Liens World C] [Laws World C] [LienLaws World C]
  {X : Type} [Islands2.Seat.SeatCodes C X] [DecidableEq X] [∀ x c, Decidable (Islands2.Seat.SeatCodes.cellAt (C := C) x c)]

local instance regXSeatLdInit : Islands2.RegX GF World C := regXSeat

variable {interp : C → tProp GF C}

/-- `clLR_init` with the judgement's token of epoch `0`. -/
theorem clLR_initRdI (w : World) (hs : Supp w) :
    InitLR GF C ⊢ |==> ClLR interp w (RdILR (GF := GF) (C := C) 0) := by
  unfold ClLR InitLR
  iintro ⟨HH, HV, HZ, HJ, HE, HL⟩
  have hx : ghost_map_auth (RegG.γL GF) (DFrac.own 1) (∅ : Islands2.NMap (ℚ × C)) ⊢
      Islands2.RegX.XPInit (GF := GF) (C := C) w := sep_emp.2
  icases hx $$ HL with HL
  imod (Islands2.Lodger.regLR_init (ii interp) w) $$ [HH HV HZ HJ HE HL] with ⟨HR, HW⟩
  · iframe
  imodintro
  isplitl []
  · ipureintro; exact hs
  iexists ∅
  iframe HR
  have hr : Islands2.Lodger.RdI (GF := GF) (C := C) 0 ⊢ (RdILR (GF := GF) (C := C) 0 : tProp GF C) w ∅ :=
    and_intro (pure_intro rfl) .rfl
  iapply hr
  iexact HW

end Init

end BorrowCheck.BL.IslandsI
