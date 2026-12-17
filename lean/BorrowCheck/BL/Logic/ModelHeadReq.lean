module

public import BorrowCheck.BL.Logic.Islands

@[expose] public noncomputable section

/-! L3: what the seats ask of the reading. -/

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI

variable {GF : BundledGFunctors} {C X : Type} [DecidableEq C] [Islands2.Seat.SeatCodes C X]

variable (interp : C → tProp GF C) in
/-- A content holds at most one head end of its code. -/
def HeadReq : Prop := ∀ c w f, interp c w f ⊢ ⌜Islands2.Seat.HeadUniq c f⌝

end BorrowCheck.BL.IslandsI
