module

public import BorrowCheck.BL.Logic.Islands

@[expose] public noncomputable section

/-! L2, TPC: the heads of codes and the chase as a law of the registry (a class extension of `IslandsG`; the model's
    content is `Logic/ModelHopHead.chase`, the real codes' laws `Sem/HeadRealLoc`). -/

namespace BorrowCheck.BL.Islands2

/-- The reader's head of a code at a world: the ends at its head node, through addresses and dead-owner edits (a
    relation: a real code does not name the slot's id). A dead claim at the head reads as its promise, a show key as
    the shown code. -/
class HeadCodes (W C : Type) [Islands.IWorld W] [Codes W C] where
  atHead : W → C → End C → Prop

open Islands.IWorld (dead) in
/-- A member whose ends at its reader head are neither a dead claim nor a show key. -/
def HeadNormalR {W C : Type} [Islands.IWorld W] [Codes W C] [HeadCodes W C] (w : W) (c : C) (f : Finset (End C)) :
    Prop :=
  ∀ e ∈ f, HeadCodes.atHead w c e → (∀ y p, e = .claim y p → ¬ dead w y.atom) ∧ ∀ y d, e ≠ .show y d

/-- The reader's head and the seats: an end at the reader's head is the head end of the code, and such a code has no
    cell of its own. -/
class SeatHeadCodes (W C : Type) [Islands.IWorld W] [Codes W C] [HeadCodes W C] {X : outParam Type}
    [Seat.SeatCodes C X] : Prop where
  atHead_seat : ∀ {w : W} {c : C} {e : End C}, HeadCodes.atHead w c e →
    Seat.SeatCodes.headE c e ∧ ∀ x, ¬ Seat.SeatCodes.cellAt x c

end BorrowCheck.BL.Islands2
