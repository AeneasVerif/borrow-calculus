module

public import BorrowCheck.BL.Spec.NomVariance
public import BorrowCheck.BL.Spec.SoundLoans
public import BorrowCheck.BL.Spec.FnServeOpen
public import BorrowCheck.BL.Spec.FnLeHead

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The fields of `SubtypeLaws` and `ForgettableLaws` proved as stated, and the records of those not proved. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts] {A : Type} {W : Type} [Worlds W A] {ι : Interp A} {w : W}

/-- The fields of `SubtypeLaws` not proved: none left. Kept as the argument of `SubtypeLaws.of_open` and its
    callers. -/
structure SubtypeLawsOpen (W A : Type) [Worlds W A] (D : DeclCtx) (Δ : TyVarCtx) : Prop

variable {D : DeclCtx} {Δ : TyVarCtx}

end BorrowCheck.BL.Sound
