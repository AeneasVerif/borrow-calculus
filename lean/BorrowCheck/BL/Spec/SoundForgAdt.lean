module

public import BorrowCheck.BL.Spec.SoundEndAdt

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! `ForgettableLaws` from its proved fields; the field `Forgettable-Adt` (`ForgAdtLaw`) is supplied by
    `forg_adt_of_budget` (`Spec/ForgBudgetReduce.lean`). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Law
variable {W A : Type} [Worlds W A] {D : DeclCtx} {Δ : TyVarCtx}

/-- The fields of `ForgettableLaws` not proved: none left. Kept as the argument of `ForgettableLaws.of_open` and its
    callers. -/
structure ForgettableLawsOpen (W A : Type) [Worlds W A] (D : DeclCtx) (Δ : TyVarCtx) : Prop

end Law

end BorrowCheck.BL.Sound
