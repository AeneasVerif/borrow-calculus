module

public import BorrowCheck.BL.Typing.BCLevel
public import BorrowCheck.BL.Spec.SoundEnd
public import BorrowCheck.BL.Spec.SoundSub
public import BorrowCheck.BL.Spec.SoundForgAdt
public import BorrowCheck.BL.Spec.SoundEndLft
public import BorrowCheck.BL.Spec.ForgBudgetReduce

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! `TypeSound` (the owner's order, `typeSoundHf`) at the signatures of the type-level records. -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC FromBC Sound

variable {D : DeclCtx} [AdtsDecls D]

set_option linter.unusedVariables false in
theorem TypeSound.of_open (hD : D.WellFormed) (LS : ∀ Δ, SubtypeLawsOpen World CAtom D Δ) (LF : ∀ Δ, ForgettableLawsOpen World CAtom D Δ) :
    TypeSound D :=
  typeSoundHf hD

end BorrowCheck.BL
