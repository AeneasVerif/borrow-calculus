module

public import BorrowCheck.BL.Typing.RuleBorrowI
public import BorrowCheck.BL.Sem.PlainCodeLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: the fresh shared borrow (`Rv-SharedBorrow-Fresh`), of a place of a plain type. -/

