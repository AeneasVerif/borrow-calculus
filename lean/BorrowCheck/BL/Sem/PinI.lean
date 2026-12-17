module

public import BorrowCheck.BL.Sem.TypedI
public import BorrowCheck.BL.Sem.DnfLoc

@[expose] public noncomputable section

/-! L4: every witness is pinned at every owned pointer, down to the first `life` (`rawI_deepPinned`).
    Keys and claims are not crossed: the codes behind them are pinned by their islands. -/

set_option linter.unusedSectionVars false

