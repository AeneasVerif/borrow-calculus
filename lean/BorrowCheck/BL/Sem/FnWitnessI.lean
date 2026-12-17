module

public import BorrowCheck.BL.Sem.ValueI

@[expose] public noncomputable section

/-! L4: the witness of a function pointer. Below a pointer type `ty k` a head is a witness `decl` serving it or a type
    serving less; a type node is never made, a witness is made as a cell holding the function pointer. -/

set_option linter.unusedSectionVars false

