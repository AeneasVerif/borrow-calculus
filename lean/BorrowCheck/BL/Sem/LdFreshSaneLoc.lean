module

public import BorrowCheck.BL.Sem.PinI
public import BorrowCheck.BL.Sem.LdWalkPLoc

@[expose] public noncomputable section

/-! L4, located (`ld5h`): what `rawI` of a witness in hand says at every node reached by cells, pins and owned
    pointers (`CellSane`): no declared type folded (`nom`), one alternative per variant, a read node only over `none`,
    and every reference pointer at a `RefPointee` (keys over `none`, never an owner). -/

set_option linter.unusedSectionVars false

