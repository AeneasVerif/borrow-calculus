module

public import BorrowCheck.BL.Sem.LdFreshAtLoc
public import BorrowCheck.BL.Sem.LdFreshSaneLoc
public import BorrowCheck.BL.Sem.SeatLoc
public import BorrowCheck.BL.Sem.HeadCodesLoc
public import BorrowCheck.BL.Logic.IslandsIdxHead

@[expose] public noncomputable section

/-! L4, located (`ld5h`): the resource walk at BC's place with `RefOK` (the sanity of reference pointers) in place
    of `KFace`, and the base read off the order against the place's type in place of `SeatGood`. -/

set_option linter.unusedSectionVars false

