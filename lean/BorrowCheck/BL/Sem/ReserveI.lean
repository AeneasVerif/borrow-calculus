module

public import BorrowCheck.BL.Sem.TypedI
public import BorrowCheck.BL.Sem.DnfSeatLoc

@[expose] public noncomputable section

/-! L4: two-phase (reserved) borrows on two islands. Island `s@a` holds the owner's content (promise `P`), the
    owner keeps its key, its claim goes into island `t@b` (content the claim, promise `T`), whose key is the
    reference's and whose claim is the owner's. The reference is a place of its type (`res_ref_le`); the owner
    is `resOwnerI` (not yet `ownI` at its type: see the report on the dead key). -/

set_option linter.unusedSectionVars false

