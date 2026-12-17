module

public import BorrowCheck.BL.Sem.LdFreshNowLoc

@[expose] public noncomputable section

/-! L4, located (`ld5f`): the walk as a certificate built along BC's path. `WalkP` carries each row's side
    condition; its `deref` step takes ANY pointee and the pin is read off `rawI` in hand (`row_deref_any`), so the
    walk exists along `TyCLP` without `PtrPinned`. -/

set_option linter.unusedSectionVars false

