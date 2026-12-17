module

public import BorrowCheck.BL.Sem.DeadKeyResLoc
public import BorrowCheck.BL.Sem.NavRLoc

@[expose] public noncomputable section

/-! L4, located: DEAD-SELF at a dead owner node reached by a certificate. (NAV) opens the node's island; its own key
    end lies in the island's ends; `deadKey_resR` gives an unfolding of the STORED content with DEAD-SELF. -/

set_option linter.unusedSectionVars false

