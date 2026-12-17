module

public import BorrowCheck.BL.Sem.RevealNestLoc
public import BorrowCheck.BL.Sem.MatchRefPinPureLoc

@[expose] public noncomputable section

/-! L4, located: case 4 of `Eval-Match-Adt` at the read cell (`readnode-r10.md` §5.3 steps 5 – 6): from the cell's
    certificate `CertAt⁺ {a₀} ℓ_y ρ_c` on the stored annotation, REVEAL reads the tag below the reference, and OWN-SIDE
    (with BACK-C) re-types the owner's unfolding at BC's written type. -/

set_option linter.unusedSectionVars false

