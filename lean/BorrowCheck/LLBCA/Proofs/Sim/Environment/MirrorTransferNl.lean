module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadFormsImage
public import BorrowCheck.BC.Proofs.WeakenExceptLifetimes

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The `hCP` lift over `lifetimes` (R-IMG-HID, proof layer)

`reports/bc3-hcs-design-v17.md` R27.27 §3. Moved here from `E2StateLocal.lean` (round 9) so that the
composed mirrors of `PinnedFormSteps.lean` use it: a BC type naming no hidden lifetime outside its
layout annotations transfers its mirrors to the hidden extension. -/

/-! ### The `hCP` lift over `lifetimes_nl` (R-IMG-HID) -/

end BorrowCheck.LLBCA

end
