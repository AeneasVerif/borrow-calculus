/- The crate is well formed. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
