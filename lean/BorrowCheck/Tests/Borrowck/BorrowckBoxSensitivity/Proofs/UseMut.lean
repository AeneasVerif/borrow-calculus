/- The function `use_mut` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity

open BorrowCheck.BC.Tactics
open Lean Meta Elab Tactic BorrowCheck.BC

set_option maxHeartbeats 4000000 in
theorem borrowChecks_use_mut' (ext : Externals) :
    ∀ hwf : Fn.use_mut.WellFormed (decls ext), Fn.use_mut.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
