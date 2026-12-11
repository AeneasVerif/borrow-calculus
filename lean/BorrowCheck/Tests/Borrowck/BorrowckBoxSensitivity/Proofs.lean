import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.CopyAfterMove
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.MoveAfterMove
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.BorrowAfterMove
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.MoveAfterBorrow
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.CopyAfterMutBorrow
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.MoveAfterMutBorrow
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.BorrowAfterMutBorrow
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.MutBorrowAfterBorrow
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.CopyAfterMoveNested
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.MoveAfterMoveNested
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.BorrowAfterMoveNested
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.MoveAfterBorrowNested
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.CopyAfterMutBorrowNested
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.MoveAfterMutBorrowNested
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.BorrowAfterMutBorrowNested
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.MutBorrowAfterBorrowNested
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.Main
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.UseMut
import BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity.Proofs.UseImm

namespace BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity

open BorrowCheck.BC.Tactics
open Lean Meta Elab Tactic BorrowCheck.BC

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_copy_after_move' ext, borrowChecks_move_after_move' ext, borrowChecks_borrow_after_move' ext, borrowChecks_move_after_borrow' ext, borrowChecks_copy_after_mut_borrow' ext, borrowChecks_move_after_mut_borrow' ext, borrowChecks_borrow_after_mut_borrow' ext, borrowChecks_mut_borrow_after_borrow' ext, borrowChecks_copy_after_move_nested' ext, borrowChecks_move_after_move_nested' ext, borrowChecks_borrow_after_move_nested' ext, borrowChecks_move_after_borrow_nested' ext, borrowChecks_copy_after_mut_borrow_nested' ext, borrowChecks_move_after_mut_borrow_nested' ext, borrowChecks_borrow_after_mut_borrow_nested' ext, borrowChecks_mut_borrow_after_borrow_nested' ext, borrowChecks_main' ext, borrowChecks_use_mut' ext, borrowChecks_use_imm' ext

end BorrowCheck.Tests.Borrowck.BorrowckBoxSensitivity
