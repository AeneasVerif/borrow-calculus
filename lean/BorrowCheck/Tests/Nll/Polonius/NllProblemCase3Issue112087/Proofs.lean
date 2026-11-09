import BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_issue_112087' (ext : Externals) :
    ∀ hwf : Fn.issue_112087.WellFormed (decls ext), Fn.issue_112087.BorrowChecks (decls ext) hwf := by
  bc_function
  -- match *opt, joined in the entry state (the loan of v is ended in the
  -- branch that does not return)
  bc_join { }
  · bc_step                     -- None: nothing to do
  · bc_fresh '_e
    bc_step with '_e '_e        -- v = &mut (*opt).0
    bc_step                     -- _4 = copy b
    bc_step                     -- _c0 = move _4
    bc_step                     -- if _c0
    · -- _5 = &two_phase *v: activation lifetime '_x, borrow lifetime '_y
      bc_fresh '_x
      bc_fresh '_y
      bc_constraint '_x '_y
      bc_step with '_x '_y
      bc_end '_x                -- activate _5
      bc_clean
      bc_step                   -- _0 = Err(move _5)
      -- the returned borrow outlives the function: '_y and '_e are fused
      -- with 'a ('_e ≤ 'a and '_y ≤ '_e to drop opt and v, 'a ≤ '_y for the output)
      bc_constraint '_e 'a
      bc_constraint '_y '_e
      bc_constraint 'a '_y
      bc_collapse '_y 'a
      bc_collapse '_e 'a
      bc_run                    -- StorageDead(_5, _4, v, b, opt); @out = Ok(move _0)
    · -- the branch that does not return: end '_e (v becomes ⊥), then join
      bc_end '_e
      bc_clean
      bc_run                    -- StorageDead(_4, v)
  · bc_step                     -- _6 = None
    bc_step                     -- *opt = move _6
    bc_storage_dead             -- StorageDead(_6)
    -- forget the variant None of *opt, so that the borrow of *opt has the
    -- type of the output
    bc_reorg { opt : &'a mut Option<i32> }
    -- _7 = &two_phase *opt: activation lifetime '_x, borrow lifetime '_y
    bc_fresh '_x
    bc_fresh '_y
    bc_constraint '_x '_y
    bc_step with '_x '_y
    bc_end '_x                  -- activate _7
    bc_clean
    bc_step                     -- _0 = Ok(move _7)
    -- the returned borrow outlives the function: '_y is fused with 'a
    bc_constraint '_y 'a
    bc_constraint 'a '_y
    bc_collapse '_y 'a
    bc_run                      -- StorageDead(_7, b, opt); @out = Ok(move _0)

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_issue_112087' ext

end BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087
