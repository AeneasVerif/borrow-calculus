import BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic

namespace BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_issue_112087' (ext : Externals) :
    ∀ hwf : Fn.issue_112087.WellFormed (decls ext), Fn.issue_112087.BorrowChecksF (decls ext) hwf := by
  bcf_function
  -- match *opt, joined in the entry state (the loan of v is ended in the
  -- branch that does not return)
  bcf_join { }
  · bcf_step                     -- None: nothing to do
  · bcf_fresh '_e
    bcf_step with '_e '_e        -- v = &mut (*opt).0
    bcf_step                     -- _4 = copy b
    bcf_step                     -- _c0 = move _4
    bcf_step                     -- if _c0
    · -- _5 = &two_phase *v: activation lifetime '_x, borrow lifetime '_y
      bcf_fresh '_x
      bcf_fresh '_y
      bcf_constraint '_x '_y
      bcf_step with '_x '_y
      bcf_end '_x                -- activate _5
      bcf_clean
      bcf_step                   -- _0 = Err(move _5)
      -- the returned borrow outlives the function: '_y and '_e are fused
      -- with 'a ('_e ≤ 'a and '_y ≤ '_e to drop opt and v, 'a ≤ '_y for the output)
      bcf_constraint '_e 'a
      bcf_constraint '_y '_e
      bcf_constraint 'a '_y
      bcf_collapse '_y 'a
      bcf_collapse '_e 'a
      bcf_run                    -- StorageDead(_5, _4, v, b, opt); @out = Ok(move _0)
    · -- the branch that does not return: end '_e (v becomes ⊥), then join
      bcf_end '_e
      bcf_clean
      bcf_run                    -- StorageDead(_4, v)
  · bcf_step                     -- _6 = None
    bcf_step                     -- *opt = move _6
    bcf_storage_dead             -- StorageDead(_6)
    -- forget the variant None of *opt, so that the borrow of *opt has the
    -- type of the output
    bcf_reorg { opt : &'a mut Option<i32> }
    -- _7 = &two_phase *opt: activation lifetime '_x, borrow lifetime '_y
    bcf_fresh '_x
    bcf_fresh '_y
    bcf_constraint '_x '_y
    bcf_step with '_x '_y
    bcf_end '_x                  -- activate _7
    bcf_clean
    bcf_step                     -- _0 = Ok(move _7)
    -- the returned borrow outlives the function: '_y is fused with 'a
    bcf_constraint '_y 'a
    bcf_constraint 'a '_y
    bcf_collapse '_y 'a
    bcf_run                      -- StorageDead(_7, b, opt); @out = Ok(move _0)

end BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087
