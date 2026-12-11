/- The function `borrow_after_assign_after_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_assign_after_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_assign_after_move.WellFormed (decls ext), Fn.borrow_after_assign_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _10 = false
  bc_step                       -- _2 = Box::new(2isize)
  bc_step                       -- _10 = true
  bc_step                       -- x = A(1isize, move _2)
  bc_storage_dead               -- _2
  -- the drop flag: _10 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRv.op rfl
    (BorrowCheck.BC.EvalOp.literalValue rfl rfl))
  · bc_solve
  · bc_solve
  · bc_solve
  · bc_solve
  rw [SeqPost.unit]
  -- _10 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨0⟩)
    (p := ⟨"_10", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bc_solve
  case hwrite => bc_solve
  bc_step                       -- _4 = move x.1
  -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
    (p := ⟨"_10", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bc_solve
  case hacc => bc_solve
  case hcompat => bc_solve
  case hvalid => bc_solve
  case hwf => bc_solve
  case hwrite => bc_solve
  -- _10 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
  refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_10" then
    ("_10", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
  · bc_solve
  · bc_solve
  bc_step                       -- drop(move _4)
  bc_step                       -- match _r2
  · -- Ok of `drop(x.b)`
    -- x = move _5 overwrites the partially moved x, folded first
    bc_reorg { x : ⊥(A) }
    bc_run
    -- p = &x.1 ('_1)
    bc_fresh '_1
    bc_step with '_1 '_1
    bc_run
    · -- Ok of `drop(**p)`
      -- '_1 ends
      bc_end '_1
      bc_clean
      -- the drop of x.1 ('_d23), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- panic of `drop(**p)`
      bc_run
      · -- drop flag set
        -- '_1 ends
        bc_end '_1
        bc_clean
        -- the drop of x.1 ('_d16), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      · -- drop flag unset
        -- '_1 ends
        bc_end '_1
        bc_clean
        -- return
        bc_run
  · -- panic of `drop(x.b)`
    bc_run
    -- if _c3, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
    refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
    apply wpStmt_switchSymbolic ?hdom ?htrue ?hfalse ?hacc ?hexpT ?hT ?hexpF ?hF
    case hdom => bc_solve
    case htrue => bc_solve
    case hfalse => bc_solve
    case hacc => bc_solve
    case hexpT => bc_solve
    case hexpF => bc_solve
    case hT =>
      -- s0 true: x.1 is initialized
      bc_step                       -- end of the branch
      -- the drop of x.1 ('_d5), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    case hF =>
      -- s0 false: return
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
