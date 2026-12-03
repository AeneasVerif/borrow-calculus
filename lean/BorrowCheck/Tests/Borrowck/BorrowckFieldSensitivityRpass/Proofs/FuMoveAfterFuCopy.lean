/- The function `fu_move_after_fu_copy` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_move_after_fu_copy' (ext : Externals) :
    ∀ hwf : Fn.fu_move_after_fu_copy.WellFormed (decls ext), Fn.fu_move_after_fu_copy.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _6 = false
  bc_step                       -- _2 = Box::new(2isize)
  bc_step                       -- _6 = true
  bc_step                       -- x = A(1isize, move _2)
  bc_storage_dead               -- _2
  bc_step                       -- _4 = Box::new(3isize)
  bc_step                       -- _y_3 = A(copy x.0, move _4)
  bc_storage_dead               -- _4
  -- the drop flag: _6 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRv.op rfl
    (BorrowCheck.BC.EvalOp.literalValue rfl rfl))
  · bc_solve
  · bc_solve
  · bc_solve
  · bc_solve
  rw [SeqPost.unit]
  -- _6 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨0⟩)
    (p := ⟨"_6", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bc_solve
  case hwrite => bc_solve
  bc_step                       -- _z_5 = A(4isize, move x.1)
  -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
    (p := ⟨"_6", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bc_solve
  case hacc => bc_solve
  case hcompat => bc_solve
  case hvalid => bc_solve
  case hwf => bc_solve
  case hwrite => bc_solve
  -- _6 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
  refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_6" then
    ("_6", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
  · bc_solve
  · bc_solve
  bc_run
  -- the drop of _z_5.1 ('_d3), promising ⊥(Box<isize>)
  bc_drop_glue
  bc_run
  · -- Ok of the drop of _z_5.1
    -- the drop of _y_3.1 ('_d15), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    -- if _c17, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
      -- the drop of x.1 ('_d19), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    case hF =>
      -- s0 false: return
      bc_run
  · -- panic of the drop of _z_5.1
    -- the drop of _y_3.1 ('_d5), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_3.1
      -- if _c8, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
        -- the drop of x.1 ('_d10), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      case hF =>
        -- s0 false: return
        bc_run
    · -- panic of the drop of _y_3.1: abort
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
