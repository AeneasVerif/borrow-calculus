/- The function `copy_after_field_assign_after_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_field_assign_after_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_field_assign_after_move.WellFormed (decls ext), Fn.copy_after_field_assign_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _8 = false
  bc_step                       -- _2 = Box::new(2isize)
  bc_step                       -- _8 = true
  bc_step                       -- x = A(1isize, move _2)
  bc_storage_dead               -- _2
  -- the drop flag: _8 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRv.op rfl
    (BorrowCheck.BC.EvalOp.literalValue rfl rfl))
  · bc_solve
  · bc_solve
  · bc_solve
  · bc_solve
  rw [SeqPost.unit]
  -- _8 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨0⟩)
    (p := ⟨"_8", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bc_solve
  case hwrite => bc_solve
  bc_step                       -- _4 = move x.1
  bc_step                       -- drop(move _4)
  bc_step                       -- match _r2
  · -- Ok of `drop(x.b)`
    -- _8 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_8" then
      ("_8", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bc_solve
    · bc_solve
    bc_run
    · -- Ok of `drop(*x.b)`
      -- the drop of x.1 ('_d21), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- panic of `drop(*x.b)`: _c13 = copy _8; if _c13
      bc_run
      · -- drop flag set
        -- the drop of x.1 ('_d15), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      · -- drop flag unset: return
        bc_run
  · -- panic of `drop(x.b)`
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
      (p := ⟨"_8", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
      ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
    case hflag => bc_solve
    case hacc => bc_solve
    case hcompat => bc_solve
    case hvalid => bc_solve
    case hwf => bc_solve
    case hwrite => bc_solve
    -- _8 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_8" then
      ("_8", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bc_solve
    · bc_solve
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
