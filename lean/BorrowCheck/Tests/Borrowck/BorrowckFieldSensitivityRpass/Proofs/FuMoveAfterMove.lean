/- The function `fu_move_after_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_move_after_move' (ext : Externals) :
    ∀ hwf : Fn.fu_move_after_move.WellFormed (decls ext), Fn.fu_move_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _10 = false
  bc_step                       -- _2 = Box::new(1isize)
  bc_step                       -- _3 = Box::new(2isize)
  bc_step                       -- _10 = true
  bc_step                       -- x = B(move _2, move _3)
  bc_storage_dead               -- _3
  bc_storage_dead               -- _2
  bc_step                       -- _5 = move x.0
  bc_step                       -- drop(move _5)
  bc_step                       -- match _r3
  · -- Ok of `drop(x.a)`
    bc_step                       -- _4 = move _r3.0
    bc_step                       -- end of the branch
    bc_storage_dead               -- _5
    bc_storage_dead               -- _4
    bc_step                       -- _7 = Box::new(3isize)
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
    bc_step                       -- z = B(move _7, move x.1)
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
      (p := ⟨"_10", []⟩) (p' := ⟨"x", [.consField "B" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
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
    bc_run
    · -- Ok of `drop(z.b)`
      -- the drop of z.0 ('_d25), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
      -- if _c27, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
        -- the drop of x.1 ('_d29), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      case hF =>
        -- s0 false: return
        bc_run
    · -- panic of `drop(z.b)`
      -- the drop of z.0 ('_d14), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
      · -- Ok of the drop of z.0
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
      · -- panic of the drop of z.0: abort
        bc_run
  · -- panic of `drop(x.a)`: _c4 = copy _10; if _c4
    bc_run
    · -- drop flag set
      -- the drop of x.1 ('_d6), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
