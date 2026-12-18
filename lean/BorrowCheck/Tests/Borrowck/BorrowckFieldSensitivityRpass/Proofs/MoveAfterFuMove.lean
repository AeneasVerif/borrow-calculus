/- The function `move_after_fu_move` borrow-checks. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs.Lemmas

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

set_option maxHeartbeats 40000000 in
theorem borrowChecks_move_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_fu_move.WellFormed (decls ext), Fn.move_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _9 = false
  bc_step                       -- _8 = false
  bc_step                       -- _2 = Box::new(1isize)
  bc_step                       -- _3 = Box::new(2isize)
  bc_step                       -- _8 = true
  bc_step                       -- _9 = true
  bc_step                       -- x = B(move _2, move _3)
  bc_drop_large '_x0            -- end of the storage of _3
  bc_drop_large '_x2            -- end of the storage of _2
  bc_step                       -- _5 = Box::new(3isize)
  -- the drop flag: _9 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRv.op rfl
    (BorrowCheck.BC.EvalOp.literalValue rfl rfl))
  · bc_solve
  · bc_solve
  · bc_solve
  · bc_solve
  rw [SeqPost.unit]
  -- _9 becomes the symbolic boolean s1 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨1⟩)
    (p := ⟨"_9", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bc_solve
  case hwrite => bc_solve
  bc_step                       -- y = B(move _5, move x.1)
  -- x.1, moved out, is `⊥(Box<isize>)` when s1 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
    (p := ⟨"_9", []⟩) (p' := ⟨"x", [.consField "B" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bc_solve
  case hacc => bc_solve
  case hcompat => bc_solve
  case hvalid => bc_solve
  case hwf => bc_solve
  case hwrite => bc_solve
  -- _9 : s1 forgets its value `false` (Subtype-SymbolicSubtype)
  refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_9" then
    ("_9", .symbolic ⟨1⟩ .bool) else q) ?_ ?_ ?_
  · bc_solve
  · bc_solve
  bc_drop_large '_x3            -- end of the storage of _5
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
  bc_step                       -- _7 = move x.0
  -- x.0, moved out, is `⊥(Box<isize>)` when s0 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
    (p := ⟨"_8", []⟩) (p' := ⟨"x", [.consField "B" 0 0]⟩) (τ' := .box (.lit (.int .isize)))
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
  bc_step                       -- _r4 = drop::<'static, Box<isize>>(move _7)
  bc_step                       -- match _r4
  · -- Ok of `_r4`
    bc_step                       -- _6 = move _r4.0
    bc_step                       -- end of the branch
    bc_drop_large '_x36           -- end of the storage of _7
    bc_drop_large '_x37           -- end of the storage of _6
    bc_run
    bc_drop_large '_d38           -- the drop of y.0
    bc_run
    · -- Ok of `_r39`
      bc_drop_large '_d63           -- the drop of y.1
      bc_step                       -- match _r64
      · -- Ok of `_r64`
        bc_step                       -- end of the branch
        bc_drop_large '_x88           -- end of the storage of y
        bc_step                       -- _8 = false
        bc_step                       -- _9 = false
        bc_drop_large '_x89           -- end of the storage of x
        bc_drop_large '_x90           -- end of the storage of _9
        bc_drop_large '_x91           -- end of the storage of _8
        bc_run
      · -- panic of `_r64`
        bc_run
        -- if _c65, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
        refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
        apply wpStmt_switchSymbolic ?hdom_c65 ?htrue_c65 ?hfalse_c65 ?hacc_c65 ?hexpT_c65 ?hT_c65 ?hexpF_c65
          ?hF_c65
        case hdom_c65 => bc_solve
        case htrue_c65 => bc_solve
        case hfalse_c65 => bc_solve
        case hacc_c65 => bc_solve
        case hexpT_c65 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bc_solve)
          exact List.Forall₂.nil
        case hexpF_c65 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bc_solve)
          exact List.Forall₂.nil
        case hT_c65 =>
          -- s0 true
          bc_step                       -- end of the branch
          bc_drop_large '_d75           -- the drop of x.0
          bc_run
          · -- Ok of `_r76`
            -- if _c79, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
            apply wpStmt_switchSymbolic ?hdom_c79 ?htrue_c79 ?hfalse_c79 ?hacc_c79 ?hexpT_c79 ?hT_c79 ?hexpF_c79
              ?hF_c79
            case hdom_c79 => bc_solve
            case htrue_c79 => bc_solve
            case hfalse_c79 => bc_solve
            case hacc_c79 => bc_solve
            case hexpT_c79 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hexpF_c79 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hT_c79 =>
              -- s1 true
              bc_step                       -- end of the branch
              bc_drop_large '_d82           -- the drop of x.1
              bc_step                       -- match _r83
              · -- Ok of `_r83`
                bc_step                       -- end of the branch
                bc_drop_large '_x86           -- end of the storage of _9
                bc_drop_large '_x87           -- end of the storage of _8
                bc_run
              · -- panic of `_r83`
                bc_drop_large '_x84           -- end of the storage of _9
                bc_drop_large '_x85           -- end of the storage of _8
                bc_run
            case hF_c79 =>
              -- s1 false
              bc_drop_large '_x80           -- end of the storage of _9
              bc_drop_large '_x81           -- end of the storage of _8
              bc_run
          · -- panic of `_r76`
            bc_drop_large '_x77           -- end of the storage of _9
            bc_drop_large '_x78           -- end of the storage of _8
            bc_run
        case hF_c65 =>
          -- s0 false
          bc_run
          -- if _c66, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
          apply wpStmt_switchSymbolic ?hdom_c66 ?htrue_c66 ?hfalse_c66 ?hacc_c66 ?hexpT_c66 ?hT_c66 ?hexpF_c66
            ?hF_c66
          case hdom_c66 => bc_solve
          case htrue_c66 => bc_solve
          case hfalse_c66 => bc_solve
          case hacc_c66 => bc_solve
          case hexpT_c66 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hexpF_c66 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hT_c66 =>
            -- s1 true
            bc_step                       -- end of the branch
            bc_drop_large '_d69           -- the drop of x.1
            bc_step                       -- match _r70
            · -- Ok of `_r70`
              bc_step                       -- end of the branch
              bc_drop_large '_x73           -- end of the storage of _9
              bc_drop_large '_x74           -- end of the storage of _8
              bc_run
            · -- panic of `_r70`
              bc_drop_large '_x71           -- end of the storage of _9
              bc_drop_large '_x72           -- end of the storage of _8
              bc_run
          case hF_c66 =>
            -- s1 false
            bc_drop_large '_x67           -- end of the storage of _9
            bc_drop_large '_x68           -- end of the storage of _8
            bc_run
    · -- panic of `_r39`
      bc_run
      -- if _c40, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
      refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
      apply wpStmt_switchSymbolic ?hdom_c40 ?htrue_c40 ?hfalse_c40 ?hacc_c40 ?hexpT_c40 ?hT_c40 ?hexpF_c40
        ?hF_c40
      case hdom_c40 => bc_solve
      case htrue_c40 => bc_solve
      case hfalse_c40 => bc_solve
      case hacc_c40 => bc_solve
      case hexpT_c40 =>
        unfold BorrowCheck.BC.Env.Expand
        repeat (apply List.Forall₂.cons; focus bc_solve)
        exact List.Forall₂.nil
      case hexpF_c40 =>
        unfold BorrowCheck.BC.Env.Expand
        repeat (apply List.Forall₂.cons; focus bc_solve)
        exact List.Forall₂.nil
      case hT_c40 =>
        -- s0 true
        bc_step                       -- end of the branch
        bc_drop_large '_d50           -- the drop of x.0
        bc_run
        · -- Ok of `_r51`
          -- if _c54, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
          apply wpStmt_switchSymbolic ?hdom_c54 ?htrue_c54 ?hfalse_c54 ?hacc_c54 ?hexpT_c54 ?hT_c54 ?hexpF_c54
            ?hF_c54
          case hdom_c54 => bc_solve
          case htrue_c54 => bc_solve
          case hfalse_c54 => bc_solve
          case hacc_c54 => bc_solve
          case hexpT_c54 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hexpF_c54 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hT_c54 =>
            -- s1 true
            bc_step                       -- end of the branch
            bc_drop_large '_d57           -- the drop of x.1
            bc_step                       -- match _r58
            · -- Ok of `_r58`
              bc_step                       -- end of the branch
              bc_drop_large '_x61           -- end of the storage of _9
              bc_drop_large '_x62           -- end of the storage of _8
              bc_run
            · -- panic of `_r58`
              bc_drop_large '_x59           -- end of the storage of _9
              bc_drop_large '_x60           -- end of the storage of _8
              bc_run
          case hF_c54 =>
            -- s1 false
            bc_drop_large '_x55           -- end of the storage of _9
            bc_drop_large '_x56           -- end of the storage of _8
            bc_run
        · -- panic of `_r51`
          bc_drop_large '_x52           -- end of the storage of _9
          bc_drop_large '_x53           -- end of the storage of _8
          bc_run
      case hF_c40 =>
        -- s0 false
        bc_run
        -- if _c41, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
        refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
        apply wpStmt_switchSymbolic ?hdom_c41 ?htrue_c41 ?hfalse_c41 ?hacc_c41 ?hexpT_c41 ?hT_c41 ?hexpF_c41
          ?hF_c41
        case hdom_c41 => bc_solve
        case htrue_c41 => bc_solve
        case hfalse_c41 => bc_solve
        case hacc_c41 => bc_solve
        case hexpT_c41 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bc_solve)
          exact List.Forall₂.nil
        case hexpF_c41 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bc_solve)
          exact List.Forall₂.nil
        case hT_c41 =>
          -- s1 true
          bc_step                       -- end of the branch
          bc_drop_large '_d44           -- the drop of x.1
          bc_step                       -- match _r45
          · -- Ok of `_r45`
            bc_step                       -- end of the branch
            bc_drop_large '_x48           -- end of the storage of _9
            bc_drop_large '_x49           -- end of the storage of _8
            bc_run
          · -- panic of `_r45`
            bc_drop_large '_x46           -- end of the storage of _9
            bc_drop_large '_x47           -- end of the storage of _8
            bc_run
        case hF_c41 =>
          -- s1 false
          bc_drop_large '_x42           -- end of the storage of _9
          bc_drop_large '_x43           -- end of the storage of _8
          bc_run
  · -- panic of `_r4`
    bc_drop_large '_d5            -- the drop of y.0
    bc_run
    · -- Ok of `_r6`
      bc_drop_large '_d9            -- the drop of y.1
      bc_run
      · -- Ok of `_r10`
        -- if _c13, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
        refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
        apply wpStmt_switchSymbolic ?hdom_c13 ?htrue_c13 ?hfalse_c13 ?hacc_c13 ?hexpT_c13 ?hT_c13 ?hexpF_c13
          ?hF_c13
        case hdom_c13 => bc_solve
        case htrue_c13 => bc_solve
        case hfalse_c13 => bc_solve
        case hacc_c13 => bc_solve
        case hexpT_c13 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bc_solve)
          exact List.Forall₂.nil
        case hexpF_c13 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bc_solve)
          exact List.Forall₂.nil
        case hT_c13 =>
          -- s0 true
          bc_step                       -- end of the branch
          bc_drop_large '_d23           -- the drop of x.0
          bc_run
          · -- Ok of `_r24`
            -- if _c27, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
            apply wpStmt_switchSymbolic ?hdom_c27 ?htrue_c27 ?hfalse_c27 ?hacc_c27 ?hexpT_c27 ?hT_c27 ?hexpF_c27
              ?hF_c27
            case hdom_c27 => bc_solve
            case htrue_c27 => bc_solve
            case hfalse_c27 => bc_solve
            case hacc_c27 => bc_solve
            case hexpT_c27 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hexpF_c27 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hT_c27 =>
              -- s1 true
              bc_step                       -- end of the branch
              bc_drop_large '_d30           -- the drop of x.1
              bc_step                       -- match _r31
              · -- Ok of `_r31`
                bc_step                       -- end of the branch
                bc_drop_large '_x34           -- end of the storage of _9
                bc_drop_large '_x35           -- end of the storage of _8
                bc_run
              · -- panic of `_r31`
                bc_drop_large '_x32           -- end of the storage of _9
                bc_drop_large '_x33           -- end of the storage of _8
                bc_run
            case hF_c27 =>
              -- s1 false
              bc_drop_large '_x28           -- end of the storage of _9
              bc_drop_large '_x29           -- end of the storage of _8
              bc_run
          · -- panic of `_r24`
            bc_drop_large '_x25           -- end of the storage of _9
            bc_drop_large '_x26           -- end of the storage of _8
            bc_run
        case hF_c13 =>
          -- s0 false
          bc_run
          -- if _c14, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
          apply wpStmt_switchSymbolic ?hdom_c14 ?htrue_c14 ?hfalse_c14 ?hacc_c14 ?hexpT_c14 ?hT_c14 ?hexpF_c14
            ?hF_c14
          case hdom_c14 => bc_solve
          case htrue_c14 => bc_solve
          case hfalse_c14 => bc_solve
          case hacc_c14 => bc_solve
          case hexpT_c14 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hexpF_c14 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hT_c14 =>
            -- s1 true
            bc_step                       -- end of the branch
            bc_drop_large '_d17           -- the drop of x.1
            bc_step                       -- match _r18
            · -- Ok of `_r18`
              bc_step                       -- end of the branch
              bc_drop_large '_x21           -- end of the storage of _9
              bc_drop_large '_x22           -- end of the storage of _8
              bc_run
            · -- panic of `_r18`
              bc_drop_large '_x19           -- end of the storage of _9
              bc_drop_large '_x20           -- end of the storage of _8
              bc_run
          case hF_c14 =>
            -- s1 false
            bc_drop_large '_x15           -- end of the storage of _9
            bc_drop_large '_x16           -- end of the storage of _8
            bc_run
      · -- panic of `_r10`
        bc_drop_large '_x11           -- end of the storage of _9
        bc_drop_large '_x12           -- end of the storage of _8
        bc_run
    · -- panic of `_r6`
      bc_drop_large '_x7            -- end of the storage of _9
      bc_drop_large '_x8            -- end of the storage of _8
      bc_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
