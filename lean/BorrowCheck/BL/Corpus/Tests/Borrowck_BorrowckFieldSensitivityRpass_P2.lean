import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Tests.Borrowck_BorrowckFieldSensitivityRpass_Lem

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- the proofs grow with the size of the crate
set_option maxHeartbeats 40000000 in
theorem frag_borrowChecks_move_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_fu_move.WellFormed (decls ext), Fn.move_after_fu_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _9 = false
  bcf_step                       -- _8 = false
  bcf_step                       -- _2 = Box::new(1isize)
  bcf_step                       -- _3 = Box::new(2isize)
  bcf_step                       -- _8 = true
  bcf_step                       -- _9 = true
  bcf_step                       -- x = B(move _2, move _3)
  bcf_drop_large '_x0            -- end of the storage of _3
  bcf_drop_large '_x2            -- end of the storage of _2
  bcf_step                       -- _5 = Box::new(3isize)
  -- the drop flag: _9 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRvF.op rfl
    (BorrowCheck.BC.EvalOpF.literalValue rfl rfl))
  · bcf_solve
  · bcf_solve
  · bcf_solve
  · bcf_solve
  rw [SeqPost.unit]
  -- _9 becomes the symbolic boolean s1 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.freshSymbolic (s := ⟨1⟩)
    (p := ⟨"_9", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bcf_solve
  case hwrite => bcf_solve
  bcf_step                       -- y = B(move _5, move x.1)
  -- x.1, moved out, is `⊥(Box<isize>)` when s1 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.addIfThenElseFalse
    (p := ⟨"_9", []⟩) (p' := ⟨"x", [.consField "B" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bcf_solve
  case hacc => bcf_solve
  case hcompat => bcf_solve
  case hvalid => bcf_solve
  case hwf => bcf_solve
  case hwrite => bcf_solve
  -- _9 : s1 forgets its value `false` (Subtype-SymbolicSubtype)
  refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_9" then
    ("_9", .symbolic ⟨1⟩ .bool) else q) ?_ ?_ ?_
  · bcf_solve
  · bcf_solve
  bcf_drop_large '_x3            -- end of the storage of _5
  -- the drop flag: _8 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRvF.op rfl
    (BorrowCheck.BC.EvalOpF.literalValue rfl rfl))
  · bcf_solve
  · bcf_solve
  · bcf_solve
  · bcf_solve
  rw [SeqPost.unit]
  -- _8 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.freshSymbolic (s := ⟨0⟩)
    (p := ⟨"_8", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bcf_solve
  case hwrite => bcf_solve
  bcf_step                       -- _7 = move x.0
  -- x.0, moved out, is `⊥(Box<isize>)` when s0 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.addIfThenElseFalse
    (p := ⟨"_8", []⟩) (p' := ⟨"x", [.consField "B" 0 0]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bcf_solve
  case hacc => bcf_solve
  case hcompat => bcf_solve
  case hvalid => bcf_solve
  case hwf => bcf_solve
  case hwrite => bcf_solve
  -- _8 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
  refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_8" then
    ("_8", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
  · bcf_solve
  · bcf_solve
  bcf_step                       -- _r4 = drop::<'static, Box<isize>>(move _7)
  bcf_step                       -- match _r4
  · -- Ok of `_r4`
    bcf_step                       -- _6 = move _r4.0
    bcf_step                       -- end of the branch
    bcf_drop_large '_x36           -- end of the storage of _7
    bcf_drop_large '_x37           -- end of the storage of _6
    bcf_run
    bcf_drop_large '_d38           -- the drop of y.0
    bcf_run
    · -- Ok of `_r39`
      bcf_drop_large '_d63           -- the drop of y.1
      bcf_step                       -- match _r64
      · -- Ok of `_r64`
        bcf_step                       -- end of the branch
        bcf_drop_large '_x88           -- end of the storage of y
        bcf_step                       -- _8 = false
        bcf_step                       -- _9 = false
        bcf_drop_large '_x89           -- end of the storage of x
        bcf_drop_large '_x90           -- end of the storage of _9
        bcf_drop_large '_x91           -- end of the storage of _8
        bcf_run
      · -- panic of `_r64`
        bcf_run
        -- if _c65, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
        refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
        apply frag_wpStmt_switchSymbolic ?hdom_c65 ?htrue_c65 ?hfalse_c65 ?hacc_c65 ?hexpT_c65 ?hT_c65 ?hexpF_c65
          ?hF_c65
        case hdom_c65 => bcf_solve
        case htrue_c65 => bcf_solve
        case hfalse_c65 => bcf_solve
        case hacc_c65 => bcf_solve
        case hexpT_c65 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bcf_solve)
          exact List.Forall₂.nil
        case hexpF_c65 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bcf_solve)
          exact List.Forall₂.nil
        case hT_c65 =>
          -- s0 true
          bcf_step                       -- end of the branch
          bcf_drop_large '_d75           -- the drop of x.0
          bcf_run
          · -- Ok of `_r76`
            -- if _c79, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
            apply frag_wpStmt_switchSymbolic ?hdom_c79 ?htrue_c79 ?hfalse_c79 ?hacc_c79 ?hexpT_c79 ?hT_c79 ?hexpF_c79
              ?hF_c79
            case hdom_c79 => bcf_solve
            case htrue_c79 => bcf_solve
            case hfalse_c79 => bcf_solve
            case hacc_c79 => bcf_solve
            case hexpT_c79 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hexpF_c79 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hT_c79 =>
              -- s1 true
              bcf_step                       -- end of the branch
              bcf_drop_large '_d82           -- the drop of x.1
              bcf_step                       -- match _r83
              · -- Ok of `_r83`
                bcf_step                       -- end of the branch
                bcf_drop_large '_x86           -- end of the storage of _9
                bcf_drop_large '_x87           -- end of the storage of _8
                bcf_run
              · -- panic of `_r83`
                bcf_drop_large '_x84           -- end of the storage of _9
                bcf_drop_large '_x85           -- end of the storage of _8
                bcf_run
            case hF_c79 =>
              -- s1 false
              bcf_drop_large '_x80           -- end of the storage of _9
              bcf_drop_large '_x81           -- end of the storage of _8
              bcf_run
          · -- panic of `_r76`
            bcf_drop_large '_x77           -- end of the storage of _9
            bcf_drop_large '_x78           -- end of the storage of _8
            bcf_run
        case hF_c65 =>
          -- s0 false
          bcf_run
          -- if _c66, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
          apply frag_wpStmt_switchSymbolic ?hdom_c66 ?htrue_c66 ?hfalse_c66 ?hacc_c66 ?hexpT_c66 ?hT_c66 ?hexpF_c66
            ?hF_c66
          case hdom_c66 => bcf_solve
          case htrue_c66 => bcf_solve
          case hfalse_c66 => bcf_solve
          case hacc_c66 => bcf_solve
          case hexpT_c66 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hexpF_c66 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hT_c66 =>
            -- s1 true
            bcf_step                       -- end of the branch
            bcf_drop_large '_d69           -- the drop of x.1
            bcf_step                       -- match _r70
            · -- Ok of `_r70`
              bcf_step                       -- end of the branch
              bcf_drop_large '_x73           -- end of the storage of _9
              bcf_drop_large '_x74           -- end of the storage of _8
              bcf_run
            · -- panic of `_r70`
              bcf_drop_large '_x71           -- end of the storage of _9
              bcf_drop_large '_x72           -- end of the storage of _8
              bcf_run
          case hF_c66 =>
            -- s1 false
            bcf_drop_large '_x67           -- end of the storage of _9
            bcf_drop_large '_x68           -- end of the storage of _8
            bcf_run
    · -- panic of `_r39`
      bcf_run
      -- if _c40, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
      refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
      apply frag_wpStmt_switchSymbolic ?hdom_c40 ?htrue_c40 ?hfalse_c40 ?hacc_c40 ?hexpT_c40 ?hT_c40 ?hexpF_c40
        ?hF_c40
      case hdom_c40 => bcf_solve
      case htrue_c40 => bcf_solve
      case hfalse_c40 => bcf_solve
      case hacc_c40 => bcf_solve
      case hexpT_c40 =>
        unfold BorrowCheck.BC.Env.Expand
        repeat (apply List.Forall₂.cons; focus bcf_solve)
        exact List.Forall₂.nil
      case hexpF_c40 =>
        unfold BorrowCheck.BC.Env.Expand
        repeat (apply List.Forall₂.cons; focus bcf_solve)
        exact List.Forall₂.nil
      case hT_c40 =>
        -- s0 true
        bcf_step                       -- end of the branch
        bcf_drop_large '_d50           -- the drop of x.0
        bcf_run
        · -- Ok of `_r51`
          -- if _c54, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
          apply frag_wpStmt_switchSymbolic ?hdom_c54 ?htrue_c54 ?hfalse_c54 ?hacc_c54 ?hexpT_c54 ?hT_c54 ?hexpF_c54
            ?hF_c54
          case hdom_c54 => bcf_solve
          case htrue_c54 => bcf_solve
          case hfalse_c54 => bcf_solve
          case hacc_c54 => bcf_solve
          case hexpT_c54 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hexpF_c54 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hT_c54 =>
            -- s1 true
            bcf_step                       -- end of the branch
            bcf_drop_large '_d57           -- the drop of x.1
            bcf_step                       -- match _r58
            · -- Ok of `_r58`
              bcf_step                       -- end of the branch
              bcf_drop_large '_x61           -- end of the storage of _9
              bcf_drop_large '_x62           -- end of the storage of _8
              bcf_run
            · -- panic of `_r58`
              bcf_drop_large '_x59           -- end of the storage of _9
              bcf_drop_large '_x60           -- end of the storage of _8
              bcf_run
          case hF_c54 =>
            -- s1 false
            bcf_drop_large '_x55           -- end of the storage of _9
            bcf_drop_large '_x56           -- end of the storage of _8
            bcf_run
        · -- panic of `_r51`
          bcf_drop_large '_x52           -- end of the storage of _9
          bcf_drop_large '_x53           -- end of the storage of _8
          bcf_run
      case hF_c40 =>
        -- s0 false
        bcf_run
        -- if _c41, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
        refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
        apply frag_wpStmt_switchSymbolic ?hdom_c41 ?htrue_c41 ?hfalse_c41 ?hacc_c41 ?hexpT_c41 ?hT_c41 ?hexpF_c41
          ?hF_c41
        case hdom_c41 => bcf_solve
        case htrue_c41 => bcf_solve
        case hfalse_c41 => bcf_solve
        case hacc_c41 => bcf_solve
        case hexpT_c41 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bcf_solve)
          exact List.Forall₂.nil
        case hexpF_c41 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bcf_solve)
          exact List.Forall₂.nil
        case hT_c41 =>
          -- s1 true
          bcf_step                       -- end of the branch
          bcf_drop_large '_d44           -- the drop of x.1
          bcf_step                       -- match _r45
          · -- Ok of `_r45`
            bcf_step                       -- end of the branch
            bcf_drop_large '_x48           -- end of the storage of _9
            bcf_drop_large '_x49           -- end of the storage of _8
            bcf_run
          · -- panic of `_r45`
            bcf_drop_large '_x46           -- end of the storage of _9
            bcf_drop_large '_x47           -- end of the storage of _8
            bcf_run
        case hF_c41 =>
          -- s1 false
          bcf_drop_large '_x42           -- end of the storage of _9
          bcf_drop_large '_x43           -- end of the storage of _8
          bcf_run
  · -- panic of `_r4`
    bcf_drop_large '_d5            -- the drop of y.0
    bcf_run
    · -- Ok of `_r6`
      bcf_drop_large '_d9            -- the drop of y.1
      bcf_run
      · -- Ok of `_r10`
        -- if _c13, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
        refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
        apply frag_wpStmt_switchSymbolic ?hdom_c13 ?htrue_c13 ?hfalse_c13 ?hacc_c13 ?hexpT_c13 ?hT_c13 ?hexpF_c13
          ?hF_c13
        case hdom_c13 => bcf_solve
        case htrue_c13 => bcf_solve
        case hfalse_c13 => bcf_solve
        case hacc_c13 => bcf_solve
        case hexpT_c13 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bcf_solve)
          exact List.Forall₂.nil
        case hexpF_c13 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bcf_solve)
          exact List.Forall₂.nil
        case hT_c13 =>
          -- s0 true
          bcf_step                       -- end of the branch
          bcf_drop_large '_d23           -- the drop of x.0
          bcf_run
          · -- Ok of `_r24`
            -- if _c27, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
            apply frag_wpStmt_switchSymbolic ?hdom_c27 ?htrue_c27 ?hfalse_c27 ?hacc_c27 ?hexpT_c27 ?hT_c27 ?hexpF_c27
              ?hF_c27
            case hdom_c27 => bcf_solve
            case htrue_c27 => bcf_solve
            case hfalse_c27 => bcf_solve
            case hacc_c27 => bcf_solve
            case hexpT_c27 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hexpF_c27 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hT_c27 =>
              -- s1 true
              bcf_step                       -- end of the branch
              bcf_drop_large '_d30           -- the drop of x.1
              bcf_step                       -- match _r31
              · -- Ok of `_r31`
                bcf_step                       -- end of the branch
                bcf_drop_large '_x34           -- end of the storage of _9
                bcf_drop_large '_x35           -- end of the storage of _8
                bcf_run
              · -- panic of `_r31`
                bcf_drop_large '_x32           -- end of the storage of _9
                bcf_drop_large '_x33           -- end of the storage of _8
                bcf_run
            case hF_c27 =>
              -- s1 false
              bcf_drop_large '_x28           -- end of the storage of _9
              bcf_drop_large '_x29           -- end of the storage of _8
              bcf_run
          · -- panic of `_r24`
            bcf_drop_large '_x25           -- end of the storage of _9
            bcf_drop_large '_x26           -- end of the storage of _8
            bcf_run
        case hF_c13 =>
          -- s0 false
          bcf_run
          -- if _c14, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
          apply frag_wpStmt_switchSymbolic ?hdom_c14 ?htrue_c14 ?hfalse_c14 ?hacc_c14 ?hexpT_c14 ?hT_c14 ?hexpF_c14
            ?hF_c14
          case hdom_c14 => bcf_solve
          case htrue_c14 => bcf_solve
          case hfalse_c14 => bcf_solve
          case hacc_c14 => bcf_solve
          case hexpT_c14 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hexpF_c14 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hT_c14 =>
            -- s1 true
            bcf_step                       -- end of the branch
            bcf_drop_large '_d17           -- the drop of x.1
            bcf_step                       -- match _r18
            · -- Ok of `_r18`
              bcf_step                       -- end of the branch
              bcf_drop_large '_x21           -- end of the storage of _9
              bcf_drop_large '_x22           -- end of the storage of _8
              bcf_run
            · -- panic of `_r18`
              bcf_drop_large '_x19           -- end of the storage of _9
              bcf_drop_large '_x20           -- end of the storage of _8
              bcf_run
          case hF_c14 =>
            -- s1 false
            bcf_drop_large '_x15           -- end of the storage of _9
            bcf_drop_large '_x16           -- end of the storage of _8
            bcf_run
      · -- panic of `_r10`
        bcf_drop_large '_x11           -- end of the storage of _9
        bcf_drop_large '_x12           -- end of the storage of _8
        bcf_run
    · -- panic of `_r6`
      bcf_drop_large '_x7            -- end of the storage of _9
      bcf_drop_large '_x8            -- end of the storage of _8
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_move_after_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_move.WellFormed (decls ext), Fn.move_after_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _8 = false
  bcf_step                       -- _2 = Box::new(1isize)
  bcf_step                       -- _3 = Box::new(2isize)
  bcf_step                       -- _8 = true
  bcf_step                       -- x = B(move _2, move _3)
  bcf_storage_dead               -- _3
  bcf_storage_dead               -- _2
  bcf_step                       -- _5 = move x.0
  bcf_step                       -- drop(move _5)
  bcf_step                       -- match _r3
  · -- Ok of `drop(x.a)`
    bcf_step                     -- _4 = move _r3.0
    bcf_step                     -- end of the branch
    bcf_storage_dead             -- _5
    bcf_storage_dead             -- _4
    -- the drop flag: _8 = false, with the singleton type `false` (Op-Literal-Value)
    refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
    apply wpStmt_assign (BorrowCheck.BC.EvalRvF.op rfl
      (BorrowCheck.BC.EvalOpF.literalValue rfl rfl))
    · bcf_solve
    · bcf_solve
    · bcf_solve
    · bcf_solve
    rw [SeqPost.unit]
    -- _8 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
    apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.freshSymbolic (s := ⟨0⟩)
      (p := ⟨"_8", []⟩) ?hfresh ?hacc ?hwrite rfl)
    case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
    case hacc => bcf_solve
    case hwrite => bcf_solve
    bcf_step                       -- _7 = move x.1
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.addIfThenElseFalse
      (p := ⟨"_8", []⟩) (p' := ⟨"x", [.consField "B" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
      ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
    case hflag => bcf_solve
    case hacc => bcf_solve
    case hcompat => bcf_solve
    case hvalid => bcf_solve
    case hwf => bcf_solve
    case hwrite => bcf_solve
    -- _8 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_8" then
      ("_8", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bcf_solve
    · bcf_solve
    bcf_run
    -- if _c13, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
    refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
    apply frag_wpStmt_switchSymbolic ?hdom ?htrue ?hfalse ?hacc ?hexpT ?hT ?hexpF ?hF
    case hdom => bcf_solve
    case htrue => bcf_solve
    case hfalse => bcf_solve
    case hacc => bcf_solve
    case hexpT => bcf_solve
    case hexpF => bcf_solve
    case hT =>
      -- s0 true: x.1 is initialized
      bcf_step                       -- end of the branch
      -- the drop of x.1 ('_d15), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    case hF =>
      -- s0 false: return
      bcf_run
  · -- panic of `drop(x.a)`: _c4 = copy _8; if _c4
    bcf_run
    · -- drop flag set
      -- the drop of x.1 ('_d6), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- drop flag unset: return
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_after_field_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_field_assign_after_fu_move.WellFormed (decls ext), Fn.borrow_after_field_assign_after_fu_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- p = &x.1 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  bcf_run
  · -- Ok of `drop(**p)`
    -- '_1 ends
    bcf_end '_1
    bcf_clean
    -- the drop of _y_3.1 ('_d16), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
    · -- Ok of the drop of _y_3.1
      -- the drop of x.1 ('_d25), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- panic of the drop of _y_3.1: _c18 = copy _8; if _c18
      bcf_run
      · -- drop flag set
        -- the drop of x.1 ('_d20), promising ⊥(Box<isize>)
        bcf_drop_glue
        bcf_run
      · -- drop flag unset: return
        bcf_run
  · -- panic of `drop(**p)`
    -- '_1 ends
    bcf_end '_1
    bcf_clean
    -- the drop of _y_3.1 ('_d4), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
    · -- drop flag set
      -- the drop of x.1 ('_d9), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- drop flag unset: return
      bcf_run
    · -- panic of the drop of _y_3.1: abort
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_fu_move_after_borrow' (ext : Externals) :
    ∀ hwf : Fn.fu_move_after_borrow.WellFormed (decls ext), Fn.fu_move_after_borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- p = &x.0 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  bcf_run
  · -- Ok of `drop(*p)`
    -- the drop of _y_4.1 ('_d7), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
    · -- Ok of the drop of _y_4.1, before the end of the storage of x: '_1 ends
      bcf_end '_1
      bcf_clean
      bcf_run
    · -- panic of the drop of _y_4.1: '_1 ends
      bcf_end '_1
      bcf_clean
      bcf_run
  · -- panic of `drop(*p)`
    -- the drop of _y_4.1 ('_d3), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
    -- '_1 ends
    bcf_end '_1
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_move_after_borrow' (ext : Externals) :
    ∀ hwf : Fn.move_after_borrow.WellFormed (decls ext), Fn.move_after_borrow.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- p = &x.0 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  bcf_run
  · -- Ok of `drop(*p)`, before the end of the storage of x: '_1 ends
    bcf_end '_1
    bcf_clean
    bcf_run
  · -- panic of `drop(*p)`: '_1 ends
    bcf_end '_1
    bcf_clean
    bcf_run
  · -- panic of `drop(x.b)`: '_1 ends
    bcf_end '_1
    bcf_clean
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_move_after_field_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_field_assign_after_fu_move.WellFormed (decls ext), Fn.move_after_field_assign_after_fu_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  · -- Ok of `drop(x.b)`
    -- the drop of _y_3.1 ('_d8), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
  · -- panic of `drop(x.b)`
    -- the drop of _y_3.1 ('_d4), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_move_after_field_assign_after_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_field_assign_after_move.WellFormed (decls ext), Fn.move_after_field_assign_after_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
