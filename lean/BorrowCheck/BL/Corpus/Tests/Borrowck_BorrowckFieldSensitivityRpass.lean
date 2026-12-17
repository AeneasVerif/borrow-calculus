import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Tests.Borrowck_BorrowckFieldSensitivityRpass_Lem

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- the proofs grow with the size of the crate
set_option maxHeartbeats 40000000 in
theorem frag_borrowChecks_fu_move_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.fu_move_after_fu_move.WellFormed (decls ext), Fn.fu_move_after_fu_move.BorrowChecksF (decls ext) hwf := by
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
  -- _9 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.freshSymbolic (s := ⟨0⟩)
    (p := ⟨"_9", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bcf_solve
  case hwrite => bcf_solve
  bcf_step                       -- _y_4 = B(move x.0, move _5)
  -- x.0, moved out, is `⊥(Box<isize>)` when s0 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.addIfThenElseFalse
    (p := ⟨"_9", []⟩) (p' := ⟨"x", [.consField "B" 0 0]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bcf_solve
  case hacc => bcf_solve
  case hcompat => bcf_solve
  case hvalid => bcf_solve
  case hwf => bcf_solve
  case hwrite => bcf_solve
  -- _9 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
  refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_9" then
    ("_9", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
  · bcf_solve
  · bcf_solve
  bcf_drop_large '_x3            -- end of the storage of _5
  bcf_step                       -- _7 = Box::new(4isize)
  -- the drop flag: _8 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRvF.op rfl
    (BorrowCheck.BC.EvalOpF.literalValue rfl rfl))
  · bcf_solve
  · bcf_solve
  · bcf_solve
  · bcf_solve
  rw [SeqPost.unit]
  -- _8 becomes the symbolic boolean s1 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.freshSymbolic (s := ⟨1⟩)
    (p := ⟨"_8", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bcf_solve
  case hwrite => bcf_solve
  bcf_step                       -- _z_6 = B(move _7, move x.1)
  -- x.1, moved out, is `⊥(Box<isize>)` when s1 is false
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
  -- _8 : s1 forgets its value `false` (Subtype-SymbolicSubtype)
  refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_8" then
    ("_8", .symbolic ⟨1⟩ .bool) else q) ?_ ?_ ?_
  · bcf_solve
  · bcf_solve
  bcf_drop_large '_x4            -- end of the storage of _7
  bcf_run
  bcf_drop_large '_d5            -- the drop of _z_6.0
  bcf_run
  · -- Ok of `_r6`
    bcf_drop_large '_d38           -- the drop of _z_6.1
    bcf_step                       -- match _r39
    · -- Ok of `_r39`
      bcf_step                       -- end of the branch
      bcf_drop_large '_x71           -- end of the storage of _z_6
      bcf_drop_large '_d72           -- the drop of _y_4.0
      bcf_run
      · -- Ok of `_r73`
        bcf_drop_large '_d97           -- the drop of _y_4.1
        bcf_step                       -- match _r98
        · -- Ok of `_r98`
          bcf_step                       -- end of the branch
          bcf_drop_large '_x122          -- end of the storage of _y_4
          bcf_step                       -- _8 = false
          bcf_step                       -- _9 = false
          bcf_drop_large '_x123          -- end of the storage of x
          bcf_drop_large '_x124          -- end of the storage of _9
          bcf_drop_large '_x125          -- end of the storage of _8
          bcf_run
        · -- panic of `_r98`
          bcf_run
          -- if _c99, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
          apply frag_wpStmt_switchSymbolic ?hdom_c99 ?htrue_c99 ?hfalse_c99 ?hacc_c99 ?hexpT_c99 ?hT_c99 ?hexpF_c99
            ?hF_c99
          case hdom_c99 => bcf_solve
          case htrue_c99 => bcf_solve
          case hfalse_c99 => bcf_solve
          case hacc_c99 => bcf_solve
          case hexpT_c99 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hexpF_c99 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hT_c99 =>
            -- s0 true
            bcf_step                       -- end of the branch
            bcf_drop_large '_d109          -- the drop of x.0
            bcf_run
            · -- Ok of `_r110`
              -- if _c113, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
              refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
              apply frag_wpStmt_switchSymbolic ?hdom_c113 ?htrue_c113 ?hfalse_c113 ?hacc_c113 ?hexpT_c113 ?hT_c113 ?hexpF_c113
                ?hF_c113
              case hdom_c113 => bcf_solve
              case htrue_c113 => bcf_solve
              case hfalse_c113 => bcf_solve
              case hacc_c113 => bcf_solve
              case hexpT_c113 =>
                unfold BorrowCheck.BC.Env.Expand
                repeat (apply List.Forall₂.cons; focus bcf_solve)
                exact List.Forall₂.nil
              case hexpF_c113 =>
                unfold BorrowCheck.BC.Env.Expand
                repeat (apply List.Forall₂.cons; focus bcf_solve)
                exact List.Forall₂.nil
              case hT_c113 =>
                -- s1 true
                bcf_step                       -- end of the branch
                bcf_drop_large '_d116          -- the drop of x.1
                bcf_step                       -- match _r117
                · -- Ok of `_r117`
                  bcf_step                       -- end of the branch
                  bcf_drop_large '_x120          -- end of the storage of _9
                  bcf_drop_large '_x121          -- end of the storage of _8
                  bcf_run
                · -- panic of `_r117`
                  bcf_drop_large '_x118          -- end of the storage of _9
                  bcf_drop_large '_x119          -- end of the storage of _8
                  bcf_run
              case hF_c113 =>
                -- s1 false
                bcf_drop_large '_x114          -- end of the storage of _9
                bcf_drop_large '_x115          -- end of the storage of _8
                bcf_run
            · -- panic of `_r110`
              bcf_drop_large '_x111          -- end of the storage of _9
              bcf_drop_large '_x112          -- end of the storage of _8
              bcf_run
          case hF_c99 =>
            -- s0 false
            bcf_run
            -- if _c100, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
            apply frag_wpStmt_switchSymbolic ?hdom_c100 ?htrue_c100 ?hfalse_c100 ?hacc_c100 ?hexpT_c100 ?hT_c100 ?hexpF_c100
              ?hF_c100
            case hdom_c100 => bcf_solve
            case htrue_c100 => bcf_solve
            case hfalse_c100 => bcf_solve
            case hacc_c100 => bcf_solve
            case hexpT_c100 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hexpF_c100 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hT_c100 =>
              -- s1 true
              bcf_step                       -- end of the branch
              bcf_drop_large '_d103          -- the drop of x.1
              bcf_step                       -- match _r104
              · -- Ok of `_r104`
                bcf_step                       -- end of the branch
                bcf_drop_large '_x107          -- end of the storage of _9
                bcf_drop_large '_x108          -- end of the storage of _8
                bcf_run
              · -- panic of `_r104`
                bcf_drop_large '_x105          -- end of the storage of _9
                bcf_drop_large '_x106          -- end of the storage of _8
                bcf_run
            case hF_c100 =>
              -- s1 false
              bcf_drop_large '_x101          -- end of the storage of _9
              bcf_drop_large '_x102          -- end of the storage of _8
              bcf_run
      · -- panic of `_r73`
        bcf_run
        -- if _c74, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
        refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
        apply frag_wpStmt_switchSymbolic ?hdom_c74 ?htrue_c74 ?hfalse_c74 ?hacc_c74 ?hexpT_c74 ?hT_c74 ?hexpF_c74
          ?hF_c74
        case hdom_c74 => bcf_solve
        case htrue_c74 => bcf_solve
        case hfalse_c74 => bcf_solve
        case hacc_c74 => bcf_solve
        case hexpT_c74 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bcf_solve)
          exact List.Forall₂.nil
        case hexpF_c74 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bcf_solve)
          exact List.Forall₂.nil
        case hT_c74 =>
          -- s0 true
          bcf_step                       -- end of the branch
          bcf_drop_large '_d84           -- the drop of x.0
          bcf_run
          · -- Ok of `_r85`
            -- if _c88, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
            apply frag_wpStmt_switchSymbolic ?hdom_c88 ?htrue_c88 ?hfalse_c88 ?hacc_c88 ?hexpT_c88 ?hT_c88 ?hexpF_c88
              ?hF_c88
            case hdom_c88 => bcf_solve
            case htrue_c88 => bcf_solve
            case hfalse_c88 => bcf_solve
            case hacc_c88 => bcf_solve
            case hexpT_c88 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hexpF_c88 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hT_c88 =>
              -- s1 true
              bcf_step                       -- end of the branch
              bcf_drop_large '_d91           -- the drop of x.1
              bcf_step                       -- match _r92
              · -- Ok of `_r92`
                bcf_step                       -- end of the branch
                bcf_drop_large '_x95           -- end of the storage of _9
                bcf_drop_large '_x96           -- end of the storage of _8
                bcf_run
              · -- panic of `_r92`
                bcf_drop_large '_x93           -- end of the storage of _9
                bcf_drop_large '_x94           -- end of the storage of _8
                bcf_run
            case hF_c88 =>
              -- s1 false
              bcf_drop_large '_x89           -- end of the storage of _9
              bcf_drop_large '_x90           -- end of the storage of _8
              bcf_run
          · -- panic of `_r85`
            bcf_drop_large '_x86           -- end of the storage of _9
            bcf_drop_large '_x87           -- end of the storage of _8
            bcf_run
        case hF_c74 =>
          -- s0 false
          bcf_run
          -- if _c75, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
          apply frag_wpStmt_switchSymbolic ?hdom_c75 ?htrue_c75 ?hfalse_c75 ?hacc_c75 ?hexpT_c75 ?hT_c75 ?hexpF_c75
            ?hF_c75
          case hdom_c75 => bcf_solve
          case htrue_c75 => bcf_solve
          case hfalse_c75 => bcf_solve
          case hacc_c75 => bcf_solve
          case hexpT_c75 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hexpF_c75 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hT_c75 =>
            -- s1 true
            bcf_step                       -- end of the branch
            bcf_drop_large '_d78           -- the drop of x.1
            bcf_step                       -- match _r79
            · -- Ok of `_r79`
              bcf_step                       -- end of the branch
              bcf_drop_large '_x82           -- end of the storage of _9
              bcf_drop_large '_x83           -- end of the storage of _8
              bcf_run
            · -- panic of `_r79`
              bcf_drop_large '_x80           -- end of the storage of _9
              bcf_drop_large '_x81           -- end of the storage of _8
              bcf_run
          case hF_c75 =>
            -- s1 false
            bcf_drop_large '_x76           -- end of the storage of _9
            bcf_drop_large '_x77           -- end of the storage of _8
            bcf_run
    · -- panic of `_r39`
      bcf_drop_large '_d40           -- the drop of _y_4.0
      bcf_run
      · -- Ok of `_r41`
        bcf_drop_large '_d44           -- the drop of _y_4.1
        bcf_run
        · -- Ok of `_r45`
          -- if _c48, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
          apply frag_wpStmt_switchSymbolic ?hdom_c48 ?htrue_c48 ?hfalse_c48 ?hacc_c48 ?hexpT_c48 ?hT_c48 ?hexpF_c48
            ?hF_c48
          case hdom_c48 => bcf_solve
          case htrue_c48 => bcf_solve
          case hfalse_c48 => bcf_solve
          case hacc_c48 => bcf_solve
          case hexpT_c48 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hexpF_c48 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hT_c48 =>
            -- s0 true
            bcf_step                       -- end of the branch
            bcf_drop_large '_d58           -- the drop of x.0
            bcf_run
            · -- Ok of `_r59`
              -- if _c62, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
              refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
              apply frag_wpStmt_switchSymbolic ?hdom_c62 ?htrue_c62 ?hfalse_c62 ?hacc_c62 ?hexpT_c62 ?hT_c62 ?hexpF_c62
                ?hF_c62
              case hdom_c62 => bcf_solve
              case htrue_c62 => bcf_solve
              case hfalse_c62 => bcf_solve
              case hacc_c62 => bcf_solve
              case hexpT_c62 =>
                unfold BorrowCheck.BC.Env.Expand
                repeat (apply List.Forall₂.cons; focus bcf_solve)
                exact List.Forall₂.nil
              case hexpF_c62 =>
                unfold BorrowCheck.BC.Env.Expand
                repeat (apply List.Forall₂.cons; focus bcf_solve)
                exact List.Forall₂.nil
              case hT_c62 =>
                -- s1 true
                bcf_step                       -- end of the branch
                bcf_drop_large '_d65           -- the drop of x.1
                bcf_step                       -- match _r66
                · -- Ok of `_r66`
                  bcf_step                       -- end of the branch
                  bcf_drop_large '_x69           -- end of the storage of _9
                  bcf_drop_large '_x70           -- end of the storage of _8
                  bcf_run
                · -- panic of `_r66`
                  bcf_drop_large '_x67           -- end of the storage of _9
                  bcf_drop_large '_x68           -- end of the storage of _8
                  bcf_run
              case hF_c62 =>
                -- s1 false
                bcf_drop_large '_x63           -- end of the storage of _9
                bcf_drop_large '_x64           -- end of the storage of _8
                bcf_run
            · -- panic of `_r59`
              bcf_drop_large '_x60           -- end of the storage of _9
              bcf_drop_large '_x61           -- end of the storage of _8
              bcf_run
          case hF_c48 =>
            -- s0 false
            bcf_run
            -- if _c49, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
            apply frag_wpStmt_switchSymbolic ?hdom_c49 ?htrue_c49 ?hfalse_c49 ?hacc_c49 ?hexpT_c49 ?hT_c49 ?hexpF_c49
              ?hF_c49
            case hdom_c49 => bcf_solve
            case htrue_c49 => bcf_solve
            case hfalse_c49 => bcf_solve
            case hacc_c49 => bcf_solve
            case hexpT_c49 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hexpF_c49 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hT_c49 =>
              -- s1 true
              bcf_step                       -- end of the branch
              bcf_drop_large '_d52           -- the drop of x.1
              bcf_step                       -- match _r53
              · -- Ok of `_r53`
                bcf_step                       -- end of the branch
                bcf_drop_large '_x56           -- end of the storage of _9
                bcf_drop_large '_x57           -- end of the storage of _8
                bcf_run
              · -- panic of `_r53`
                bcf_drop_large '_x54           -- end of the storage of _9
                bcf_drop_large '_x55           -- end of the storage of _8
                bcf_run
            case hF_c49 =>
              -- s1 false
              bcf_drop_large '_x50           -- end of the storage of _9
              bcf_drop_large '_x51           -- end of the storage of _8
              bcf_run
        · -- panic of `_r45`
          bcf_drop_large '_x46           -- end of the storage of _9
          bcf_drop_large '_x47           -- end of the storage of _8
          bcf_run
      · -- panic of `_r41`
        bcf_drop_large '_x42           -- end of the storage of _9
        bcf_drop_large '_x43           -- end of the storage of _8
        bcf_run
  · -- panic of `_r6`
    bcf_drop_large '_d7            -- the drop of _y_4.0
    bcf_run
    · -- Ok of `_r8`
      bcf_drop_large '_d11           -- the drop of _y_4.1
      bcf_run
      · -- Ok of `_r12`
        -- if _c15, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
        refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
        apply frag_wpStmt_switchSymbolic ?hdom_c15 ?htrue_c15 ?hfalse_c15 ?hacc_c15 ?hexpT_c15 ?hT_c15 ?hexpF_c15
          ?hF_c15
        case hdom_c15 => bcf_solve
        case htrue_c15 => bcf_solve
        case hfalse_c15 => bcf_solve
        case hacc_c15 => bcf_solve
        case hexpT_c15 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bcf_solve)
          exact List.Forall₂.nil
        case hexpF_c15 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bcf_solve)
          exact List.Forall₂.nil
        case hT_c15 =>
          -- s0 true
          bcf_step                       -- end of the branch
          bcf_drop_large '_d25           -- the drop of x.0
          bcf_run
          · -- Ok of `_r26`
            -- if _c29, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
            apply frag_wpStmt_switchSymbolic ?hdom_c29 ?htrue_c29 ?hfalse_c29 ?hacc_c29 ?hexpT_c29 ?hT_c29 ?hexpF_c29
              ?hF_c29
            case hdom_c29 => bcf_solve
            case htrue_c29 => bcf_solve
            case hfalse_c29 => bcf_solve
            case hacc_c29 => bcf_solve
            case hexpT_c29 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hexpF_c29 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bcf_solve)
              exact List.Forall₂.nil
            case hT_c29 =>
              -- s1 true
              bcf_step                       -- end of the branch
              bcf_drop_large '_d32           -- the drop of x.1
              bcf_step                       -- match _r33
              · -- Ok of `_r33`
                bcf_step                       -- end of the branch
                bcf_drop_large '_x36           -- end of the storage of _9
                bcf_drop_large '_x37           -- end of the storage of _8
                bcf_run
              · -- panic of `_r33`
                bcf_drop_large '_x34           -- end of the storage of _9
                bcf_drop_large '_x35           -- end of the storage of _8
                bcf_run
            case hF_c29 =>
              -- s1 false
              bcf_drop_large '_x30           -- end of the storage of _9
              bcf_drop_large '_x31           -- end of the storage of _8
              bcf_run
          · -- panic of `_r26`
            bcf_drop_large '_x27           -- end of the storage of _9
            bcf_drop_large '_x28           -- end of the storage of _8
            bcf_run
        case hF_c15 =>
          -- s0 false
          bcf_run
          -- if _c16, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
          apply frag_wpStmt_switchSymbolic ?hdom_c16 ?htrue_c16 ?hfalse_c16 ?hacc_c16 ?hexpT_c16 ?hT_c16 ?hexpF_c16
            ?hF_c16
          case hdom_c16 => bcf_solve
          case htrue_c16 => bcf_solve
          case hfalse_c16 => bcf_solve
          case hacc_c16 => bcf_solve
          case hexpT_c16 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hexpF_c16 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bcf_solve)
            exact List.Forall₂.nil
          case hT_c16 =>
            -- s1 true
            bcf_step                       -- end of the branch
            bcf_drop_large '_d19           -- the drop of x.1
            bcf_step                       -- match _r20
            · -- Ok of `_r20`
              bcf_step                       -- end of the branch
              bcf_drop_large '_x23           -- end of the storage of _9
              bcf_drop_large '_x24           -- end of the storage of _8
              bcf_run
            · -- panic of `_r20`
              bcf_drop_large '_x21           -- end of the storage of _9
              bcf_drop_large '_x22           -- end of the storage of _8
              bcf_run
          case hF_c16 =>
            -- s1 false
            bcf_drop_large '_x17           -- end of the storage of _9
            bcf_drop_large '_x18           -- end of the storage of _8
            bcf_run
      · -- panic of `_r12`
        bcf_drop_large '_x13           -- end of the storage of _9
        bcf_drop_large '_x14           -- end of the storage of _8
        bcf_run
    · -- panic of `_r8`
      bcf_drop_large '_x9            -- end of the storage of _9
      bcf_drop_large '_x10           -- end of the storage of _8
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_copy_after_field_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_field_assign_after_fu_move.WellFormed (decls ext), Fn.copy_after_field_assign_after_fu_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  · -- Ok of `drop(*x.b)`
    -- the drop of _y_3.1 ('_d15), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
    · -- Ok of the drop of _y_3.1
      -- the drop of x.1 ('_d24), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- panic of the drop of _y_3.1: _c17 = copy _7; if _c17
      bcf_run
      · -- drop flag set
        -- the drop of x.1 ('_d19), promising ⊥(Box<isize>)
        bcf_drop_glue
        bcf_run
      · -- drop flag unset: return
        bcf_run
  · -- panic of `drop(*x.b)`
    -- the drop of _y_3.1 ('_d4), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
    · -- drop flag `_7` set
      -- the drop of x.1 ('_d9), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- drop flag unset: return
      bcf_run
    · -- panic of the drop of _y_3.1: abort
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_after_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_move.WellFormed (decls ext), Fn.borrow_after_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  · -- Ok of `drop(x.b)`: p = &x.0 ('_1)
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
  · -- panic of `drop(x.b)`: return
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_fu_copy_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.fu_copy_after_fu_move.WellFormed (decls ext), Fn.fu_copy_after_fu_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- the drop of _z_4.1 ('_d3), promising ⊥(Box<isize>)
  bcf_drop_glue
  bcf_run
  · -- Ok of the drop of _z_4.1
    -- the drop of _y_3.1 ('_d8), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
  · -- panic of the drop of _z_4.1
    -- the drop of _y_3.1 ('_d5), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run

set_option maxHeartbeats 40000000 in
theorem frag_borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
