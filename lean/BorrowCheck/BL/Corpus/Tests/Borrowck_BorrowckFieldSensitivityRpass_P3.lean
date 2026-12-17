import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Tests.Borrowck_BorrowckFieldSensitivityRpass_Lem

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass


open BorrowCheck.BC.Tactics.Frag
open BorrowCheck.BC.Tactics (killSetB killSet_eq_killSetB)

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_fu_move_after_move' (ext : Externals) :
    ∀ hwf : Fn.fu_move_after_move.WellFormed (decls ext), Fn.fu_move_after_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _10 = false
  bcf_step                       -- _2 = Box::new(1isize)
  bcf_step                       -- _3 = Box::new(2isize)
  bcf_step                       -- _10 = true
  bcf_step                       -- x = B(move _2, move _3)
  bcf_storage_dead               -- _3
  bcf_storage_dead               -- _2
  bcf_step                       -- _5 = move x.0
  bcf_step                       -- drop(move _5)
  bcf_step                       -- match _r3
  · -- Ok of `drop(x.a)`
    bcf_step                       -- _4 = move _r3.0
    bcf_step                       -- end of the branch
    bcf_storage_dead               -- _5
    bcf_storage_dead               -- _4
    bcf_step                       -- _7 = Box::new(3isize)
    -- the drop flag: _10 = false, with the singleton type `false` (Op-Literal-Value)
    refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
    apply wpStmt_assign (BorrowCheck.BC.EvalRvF.op rfl
      (BorrowCheck.BC.EvalOpF.literalValue rfl rfl))
    · bcf_solve
    · bcf_solve
    · bcf_solve
    · bcf_solve
    rw [SeqPost.unit]
    -- _10 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
    apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.freshSymbolic (s := ⟨0⟩)
      (p := ⟨"_10", []⟩) ?hfresh ?hacc ?hwrite rfl)
    case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
    case hacc => bcf_solve
    case hwrite => bcf_solve
    bcf_step                       -- z = B(move _7, move x.1)
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.addIfThenElseFalse
      (p := ⟨"_10", []⟩) (p' := ⟨"x", [.consField "B" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
      ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
    case hflag => bcf_solve
    case hacc => bcf_solve
    case hcompat => bcf_solve
    case hvalid => bcf_solve
    case hwf => bcf_solve
    case hwrite => bcf_solve
    -- _10 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_10" then
      ("_10", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bcf_solve
    · bcf_solve
    bcf_run
    · -- Ok of `drop(z.b)`
      -- the drop of z.0 ('_d25), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
      -- if _c27, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
        -- the drop of x.1 ('_d29), promising ⊥(Box<isize>)
        bcf_drop_glue
        bcf_run
      case hF =>
        -- s0 false: return
        bcf_run
    · -- panic of `drop(z.b)`
      -- the drop of z.0 ('_d14), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
      · -- Ok of the drop of z.0
        -- if _c17, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
          -- the drop of x.1 ('_d19), promising ⊥(Box<isize>)
          bcf_drop_glue
          bcf_run
        case hF =>
          -- s0 false: return
          bcf_run
      · -- panic of the drop of z.0: abort
        bcf_run
  · -- panic of `drop(x.a)`: _c4 = copy _10; if _c4
    bcf_run
    · -- drop flag set
      -- the drop of x.1 ('_d6), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- drop flag unset: return
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_after_field_assign_after_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_field_assign_after_move.WellFormed (decls ext), Fn.borrow_after_field_assign_after_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _9 = false
  bcf_step                       -- _2 = Box::new(2isize)
  bcf_step                       -- _9 = true
  bcf_step                       -- x = A(1isize, move _2)
  bcf_storage_dead               -- _2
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
  bcf_step                       -- _4 = move x.1
  bcf_step                       -- drop(move _4)
  bcf_step                       -- match _r2
  · -- Ok of `drop(x.b)`
    -- _9 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_9" then
      ("_9", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bcf_solve
    · bcf_solve
    bcf_run
    -- p = &x.1 ('_1)
    bcf_fresh '_1
    bcf_step with '_1 '_1
    bcf_run
    · -- Ok of `drop(**p)`
      -- '_1 ends
      bcf_end '_1
      bcf_clean
      -- the drop of x.1 ('_d22), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- panic of `drop(**p)`
      bcf_run
      · -- drop flag set
        -- '_1 ends
        bcf_end '_1
        bcf_clean
        -- the drop of x.1 ('_d15), promising ⊥(Box<isize>)
        bcf_drop_glue
        bcf_run
      · -- drop flag unset
        -- '_1 ends
        bcf_end '_1
        bcf_clean
        -- return
        bcf_run
  · -- panic of `drop(x.b)`
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.addIfThenElseFalse
      (p := ⟨"_9", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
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
    bcf_run
    -- if _c3, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
      -- the drop of x.1 ('_d5), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    case hF =>
      -- s0 false: return
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_after_assign_after_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_assign_after_move.WellFormed (decls ext), Fn.borrow_after_assign_after_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _10 = false
  bcf_step                       -- _2 = Box::new(2isize)
  bcf_step                       -- _10 = true
  bcf_step                       -- x = A(1isize, move _2)
  bcf_storage_dead               -- _2
  -- the drop flag: _10 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRvF.op rfl
    (BorrowCheck.BC.EvalOpF.literalValue rfl rfl))
  · bcf_solve
  · bcf_solve
  · bcf_solve
  · bcf_solve
  rw [SeqPost.unit]
  -- _10 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.freshSymbolic (s := ⟨0⟩)
    (p := ⟨"_10", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bcf_solve
  case hwrite => bcf_solve
  bcf_step                       -- _4 = move x.1
  -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.addIfThenElseFalse
    (p := ⟨"_10", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bcf_solve
  case hacc => bcf_solve
  case hcompat => bcf_solve
  case hvalid => bcf_solve
  case hwf => bcf_solve
  case hwrite => bcf_solve
  -- _10 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
  refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_10" then
    ("_10", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
  · bcf_solve
  · bcf_solve
  bcf_step                       -- drop(move _4)
  bcf_step                       -- match _r2
  · -- Ok of `drop(x.b)`
    -- x = move _5 overwrites the partially moved x, folded first
    bcf_reorg { x : ⊥(A) }
    bcf_run
    -- p = &x.1 ('_1)
    bcf_fresh '_1
    bcf_step with '_1 '_1
    bcf_run
    · -- Ok of `drop(**p)`
      -- '_1 ends
      bcf_end '_1
      bcf_clean
      -- the drop of x.1 ('_d23), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- panic of `drop(**p)`
      bcf_run
      · -- drop flag set
        -- '_1 ends
        bcf_end '_1
        bcf_clean
        -- the drop of x.1 ('_d16), promising ⊥(Box<isize>)
        bcf_drop_glue
        bcf_run
      · -- drop flag unset
        -- '_1 ends
        bcf_end '_1
        bcf_clean
        -- return
        bcf_run
  · -- panic of `drop(x.b)`
    bcf_run
    -- if _c3, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
      -- the drop of x.1 ('_d5), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    case hF =>
      -- s0 false: return
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_copy_after_field_assign_after_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_field_assign_after_move.WellFormed (decls ext), Fn.copy_after_field_assign_after_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _8 = false
  bcf_step                       -- _2 = Box::new(2isize)
  bcf_step                       -- _8 = true
  bcf_step                       -- x = A(1isize, move _2)
  bcf_storage_dead               -- _2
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
  bcf_step                       -- _4 = move x.1
  bcf_step                       -- drop(move _4)
  bcf_step                       -- match _r2
  · -- Ok of `drop(x.b)`
    -- _8 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_8" then
      ("_8", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bcf_solve
    · bcf_solve
    bcf_run
    · -- Ok of `drop(*x.b)`
      -- the drop of x.1 ('_d21), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- panic of `drop(*x.b)`: _c13 = copy _8; if _c13
      bcf_run
      · -- drop flag set
        -- the drop of x.1 ('_d15), promising ⊥(Box<isize>)
        bcf_drop_glue
        bcf_run
      · -- drop flag unset: return
        bcf_run
  · -- panic of `drop(x.b)`
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.addIfThenElseFalse
      (p := ⟨"_8", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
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
    -- if _c3, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
      -- the drop of x.1 ('_d5), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    case hF =>
      -- s0 false: return
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_fu_move_after_copy' (ext : Externals) :
    ∀ hwf : Fn.fu_move_after_copy.WellFormed (decls ext), Fn.fu_move_after_copy.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _6 = false
  bcf_step                       -- _2 = Box::new(2isize)
  bcf_step                       -- _6 = true
  bcf_step                       -- x = A(1isize, move _2)
  bcf_storage_dead               -- _2
  bcf_step                       -- _4 = copy x.0
  bcf_step                       -- drop(move _4)
  bcf_step                       -- match _r2
  · -- Ok of `drop(x.a)`
    bcf_step                     -- _3 = move _r2.0
    bcf_step                     -- end of the branch
    bcf_storage_dead             -- _4
    bcf_storage_dead             -- _3
    -- the drop flag: _6 = false, with the singleton type `false` (Op-Literal-Value)
    refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
    apply wpStmt_assign (BorrowCheck.BC.EvalRvF.op rfl
      (BorrowCheck.BC.EvalOpF.literalValue rfl rfl))
    · bcf_solve
    · bcf_solve
    · bcf_solve
    · bcf_solve
    rw [SeqPost.unit]
    -- _6 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
    apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.freshSymbolic (s := ⟨0⟩)
      (p := ⟨"_6", []⟩) ?hfresh ?hacc ?hwrite rfl)
    case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
    case hacc => bcf_solve
    case hwrite => bcf_solve
    bcf_step                       -- _y_5 = A(3isize, move x.1)
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.addIfThenElseFalse
      (p := ⟨"_6", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
      ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
    case hflag => bcf_solve
    case hacc => bcf_solve
    case hcompat => bcf_solve
    case hvalid => bcf_solve
    case hwf => bcf_solve
    case hwrite => bcf_solve
    -- _6 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_6" then
      ("_6", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bcf_solve
    · bcf_solve
    bcf_run
    -- the drop of _y_5.1 ('_d11), promising ⊥(Box<isize>)
    bcf_drop_glue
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
  · -- panic of `drop(x.a)`: _c3 = copy _6; if _c3
    bcf_run
    · -- drop flag set
      -- the drop of x.1 ('_d5), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- drop flag unset: return
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_move_after_copy' (ext : Externals) :
    ∀ hwf : Fn.move_after_copy.WellFormed (decls ext), Fn.move_after_copy.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_step                       -- _0 = ()
  bcf_step                       -- _7 = false
  bcf_step                       -- _2 = Box::new(2isize)
  bcf_step                       -- _7 = true
  bcf_step                       -- x = A(1isize, move _2)
  bcf_storage_dead               -- _2
  bcf_step                       -- _4 = copy x.0
  bcf_step                       -- drop(move _4)
  bcf_step                       -- match _r2
  · -- Ok of `drop(x.a)`
    bcf_step                     -- _3 = move _r2.0
    bcf_step                     -- end of the branch
    bcf_storage_dead             -- _4
    bcf_storage_dead             -- _3
    -- the drop flag: _7 = false, with the singleton type `false` (Op-Literal-Value)
    refine wpBlock_cons BorrowCheck.BC.ReorgF.refl ?_
    apply wpStmt_assign (BorrowCheck.BC.EvalRvF.op rfl
      (BorrowCheck.BC.EvalOpF.literalValue rfl rfl))
    · bcf_solve
    · bcf_solve
    · bcf_solve
    · bcf_solve
    rw [SeqPost.unit]
    -- _7 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
    apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.freshSymbolic (s := ⟨0⟩)
      (p := ⟨"_7", []⟩) ?hfresh ?hacc ?hwrite rfl)
    case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
    case hacc => bcf_solve
    case hwrite => bcf_solve
    bcf_step                       -- _6 = move x.1
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.Tactics.Frag.DirectReorg.addIfThenElseFalse
      (p := ⟨"_7", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
      ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
    case hflag => bcf_solve
    case hacc => bcf_solve
    case hcompat => bcf_solve
    case hvalid => bcf_solve
    case hwf => bcf_solve
    case hwrite => bcf_solve
    -- _7 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine frag_wpBlock_subtypeMap (fun q => if Prod.fst q = "_7" then
      ("_7", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bcf_solve
    · bcf_solve
    bcf_run
    -- if _c12, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
      -- the drop of x.1 ('_d14), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    case hF =>
      -- s0 false: return
      bcf_run
  · -- panic of `drop(x.a)`: _c3 = copy _7; if _c3
    bcf_run
    · -- drop flag set
      -- the drop of x.1 ('_d5), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- drop flag unset: return
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_after_assign_after_uninit' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_assign_after_uninit.WellFormed (decls ext), Fn.borrow_after_assign_after_uninit.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- p = &x.0 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  bcf_run
  · -- Ok of `drop(*p)`
    -- '_1 ends
    bcf_end '_1
    bcf_clean
    -- the drop of x.1 ('_d13), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
  · -- panic of `drop(*p)`: _c4 = copy _7; if _c4
    bcf_run
    · -- drop flag set
      -- '_1 ends
      bcf_end '_1
      bcf_clean
      -- the drop of x.1 ('_d6), promising ⊥(Box<isize>)
      bcf_drop_glue
      bcf_run
    · -- drop flag unset
      -- '_1 ends
      bcf_end '_1
      bcf_clean
      -- return
      bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_borrow_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_fu_move.WellFormed (decls ext), Fn.borrow_after_fu_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  -- p = &x.0 ('_1)
  bcf_fresh '_1
  bcf_step with '_1 '_1
  bcf_run
  · -- Ok of `drop(*p)`, after the end of the storage of p: '_1 ends
    bcf_end '_1
    bcf_clean
    -- the drop of _y_3.1 ('_d8), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
  · -- panic of `drop(*p)`: '_1 ends
    bcf_end '_1
    bcf_clean
    -- the drop of _y_3.1 ('_d3), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_copy_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_fu_move.WellFormed (decls ext), Fn.copy_after_fu_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run
  · -- Ok of `drop(x.a)`
    -- the drop of y.1 ('_d7), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run
  · -- panic of `drop(x.a)`
    -- the drop of y.1 ('_d3), promising ⊥(Box<isize>)
    bcf_drop_glue
    bcf_run

set_option maxHeartbeats 4000000 in
theorem frag_borrowChecks_copy_after_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_move.WellFormed (decls ext), Fn.copy_after_move.BorrowChecksF (decls ext) hwf := by
  bcf_function
  bcf_run

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
