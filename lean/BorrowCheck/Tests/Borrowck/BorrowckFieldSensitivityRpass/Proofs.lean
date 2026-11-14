import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

/-- Reorg-EndLifetimes (as `bc_end`), with the environment judgement left as a
    `List.Forall₂` goal, to be proved binding by binding. `bc_solve` proves a
    `List.Forall₂` element by element only when the target list is known; for
    the unknown result of `bc_end` (and of `Env.Expand`) it falls back to its
    generic search, which spends one level of its depth (64) per binding: not
    enough for the 103, 137 and 99 bindings of `move_after_fu_move`,
    `fu_move_after_fu_move` and `main` (see `bc_drop_large`). -/
theorem wpBlock_endLifetimes {D : BorrowCheck.BC.DeclCtx} {Δ : BorrowCheck.BC.TyVarCtx}
    {Γ : BorrowCheck.BC.LftCtx} {Ω : BorrowCheck.BC.Env} {b : BorrowCheck.BC.Block}
    {Q : BorrowCheck.BC.Outcome → Prop} {Alpha : Finset BorrowCheck.BC.Lifetime}
    {bs : List (String × BorrowCheck.BC.Ty)}
    (hctx : BorrowCheck.BC.NoOutliveFrozen Γ Alpha)
    (hendable : BorrowCheck.BC.Env.Endable D Δ (killSetB Γ Alpha) Ω)
    (hend : List.Forall₂ (fun p p' => Prod.fst p = Prod.fst p' ∧
      BorrowCheck.BC.Ty.EndLifetimes D (killSetB Γ Alpha) (Prod.snd p) (Prod.snd p'))
      Ω.bindings bs)
    (h : WPBlock D Δ (killSetB Γ Alpha) { bindings := bs } b Q) : WPBlock D Δ Γ Ω b Q := by
  rw [← killSet_eq_killSetB] at hendable hend h
  exact wpBlock_directReorg (BorrowCheck.BC.DirectReorg.endLifetimes hctx hendable hend rfl) h

/-- Reorg-Subtype to `⟨Ω.bindings.map f⟩`, with the environment subtyping
    stated binding by binding (used to weaken the type of a drop flag, which the
    hints of `bc_reorg` cannot express). -/
theorem wpBlock_subtypeMap (f : String × BorrowCheck.BC.Ty → String × BorrowCheck.BC.Ty)
    {D : BorrowCheck.BC.DeclCtx} {Δ : BorrowCheck.BC.TyVarCtx}
    {Γ : BorrowCheck.BC.LftCtx} {Ω : BorrowCheck.BC.Env} {b : BorrowCheck.BC.Block}
    {Q : BorrowCheck.BC.Outcome → Prop}
    (hsub : ∀ p ∈ Ω.bindings, Prod.fst p = Prod.fst (f p) ∧
      BorrowCheck.BC.Subtype D Δ Γ ∅ (Prod.snd p) (Prod.snd (f p)))
    (hvalid : BorrowCheck.BC.Env.ValidLifetimes Γ { bindings := Ω.bindings.map f })
    (h : WPBlock D Δ Γ { bindings := Ω.bindings.map f } b Q) : WPBlock D Δ Γ Ω b Q := by
  refine wpBlock_directReorg (BorrowCheck.BC.DirectReorg.subtype rfl ?_ hvalid) h
  rw [BorrowCheck.BC.Env.Subtype.iff_forall₂, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr hsub

/-- Eval-Switch-Symbolic, as a weakest precondition: an `if` on a symbolic
    boolean `s` evaluates each branch in the environment specialized to the
    value of `s` (`Env.Expand`). -/
theorem wpStmt_switchSymbolic {D : BorrowCheck.BC.DeclCtx} {Δ : BorrowCheck.BC.TyVarCtx}
    {Γ : BorrowCheck.BC.LftCtx} {Ω Ω_true Ω_false : BorrowCheck.BC.Env}
    {p : BorrowCheck.BC.Place} {π : BorrowCheck.BC.Path} {s : BorrowCheck.BC.SymbolicId}
    {branches : BorrowCheck.BC.PartialMap BorrowCheck.BC.Literal.Val BorrowCheck.BC.Block}
    {b_true b_false : BorrowCheck.BC.Block} {Q : BorrowCheck.BC.Outcome → Prop}
    (hdom : branches.dom = {.bool true, .bool false})
    (htrue : branches[BorrowCheck.BC.Literal.Val.bool true]? = some b_true)
    (hfalse : branches[BorrowCheck.BC.Literal.Val.bool false]? = some b_false)
    (hacc : BorrowCheck.BC.Env.PlaceProj Γ Ω p .immut (.symbolic s .bool) π)
    (hexpT : BorrowCheck.BC.Env.Expand s true Ω Ω_true)
    (hT : WPBlock D Δ Γ Ω_true b_true Q)
    (hexpF : BorrowCheck.BC.Env.Expand s false Ω Ω_false)
    (hF : WPBlock D Δ Γ Ω_false b_false Q) :
    WPStmt D Δ Γ Ω (.switch p branches none) Q := by
  obtain ⟨OT, hevT, hqT⟩ := hT
  obtain ⟨OF, hevF, hqF⟩ := hF
  refine ⟨OT ∪ OF, BorrowCheck.BC.EvalStmt.switchSymbolic rfl hdom htrue hfalse hacc hexpT hevT
    hexpF hevF subset_rfl, ?_⟩
  rintro o (ho | ho)
  · exact hqT o ho
  · exact hqF o ho

/-- `bc_drop_large 'α`: the borrow `_k = &mut p` promising `⊥(τ)`, the call
    (`drop_glue` or `storage_dead`), the end of `α` and `bc_clean`; the end of
    the storage of a local by `bc_storage_dead`, and a drop by `bc_drop_glue`,
    when their derived rules apply. -/
macro "bc_drop_large " α:BorrowCheck.BC.Syntax.lftP : tactic => do
  let x : Lean.Ident := ⟨α.raw[1]⟩
  `(tactic| first
    | bc_storage_dead
    | bc_drop_glue
    | (bc_fresh '$x
       bc_drop '$x
       bc_step
       bc_end '$x
       bc_clean))

/-
  Drop flags. rustc's drop elaboration guards the drop of a maybe-moved field by a
  drop flag (`_7`, `_8`, … : `bool`) in a cleanup block shared by several
  unwinding paths; the extraction duplicates that block on each path, as
  `_c = copy _flag; if _c { } else { …; return; }` followed by the drop
  `_d = &mut x.1; _r = drop_glue::<'_d, Box<isize>>(move _d)`. On a path where the
  field was moved out, the flag is false and the drop unreachable, but `drop_glue`
  needs an initialized field: these paths are checked with BC's symbolic booleans
  (not supported by the tactics yet, hence the explicit steps):
  - the flag is set to `false` with the singleton type `false` (Op-Literal-Value),
    then made a fresh symbolic boolean `s` (Reorg-FreshSymbolic);
  - after the move, the field gets the conditional type `if s then Box<isize> else
    ⊥(Box<isize>)` (Reorg-AddIfThenElse-False), and the flag forgets its value
    (`s : false ≤ s : bool`, Subtype-SymbolicSubtype);
  - the copies `_c` of the flag are `s : bool`, and `if _c` evaluates each branch
    with the types specialized to the value of `s` (Eval-Switch-Symbolic): the
    field is initialized again in the branch that drops it.
-/

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_copy' (ext : Externals) :
    ∀ hwf : Fn.move_after_copy.WellFormed (decls ext), Fn.move_after_copy.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _7 = false
  bc_step                       -- _2 = Box::new(2isize)
  bc_step                       -- _7 = true
  bc_step                       -- x = A(1isize, move _2)
  bc_storage_dead               -- _2
  bc_step                       -- _4 = copy x.0
  bc_step                       -- drop(move _4)
  bc_step                       -- match _r2
  · -- Ok of `drop(x.a)`
    bc_step                     -- _3 = move _r2.0
    bc_step                     -- end of the branch
    bc_storage_dead             -- _4
    bc_storage_dead             -- _3
    -- the drop flag: _7 = false, with the singleton type `false` (Op-Literal-Value)
    refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
    apply wpStmt_assign (BorrowCheck.BC.EvalRv.op rfl
      (BorrowCheck.BC.EvalOp.literalValue rfl rfl))
    · bc_solve
    · bc_solve
    · bc_solve
    · bc_solve
    rw [SeqPost.unit]
    -- _7 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
    apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨0⟩)
      (p := ⟨"_7", []⟩) ?hfresh ?hacc ?hwrite rfl)
    case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
    case hacc => bc_solve
    case hwrite => bc_solve
    bc_step                       -- _6 = move x.1
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
      (p := ⟨"_7", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
      ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
    case hflag => bc_solve
    case hacc => bc_solve
    case hcompat => bc_solve
    case hvalid => bc_solve
    case hwf => bc_solve
    case hwrite => bc_solve
    -- _7 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_7" then
      ("_7", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bc_solve
    · bc_solve
    bc_run
    -- if _c12, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
      -- the drop of x.1 ('_d14), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    case hF =>
      -- s0 false: return
      bc_run
  · -- panic of `drop(x.a)`: _c3 = copy _7; if _c3
    bc_run
    · -- drop flag set
      -- the drop of x.1 ('_d5), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_fu_copy' (ext : Externals) :
    ∀ hwf : Fn.move_after_fu_copy.WellFormed (decls ext), Fn.move_after_fu_copy.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _7 = false
  bc_step                       -- _2 = Box::new(2isize)
  bc_step                       -- _7 = true
  bc_step                       -- x = A(1isize, move _2)
  bc_storage_dead               -- _2
  bc_step                       -- _4 = Box::new(3isize)
  bc_step                       -- _y_3 = A(copy x.0, move _4)
  bc_storage_dead               -- _4
  -- the drop flag: _7 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRv.op rfl
    (BorrowCheck.BC.EvalOp.literalValue rfl rfl))
  · bc_solve
  · bc_solve
  · bc_solve
  · bc_solve
  rw [SeqPost.unit]
  -- _7 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨0⟩)
    (p := ⟨"_7", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bc_solve
  case hwrite => bc_solve
  bc_step                       -- _6 = move x.1
  -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
    (p := ⟨"_7", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bc_solve
  case hacc => bc_solve
  case hcompat => bc_solve
  case hvalid => bc_solve
  case hwf => bc_solve
  case hwrite => bc_solve
  -- _7 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
  refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_7" then
    ("_7", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
  · bc_solve
  · bc_solve
  bc_run
  · -- Ok of `drop(x.b)`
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
  · -- panic of `drop(x.b)`
    -- the drop of _y_3.1 ('_d4), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_3.1
      -- if _c7, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
        -- the drop of x.1 ('_d9), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      case hF =>
        -- s0 false: return
        bc_run
    · -- panic of the drop of _y_3.1: abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_move_after_copy' (ext : Externals) :
    ∀ hwf : Fn.fu_move_after_copy.WellFormed (decls ext), Fn.fu_move_after_copy.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _6 = false
  bc_step                       -- _2 = Box::new(2isize)
  bc_step                       -- _6 = true
  bc_step                       -- x = A(1isize, move _2)
  bc_storage_dead               -- _2
  bc_step                       -- _4 = copy x.0
  bc_step                       -- drop(move _4)
  bc_step                       -- match _r2
  · -- Ok of `drop(x.a)`
    bc_step                     -- _3 = move _r2.0
    bc_step                     -- end of the branch
    bc_storage_dead             -- _4
    bc_storage_dead             -- _3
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
    bc_step                       -- _y_5 = A(3isize, move x.1)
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
    -- the drop of _y_5.1 ('_d11), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    -- if _c13, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
      -- the drop of x.1 ('_d15), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    case hF =>
      -- s0 false: return
      bc_run
  · -- panic of `drop(x.a)`: _c3 = copy _6; if _c3
    bc_run
    · -- drop flag set
      -- the drop of x.1 ('_d5), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run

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

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_move.WellFormed (decls ext), Fn.copy_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_fu_move.WellFormed (decls ext), Fn.copy_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(x.a)`
    -- the drop of y.1 ('_d7), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(x.a)`
    -- the drop of y.1 ('_d3), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_copy_after_move' (ext : Externals) :
    ∀ hwf : Fn.fu_copy_after_move.WellFormed (decls ext), Fn.fu_copy_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(x.b)`
    -- the drop of _y_5.1 ('_d6), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(x.b)`: return
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_copy_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.fu_copy_after_fu_move.WellFormed (decls ext), Fn.fu_copy_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- the drop of _z_4.1 ('_d3), promising ⊥(Box<isize>)
  bc_drop_glue
  bc_run
  · -- Ok of the drop of _z_4.1
    -- the drop of _y_3.1 ('_d8), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of the drop of _z_4.1
    -- the drop of _y_3.1 ('_d5), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_move.WellFormed (decls ext), Fn.borrow_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(x.b)`: p = &x.0 ('_1)
    bc_fresh '_1
    bc_step with '_1 '_1
    bc_run
    · -- Ok of `drop(*p)`, before the end of the storage of x: '_1 ends
      bc_end '_1
      bc_clean
      bc_run
    · -- panic of `drop(*p)`: '_1 ends
      bc_end '_1
      bc_clean
      bc_run
  · -- panic of `drop(x.b)`: return
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_fu_move.WellFormed (decls ext), Fn.borrow_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &x.0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  · -- Ok of `drop(*p)`, after the end of the storage of p: '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of _y_3.1 ('_d8), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(*p)`: '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of _y_3.1 ('_d3), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_borrow' (ext : Externals) :
    ∀ hwf : Fn.move_after_borrow.WellFormed (decls ext), Fn.move_after_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &x.0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  · -- Ok of `drop(*p)`, before the end of the storage of x: '_1 ends
    bc_end '_1
    bc_clean
    bc_run
  · -- panic of `drop(*p)`: '_1 ends
    bc_end '_1
    bc_clean
    bc_run
  · -- panic of `drop(x.b)`: '_1 ends
    bc_end '_1
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_fu_move_after_borrow' (ext : Externals) :
    ∀ hwf : Fn.fu_move_after_borrow.WellFormed (decls ext), Fn.fu_move_after_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &x.0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  · -- Ok of `drop(*p)`
    -- the drop of _y_4.1 ('_d7), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_4.1, before the end of the storage of x: '_1 ends
      bc_end '_1
      bc_clean
      bc_run
    · -- panic of the drop of _y_4.1: '_1 ends
      bc_end '_1
      bc_clean
      bc_run
  · -- panic of `drop(*p)`
    -- the drop of _y_4.1 ('_d3), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    -- '_1 ends
    bc_end '_1
    bc_clean
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_mut_borrow_after_mut_borrow' (ext : Externals) :
    ∀ hwf : Fn.mut_borrow_after_mut_borrow.WellFormed (decls ext), Fn.mut_borrow_after_mut_borrow.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &mut x.0 ('_1), q = &mut x.1 ('_3)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_fresh '_3
  bc_step with '_3 '_3
  bc_run
  · -- Ok of `drop(**q)`: '_1 and '_3 end
    bc_end '_1 '_3
    bc_clean
    -- the drop of x.1 ('_d14), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(**q)`: '_1 and '_3 end
    bc_end '_1 '_3
    bc_clean
    -- the drop of x.1 ('_d8), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(*p)`: '_1 and '_3 end
    bc_end '_1 '_3
    bc_clean
    -- the drop of x.1 ('_d3), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_move.WellFormed (decls ext), Fn.move_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _8 = false
  bc_step                       -- _2 = Box::new(1isize)
  bc_step                       -- _3 = Box::new(2isize)
  bc_step                       -- _8 = true
  bc_step                       -- x = B(move _2, move _3)
  bc_storage_dead               -- _3
  bc_storage_dead               -- _2
  bc_step                       -- _5 = move x.0
  bc_step                       -- drop(move _5)
  bc_step                       -- match _r3
  · -- Ok of `drop(x.a)`
    bc_step                     -- _4 = move _r3.0
    bc_step                     -- end of the branch
    bc_storage_dead             -- _5
    bc_storage_dead             -- _4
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
    bc_step                       -- _7 = move x.1
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
      (p := ⟨"_8", []⟩) (p' := ⟨"x", [.consField "B" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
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
    -- if _c13, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
      -- the drop of x.1 ('_d15), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    case hF =>
      -- s0 false: return
      bc_run
  · -- panic of `drop(x.a)`: _c4 = copy _8; if _c4
    bc_run
    · -- drop flag set
      -- the drop of x.1 ('_d6), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run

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

set_option maxHeartbeats 40000000 in
theorem borrowChecks_fu_move_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.fu_move_after_fu_move.WellFormed (decls ext), Fn.fu_move_after_fu_move.BorrowChecks (decls ext) hwf := by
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
  -- _9 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨0⟩)
    (p := ⟨"_9", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bc_solve
  case hwrite => bc_solve
  bc_step                       -- _y_4 = B(move x.0, move _5)
  -- x.0, moved out, is `⊥(Box<isize>)` when s0 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
    (p := ⟨"_9", []⟩) (p' := ⟨"x", [.consField "B" 0 0]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bc_solve
  case hacc => bc_solve
  case hcompat => bc_solve
  case hvalid => bc_solve
  case hwf => bc_solve
  case hwrite => bc_solve
  -- _9 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
  refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_9" then
    ("_9", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
  · bc_solve
  · bc_solve
  bc_drop_large '_x3            -- end of the storage of _5
  bc_step                       -- _7 = Box::new(4isize)
  -- the drop flag: _8 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRv.op rfl
    (BorrowCheck.BC.EvalOp.literalValue rfl rfl))
  · bc_solve
  · bc_solve
  · bc_solve
  · bc_solve
  rw [SeqPost.unit]
  -- _8 becomes the symbolic boolean s1 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨1⟩)
    (p := ⟨"_8", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bc_solve
  case hwrite => bc_solve
  bc_step                       -- _z_6 = B(move _7, move x.1)
  -- x.1, moved out, is `⊥(Box<isize>)` when s1 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
    (p := ⟨"_8", []⟩) (p' := ⟨"x", [.consField "B" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bc_solve
  case hacc => bc_solve
  case hcompat => bc_solve
  case hvalid => bc_solve
  case hwf => bc_solve
  case hwrite => bc_solve
  -- _8 : s1 forgets its value `false` (Subtype-SymbolicSubtype)
  refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_8" then
    ("_8", .symbolic ⟨1⟩ .bool) else q) ?_ ?_ ?_
  · bc_solve
  · bc_solve
  bc_drop_large '_x4            -- end of the storage of _7
  bc_run
  bc_drop_large '_d5            -- the drop of _z_6.0
  bc_run
  · -- Ok of `_r6`
    bc_drop_large '_d38           -- the drop of _z_6.1
    bc_step                       -- match _r39
    · -- Ok of `_r39`
      bc_step                       -- end of the branch
      bc_drop_large '_x71           -- end of the storage of _z_6
      bc_drop_large '_d72           -- the drop of _y_4.0
      bc_run
      · -- Ok of `_r73`
        bc_drop_large '_d97           -- the drop of _y_4.1
        bc_step                       -- match _r98
        · -- Ok of `_r98`
          bc_step                       -- end of the branch
          bc_drop_large '_x122          -- end of the storage of _y_4
          bc_step                       -- _8 = false
          bc_step                       -- _9 = false
          bc_drop_large '_x123          -- end of the storage of x
          bc_drop_large '_x124          -- end of the storage of _9
          bc_drop_large '_x125          -- end of the storage of _8
          bc_run
        · -- panic of `_r98`
          bc_run
          -- if _c99, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
          apply wpStmt_switchSymbolic ?hdom_c99 ?htrue_c99 ?hfalse_c99 ?hacc_c99 ?hexpT_c99 ?hT_c99 ?hexpF_c99
            ?hF_c99
          case hdom_c99 => bc_solve
          case htrue_c99 => bc_solve
          case hfalse_c99 => bc_solve
          case hacc_c99 => bc_solve
          case hexpT_c99 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hexpF_c99 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hT_c99 =>
            -- s0 true
            bc_step                       -- end of the branch
            bc_drop_large '_d109          -- the drop of x.0
            bc_run
            · -- Ok of `_r110`
              -- if _c113, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
              refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
              apply wpStmt_switchSymbolic ?hdom_c113 ?htrue_c113 ?hfalse_c113 ?hacc_c113 ?hexpT_c113 ?hT_c113 ?hexpF_c113
                ?hF_c113
              case hdom_c113 => bc_solve
              case htrue_c113 => bc_solve
              case hfalse_c113 => bc_solve
              case hacc_c113 => bc_solve
              case hexpT_c113 =>
                unfold BorrowCheck.BC.Env.Expand
                repeat (apply List.Forall₂.cons; focus bc_solve)
                exact List.Forall₂.nil
              case hexpF_c113 =>
                unfold BorrowCheck.BC.Env.Expand
                repeat (apply List.Forall₂.cons; focus bc_solve)
                exact List.Forall₂.nil
              case hT_c113 =>
                -- s1 true
                bc_step                       -- end of the branch
                bc_drop_large '_d116          -- the drop of x.1
                bc_step                       -- match _r117
                · -- Ok of `_r117`
                  bc_step                       -- end of the branch
                  bc_drop_large '_x120          -- end of the storage of _9
                  bc_drop_large '_x121          -- end of the storage of _8
                  bc_run
                · -- panic of `_r117`
                  bc_drop_large '_x118          -- end of the storage of _9
                  bc_drop_large '_x119          -- end of the storage of _8
                  bc_run
              case hF_c113 =>
                -- s1 false
                bc_drop_large '_x114          -- end of the storage of _9
                bc_drop_large '_x115          -- end of the storage of _8
                bc_run
            · -- panic of `_r110`
              bc_drop_large '_x111          -- end of the storage of _9
              bc_drop_large '_x112          -- end of the storage of _8
              bc_run
          case hF_c99 =>
            -- s0 false
            bc_run
            -- if _c100, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
            apply wpStmt_switchSymbolic ?hdom_c100 ?htrue_c100 ?hfalse_c100 ?hacc_c100 ?hexpT_c100 ?hT_c100 ?hexpF_c100
              ?hF_c100
            case hdom_c100 => bc_solve
            case htrue_c100 => bc_solve
            case hfalse_c100 => bc_solve
            case hacc_c100 => bc_solve
            case hexpT_c100 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hexpF_c100 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hT_c100 =>
              -- s1 true
              bc_step                       -- end of the branch
              bc_drop_large '_d103          -- the drop of x.1
              bc_step                       -- match _r104
              · -- Ok of `_r104`
                bc_step                       -- end of the branch
                bc_drop_large '_x107          -- end of the storage of _9
                bc_drop_large '_x108          -- end of the storage of _8
                bc_run
              · -- panic of `_r104`
                bc_drop_large '_x105          -- end of the storage of _9
                bc_drop_large '_x106          -- end of the storage of _8
                bc_run
            case hF_c100 =>
              -- s1 false
              bc_drop_large '_x101          -- end of the storage of _9
              bc_drop_large '_x102          -- end of the storage of _8
              bc_run
      · -- panic of `_r73`
        bc_run
        -- if _c74, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
        refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
        apply wpStmt_switchSymbolic ?hdom_c74 ?htrue_c74 ?hfalse_c74 ?hacc_c74 ?hexpT_c74 ?hT_c74 ?hexpF_c74
          ?hF_c74
        case hdom_c74 => bc_solve
        case htrue_c74 => bc_solve
        case hfalse_c74 => bc_solve
        case hacc_c74 => bc_solve
        case hexpT_c74 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bc_solve)
          exact List.Forall₂.nil
        case hexpF_c74 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bc_solve)
          exact List.Forall₂.nil
        case hT_c74 =>
          -- s0 true
          bc_step                       -- end of the branch
          bc_drop_large '_d84           -- the drop of x.0
          bc_run
          · -- Ok of `_r85`
            -- if _c88, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
            apply wpStmt_switchSymbolic ?hdom_c88 ?htrue_c88 ?hfalse_c88 ?hacc_c88 ?hexpT_c88 ?hT_c88 ?hexpF_c88
              ?hF_c88
            case hdom_c88 => bc_solve
            case htrue_c88 => bc_solve
            case hfalse_c88 => bc_solve
            case hacc_c88 => bc_solve
            case hexpT_c88 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hexpF_c88 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hT_c88 =>
              -- s1 true
              bc_step                       -- end of the branch
              bc_drop_large '_d91           -- the drop of x.1
              bc_step                       -- match _r92
              · -- Ok of `_r92`
                bc_step                       -- end of the branch
                bc_drop_large '_x95           -- end of the storage of _9
                bc_drop_large '_x96           -- end of the storage of _8
                bc_run
              · -- panic of `_r92`
                bc_drop_large '_x93           -- end of the storage of _9
                bc_drop_large '_x94           -- end of the storage of _8
                bc_run
            case hF_c88 =>
              -- s1 false
              bc_drop_large '_x89           -- end of the storage of _9
              bc_drop_large '_x90           -- end of the storage of _8
              bc_run
          · -- panic of `_r85`
            bc_drop_large '_x86           -- end of the storage of _9
            bc_drop_large '_x87           -- end of the storage of _8
            bc_run
        case hF_c74 =>
          -- s0 false
          bc_run
          -- if _c75, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
          apply wpStmt_switchSymbolic ?hdom_c75 ?htrue_c75 ?hfalse_c75 ?hacc_c75 ?hexpT_c75 ?hT_c75 ?hexpF_c75
            ?hF_c75
          case hdom_c75 => bc_solve
          case htrue_c75 => bc_solve
          case hfalse_c75 => bc_solve
          case hacc_c75 => bc_solve
          case hexpT_c75 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hexpF_c75 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hT_c75 =>
            -- s1 true
            bc_step                       -- end of the branch
            bc_drop_large '_d78           -- the drop of x.1
            bc_step                       -- match _r79
            · -- Ok of `_r79`
              bc_step                       -- end of the branch
              bc_drop_large '_x82           -- end of the storage of _9
              bc_drop_large '_x83           -- end of the storage of _8
              bc_run
            · -- panic of `_r79`
              bc_drop_large '_x80           -- end of the storage of _9
              bc_drop_large '_x81           -- end of the storage of _8
              bc_run
          case hF_c75 =>
            -- s1 false
            bc_drop_large '_x76           -- end of the storage of _9
            bc_drop_large '_x77           -- end of the storage of _8
            bc_run
    · -- panic of `_r39`
      bc_drop_large '_d40           -- the drop of _y_4.0
      bc_run
      · -- Ok of `_r41`
        bc_drop_large '_d44           -- the drop of _y_4.1
        bc_run
        · -- Ok of `_r45`
          -- if _c48, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
          apply wpStmt_switchSymbolic ?hdom_c48 ?htrue_c48 ?hfalse_c48 ?hacc_c48 ?hexpT_c48 ?hT_c48 ?hexpF_c48
            ?hF_c48
          case hdom_c48 => bc_solve
          case htrue_c48 => bc_solve
          case hfalse_c48 => bc_solve
          case hacc_c48 => bc_solve
          case hexpT_c48 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hexpF_c48 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hT_c48 =>
            -- s0 true
            bc_step                       -- end of the branch
            bc_drop_large '_d58           -- the drop of x.0
            bc_run
            · -- Ok of `_r59`
              -- if _c62, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
              refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
              apply wpStmt_switchSymbolic ?hdom_c62 ?htrue_c62 ?hfalse_c62 ?hacc_c62 ?hexpT_c62 ?hT_c62 ?hexpF_c62
                ?hF_c62
              case hdom_c62 => bc_solve
              case htrue_c62 => bc_solve
              case hfalse_c62 => bc_solve
              case hacc_c62 => bc_solve
              case hexpT_c62 =>
                unfold BorrowCheck.BC.Env.Expand
                repeat (apply List.Forall₂.cons; focus bc_solve)
                exact List.Forall₂.nil
              case hexpF_c62 =>
                unfold BorrowCheck.BC.Env.Expand
                repeat (apply List.Forall₂.cons; focus bc_solve)
                exact List.Forall₂.nil
              case hT_c62 =>
                -- s1 true
                bc_step                       -- end of the branch
                bc_drop_large '_d65           -- the drop of x.1
                bc_step                       -- match _r66
                · -- Ok of `_r66`
                  bc_step                       -- end of the branch
                  bc_drop_large '_x69           -- end of the storage of _9
                  bc_drop_large '_x70           -- end of the storage of _8
                  bc_run
                · -- panic of `_r66`
                  bc_drop_large '_x67           -- end of the storage of _9
                  bc_drop_large '_x68           -- end of the storage of _8
                  bc_run
              case hF_c62 =>
                -- s1 false
                bc_drop_large '_x63           -- end of the storage of _9
                bc_drop_large '_x64           -- end of the storage of _8
                bc_run
            · -- panic of `_r59`
              bc_drop_large '_x60           -- end of the storage of _9
              bc_drop_large '_x61           -- end of the storage of _8
              bc_run
          case hF_c48 =>
            -- s0 false
            bc_run
            -- if _c49, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
            apply wpStmt_switchSymbolic ?hdom_c49 ?htrue_c49 ?hfalse_c49 ?hacc_c49 ?hexpT_c49 ?hT_c49 ?hexpF_c49
              ?hF_c49
            case hdom_c49 => bc_solve
            case htrue_c49 => bc_solve
            case hfalse_c49 => bc_solve
            case hacc_c49 => bc_solve
            case hexpT_c49 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hexpF_c49 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hT_c49 =>
              -- s1 true
              bc_step                       -- end of the branch
              bc_drop_large '_d52           -- the drop of x.1
              bc_step                       -- match _r53
              · -- Ok of `_r53`
                bc_step                       -- end of the branch
                bc_drop_large '_x56           -- end of the storage of _9
                bc_drop_large '_x57           -- end of the storage of _8
                bc_run
              · -- panic of `_r53`
                bc_drop_large '_x54           -- end of the storage of _9
                bc_drop_large '_x55           -- end of the storage of _8
                bc_run
            case hF_c49 =>
              -- s1 false
              bc_drop_large '_x50           -- end of the storage of _9
              bc_drop_large '_x51           -- end of the storage of _8
              bc_run
        · -- panic of `_r45`
          bc_drop_large '_x46           -- end of the storage of _9
          bc_drop_large '_x47           -- end of the storage of _8
          bc_run
      · -- panic of `_r41`
        bc_drop_large '_x42           -- end of the storage of _9
        bc_drop_large '_x43           -- end of the storage of _8
        bc_run
  · -- panic of `_r6`
    bc_drop_large '_d7            -- the drop of _y_4.0
    bc_run
    · -- Ok of `_r8`
      bc_drop_large '_d11           -- the drop of _y_4.1
      bc_run
      · -- Ok of `_r12`
        -- if _c15, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
        refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
        apply wpStmt_switchSymbolic ?hdom_c15 ?htrue_c15 ?hfalse_c15 ?hacc_c15 ?hexpT_c15 ?hT_c15 ?hexpF_c15
          ?hF_c15
        case hdom_c15 => bc_solve
        case htrue_c15 => bc_solve
        case hfalse_c15 => bc_solve
        case hacc_c15 => bc_solve
        case hexpT_c15 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bc_solve)
          exact List.Forall₂.nil
        case hexpF_c15 =>
          unfold BorrowCheck.BC.Env.Expand
          repeat (apply List.Forall₂.cons; focus bc_solve)
          exact List.Forall₂.nil
        case hT_c15 =>
          -- s0 true
          bc_step                       -- end of the branch
          bc_drop_large '_d25           -- the drop of x.0
          bc_run
          · -- Ok of `_r26`
            -- if _c29, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
            refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
            apply wpStmt_switchSymbolic ?hdom_c29 ?htrue_c29 ?hfalse_c29 ?hacc_c29 ?hexpT_c29 ?hT_c29 ?hexpF_c29
              ?hF_c29
            case hdom_c29 => bc_solve
            case htrue_c29 => bc_solve
            case hfalse_c29 => bc_solve
            case hacc_c29 => bc_solve
            case hexpT_c29 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hexpF_c29 =>
              unfold BorrowCheck.BC.Env.Expand
              repeat (apply List.Forall₂.cons; focus bc_solve)
              exact List.Forall₂.nil
            case hT_c29 =>
              -- s1 true
              bc_step                       -- end of the branch
              bc_drop_large '_d32           -- the drop of x.1
              bc_step                       -- match _r33
              · -- Ok of `_r33`
                bc_step                       -- end of the branch
                bc_drop_large '_x36           -- end of the storage of _9
                bc_drop_large '_x37           -- end of the storage of _8
                bc_run
              · -- panic of `_r33`
                bc_drop_large '_x34           -- end of the storage of _9
                bc_drop_large '_x35           -- end of the storage of _8
                bc_run
            case hF_c29 =>
              -- s1 false
              bc_drop_large '_x30           -- end of the storage of _9
              bc_drop_large '_x31           -- end of the storage of _8
              bc_run
          · -- panic of `_r26`
            bc_drop_large '_x27           -- end of the storage of _9
            bc_drop_large '_x28           -- end of the storage of _8
            bc_run
        case hF_c15 =>
          -- s0 false
          bc_run
          -- if _c16, on the symbolic drop flag s1 (Eval-Switch-Symbolic)
          refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
          apply wpStmt_switchSymbolic ?hdom_c16 ?htrue_c16 ?hfalse_c16 ?hacc_c16 ?hexpT_c16 ?hT_c16 ?hexpF_c16
            ?hF_c16
          case hdom_c16 => bc_solve
          case htrue_c16 => bc_solve
          case hfalse_c16 => bc_solve
          case hacc_c16 => bc_solve
          case hexpT_c16 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hexpF_c16 =>
            unfold BorrowCheck.BC.Env.Expand
            repeat (apply List.Forall₂.cons; focus bc_solve)
            exact List.Forall₂.nil
          case hT_c16 =>
            -- s1 true
            bc_step                       -- end of the branch
            bc_drop_large '_d19           -- the drop of x.1
            bc_step                       -- match _r20
            · -- Ok of `_r20`
              bc_step                       -- end of the branch
              bc_drop_large '_x23           -- end of the storage of _9
              bc_drop_large '_x24           -- end of the storage of _8
              bc_run
            · -- panic of `_r20`
              bc_drop_large '_x21           -- end of the storage of _9
              bc_drop_large '_x22           -- end of the storage of _8
              bc_run
          case hF_c16 =>
            -- s1 false
            bc_drop_large '_x17           -- end of the storage of _9
            bc_drop_large '_x18           -- end of the storage of _8
            bc_run
      · -- panic of `_r12`
        bc_drop_large '_x13           -- end of the storage of _9
        bc_drop_large '_x14           -- end of the storage of _8
        bc_run
    · -- panic of `_r8`
      bc_drop_large '_x9            -- end of the storage of _9
      bc_drop_large '_x10           -- end of the storage of _8
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_assign_after_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_assign_after_move.WellFormed (decls ext), Fn.copy_after_assign_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _9 = false
  bc_step                       -- _2 = Box::new(2isize)
  bc_step                       -- _9 = true
  bc_step                       -- x = A(1isize, move _2)
  bc_storage_dead               -- _2
  -- the drop flag: _9 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRv.op rfl
    (BorrowCheck.BC.EvalOp.literalValue rfl rfl))
  · bc_solve
  · bc_solve
  · bc_solve
  · bc_solve
  rw [SeqPost.unit]
  -- _9 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨0⟩)
    (p := ⟨"_9", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bc_solve
  case hwrite => bc_solve
  bc_step                       -- _4 = move x.1
  -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
  -- (Reorg-AddIfThenElse-False)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
    (p := ⟨"_9", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
    ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
  case hflag => bc_solve
  case hacc => bc_solve
  case hcompat => bc_solve
  case hvalid => bc_solve
  case hwf => bc_solve
  case hwrite => bc_solve
  -- _9 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
  refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_9" then
    ("_9", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
  · bc_solve
  · bc_solve
  bc_step                       -- drop(move _4)
  bc_step                       -- match _r2
  · -- Ok of `drop(x.b)`
    -- x = move _5 overwrites the partially moved x, folded first
    bc_reorg { x : ⊥(A) }
    bc_run
    · -- Ok of `drop(*x.b)`
      -- the drop of x.1 ('_d22), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- panic of `drop(*x.b)`: _c14 = copy _9; if _c14
      bc_run
      · -- drop flag set
        -- the drop of x.1 ('_d16), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      · -- drop flag unset: return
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

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_assign_after_fu_move.WellFormed (decls ext), Fn.copy_after_assign_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- x = move _4 overwrites the partially moved x, folded first
  bc_reorg { x : ⊥(A) }
  bc_run
  · -- Ok of `drop(*x.b)`
    -- the drop of _y_3.1 ('_d16), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_3.1
      -- the drop of x.1 ('_d25), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- panic of the drop of _y_3.1: _c18 = copy _8; if _c18
      bc_run
      · -- drop flag set
        -- the drop of x.1 ('_d20), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      · -- drop flag unset: return
        bc_run
  · -- panic of `drop(*x.b)`
    -- the drop of _y_3.1 ('_d5), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- drop flag `_8` set
      -- the drop of x.1 ('_d10), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run
    · -- panic of the drop of _y_3.1: abort
      bc_run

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

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_field_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.copy_after_field_assign_after_fu_move.WellFormed (decls ext), Fn.copy_after_field_assign_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(*x.b)`
    -- the drop of _y_3.1 ('_d15), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_3.1
      -- the drop of x.1 ('_d24), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- panic of the drop of _y_3.1: _c17 = copy _7; if _c17
      bc_run
      · -- drop flag set
        -- the drop of x.1 ('_d19), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      · -- drop flag unset: return
        bc_run
  · -- panic of `drop(*x.b)`
    -- the drop of _y_3.1 ('_d4), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- drop flag `_7` set
      -- the drop of x.1 ('_d9), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run
    · -- panic of the drop of _y_3.1: abort
      bc_run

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

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_assign_after_fu_move.WellFormed (decls ext), Fn.borrow_after_assign_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- x = move _4 overwrites the partially moved x, folded first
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
    -- the drop of _y_3.1 ('_d17), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_3.1
      -- the drop of x.1 ('_d26), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- panic of the drop of _y_3.1: _c19 = copy _9; if _c19
      bc_run
      · -- drop flag set
        -- the drop of x.1 ('_d21), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      · -- drop flag unset: return
        bc_run
  · -- panic of `drop(**p)`
    -- '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of _y_3.1 ('_d5), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- drop flag set
      -- the drop of x.1 ('_d10), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run
    · -- panic of the drop of _y_3.1: abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_field_assign_after_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_field_assign_after_move.WellFormed (decls ext), Fn.borrow_after_field_assign_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _9 = false
  bc_step                       -- _2 = Box::new(2isize)
  bc_step                       -- _9 = true
  bc_step                       -- x = A(1isize, move _2)
  bc_storage_dead               -- _2
  -- the drop flag: _9 = false, with the singleton type `false` (Op-Literal-Value)
  refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
  apply wpStmt_assign (BorrowCheck.BC.EvalRv.op rfl
    (BorrowCheck.BC.EvalOp.literalValue rfl rfl))
  · bc_solve
  · bc_solve
  · bc_solve
  · bc_solve
  rw [SeqPost.unit]
  -- _9 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
  apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨0⟩)
    (p := ⟨"_9", []⟩) ?hfresh ?hacc ?hwrite rfl)
  case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
  case hacc => bc_solve
  case hwrite => bc_solve
  bc_step                       -- _4 = move x.1
  bc_step                       -- drop(move _4)
  bc_step                       -- match _r2
  · -- Ok of `drop(x.b)`
    -- _9 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_9" then
      ("_9", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bc_solve
    · bc_solve
    bc_run
    -- p = &x.1 ('_1)
    bc_fresh '_1
    bc_step with '_1 '_1
    bc_run
    · -- Ok of `drop(**p)`
      -- '_1 ends
      bc_end '_1
      bc_clean
      -- the drop of x.1 ('_d22), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- panic of `drop(**p)`
      bc_run
      · -- drop flag set
        -- '_1 ends
        bc_end '_1
        bc_clean
        -- the drop of x.1 ('_d15), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      · -- drop flag unset
        -- '_1 ends
        bc_end '_1
        bc_clean
        -- return
        bc_run
  · -- panic of `drop(x.b)`
    -- x.1, moved out, is `⊥(Box<isize>)` when s0 is false
    -- (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
      (p := ⟨"_9", []⟩) (p' := ⟨"x", [.consField "A" 0 1]⟩) (τ' := .box (.lit (.int .isize)))
      ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
    case hflag => bc_solve
    case hacc => bc_solve
    case hcompat => bc_solve
    case hvalid => bc_solve
    case hwf => bc_solve
    case hwrite => bc_solve
    -- _9 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_9" then
      ("_9", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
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

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_field_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_field_assign_after_fu_move.WellFormed (decls ext), Fn.borrow_after_field_assign_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &x.1 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  · -- Ok of `drop(**p)`
    -- '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of _y_3.1 ('_d16), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_3.1
      -- the drop of x.1 ('_d25), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- panic of the drop of _y_3.1: _c18 = copy _8; if _c18
      bc_run
      · -- drop flag set
        -- the drop of x.1 ('_d20), promising ⊥(Box<isize>)
        bc_drop_glue
        bc_run
      · -- drop flag unset: return
        bc_run
  · -- panic of `drop(**p)`
    -- '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of _y_3.1 ('_d4), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- drop flag set
      -- the drop of x.1 ('_d9), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run
    · -- panic of the drop of _y_3.1: abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_assign_after_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_assign_after_move.WellFormed (decls ext), Fn.move_after_assign_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _8 = false
  bc_step                       -- _2 = Box::new(2isize)
  bc_step                       -- _8 = true
  bc_step                       -- x = A(1isize, move _2)
  bc_storage_dead               -- _2
  bc_step                       -- _8 = false
  bc_step                       -- _y_3 = move x.1
  bc_step                       -- _5 = Box::new(4isize)
  bc_step                       -- _4 = A(3isize, move _5)
  bc_storage_dead               -- _5
  bc_step                       -- _8 = true
  -- x = move _4 overwrites the partially moved x, folded first
  bc_reorg { x : ⊥(A) }
  bc_step                       -- x = move _4
  bc_storage_dead               -- _4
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
  bc_step                       -- _7 = move x.1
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
  · -- Ok of `drop(x.b)`
    -- the drop of _y_3 ('_d16), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    -- if _c18, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
      -- the drop of x.1 ('_d20), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    case hF =>
      -- s0 false: return
      bc_run
  · -- panic of `drop(x.b)`
    -- the drop of _y_3 ('_d5), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    · -- Ok of the drop of _y_3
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
    · -- panic of the drop of _y_3: abort
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_assign_after_fu_move.WellFormed (decls ext), Fn.move_after_assign_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _0 = ()
  bc_step                       -- _8 = false
  bc_step                       -- _2 = Box::new(2isize)
  bc_step                       -- _8 = true
  bc_step                       -- x = A(1isize, move _2)
  bc_storage_dead               -- _2
  bc_step                       -- _8 = false
  bc_step                       -- _y_3 = A(3isize, move x.1)
  bc_step                       -- _5 = Box::new(4isize)
  bc_step                       -- _4 = A(3isize, move _5)
  bc_storage_dead               -- _5
  bc_step                       -- _8 = true
  -- x = move _4 overwrites the partially moved x, folded first
  bc_reorg { x : ⊥(A) }
  bc_step                       -- x = move _4
  bc_storage_dead               -- _4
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
  bc_step                       -- _7 = move x.1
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
  · -- Ok of `drop(x.b)`
    -- the drop of _y_3.1 ('_d16), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
    -- if _c18, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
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
      -- the drop of x.1 ('_d20), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    case hF =>
      -- s0 false: return
      bc_run
  · -- panic of `drop(x.b)`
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

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_field_assign_after_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_field_assign_after_move.WellFormed (decls ext), Fn.move_after_field_assign_after_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_field_assign_after_fu_move' (ext : Externals) :
    ∀ hwf : Fn.move_after_field_assign_after_fu_move.WellFormed (decls ext), Fn.move_after_field_assign_after_fu_move.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(x.b)`
    -- the drop of _y_3.1 ('_d8), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(x.b)`
    -- the drop of _y_3.1 ('_d4), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_copy_after_assign_after_uninit' (ext : Externals) :
    ∀ hwf : Fn.copy_after_assign_after_uninit.WellFormed (decls ext), Fn.copy_after_assign_after_uninit.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  · -- Ok of `drop(x.a)`
    -- the drop of x.1 ('_d12), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(x.a)`: _c4 = copy _6; if _c4
    bc_run
    · -- drop flag set
      -- the drop of x.1 ('_d6), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset: return
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_borrow_after_assign_after_uninit' (ext : Externals) :
    ∀ hwf : Fn.borrow_after_assign_after_uninit.WellFormed (decls ext), Fn.borrow_after_assign_after_uninit.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run
  -- p = &x.0 ('_1)
  bc_fresh '_1
  bc_step with '_1 '_1
  bc_run
  · -- Ok of `drop(*p)`
    -- '_1 ends
    bc_end '_1
    bc_clean
    -- the drop of x.1 ('_d13), promising ⊥(Box<isize>)
    bc_drop_glue
    bc_run
  · -- panic of `drop(*p)`: _c4 = copy _7; if _c4
    bc_run
    · -- drop flag set
      -- '_1 ends
      bc_end '_1
      bc_clean
      -- the drop of x.1 ('_d6), promising ⊥(Box<isize>)
      bc_drop_glue
      bc_run
    · -- drop flag unset
      -- '_1 ends
      bc_end '_1
      bc_clean
      -- return
      bc_run

set_option maxHeartbeats 4000000 in
theorem borrowChecks_move_after_assign_after_uninit' (ext : Externals) :
    ∀ hwf : Fn.move_after_assign_after_uninit.WellFormed (decls ext), Fn.move_after_assign_after_uninit.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

set_option maxHeartbeats 40000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_move_after_copy' ext, borrowChecks_move_after_fu_copy' ext, borrowChecks_fu_move_after_copy' ext, borrowChecks_fu_move_after_fu_copy' ext, borrowChecks_copy_after_move' ext, borrowChecks_copy_after_fu_move' ext, borrowChecks_fu_copy_after_move' ext, borrowChecks_fu_copy_after_fu_move' ext, borrowChecks_borrow_after_move' ext, borrowChecks_borrow_after_fu_move' ext, borrowChecks_move_after_borrow' ext, borrowChecks_fu_move_after_borrow' ext, borrowChecks_mut_borrow_after_mut_borrow' ext, borrowChecks_move_after_move' ext, borrowChecks_move_after_fu_move' ext, borrowChecks_fu_move_after_move' ext, borrowChecks_fu_move_after_fu_move' ext, borrowChecks_copy_after_assign_after_move' ext, borrowChecks_copy_after_assign_after_fu_move' ext, borrowChecks_copy_after_field_assign_after_move' ext, borrowChecks_copy_after_field_assign_after_fu_move' ext, borrowChecks_borrow_after_assign_after_move' ext, borrowChecks_borrow_after_assign_after_fu_move' ext, borrowChecks_borrow_after_field_assign_after_move' ext, borrowChecks_borrow_after_field_assign_after_fu_move' ext, borrowChecks_move_after_assign_after_move' ext, borrowChecks_move_after_assign_after_fu_move' ext, borrowChecks_move_after_field_assign_after_move' ext, borrowChecks_move_after_field_assign_after_fu_move' ext, borrowChecks_copy_after_assign_after_uninit' ext, borrowChecks_borrow_after_assign_after_uninit' ext, borrowChecks_move_after_assign_after_uninit' ext, borrowChecks_main' ext

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
