import BorrowCheck.Tests.Borrowck.BorrowckMacroInteractionIssue6304.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckMacroInteractionIssue6304

open BorrowCheck.BC.Tactics

-- the proofs grow with the size of the crate
set_option maxHeartbeats 4000000 in
theorem wellFormed' (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed := by
  bc_wf h

set_option maxHeartbeats 4000000 in
theorem borrowChecks_main' (ext : Externals) :
    ∀ hwf : Fn.main.WellFormed (decls ext), Fn.main.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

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

/-- Reorg-Subtype of the binding `x ↦ v` only, to `x ↦ v'` (with an explicit
    subtyping derivation, which `bc_solve` does not find for the conditional
    value of a drop flag). -/
theorem wpBlock_subtypeOne (x : String) (v v' : BorrowCheck.BC.Ty)
    {D : BorrowCheck.BC.DeclCtx} {Δ : BorrowCheck.BC.TyVarCtx}
    {Γ : BorrowCheck.BC.LftCtx} {Ω : BorrowCheck.BC.Env} {b : BorrowCheck.BC.Block}
    {Q : BorrowCheck.BC.Outcome → Prop}
    (hv : ∀ p ∈ Ω.bindings, Prod.fst p = x → Prod.snd p = v)
    (hsub : BorrowCheck.BC.Subtype D Δ Γ ∅ v v')
    (hvalid : BorrowCheck.BC.Env.ValidLifetimes Γ
      { bindings := Ω.bindings.map fun q => if Prod.fst q = x then (x, v') else q })
    (h : WPBlock D Δ Γ
      { bindings := Ω.bindings.map fun q => if Prod.fst q = x then (x, v') else q } b Q) :
    WPBlock D Δ Γ Ω b Q := by
  refine wpBlock_subtypeMap _ (fun p hp => ?_) hvalid h
  by_cases hx : Prod.fst p = x
  · rw [ite_eq_left hx]
    exact ⟨hx, hv p hp hx ▸ hsub⟩
  · rw [ite_eq_right hx]
    exact ⟨rfl, BorrowCheck.BC.SubtypeM.refl⟩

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

/-
  The drop flag `_13` of `rest`. rustc's drop elaboration guards the drop of
  `rest` on the unwinding path of the recursive call by `_13`, which is false
  there (`rest` was moved into the call's argument `_12` just before): the
  extraction keeps the test `_c41 = copy _13; if _c41 { } else { …; return; }`
  followed by the drop `_d50 = &mut rest; drop_glue(move _d50)`. This path is
  checked with BC's symbolic booleans (not supported by the tactics yet, hence
  the explicit steps, as in `Borrowck/BorrowckFieldSensitivityRpass`):
  - `_13 = false` gives `_13` the singleton type `false` (Op-Literal-Value), and
    `_13` becomes a fresh symbolic boolean `s0` (Reorg-FreshSymbolic);
  - after `_12 = move rest`, `rest` gets the conditional type `if s0 then
    Box<Bar> else ⊥(Box<Bar>)` (Reorg-AddIfThenElse-False), and `_13` forgets
    its value (`s0 : false ≤ s0 : bool`, Subtype-SymbolicSubtype);
  - `if _c41` evaluates each branch with the types specialized to the value of
    `s0` (Eval-Switch-Symbolic): `rest` is initialized in the branch that drops
    it;
  - on the normal path, `rest` (still `if s0 then Box<Bar> else ⊥(Box<Bar>)`)
    is weakened to `⊥(Box<Bar>)` (Subtype-Bot) before its `storage_dead`.
-/
-- the environment has more than 100 locals: every step is slow
set_option maxHeartbeats 100000000 in
theorem borrowChecks_elaborate_stm' (ext : Externals) :
    ∀ hwf : Fn.elaborate_stm.WellFormed (decls ext), Fn.elaborate_stm.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_step                       -- _13 = false
  bc_step                       -- _14 = false
  bc_step                       -- _14 = true
  bc_step                       -- match *s
  · -- Bar1
    -- the deallocation of the box s: _17 = &mut s ('_7), promising ⊥(Box<Bar>)
    bc_fresh '_7
    bc_drop '_7
    bc_step                     -- free *_17
    bc_end '_7
    bc_clean
    bc_run                 -- StorageDead(_18, _17, …, s, self); @out = Panic
  · -- Bar2
    bc_step                     -- leave the empty Bar2 block
    bc_step                     -- id = copy (*s).0
    bc_step                     -- _13 = true
    bc_step                     -- rest = move (*s).1
    -- _6 = &two_phase *self: activation lifetime 'a, borrow lifetime '_9
    bc_fresh 'a
    bc_fresh '_9
    bc_constraint 'a '_9
    bc_constraint '_9 '_s0
    bc_step with 'a '_9
    bc_step                     -- _7 = copy id
    bc_end 'a              -- activate the reserved borrow
    bc_clean
    bc_constraint '_9 'static
    bc_step                     -- _r9 = check_id::<'static, '_9>(move _6, move _7)
    bc_step                     -- match _r9
    pick_goal 2
    · -- Panic
      bc_end '_9
      bc_clean
      bc_step                   -- _c10 = copy _13
      bc_step                   -- if _c10
      · -- the drop of rest: _d19 = &mut rest ('_d19), promising ⊥(Box<Bar>)
        bc_drop_glue            -- _r20 = drop_glue::<'static, '_d19, Box<Bar>>(move _d19)
        bc_step                 -- match _r20
        · -- Ok
          bc_step               -- leave the empty Ok block
          -- the deallocation of the box s: _17 = &mut s ('_7), promising ⊥(Box<Bar>)
          bc_fresh '_7
          bc_drop '_7
          bc_step               -- free *_17
          bc_end '_7
          bc_clean
          bc_run           -- StorageDead(_18, _17, …, s, self); @out = Panic
        · -- Panic: StorageDead(_18, _17, …, s, self); abort
          bc_run
      · -- the deallocation of the box s: _17 = &mut s ('_7), promising ⊥(Box<Bar>)
        bc_fresh '_7
        bc_drop '_7
        bc_step                 -- free *_17
        bc_end '_7
        bc_clean
        bc_run             -- StorageDead(_18, _17, …, s, self); @out = Panic
    bc_step                     -- Ok: _5 = move _r9.0
    bc_step                     -- leave the Ok block
    bc_end '_9
    bc_clean
    bc_storage_dead        -- StorageDead(_7)
    bc_storage_dead        -- StorageDead(_6)
    bc_storage_dead        -- StorageDead(_5)
    bc_step                     -- _9 = copy id
    -- _11 = &two_phase *self: activation lifetime 'b, borrow lifetime '_25
    bc_fresh 'b
    bc_fresh '_25
    bc_constraint 'b '_25
    bc_constraint '_25 '_s0
    bc_step with 'b '_25
    -- the drop flag: _13 = false, with the singleton type `false` (Op-Literal-Value)
    refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
    apply wpStmt_assign (BorrowCheck.BC.EvalRv.op rfl
      (BorrowCheck.BC.EvalOp.literalValue rfl rfl))
    · bc_solve
    · bc_solve
    · bc_solve
    · bc_solve
    rw [SeqPost.unit]
    bc_clean
    -- _13 becomes the symbolic boolean s0 (Reorg-FreshSymbolic)
    apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.freshSymbolic (s := ⟨0⟩)
      (p := ⟨"_13", []⟩) ?hfresh ?hacc ?hwrite rfl)
    case hfresh => simp [BorrowCheck.BC.Env.symbolicIds, BorrowCheck.BC.Ty.symbolicIds]
    case hacc => bc_solve
    case hwrite => bc_solve
    bc_clean
    bc_step                     -- _12 = move rest
    -- rest, moved out, is `⊥(Box<Bar>)` when s0 is false (Reorg-AddIfThenElse-False)
    apply wpBlock_directReorg (BorrowCheck.BC.DirectReorg.addIfThenElseFalse
      (p := ⟨"_13", []⟩) (p' := ⟨"rest", []⟩) (τ' := .box (.adt "Bar" [] []))
      ?hflag ?hacc ?hcompat ?hvalid ?hwf ?hwrite rfl)
    case hflag => bc_solve
    case hacc => bc_solve
    case hcompat => bc_solve
    case hvalid => bc_solve
    case hwf => bc_solve
    case hwrite => bc_solve
    bc_clean
    -- _13 : s0 forgets its value `false` (Subtype-SymbolicSubtype)
    refine wpBlock_subtypeMap (fun q => if Prod.fst q = "_13" then
      ("_13", .symbolic ⟨0⟩ .bool) else q) ?_ ?_ ?_
    · bc_solve
    · bc_solve
    -- compute the spine of the environment `Ω.bindings.map f` (`bc_solve` proves
    -- the environment subtyping binding by binding only on a list literal)
    simp only [List.map_cons, List.map_nil]
    bc_clean
    bc_end 'b              -- activate the reserved borrow
    bc_clean
    bc_constraint '_25 'static
    bc_step                     -- _r40 = elaborate_stm::<'static, '_25>(move _11, move _12)
    bc_step                     -- match _r40
    pick_goal 2
    · -- Panic
      bc_end '_25
      bc_clean
      bc_step                   -- _c41 = copy _13
      -- if _c41, on the symbolic drop flag s0 (Eval-Switch-Symbolic)
      refine wpBlock_cons BorrowCheck.BC.Reorg.refl ?_
      apply wpStmt_switchSymbolic ?hdom_c ?htrue_c ?hfalse_c ?hacc_c ?hexpT_c ?hT_c
        ?hexpF_c ?hF_c
      case hdom_c => bc_solve
      case htrue_c => bc_solve
      case hfalse_c => bc_solve
      case hacc_c => bc_solve
      case hexpT_c => bc_solve
      case hexpF_c => bc_solve
      case hT_c =>
        -- s0 true: rest is initialized
        bc_step                 -- end of the branch
        -- the drop of rest: _d50 = &mut rest ('_d50), promising ⊥(Box<Bar>)
        bc_drop_glue            -- _r51 = drop_glue::<'static, '_d50, Box<Bar>>(move _d50)
        bc_step                 -- match _r51
        · -- Ok
          bc_step               -- leave the empty Ok block
          -- the deallocation of the box s: _17 = &mut s ('_7), promising ⊥(Box<Bar>)
          bc_fresh '_7
          bc_drop '_7
          bc_step               -- free *_17
          bc_end '_7
          bc_clean
          bc_run           -- StorageDead(_18, _17, …, s, self); @out = Panic
        · -- Panic: StorageDead(_18, _17, …, s, self); abort
          bc_run
      case hF_c =>
        -- s0 false: the deallocation of the box s: _17 = &mut s ('_7), promising ⊥(Box<Bar>)
        bc_fresh '_7
        bc_drop '_7
        bc_step                 -- free *_17
        bc_end '_7
        bc_clean
        bc_run             -- StorageDead(_18, _17, …, s, self); @out = Panic
    bc_step                     -- Ok: _10 = move _r40.0
    bc_step                     -- leave the Ok block
    bc_end '_25
    bc_clean
    -- StorageDead(_12, _11); _8 = Bar::Bar2(move _9, move _10); StorageDead(_10, _9);
    -- _0 = Box::new(move _8); StorageDead(_8); _13 = false
    bc_run
    -- rest, moved out (`if s0 then Box<Bar> else ⊥(Box<Bar>)`, s0 the drop flag
    -- now false), becomes `⊥(Box<Bar>)` (Subtype-Bot) before its storage_dead
    refine wpBlock_subtypeOne "rest"
      (.ifThenElse ⟨0⟩ (.box (.adt "Bar" [] [])) (.bot (.box (.adt "Bar" [] []))))
      (.bot (.box (.adt "Bar" [] []))) ?_ ?_ ?_ ?_
    · bc_solve
    · -- Subtype-Bot: Forgettable-IfThenElse, and Compat-IfThenElse (Compat-Refl,
      -- Compat-Bot)
      refine BorrowCheck.BC.SubtypeM.bot rfl ?_
        (BorrowCheck.BC.Compat.symm (BorrowCheck.BC.Compat.ifThenElse rfl
          BorrowCheck.BC.Compat.refl
          (BorrowCheck.BC.Compat.bot rfl BorrowCheck.BC.Compat.refl)))
        (fun h => nomatch h)
      bc_solve
    · bc_solve
    simp only [List.map_cons, List.map_nil]
    bc_clean
    bc_run                 -- StorageDead(rest, id)
    -- the deallocation of the box s: _15 = &mut s ('_5), promising ⊥(Box<Bar>)
    bc_fresh '_5
    bc_drop '_5
    bc_step                     -- free *_15
    bc_end '_5
    bc_clean
    bc_run                 -- StorageDead(_18, _17, …, s, self); @out = Ok(move _0)

set_option maxHeartbeats 4000000 in
theorem borrowChecks_check_id' (ext : Externals) :
    ∀ hwf : Fn.check_id.WellFormed (decls ext), Fn.check_id.BorrowChecks (decls ext) hwf := by
  bc_function
  bc_run

theorem borrowChecks' (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks := by
  bc_borrow_checks h using wellFormed' ext h_wf, borrowChecks_main' ext, borrowChecks_elaborate_stm' ext, borrowChecks_check_id' ext

end BorrowCheck.Tests.Borrowck.BorrowckMacroInteractionIssue6304
