/- Auxiliary lemmas and tactics shared by the proofs of the crate. -/
import BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass.Crate
import BorrowCheck.BC.Tactics.WellFormed

namespace BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass

open BorrowCheck.BC.Tactics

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

end BorrowCheck.Tests.Borrowck.BorrowckFieldSensitivityRpass
