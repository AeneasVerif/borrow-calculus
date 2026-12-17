import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic

/-! Test drivers for T3: Reorg-Subtype of `p` to `⌊'a (&'e mut (Opt | Opt))⌋` under the share, by BC's solver
    (`t3_clean_p`, `t3f_clean_p`) or with the subtyping goal left to the script (`t3_subtype_p`, `t3f_subtype_p`). -/

namespace BorrowCheck.BL.Corpus.Ledger.T3

open BorrowCheck.BC in
def setTy (x : String) (τ : Ty) (Ω : Env) : Env := ⟨Ω.bindings.map fun b => if Prod.fst b == x then Prod.mk x τ else b⟩

open BorrowCheck.BC in
abbrev pClean : Ty := .shrLoan (some (.free { name := "a" }))
  (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) (.adt "Opt" [] []))

open Lean Elab Tactic BorrowCheck.BC.Tactics in
elab "t3_subtype_p" : tactic => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let some args ← wpBlockArgs? g | throwError "t3: not a block evaluation goal"
  let some Ω ← evalEnv? args[3]! | throwError "t3: cannot evaluate the environment"
  let Ω' ← g.withContext (Term.exprToSyntax (toExpr (setTy "p" pClean Ω)))
  let gs ← runOn g (← `(tactic|
    refine BorrowCheck.BC.Tactics.wpBlock_directReorg (Ω' := $Ω') (BorrowCheck.BC.DirectReorg.subtype rfl (BorrowCheck.BC.Env.Subtype.iff_forall₂.mpr ?_) ?_) ?_))
  match gs with
  | [hsub, hvalid, hwp] =>
    solveTop hvalid
    let g ← normGoal hwp
    setGoals (hsub :: g :: rest)
  | _ => throwError "t3: unexpected goals"

open Lean Elab Tactic BorrowCheck.BC.Tactics.Frag in
elab "t3f_subtype_p" : tactic => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let some args ← wpBlockArgs? g | throwError "t3: not a block evaluation goal"
  let some Ω ← evalEnv? args[3]! | throwError "t3: cannot evaluate the environment"
  let Ω' ← g.withContext (Term.exprToSyntax (toExpr (setTy "p" pClean Ω)))
  let gs ← runOn g (← `(tactic|
    refine BorrowCheck.BC.Tactics.Frag.wpBlock_directReorg (Ω' := $Ω') (BorrowCheck.BC.Tactics.Frag.DirectReorg.subtype rfl (BorrowCheck.BC.Env.Subtype.iff_forall₂.mpr ?_) ?_) ?_))
  match gs with
  | [hsub, hvalid, hwp] =>
    solveTop hvalid
    let g ← normGoal hwp
    setGoals (hsub :: g :: rest)
  | _ => throwError "t3: unexpected goals"


open Lean Elab Tactic in
elab "t3_clean_p" : tactic => BorrowCheck.BC.Tactics.subtypeTo (setTy "p" pClean)

open Lean Elab Tactic in
elab "t3f_clean_p" : tactic => BorrowCheck.BC.Tactics.Frag.subtypeTo (setTy "p" pClean)

open BorrowCheck.BC in
/-- `x`, `y` of `T3.B6` after `end 's`. -/
abbrev knotEnded : Ty := .shrLoan none (.cons "N" 0 [] [.adt "Option" [] [.shrBorrow none (.adt "N" [none] [])]])

open Lean Elab Tactic BorrowCheck.BC.Tactics in
/-- Reorg-EndLifetimes of `'s` as `bc_end 's`, at the environment with `x`, `y : knotEnded`; the goal
    `Env.EndLifetimes …` is left first to the script. -/
elab "t3_end_s" : tactic => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let some args ← wpBlockArgs? g | throwError "t3: not a block evaluation goal"
  let some Ω ← evalEnv? args[3]! | throwError "t3: cannot evaluate the environment"
  let Ω' ← g.withContext (Term.exprToSyntax (toExpr (setTy "y" knotEnded (setTy "x" knotEnded Ω))))
  let gs ← runOn g (← `(tactic|
    apply BorrowCheck.BC.Tactics.wpBlock_directReorg (Ω' := $Ω') (BorrowCheck.BC.DirectReorg.endLifetimes
      (Alpha := List.toFinset [({ name := "s" } : BorrowCheck.BC.Lifetime)]) ?_ ?_ ?_ rfl)))
  let gs ← gs.filterM fun g => return !(← g.isAssigned)
  let find (c : Name) : TacticM MVarId := do
    for g in gs do
      if (← instantiateMVars (← g.getType)).isAppOf c then return g
    throwError "t3_end_s: missing goal {c}"
  let hctx ← find ``BorrowCheck.BC.NoOutliveFrozen
  let hendable ← find ``BorrowCheck.BC.Env.Endable
  let hend ← find ``BorrowCheck.BC.Env.EndLifetimes
  let hwp ← find ``BorrowCheck.BC.Tactics.WPBlock
  let _ ← runOn hctx (← `(tactic|
    simp only [BorrowCheck.BC.NoOutliveFrozen, BorrowCheck.BC.Tactics.killSet_eq_killSetB, BorrowCheck.BC.LftLive,
      BorrowCheck.BC.LftFrozen]; bc_decide))
  let [hendable] ← runOn hendable (← `(tactic| rw [BorrowCheck.BC.Tactics.killSet_eq_killSetB]))
    | throwError "t3_end_s: cannot rewrite the lifetime context"
  solveTop hendable
  let [hend] ← runOn hend (← `(tactic| rw [BorrowCheck.BC.Tactics.killSet_eq_killSetB]))
    | throwError "t3_end_s: cannot rewrite the lifetime context"
  let g ← normGoal hwp
  setGoals (hend :: g :: rest)

open Lean Elab Tactic BorrowCheck.BC.Tactics.Frag in
/-- The fragment's `t3_end_s`. -/
elab "t3f_end_s" : tactic => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let some args ← wpBlockArgs? g | throwError "t3: not a block evaluation goal"
  let some Ω ← evalEnv? args[3]! | throwError "t3: cannot evaluate the environment"
  let Ω' ← g.withContext (Term.exprToSyntax (toExpr (setTy "y" knotEnded (setTy "x" knotEnded Ω))))
  let gs ← runOn g (← `(tactic|
    apply BorrowCheck.BC.Tactics.Frag.wpBlock_directReorg (Ω' := $Ω') (BorrowCheck.BC.Tactics.Frag.DirectReorg.endLifetimes
      (Alpha := List.toFinset [({ name := "s" } : BorrowCheck.BC.Lifetime)]) ?_ ?_ ?_ rfl)))
  let gs ← gs.filterM fun g => return !(← g.isAssigned)
  let find (c : Name) : TacticM MVarId := do
    for g in gs do
      if (← instantiateMVars (← g.getType)).isAppOf c then return g
    throwError "t3f_end_s: missing goal {c}"
  let hctx ← find ``BorrowCheck.BC.NoOutliveFrozen
  let hendable ← find ``BorrowCheck.BC.Env.Endable
  let hend ← find ``BorrowCheck.BC.Env.EndLifetimes
  let hwp ← find ``BorrowCheck.BC.Tactics.Frag.WPBlock
  let _ ← runOn hctx (← `(tactic|
    simp only [BorrowCheck.BC.NoOutliveFrozen, BorrowCheck.BC.Tactics.killSet_eq_killSetB, BorrowCheck.BC.LftLive,
      BorrowCheck.BC.LftFrozen]; bc_decide))
  let [hendable] ← runOn hendable (← `(tactic| rw [BorrowCheck.BC.Tactics.killSet_eq_killSetB]))
    | throwError "t3f_end_s: cannot rewrite the lifetime context"
  solveTop hendable
  let [hend] ← runOn hend (← `(tactic| rw [BorrowCheck.BC.Tactics.killSet_eq_killSetB]))
    | throwError "t3f_end_s: cannot rewrite the lifetime context"
  let g ← normGoal hwp
  setGoals (hend :: g :: rest)


end BorrowCheck.BL.Corpus.Ledger.T3
