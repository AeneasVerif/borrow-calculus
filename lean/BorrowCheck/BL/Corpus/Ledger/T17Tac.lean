import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic

/-! T17: Reorg-Subtype steps. `t17_wrap x "a"` (`t17f_wrap`) retypes `x : τ` to `⌊'a τ⌋` by Subtype-SharedLoan-Right
    (`""` for `∅`). `t17_retype x τ` (`t17f_retype`) retypes `x` to `τ` and leaves `x`'s subtyping goal first. -/

namespace BorrowCheck.BL.Corpus.Ledger.T17

open Lean Meta Elab Tactic

open BorrowCheck.BC in
def setTy (x : String) (τ : Ty) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun b => if Prod.fst b == x then Prod.mk x τ else b⟩

open BorrowCheck.BC in
def wrapTy (x : String) (α : Option LftVar) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun b => if Prod.fst b == x then Prod.mk x (.shrLoan α (Prod.snd b)) else b⟩

def lftOf (s : String) : Option BorrowCheck.BC.LftVar :=
  if s == "" then none else some (.free { name := s })

unsafe def evalTyImpl (stx : Syntax) : TermElabM BorrowCheck.BC.Ty :=
  Term.evalTerm BorrowCheck.BC.Ty (mkConst ``BorrowCheck.BC.Ty) stx

@[implemented_by evalTyImpl]
opaque evalTy (stx : Syntax) : TermElabM BorrowCheck.BC.Ty

def splitSub (g : MVarId) (run : MVarId → Syntax → TacticM (List MVarId)) : TacticM (List MVarId) := do
  let gs ← run g (← `(tactic|
    repeat' (first | exact List.Forall₂.nil | refine List.Forall₂.cons ⟨rfl, ?_⟩ ?_)))
  let mut out := []
  for g' in gs do
    let s ← saveState
    try
      let r ← run g' (← `(tactic| exact BorrowCheck.BC.SubtypeM.refl))
      unless r.isEmpty do throwError "t17"
    catch _ =>
      s.restore
      out := out ++ [g']
  return out

def leave (f : BorrowCheck.BC.Env → BorrowCheck.BC.Env) : TacticM (List MVarId × List MVarId) := do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let some args ← BorrowCheck.BC.Tactics.wpBlockArgs? g | throwError "t17: not a block evaluation goal"
  let some Ω ← BorrowCheck.BC.Tactics.evalEnv? args[3]! | throwError "t17: cannot evaluate the environment"
  let Ω' ← g.withContext (Term.exprToSyntax (toExpr (f Ω)))
  let gs ← BorrowCheck.BC.Tactics.runOn g (← `(tactic|
    refine BorrowCheck.BC.Tactics.wpBlock_directReorg (Ω' := $Ω') (BorrowCheck.BC.DirectReorg.subtype rfl (BorrowCheck.BC.Env.Subtype.iff_forall₂.mpr ?_) ?_) ?_))
  match gs with
  | [hsub, hvalid, hwp] =>
    BorrowCheck.BC.Tactics.solveTop hvalid
    let g ← BorrowCheck.BC.Tactics.normGoal hwp
    let subs ← splitSub hsub BorrowCheck.BC.Tactics.runOn
    return (subs, g :: rest)
  | _ => throwError "t17: unexpected goals"

def leaveF (f : BorrowCheck.BC.Env → BorrowCheck.BC.Env) : TacticM (List MVarId × List MVarId) := do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let some args ← BorrowCheck.BC.Tactics.Frag.wpBlockArgs? g | throwError "t17: not a block evaluation goal"
  let some Ω ← BorrowCheck.BC.Tactics.Frag.evalEnv? args[3]! | throwError "t17: cannot evaluate the environment"
  let Ω' ← g.withContext (Term.exprToSyntax (toExpr (f Ω)))
  let gs ← BorrowCheck.BC.Tactics.Frag.runOn g (← `(tactic|
    refine BorrowCheck.BC.Tactics.Frag.wpBlock_directReorg (Ω' := $Ω') (BorrowCheck.BC.Tactics.Frag.DirectReorg.subtype rfl (BorrowCheck.BC.Env.Subtype.iff_forall₂.mpr ?_) ?_) ?_))
  match gs with
  | [hsub, hvalid, hwp] =>
    BorrowCheck.BC.Tactics.Frag.solveTop hvalid
    let g ← BorrowCheck.BC.Tactics.Frag.normGoal hwp
    let subs ← splitSub hsub BorrowCheck.BC.Tactics.Frag.runOn
    return (subs, g :: rest)
  | _ => throwError "t17: unexpected goals"

def closeWrap (a : String) (subs : List MVarId) (run : MVarId → Syntax → TacticM (List MVarId)) :
    TacticM Unit := do
  let α ← if a == "" then `(term| (none : Option BorrowCheck.BC.Lifetime))
    else `(term| (some { name := $(quote a) } : Option BorrowCheck.BC.Lifetime))
  for g in subs do
    let r ← run g (← `(tactic| exact BorrowCheck.BC.SubtypeM.shrLoanRight (α := $α) rfl .refl))
    unless r.isEmpty do throwError "t17_wrap: goals left"

elab "t17_wrap " x:ident a:str : tactic => do
  let (subs, gs) ← leave (wrapTy x.getId.toString (lftOf a.getString))
  closeWrap a.getString subs BorrowCheck.BC.Tactics.runOn
  setGoals gs

elab "t17f_wrap " x:ident a:str : tactic => do
  let (subs, gs) ← leaveF (wrapTy x.getId.toString (lftOf a.getString))
  closeWrap a.getString subs BorrowCheck.BC.Tactics.Frag.runOn
  setGoals gs

elab "t17_retype " x:ident τ:term : tactic => do
  let τ ← evalTy τ
  let (subs, gs) ← leave (setTy x.getId.toString τ)
  setGoals (subs ++ gs)

elab "t17f_retype " x:ident τ:term : tactic => do
  let τ ← evalTy τ
  let (subs, gs) ← leaveF (setTy x.getId.toString τ)
  setGoals (subs ++ gs)

end BorrowCheck.BL.Corpus.Ledger.T17
