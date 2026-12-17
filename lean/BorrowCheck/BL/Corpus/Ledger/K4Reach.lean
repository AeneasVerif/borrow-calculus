/- K4 PART 2: BC reaches a `match` that narrows through a reservation whose final type `τ_f` has a reserved loan at
   its top (K4 false). `r1 = &two_phase y` (`'p ≤ 'q`) with `τ_p = τ_f = τf := ⌊∅ res (I | I)'q Opt⌋`,
   `I := ⌊∅ res (Opt::#1() | Opt)'q Opt⌋` (BC's Rv-ReservedBorrow takes any `τ_f` with `Compat τ_p τ_f`; `∅` is valid);
   `r2 = &two_phase y` inside it (`'s ≤ 't`, `'s ≤ 'p`, `'s ≤ 'b`) with `τ_p := Opt::#1()`; `x = &y` (Fresh at `y`'s base);
   `match y`. BC's types at the `match`:
     y : ⌊'b (⌊'p res (τf | ⌊'s res (Opt::#1() | Opt)'t Opt⌋)'q τf⌋)⌋
   and in the branches the inner content becomes `Opt::#0(u32)` / `Opt::#1()` (Write through `shr`, `own`, `own`):
   its translation is `K4InstLoc.V3.Ub` (`cexb`: the narrowing fails there; `∅` one dead atom, `'t` merged with `'q`). Every statement up to the `match` and the `match` itself
   are BC rule instances (`x = &y` needs `Compat` between two reserved loans, by `Compat.symm` / `trans`, which BC's
   search never tries: `c_Y`, given by hand). BC's solver does not close the first `end 'b` after the `match` (pinned):
   whether BC accepts the tail is UNDECIDED here. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T1Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.K4.Reach begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let r1: &'p mut Opt;
    let r2: &'s mut Opt;
    let x: &'b Opt;

    r1 = &two_phase y;
    r2 = &two_phase y;
    x = &y;
    match y {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.K4.Reach

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC in
abbrev Opt : Ty := .adt "Opt" [] []

open BorrowCheck.BC in
abbrev Opt1 : Ty := .cons "Opt" 1 [] []

open BorrowCheck.BC in
abbrev I : Ty := .resLoan none Opt1 Opt (some (.free { name := "q" })) Opt

open BorrowCheck.BC in
abbrev τf : Ty := .resLoan none I I (some (.free { name := "q" })) Opt

open BorrowCheck.BC in
abbrev R : Ty := .resLoan (some (.free { name := "s" })) Opt1 Opt (some (.free { name := "t" })) Opt

open BorrowCheck.BC in
abbrev Y : Ty := .resLoan (some (.free { name := "p" })) τf R (some (.free { name := "q" })) τf

open BorrowCheck.BC in
theorem c_opt1 : Compat decls Opt1 Opt := by bc_solve

open BorrowCheck.BC in
theorem c_I : Compat decls I Opt := Compat.resLoan (α := none) (β := (some ({ name := "q" } : Lifetime))) rfl c_opt1 .refl .refl

open BorrowCheck.BC in
theorem c_τf : Compat decls τf Opt := Compat.resLoan (α := none) (β := (some ({ name := "q" } : Lifetime))) rfl .refl c_I c_I

open BorrowCheck.BC in
theorem c_R : Compat decls R Opt := Compat.resLoan (α := (some ({ name := "s" } : Lifetime))) (β := (some ({ name := "t" } : Lifetime))) rfl c_opt1 .refl .refl

open BorrowCheck.BC in
theorem c_Y : Compat decls Y Opt :=
  Compat.resLoan (α := (some ({ name := "p" } : Lifetime))) (β := (some ({ name := "q" } : Lifetime))) rfl (.trans c_τf (.symm c_R)) (.trans c_R (.symm c_τf)) c_R

open Lean Meta Elab Tactic BorrowCheck.BC.Tactics in
/-- BC's step on an assignment, its rvalue by the rule `r`, its `Compat` premise by the term `c`. -/
elab "k4_step_by " r:term " with_compat " c:term : tactic => do
  leaveFinished
  let g ← getMainGoal
  let rest ← getUnsolvedGoals
  let [g] ← runOn g (← `(tactic| apply wpBlock_cons BorrowCheck.BC.Reorg.refl))
    | throwError "k4_step_by: unexpected goals"
  let gs ← runOn g (← `(tactic| apply wpStmt_assign))
  let rgs ← runOn gs.head! (← `(tactic| apply $r))
  for g' in rgs do
    unless ← isProp (← g'.getType) do g'.setKind .natural
  for g' in rgs do
    if ← g'.isAssigned then continue
    if ← isProp (← g'.getType) then solveTop g'
  let mut gs' := []
  for g' in gs.tail do
    if ← g'.isAssigned then continue
    let ty ← instantiateMVars (← g'.getType)
    if ty.isAppOf ``BorrowCheck.BC.Compat then
      let r ← runOn g' (← `(tactic| exact $c))
      unless r.isEmpty do throwError "k4_step_by: Compat goals left"
    else if ← isProp ty then
      if isPost ty then gs' := gs' ++ [g'] else solveTop g'
  setGoals ((← sides gs') ++ rest.tail)

/- BC's script through the `match`; every step succeeds. `h : False` only closes the tail after the `match`, which BC's
    solver does not close (`fail_if_success bc_end 'b`). -/
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
example (h : False) : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y r1 r2 x
  bc_fresh 'p
  bc_fresh 'q
  bc_constraint 'p 'q
  bct_step_by BorrowCheck.BC.EvalRv.resBorrow (α := ({ name := "p" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "q" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩) 
    (τ_p := (.resLoan none (.resLoan none (.cons "Opt" 1 [] []) (.adt "Opt" [] []) (some (.free { name := "q" })) (.adt "Opt" [] [])) (.resLoan none (.cons "Opt" 1 [] []) (.adt "Opt" [] []) (some (.free { name := "q" })) (.adt "Opt" [] [])) (some (.free { name := "q" })) (.adt "Opt" [] [])))
    (τ_f := (.resLoan none (.resLoan none (.cons "Opt" 1 [] []) (.adt "Opt" [] []) (some (.free { name := "q" })) (.adt "Opt" [] [])) (.resLoan none (.cons "Opt" 1 [] []) (.adt "Opt" [] []) (some (.free { name := "q" })) (.adt "Opt" [] [])) (some (.free { name := "q" })) (.adt "Opt" [] [])))
  t9_show y r1 r2 x
  bc_fresh 's
  bc_fresh 't
  bc_constraint 's 't
  bc_constraint 's 'p
  bct_step_by BorrowCheck.BC.EvalRv.resBorrow (α := ({ name := "s" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "t" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, [.loan]⟩) (τ_p := (.cons "Opt" 1 [] [])) (τ_f := (.adt "Opt" [] []))
  t9_show y r1 r2 x
  bc_fresh 'b
  bc_constraint 's 'b
  k4_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
    with_compat BorrowCheck.BC.Tactics.compat_bot_right rfl (BorrowCheck.BC.Compat.shrBorrow
      (α := some ({ name := "b" } : BorrowCheck.BC.Lifetime)) (β := some ({ name := "b" } : BorrowCheck.BC.Lifetime)) rfl rfl c_Y)
  t9_show y r1 r2 x
  bc_step
  t9_show y r1 r2 x
  fail_if_success bc_end 'b
  all_goals exact h.elim

end BorrowCheck.BL.Corpus.Ledger.K4.Reach
