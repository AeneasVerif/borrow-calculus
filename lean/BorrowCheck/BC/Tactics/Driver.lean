/-
  BorrowCheck.BC.Tactics.Driver — step-by-step borrow-checking tactics

  The goals are weakest preconditions `WPBlock 𝒟 Δ Γ Ω b Q`
  (`BorrowCheck.BC.Proofs.Tactics.WP`): the block `b` is evaluated from the
  lifetime context `Γ` and the environment `Ω`, and its outcomes must satisfy `Q`.

  - `bc_borrow_checks`: reduce `𝒟.BorrowChecks` to one `WPBlock` goal per
    function.
  - `bc_step`, `bc_step with 'α 'β`: evaluate the next statement. The lifetimes
    are those chosen by the borrow rules (loan lifetime `α`, then borrow lifetime
    `β`). The side conditions are proved by `bc_solve`. A `switch` or a `match`
    produces one goal per branch (the branches starting with `abort` are
    closed); `return` checks the conditions of `𝒟 ⊢ f_d ✓`; `loop` takes the
    current state as loop invariant, which every `continue` must re-establish.
  - `bc_run`: `bc_step` until no step applies.
  - Reorganizations before the next statement: `bc_fresh 'α`
    (Reorg-FreshLifetime), `bc_constraint 'α 'β` (Reorg-AddConstraint `α ≤ β`),
    `bc_end 'α …` (Reorg-EndLifetimes), `bc_forget x …` (Reorg-Subtype, turning
    the variables `x …` into `⊥`), `bc_clean` (Reorg-Subtype removing the dead
    loans and borrows, and activating the reserved borrows), `bc_collapse 'α 'β`
    (Reorg-CollapseLifetimes, replacing `α` by the equal lifetime `β`).
  - Joins: `bc_join hint` evaluates the next `if`/`switch`/`match` with every
    branch ending normally reorganized into the state of the hint, from which
    the rest of the block is evaluated once (last goal); `bc_reorg hint`
    reorganizes into the state of the hint; `bc_loop hint` evaluates a `loop`
    with the state of the hint as invariant. A hint
    `with 'a… where 'b <= 'a, … { x : τ, …, @out : τ }` lists the live lifetimes
    besides the frozen ones, the constraints besides those between frozen
    lifetimes, and the variables whose type changes.

  After each step the environment and the lifetime context are normalized
  (computed by evaluation, then proved equal by `rfl`, `simp` or `decide`).

  Nothing here is trusted: the proofs are checked by the kernel.
-/
import Lean
import BorrowCheck.BC.Tactics.Solve
import BorrowCheck.BC.Tactics.Display
import BorrowCheck.BC.Proofs.Tactics.WP
import BorrowCheck.BC.Proofs.Tactics.LftDecide
import BorrowCheck.BC.Syntax.Term
import BorrowCheck.BC.Proofs.Tactics.Join

namespace BorrowCheck.BC.Tactics

open Lean Meta Elab Tactic
open BorrowCheck.BC

/-! ### Normalization of the environment -/

deriving instance ToExpr for IntTy

instance (n : Nat) : ToExpr (BitVec n) where
  toExpr v := mkApp2 (mkConst ``BitVec.ofNat) (toExpr n) (toExpr v.toNat)
  toTypeExpr := mkApp (mkConst ``BitVec) (toExpr n)

deriving instance ToExpr for Literal.Val
deriving instance ToExpr for Literal.Ty
deriving instance ToExpr for SymbolId
deriving instance ToExpr for Lifetime
deriving instance ToExpr for BoundLft
deriving instance ToExpr for LftVar
deriving instance ToExpr for LftVarConstraint
deriving instance ToExpr for LftConstraint
deriving instance ToExpr for Value
deriving instance ToExpr for Env

/-- Evaluate a closed environment. -/
unsafe def evalEnv? (e : Expr) : MetaM (Option Env) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  try
    return some (← evalExpr Env (mkConst ``Env) e)
  catch _ => return none

/-- The arguments `𝒟 Δ Γ Ω b Q` of a `WPBlock` goal. -/
def wpBlockArgs? (g : MVarId) : MetaM (Option (Array Expr)) := do
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``WPBlock 6 then return some ty.getAppArgs else return none

/-- Run a tactic on a single goal, returning the new goals. -/
def runOn (g : MVarId) (tac : Syntax) : TacticM (List MVarId) := do
  setGoals [g]
  evalTactic tac
  getGoals

/-- The elements of a closed finite set, computed by evaluation. -/
unsafe def evalFinset (α : Type) (αe : Expr) (s : Expr) : MetaM (List α) := do
  let m ← evalExpr (Multiset α) (mkApp (mkConst ``Multiset [0]) αe)
    (mkApp2 (mkConst ``Finset.val [0]) αe s)
  return Quot.unquot m

/-- Replace the lifetime context of a `WPBlock` goal by `LftCtx.ofLists` (its
    sets computed by evaluation, and proved equal by `decide`). -/
unsafe def normLftCtx (g : MVarId) : TacticM MVarId := do
  let some args ← wpBlockArgs? g | return g
  let Γ ← instantiateMVars args[2]!
  if Γ.isAppOf ``LftCtx.ofLists || Γ.hasMVar || Γ.hasFVar then return g
  let s ← saveState
  try
    let lftTy := mkConst ``Lifetime
    let sortL := fun (l : List Lifetime) => (l.toArray.qsort (·.name < ·.name)).toList
    let live := sortL (← evalFinset Lifetime lftTy (← mkAppM ``LftCtx.live #[Γ]))
    let frozen := sortL (← evalFinset Lifetime lftTy (← mkAppM ``LftCtx.frozen #[Γ]))
    let cs := (← evalFinset LftConstraint (mkConst ``LftConstraint)
      (← mkAppM ``LftCtx.constraints #[Γ])).toArray.qsort
        (fun c d => c.shorter.name < d.shorter.name ||
          (c.shorter.name == d.shorter.name && c.longer.name < d.longer.name))
    let ofl := mkAppN (mkConst ``LftCtx.ofLists) #[toExpr live, toExpr frozen, toExpr cs.toList]
    let .forallE _ h₁ty b _ ← whnf (← inferType ofl) | throwError "bc: LftCtx.ofLists"
    let h₁ ← mkFreshExprMVar h₁ty
    let .forallE _ h₂ty _ _ ← whnf (b.instantiate1 h₁) | throwError "bc: LftCtx.ofLists"
    let h₂ ← mkFreshExprMVar h₂ty
    for h in [h₁, h₂] do
      unless ← closesWith h.mvarId! (evalTactic (← `(tactic| decide +kernel))) do
        throwError "bc: cannot normalize the lifetime context"
    let Γ' := mkApp2 ofl h₁ h₂
    let heq ← mkFreshExprMVar (← mkEq Γ Γ')
    unless ← closesWith heq.mvarId! (evalTactic (← `(tactic|
        exact lftCtx_eq_ofLists (by decide +kernel) (by decide +kernel) (by decide +kernel)))) do
      throwError "bc: cannot normalize the lifetime context"
    let g' ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN (mkConst ``WPBlock) (args.set! 2 Γ')) (← g.getTag)
    g.assign (← mkAppM ``wpBlock_congr_lftCtx #[heq, g'])
    return g'.mvarId!
  catch _ =>
    s.restore
    return g

/-- Normalize the environment of a `WPBlock` goal (see `normGoal`), after
    rewriting a lifetime context `kill(Γ, Α)` into its computable form. -/
unsafe def normEnv (g : MVarId) : TacticM MVarId := do
  let some args ← wpBlockArgs? g | return g
  let mut g := g
  if args[2]!.isAppOf ``LftCtx.killSet then
    let [g'] ← runOn g (← `(tactic| refine wpBlock_congr_lftCtx (killSet_eq_killSetB _ _) ?_))
      | throwError "bc: cannot rewrite the lifetime context"
    g := g'
  let some args ← wpBlockArgs? g | return g
  let some Ω ← evalEnv? args[3]! | return g
  let Ωe := toExpr Ω
  if Ωe == args[3]! then return g
  g.withContext do
  let lemmas ← simpLemmasFor g
  let s ← saveState
  let h ← mkFreshExprMVar (← mkEq args[3]! Ωe)
  unless ← closesWith h.mvarId! (evalTactic (← `(tactic| first | rfl | simp [$lemmas,*] | simp only [$lemmas,*]))) do
    s.restore
    return g
  let g' ← mkFreshExprSyntheticOpaqueMVar
    (mkAppN (mkConst ``WPBlock) (args.set! 3 Ωe)) (← g.getTag)
  g.assign (← mkAppM ``wpBlock_congr_env #[h, g'])
  return g'.mvarId!

/-- Replace the environment of a `WPBlock` goal by its normal form (computed by
    evaluation, and proved equal by `rfl` or by `simp` with the equations of the
    BC functions), and its lifetime context by `LftCtx.ofLists` (`normLftCtx`). -/
unsafe def normGoal (g : MVarId) : TacticM MVarId := do
  normLftCtx (← normEnv g)

/-! ### Postconditions and side conditions -/

def isPost (ty : Expr) : Bool :=
  ty.isAppOf ``SeqPost || ty.isAppOf ``FunPost || ty.isAppOf ``LoopPost ||
    ty.isAppOf ``WPBlock

mutual

/-- Continue after a statement: the rest of the block after a successful
    outcome, or the final conditions. Returns the remaining `WPBlock` goals. -/
unsafe def post (g : MVarId) : TacticM (List MVarId) := do
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``SeqPost 5 then
    let r := ty.appArg!.getAppArgs[0]!
    let gs ← if r.isConstOf ``Result.unit then
        runOn g (← `(tactic| rw [SeqPost.unit]))
      else
        runOn g (← `(tactic| rw [SeqPost.of_ne_unit (by decide)]))
    let mut out := []
    for g' in gs do out := out ++ (← post g')
    return out
  if ty.isAppOfArity ``LoopPost 6 then
    let r ← whnfD ty.appArg!.getAppArgs[0]!
    let lem : Term ←
      if r.isConstOf ``Result.return then `(loopPost_return)
      else if r.isAppOf ``Result.break then
        if (← evalExpr Nat (mkConst ``Nat) r.appArg!) == 0 then `(loopPost_break_zero)
        else `(loopPost_break_succ)
      else if r.isAppOf ``Result.continue then
        if (← evalExpr Nat (mkConst ``Nat) r.appArg!) == 0 then `(loopPost_continue_zero)
        else `(loopPost_continue_succ)
      else throwError "bc: a loop body cannot terminate normally"
    let gs ← runOn g (← `(tactic| apply $lem))
    return ← sides gs
  if ty.isAppOfArity ``JoinPost 4 then
    let r := ty.appArg!.getAppArgs[0]!
    unless r.isConstOf ``Result.unit do
      let gs ← runOn g (← `(tactic| rw [JoinPost.of_ne_unit (by decide)]))
      let mut out := []
      for g' in gs do out := out ++ (← post g')
      return out
    return [g]
  if ty.isAppOfArity ``FunPost 4 then
    for g' in ← runOn g (← `(tactic| simp only [FunPost])) do
      solveTop g'
    return []
  if ty.isAppOfArity ``WPBlock 6 then return [← normGoal g]
  return [g]

/-- Prove the side conditions among `gs` and continue with the postconditions. -/
unsafe def sides (gs : List MVarId) : TacticM (List MVarId) := do
  let mut posts := #[]
  for g in gs do
    if ← g.isAssigned then continue
    let ty ← instantiateMVars (← g.getType)
    unless ← isProp ty do continue
    if isPost ty then posts := posts.push g else solveTop g
  let mut out := []
  for g in posts do out := out ++ (← post g)
  return out

end

/-- Split `∀ k b, (ofList l)[k]? = some b → P k b` into one goal per branch. -/
unsafe def splitBranches (g : MVarId) : TacticM (List MVarId) := do
  let [g] ← runOn g (← `(tactic| apply forall_ofList_intro))
    | throwError "bc_step: cannot split the branches"
  let mut g := g
  let mut out := #[]
  let mut finished := false
  while !finished do
    let s ← saveState
    let isNil ← try
        let gs ← runOn g (← `(tactic| exact forall_mem_nil_intro))
        pure gs.isEmpty
      catch _ =>
        s.restore
        pure false
    if isNil then
      finished := true
    else
      match ← runOn g (← `(tactic| apply forall_mem_cons_intro)) with
      | [ha, hl] =>
        let ty ← instantiateMVars (← ha.getType)
        out := out.push (← ha.replaceTargetDefEq ty.headBeta)
        g := hl
      | _ => throwError "bc_step: cannot split the branches"
  return out.toList

/-! ### Steps -/

/-- A lifetime `'a`, as a term. -/
def lftTerm (stx : Syntax) : TacticM Term := do
  let name := stx[1].getId.toString (escape := false)
  `(({ name := $(quote name) } : Lifetime))

/-- Evaluate an assignment's rvalue with explicit borrow lifetimes. -/
unsafe def rvWith (g : MVarId) (lfts : Array Term) : TacticM Unit := do
  let rules : List Term ← match lfts with
    | #[α, β] => pure [← `(EvalRv.mutBorrow (α := $α) (β := $β)),
        ← `(EvalRv.shrBorrowFresh (α := $α) (β := $β)),
        ← `(EvalRv.shrBorrowBorrow (α := $α) (β := $β)),
        ← `(EvalRv.shrBorrowLoan (α := $α) (β := $β)),
        ← `(EvalRv.resBorrow (α := $α) (β := $β))]
    | _ => throwError "bc_step: `with` takes the loan and the borrow lifetimes"
  let mut msgs : Array MessageData := #[]
  for r in rules do
    let s ← saveState
    try
      let gs ← runOn g (← `(tactic| apply $r))
      for g' in gs do
        if ← g'.isAssigned then continue
        if ← isProp (← g'.getType) then solveTop g'
      return
    catch e =>
      msgs := msgs.push m!"{r}: {e.toMessageData}"
      s.restore
  throwError "bc_step: no borrow rule applies with these lifetimes:{indentD (MessageData.joinSep msgs.toList "\n")}"

/-- `Ω` with the variables `xs` set to `⊥`. -/
def Env.forget (Ω : Env) (xs : List String) : Env :=
  ⟨Ω.bindings.map fun (x, τ) =>
    match τ with
    | .bot _ => (x, τ)
    | _ => if xs.contains x then (x, .bot τ) else (x, τ)⟩

/-- Remove the dead loans (`⌊∅ mut τ⌋ ↦ τ`, `⌊∅ τ⌋ ↦ τ`), turn the dead
    borrows into `⊥`, and activate the reserved borrows and loans whose
    activation lifetime is dead. -/
partial def Value.clean : Value → Value
  | .mutLoan none τ => Value.clean τ
  | .shrLoan none τ => Value.clean τ
  | .mutBorrow none τ_p τ_c => .bot (.mutBorrow none τ_p τ_c)
  | .shrBorrow none τ => .bot (.shrBorrow none τ)
  | .resBorrow none τ_p β τ_f => .mutBorrow β τ_f τ_p
  | .resLoan none _ _ β τ_f => .mutLoan β τ_f
  | .tuple τs => .tuple (τs.map Value.clean)
  | .box τ => .box (Value.clean τ)
  | .mutBorrow α τ_p τ_c => .mutBorrow α τ_p (Value.clean τ_c)
  | .shrBorrow α τ => .shrBorrow α (Value.clean τ)
  | .mutLoan α τ => .mutLoan α (Value.clean τ)
  | .shrLoan α τ => .shrLoan α (Value.clean τ)
  | .cons T n τs υs => .cons T n τs (υs.map Value.clean)
  | τ => τ

def Env.clean (Ω : Env) : Env := ⟨Ω.bindings.map fun (x, τ) => (x, Value.clean τ)⟩

/-- `Ω` with every variable but the output variable set to `⊥` (the implicit
    drops before a `return`). -/
def Env.forgetAll (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun (x, τ) =>
    match τ with
    | .bot _ => (x, τ)
    | _ => if x == outVar then (x, τ) else (x, .bot τ)⟩

/-- Reorg-Subtype to the environment `f Ω`. -/
unsafe def subtypeTo (f : Env → Env) : TacticM Unit := do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let some args ← wpBlockArgs? g | throwError "bc: not a block evaluation goal"
  let some Ω ← evalEnv? args[3]! | throwError "bc: cannot evaluate the environment"
  let Ω' ← g.withContext (Term.exprToSyntax (toExpr (f Ω)))
  let gs ← runOn g (← `(tactic|
    refine wpBlock_directReorg (Ω' := $Ω') (DirectReorg.subtype rfl ?_ ?_) ?_))
  match gs with
  | [hsub, hvalid, hwp] =>
    solveTop hsub
    solveTop hvalid
    let g ← normGoal hwp
    setGoals (g :: rest)
  | _ => throwError "bc: unexpected goals"

/-- Close the branches that start with `abort` (they have no outcome). -/
unsafe def closeAborts (gs : List MVarId) : TacticM (List MVarId) := do
  let mut out := []
  for g in gs do
    let mut closed := false
    if let some args ← wpBlockArgs? g then
      let b ← whnfD args[4]!
      if b.isAppOf ``List.cons then
        if (← whnfD b.getAppArgs[1]!).isConstOf ``Statement.abort then
          let s ← saveState
          try
            let gs' ← runOn g (← `(tactic|
              exact wpBlock_cons Relation.ReflTransGen.refl wpStmt_abort))
            closed := gs'.isEmpty
          catch _ => s.restore
    unless closed do out := out ++ [g]
  return out

/-! ### Joins -/

/-- The lifetimes, frozen lifetimes and constraints of a closed lifetime context. -/
unsafe def evalLftCtx (Γ : Expr) :
    MetaM (List Lifetime × List Lifetime × List LftConstraint) := do
  let lftTy := mkConst ``Lifetime
  let live ← evalFinset Lifetime lftTy (← mkAppM ``LftCtx.live #[Γ])
  let frozen ← evalFinset Lifetime lftTy (← mkAppM ``LftCtx.frozen #[Γ])
  let cs ← evalFinset LftConstraint (mkConst ``LftConstraint)
    (← mkAppM ``LftCtx.constraints #[Γ])
  return (live, frozen, cs)

def sortLfts (l : List Lifetime) : List Lifetime :=
  (l.toArray.qsort (·.name < ·.name)).toList.eraseDups

def sortCs (l : List LftConstraint) : List LftConstraint :=
  (l.toArray.qsort (fun c d => c.shorter.name < d.shorter.name ||
    (c.shorter.name == d.shorter.name && c.longer.name < d.longer.name))).toList.eraseDups

/-- `LftCtx.ofLists live frozen cs`, its two proof obligations closed by the
    kernel. -/
unsafe def mkOfLists (live frozen : List Lifetime) (cs : List LftConstraint) :
    TacticM Expr := do
  let ofl := mkAppN (mkConst ``LftCtx.ofLists) #[toExpr live, toExpr frozen, toExpr cs]
  let .forallE _ h₁ty b _ ← whnf (← inferType ofl) | throwError "bc: LftCtx.ofLists"
  let h₁ ← mkFreshExprMVar h₁ty
  let .forallE _ h₂ty _ _ ← whnf (b.instantiate1 h₁) | throwError "bc: LftCtx.ofLists"
  let h₂ ← mkFreshExprMVar h₂ty
  for h in [h₁, h₂] do
    unless ← closesWith h.mvarId! (evalTactic (← `(tactic| decide +kernel))) do
      throwError "bc: the constraints of the join mention lifetimes which are not live"
  return mkApp2 ofl h₁ h₂

/-- The name of a lifetime `'a` (`lftP`). -/
def lftName (stx : Syntax) : String := stx[1].getId.toString (escape := false)

/-- A type of a hint, elaborated with the declarations `table` of the crate of the
    goal, and evaluated. -/
unsafe def evalHintTy (table : BorrowCheck.BC.Syntax.Table) (stx : Syntax) : TacticM Value := do
  let t ← BorrowCheck.BC.Syntax.runTerm stx (BorrowCheck.BC.Syntax.trTy stx) table
  let e ← Term.elabTerm t (some (mkConst ``Value))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  evalExpr Value (mkConst ``Value) e

/-- A variable of a hint: a local or an input `x`, or the output `@out`. -/
syntax bcHintVar := ident <|> ("@" noWs &"out")

/-- The name of a variable of a hint (`bcHintVar`). -/
def hintVarName (stx : Syntax) : String :=
  if stx[0].isIdent then stx[0].getId.toString (escape := false) else outVar

/-- The state `(Γ_j, Ω_j)` described by a hint
    `with 'a… where 'b <= 'a, … { x : τ, … }` from the state of the goal `g`: `Γ_j`
    has the frozen lifetimes of the goal and the lifetimes `'a…` live, the
    constraints of the goal between frozen lifetimes and the constraints of the
    hint; `Ω_j` is the environment of the goal, with the variables `x…` at the
    types `τ…`. -/
unsafe def joinState (g : MVarId) (hint : Syntax) : TacticM (Expr × Expr) := g.withContext do
  let some args ← wpBlockArgs? g | throwError "bc: not a block evaluation goal"
  let (_, frozen, cs) ← evalLftCtx (← instantiateMVars args[2]!)
  let some Ω ← evalEnv? args[3]! | throwError "bc: cannot evaluate the environment"
  -- `hint`: [with?, where?, env?]
  let names := if hint[0].getNumArgs == 0 then #[] else hint[0][1].getArgs.map lftName
  let userCs : Array LftConstraint :=
    if hint[1].getNumArgs == 0 then #[]
    else hint[1][1].getSepArgs.map fun c => ⟨⟨lftName c[0]⟩, ⟨lftName c[2]⟩⟩
  let live := sortLfts (frozen ++ names.toList.map (⟨·⟩))
  let cs' := sortCs (cs.filter (fun c => frozen.contains c.shorter && frozen.contains c.longer) ++
    userCs.toList)
  let Γj ← mkOfLists live (sortLfts frozen) cs'
  let mut bindings := Ω.bindings
  let table ← try
      pure (BorrowCheck.BC.Syntax.Print.tableOf
        (← BorrowCheck.BC.Syntax.Print.Decode.crateOf (← instantiateMVars args[0]!)))
    catch _ => pure {}
  if hint[2].getNumArgs != 0 then
    for e in hint[2][1].getSepArgs do
      let x := hintVarName e[0]
      unless bindings.any (fun p => p.fst == x) do throwErrorAt e[0] "bc: unknown variable '{x}'"
      let τ ← evalHintTy table e[2]
      bindings := bindings.map fun (y, τ') => if y == x then (y, τ) else (y, τ')
  return (Γj, toExpr (Env.mk bindings))

/-- Reorganize the state of the `WPBlock` goal `g` into `(Γ_j, Ω_j)`: create the
    missing lifetimes (Reorg-FreshLifetime) and constraints
    (Reorg-AddConstraint), switch to `Γ_j` (Reorg-Equiv), then to `Ω_j`
    (Reorg-Subtype). Returns the goal in the state `(Γ_j, Ω_j)`. -/
unsafe def reorgTo (g : MVarId) (Γj Ωj : Expr) : TacticM MVarId := do
  let mut g := g
  let some args ← wpBlockArgs? g | throwError "bc: not a block evaluation goal"
  let (liveB, _, csB) ← evalLftCtx (← instantiateMVars args[2]!)
  let (liveJ, _, csJ) ← evalLftCtx Γj
  let extra := liveB.filter (!liveJ.contains ·)
  unless extra.isEmpty do
    throwError "bc: end the lifetimes {extra.map (·.name)} before the join"
  for α in liveJ.filter (!liveB.contains ·) do
    let a ← `(({ name := $(quote α.name) } : Lifetime))
    let [g'] ← runOn g (← `(tactic|
        refine wpBlock_directReorg (DirectReorg.freshLifetime (α := $a)
          (by simp only [LftCtx.fresh]; decide +kernel) rfl rfl) ?_))
      | throwError "bc: cannot create the lifetime '{α.name}"
    g := g'
  for c in csJ.filter (!csB.contains ·) do
    let a ← `(({ name := $(quote c.shorter.name) } : Lifetime))
    let b ← `(({ name := $(quote c.longer.name) } : Lifetime))
    let [g'] ← runOn g (← `(tactic|
        refine wpBlock_directReorg (DirectReorg.addConstraint (α := $a) (β := $b)
          (by simp only [LftLive]; decide +kernel) (by simp only [LftLive]; decide +kernel)
          rfl rfl) ?_))
      | throwError "bc: cannot add the constraint '{c.longer.name}: '{c.shorter.name}"
    g := g'
  let Γs ← g.withContext (Term.exprToSyntax Γj)
  let [g'] ← runOn g (← `(tactic|
      refine wpBlock_directReorg (DirectReorg.equiv (Γ' := $Γs)
        (lftCtx_le_of_lftLeB (by decide +kernel) (by decide +kernel) (by decide +kernel))
        (lftCtx_le_of_lftLeB (by decide +kernel) (by decide +kernel) (by decide +kernel))
        rfl) ?_))
    | throwError "bc: the lifetime context is not equivalent to the one of the join"
  g := g'
  let Ωs ← g.withContext (Term.exprToSyntax Ωj)
  match ← runOn g (← `(tactic|
      refine wpBlock_directReorg (Ω' := $Ωs) (DirectReorg.subtype rfl ?_ ?_) ?_)) with
  | [hsub, hvalid, hwp] =>
    solveTop hsub
    solveTop hvalid
    return hwp
  | _ => throwError "bc: unexpected goals"

/-- End a branch at its join (the goal has the postcondition `JoinPost Γ_j Ω_j _`). -/
unsafe def rejoin (g : MVarId) : TacticM Unit := do
  let some args ← wpBlockArgs? g | throwError "bc: not a block evaluation goal"
  let Q ← instantiateMVars args[5]!
  let Γj := Q.getAppArgs[0]!
  let Ωj := Q.getAppArgs[1]!
  let g ← reorgTo g Γj Ωj
  let gs ← runOn g (← `(tactic| exact wpBlock_nil Relation.ReflTransGen.refl (JoinPost.unit rfl rfl)))
  unless gs.isEmpty do throwError "bc: cannot close the branch at the join"

/-- Evaluate the statement of the `WPStmt` goal `g`; returns the remaining
    block-evaluation goals (continuations, branches). -/
unsafe def stmtStep (g : MVarId) (lfts : Array Term) : TacticM (List MVarId) := do
  let mut newGoals : List MVarId := []
  let ty ← instantiateMVars (← g.getType)
  let s ← whnfD ty.getAppArgs[4]!
  let some c := s.getAppFn.constName? | throwError "bc_step: unknown statement"
  unless lfts.isEmpty || c == ``Statement.assign do
    throwError "bc_step: `with` applies to an assignment only"
  if c == ``Statement.assign then
    let gs ← runOn g (← `(tactic| apply wpStmt_assign))
    if !lfts.isEmpty then
      rvWith gs.head! lfts
    newGoals ← sides gs
  else if c == ``Statement.call then
    newGoals ← sides (← runOn g (← `(tactic| apply wpStmt_call')))
  else if c == ``Statement.loop then
    -- the invariant: the current lifetime context and environment
    newGoals ← sides (← runOn g (← `(tactic| apply wpStmt_loop_here)))
  else if c == ``Statement.return then
    newGoals ← sides (← runOn g (← `(tactic| apply wpStmt_return)))
  else if c == ``Statement.nop then
    newGoals ← sides (← runOn g (← `(tactic| apply wpStmt_nop)))
  else if c == ``Statement.abort then
    newGoals ← sides (← runOn g (← `(tactic| apply wpStmt_abort)))
  else if c == ``Statement.break then
    newGoals ← sides (← runOn g (← `(tactic| apply wpStmt_break)))
  else if c == ``Statement.continue then
    newGoals ← sides (← runOn g (← `(tactic| apply wpStmt_continue)))
  else if c == ``Statement.free then
    newGoals ← sides (← runOn g (← `(tactic| apply wpStmt_free)))
  else if c == ``Statement.switch then
    match ← runOn g (← `(tactic| apply wpStmt_switch)) with
    | hacc :: hlit :: hcover :: hbranches :: hfallback :: _ =>
      solveTop hacc
      solveTop hlit
      let fb := s.getAppArgs[2]!
      if fb.isAppOf ``Option.none then
        let _ ← runOn hcover (← `(tactic|
          exact fun _ => cover_bool (by decide +kernel) (by decide +kernel)))
      else
        let _ ← runOn hcover (← `(tactic| intro h; cases h))
      let branches ← splitBranches hbranches
      let fbGoals ← runOn hfallback (← `(tactic| intro b h; cases h))
      for bg in branches ++ fbGoals do
        newGoals := newGoals ++ (← closeAborts (← post bg))
    | _ => throwError "bc_step: unexpected goals for a switch"
  else if c == ``Statement.match then
    let s' ← saveState
    let viaCons ← try
        match ← runOn g (← `(tactic| apply wpStmt_matchCons)) with
        | hacc :: hb :: hbranch :: _ =>
          solveTop hacc
          solveTop hb
          pure (some (← post hbranch))
        | _ => pure none
      catch _ => pure none
    match viaCons with
    | some gs => newGoals ← closeAborts gs
    | none =>
      s'.restore
      match ← runOn g (← `(tactic| apply wpStmt_matchAdt')) with
      | hacc :: hdecl :: hlt :: hcover :: hbranches :: _ =>
        solveTop hacc
        solveTop hdecl
        let _ ← runOn hlt (← `(tactic| decide +kernel))
        let _ ← runOn hcover (← `(tactic| decide +kernel))
        for bg in ← splitBranches hbranches do
          let gs ← runOn bg (← `(tactic| refine ⟨?_, ?_, ?_⟩))
          let mut hw? := none
          let mut hbr? := none
          for g' in gs do
            let ty ← instantiateMVars (← g'.getType)
            if ty.isAppOf ``EnvWrite then hw? := some g'
            else if ty.isAppOf ``WPBlock then hbr? := some g'
            -- the environment of the branch is computed by the write
            else g'.setKind .natural
          match hw?, hbr? with
          | some hw, some hbr =>
            solveTop hw
            newGoals := newGoals ++ (← closeAborts (← post (← normGoal hbr)))
          | _, _ => throwError "bc_step: unexpected goals for a branch"
      | _ => throwError "bc_step: unexpected goals for a match"
  else
    throwError "bc_step: unsupported statement {c}"
  return newGoals

/-- Evaluate the next statement of the main `WPBlock` goal. -/
unsafe def step (lfts : Array Term) : TacticM Unit := do
  -- before a `return`, drop the inputs and locals
  if let some args ← wpBlockArgs? (← getMainGoal) then
    let b ← whnfD args[4]!
    if b.isAppOf ``List.cons then
      if (← whnfD b.getAppArgs[1]!).isConstOf ``Statement.return then
        if let some Ω ← evalEnv? args[3]! then
          if (Env.forgetAll Ω).bindings.length > 0 &&
              toExpr (Env.forgetAll Ω) != toExpr Ω then
            let s ← saveState
            try subtypeTo Env.forgetAll catch _ => s.restore
  let g ← getMainGoal
  let rest ← getUnsolvedGoals
  let some args ← wpBlockArgs? g | throwError "bc_step: not a block evaluation goal"
  let b ← whnfD args[4]!
  let mut newGoals : List MVarId := []
  if b.isAppOf ``List.nil && (← instantiateMVars args[5]!).isAppOf ``JoinPost then
    unless lfts.isEmpty do throwError "bc_step: `with` applies to an assignment only"
    rejoin g
  else if b.isAppOf ``List.nil then
    unless lfts.isEmpty do throwError "bc_step: `with` applies to an assignment only"
    newGoals ← sides (← runOn g (← `(tactic| apply wpBlock_nil Relation.ReflTransGen.refl)))
  else
    let [g] ← runOn g (← `(tactic| apply wpBlock_cons Relation.ReflTransGen.refl))
      | throwError "bc_step: unexpected goals"
    newGoals ← stmtStep g lfts
  setGoals (newGoals ++ rest.tail)

syntax (name := bcStep) "bc_step" (&" with" (ppSpace BorrowCheck.BC.Syntax.lftP)+)? : tactic

@[tactic bcStep] unsafe def evalBcStep : Tactic := fun stx => do
  let lfts ← if stx[1].getNumArgs == 0 then pure #[] else stx[1][1].getArgs.mapM lftTerm
  step lfts

/-- `bc_run`: evaluate statements until a step fails or no block goal is left. -/
elab "bc_run" : tactic => do
  let mut go := true
  while go do
    let gs ← getGoals
    match gs.head? with
    | none => go := false
    | some g =>
      if (← wpBlockArgs? g).isNone then
        go := false
      else
        let s ← saveState
        try
          evalTactic (← `(tactic| bc_step))
        catch _ =>
          s.restore
          go := false

/-! ### Join hints -/

/-- A state: `with 'a…` the live lifetimes besides the frozen ones,
    `where 'b <= 'a, …` the constraints besides those between frozen lifetimes,
    `{ x : τ, … }` the variables whose type changes (`@out` for the output). -/
syntax bcStateHint := (&" with" (ppSpace BorrowCheck.BC.Syntax.lftP)+)?
  (&" where" BorrowCheck.BC.Syntax.bcLftConstraint,+)?
  (" {" (bcHintVar " : " bc_ty),* "}")?

/-- `bc_join hint`: evaluate the next statement (`if`, `switch`, `match`) with a
    join: every branch ending normally is reorganized into the state of the hint,
    from which the rest of the block is evaluated once. -/
syntax (name := bcJoin) "bc_join" bcStateHint : tactic

@[tactic bcJoin] unsafe def evalBcJoin : Tactic := fun stx => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let (Γj, Ωj) ← joinState g stx[1]
  let Γs ← g.withContext (Term.exprToSyntax Γj)
  let Ωs ← g.withContext (Term.exprToSyntax Ωj)
  match ← runOn g (← `(tactic| refine wpBlock_join (Γ_j := $Γs) (Ω_j := $Ωs) ?_ ?_)) with
  | [hs, hrest] =>
    let branches ← stmtStep hs #[]
    setGoals (branches ++ [← normGoal hrest] ++ rest)
  | _ => throwError "bc_join: unexpected goals"

/-- `bc_reorg hint`: reorganize the current state into the state of the hint. -/
syntax (name := bcReorg) "bc_reorg" bcStateHint : tactic

@[tactic bcReorg] unsafe def evalBcReorg : Tactic := fun stx => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let (Γj, Ωj) ← joinState g stx[1]
  let g' ← reorgTo g Γj Ωj
  setGoals (g' :: rest)

/-- `bc_loop hint`: evaluate the next statement, a `loop`, with the state of the
    hint as loop invariant (the current state is first reorganized into it). -/
syntax (name := bcLoop) "bc_loop" bcStateHint : tactic

@[tactic bcLoop] unsafe def evalBcLoop : Tactic := fun stx => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let (Γj, Ωj) ← joinState g stx[1]
  let g' ← reorgTo g Γj Ωj
  setGoals (g' :: rest)
  step #[]

/-! ### Reorganizations -/

elab "bc_fresh " α:BorrowCheck.BC.Syntax.lftP : tactic => do
  let a ← lftTerm α
  evalTactic (← `(tactic|
    refine wpBlock_directReorg (DirectReorg.freshLifetime (α := $a)
      (by simp only [LftCtx.fresh]; decide +kernel) rfl rfl) ?_))

elab "bc_constraint " α:BorrowCheck.BC.Syntax.lftP β:BorrowCheck.BC.Syntax.lftP : tactic => do
  let a ← lftTerm α
  let b ← lftTerm β
  evalTactic (← `(tactic|
    refine wpBlock_directReorg (DirectReorg.addConstraint (α := $a) (β := $b)
      (by simp only [LftLive]; decide +kernel) (by simp only [LftLive]; decide +kernel)
      rfl rfl) ?_))

/-- `bc_collapse 'α 'β`: Reorg-CollapseLifetimes, replacing `α` by `β` in the
    lifetime context and the environment (`α` and `β` must be equal in the
    current context, and `α` must not be frozen). -/
syntax (name := bcCollapse) "bc_collapse " BorrowCheck.BC.Syntax.lftP BorrowCheck.BC.Syntax.lftP :
  tactic

@[tactic bcCollapse] unsafe def evalBcCollapse : Tactic := fun stx => do
  let a ← lftTerm stx[1]
  let b ← lftTerm stx[2]
  let rest := (← getUnsolvedGoals).tail
  let gs ← runOn (← getMainGoal) (← `(tactic|
    refine wpBlock_directReorg
      (DirectReorg.collapseLifetimes (σ := fun x => if x = $a then $b else x) (α := $a) (β := $b)
        (by exact if_pos rfl)
        ⟨by rw [lftLe_iff_lftLeB]; decide +kernel, by rw [lftLe_iff_lftLeB]; decide +kernel⟩
        (by decide +kernel)
        (fun _ h => if_neg h) rfl rfl) ?_))
  let [g] := gs | throwError "bc_collapse: unexpected goals"
  setGoals ((← normGoal g) :: rest)

syntax (name := bcEnd) "bc_end" (ppSpace BorrowCheck.BC.Syntax.lftP)+ : tactic

@[tactic bcEnd] unsafe def evalBcEnd : Tactic := fun stx => do
  let lfts ← stx[1].getArgs.mapM lftTerm
  let rest := (← getUnsolvedGoals).tail
  let gs ← runOn (← getMainGoal) (← `(tactic|
    apply wpBlock_directReorg (DirectReorg.endLifetimes (Alpha := List.toFinset [$lfts,*])
      ?_ ?_ ?_ rfl)))
  let gs ← gs.filterM fun g => return !(← g.isAssigned)
  let find (c : Name) : TacticM MVarId := do
    for g in gs do
      if (← instantiateMVars (← g.getType)).isAppOf c then return g
    throwError "bc_end: missing goal {c}"
  let hctx ← find ``EndableLifetimeCtx
  let hendable ← find ``Endable
  let hend ← find ``Env.EndLifetimes
  let hwp ← find ``WPBlock
  let _ ← runOn hctx (← `(tactic|
    simp only [EndableLifetimeCtx, killSet_eq_killSetB, lftDead_iff]; decide +kernel))
  let [hend] ← runOn hend (← `(tactic| rw [killSet_eq_killSetB]))
    | throwError "bc_end: cannot rewrite the lifetime context"
  solveTop hend
  let [hendable] ← runOn hendable (← `(tactic| rw [killSet_eq_killSetB]))
    | throwError "bc_end: cannot rewrite the lifetime context"
  solveTop hendable
  let g ← normGoal hwp
  setGoals (g :: rest)

syntax (name := bcForget) "bc_forget" (ppSpace colGt ident)+ : tactic

@[tactic bcForget] unsafe def evalBcForget : Tactic := fun stx => do
  let xs := stx[1].getArgs.toList.map fun x => x.getId.toString (escape := false)
  subtypeTo (Env.forget · xs)

/-- `bc_clean`: Reorg-Subtype removing the dead loans, forgetting the dead
    borrows, and activating the reserved borrows and loans whose activation
    lifetime is dead. -/
elab "bc_clean" : tactic => unsafe subtypeTo Env.clean

/-! ### Functions -/

/-- Split `∀ x ∈ [a, b, …], P x` into the goals `P a`, `P b`, …. -/
def splitMem (g : MVarId) : TacticM (List MVarId) := do
  let mut g := g
  let mut out := #[]
  let mut go := true
  while go do
    let s ← saveState
    let isNil ← try
        pure (← runOn g (← `(tactic| exact forall_mem_nil_intro))).isEmpty
      catch _ =>
        s.restore
        pure false
    if isNil then
      go := false
    else
      match ← runOn g (← `(tactic| apply forall_mem_cons_intro)) with
      | [ha, hl] =>
        let ty ← instantiateMVars (← ha.getType)
        out := out.push (← ha.replaceTargetDefEq ty.headBeta)
        g := hl
      | _ => throwError "bc: cannot enumerate the declarations"
  return out.toList

/-- `bc_borrow_checks`: reduce `𝒟.BorrowChecks` to one block-evaluation goal per
    function, in the order of the declarations. -/
elab "bc_borrow_checks" : tactic => do
  let [g] ← runOn (← getMainGoal) (← `(tactic| apply declCtx_borrowChecks_of))
    | throwError "bc_borrow_checks: unexpected goals"
  let mut out := #[]
  for g in ← splitMem g do
    out := out ++ (← runOn g (← `(tactic|
      (intro hwf
       refine borrowChecks_of_wp' hwf (by decide +kernel) ?_)))).toArray
  setGoals out.toList

end BorrowCheck.BC.Tactics
