/-
  BorrowCheck.BC.Tactics.Solve — a generic solver for the BC judgements

  `bc_solve` proves a goal built from the BC judgements (`Compat`,
  `Forgettable`, `EnvAccess`, `EnvWrite`, `EvalOp`, `Value.WellFormed`, …) on
  concrete arguments, by a depth-first search over their constructors. The
  equality premises the rules are stated with (`v = .box τ`) are closed by
  unification, which also computes the outputs of the judgements (the type read
  by an access, the environment produced by a write). Quantifiers over concrete
  lists are split, and the remaining leaves are closed by `decide` or by `simp`
  with the equations of the BC functions and the definitions of the crate. A
  few rules are replaced by derived rules better suited to the search
  (`skippedCtors`, `extraRules`): operands of tuples and constructors are
  evaluated one by one, and field types are written out.

  Nothing here is trusted: the proofs are checked by the kernel.
-/
import Lean
import BorrowCheck.BC
import BorrowCheck.BC.Proofs.Tactics.Lemmas
import BorrowCheck.BC.Proofs.Tactics.LftDecide
import BorrowCheck.BC.Tactics.Trace

namespace BorrowCheck.BC.Tactics

open Lean Meta Elab Tactic
open BorrowCheck.BC

/-- Constructors the search never tries: transitivity, symmetry and the
    subtyping step of `Forgettable` make it loop, `LftLe` has a dedicated
    procedure, `Op-Tuple`/`Op-Cons` are replaced by derived rules evaluating
    the operands one by one, and `Compat-Cons-Adt` by a derived rule with the
    field types written out. -/
def skippedCtors : List Name :=
  [``Compat.symm, ``Compat.trans, ``SubtypeM.transRule, ``Forgettable.subtype,
   ``LftLe.trans, ``LftLe.assum, ``EvalOp.tuple, ``EvalOp.cons, ``Compat.consAdt]

/-- Derived rules tried after the constructors of a judgement. -/
def extraRules : List (Name × List Name) :=
  [(``Compat, [``compat_bot_right, ``compat_mutLoan_right, ``compat_shrLoan_right,
     ``compat_symbolic_right, ``compat_literalValue_right, ``compat_consAdt',
     ``compat_consAdt_right']),
   (``EvalOp, [``evalOp_tuple_nil, ``evalOp_tuple_cons, ``evalOp_cons'])]

/-- Constructors tried after the other constructors of their judgement: the
    access to a place stops at a loan (`PlaceProj-Base`) only if it cannot enter
    it, so that a borrow or a read of a loaned place reaches its content. -/
def lateCtors : List Name := [``Access.base]

/-- Lemmas splitting the quantifiers over concrete lists of the rule premises. -/
def splitLemmas : List Name :=
  [``forall_mem_nil_intro, ``forall_mem_cons_intro,
   ``forall_lt_zero_intro, ``forall_lt_succ_intro,
   ``forall_lt_zero_intro', ``forall_lt_succ_intro',
   ``forall_getElem?_nil_intro, ``forall_getElem?_cons_intro,
   ``forall_pair_mem_nil_intro, ``forall_pair_mem_cons_intro]

/-- The equations used to normalize the arguments of a judgement (BC functions
    defined by well-founded recursion do not reduce by unification). -/
def normLemmas : List Name :=
  [``Value.allLifetimes, ``Value.lifetimes, ``Value.symbols, ``Value.typeVars,
   ``Value.tyvars, ``Value.substDecl, ``TypeDecl.fieldTypes, ``Value.substFunDecl,
   ``Value.noEmptyLifetime, ``Value.substLifetimes, ``Env.substLifetimes,
   ``Value.openBody, ``Value.openLft, ``Value.closeBody, ``Value.closeLft, ``Value.shiftLft,
   ``Value.Closed, ``Value.ClosedIn, ``Values.allLifetimes, ``Literal.Val.ty, ``Literal.Val.toType,
   ``FunDecl.binders, ``TypeDecl.default, ``List.findIdx?_cons, ``List.findIdx?_nil, ``outVar,
   ``LftVar.rename, ``FunDecl.env, ``Env.update,
   ``Block.typeVars, ``Statement.typeVars, ``Statement.typeVarsLitBranches,
   ``Statement.typeVarsCtorBranches, ``Statement.typeVarsFallback, ``Operand.typeVars,
   ``Rvalue.typeVars, ``Block.symbols, ``Statement.symbols, ``Statement.symbolsLitBranches,
   ``Statement.symbolsCtorBranches, ``Statement.symbolsFallback, ``Rvalue.symbols,
   ``TypeDecl.tyArg, ``TypeDecl.lftArg, ``TypeDecl.substLftVar, ``TypeDecl.ctor,
   ``Constructor.types, ``LftVar.toFree?, ``LftVar.freeLifetimes, ``LftVar.ofOpt,
   ``LftVarConstraint.lifetimes, ``TypeDecl.boundTypeVars, ``TypeDecl.boundLifetimes,
   ``TypeDecl.tyVarCtx, ``TypeDecl.tyVarCtxMove, ``TypeDecl.tyVarCtxCopy, ``FunDecl.tyVarCtx,
   ``Set.mem_ofPred_eq, ``Set.mem_union, ``TyVarForget, ``TyVarMove, ``TyVarCopy,
   ``typeVarsLitBranches_ofList, ``typeVarsCtorBranches_ofList,
   ``symbolsLitBranches_ofList, ``symbolsCtorBranches_ofList]

/-- Lemmas computing on concrete lists and options, used with `normLemmas` when
    rewriting a goal that still contains unknowns (`simp only`). -/
def listLemmas : List Name :=
  [``List.map_cons, ``List.map_nil, ``List.getElem?_cons_zero, ``List.getElem?_cons_succ,
   ``List.getElem_cons_zero, ``List.getElem_cons_succ, ``Option.getD_some,
   ``List.length_cons, ``List.length_nil]

/-- The failure reached at the smallest remaining depth: the most precise
    explanation of a failed search. -/
initialize deepestFailure : IO.Ref (Nat × MessageData) ← IO.mkRef (1000000, m!"")

/-- Fail, recording the failure if it is the deepest one so far. -/
def failAt {α : Type} (depth : Nat) (msg : MessageData) : TacticM α := do
  trace[bc] "failed at depth {depth}: {msg}"
  let (d, _) ← deepestFailure.get
  if depth ≤ d then deepestFailure.set (depth, msg)
  throwError msg

/-- Run a tactic on a single goal; succeed only if it closes it. -/
def closesWith (g : MVarId) (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  try
    setGoals [g]
    tac
    if (← getUnsolvedGoals).isEmpty then
      return true
    else
      s.restore
      return false
  catch _ =>
    s.restore
    return false

/-- `decide`, after unfolding the predicates on lifetimes and type variables into
    their computable form. -/
def tryDecide (g : MVarId) : TacticM Bool := do
  let tac ← `(tactic| decide +kernel)
  if ← closesWith g (evalTactic tac) then return true
  let tac ← `(tactic|
    (simp only [LftLive, LftLiveNonempty, LftLiveOpt, LftCtx.fresh, lftDead_iff, LftCtx.kill,
      lftLe_iff_lftLeB, killSet_eq_killSetB, EndableLifetimeCtx, TyVarForget, TyVarMove,
      TyVarCopy, LftGe, variance_le_iff, WfVarLft, TypeDecl.lftVariance,
      TypeDecl.tyVarVariance, Variance.compose, Variance.reverse, List.getElem_cons_zero,
      List.getElem_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
     decide +kernel))
  closesWith g (evalTactic tac)

/-- The equations of the BC functions, and the definitions of the type and
    function declarations occurring in `g` (the declarations of a crate), for
    `simp`. -/
def simpLemmasFor (g : MVarId) : MetaM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let ty ← instantiateMVars (← g.getType)
  let mut decls : Array Name := #[]
  for c in ty.getUsedConstants do
    if let some info := (← getEnv).find? c then
      if info.type.isConstOf ``TypeDecl || info.type.isConstOf ``FunDecl then
        if info.hasValue then decls := decls.push c
  (normLemmas.toArray ++ listLemmas.toArray ++ decls).mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)

def trySimp (g : MVarId) : TacticM Bool := do
  let lemmas ← simpLemmasFor g
  let tac ← `(tactic| simp (disch := decide) [$lemmas,*])
  if ← closesWith g (evalTactic tac) then return true
  let tac ← `(tactic| (simp (disch := decide) only [$lemmas,*]; decide +kernel))
  closesWith g (evalTactic tac)

/-- Rewrite `g` with the equations of the BC functions (which do not reduce by
    unification when they are defined by well-founded recursion). Returns `none`
    if nothing changed, `some none` if the goal was closed, and `some (some g')`
    for the rewritten goal `g'`. -/
def simpNorm? (g : MVarId) : TacticM (Option (Option MVarId)) := do
  let lemmas ← simpLemmasFor g
  let s ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| simp only [$lemmas,*]))
    match ← getUnsolvedGoals with
    | [] => return some none
    | [g'] => return some (some g')
    | _ =>
      s.restore
      return none
  catch _ =>
    s.restore
    return none

/-- Rewrite a closed `end_Γ(α?)` of the goal into its value, `α?` or `∅`
    (the one proved by `decide`): `end_Γ` is defined with a classical test,
    which does not reduce. -/
def rwEndLft? (g : MVarId) : TacticM (Option MVarId) := do
  let ty ← instantiateMVars (← g.getType)
  let some e := ty.find? fun e =>
      e.isAppOfArity ``LftCtx.endLft 2 && !e.hasMVar && !e.hasFVar
    | return none
  let none_ := mkApp (mkConst ``Option.none [0]) (mkConst ``Lifetime)
  for r in [e.appArg!, none_] do
    let h ← mkFreshExprMVar (← mkEq e r)
    if ← closesWith h.mvarId! (do
        evalTactic (← `(tactic| (rw [endLft_eq_endLftB]; decide +kernel)))) then
      let rwr ← g.rewrite ty h
      return some (← g.replaceTargetEq rwr.eNew rwr.eqProof)
  return none

/-- Apply `c` to `g`, returning the new goals, or `none` on failure. -/
def tryApply (g : MVarId) (c : Name) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    let e ← mkConstWithFreshMVarLevels c
    let gs ← g.apply e { synthAssignedInstances := false }
    return some gs
  catch _ =>
    s.restore
    return none

/-- The head constant of a proposition, after unfolding reducible definitions
    (`Subtype`, `LftGe`, …). -/
def headOf (ty : Expr) : MetaM (Option Name) := do
  let ty ← whnfR ty
  return ty.getAppFn.constName?

/-- Order the goals produced by `apply`: equalities first (they fix the
    metavariables the other premises depend on). -/
def orderGoals (gs : List MVarId) : MetaM (List MVarId) := do
  let mut lookups := #[]
  let mut eqs := #[]
  let mut idxEqs := #[]
  let mut others := #[]
  let mut weak := #[]
  for g in gs do
    if (← g.isAssigned) then continue
    let ty ← instantiateMVars (← g.getType)
    if ty.isAppOf ``DeclCtx.HasTypeDecl || ty.isAppOf ``DeclCtx.HasFunDecl then
      lookups := lookups.push g
    else if ty.isAppOfArity ``Eq 3 then
      -- an equation on a projection of an unknown (`p.1 = ?p'.1`,
      -- `?T_d.lifetimes.length = n`) would determine too much: solve it after the
      -- lookups (which determine `?T_d`), before the other premises (which may
      -- depend on it, as on the field types `T_d.fieldTypes n αs τs = τf`)
      let isWeak := (ty.find? fun a =>
        (a.isProj && a.projExpr!.getAppFn.isMVar) ||

        (a.getAppNumArgs ≥ 1 && a.getAppFn.isConst &&
          (a.getAppFn.constName!.isStr && (a.getAppFn.constName! == ``Prod.fst ||
            a.getAppFn.constName! == ``Prod.snd ||
            a.getAppFn.constName!.getPrefix == ``TypeDecl ||
            a.getAppFn.constName!.getPrefix == ``FunDecl)) &&
          a.appArg!.getAppFn.isMVar)).isSome
      -- a lookup at an unknown index (`τs[?i]? = some τ`): after the other
      -- equations, which may determine the index
      let isIdx := (ty.find? fun a =>
        a.isAppOf ``GetElem?.getElem? && a.getAppNumArgs ≥ 7 && a.getAppArgs[6]!.isMVar).isSome
      if isWeak then weak := weak.push g
      else if isIdx then idxEqs := idxEqs.push g
      else eqs := eqs.push g
    else others := others.push g
  -- proofs other goals depend on (`hi : i < n` in `l[i]`) come first
  let mut deps := #[]
  let mut rest := #[]
  for g in others do
    let mut used := false
    for g' in gs do
      if g' != g && !(← g'.isAssigned) then
        if ((← instantiateMVars (← g'.getType)).findMVar? (· == g)).isSome then
          used := true
    if used then deps := deps.push g else rest := rest.push g
  return (eqs ++ idxEqs ++ lookups ++ weak ++ deps ++ rest).toList

/-- Assign a metavariable `?m` of an `Option` or `List` type that blocks the
    reduction of one side of an equation (as in `LftVar.ofOpt ?m` or
    `List.map LftVar.ofOpt ?m`), following the constructor of the other side `e`:
    `none`/`[]`, or `some ?x`/`?x :: ?xs` with fresh unknowns. -/
def assignStuck (m : MVarId) (e : Expr) : MetaM Bool := do
  let ty ← whnfD (← instantiateMVars (← m.getType))
  let e ← whnfD e
  if ty.isAppOfArity ``Option 1 then
    let α := ty.appArg!
    let lvl ← getLevel α
    let u ← match lvl.dec with
      | some u => pure u
      | none => return false
    if e.isAppOfArity ``Option.none 1 then
      m.assign (mkApp (mkConst ``Option.none [u]) α)
      return true
    if e.isAppOfArity ``Option.some 2 then
      let x ← mkFreshExprMVar α
      m.assign (mkApp2 (mkConst ``Option.some [u]) α x)
      return true
  if ty.isAppOfArity ``List 1 then
    let α := ty.appArg!
    let lvl ← getLevel α
    let u ← match lvl.dec with
      | some u => pure u
      | none => return false
    if e.isAppOfArity ``List.nil 1 then
      m.assign (mkApp (mkConst ``List.nil [u]) α)
      return true
    if e.isAppOfArity ``List.cons 3 then
      let x ← mkFreshExprMVar α
      let xs ← mkFreshExprMVar ty
      m.assign (mkApp3 (mkConst ``List.cons [u]) α x xs)
      return true
  return false

/-- The metavariable blocking the reduction of `e`, including the discriminant
    of a stuck `match`. -/
def stuckMVar? (e : Expr) : MetaM (Option MVarId) := do
  if let some m ← getStuckMVar? e then return some m
  if let some app ← matchMatcherApp? e then
    for d in app.discrs do
      let d ← instantiateMVars d
      if let .mvar m := d then
        unless ← m.isAssigned do return some m
  -- a function application stuck on an unknown list or option (`List.map f ?m`)
  if e.getAppFn.isConst && !(← isConstructorApp e) then
    for arg in e.getAppArgs.reverse do
      let arg ← instantiateMVars arg
      -- a projection of a partially known structure (`{ elems := ?l, … }.elems`)
      let arg ← if arg.isProj || arg.isApp then whnfD arg else pure arg
      if let .mvar m := arg then
        unless ← m.isAssigned do
          let ty ← whnfD (← m.getType)
          if ty.isAppOf ``List || ty.isAppOf ``Option then return some m
  return none

/-- Assign the stuck metavariable `m` as `assignStuck` does and continue with `k`;
    an unknown list is first tried empty, so that an unknown prefix of a list
    (`?P ++ l`, as in the place of a reborrow `p ++ * :: P`) is the shortest one
    for which `k` succeeds. -/
def assignStuckAlts (m : MVarId) (e : Expr) (k : Unit → MetaM Bool) : MetaM Bool := do
  let ty ← whnfD (← instantiateMVars (← m.getType))
  if ty.isAppOfArity ``List 1 then
    let e' ← whnfD e
    if e'.isAppOfArity ``List.cons 3 then
      let α := ty.appArg!
      if let some u := (← getLevel α).dec then
        let s ← saveState
        m.assign (mkApp (mkConst ``List.nil [u]) α)
        if ← k () then return true
        s.restore
  let s ← saveState
  if ← assignStuck m e then
    if ← k () then return true
  s.restore
  return false

/-- Expand the unknowns of a structure type that occur under a projection
    (`?Ω.bindings`) into a constructor application of unknowns, so that
    unification can proceed through the projection. -/
def etaStructMVars (e : Expr) : MetaM Unit := do
  let e ← instantiateMVars e
  Meta.forEachExpr e fun sub => do
    let arg? : Option Expr ←
      if sub.isProj then pure (some sub.projExpr!)
      else match sub.getAppFn.constName? with
        | some fn =>
          if let some info ← getProjectionFnInfo? fn then
            pure (sub.getAppArgs[info.numParams]?)
          else pure none
        | none => pure none
    if let some (.mvar m) := arg? then
      unless ← m.isAssigned do
        let ty ← whnfD (← m.getType)
        if let some sname := ty.getAppFn.constName? then
          if isStructure (← getEnv) sname then
            let ctor := getStructureCtor (← getEnv) sname
            let c := mkConst ctor.name ty.getAppFn.constLevels!
            let cty ← instantiateForall (← inferType c) ty.getAppArgs
            let (fields, _, _) ← forallMetaTelescope cty
            m.assign (mkAppN (mkAppN c ty.getAppArgs) fields)

/-- The unknown list `?m` of a term `?m.length`. -/
def lengthMVar? (e : Expr) : MetaM (Option MVarId) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``List.length 2 then
    if let .mvar m := e.appArg! then
      unless ← m.isAssigned do return some m
  return none

/-- The value of a closed natural number expression (such as `l.length` for a
    concrete list `l`). -/
def natValue? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasMVar || e.hasFVar then return none
  try
    let r ← whnfD e
    if let some n ← evalNat r then return some n
    evalNat (← reduce r (explicitOnly := true) (skipTypes := true) (skipProofs := true))
  catch _ => return none

/-- Solve `?m.length = n` (or its symmetric) by a list of `n` unknowns. -/
def assignLength (a b : Expr) : MetaM Bool := do
  let some m ← lengthMVar? a | return false
  let some n ← natValue? b | return false
  let ty ← whnfD (← instantiateMVars (← m.getType))
  unless ty.isAppOfArity ``List 1 do return false
  let α := ty.appArg!
  let some u := (← getLevel α).dec | return false
  let mut l := mkApp (mkConst ``List.nil [u]) α
  for _ in [0:n] do
    l := mkApp3 (mkConst ``List.cons [u]) α (← mkFreshExprMVar α) l
  m.assign l
  return true

/-- Unification with a structural fallback: constructor applications are
    compared argument by argument, and metavariables blocked behind a lifetime
    coercion are assigned from the other side. -/
partial def bcUnify (a b : Expr) (fuel : Nat := 200) : MetaM Bool := do
  if fuel == 0 then return false
  -- the length of an unknown list
  if ← assignLength a b <||> assignLength b a then return ← bcUnify a b (fuel - 1)
  -- reduce first: `isDefEq (p.1) (?q.1)` would otherwise unify `p` and `?q`
  let a ← whnfD (← instantiateMVars a)
  let b ← whnfD (← instantiateMVars b)
  if ← commitWhen (isDefEq a b) then return true
  -- unknown places (`?p ++ P`) are split into their fields
  etaStructMVars a
  etaStructMVars b
  let a ← whnfD (← instantiateMVars a)
  let b ← whnfD (← instantiateMVars b)
  trace[bc] "unify {a} =?= {b}"
  if let some m ← stuckMVar? a then
    if ← assignStuckAlts m b fun _ => bcUnify a b (fuel - 1) then return true
  if let some m ← stuckMVar? b then
    if ← assignStuckAlts m a fun _ => bcUnify a b (fuel - 1) then return true
  let fa := a.getAppFn
  let fb := b.getAppFn
  if fa.isConst && fb.isConst && fa.constName! == fb.constName! &&
      a.getAppNumArgs == b.getAppNumArgs then
    if let some (.ctorInfo _) := (← getEnv).find? fa.constName! then
      let s ← saveState
      for x in a.getAppArgs, y in b.getAppArgs do
        unless ← bcUnify x y (fuel - 1) do
          s.restore
          return false
      return true
  return false

mutual

/-- Solve the goal `g`, with a bound on the search depth. -/
partial def solve (g : MVarId) (depth : Nat) : TacticM Unit := do
  if (← g.isAssigned) then return
  if depth == 0 then failAt 0 m!"bc_solve: depth exhausted"
  g.withContext do
  -- data (the unknowns of a rule) is determined by unification, not searched
  unless ← isProp (← g.getType) do return
  etaStructMVars (← g.getType)
  let ty ← instantiateMVars (← g.getType)
  trace[bc] "solve (depth {depth}): {ty}"
  let ty' ← whnfR ty
  -- equalities: unification
  if ty'.isAppOfArity ``Eq 3 then
    -- equalities of finite sets (`Block.symbols b = ∅`): by computation, as
    -- unification would unfold the set operations
    if (← whnfR (ty'.getAppArgs[0]!)).isAppOf ``Finset && !(← instantiateMVars ty').hasMVar then
      if ← trySimp g then return
      if ← tryDecide g then return
      failAt depth m!"bc_solve: cannot prove the equality{indentExpr ty}"
    if let some g' ← rwEndLft? g then
      solve g' depth
      return
    let s ← saveState
    let args := ty'.getAppArgs
    if ← bcUnify args[1]! args[2]! then
      g.assign (← mkEqRefl (← instantiateMVars args[1]!))
      return
    s.restore
    -- two different constructors: no need to try harder
    let a ← whnfD (← instantiateMVars args[1]!)
    let b ← whnfD (← instantiateMVars args[2]!)
    if (← isConstructorApp a) && (← isConstructorApp b) &&
        a.getAppFn.constName? != b.getAppFn.constName? then
      failAt depth m!"bc_solve: cannot prove the equality{indentExpr ty}"
    -- applications of the BC functions defined by well-founded recursion
    let ty₀ ← instantiateMVars ty'
    let hasNormFun := (ty₀.find? fun e =>
      e.getAppFn.isConst && normLemmas.contains e.getAppFn.constName!).isSome
    if ty₀.hasMVar && hasNormFun then
      if let some r ← simpNorm? g then
        match r with
        | none => return
        | some g' =>
          try
            solve g' (depth - 1)
            return
          catch _ => s.restore
    -- an unknown index (`T_d.typeVars[?i].name = a`): try the small values
    let ty'' ← instantiateMVars ty'
    let index? := ty''.find? fun e =>
      (e.isAppOf ``GetElem.getElem || e.isAppOf ``GetElem?.getElem?) &&
        e.getAppNumArgs ≥ 7 && e.getAppArgs[6]!.isMVar
    if let some e := index? then
      let m := e.getAppArgs[6]!.mvarId!
      for k in [0:16] do
        let s ← saveState
        m.assign (mkNatLit k)
        let a ← instantiateMVars args[1]!
        let b ← instantiateMVars args[2]!
        if ← bcUnify a b then
          g.assign (← mkEqRefl (← instantiateMVars a))
          return
        s.restore
    -- two applications of the same constructor that unification cannot relate,
    -- and no function to compute: no need to try harder
    if (← isConstructorApp a) && (← isConstructorApp b) && !hasNormFun then
      failAt depth m!"bc_solve: cannot prove the equality{indentExpr ty}"
    -- a local variable (`τ = .lit ?τ_lit`, for `τ` introduced by a quantifier)
    if (a.isFVar && (← isConstructorApp b)) || (b.isFVar && (← isConstructorApp a)) then
      failAt depth m!"bc_solve: cannot prove the equality{indentExpr ty}"
    if ← tryDecide g then return
    if ← trySimp g then return
    failAt depth m!"bc_solve: cannot prove the equality{indentExpr ty}"
  if ty'.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return
  if ty'.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    solveAll (← orderGoals gs) depth
    return
  if ty'.isAppOfArity ``Or 2 then
    for c in [``Or.inl, ``Or.inr] do
      let s ← saveState
      try
        let gs ← g.apply (mkConst c)
        solveAll gs (depth - 1)
        return
      catch _ => s.restore
    failAt depth m!"bc_solve: cannot prove the disjunction{indentExpr ty}"
  if ty'.isAppOfArity ``Exists 2 then
    let s ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``Exists.intro)
      solveAll gs depth
      return
    catch _ => s.restore
  -- `¬ AdtLftPending Γ αs`: no lifetime argument is dead
  if ty'.isAppOfArity ``Not 1 && ty'.appArg!.isAppOf ``AdtLftPending then
    let s ← saveState
    if let some gs ← tryApply g ``not_adtLftPending_of then
      try
        solveAll gs depth
        return
      catch _ => s.restore
  -- quantifiers over concrete lists
  if ty'.isForall then
    for c in splitLemmas do
      let s ← saveState
      if let some gs ← tryApply g c then
        try
          solveAll gs depth
          return
        catch _ => s.restore
    -- an implication whose hypothesis is decidably false (`LftDead Γ α → …`
    -- for a live `α`)
    if let .forallE _ hyp body _ := ty' then
      if !body.hasLooseBVars && (← isProp hyp) && !(← instantiateMVars hyp).hasMVar then
        let s ← saveState
        if let some [h] ← tryApply g ``imp_of_not then
          if ← tryDecide h then return
        s.restore
    -- an implication or a quantifier: introduce it
    let s ← saveState
    try
      let (_, g') ← g.intro1
      solve g' (depth - 1)
      return
    catch _ => s.restore
    if ← tryDecide g then return
    if ← trySimp g then return
    failAt depth m!"bc_solve: cannot prove{indentExpr ty}"
  if ty'.isAppOfArity ``LftCtx.Le 2 then
    for c in [``lftCtx_le_refl, ``lftCtx_le_of_subsets, ``lftCtx_le_of_implied] do
      let s ← saveState
      if let some gs ← tryApply g c then
        try
          solveAll gs depth
          return
        catch _ => s.restore
    failAt depth m!"bc_solve: cannot prove the context inclusion{indentExpr ty}"
  -- judgements: their constructors
  if let some h := ty'.getAppFn.constName? then
    if let some (.inductInfo info) := (← getEnv).find? h then
      if h == ``LftLe then
        solveLftLe g
        return
      let extra := (extraRules.lookup h).getD []
      let ctors := info.ctors.filter (!lateCtors.contains ·) ++
        info.ctors.filter (lateCtors.contains ·)
      for c in ctors ++ extra do
        if skippedCtors.contains c then continue
        let s ← saveState
        if let some gs ← tryApply g c then
          try
            solveAll (← orderGoals gs) (depth - 1)
            return
          catch _ => s.restore
      failAt depth m!"bc_solve: no rule applies to{indentExpr ty}"
  -- definitions (`Env.EndLifetimes`, `EnvSubtype`, …): unfold them
  let inBC := match ty'.getAppFn.constName? with
    | some n => (`BorrowCheck).isPrefixOf n
    | none => false
  if let some ty'' ← (if inBC then unfoldDefinition? ty' else pure none) then
    if !(ty''.getAppFn.constName? == some ``Decidable.decide) then
      let s ← saveState
      try
        let g' ← g.replaceTargetDefEq ty''
        solve g' (depth - 1)
        return
      catch _ => s.restore
  if ← tryDecide g then return
  if ← trySimp g then return
  failAt depth m!"bc_solve: cannot prove{indentExpr ty}"

partial def solveAll (gs : List MVarId) (depth : Nat) : TacticM Unit := do
  for g in gs do
    solve g depth

/-- `Γ ⊢ α? ≤ β?`: decided by the kernel (`lftLe_iff_lftLeB`). -/
partial def solveLftLe (g : MVarId) : TacticM Unit := do
  let g ← g.replaceTargetDefEq (← whnfR (← g.getType))
  let s ← saveState
  if let some gs ← tryApply g ``LftLe.refl then
    try
      solveAll gs 4
      return
    catch _ => s.restore
  if ← closesWith g (do evalTactic (← `(tactic| rw [lftLe_iff_lftLeB]; decide +kernel))) then
    return
  if ← closesWith g (do evalTactic (← `(tactic|
      (simp only [LftCtx.kill, killSet_eq_killSetB, lftLe_iff_lftLeB]; decide +kernel)))) then
    return
  failAt 1 m!"bc_solve: cannot prove the lifetime constraint{indentExpr (← g.getType)}"

end

/-- Run the search on `g`; on failure, report the deepest failure. -/
def solveTop (g : MVarId) (depth : Nat := 64) : TacticM Unit := do
  deepestFailure.set (1000000, m!"")
  try
    solve g depth
  catch _ =>
    let (_, msg) ← deepestFailure.get
    throwError msg

/-- `bc_solve`: prove the main goal by the generic search. -/
elab "bc_solve" : tactic => do
  let g ← getMainGoal
  solveTop g
  setGoals []

end BorrowCheck.BC.Tactics
