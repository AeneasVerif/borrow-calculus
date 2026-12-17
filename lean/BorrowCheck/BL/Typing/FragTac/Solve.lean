import Lean
import BorrowCheck.BL.Typing.FragTac.WP
import BorrowCheck.BC.Tactics.Solve

set_option linter.unusedVariables false

/-! BC's generic solver (`BorrowCheck.BC.Tactics.Solve`) copied for the fragment: the operands of tuples and
    constructors by derived rules, `PlaceProjF-Base` tried last. `bcf_solve`. -/

/-- `Ty-Plain-Adt` with the lifetime arguments as written and the declared types reachable from `T` as a list. -/
theorem BorrowCheck.BC.Ty.PlainTy.adt_lft (L : List String) {D : BorrowCheck.BC.DeclCtx} {Γ : BorrowCheck.BC.LftCtx}
    {T : String} {T_d : BorrowCheck.BC.TypeDecl} {αs : List (Option BorrowCheck.BC.LftVar)} {τs : List BorrowCheck.BC.Ty}
    (hT : D.HasTypeDecl T T_d) (hv : T_d.typeVars.length = τs.length) (hl : T_d.lifetimes.length ≤ αs.length)
    (hD : D.PlainOn (· ∈ L)) (hTL : T ∈ L) (hα : ∀ α ∈ αs, ∃ β, α = some (.free β) ∧ BorrowCheck.BC.LftLive Γ β)
    (hτ : ∀ τ ∈ τs, BorrowCheck.BC.Ty.PlainTy D Γ τ) : BorrowCheck.BC.Ty.PlainTy D Γ (.adt T αs τs) := by
  obtain ⟨αs₀, rfl, h₀⟩ : ∃ αs₀ : List (Option BorrowCheck.BC.Lifetime), αs = αs₀.map BorrowCheck.BC.LftVar.ofOpt ∧
      ∀ α ∈ αs₀, ∃ β, α = some β ∧ BorrowCheck.BC.LftLive Γ β := by
    clear hl
    induction αs with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons a αs ih =>
      obtain ⟨β, rfl, hβ⟩ := hα a (by simp)
      obtain ⟨αs₀, he, h₀⟩ := ih (fun α h => hα α (List.mem_cons_of_mem _ h))
      refine ⟨some β :: αs₀, by simp [he, BorrowCheck.BC.LftVar.ofOpt], ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨β, rfl, hβ⟩, h₀⟩
  exact .adt hT hv (by simpa using hl) ⟨_, hD, hTL⟩ h₀ hτ

/-- `PlainOn` at a list, declaration by declaration. -/
theorem BorrowCheck.BC.DeclCtx.plainOn_of_list {D : BorrowCheck.BC.DeclCtx} {L : List String}
    (h : ∀ T_d ∈ D.types, T_d.name ∈ L → ∀ c ∈ T_d.constructors, ∀ υ ∈ c.types,
      υ.PlainField T_d ∧ ∀ x ∈ υ.adtNames, x ∈ L) : D.PlainOn (· ∈ L) := by
  intro T hT T_d hf n υ hυ
  have hm := List.mem_of_find?_eq_some hf
  have hn : T_d.name = T := by simpa using List.find?_some hf
  simp only [BorrowCheck.BC.TypeDecl.ctor] at hυ
  cases hc : T_d.constructors[n]? with
  | none => simp [hc, BorrowCheck.BC.Constructor.types] at hυ
  | some c =>
    simp only [hc, Option.getD_some] at hυ
    exact h T_d hm (hn ▸ hT) c (List.mem_of_getElem? hc) υ hυ

namespace BorrowCheck.BC.Tactics.Frag

open Lean Meta Elab Tactic
open BorrowCheck.BC

/-- The names of the declared types a field unfolds, read off its syntax (no descent under a shared reference). -/
partial def adtNamesE (e : Expr) : Array String :=
  let e := e.consumeMData
  if e.isAppOf ``Ty.shrBorrow then #[] else
  let rest := e.getAppArgs.foldl (fun a x => a ++ adtNamesE x) #[]
  if e.isAppOfArity ``Ty.adt 3 then
    match (e.getArg! 0).consumeMData with
    | .lit (.strVal s) => #[s] ++ rest
    | _ => rest
  else rest

/-- The declared types of `D` reachable from `T` through fields, by the syntax of the declarations. -/
def plainReach (D : Expr) (T : String) : MetaM (List String) := do
  let mut decls : Array (String × Array String) := #[]
  let mut l ← whnf (mkApp (mkConst ``DeclCtx.types) D)
  for _ in [0:10000] do
    match l.getAppFnArgs with
    | (``List.cons, #[_, d, tl]) =>
      if let .lit (.strVal s) := (← whnf (mkApp (mkConst ``TypeDecl.name) d)).consumeMData then
        let cs ← instantiateMVars (← whnf (mkApp (mkConst ``TypeDecl.constructors) d))
        decls := decls.push (s, adtNamesE cs)
      l ← whnf tl
    | _ => break
  let mut seen : Array String := #[T]
  let mut todo : List String := [T]
  for _ in [0:10000] do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      for (y, ns) in decls do
        if y == x then
          for n in ns do
            unless seen.contains n do
              seen := seen.push n
              todo := todo ++ [n]
        break
  return seen.toList


open Lean Meta Elab Tactic
open BorrowCheck.BC

/-- Constructors the search never tries: transitivity, symmetry and the
    subtyping step of `Forgettable` make it loop, `LftLe` has a dedicated
    procedure, `Op-Tuple`/`Op-Cons` are replaced by derived rules evaluating
    the operands one by one, and `Compat-Cons-Adt` by a derived rule with the
    field types written out. -/
def skippedCtors : List Name :=
  [``Compat.symm, ``Compat.trans, ``SubtypeM.trans, ``Forgettable.subtype,
   ``LftLe.trans, ``LftLe.assum, ``EvalOp.tuple, ``EvalOp.cons, ``Compat.consAdt,
   ``EvalOpF.tuple, ``EvalOpF.cons]

/-- Derived rules tried after the constructors of a judgement. -/
def extraRules : List (Name × List Name) :=
  [(``Compat, [``compat_bot_right, ``compat_mutLoan_right, ``compat_shrLoan_right,
     ``compat_symbolic_right, ``compat_literalValue_right, ``compat_consAdt',
     ``compat_consAdt_right']),
   (``EvalOp, [``evalOp_tuple_nil, ``evalOp_tuple_cons, ``evalOp_cons']),
   (``EvalOpF, [``evalOpF_tuple_nil, ``evalOpF_tuple_cons, ``evalOpF_cons'])]

/-- Constructors tried after the other constructors of their judgement: the
    access to a place stops at a loan (`PlaceProj-Base`) only if it cannot enter
    it, so that a borrow or a read of a loaned place reaches its content. -/
def lateCtors : List Name := [``Ty.PlaceProj.base, ``Ty.PlaceProjF.base]

/-- Lemmas splitting the quantifiers over concrete lists of the rule premises. -/
def splitLemmas : List Name :=
  [``forall_mem_nil_intro, ``forall_mem_cons_intro,
   ``forall_lt_zero_intro, ``forall_lt_succ_intro,
   ``forall_lt_zero_intro', ``forall_lt_succ_intro',
   ``forall_getElem?_nil_intro, ``forall_getElem?_cons_intro,
   ``forall_pair_mem_nil_intro, ``forall_pair_mem_cons_intro,
   ``forall_some_eq_intro, ``forall_none_eq_intro]

/-- The equations used to normalize the arguments of a judgement (BC functions
    defined by well-founded recursion do not reduce by unification). -/
def normLemmas : List Name :=
  [``Ty.lifetimes, ``Ty.symbolicIds, ``Ty.allTypeVars,
   ``Ty.typeVars, ``Ty.substDecl, ``TypeDecl.fieldTypes, ``Ty.substFunDecl,
   ``Ty.subst, ``LftVar.subst, ``Subst.shift, ``TypeDecl.substParams,
   ``FunDecl.substParams, ``Subst.ofParams, ``TypeDecl.emptyLftArgs, ``Subst.lftVars, ``Subst.tyVars,
   ``List.findIdx?_map, ``Function.comp_apply,
   ``Ty.LiveLifetimes, ``Ty.ValidLifetimes, ``Ty.allLifetimes,
   ``Tys.ValidLifetimes, ``Tys.LiveLifetimes,
   ``Ty.noEmptyLifetime, ``Ty.substLifetimes, ``Env.substLifetimes,
   ``Ty.open, ``Ty.close, ``Ty.shiftLft,
   ``Ty.Closed, ``Ty.ClosedIn, ``Tys.ClosedIn, ``LftVar.ClosedIn, ``LftVar.open,
   ``LftVarConstraint.Closed, ``LftVarConstraint.ClosedIn, ``LftVarConstraint.open,
   ``LftVarConstraint.openFree, ``LftVar.openFree, ``LftVar.openFreeList, ``LftLiveOpt,
   ``FunDecl.instConstraints, ``LftOptConstraint.close, ``LftVar.close,
   ``LftOptConstraint.toVar, ``LftVarConstraint.toFree, ``LftVarConstraint.close,
   ``FunDecl.sig, ``DeclCtx.fnSig,
   ``TypeDecl.substConstraints, ``LftVar.shift, ``LftCtx.lifetimes, ``LftConstraint.lifetimes,
   ``LftVarConstraint.mapFree, ``LftVar.mapFree, ``substDeadB,
   ``Tys.lifetimes, ``Literal.Val.ty, ``Literal.Val.toType,
   ``FunDecl.binders, ``TypeDecl.default, ``List.findIdx?_cons, ``List.findIdx?_nil, ``outVar,
   ``LftVar.rename, ``FunDecl.env, ``Env.update,
   ``Block.allTypeVars, ``Statement.allTypeVars, ``Statement.allTypeVarsLitBranches,
   ``Statement.allTypeVarsCtorBranches, ``Statement.allTypeVarsFallback, ``Operand.allTypeVars,
   ``Rvalue.allTypeVars, ``Block.symbolicIds, ``Statement.symbolicIds, ``Statement.symbolicIdsLitBranches,
   ``Statement.symbolicIdsCtorBranches, ``Statement.symbolicIdsFallback, ``Rvalue.symbolicIds,
   ``TypeDecl.tyArg, ``TypeDecl.lftArg, ``TypeDecl.substLftVar, ``TypeDecl.ctor,
   ``Constructor.types, ``LftVar.toFree?, ``LftVar.freeLifetimes, ``LftVar.ofOpt,
   ``LftVarConstraint.lifetimes, ``TypeDecl.boundTypeVars, ``TypeDecl.boundLifetimes,
   ``TypeDecl.tyVarCtx, ``TypeDecl.tyVarCtxMove, ``TypeDecl.tyVarCtxCopy, ``FunDecl.tyVarCtx,
   ``Set.mem_ofPred_eq, ``Set.mem_union, ``TyVarForget, ``TyVarMove, ``TyVarCopy,
   ``allTypeVarsLitBranches_ofList, ``allTypeVarsCtorBranches_ofList,
   ``symbolicIdsLitBranches_ofList, ``symbolicIdsCtorBranches_ofList]

/-- Lemmas computing on concrete lists, options and finite sets, used with `normLemmas` when
    rewriting a goal that still contains unknowns (`simp only`). -/
def listLemmas : List Name :=
  [``List.map_cons, ``List.map_nil, ``List.getElem?_cons_zero, ``List.getElem?_cons_succ,
   ``List.getElem_cons_zero, ``List.getElem_cons_succ, ``Option.getD_some,
   ``List.length_cons, ``List.length_nil, ``Finset.insert_subset_iff]

/-- The list of lifetimes `[#β0, …, #β(n-1)]`: fresh for every crate, whose
    lifetime names are identifiers. -/
def freshLfts (n : Nat) : MetaM Expr :=
  mkListLit (mkConst ``Lifetime)
    ((List.range n).map fun i => mkApp (mkConst ``Lifetime.mk) (mkStrLit s!"#β{i}"))

/-- An unknown list: a metavariable, or a list of metavariables (fixed in
    length by unification; `⟨?name⟩` once eta-expanded). -/
def unknownList (l : Expr) : Bool :=
  let isUnknown (e : Expr) : Bool :=
    e.isMVar || (e.isAppOfArity ``Lifetime.mk 1 && e.appArg!.isMVar)
  l.isMVar || (l.listLit?.any fun (_, es) => es.all isUnknown)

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
  let tac ← `(tactic| bc_decide)
  if ← closesWith g (evalTactic tac) then return true
  let tac ← `(tactic|
    (simp only [LftLive, LftLiveOpt, LftValid, LftCtx.fresh, lftDead_iff, LftCtx.killOpt,
      addLives_live, LftVar.openFree, LftVar.open, LftVar.toFree?,
      LftVar.ofOpt, List.map_cons, List.map_nil, ite_true, Option.map_some,
      LftVarConstraint.toFree, Option.bind_some, LftCtx.lifetimes,
      lftLe_iff_lftLeB, killSet_eq_killSetB, NoOutliveFrozen, LftFrozen, TyVarForget, TyVarMove,
      TyVarCopy, LftGe, variance_le_iff, LftVariance, exists_lftBinder_eq_iff, TypeDecl.lftVariance,
      TypeDecl.tyVarVariance, Variance.compose, Variance.reverse, List.getElem_cons_zero,
      List.getElem_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ]
     bc_decide))
  closesWith g (evalTactic tac)

/-- The equations of the BC functions, and the definitions of the type and
    function declarations occurring in `g` (the declarations of a crate, possibly
    applied to the unknown parts of its external declarations), for `simp`. -/
def simpLemmasFor (g : MVarId) : MetaM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let ty ← instantiateMVars (← g.getType)
  let mut decls : Array Name := #[]
  for c in ty.getUsedConstants do
    if let some info := (← getEnv).find? c then
      -- the declarations of a crate with external items take `ext : X.Externals`
      let rec body : Expr → Expr
        | .forallE _ _ b _ => body b
        | e => e
      if (body info.type).isConstOf ``TypeDecl || (body info.type).isConstOf ``FunDecl then
        if info.hasValue then decls := decls.push c
  (normLemmas.toArray ++ listLemmas.toArray ++ decls).mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)

def trySimp (g : MVarId) : TacticM Bool := do
  let lemmas ← simpLemmasFor g
  let tac ← `(tactic| simp (disch := bc_decide) [$lemmas,*])
  if ← closesWith g (evalTactic tac) then return true
  let tac ← `(tactic| (simp (disch := bc_decide) only [$lemmas,*]; bc_decide))
  closesWith g (evalTactic tac)

/-- Close `g` by `simp` with the equations of the BC functions and the
    lemmas `extra`, deciding what remains. -/
def simpCloseWith (g : MVarId) (extra : Array Name) : TacticM Bool := do
  let lemmas := (← simpLemmasFor g) ++
    (← extra.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident))
  if ← closesWith g (evalTactic (← `(tactic| simp (config := { decide := true }) [$lemmas,*]))) then
    return true
  closesWith g (evalTactic (← `(tactic| (simp [$lemmas,*]; bc_decide))))

/-- Rewrite `g` with the equations of the BC functions (which do not reduce by
    unification when they are defined by well-founded recursion). Returns `none`
    if nothing changed, `some none` if the goal was closed, and `some (some g')`
    for the rewritten goal `g'`. -/
def simpNorm? (g : MVarId) (extra : Array Name := #[]) :
    TacticM (Option (Option MVarId)) := do
  let lemmas := (← simpLemmasFor g) ++
    (← extra.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident))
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
        evalTactic (← `(tactic| (rw [endLft_eq_endLftB]; bc_decide)))) then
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
    of a stuck `match`, and under nested stuck applications
    (`List.map f (List.map g ?m)`). -/
partial def stuckMVar? (e : Expr) : MetaM (Option MVarId) := do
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
      else if arg.isApp && arg.getAppFn.isConst && !(← isConstructorApp arg) then
        if let some m ← stuckMVar? arg then return some m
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

/-- The shape premises of a rule: the pairs `(k, C)` of its premises `x = C …`
    where `x` is the `k`-th argument of its conclusion and `C` a constructor
    (the judgements are stated with parameters and such equality premises). -/
initialize shapeCache : IO.Ref (Std.HashMap Name (Array (Nat × Name))) ← IO.mkRef {}

def ctorShapes (c : Name) : MetaM (Array (Nat × Name)) := do
  if let some r := (← shapeCache.get)[c]? then return r
  let some info := (← getEnv).find? c | return #[]
  let r ← forallTelescopeReducing info.type fun xs concl => do
    let cargs := concl.getAppArgs
    let mut out := #[]
    for x in xs do
      let t ← whnfR (← inferType x)
      let some (_, lhs, rhs) := t.eq? | continue
      let some C := rhs.getAppFn.constName? | continue
      unless (← isConstructorApp' rhs) || (← getEnv).isConstructor C do continue
      if let some k := cargs.findIdx? (· == lhs) then
        out := out.push (k, C)
    return out
  shapeCache.modify (·.insert c r)
  return r
where
  isConstructorApp' (e : Expr) : MetaM Bool := do
    match e.getAppFn.constName? with
    | some n => return (← getEnv).isConstructor n
    | none => return false

/-- Whether the rule `c` cannot conclude a judgement with the arguments `args`:
    one of its shape premises `x = C …` meets an argument whose head is another
    constructor. -/
def ctorExcluded (c : Name) (args : Array Expr) : MetaM Bool := do
  for (k, C) in ← ctorShapes c do
    if h : k < args.size then
      let a ← whnfR (← instantiateMVars args[k])
      if let some C' := a.getAppFn.constName? then
        if C' != C && (← getEnv).isConstructor C' then return true
  return false

/-- The simp context computing the closed instantiated signature types
    `Ty.substFunDecl f_d αs τs τ` and field types `T_d.fieldTypes n αs τs`
    (`Ty.substDecl` is defined by well-founded recursion, and the general
    normalization with the declarations of the crate is much slower). -/
def sigSimpCtx : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in [``Ty.substFunDecl, ``Ty.substDecl, ``FunDecl.binders, ``TypeDecl.default,
      ``TypeDecl.tyArg, ``TypeDecl.lftArg, ``TypeDecl.substLftVar, ``TypeDecl.substConstraints,
      ``LftVar.shift, ``Ty.shiftLft, ``List.findIdx?_cons, ``List.findIdx?_nil,
      ``List.map_cons, ``List.map_nil, ``List.getElem?_cons_zero, ``List.getElem?_cons_succ,
      ``Option.getD_some, ``Option.getD_none, ``Option.map_some, ``Option.map_none,
      ``TypeDecl.fieldTypes, ``TypeDecl.ctor, ``Constructor.types, ``LftVar.ofOpt,
      ``List.getElem_cons_zero, ``List.getElem_cons_succ] do
    thms ← if (← getConstInfo n).isThm then thms.addConst n else thms.addDeclToUnfold n
  Simp.mkContext (config := { decide := true }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)

/-- `e` computed by `sigSimpCtx`, if no instantiation is left. -/
def simpSig? (ctx : Simp.Context) (e : Expr) : MetaM (Option Simp.Result) := do
  try
    let (r, _) ← Meta.simp e ctx
    if r.expr.containsConst (fun n => n == ``Ty.substDecl || n == ``Ty.substFunDecl ||
        n == ``TypeDecl.fieldTypes) then
      return none
    return some r
  catch _ => return none

/-- The closed subterms `Ty.substFunDecl f_d αs τs τ` and
    `T_d.fieldTypes n αs τs` of `e`. -/
def closedSigs (e : Expr) : Array Expr := Id.run do
  let mut acc : Array Expr := #[]
  let mut todo : List Expr := [e]
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | e :: rest =>
      todo := rest
      let isSig (e : Expr) :=
        e.isAppOfArity ``Ty.substFunDecl 4 || e.isAppOfArity ``TypeDecl.fieldTypes 4
      -- an element `(T_d.fieldTypes n αs τs)[k]'h`: computed as a whole, as the
      -- proof `h` depends on the list
      if (isSig e || (e.isAppOfArity ``GetElem.getElem 8 && isSig (e.getArg! 5))) &&
          !e.hasLooseBVars && !e.hasMVar then
        unless acc.contains e do acc := acc.push e
      else
        match e with
        | .app f a => todo := f :: a :: todo
        | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
        | .mdata _ b => todo := b :: todo
        | _ => pure ()
  return acc

/-- The goal `g` with its closed signature and field types computed
    (`closedSigs`, `sigSimpCtx`). -/
def rewriteSigs (g : MVarId) (ctx? : Option Simp.Context := none) : MetaM MVarId := do
  let ty ← instantiateMVars (← g.getType)
  unless ty.containsConst (fun n => n == ``Ty.substFunDecl || n == ``TypeDecl.fieldTypes) do
    return g
  let subs := closedSigs ty
  if subs.isEmpty then return g
  let ctx ← match ctx? with | some c => pure c | none => sigSimpCtx
  let mut g := g
  for e in subs do
    let some r ← g.withContext (simpSig? ctx e) | continue
    g ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let motive := Expr.lam `x (← inferType e) (← kabstract ty e) .default
      unless ← isTypeCorrect motive do return g
      let h ← mkCongrArg motive (← r.getProof)
      g.replaceTargetEq (motive.beta #[r.expr]) h
  return g

mutual

/-- Solve the goal `g`, with a bound on the search depth. -/
partial def solve (g : MVarId) (depth : Nat) : TacticM Unit := do
  if (← g.isAssigned) then return
  if depth == 0 then failAt 0 m!"bc_solve: depth exhausted"
  g.withContext do
  -- data (the unknowns of a rule) is determined by unification, not searched
  unless ← isProp (← g.getType) do return
  etaStructMVars (← g.getType)
  let g ← rewriteSigs g
  g.withContext do
  let ty ← instantiateMVars (← g.getType)
  trace[bc] "solve (depth {depth}): {ty}"
  -- `Γ ⊢ valid(Ω)`: by computation (`Env.allValidB`) when it holds
  if ty.isAppOfArity ``Env.ValidLifetimes 2 && !ty.hasMVar then
    let #[Γ, Ω] := ty.getAppArgs | unreachable!
    let b := mkApp2 (mkConst ``Env.allValidB) Γ (mkApp (mkConst ``Env.bindings) Ω)
    if Kernel.isDefEq (← getEnv) (← getLCtx) b (mkConst ``Bool.true) |>.toOption |>.getD false then
      g.assign (mkApp3 (mkConst ``Env.allValidLifetimes_of_allValidB) Γ Ω
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
      return
  -- `Γ ⊢ valid(τ)`: by computation (`Ty.allValidB`) when it holds
  if ty.isAppOfArity ``Ty.ValidLifetimes 2 && !ty.hasMVar then
    let #[Γ, τ] := ty.getAppArgs | unreachable!
    let b := mkApp2 (mkConst ``Ty.allValidB) Γ τ
    if Kernel.isDefEq (← getEnv) (← getLCtx) b (mkConst ``Bool.true) |>.toOption |>.getD false then
      g.assign (mkApp3 (mkConst ``Ty.allValidB_sound) Γ τ
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
      return
  let ty' ← whnfR ty
  -- `∀ α? ∈ τ, P(α?)` (`Γ ⊢ valid(τ)`, `Γ ⊢ live(τ)`) on a type of known
  -- head: one step of the traversal
  let tyA ← if ty'.isAppOf ``Ty.ValidLifetimes || ty'.isAppOf ``Ty.LiveLifetimes
    then pure ((← unfoldDefinition? ty').getD ty') else pure ty'
  if tyA.isAppOfArity ``Ty.allLifetimes 2 then
    if (← instantiateMVars tyA.appArg!).isAppOf ``Ty.open then
      let s ← saveState
      try
        let g₀ ← g.replaceTargetDefEq tyA
        setGoals [g₀]
        evalTactic (← `(tactic| simp only [List.map_nil, Ty.openLft_nil]))
        match ← getUnsolvedGoals with
        | [] => return
        | [g'] =>
          solve g' (depth - 1)
          return
        | _ => throwError "bc_solve: open"
      catch _ => s.restore
  if tyA.isAppOfArity ``Ty.allLifetimes 2 then
    let v ← whnfD (← instantiateMVars tyA.appArg!)
    if ← isConstructorApp v then
      -- `Ty.allLifetimes` is defined by well-founded recursion: its equations
      let s ← saveState
      try
        let g₀ ← g.replaceTargetDefEq tyA
        setGoals [g₀]
        evalTactic (← `(tactic| simp only [Ty.allLifetimes, LftVar.toFree?]))
        match ← getUnsolvedGoals with
        | [] => return
        | [g'] =>
          solve g' (depth - 1)
          return
        | _ => throwError "bc_solve: allLifetimes"
      catch _ => s.restore
  -- `Fresh n ?βs X`: lifetimes named `#βi`, which no lifetime of a crate is
  let tyF := if ty.isAppOfArity ``Fresh 3 then ty else ty'
  if tyF.isAppOfArity ``Fresh 3 then
    let βs ← instantiateMVars tyF.getAppArgs[1]!
    if unknownList βs then
      if let some n ← evalNat (← instantiateMVars tyF.getAppArgs[0]!) |>.run then
        let s ← saveState
        for e in (βs.listLit?.map (·.2)).getD [βs] do
          if e.isMVar then e.mvarId!.setKind .natural
        -- the names are fresh: keep them, and prove the conjuncts below
        unless ← isDefEq βs (← freshLfts n) do s.restore
  -- equalities: unification
  if ty'.isAppOfArity ``Eq 3 then
    -- equalities of finite sets (`Block.symbolicIds b = ∅`): by computation, as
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
    -- `?βs.length = n`, `?βs` lifetimes: the lifetimes opening a binder
    -- (Compat-FnPtr), which any list of `n` lifetimes does
    if (← instantiateMVars args[1]!).isAppOfArity ``List.length 2 then
      let l ← instantiateMVars (args[1]!.getArg! 1)
      if unknownList l then
        let rhs ← instantiateMVars args[2]!
        let rhs ← if rhs.hasMVar then pure rhs else reduce rhs
        if let some n ← evalNat rhs |>.run then
          if (args[1]!.getArg! 0).isConstOf ``Lifetime then
            for e in (l.listLit?.map (·.2)).getD [l] do
              if e.isMVar then e.mvarId!.setKind .natural
            if ← isDefEq l (← freshLfts n) then
              if ← tryDecide g then return
            s.restore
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
    -- a closed bounded existential (`∃ j < n, …`): by computation
    if !ty.hasMVar && !ty.hasFVar then
      if ← tryDecide g then return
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
    -- a quantifier over a computed list (`∀ c ∈ openFree(β⃗, C), …`): compute
    -- the list, then split it
    if let .forallE _ _ (.forallE _ hyp _ _) _ := ty' then
      if hyp.isAppOfArity ``Membership.mem 5 then
        let L ← instantiateMVars hyp.getAppArgs[3]!
        if !L.hasLooseBVars && !L.hasMVar && !L.hasFVar && L.listLit?.isNone then
          let s ← saveState
          -- over a finite set (`∀ a ∈ τ.tyvars, …`): one conjunct per element
          let extra := if (← whnfR (← inferType L)).isAppOf ``Finset then
            #[``Finset.forall_mem_union, ``Finset.forall_mem_insert,
              ``Finset.forall_mem_empty_iff, ``Finset.mem_singleton, ``forall_eq,
              ``List.foldl_cons, ``List.foldl_nil, ``Finset.empty_union]
            else #[]
          match ← simpNorm? g extra with
          | some none => return
          | some (some g') =>
            try
              solve g' depth
              return
            catch _ => s.restore
          | none => pure ()
    -- an implication whose hypothesis is decidably false (`LftDead Γ α → …`
    -- for a live `α`)
    if let .forallE _ hyp body _ := ty' then
      if !body.hasLooseBVars && (← isProp hyp) && !(← instantiateMVars hyp).hasMVar then
        let s ← saveState
        if let some [h] ← tryApply g ``imp_of_not then
          if ← tryDecide h then return
        s.restore
    -- `MatchShrOk`'s side condition: the declared type matched has a constructor
    if (ty'.find? (·.isConstOf ``TypeDecl.constructors)).isSome then
      if ← closesWith g (evalTactic (← `(tactic| (
          intro T αs τs T_d he hT
          cases he
          simp [BorrowCheck.BC.DeclCtx.HasTypeDecl] at hT
          subst hT
          simp)))) then
        return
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
  -- `List.Forall₂ R l l'` (environment subtyping): the elements one by one, at
  -- the same depth, so that the length of an environment does not consume the
  -- search depth
  if ty'.isAppOfArity ``List.Forall₂ 5 then
    let s ← saveState
    try
      let mut g := g
      let mut go := true
      while go do
        let ty ← whnfR (← instantiateMVars (← g.getType))
        let l ← whnfR ty.getAppArgs[3]!
        if l.isAppOf ``List.nil then
          let [] ← g.apply (← mkConstWithFreshMVarLevels ``List.Forall₂.nil)
            | throwError "bc_solve: Forall₂"
          go := false
        else
          -- the head and tail of an unknown right list are data goals,
          -- determined by unification: keep the premise and the tail
          let gs ← g.apply (← mkConstWithFreshMVarLevels ``List.Forall₂.cons)
          let gs ← gs.filterM fun g' => return !(← g'.isAssigned) && (← isProp (← g'.getType))
          let some t ← gs.findM? fun g' => return (← whnfR (← g'.getType)).isAppOf ``List.Forall₂
            | throwError "bc_solve: Forall₂"
          let [h] := gs.filter (· != t) | throwError "bc_solve: Forall₂"
          -- an unchanged binding of an environment subtyping: `x = x ∧ τ ≤ τ`,
          -- by Subtype-Refl (without searching)
          let ht := (← instantiateMVars (← h.getType)).headBeta
          let mut done := false
          if ht.isAppOfArity ``And 2 && !ht.hasMVar then
            let l := ht.getArg! 0
            let r ← whnfR (ht.getArg! 1)
            if l.isAppOfArity ``Eq 3 && r.isAppOfArity ``SubtypeM 7 then
              let v ← whnfD (r.getArg! 5)
              let w ← whnfD (r.getArg! 6)
              let x ← whnfD (l.getArg! 1)
              let y ← whnfD (l.getArg! 2)
              if v == w && x == y then
                let s' ← saveState
                try
                  let ra := r.getAppArgs
                  let pr := mkAppN (mkConst ``SubtypeM.refl) (ra.extract 0 6)
                  let pl ← mkEqRefl (← instantiateMVars (l.getArg! 1))
                  h.assign (mkApp4 (mkConst ``And.intro) l (ht.getArg! 1) pl pr)
                  done := true
                catch _ => s'.restore
          unless done do solve h depth
          g := t
      return
    catch _ => s.restore
  -- `Env.Subtype` (defined by recursion on the bindings): binding by binding
  if ty'.isAppOfArity ``Env.Subtype 5 then
    let s ← saveState
    if let some gs ← tryApply g ``Env.Subtype.of_forall₂ then
      try
        solveAll gs depth
        return
      catch _ => s.restore
  if ty'.isAppOfArity ``LftCtx.Le 2 then
    for c in [``lftCtx_le_refl, ``lftCtx_le_of_subsets, ``lftCtx_le_of_implied] do
      let s ← saveState
      if let some gs ← tryApply g c then
        try
          solveAll gs depth
          return
        catch _ => s.restore
    failAt depth m!"bc_solve: cannot prove the context inclusion{indentExpr ty}"
  -- `SubtypeM … (fn<n>(…)) (fn<n'>(…))` (Subtype-FnPtr): the fresh lifetimes
  -- `#γ`, `#δ`, the target's binder opened with `#β0, …`, and the source's
  -- instantiated with each choice among those (and `#δ`)
  if ty'.isAppOfArity ``SubtypeM 7 then
    let v ← whnfD (← instantiateMVars ty'.getAppArgs[5]!)
    let v' ← whnfD (← instantiateMVars ty'.getAppArgs[6]!)
    -- equal types: Subtype-Refl
    if v.isAppOfArity ``Ty.fnPtr 4 && v == v' then
      let s ← saveState
      try
        let gs ← g.apply (← mkConstWithFreshMVarLevels ``SubtypeM.refl)
        for g' in gs do
          unless ← g'.isAssigned do g'.refl
        return
      catch _ => s.restore
    if v.isAppOfArity ``Ty.fnPtr 4 && v'.isAppOfArity ``Ty.fnPtr 4 && v != v' then
      if let (some n, some n') ← (do
          return (← (evalNat (← instantiateMVars v.getAppArgs[0]!)).run,
            ← (evalNat (← instantiateMVars v'.getAppArgs[0]!)).run)) then
        let lft (x : String) := mkApp (mkConst ``Lifetime.mk) (mkStrLit x)
        let βs := (List.range n').map fun i => s!"#β{i}"
        let cands := (βs ++ ["#δ"]).map lft
        let rec choices : Nat → List (List Expr)
          | 0 => [[]]
          | k + 1 => (choices k).flatMap fun c => cands.map (· :: c)
        for ιs in choices n do
          let s ← saveState
          try
            -- `SubtypeM.fnPtrOld` with `γ` (10), `δ` (11), `β⃗` (20), `ι⃗` (21) given
            let c ← mkConstWithFreshMVarLevels ``SubtypeM.fnPtrOld
            let (xs, _, _) ← forallMetaTelescopeReducing (← inferType c) (some 22)
            for (i, e) in [(10, lft "#γ"), (11, lft "#δ"), (20, ← freshLfts n'),
                (21, ← mkListLit (mkConst ``Lifetime) ιs)] do
              unless ← isDefEq xs[i]! e do throwError "bc_solve: Subtype-FnPtr"
            let gs ← g.apply (mkAppN c xs)
            let gs ← gs.filterM fun g' => return !(← g'.isAssigned)
            -- `replace_dead(Γ, γ, τ) = fn<…>(…)`: rewrite `replace_dead` into its
            -- computable form, then the usual search (which evaluates it)
            for g' in gs do
              let t ← instantiateMVars (← g'.getType)
              if t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOf ``Ty.replaceDead then
                setGoals [g']
                let lemmas ← simpLemmasFor g'
                evalTactic (← `(tactic| rw [Ty.replaceDead, substDead_eq_substDeadB]))
                let extra ← #[``Ty.mapOptLifetimes, ``LftVar.mapFree, ``substDeadB,
                    ``LftCtx.ofLists, ``List.mem_toFinset, ``List.mem_cons, ``List.not_mem_nil,
                    ``Lifetime.mk.injEq, ``or_false, ``or_true, ``if_true, ``if_false,
                    ``List.map_cons, ``List.map_nil].mapM fun n =>
                  `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
                let lemmas := lemmas ++ extra
                evalTactic (← `(tactic| simp (disch := bc_decide) only [$lemmas,*]))
                for g'' in ← getGoals do solve g'' depth
            -- the contexts `Γ' = Γ.freshBelow γ`, `Γ'' = Γ'.extend β⃗ …`
            for g' in ← gs.filterM fun g' => return !(← g'.isAssigned) do
              let t ← instantiateMVars (← g'.getType)
              if t.isAppOfArity ``Eq 3 && (t.getArg! 1).isMVar &&
                  (t.getArg! 0).isConstOf ``LftCtx then
                if ← isDefEq (t.getArg! 1) (t.getArg! 2) then
                  g'.assign (← mkEqRefl (← instantiateMVars (t.getArg! 2)))
            -- the freshness of `#γ` and `#δ` (closed `γ ∉ X`): computed, the
            -- lifetimes of `Γ''` bounded by those of `Γ` (`not_mem_extend_freshBelow`)
            for g' in ← gs.filterM fun g' => return !(← g'.isAssigned) do
              let t ← instantiateMVars (← g'.getType)
              if t.isAppOfArity ``Not 1 && !t.hasMVar then
                let lemmas ← simpLemmasFor g'
                let fresh ← `(tactic|
                  simp [$lemmas,*, LftCtx.ofLists, LftCtx.lifetimes, LftConstraint.lifetimes])
                unless ← closesWith g' (evalTactic fresh) do
                  let s' ← saveState
                  try
                    let [h] ← g'.apply (← mkConstWithFreshMVarLevels ``not_mem_extend_freshBelow)
                      | throwError "bc_solve: freshness"
                    unless ← closesWith h (evalTactic fresh) do throwError "bc_solve: freshness"
                  catch _ => s'.restore
            solveAll (← orderGoals (← gs.filterM fun g' => return !(← g'.isAssigned))) depth
            return
          catch e =>
            trace[bc] "Subtype-FnPtr with ι⃗ = {ιs}: {e.toMessageData}"
            s.restore
  -- `LftLe ((Γ'.extend β⃗ C).freshBelow δ) α β`: reflexivity, or a constraint
  -- of `C` (Subtype-FnPtr)
  if ty'.isAppOfArity ``LftLe 3 then
    let Γ ← instantiateMVars (ty'.getArg! 0)
    if Γ.isAppOfArity ``LftCtx.freshBelow 2 && (Γ.getArg! 0).isAppOfArity ``LftCtx.extend 3 then
      for c in [``LftLe.refl, ``lftLe_freshBelow_extend_of_mem] do
        let s ← saveState
        try
          let gs ← g.apply (← mkConstWithFreshMVarLevels c)
          for g' in gs do
            unless ← g'.isAssigned do
              unless ← simpCloseWith g' #[``LftCtx.ofLists, ``LftCtx.freshBelow] do
                throwError "bc_solve: constraint in an opened context"
          return
        catch _ => s.restore
  -- `LftLive ((Γ'.extend β⃗ C).freshBelow δ) ι`: the innermost context of
  -- Subtype-FnPtr, which kills nothing when the constraints have live longer ends
  if ty'.isAppOfArity ``LftLive 2 then
    let Γ ← instantiateMVars (ty'.getArg! 0)
    if Γ.isAppOfArity ``LftCtx.freshBelow 2 && (Γ.getArg! 0).isAppOfArity ``LftCtx.extend 3 then
      let s ← saveState
      try
        let gs ← g.apply (← mkConstWithFreshMVarLevels ``lftLive_freshBelow_extend)
        for g' in gs do
          unless ← simpCloseWith g' #[``LftCtx.ofLists, ``LftCtx.freshBelow] do
            throwError "bc_solve: liveness in an opened context"
        return
      catch _ => s.restore
  -- `Ty.WellFormed D Δ (fn<n>(…))`: the binder opened with the lifetimes
  -- `#βi` (any lifetimes do)
  if ty'.isAppOfArity ``Ty.WellFormed 3 then
    let v ← whnfR (← instantiateMVars ty'.getAppArgs[2]!)
    if v.isAppOfArity ``Ty.fnPtr 4 then
      if let some n ← evalNat (← instantiateMVars v.getAppArgs[0]!) |>.run then
        let s ← saveState
        try
          let gs ← g.apply (← mkAppOptM ``Ty.WellFormed.fnPtr
            #[none, none, none, none, none, none, none, some (← freshLfts n)])
          solveAll (← orderGoals gs) depth
          return
        catch _ => s.restore
  -- `Ty.PlainTy` at a declared type: the declared types reachable from it
  if ty'.isAppOfArity ``Ty.PlainTy 3 then
    let τ ← whnfR (← instantiateMVars (ty'.getArg! 2))
    if τ.isAppOfArity ``Ty.adt 3 then
      if let .lit (.strVal t) := (← instantiateMVars (τ.getArg! 0)).consumeMData then
        let L ← plainReach (← instantiateMVars (ty'.getArg! 0)) t
        let s ← saveState
        try
          let gs ← g.apply (mkApp (← mkConstWithFreshMVarLevels ``Ty.PlainTy.adt_lft) (toExpr L))
          solveAll (← orderGoals gs) (depth - 1)
          return
        catch _ => s.restore
  -- `PlainOn` at a list: declaration by declaration
  if ty'.isAppOf ``DeclCtx.PlainOn then
    if ← closesWith g (evalTactic (← `(tactic| (
        apply BorrowCheck.BC.DeclCtx.plainOn_of_list
        simp [BorrowCheck.BC.Constructor.types, forall_and, BorrowCheck.BC.Ty.PlainField,
          BorrowCheck.BC.TypeDecl.lftIdx, BorrowCheck.BC.Ty.adtNames, BorrowCheck.BC.Ty.adtNamesL])))) then
      return
  -- the global premises on the declarations (`FirmDecls`, `PlainDecls`): field by field
  if ty'.isAppOf ``DeclCtx.FirmDecls || ty'.isAppOf ``DeclCtx.PlainDecls then
    if ← closesWith g (evalTactic (← `(tactic| (
        intro T T_d h n υ hυ
        have hm := List.mem_of_find?_eq_some h
        have hc : υ ∈ T_d.constructors.flatMap BorrowCheck.BC.Constructor.types := by
          simp only [BorrowCheck.BC.TypeDecl.ctor] at hυ
          cases hn : T_d.constructors[n]? with
          | none => simp [hn, BorrowCheck.BC.Constructor.types] at hυ
          | some c => rw [hn] at hυ; exact List.mem_flatMap.2 ⟨c, List.mem_of_getElem? hn, hυ⟩
        clear hυ h n
        revert υ
        revert hm
        revert T_d
        simp [BorrowCheck.BC.Constructor.types, forall_and, forall_eq', BorrowCheck.BC.Ty.FirmField,
          BorrowCheck.BC.Ty.PlainField,
          BorrowCheck.BC.TypeDecl.lftIdx])))) then
      return
  -- judgements: their constructors
  if let some h := ty'.getAppFn.constName? then
    if let some (.inductInfo info) := (← getEnv).find? h then
      if h == ``LftLe then
        solveLftLe g
        return
      let extra := (extraRules.lookup h).getD []
      let ctors := info.ctors.filter (!lateCtors.contains ·) ++
        info.ctors.filter (lateCtors.contains ·)
      let args := ty'.getAppArgs
      for c₀ in ctors ++ extra do
        if skippedCtors.contains c₀ then continue
        -- a rule restated with its former equation premises (`…Old`, proof
        -- layer) is searched in that form: the equations are solved by the
        -- normalizing equality procedure rather than by unification
        let cOld := c₀.appendAfter "Old"
        let c := if (← getEnv).contains cOld then cOld else c₀
        -- rule indexing: skip a rule whose shape premise `x = C …` contradicts
        -- the head constructor of the corresponding argument
        if ← ctorExcluded c args then continue
        let s ← saveState
        if let some gs ← tryApply g c then
          try
            solveAll (← orderGoals gs) (depth - 1)
            return
          catch _ => s.restore
      failAt depth m!"bc_solve: no rule applies to{indentExpr ty}"
  -- definitions (`Env.EndLifetimes`, `Env.Subtype`, …): unfold them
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
  if ← closesWith g (do evalTactic (← `(tactic| rw [lftLe_iff_lftLeB]; bc_decide))) then
    return
  if ← closesWith g (do evalTactic (← `(tactic|
      (simp only [LftCtx.killOpt, killSet_eq_killSetB, lftLe_iff_lftLeB]; bc_decide)))) then
    return
  failAt 1 m!"bc_solve: cannot prove the lifetime constraint{indentExpr (← g.getType)}"

end

/-- Run the search on `g`; on failure, report the deepest failure. -/
def solveTopImpl (g : MVarId) (depth : Nat := 64) : TacticM Unit := do
  deepestFailure.set (1000000, m!"")
  try
    solve g depth
  catch _ =>
    let (_, msg) ← deepestFailure.get
    throwError msg

/-- The proofs of the closed goals already proved by `solveTop` (the same side
    conditions recur along the branches of a function). -/
initialize solveCache : IO.Ref (Std.HashMap Expr Expr) ← IO.mkRef {}

/-- The declaration the cache is for: proofs are reused within one declaration
    only (they may mention its auxiliary lemmas), never in an `example`. -/
initialize solveCacheDecl : IO.Ref Name ← IO.mkRef .anonymous

def solveTop (g : MVarId) (depth : Nat := 64) : TacticM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let decl := (← Term.getDeclName?).getD .anonymous
  let cacheable := false && !decl.isAnonymous && (decl.toString.splitOn "_example").length == 1
  if (← solveCacheDecl.get) != decl then
    solveCache.set {}
    solveCacheDecl.set decl
  let closed := cacheable && !ty.hasMVar
  if closed then
    if let some pf := (← solveCache.get)[ty]? then
      let lctx ← getLCtx
      if (pf.find? fun e => e.isFVar && !lctx.contains e.fvarId!).isNone then
        g.assign pf
        return
  let tyR ← whnfR ty
  let h := (tyR.getAppFn.constName?.map toString).getD "?"
  let t0 ← (IO.monoNanosNow : BaseIO Nat)
  bcTimed ("solveTop:" ++ h) (solveTopImpl g depth)
  let t1 ← (IO.monoNanosNow : BaseIO Nat)
  if (← getOptions).getBool `bc.slowGoals false && t1 - t0 > 60000000 then
    logInfo m!"slow ({(t1 - t0) / 1000000} ms): {ty}"
  if closed then
    let pf ← instantiateMVars (mkMVar g)
    if !pf.hasMVar then solveCache.modify (·.insert ty pf)

/-- `bc_solve`: prove the main goal by the generic search. -/
elab "bcf_solve" : tactic => do
  let g ← getMainGoal
  solveTop g
  setGoals []


end BorrowCheck.BC.Tactics.Frag
