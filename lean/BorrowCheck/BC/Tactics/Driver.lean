/-
  BorrowCheck.BC.Tactics.Driver — step-by-step borrow-checking tactics

  The goals are weakest preconditions `WPBlock 𝒟 Δ Γ Ω b Q`
  (`BorrowCheck.BC.Proofs.Tactics.WP`): the block `b` is evaluated from the
  lifetime context `Γ` and the environment `Ω`, and its outcomes must satisfy `Q`.

  - `bc_borrow_checks`: reduce `𝒟.BorrowChecks` to one `WPBlock` goal per
    function; `bc_borrow_checks h`, with `h : X.Externals.BorrowChecks ext`, for
    a crate with external declarations; `bc_borrow_checks h using f₁, …` with
    one theorem `fᵢ : ∀ hwf, f_d.BorrowChecks 𝒟 hwf` per function, each proved
    from `bc_function` (which reduces it to the `WPBlock` goal of `f_d`).
  - `bc_step`, `bc_step with 'α 'β`: evaluate the next statement. The lifetimes
    are those chosen by the borrow rules (loan lifetime `α`, then borrow lifetime
    `β`): a mutable or shared borrow needs `β ≤ α` (one lifetime for both
    usually), a reserved borrow `α ≤ β` (`α` the activation lifetime). A plain
    `bc_step` on a finished block leaves it (or rejoins at a join); `bc_step
    with` first leaves the finished blocks, then evaluates the next assignment.
    `bc_drop 'α` evaluates the borrow `_dk = &mut p` of a drop, promising
    `⊥(τ)` as `drop_glue` requires (after adding `α ≤ 'static`, which it also
    requires). The side conditions are proved by `bc_solve`. A `switch` or a `match`
    produces one goal per branch (the branches starting with `abort` are
    closed); `return` checks the conditions of `𝒟 ⊢ f_d ✓`; `loop` takes the
    current state as loop invariant, which every `continue` must re-establish.
    A function pointer `for<'x…> f::<…>` opens its binder with the fresh
    lifetimes `#β0, #β1, …` (no lifetime of a crate has such a name); a call
    through a pointer `(op)::<'α…>(…)` needs its lifetime arguments live and
    the constraints of the pointer type satisfied (`bc_fresh`, `bc_constraint`).
  - `bc_storage_dead`: the end of the storage of a local, `_xk = &mut x;
    _uk = storage_dead::<'static, 'α, τ>(move _xk);` (a fresh `α`, the borrow
    promising `⊥(τ)`, the call, the end of `α`, `bc_clean`), in one step by the
    derived rule `wpBlock_storageDead` when the end of `α` leaves the rest of the
    environment unchanged (`BorrowCheck.BC.Proofs.Tactics.StorageDead`).
  - `bc_drop_glue`: the drop of a place, `_dk = &mut p; _rk = drop_glue::<'static,
    'α, τ>(move _dk);` (a fresh `α`, `bc_drop 'α`, the call, the end of `α`,
    `bc_clean`), the `match` on `_rk` being left to the next step; in one step
    by the derived rule `wpBlock_dropGlue` when it applies
    (`BorrowCheck.BC.Proofs.Tactics.DropGlue`).
  - `bc_run`: `bc_step` (or `bc_storage_dead`) until no step applies.
  - Reorganizations before the next statement: `bc_fresh 'α`
    (Reorg-FreshLifetime), `bc_constraint 'α 'β` (Reorg-AddConstraint `α ≤ β`),
    `bc_end 'α …` (Reorg-EndLifetimes), `bc_forget x …` (Reorg-Subtype, turning
    the variables `x …` into `⊥`), `bc_clean` (Reorg-Subtype removing the dead
    loans and borrows, and activating the reserved borrows), `bc_collapse 'α 'β`
    (Reorg-CollapseLifetimes, replacing `α` by the equal lifetime `β`),
    `bc_unfold x …` (Reorg-Subtype unfolding the outermost structs of `x …`, of
    every variable without argument, into their constructor, before accessing
    their fields).
  - Existential lifetimes (`BorrowCheck.BC.Proofs.Tactics.Exists`):
    `bc_fold p with 'g… as τ` (Reorg-Fold at `p`, hiding `'g…`; `as τ` gives
    the folded type, by default without lifetime arguments), `bc_reveal p with
    'g…` (Reorg-Unfold at `p`, revealing the existential lifetimes as the fresh
    `'g…`), `bc_forget_mut p { fold q with 'g… as τ, … }`
    (Reorg-Forget-MutableBorrow of the borrow at `p`, its kill-step folding the
    constructor applications at the places `q` below `*p`), and `bc_step with
    'g…` on a `match` whose constructors have existential lifetimes, revealed
    as the fresh `'g…` (by default `#γ0`, `#γ1`, …).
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
import BorrowCheck.BC.Proofs.Tactics.StorageDead
import BorrowCheck.BC.Proofs.Tactics.DropGlue
import BorrowCheck.BC.Proofs.Tactics.Exists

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
deriving instance ToExpr for PathElem

/-- `evalExpr`, confined here: the closed term `e` of type `ty` (which must be
    the Lean type `α`) compiled and run. Its results are only used to build terms
    that the kernel checks again. -/
unsafe def evalClosedImpl (α : Type) (ty e : Expr) : MetaM α := evalExpr α ty e

@[implemented_by evalClosedImpl]
opaque evalClosed (α : Type) (ty e : Expr) : MetaM α

/-- Replace the free variables `ext : X.Externals` (the unknown parts of the
    external declarations of the crate `X`: a structure of lists) by the
    structure of empty lists. Used for evaluation only: the evaluated term is then proved
    equal to the original one, which holds when its value does not depend on
    `ext`. -/
def elimExt (e : Expr) : MetaM Expr := do
  let mut e := e
  for fv in (collectFVars {} e).fvarIds do
    let ty ← whnfR (← fv.getType)
    let some X := ty.constName? | continue
    unless X.getString! == "Externals" && isStructure (← getEnv) X do continue
    let ctor := (getStructureCtor (← getEnv) X).name
    let some nils ← forallTelescope (← inferType (mkConst ctor)) fun xs _ => do
        let mut out := #[]
        for x in xs do
          let t ← whnfR (← inferType x)
          unless t.isAppOfArity ``List 1 do return none
          out := out.push (← mkAppOptM ``List.nil #[t.appArg!])
        return some out
      | continue
    e := e.replaceFVarId fv (mkAppN (mkConst ctor) nils)
  return e

/-! Decoding of the closed terms built from constructors (the output of
`toExpr`), possibly updated by `Env.update`/`List.set`: much faster than
`evalExpr`, which compiles the term. -/

namespace Decode

def str? : Expr → Option String
  | .lit (.strVal s) => some s
  | .mdata _ e => str? e
  | _ => none

def nat? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => e.nat?

def list? {α : Type} (f : Expr → Option α) (e : Expr) : Option (List α) := Id.run do
  let mut acc : Array α := #[]
  let mut e := e.consumeMData
  for _ in [0:100000] do
    if e.isAppOfArity ``List.nil 1 then return some acc.toList
    unless e.isAppOfArity ``List.cons 3 do return none
    let some x := f (e.getArg! 1) | return none
    acc := acc.push x
    e := (e.getArg! 2).consumeMData
  return none

def option? {α : Type} (f : Expr → Option α) (e : Expr) : Option (Option α) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Option.none 1 then some none
  else if e.isAppOfArity ``Option.some 2 then (f (e.getArg! 1)).map some
  else none

def bool? (e : Expr) : Option Bool :=
  match e.consumeMData.constName? with
  | some ``Bool.true => some true
  | some ``Bool.false => some false
  | _ => none

def lifetime? (e : Expr) : Option Lifetime :=
  let e := e.consumeMData
  if e.isAppOfArity ``Lifetime.mk 1 then (str? (e.getArg! 0)).map (⟨·⟩) else none

def lftVar? (e : Expr) : Option LftVar :=
  let e := e.consumeMData
  if e.isAppOfArity ``LftVar.free 1 then (lifetime? (e.getArg! 0)).map .free
  else if e.isAppOfArity ``LftVar.bound 1 then
    let b := (e.getArg! 0).consumeMData
    if b.isAppOfArity ``BoundLft.mk 2 then do
      return .bound ⟨← nat? (b.getArg! 0), ← nat? (b.getArg! 1)⟩
    else none
  else none

def lvc? (e : Expr) : Option LftVarConstraint :=
  let e := e.consumeMData
  if e.isAppOfArity ``LftVarConstraint.mk 2 then do
    return ⟨← option? lftVar? (e.getArg! 0), ← option? lftVar? (e.getArg! 1)⟩
  else none

def intTy? (e : Expr) : Option IntTy :=
  match e.consumeMData.constName? with
  | some ``IntTy.u8 => some .u8 | some ``IntTy.u16 => some .u16
  | some ``IntTy.u32 => some .u32 | some ``IntTy.u64 => some .u64
  | some ``IntTy.u128 => some .u128 | some ``IntTy.usize => some .usize
  | some ``IntTy.i8 => some .i8 | some ``IntTy.i16 => some .i16
  | some ``IntTy.i32 => some .i32 | some ``IntTy.i64 => some .i64
  | some ``IntTy.i128 => some .i128 | some ``IntTy.isize => some .isize
  | _ => none

def litVal? (e : Expr) : Option Literal.Val :=
  let e := e.consumeMData
  if e.isAppOfArity ``Literal.Val.bool 1 then (bool? (e.getArg! 0)).map .bool
  else if e.isAppOfArity ``Literal.Val.int 2 then do
    let τ ← intTy? (e.getArg! 0)
    let bv := (e.getArg! 1).consumeMData
    unless bv.isAppOfArity ``BitVec.ofNat 2 do none
    return .int τ (BitVec.ofNat τ.width (← nat? (bv.getArg! 1)))
  else none

def litTy? (e : Expr) : Option Literal.Ty :=
  let e := e.consumeMData
  if e.isConstOf ``Literal.Ty.bool then some .bool
  else if e.isAppOfArity ``Literal.Ty.int 1 then (intTy? (e.getArg! 0)).map .int
  else if e.isAppOfArity ``Literal.Ty.val 1 then (litVal? (e.getArg! 0)).map .val
  else none

def symbolId? (e : Expr) : Option SymbolId :=
  let e := e.consumeMData
  if e.isAppOfArity ``SymbolId.mk 1 then (nat? (e.getArg! 0)).map (⟨·⟩) else none

partial def value? (e : Expr) : Option Value := do
  let e := e.consumeMData
  let .const c _ := e.getAppFn | none
  let a := e.getAppArgs
  let lv := option? lftVar?
  match c, a.size with
  | ``Value.lit, 1 => return .lit (← litTy? a[0]!)
  | ``Value.var, 1 => return .var (← str? a[0]!)
  | ``Value.tuple, 1 => return .tuple (← list? value? a[0]!)
  | ``Value.mutBorrow, 3 => return .mutBorrow (← lv a[0]!) (← value? a[1]!) (← value? a[2]!)
  | ``Value.shrBorrow, 2 => return .shrBorrow (← lv a[0]!) (← value? a[1]!)
  | ``Value.mutLoan, 2 => return .mutLoan (← lv a[0]!) (← value? a[1]!)
  | ``Value.shrLoan, 2 => return .shrLoan (← lv a[0]!) (← value? a[1]!)
  | ``Value.resBorrow, 4 =>
    return .resBorrow (← lv a[0]!) (← value? a[1]!) (← lv a[2]!) (← value? a[3]!)
  | ``Value.resLoan, 5 =>
    return .resLoan (← lv a[0]!) (← value? a[1]!) (← value? a[2]!) (← lv a[3]!) (← value? a[4]!)
  | ``Value.box, 1 => return .box (← value? a[0]!)
  | ``Value.adt, 3 => return .adt (← str? a[0]!) (← list? lv a[1]!) (← list? value? a[2]!)
  | ``Value.cons, 4 =>
    return .cons (← str? a[0]!) (← nat? a[1]!) (← list? value? a[2]!) (← list? value? a[3]!)
  | ``Value.bot, 1 => return .bot (← value? a[0]!)
  | ``Value.fnPtr, 4 =>
    return .fnPtr (← nat? a[0]!) (← list? lvc? a[1]!) (← list? value? a[2]!) (← value? a[3]!)
  | ``Value.symbolic, 2 => return .symbolic (← symbolId? a[0]!) (← litTy? a[1]!)
  | ``Value.ifThenElse, 3 => return .ifThenElse (← symbolId? a[0]!) (← value? a[1]!) (← value? a[2]!)
  | _, _ => none

def binding? (e : Expr) : Option (String × Value) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Prod.mk 4 then do return (← str? (e.getArg! 2), ← value? (e.getArg! 3))
  else none

mutual
partial def bindings? (e : Expr) : Option (List (String × Value)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Env.bindings 1 then return (← env? (e.getArg! 0)).bindings
  if e.isAppOfArity ``List.set 4 then
    return (← bindings? (e.getArg! 1)).set (← nat? (e.getArg! 2)) (← binding? (e.getArg! 3))
  if e.isAppOfArity ``HAppend.hAppend 6 then
    return (← bindings? (e.getArg! 4)) ++ (← bindings? (e.getArg! 5))
  list? binding? e

partial def env? (e : Expr) : Option Env := do
  let e := e.consumeMData
  if e.isAppOfArity ``Env.mk 1 then return ⟨← bindings? (e.getArg! 0)⟩
  if e.isAppOfArity ``Env.update 3 then
    return (← env? (e.getArg! 0)).update (← nat? (e.getArg! 1)) (← value? (e.getArg! 2))
  none
end

end Decode

/-- Evaluate an environment, closed after `elimExt`: decoded when built from
    constructors, compiled and run otherwise. -/
def evalEnvImpl (e : Expr) : MetaM (Option Env) := do
  let e ← instantiateMVars e
  let e ← if e.hasFVar then elimExt e else pure e
  if e.hasFVar || e.hasMVar then return none
  if let some Ω := Decode.env? e then return some Ω
  try
    return some (← evalClosed Env (mkConst ``Env) e)
  catch _ => return none

def evalEnv? (e : Expr) : MetaM (Option Env) :=
  bcTimed "evalEnv" (evalEnvImpl e)

/-- A goal `Forall₂ (fun υ xτ => R υ (Value.substFunDecl f_d αs τs xτ.2)) υs l` (the
    arguments of a call against the inputs of the callee) replaced by
    `Forall₂ R υs l'`, `l'` the computed list of the instantiated input types
    (`List.forall₂_map_right_iff`). -/
def rewriteArgSigs (ctx : Simp.Context) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``List.Forall₂ 5 && !ty.hasMVar do return none
  let #[α, _, R, υs, l] := ty.getAppArgs | return none
  let .lam _ _ (.lam _ _ _ _) _ := R | return none
  lambdaTelescope R fun xs body => do
    let #[υ, xτ] := xs | return none
    -- the instantiated type of the input `xτ`
    let mut S? : Option Expr := none
    let mut todo : List Expr := [body]
    while !todo.isEmpty do
      match todo with
      | [] => pure ()
      | e :: rest =>
        todo := rest
        if e.isAppOfArity ``Value.substFunDecl 4 && e.appArg! == mkApp3 (mkConst ``Prod.snd [0, 0])
            (mkConst ``String) (mkConst ``Value) xτ then
          S? := some e
          todo := []
        else
          match e with
          | .app f a => todo := f :: a :: todo
          | .mdata _ b => todo := b :: todo
          | _ => pure ()
    let some S := S? | return none
    withLocalDeclD `τ (mkConst ``Value) fun τ => do
      let body' := body.replace fun e => if e == S then some τ else none
      if body'.containsFVar xτ.fvarId! then return none
      let R' ← mkLambdaFVars #[υ, τ] body'
      let F ← mkLambdaFVars #[xτ] S
      let some r ← simpSig? ctx (← mkAppM ``List.map #[F, l]) | return none
      let g' ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``List.Forall₂ [0, 0]) #[α, mkConst ``Value, R', υs, r.expr]) (← g.getTag)
      -- `Forall₂ R' υs (l.map F)`, then `Forall₂ (fun υ xτ => R' υ (F xτ)) υs l`
      let hmap ← mkEqMPR (← mkCongrArg (mkApp4 (mkConst ``List.Forall₂ [0, 0]) α
        (mkConst ``Value) R' υs) (← r.getProof)) g'
      let pf ← mkAppM ``Iff.mp #[← mkAppOptM ``List.forall₂_map_right_iff
        #[none, none, none, R', F, υs, l], hmap]
      unless ← isDefEq (← inferType pf) ty do return none
      g.assign pf
      return some g'.mvarId!

/-- In the goals `gs` (the premises of a call), the lookup of the callee
    solved first, then every closed instantiated signature type
    `Value.substFunDecl f_d αs τs τ` rewritten to its value with a dedicated
    simp set (the general normalization of `bc_solve` is much slower on these
    terms), and the instantiated input types of the arguments computed
    (`rewriteArgSigs`). -/
def evalSignatures (gs : List MVarId) (solveLookup : MVarId → TacticM Unit) :
    TacticM (List MVarId) := bcTimed "evalSignatures" do
  for g in gs do
    unless ← g.isAssigned do
      if (← instantiateMVars (← g.getType)).isAppOf ``DeclCtx.HasFunDecl then solveLookup g
  let ctx ← sigSimpCtx
  let mut out : Array MVarId := #[]
  for g in gs do
    if ← g.isAssigned then
      out := out.push g
      continue
    if let some g' ← rewriteArgSigs ctx g then
      out := out.push g'
      continue
    let g ← rewriteSigs g ctx
    out := out.push g
  return out.toList

/-- The arguments `𝒟 Δ Γ Ω b Q` of a `WPBlock` goal. -/
def wpBlockArgs? (g : MVarId) : MetaM (Option (Array Expr)) := do
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``WPBlock 6 then return some ty.getAppArgs else return none

/-- Run a tactic on a single goal, returning the new goals. -/
def runOn (g : MVarId) (tac : Syntax) : TacticM (List MVarId) := do
  setGoals [g]
  evalTactic tac
  getGoals

/-- The elements of a closed finite set, computed by evaluation (in the order
    of its underlying list). -/
unsafe def evalFinsetImpl (α : Type) (αe : Expr) (s : Expr) : MetaM (List α) := do
  let m ← evalExpr (Multiset α) (mkApp (mkConst ``Multiset [0]) αe)
    (mkApp2 (mkConst ``Finset.val [0]) αe s)
  return Quot.unquot m

@[implemented_by evalFinsetImpl]
opaque evalFinset (α : Type) (αe : Expr) (s : Expr) : MetaM (List α)

/-- Replace the lifetime context of a `WPBlock` goal by `LftCtx.ofLists` (its
    sets computed by evaluation, and proved equal by `decide`). -/
def normLftCtxImpl (g : MVarId) : TacticM MVarId := do
  let some args ← wpBlockArgs? g | return g
  -- the extensions `Γ ∪ {β⃗, C}` (Reorg-Unfold, Eval-Match-Adt) are first rewritten
  -- into their computable form
  let mut g := g
  let mut args := args
  let Γ₀ ← instantiateMVars args[2]!
  if Γ₀.containsConst (fun n => n == ``LftCtx.extend || n == ``LftCtx.addLives ||
      n == ``LftCtx.extendConstraints) && !Γ₀.hasMVar then
    let s ← saveState
    try
      let mut thms : SimpTheorems := {}
      for n in [``extend_eq_extendB, ``addLives_eq_extendB, ``extendConstraints_image_toFinset,
          ``killSet_eq_killSetB, ``LftCtx.kill] do
        thms ← if (← getConstInfo n).isThm then thms.addConst n else thms.addDeclToUnfold n
      let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      let (r, _) ← Meta.simp Γ₀ ctx
      if r.expr != Γ₀ then
        let g' ← mkFreshExprSyntheticOpaqueMVar
          (mkAppN (mkConst ``WPBlock) (args.set! 2 r.expr)) (← g.getTag)
        g.assign (← mkAppM ``wpBlock_congr_lftCtx #[← r.getProof, g'])
        g := g'.mvarId!
        args := args.set! 2 r.expr
    catch _ => s.restore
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
      unless ← closesWith h.mvarId! (evalTactic (← `(tactic| bc_decide))) do
        throwError "bc: cannot normalize the lifetime context"
    let Γ' := mkApp2 ofl h₁ h₂
    let heq ← mkFreshExprMVar (← mkEq Γ Γ')
    unless ← closesWith heq.mvarId! (evalTactic (← `(tactic|
        exact lftCtx_eq_ofLists (by bc_decide) (by bc_decide) (by bc_decide)))) do
      throwError "bc: cannot normalize the lifetime context"
    let g' ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN (mkConst ``WPBlock) (args.set! 2 Γ')) (← g.getTag)
    g.assign (← mkAppM ``wpBlock_congr_lftCtx #[heq, g'])
    return g'.mvarId!
  catch _ =>
    s.restore
    return g

def normLftCtx (g : MVarId) : TacticM MVarId :=
  bcTimed "normLftCtx" (normLftCtxImpl g)

/-- Normalize the environment of a `WPBlock` goal (see `normGoal`), after
    rewriting a lifetime context `kill(Γ, Α)` into its computable form. -/
def normEnvImpl (g : MVarId) : TacticM MVarId := do
  let some args ← wpBlockArgs? g | return g
  let mut g := g
  if args[2]!.isAppOf ``LftCtx.killSet then
    let [g'] ← runOn g (← `(tactic| refine wpBlock_congr_lftCtx (killSet_eq_killSetB _ _) ?_))
      | throwError "bc: cannot rewrite the lifetime context"
    g := g'
  let some args ← wpBlockArgs? g | return g
  -- `end_Γ` (End-FnPtr) is defined with a classical test: the environment is
  -- first rewritten with its computable version
  let mut args := args
  let mut rewrote := false
  let Ω₀ ← instantiateMVars args[3]!
  if Ω₀.containsConst (fun n => n == ``endConstraints || n == ``LftCtx.endLft) then
    let s ← saveState
    try
      let mut thms : SimpTheorems := {}
      for n in [``endConstraints, ``endLft_eq_endLftB, ``killSet_eq_killSetB, ``endLftB,
          ``addLives_live, ``List.not_mem_nil, ``false_and, ``exists_false,
          ``Finset.filter_false, ``Finset.notMem_empty, ``not_false_eq_true,
          ``Finset.filter_true, ``if_true, ``if_false, ``Option.map_some, ``Option.map_none,
          ``LftVar.openLft, ``LftVarConstraint.toFree, ``LftVar.toFree?, ``LftVar.ofOpt,
          ``Option.bind_some, ``Option.bind_none, ``List.map_cons, ``List.map_nil,
          ``List.getElem?_cons_zero, ``List.getElem?_cons_succ, ``ite_true, ``ite_false] do
        thms ← if (← getConstInfo n).isThm then thms.addConst n else thms.addDeclToUnfold n
      let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[thms])
        (congrTheorems := ← getSimpCongrTheorems)
      let (r₁, _) ← Meta.simp Ω₀ ctx
      -- the closed conditions of the remaining `if`s (membership in finite sets),
      -- decided by the kernel
      let mut thms₂ := thms
      let mut seen : Array Expr := #[]
      let rec collect (e : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
        match e with
        | .app f a =>
          let acc := collect f (collect a acc)
          if e.isAppOfArity ``ite 5 then
            let c := e.getArg! 1
            if !c.hasLooseBVars && !c.hasMVar && !c.hasFVar then acc.push (c, e.getArg! 2) else acc
          else acc
        | .lam _ t b _ => collect b (collect t acc)
        | .mdata _ b => collect b acc
        | _ => acc
      for (c, inst) in collect r₁.expr #[] do
        if seen.contains c then continue
        seen := seen.push c
        let d := mkApp2 (mkConst ``Decidable.decide) c inst
        let env ← getEnv
        let lctx ← getLCtx
        if Kernel.isDefEq env lctx d (mkConst ``Bool.true) |>.toOption |>.getD false then
          let pf := mkApp3 (mkConst ``of_decide_eq_true) c inst
            (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
          thms₂ ← thms₂.add (.other `bcCond) #[] pf
        else if Kernel.isDefEq env lctx d (mkConst ``Bool.false) |>.toOption |>.getD false then
          let pf := mkApp3 (mkConst ``of_decide_eq_false) c inst
            (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
          thms₂ ← thms₂.add (.other `bcCond) #[] pf
      let ctx₂ ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[thms₂])
        (congrTheorems := ← getSimpCongrTheorems)
      let (r₂, _) ← Meta.simp r₁.expr ctx₂
      let r ← r₁.mkEqTrans r₂
      if r.expr != Ω₀ then
        let g' ← mkFreshExprSyntheticOpaqueMVar
          (mkAppN (mkConst ``WPBlock) (args.set! 3 r.expr)) (← g.getTag)
        g.assign (← mkAppM ``wpBlock_congr_env #[← r.getProof, g'])
        g := g'.mvarId!
        args := args.set! 3 r.expr
        rewrote := true
    catch _ => s.restore
  let some Ω ← evalEnv? args[3]! | return g
  let Ωe := toExpr Ω
  if Ωe == args[3]! then return g
  g.withContext do
  let lemmas ← simpLemmasFor g
  let s ← saveState
  let h ← mkFreshExprMVar (← mkEq args[3]! Ωe)
  -- after the rewriting of the ends of lifetimes, the environment is equal to
  -- `Ωe` by computation on finite sets, which `rfl` is slow to unfold: checked
  -- by the kernel's definitional equality
  let Ω ← instantiateMVars args[3]!
  let byKernel := rewrote && !Ω.hasFVar && !Ω.hasMVar &&
    (Kernel.isDefEq (← getEnv) (← getLCtx) Ω Ωe |>.toOption |>.getD false)
  if byKernel then
    h.mvarId!.assign (← mkEqRefl Ωe)
  else unless ← closesWith h.mvarId! (evalTactic (← `(tactic| first | rfl | simp [$lemmas,*] | simp only [$lemmas,*]))) do
    s.restore
    return g
  let g' ← mkFreshExprSyntheticOpaqueMVar
    (mkAppN (mkConst ``WPBlock) (args.set! 3 Ωe)) (← g.getTag)
  g.assign (← mkAppM ``wpBlock_congr_env #[h, g'])
  return g'.mvarId!

def normEnv (g : MVarId) : TacticM MVarId :=
  bcTimed "normEnv" (normEnvImpl g)

/-- Replace the environment of a `WPBlock` goal by its normal form (computed by
    evaluation, and proved equal by `rfl` or by `simp` with the equations of the
    BC functions), and its lifetime context by `LftCtx.ofLists` (`normLftCtx`). -/
def normGoal (g : MVarId) : TacticM MVarId := do
  normLftCtx (← normEnv g)

/-! ### Postconditions and side conditions -/

def isPost (ty : Expr) : Bool :=
  ty.isAppOf ``SeqPost || ty.isAppOf ``FunPost || ty.isAppOf ``LoopPost ||
    ty.isAppOf ``WPBlock

mutual

/-- Continue after a statement: the rest of the block after a successful
    outcome, or the final conditions. Returns the remaining `WPBlock` goals. -/
partial def post (g : MVarId) : TacticM (List MVarId) := do
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``SeqPost 5 then
    let r := ty.appArg!.getAppArgs[0]!
    let gs ← if r.isConstOf ``Result.unit then
        runOn g (← `(tactic| rw [SeqPost.unit]))
      else
        runOn g (← `(tactic| rw [SeqPost.of_ne_unit (by bc_decide)]))
    let mut out := []
    for g' in gs do out := out ++ (← post g')
    return out
  if ty.isAppOfArity ``LoopPost 6 then
    let r ← whnfD ty.appArg!.getAppArgs[0]!
    let lem : Term ←
      if r.isConstOf ``Result.return then `(loopPost_return)
      else if r.isAppOf ``Result.break then
        if (← (evalNat r.appArg!).run) == some 0 then `(loopPost_break_zero)
        else `(loopPost_break_succ)
      else if r.isAppOf ``Result.continue then
        if (← (evalNat r.appArg!).run) == some 0 then `(loopPost_continue_zero)
        else `(loopPost_continue_succ)
      else throwError "bc: a loop body cannot terminate normally"
    let gs ← runOn g (← `(tactic| apply $lem))
    return ← sides gs
  if ty.isAppOfArity ``JoinPost 4 then
    let r := ty.appArg!.getAppArgs[0]!
    unless r.isConstOf ``Result.unit do
      let gs ← runOn g (← `(tactic| rw [JoinPost.of_ne_unit (by bc_decide)]))
      let mut out := []
      for g' in gs do out := out ++ (← post g')
      return out
    return [g]
  if ty.isAppOfArity ``FunPost 4 then
    -- the locals all bottom: by computation (`funPost_of`)
    let s ← saveState
    try
      let gs ← runOn g (← `(tactic| apply funPost_of (by bc_decide)))
      for g' in gs do
        unless ← g'.isAssigned do solveTop g'
      return []
    catch _ => s.restore
    for g' in ← runOn g (← `(tactic| simp only [FunPost])) do
      solveTop g'
    return []
  if ty.isAppOfArity ``WPBlock 6 then return [← normGoal g]
  return [g]

/-- Prove the side conditions among `gs` and continue with the postconditions. -/
partial def sides (gs : List MVarId) : TacticM (List MVarId) := do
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
def splitBranches (g : MVarId) : TacticM (List MVarId) := do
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

/-- The names of the existential lifetimes revealed for the constructors of the
    type declaration `T_d` (a closed term, possibly applied to `ext`): taken in
    order from `names`, then `#γ0`, `#γ1`, … (no lifetime of a crate has such
    a name); one list per constructor. -/
def existentialNames (T_d : Expr) (names : Array String) : TacticM (List (List Lifetime)) := do
  let e ← elimExt (← instantiateMVars T_d)
  let f ← withLocalDeclD `c (mkConst ``Constructor) fun c => do
    mkLambdaFVars #[c] (← mkAppM ``List.length #[← mkAppM ``Constructor.«exists» #[c]])
  let cs ← mkAppM ``TypeDecl.constructors #[e]
  let counts ← evalClosed (List Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
    (← mkAppM ``List.map #[f, cs])
  let total := counts.foldl (· + ·) 0
  unless names.isEmpty || names.size == total do
    throwError "bc: the constructors have {total} existential lifetimes, {names.size} given"
  let mut i := 0
  let mut out := #[]
  for n in counts do
    let mut l := #[]
    for _ in [0:n] do
      l := l.push (⟨names.getD i s!"#γ{i}"⟩ : Lifetime)
      i := i + 1
    out := out.push l.toList
  return out.toList

/-- Evaluate an assignment's rvalue with explicit borrow lifetimes; with `bot`,
    a mutable borrow promising `⊥(τ)` (the borrow passed to `drop_glue`). -/
def rvWith (g : MVarId) (lfts : Array Term) (bot : Bool := false) : TacticM Unit := do
  let rules : List Term ← match lfts with
    | #[α, β] =>
      if bot then pure [← `(EvalRv.mutBorrow (α := $α) (β := $β) (τ_c := ?τ_c) (τ_p := Value.bot ?τ_c))]
      else pure [← `(EvalRv.mutBorrow (α := $α) (β := $β)),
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
      -- the unknowns of the rule (`?τ_c`) are computed by the premises
      for g' in gs do
        unless ← isProp (← g'.getType) do g'.setKind .natural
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
def subtypeToImpl (f : Env → Env) : TacticM Unit := do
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

def subtypeTo (f : Env → Env) : TacticM Unit :=
  bcTimed "subtypeTo(clean/forget)" (subtypeToImpl f)

/-- Close the branches that start with `abort` (they have no outcome). -/
def closeAborts (gs : List MVarId) : TacticM (List MVarId) := do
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
def evalLftCtx (Γ : Expr) :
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
def mkOfLists (live frozen : List Lifetime) (cs : List LftConstraint) :
    TacticM Expr := do
  let ofl := mkAppN (mkConst ``LftCtx.ofLists) #[toExpr live, toExpr frozen, toExpr cs]
  let .forallE _ h₁ty b _ ← whnf (← inferType ofl) | throwError "bc: LftCtx.ofLists"
  let h₁ ← mkFreshExprMVar h₁ty
  let .forallE _ h₂ty _ _ ← whnf (b.instantiate1 h₁) | throwError "bc: LftCtx.ofLists"
  let h₂ ← mkFreshExprMVar h₂ty
  for h in [h₁, h₂] do
    unless ← closesWith h.mvarId! (evalTactic (← `(tactic| bc_decide))) do
      throwError "bc: the constraints of the join mention lifetimes which are not live"
  return mkApp2 ofl h₁ h₂

/-- The name of a lifetime `'a` (`lftP`). -/
def lftName (stx : Syntax) : String := stx[1].getId.toString (escape := false)

/-- A type of a hint, elaborated with the declarations `table` of the crate of the
    goal, and evaluated. -/
def evalHintTy (table : BorrowCheck.BC.Syntax.Table) (stx : Syntax) : TacticM Value := do
  let t ← BorrowCheck.BC.Syntax.runTerm stx (BorrowCheck.BC.Syntax.trTy stx) table
  let e ← Term.elabTerm t (some (mkConst ``Value))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if let some v := Decode.value? e then return v
  evalClosed Value (mkConst ``Value) e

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
def joinState (g : MVarId) (hint : Syntax) : TacticM (Expr × Expr) := g.withContext do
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
def reorgTo (g : MVarId) (Γj Ωj : Expr) : TacticM MVarId := do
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
          (by simp only [LftCtx.fresh]; bc_decide) rfl rfl) ?_))
      | throwError "bc: cannot create the lifetime '{α.name}"
    g := g'
  for c in csJ.filter (!csB.contains ·) do
    let a ← `(({ name := $(quote c.shorter.name) } : Lifetime))
    let b ← `(({ name := $(quote c.longer.name) } : Lifetime))
    let [g'] ← runOn g (← `(tactic|
        refine wpBlock_directReorg (DirectReorg.addConstraint (α := $a) (β := $b)
          (by simp only [LftLive]; bc_decide) (by simp only [LftLive]; bc_decide)
          rfl rfl) ?_))
      | throwError "bc: cannot add the constraint '{c.longer.name}: '{c.shorter.name}"
    g := g'
  let Γs ← g.withContext (Term.exprToSyntax Γj)
  let [g'] ← runOn g (← `(tactic|
      refine wpBlock_directReorg (DirectReorg.equiv (Γ' := $Γs)
        (lftCtx_le_of_lftLeB (by bc_decide) (by bc_decide) (by bc_decide))
        (lftCtx_le_of_lftLeB (by bc_decide) (by bc_decide) (by bc_decide))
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
def rejoin (g : MVarId) : TacticM Unit := do
  let some args ← wpBlockArgs? g | throwError "bc: not a block evaluation goal"
  let Q ← instantiateMVars args[5]!
  let Γj := Q.getAppArgs[0]!
  let Ωj := Q.getAppArgs[1]!
  let g ← reorgTo g Γj Ωj
  let gs ← runOn g (← `(tactic| exact wpBlock_nil Relation.ReflTransGen.refl (JoinPost.unit rfl rfl)))
  unless gs.isEmpty do throwError "bc: cannot close the branch at the join"

/-- Run `x`, prefixing its failure with the premise `what` it was proving. -/
def premise {α : Type} (tac what : String) (x : TacticM α) : TacticM α := do
  try x catch e => throwError "{tac}: cannot prove {what}:{indentD e.toMessageData}"

/-- `apply e` keeping the new goals in the order of the premises of `e`. -/
def applyInOrder (g : MVarId) (e : Term) : TacticM (List MVarId) := g.withContext do
  let e ← Term.withSynthesize (elabTermForApply e)
  g.apply e { newGoals := .all }

/-- The unassigned propositional goals among `gs`, in order; the others (the data
    of the rule, computed by unification) become natural metavariables. -/
def propGoals (gs : List MVarId) : TacticM (List MVarId) := do
  let mut out := #[]
  for g in gs do
    if ← g.isAssigned then continue
    if ← isProp (← g.getType) then out := out.push g else g.setKind .natural
  return out.toList

/-- Prove `Fresh n γs X` for concrete lifetimes `γs`. -/
def solveFresh (g : MVarId) : TacticM Unit := do
  unless ← closesWith g (solveTop g) do
    unless ← closesWith g (evalTactic (← `(tactic| (unfold BorrowCheck.BC.Fresh; bc_decide)))) do
      throwError "bc: the lifetimes are not fresh{indentExpr (← g.getType)}"

/-- Eval-Match-Adt revealing the existential lifetimes of the matched
    constructor as the fresh lifetimes `exNames` (`existentialNames`). -/
def matchExStep (g : MVarId) (exNames : Array String) : TacticM (List MVarId) := do
  let γsTy ← mkArrow (mkConst ``Nat) (← mkAppM ``List #[mkConst ``Lifetime])
  let γsM ← mkFreshExprMVar γsTy
  let γsS ← g.withContext (Term.exprToSyntax γsM)
  let gs ← applyInOrder g (← `(wpStmt_matchAdtEx (γs := $γsS)))
  let [hacc, hdecl, hlt, hcover, hbranches] ← propGoals gs
    | throwError "bc_step: unexpected goals for a match"
  let hdeclTy ← instantiateMVars (← hdecl.getType)
  solveTop hacc
  solveTop hdecl
  let T_d ← instantiateMVars hdeclTy.appArg!
  let L := toExpr (← existentialNames T_d exNames)
  let γsV ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    mkLambdaFVars #[k] (← mkAppM ``Option.getD
      #[← mkAppM ``GetElem?.getElem? #[L, k], ← mkAppOptM ``List.nil #[mkConst ``Lifetime]])
  unless ← isDefEq γsM γsV do throwError "bc_step: cannot set the existential lifetimes"
  let _ ← runOn hlt (← `(tactic| bc_decide))
  let _ ← runOn hcover (← `(tactic| bc_decide))
  let mut newGoals := []
  for bg in ← splitBranches hbranches do
    let gs ← runOn bg (← `(tactic| refine ⟨?_, ?_, ?_, ?_, ?_⟩))
    let mut props := #[]
    for g' in gs do
      if ← isProp (← g'.getType) then props := props.push g'
      -- the environment of the branch is computed by the write
      else g'.setKind .natural
    let #[hf, hns, hw, hbr] := props | throwError "bc_step: unexpected goals for a branch"
    solveFresh hf
    -- no existential lifetime: no condition on the shared loans and borrows
    let [hns] ← runOn hns (← `(tactic| intro hne)) | throwError "bc_step: noshared"
    unless ← closesWith hns (evalTactic (← `(tactic| (exfalso; apply hne; bc_decide)))) do
      solveTop hns
    solveTop hw
    newGoals := newGoals ++ (← closeAborts (← post (← normGoal hbr)))
  return newGoals

/-- Evaluate the statement of the `WPStmt` goal `g`; returns the remaining
    block-evaluation goals (continuations, branches). -/
def stmtStep (g : MVarId) (lfts : Array Term) (bot : Bool := false)
    (exNames : Array String := #[]) :
    TacticM (List MVarId) := bcTimed "stmtStep" do
  let mut newGoals : List MVarId := []
  let ty ← instantiateMVars (← g.getType)
  let s ← whnfD ty.getAppArgs[4]!
  let some c := s.getAppFn.constName? | throwError "bc_step: unknown statement"
  unless lfts.isEmpty || c == ``Statement.assign || c == ``Statement.match do
    throwError "bc_step: `with` applies to an assignment or a match only"
  if c == ``Statement.assign then
    let gs ← runOn g (← `(tactic| apply wpStmt_assign))
    if !lfts.isEmpty then
      rvWith gs.head! lfts bot
    newGoals ← sides gs
  else if c == ``Statement.call then
    let gs ← runOn g (← `(tactic| apply wpStmt_call'))
    newGoals ← sides (← evalSignatures gs solveTop)
  else if c == ``Statement.callPtr then
    newGoals ← sides (← runOn g (← `(tactic| apply wpStmt_callPtr')))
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
          exact fun _ => cover_bool (by bc_decide) (by bc_decide)))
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
    -- the constructors without existential lifetimes: `wpStmt_matchAdt'`
    let noEx ← if viaCons.isSome || !exNames.isEmpty then pure none else
      try
        s'.restore
        match ← runOn g (← `(tactic| apply wpStmt_matchAdt')) with
        | hacc :: hdecl :: hlt :: hcover :: hnoex :: hbranches :: _ =>
          solveTop hacc
          solveTop hdecl
          let _ ← runOn hlt (← `(tactic| bc_decide))
          let _ ← runOn hcover (← `(tactic| bc_decide))
          let _ ← runOn hnoex (← `(tactic| bc_decide))
          pure (some hbranches)
        | _ => pure none
      catch _ => pure none
    match viaCons with
    | some gs => newGoals ← closeAborts gs
    | none =>
      match noEx with
      | none =>
        -- existential lifetimes revealed as fresh lifetimes (Eval-Match-Adt)
        s'.restore
        newGoals ← matchExStep g exNames
      | some hbranches =>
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
  else
    throwError "bc_step: unsupported statement {c}"
  return newGoals

/-- Leave the finished blocks of the main goal (`{ }` followed by the rest of
    an enclosing block), so that the main goal starts with a statement. -/
def leaveFinished : TacticM Unit := do
  let mut go := true
  while go do
    go := false
    let g ← getMainGoal
    let rest := (← getUnsolvedGoals).tail
    let some args ← wpBlockArgs? g | return
    if (← whnfD args[4]!).isAppOf ``List.nil && (← instantiateMVars args[5]!).isAppOf ``SeqPost then
      let gs ← sides (← runOn g (← `(tactic| apply wpBlock_nil Relation.ReflTransGen.refl)))
      setGoals (gs ++ rest)
      go := gs.length == 1

/-- Evaluate the next statement of the main `WPBlock` goal (with `lfts`, the
    next assignment, after leaving the finished blocks). -/
def step (lfts : Array Term) (bot : Bool := false) (exNames : Array String := #[]) :
    TacticM Unit := do
  unless lfts.isEmpty do leaveFinished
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
    newGoals ← stmtStep g lfts bot exNames
  setGoals (newGoals ++ rest.tail)

syntax (name := bcStep) "bc_step" (&" with" (ppSpace BorrowCheck.BC.Syntax.lftP)+)? : tactic

@[tactic bcStep] def evalBcStep : Tactic := fun stx => do
  let lfts ← if stx[1].getNumArgs == 0 then pure #[] else stx[1][1].getArgs.mapM lftTerm
  -- on a `match`, the lifetimes name the revealed existential lifetimes
  let names := if stx[1].getNumArgs == 0 then #[] else stx[1][1].getArgs.map lftName
  step lfts (exNames := names)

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

@[tactic bcJoin] def evalBcJoin : Tactic := fun stx => do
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

@[tactic bcReorg] def evalBcReorg : Tactic := fun stx => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let (Γj, Ωj) ← joinState g stx[1]
  let g' ← reorgTo g Γj Ωj
  setGoals (g' :: rest)

/-- `bc_loop hint`: evaluate the next statement, a `loop`, with the state of the
    hint as loop invariant (the current state is first reorganized into it). -/
syntax (name := bcLoop) "bc_loop" bcStateHint : tactic

@[tactic bcLoop] def evalBcLoop : Tactic := fun stx => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let (Γj, Ωj) ← joinState g stx[1]
  let g' ← reorgTo g Γj Ωj
  setGoals (g' :: rest)
  step #[]

/-! ### Reorganizations -/

/-- Reorg-FreshLifetime with the lifetime `a`. -/
def freshLft (a : Term) : TacticM Unit := do
  evalTactic (← `(tactic|
    refine wpBlock_directReorg (DirectReorg.freshLifetime (α := $a)
      (by simp only [LftCtx.fresh]; bc_decide) rfl rfl) ?_))

elab "bc_fresh " α:BorrowCheck.BC.Syntax.lftP : tactic => do
  freshLft (← lftTerm α)

elab "bc_constraint " α:BorrowCheck.BC.Syntax.lftP β:BorrowCheck.BC.Syntax.lftP : tactic => do
  let a ← lftTerm α
  let b ← lftTerm β
  evalTactic (← `(tactic|
    refine wpBlock_directReorg (DirectReorg.addConstraint (α := $a) (β := $b)
      (by simp only [LftLive]; bc_decide) (by simp only [LftLive]; bc_decide)
      rfl rfl) ?_))

/-- `bc_drop 'α`: evaluate the borrow `_dk = &mut p` of a drop, with loan and
    borrow lifetime `α`, promising `⊥(τ)` as `drop_glue` requires. -/
syntax (name := bcDrop) "bc_drop " BorrowCheck.BC.Syntax.lftP : tactic

/-- The borrow `_dk = &mut p` of a drop (or of a `storage_dead`), with loan and
    borrow lifetime `α`, promising `⊥(τ)`, after adding `α ≤ 'static`. -/
def dropBorrow (α : Term) : TacticM Unit := do
  -- `drop_glue<'static, 'a, T>` requires `'a ≤ 'static`
  let s ← saveState
  try
    evalTactic (← `(tactic|
      refine wpBlock_directReorg (DirectReorg.addConstraint (α := $α)
        (β := ({ name := "static" } : Lifetime))
        (by simp only [LftLive]; bc_decide) (by simp only [LftLive]; bc_decide)
        rfl rfl) ?_))
  catch _ => s.restore
  step #[α, α] (bot := true)

@[tactic bcDrop] def evalBcDrop : Tactic := fun stx => do
  dropBorrow (← lftTerm stx[1])

/-- `bc_collapse 'α 'β`: Reorg-CollapseLifetimes, replacing `α` by `β` in the
    lifetime context and the environment (`α` and `β` must be equal in the
    current context, and `α` must not be frozen). -/
syntax (name := bcCollapse) "bc_collapse " BorrowCheck.BC.Syntax.lftP BorrowCheck.BC.Syntax.lftP :
  tactic

@[tactic bcCollapse] def evalBcCollapse : Tactic := fun stx => do
  let a ← lftTerm stx[1]
  let b ← lftTerm stx[2]
  let rest := (← getUnsolvedGoals).tail
  let gs ← runOn (← getMainGoal) (← `(tactic|
    refine wpBlock_directReorg
      (DirectReorg.collapseLifetimes (σ := fun x => if x = $a then $b else x) (α := $a) (β := $b)
        (by exact if_pos rfl)
        ⟨by rw [lftLe_iff_lftLeB]; bc_decide, by rw [lftLe_iff_lftLeB]; bc_decide⟩
        (by bc_decide)
        (fun _ h => if_neg h) rfl rfl) ?_))
  let [g] := gs | throwError "bc_collapse: unexpected goals"
  setGoals ((← normGoal g) :: rest)

syntax (name := bcEnd) "bc_end" (ppSpace BorrowCheck.BC.Syntax.lftP)+ : tactic

/-- Reorg-EndLifetimes of the lifetimes `lfts`. -/
def endLftsImpl (lfts : Array Term) : TacticM Unit := do
  let rest := (← getUnsolvedGoals).tail
  let gs ← runOn (← getMainGoal) (← `(tactic|
    apply wpBlock_directReorg (DirectReorg.endLifetimes (Alpha := List.toFinset [$lfts,*])
      ?_ ?_ ?_ rfl)))
  let gs ← gs.filterM fun g => return !(← g.isAssigned)
  let find (c : Name) : TacticM MVarId := do
    for g in gs do
      if (← instantiateMVars (← g.getType)).isAppOf c then return g
    throwError "bc_end: missing goal {c}"
  let hctx ← find ``NoOutliveFrozen
  let hendable ← find ``Endable
  let hend ← find ``Env.EndLifetimes
  let hwp ← find ``WPBlock
  let _ ← runOn hctx (← `(tactic|
    simp only [NoOutliveFrozen, killSet_eq_killSetB, LftLive]; bc_decide))
  let [hend] ← runOn hend (← `(tactic| rw [killSet_eq_killSetB]))
    | throwError "bc_end: cannot rewrite the lifetime context"
  solveTop hend
  let [hendable] ← runOn hendable (← `(tactic| rw [killSet_eq_killSetB]))
    | throwError "bc_end: cannot rewrite the lifetime context"
  solveTop hendable
  let g ← normGoal hwp
  setGoals (g :: rest)

def endLfts (lfts : Array Term) : TacticM Unit :=
  bcTimed "endLfts" (endLftsImpl lfts)

@[tactic bcEnd] def evalBcEnd : Tactic := fun stx => do
  endLfts (← stx[1].getArgs.mapM lftTerm)

syntax (name := bcForget) "bc_forget" (ppSpace colGt ident)+ : tactic

@[tactic bcForget] def evalBcForget : Tactic := fun stx => do
  let xs := stx[1].getArgs.toList.map fun x => x.getId.toString (escape := false)
  subtypeTo (Env.forget · xs)

/-- `bc_clean`: Reorg-Subtype removing the dead loans, forgetting the dead
    borrows, and activating the reserved borrows and loans whose activation
    lifetime is dead. -/
elab "bc_clean" : tactic => subtypeTo Env.clean

/-- The first two statements of the block of a `WPBlock` goal. -/
def nextTwoStmts? (g : MVarId) : MetaM (Option (Expr × Expr)) := do
  let some args ← wpBlockArgs? g | return none
  let b ← whnfD args[4]!
  unless b.isAppOfArity ``List.cons 3 do return none
  let b' ← whnfD b.appArg!
  unless b'.isAppOfArity ``List.cons 3 do return none
  return some (← whnfD b.appFn!.appArg!, ← whnfD b'.appFn!.appArg!)

/-- The string of a string literal. -/
def strLit? : Expr → Option String
  | .lit (.strVal s) => some s
  | _ => none

/-- The lifetime names (`{ name := "x" }`) occurring in `e`. -/
partial def lftNames (e : Expr) (acc : List String := []) : List String :=
  match e with
  | .app f a =>
    if e.isAppOfArity ``Lifetime.mk 1 then
      match strLit? a with
      | some n => if acc.contains n then acc else n :: acc
      | none => acc
    else lftNames f (lftNames a acc)
  | .mdata _ b => lftNames b acc
  | _ => acc

/-- The variable `x` of a place `x` without projections. -/
def placeVar? (p : Expr) : MetaM (Option String) := do
  let p ← whnfD p
  unless p.isAppOfArity ``Place.mk 2 do return none
  unless (← whnfD (p.getArg! 1)).isAppOf ``List.nil do return none
  return strLit? (← whnfD (p.getArg! 0))

/-- Evaluate a value, closed after `elimExt`. -/
def evalValue? (e : Expr) : MetaM (Option Value) := do
  let e ← instantiateMVars e
  let e ← if e.hasFVar then elimExt e else pure e
  if e.hasFVar || e.hasMVar then return none
  if let some v := Decode.value? e then return some v
  try
    return some (← evalClosed Value (mkConst ``Value) e)
  catch _ => return none

/-- Close an equation `a = b` between closed terms by `Eq.refl`, checked by the
    kernel's definitional equality (on large environments, the elaborator's
    `rfl` exceeds the maximal recursion depth). -/
def closeByKernelRfl (g : MVarId) : MetaM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (_, a, b) := ty.eq? | return false
  if ty.hasMVar then return false
  unless Kernel.isDefEq (← getEnv) (← getLCtx) a b |>.toOption |>.getD false do return false
  g.assign (← mkEqRefl a)
  return true

/-- The premises of `wpBlock_storageDead`, in the order they are proved:
    first those whose proofs or solutions occur in the types of the others
    (`hs`, the declaration `f_d` of the function, the output `τ_out`). -/
def storageDeadPremises : List String :=
  ["hs", "hα", "hαβ", "hβs", "hnd", "hΓ₂", "hx", "hτ_x", "hxk", "hv_xk", "huk", "hv_uk",
   "hij", "hik", "hjk", "hdecl", "hout", "hrest", "hout_stable"]

/-- `bc_storage_dead` in one step, by the derived rule `wpBlock_storageDead`:
    the pair `s₁ = (_xk = &mut x)`, `s₂ = (_uk = storage_dead::<'static, 'α, τ>(move _xk))`
    at the head of the block of `g`, with the fresh `α` named `n` and the
    lifetimes `revive` of `τ` made live for the call. The end of `α` over the
    rest of the environment is checked by `Env.endStableExceptB` (by the kernel).
    Returns the goal after the pair. -/
def storageDeadLemma (g : MVarId) (s₁ s₂ : Expr) (n : String) (revive : List String) :
    TacticM MVarId := bcTimed "storageDeadLemma" <| g.withContext do
  let some args ← wpBlockArgs? g | throwError "bc_storage_dead: no block"
  unless s₁.isAppOfArity ``Statement.assign 2 do throwError "bc_storage_dead: not a borrow"
  let some xk ← placeVar? (s₁.getArg! 0) | throwError "bc_storage_dead: not a local"
  let rv ← whnfD (s₁.getArg! 1)
  unless rv.isAppOfArity ``Rvalue.mutBorrow 1 do throwError "bc_storage_dead: not a borrow"
  let some x ← placeVar? rv.appArg! | throwError "bc_storage_dead: not a local"
  let some uk ← placeVar? (s₂.getArg! 0) | throwError "bc_storage_dead: not a local"
  let some Ω ← evalEnv? args[3]! | throwError "bc_storage_dead: cannot evaluate the environment"
  let (some i, some j, some k) := (Ω.findVarPos x, Ω.findVarPos xk, Ω.findVarPos uk)
    | throwError "bc_storage_dead: unknown variable"
  let (some τx, some vxk, some vuk) := (Ω.lookup i, Ω.lookup j, Ω.lookup k)
    | throwError "bc_storage_dead: unknown variable"
  let (live, frozen, cs) ← evalLftCtx (← instantiateMVars args[2]!)
  let α : Lifetime := ⟨n⟩
  let static : Lifetime := ⟨"static"⟩
  let βs : List Lifetime := revive.map (⟨·⟩)
  let Γ₂ ← mkOfLists (sortLfts (live ++ βs ++ [α])) (sortLfts frozen)
    (sortCs (cs ++ [⟨α, static⟩]))
  let stx (e : Expr) : TacticM Term := Term.exprToSyntax e
  let gs ← bcTimed "sd:apply" <| runOn g (← `(tactic| apply wpBlock_storageDead (Γ₂ := $(← stx Γ₂))
    (α := $(← stx (toExpr α))) (s := $(← stx (toExpr static))) (βs := $(← stx (toExpr βs)))
    (i := $(quote i)) (j := $(quote j)) (k := $(quote k)) (τ_x := $(← stx (toExpr τx)))
    (v_xk := $(← stx (toExpr vxk))) (v_uk := $(← stx (toExpr vuk)))))
  let mut byName : Std.HashMap String MVarId := {}
  let mut others : Array MVarId := #[]
  let mut hwp? : Option MVarId := none
  for g' in gs do
    let tag := (← g'.getTag).components.getLast?.map (·.toString) |>.getD ""
    if (← instantiateMVars (← g'.getType)).isAppOf ``WPBlock then hwp? := some g'
    else if storageDeadPremises.contains tag then byName := byName.insert tag g'
    else others := others.push g'
  let some hwp := hwp? | throwError "bc_storage_dead: no continuation"
  let decideTac ← `(tactic| bc_decide)
  for name in storageDeadPremises do
    let some h := byName[name]? | throwError "bc_storage_dead: missing premise {name}"
    if ← h.isAssigned then continue
    bcTimed ("sd:" ++ name) do
    match name with
    | "hΓ₂" =>
      unless ← closesWith h (evalTactic (← `(tactic|
          exact lftCtx_eq_ofLists (by bc_decide) (by bc_decide) (by bc_decide)))) do
        throwError "bc_storage_dead: the lifetime context of the call"
    | "hx" | "hτ_x" | "hxk" | "hv_xk" | "huk" | "hv_uk" =>
      unless ← closeByKernelRfl h do throwError "bc_storage_dead: cannot prove {name}"
    | "hdecl" => solveTop h
    | "hout" =>
      let ty ← instantiateMVars (← h.getType)
      let some v ← evalValue? ty.appFn!.appArg!
        | throwError "bc_storage_dead: cannot evaluate the output of the call"
      unless ← isDefEq ty.appArg! (toExpr v) do throwError "bc_storage_dead: the output"
      let lemmas ← simpLemmasFor h
      unless ← closeByKernelRfl h <||> closesWith h (evalTactic (← `(tactic|
          first | rfl | simp only [$lemmas,*] | simp [$lemmas,*]))) do
        throwError "bc_storage_dead: cannot compute the output of the call"
    | _ =>
      unless ← closesWith h (evalTactic decideTac) do
        throwError "bc_storage_dead: the check {name} fails"
  bcTimed "sd:others" do
    for h in ← evalSignatures others.toList solveTop do
      if ← h.isAssigned then continue
      if ← isProp (← h.getType) then
        let tag := (← h.getTag).components.getLast?.map (·.toString) |>.getD ""
        bcTimed ("sdo:" ++ tag) (solveTop h)
  bcTimed "sd:normGoal" (normGoal hwp)

/-- `bc_storage_dead`: evaluate `_xk = &mut x; _uk = storage_dead::<'static,
    'α, τ>(move _xk);` (the end of the storage of `x`), after leaving the
    finished blocks: the lifetimes of `τ` that are not live made live (fresh),
    a fresh `α`, the borrow promising `⊥(τ)` (`bc_drop 'α`), the call, then the
    end of `α` and of the lifetimes made live, and `bc_clean`. The whole
    sequence is first tried in one step with the derived rule
    `wpBlock_storageDead` (when the rest of the environment is unchanged by the
    end of `α`), then step by step. -/
elab "bc_storage_dead" : tactic => do
  leaveFinished
  let some (s₁, s₂) ← nextTwoStmts? (← getMainGoal)
    | throwError "bc_storage_dead: no statement"
  unless s₂.isAppOfArity ``Statement.call 5 do throwError "bc_storage_dead: not a storage_dead"
  let f ← whnfD (s₂.getArg! 1)
  unless strLit? f == some "storage_dead" do throwError "bc_storage_dead: not a storage_dead"
  let αs ← whnfD (s₂.getArg! 2)
  let some (_, [_, α]) := αs.listLit? | throwError "bc_storage_dead: unexpected lifetimes"
  let some n := strLit? (← whnfD α).appArg! | throwError "bc_storage_dead: unexpected lifetime"
  let a : Term ← `(({ name := $(quote n) } : Lifetime))
  -- the lifetimes of `τ` that are not live (ended, or never created): live
  -- again for the call, ended with `α` after it
  let some args ← wpBlockArgs? (← getMainGoal) | throwError "bc_storage_dead: no block"
  let Γ ← instantiateMVars args[2]!
  let live ← try
      pure ((← evalFinset Lifetime (mkConst ``Lifetime) (← mkAppM ``LftCtx.live #[Γ])).map (·.name))
    catch _ => pure (if Γ.isAppOf ``LftCtx.ofLists then lftNames (Γ.getArg! 0) else lftNames Γ)
  let revive := (lftNames (← instantiateMVars (s₂.getArg! 3))).filter fun m =>
    !live.contains m && m != n
  -- in one step
  if (← getOptions).getBool `bc.storageDead.lemma true then
    let s ← saveState
    let rest := (← getUnsolvedGoals).tail
    -- also on a runtime exception (maximal recursion depth): step by step
    let g? ← tryCatchRuntimeEx (some <$> storageDeadLemma (← getMainGoal) s₁ s₂ n revive)
      fun e => do
        trace[bc.storageDead] "the derived rule does not apply: {e.toMessageData}"
        pure none
    match g? with
    | some g =>
      setGoals (g :: rest)
      return
    | none => s.restore
  for m in revive do
    freshLft (← `(({ name := $(quote m) } : Lifetime)))
  freshLft a
  dropBorrow a
  try
    step #[]
  catch e =>
    throwError "bc_storage_dead: the call fails (are the loans of the local ended?): {e.toMessageData}"
  let ends ← (revive.toArray.mapM fun m => `(({ name := $(quote m) } : Lifetime)))
  let s ← saveState
  try
    endLfts (#[a] ++ ends)
  catch _ =>
    s.restore
    endLfts #[a]
  evalTactic (← `(tactic| bc_clean))

/-- The premises of `wpBlock_dropGlue`, in the order they are proved: first
    those whose proofs or solutions occur in the types of the others (`hs`, the
    access and the write of the borrowed place, its new root value, the
    declaration `f_d` of the function, the output `τ_out`). -/
def dropGluePremises : List String :=
  ["hs", "hα", "hαβ", "hβs", "hnd", "hΓ₂", "hx", "hv_x", "hdk", "hv_dk", "hrk", "hv_rk",
   "hij", "hik", "hjk", "hacc", "hcompat_x", "hwrite", "hroot", "hclean", "hdecl", "hout",
   "hrest", "hout_stable"]

/-- `bc_drop_glue` in one step, by the derived rule `wpBlock_dropGlue`: the pair
    `s₁ = (_dk = &mut p)`, `s₂ = (_rk = drop_glue::<'static, 'α, τ>(move _dk))` at
    the head of the block of `g`, with the fresh `α` named `n` and the lifetimes
    `revive` of `τ` made live for the call. Returns the goal after the pair, `α`
    ended and the dead loan of `p` removed. -/
def dropGlueLemma (g : MVarId) (s₁ s₂ : Expr) (n : String) (revive : List String) :
    TacticM MVarId := bcTimed "dropGlueLemma" <| g.withContext do
  let some args ← wpBlockArgs? g | throwError "bc_drop_glue: no block"
  unless s₁.isAppOfArity ``Statement.assign 2 do throwError "bc_drop_glue: not a borrow"
  let some dk ← placeVar? (s₁.getArg! 0) | throwError "bc_drop_glue: not a local"
  let rv ← whnfD (s₁.getArg! 1)
  unless rv.isAppOfArity ``Rvalue.mutBorrow 1 do throwError "bc_drop_glue: not a borrow"
  let p ← whnfD rv.appArg!
  unless p.isAppOfArity ``Place.mk 2 do throwError "bc_drop_glue: not a place"
  let some x := strLit? (← whnfD (p.getArg! 0)) | throwError "bc_drop_glue: not a place"
  let some rk ← placeVar? (s₂.getArg! 0) | throwError "bc_drop_glue: not a local"
  let some Ω ← evalEnv? args[3]! | throwError "bc_drop_glue: cannot evaluate the environment"
  let (some i, some j, some k) := (Ω.findVarPos x, Ω.findVarPos dk, Ω.findVarPos rk)
    | throwError "bc_drop_glue: unknown variable"
  let (some vx, some vdk, some vrk) := (Ω.lookup i, Ω.lookup j, Ω.lookup k)
    | throwError "bc_drop_glue: unknown variable"
  let (live, frozen, cs) ← evalLftCtx (← instantiateMVars args[2]!)
  let α : Lifetime := ⟨n⟩
  let static : Lifetime := ⟨"static"⟩
  let βs : List Lifetime := revive.map (⟨·⟩)
  let Γ₂ ← mkOfLists (sortLfts (live ++ βs ++ [α])) (sortLfts frozen)
    (sortCs (cs ++ [⟨α, static⟩]))
  let stx (e : Expr) : TacticM Term := Term.exprToSyntax e
  let gs ← bcTimed "dg:apply" <| runOn g (← `(tactic| apply wpBlock_dropGlue (Γ₂ := $(← stx Γ₂))
    (α := $(← stx (toExpr α))) (s := $(← stx (toExpr static))) (βs := $(← stx (toExpr βs)))
    (i := $(quote i)) (j := $(quote j)) (k := $(quote k)) (v_x := $(← stx (toExpr vx)))
    (v_dk := $(← stx (toExpr vdk))) (v_rk := $(← stx (toExpr vrk)))))
  let mut byName : Std.HashMap String MVarId := {}
  let mut others : Array MVarId := #[]
  let mut hwp? : Option MVarId := none
  for g' in gs do
    let tag := (← g'.getTag).components.getLast?.map (·.toString) |>.getD ""
    if (← instantiateMVars (← g'.getType)).isAppOf ``WPBlock then hwp? := some g'
    else if dropGluePremises.contains tag then byName := byName.insert tag g'
    else others := others.push g'
  let some hwp := hwp? | throwError "bc_drop_glue: no continuation"
  let decideTac ← `(tactic| bc_decide)
  for name in dropGluePremises do
    let some h := byName[name]? | throwError "bc_drop_glue: missing premise {name}"
    if ← h.isAssigned then continue
    bcTimed ("dg:" ++ name) do
    match name with
    | "hΓ₂" =>
      unless ← closesWith h (evalTactic (← `(tactic|
          exact lftCtx_eq_ofLists (by bc_decide) (by bc_decide) (by bc_decide)))) do
        throwError "bc_drop_glue: the lifetime context of the call"
    | "hx" | "hv_x" | "hdk" | "hv_dk" | "hrk" | "hv_rk" =>
      unless ← closeByKernelRfl h do throwError "bc_drop_glue: cannot prove {name}"
    | "hacc" | "hcompat_x" | "hwrite" | "hdecl" => solveTop h
    | "hclean" =>
      -- the new root value, computed from the value written by the borrow
      let ty ← instantiateMVars (← h.getType)
      let some (_, lhs, rhs) := ty.eq? | throwError "bc_drop_glue: {name}"
      let some v ← evalValue? lhs.appArg! | throwError "bc_drop_glue: cannot evaluate the root"
      unless ← isDefEq rhs (toExpr (Value.cleanLoan α v)) do throwError "bc_drop_glue: {name}"
      unless ← closeByKernelRfl h do throwError "bc_drop_glue: cannot prove {name}"
    | "hout" =>
      let ty ← instantiateMVars (← h.getType)
      let some v ← evalValue? ty.appFn!.appArg!
        | throwError "bc_drop_glue: cannot evaluate the output of the call"
      unless ← isDefEq ty.appArg! (toExpr v) do throwError "bc_drop_glue: the output"
      let lemmas ← simpLemmasFor h
      unless ← closeByKernelRfl h <||> closesWith h (evalTactic (← `(tactic|
          first | rfl | simp only [$lemmas,*] | simp [$lemmas,*]))) do
        throwError "bc_drop_glue: cannot compute the output of the call"
    | _ =>
      unless ← closesWith h (evalTactic decideTac) do
        throwError "bc_drop_glue: the check {name} fails"
  bcTimed "dg:others" do
    for h in ← evalSignatures others.toList solveTop do
      if ← h.isAssigned then continue
      if ← isProp (← h.getType) then
        let tag := (← h.getTag).components.getLast?.map (·.toString) |>.getD ""
        bcTimed ("dgo:" ++ tag) (solveTop h)
  bcTimed "dg:normGoal" (normGoal hwp)

/-- `bc_drop_glue`: evaluate the drop `_dk = &mut p; _rk = drop_glue::<'static,
    'α, τ>(move _dk);`, after leaving the finished blocks: the lifetimes of `τ`
    that are not live made live (fresh), a fresh `α`, the borrow promising
    `⊥(τ)` (`bc_drop 'α`), the call, then the end of `α` and of the lifetimes
    made live, and `bc_clean`; the `match` on `_rk` is left to the next step.
    The whole sequence is first tried in one step with the derived rule
    `wpBlock_dropGlue` (when the end of `α` leaves the rest of the environment
    unchanged), then step by step. -/
elab "bc_drop_glue" : tactic => do
  leaveFinished
  let some (s₁, s₂) ← nextTwoStmts? (← getMainGoal)
    | throwError "bc_drop_glue: no statement"
  unless s₂.isAppOfArity ``Statement.call 5 do throwError "bc_drop_glue: not a drop_glue"
  let f ← whnfD (s₂.getArg! 1)
  unless strLit? f == some "drop_glue" do throwError "bc_drop_glue: not a drop_glue"
  let αs ← whnfD (s₂.getArg! 2)
  let some (_, [_, α]) := αs.listLit? | throwError "bc_drop_glue: unexpected lifetimes"
  let some n := strLit? (← whnfD α).appArg! | throwError "bc_drop_glue: unexpected lifetime"
  let a : Term ← `(({ name := $(quote n) } : Lifetime))
  let some args ← wpBlockArgs? (← getMainGoal) | throwError "bc_drop_glue: no block"
  let Γ ← instantiateMVars args[2]!
  let live ← try
      pure ((← evalFinset Lifetime (mkConst ``Lifetime) (← mkAppM ``LftCtx.live #[Γ])).map (·.name))
    catch _ => pure (if Γ.isAppOf ``LftCtx.ofLists then lftNames (Γ.getArg! 0) else lftNames Γ)
  let revive := (lftNames (← instantiateMVars (s₂.getArg! 3))).filter fun m =>
    !live.contains m && m != n
  if (← getOptions).getBool `bc.dropGlue.lemma true then
    let s ← saveState
    let rest := (← getUnsolvedGoals).tail
    let g? ← tryCatchRuntimeEx (some <$> dropGlueLemma (← getMainGoal) s₁ s₂ n revive)
      fun e => do
        trace[bc.dropGlue] "the derived rule does not apply: {e.toMessageData}"
        pure none
    match g? with
    | some g =>
      setGoals (g :: rest)
      return
    | none => s.restore
  for m in revive do
    freshLft (← `(({ name := $(quote m) } : Lifetime)))
  freshLft a
  dropBorrow a
  step #[]
  let ends ← (revive.toArray.mapM fun m => `(({ name := $(quote m) } : Lifetime)))
  let s ← saveState
  try
    endLfts (#[a] ++ ends)
  catch _ =>
    s.restore
    endLfts #[a]
  evalTactic (← `(tactic| bc_clean))

/-- The block of `g` starts with a call to `storage_dead` in second position
    (the pair evaluated by `bc_storage_dead`). -/
def startsWithStorageDead (g : MVarId) : MetaM Bool := do
  let some (_, s₂) ← nextTwoStmts? g | return false
  unless s₂.isAppOfArity ``Statement.call 5 do return false
  return strLit? (← whnfD (s₂.getArg! 1)) == some "storage_dead"

/-- `bc_run`: evaluate statements until a step fails or no block goal is left.
    The end of the storage of a local is evaluated by `bc_storage_dead`. -/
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
        let first := (← getOptions).getBool `bc.storageDead.lemma true &&
          (← startsWithStorageDead g)
        let tacs ← if first then
            pure [← `(tactic| bc_storage_dead), ← `(tactic| bc_step)]
          else pure [← `(tactic| bc_step), ← `(tactic| bc_storage_dead)]
        let mut done := false
        for tac in tacs do
          unless done do
            try
              evalTactic tac
              done := true
            catch _ =>
              s.restore
        go := done

/-- `τ` with its outermost structs (the types with a single constructor, reached
    through borrows — the current type of a mutable one —, boxes, tuples and
    constructors) unfolded into their constructor (Subtype-Adt-Cons). -/
partial def Value.unfoldStructs (D : DeclCtx) : Value → Value
  | .adt T αs τs =>
    match D.types.find? (·.name == T) with
    | some T_d =>
      -- Subtype-Adt-Struct only unfolds constructors without existential lifetimes
      if T_d.constructors.length == 1 && (T_d.ctorExists 0).isEmpty then
        .cons T 0 τs (T_d.fieldTypes 0 (αs.map LftVar.toFree?) τs [])
      else .adt T αs τs
    | none => .adt T αs τs
  | .mutBorrow α τ_p τ_c => .mutBorrow α τ_p (Value.unfoldStructs D τ_c)
  | .shrBorrow α τ => .shrBorrow α (Value.unfoldStructs D τ)
  | .box τ => .box (Value.unfoldStructs D τ)
  | .tuple τs => .tuple (τs.map (Value.unfoldStructs D))
  | .cons T n τs υs => .cons T n τs (υs.map (Value.unfoldStructs D))
  | τ => τ

/-- `bc_unfold x …`: Reorg-Subtype unfolding the outermost structs of the
    variables `x …` (of every variable without argument) into their
    constructor, so that their fields can be accessed; repeat to unfold the
    structs of the fields. -/
syntax (name := bcUnfold) "bc_unfold" (ppSpace colGt ident)* : tactic

@[tactic bcUnfold] def evalBcUnfold : Tactic := fun stx => do
  let xs := (stx[1].getArgs.map (·.getId.toString (escape := false))).toList
  let some args ← wpBlockArgs? (← getMainGoal) | throwError "bc_unfold: not a block evaluation goal"
  let D ← evalClosed DeclCtx (mkConst ``DeclCtx) (← elimExt (← instantiateMVars args[0]!))
  subtypeTo fun Ω => ⟨Ω.bindings.map fun (x, τ) =>
    if xs.isEmpty || xs.contains x then (x, Value.unfoldStructs D τ) else (x, τ)⟩

/-! ### Existential lifetimes -/

/-- The table of the declarations of the crate of the goal `g`, for the types of
    the hints (empty when the crate is not known). -/
def goalTable (g : MVarId) : TacticM BorrowCheck.BC.Syntax.Table := do
  let some args ← wpBlockArgs? g | return {}
  try
    pure (BorrowCheck.BC.Syntax.Print.tableOf
      (← BorrowCheck.BC.Syntax.Print.Decode.crateOf (← instantiateMVars args[0]!)))
  catch _ => pure {}

/-- A list of lifetimes `[⟨"a"⟩, …]`, as a term. -/
def lftListTerm (names : Array String) : TacticM Term := do
  let ts ← names.mapM fun a => `(({ name := $(quote a) } : Lifetime))
  `(([$ts,*] : List Lifetime))

/-- The folded type of a constructor application, by default: `.cons T n τs υs`
    is folded into `T<τs>` without lifetime arguments; otherwise the type of
    the hint `as τ`. -/
def setFoldTarget (g : MVarId) (τ τ' : Expr) (hint : Option Syntax) : TacticM Unit := do
  let τ' ← instantiateMVars τ'
  unless τ'.isMVar do return
  match hint with
  | some h =>
    let v ← evalHintTy (← goalTable g) h
    unless ← isDefEq τ' (toExpr v) do throwError "bc: cannot fold into the type of the hint"
  | none =>
    let τ ← whnfD (← instantiateMVars τ)
    unless τ.isAppOfArity ``Value.cons 4 do
      throwError "bc: the folded place does not hold a constructor application{indentExpr τ}"
    let nil ← mkAppOptM ``List.nil #[← mkAppM ``Option #[mkConst ``LftVar]]
    let v := mkApp3 (mkConst ``Value.adt) (τ.getArg! 0) nil (τ.getArg! 2)
    unless ← isDefEq τ' v do throwError "bc: cannot set the folded type"

/-- Prove `Γ ⊢ valid(Ω)` in a context `kill(Γ, Α)`. -/
def solveValidKilled (g : MVarId) : TacticM Unit := do
  let gs ← runOn g (← `(tactic| try rw [killSet_eq_killSetB]))
  for g in gs do solveTop g

/-- Prove a side condition on the lifetime context (membership, disjointness,
    absence of constraints): by computation. -/
def solveLftSide (g : MVarId) : TacticM Unit := do
  unless ← tryDecide g do
    unless ← closesWith g (solveTop g) do
      throwError "bc: cannot prove the side condition{indentExpr (← g.getType)}"

/-- `bc_fold p with 'g… as τ`: Reorg-Fold at the place `p`, hiding the lifetimes
    `'g…` (the existential lifetimes of the constructor, in order); `as τ` gives
    the folded type (by default the type without lifetime arguments). -/
syntax (name := bcFold) "bc_fold " bc_place (&" with" (ppSpace BorrowCheck.BC.Syntax.lftP)+)?
  (&" as" bc_ty)? : tactic

@[tactic bcFold] def evalBcFold : Tactic := fun stx => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let names := if stx[2].getNumArgs == 0 then #[] else stx[2][1].getArgs.map lftName
  let hint := if stx[3].getNumArgs == 0 then none else some stx[3][1]
  let p : TSyntax `bc_place := ⟨stx[1]⟩
  let γs ← lftListTerm names
  let gs ← applyInOrder g (← `(wpBlock_fold (p := [bc_place| $p]) (γs := $γs)))
  let [hacc, hfold, hlive, hfrozen, hunc, hend, hw, hvalid, hwp] ← propGoals gs
    | throwError "bc_fold: unexpected goals"
  let foldTy ← instantiateMVars (← hfold.getType)
  solveTop hacc
  setFoldTarget g (foldTy.getArg! 4) (foldTy.getArg! 5) hint
  solveTop hfold
  solveTop hw
  for h in [hlive, hfrozen, hunc] do solveLftSide h
  let [hend] ← runOn hend (← `(tactic| intro _)) | throwError "bc_fold: endable"
  solveTop hend
  solveValidKilled hvalid
  setGoals ((← normGoal hwp) :: rest)

/-- `bc_reveal p with 'g…`: Reorg-Unfold at the place `p` (a structure),
    revealing its existential lifetimes as the fresh lifetimes `'g…` (by default
    `#γ0`, `#γ1`, …). -/
syntax (name := bcReveal) "bc_reveal " bc_place (&" with" (ppSpace BorrowCheck.BC.Syntax.lftP)+)? :
  tactic

@[tactic bcReveal] def evalBcReveal : Tactic := fun stx => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  let names := if stx[2].getNumArgs == 0 then #[] else stx[2][1].getArgs.map lftName
  let p : TSyntax `bc_place := ⟨stx[1]⟩
  let γsTy ← mkAppM ``List #[mkConst ``Lifetime]
  let γsM ← mkFreshExprMVar γsTy
  let γsS ← g.withContext (Term.exprToSyntax γsM)
  let gs ← applyInOrder g (← `(wpBlock_unfold (p := [bc_place| $p]) (γs := $γsS)))
  let [hacc, hdecl, hone, hfresh, hw, hwp] ← propGoals gs
    | throwError "bc_reveal: unexpected goals"
  let hdeclTy ← instantiateMVars (← hdecl.getType)
  solveTop hacc
  solveTop hdecl
  let T_d ← instantiateMVars hdeclTy.appArg!
  let some l := (← existentialNames T_d names).head? | throwError "bc_reveal: no constructor"
  unless ← isDefEq γsM (toExpr l) do throwError "bc_reveal: cannot set the lifetimes"
  let _ ← runOn hone (← `(tactic| bc_decide))
  solveFresh hfresh
  solveTop hw
  setGoals ((← normGoal hwp) :: rest)

/-- A fold of the kill-step of `bc_forget_mut`: the place of the constructor
    application below the forgotten borrow, the hidden lifetimes, the folded
    type. -/
syntax bcForgetFold := &"fold " bc_place (&" with" (ppSpace BorrowCheck.BC.Syntax.lftP)+)?
  (&" as" bc_ty)?

/-- `bc_forget_mut p { fold q with 'g… as τ, … }`: Reorg-Forget-MutableBorrow of
    the live mutable borrow at `p`, whose kill-step folds, in order, the
    constructor applications at the places `q` (below `*p`, through boxes and
    fields only), hiding the lifetimes `'g…`. -/
syntax (name := bcForgetMut) "bc_forget_mut " bc_place (" {" bcForgetFold,* "}")? : tactic

/-- The projections of `q` below `*p`, as path elements. -/
def foldPath (p q : Place) : TacticM (List PathElem) := do
  let pre := p.elems ++ [Proj.deref]
  unless q.var == p.var && pre.isPrefixOf q.elems do
    throwError "bc_forget_mut: the fold place is not below the forgotten borrow"
  return (q.elems.drop pre.length).map fun
    | .deref => PathElem.deref
    | .field n => PathElem.field n

@[tactic bcForgetMut] def evalBcForgetMut : Tactic := fun stx => do
  let g ← getMainGoal
  let rest := (← getUnsolvedGoals).tail
  g.withContext do
  let p : TSyntax `bc_place := ⟨stx[1]⟩
  let folds := if stx[2].getNumArgs == 0 then #[] else stx[2][1].getSepArgs
  let evalPlace (q : TSyntax `bc_place) : TacticM Place := do
    let e ← Term.elabTerm (← `([bc_place| $q])) (some (mkConst ``Place))
    Term.synthesizeSyntheticMVarsNoPostponing
    evalClosed Place (mkConst ``Place) (← instantiateMVars e)
  let pv ← evalPlace p
  let n := folds.size
  let mut Pis := #[]
  let mut γss := #[]
  for f in folds do
    Pis := Pis.push (← foldPath pv (← evalPlace ⟨f[1]⟩))
    γss := γss.push ((if f[2].getNumArgs == 0 then #[] else f[2][1].getArgs.map lftName).toList.map
      (⟨·⟩ : String → Lifetime))
  -- the unknown lists, of known lengths: computed by unification
  let holes (k : Nat) : TacticM Term := do
    let hs ← (List.range k).toArray.mapM fun _ => `(_)
    `(([$hs,*] : List Value))
  let peTerm (e : PathElem) : TacticM Term := match e with
    | .deref => `(PathElem.deref)
    | .loan => `(PathElem.loan)
    | .field n => `(PathElem.field ($(Syntax.mkNumLit (toString n)) : Nat))
  let PisT ← Pis.mapM fun Pi => do
    let es ← Pi.toArray.mapM peTerm
    `(([$es,*] : PathElems))
  let PisS ← `(([$PisT,*] : List PathElems))
  let γssT ← γss.mapM fun l => lftListTerm (l.toArray.map (·.name))
  let γssS ← `(([$γssT,*] : List (List Lifetime)))
  let gs ← applyInOrder g (← `(wpBlock_forgetMutBorrow (p := [bc_place| $p]) (n := $(quote n))
      (Pis := $PisS) (γss := $γssS) (τs := $(← holes (n + 1))) (υs := $(← holes n))
      (υs' := $(← holes n))))
  let [hacc, l₁, l₂, l₃, l₄, l₅, h₀, hsteps, hnd, hlive, hfrozen, hβ, hunc, hdisj, hend, hsub,
      hforget, hw, hvalid, hwp] ← propGoals gs
    | throwError "bc_forget_mut: unexpected goals"
  premise "bc_forget_mut" "the access" (solveTop hacc)
  for h in [l₁, l₂, l₃, l₄, l₅] do
    let _ ← runOn h (← `(tactic| rfl))
  premise "bc_forget_mut" "the first current" (solveTop h₀)
  -- the kill-step folds, one by one
  let mut hs := hsteps
  for k in [0:n] do
    let [h0, hs'] ← runOn hs (← `(tactic| apply forall_lt_succ_intro))
      | throwError "bc_forget_mut: cannot split the folds"
    let ty ← instantiateMVars (← h0.getType)
    let h0 ← h0.replaceTargetDefEq ty.headBeta
    let [hfp, hrd, hfd, hwr] ← runOn h0 (← `(tactic| refine ⟨?_, ?_, ?_, ?_⟩))
      | throwError "bc_forget_mut: unexpected goals for a fold"
    premise "bc_forget_mut" "the fold path" (solveTop hfp)
    premise "bc_forget_mut" "the read" (solveTop hrd)
    let hint := if folds[k]![3].getNumArgs == 0 then none else some folds[k]![3][1]
    let fdTy ← whnfR (← instantiateMVars (← hfd.getType))
    setFoldTarget g (← whnfD (fdTy.getArg! 4)) (← whnfD (fdTy.getArg! 5)) hint
    premise "bc_forget_mut" "the fold" (solveTop hfd)
    premise "bc_forget_mut" "the write of the fold" (solveTop hwr)
    -- the next folds, with the indices shifted
    let ty ← instantiateMVars (← hs'.getType)
    hs ← hs'.replaceTargetDefEq ty.headBeta
  let _ ← runOn hs (← `(tactic| exact forall_lt_zero_intro))
  for h in [hnd, hlive, hfrozen, hβ, hunc, hdisj] do solveLftSide h
  let [hend] ← runOn hend (← `(tactic| intro _)) | throwError "bc_forget_mut: endable"
  premise "bc_forget_mut" "endable" (solveTop hend)
  premise "bc_forget_mut" "the subtyping of the folded current" (solveTop hsub)
  premise "bc_forget_mut" "forgettable" (solveTop hforget)
  premise "bc_forget_mut" "the write" (solveTop hw)
  premise "bc_forget_mut" "valid" (solveValidKilled hvalid)
  setGoals ((← normGoal hwp) :: rest)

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

/-- The conjuncts of `h : A₁ ∧ … ∧ Aₙ` (after unfolding the reducible
    definitions, such as `X.Externals.WellFormed`), as proofs; none for `True`. -/
partial def conjuncts (h : Expr) : MetaM (List Expr) := do
  let t ← whnfR (← inferType h)
  match t.and? with
  | some (a, b) =>
    return mkApp3 (mkConst ``And.left) a b h :: (← conjuncts (mkApp3 (mkConst ``And.right) a b h))
  | none => return if t.isConstOf ``True then [] else [h]

/-- Close `g` with one of the proofs `hs` whose type is the goal (the goals of
    the external declarations of a crate, closed by its hypotheses). -/
def closeWithOneOf (g : MVarId) (hs : List Expr) : MetaM Bool := do
  let t ← g.getType
  for h in hs do
    let s ← saveState
    if ← withReducible (isDefEq t (← inferType h)) then
      g.assign h
      return true
    s.restore
  return false

/-- `bc_borrow_checks`, `bc_borrow_checks h`, `bc_borrow_checks h using f₁, …`:
    reduce `𝒟.BorrowChecks` to one block-evaluation goal per function, in the
    order of the declarations. With `h : X.Externals.BorrowChecks ext`, the
    external functions are closed by `h`; with `using f₁, …`, the functions
    are closed by the lemmas `fᵢ : ∀ hwf, f_d.BorrowChecks 𝒟 hwf` (one theorem
    per function, proved with `bc_function`). -/
syntax (name := bcBorrowChecks) "bc_borrow_checks" (ppSpace colGt term)?
  (&" using" term,+)? : tactic

elab_rules : tactic
  | `(tactic| bc_borrow_checks $[$h]? $[using $fs,*]?) => do
  let mut hs ← match h with
    | some h => conjuncts (← elabTerm h none)
    | none => pure []
  for f in (fs.map (·.getElems)).getD #[] do
    hs := hs ++ [← elabTerm f none]
  let [g] ← runOn (← getMainGoal) (← `(tactic| apply declCtx_borrowChecks_of))
    | throwError "bc_borrow_checks: unexpected goals"
  let mut out := #[]
  for g in ← splitMem g do
    if ← closeWithOneOf g hs then continue
    out := out ++ (← runOn g (← `(tactic|
      (intro hwf
       refine borrowChecks_of_wp' hwf (by bc_decide) ?_)))).toArray
  setGoals out.toList

/-- `bc_function`: reduce `∀ hwf, f_d.BorrowChecks 𝒟 hwf` (the borrow-checking
    of one function, stated as a theorem of its own) to its block-evaluation
    goal. -/
elab "bc_function" : tactic => do
  let rest := (← getUnsolvedGoals).tail
  let gs ← runOn (← getMainGoal) (← `(tactic|
    (intro hwf
     refine borrowChecks_of_wp' hwf (by bc_decide) ?_)))
  setGoals (gs ++ rest)

end BorrowCheck.BC.Tactics
