/-
  BorrowCheck.BC.Tactics.Display — Display of the goals of the tactics

  Display only (not trusted), controlled by `pp.bc.syntax`:
  - `LftCtx.ofLists live frozen cs _ _` is displayed `Γ⟨live 'a 'b | frozen 'a | 'b ≤ 'a⟩`;
  - `WPBlock D Δ Γ Ω b Q` is displayed with one argument per line, the block `b`
    in the concrete syntax (`BC/Syntax/Delab.lean`), the constructors of its
    `match` statements being named after the types of the environment `Ω`;
  - likewise `SeqPost D Δ b Q`.
  The constructors are named after the declarations of the crate `D` of the goal
  (`pp.bc.crate`).
-/
import BorrowCheck.BC.Syntax.Delab
import BorrowCheck.BC.Proofs.Tactics.WP
import BorrowCheck.BC.Proofs.Tactics.LftDecide

namespace BorrowCheck.BC.Syntax.Display

open Lean Meta PrettyPrinter Delaborator SubExpr
open BorrowCheck.BC

namespace Kinds

/-- `WPBlock D Δ Γ Ω b Q`, one argument per line. -/
scoped syntax (name := dWPBlock) "WPBlock" ppIndent(ppLine term:max ppLine term:max ppLine
  term:max ppLine term:max ppLine bc_disp_block ppLine term:max) : term
/-- `SeqPost D Δ b Q`, one argument per line. -/
scoped syntax (name := dSeqPost) "SeqPost" ppIndent(ppLine term:max ppLine term:max ppLine
  bc_disp_block ppLine term:max) : term

end Kinds

@[app_delab BorrowCheck.BC.Tactics.LftCtx.ofLists]
def delabLftCtxOfLists : Delab := do
  guard (← enabled)
  let lfts (i : Nat) : DelabM (List String) := do
    let e ← withNaryArg i getExpr
    try (← Print.Decode.list e).mapM fun l => return (← Print.Decode.lifetime l).name
    catch _ => failure
  let live ← lfts 0
  let frozen ← lfts 1
  let e ← withNaryArg 2 getExpr
  let cs ← try (do (← Print.Decode.list e).mapM Print.Decode.lftConstraint : MetaM _)
    catch _ => failure
  return textTerm (pLftCtx live frozen cs)

/-- The name of the data type of the place `x.elems` of the environment whose type
    for `x` is `τ` (loans and borrows are looked through), if known. -/
partial def placeTypeName (τ : Expr) (elems : List Proj) : MetaM (Option String) := do
  let (c, args) ← Print.Decode.head τ
  if c == ``Value.mutLoan || c == ``Value.shrLoan then return ← placeTypeName args[1]! elems
  match elems with
  | [] =>
    if c == ``Value.adt || c == ``Value.cons then return some (← Print.Decode.str args[0]!)
    return none
  | .deref :: rest =>
    if c == ``Value.box then placeTypeName args[0]! rest
    else if c == ``Value.mutBorrow then placeTypeName args[2]! rest
    else if c == ``Value.shrBorrow then placeTypeName args[1]! rest
    else return none
  | .field n :: rest =>
    let fields ←
      if c == ``Value.tuple then Print.Decode.list args[0]!
      else return none
    match fields[n]? with
    | some τ' => placeTypeName τ' rest
    | none => return none
  | .consField _ _ f :: rest =>
    let fields ←
      if c == ``Value.cons then Print.Decode.list args[3]!
      else return none
    match fields[f]? with
    | some τ' => placeTypeName τ' rest
    | none => return none

/-- The places of the `match` statements of a block. -/
partial def matchPlaces : Print.PStmt → List Place
  | .switch _ arms fb => arms.flatMap (·.2.flatMap matchPlaces) ++ (fb.getD []).flatMap matchPlaces
  | .mtch p arms => p :: arms.flatMap (·.2.flatMap matchPlaces)
  | .loop b => b.flatMap matchPlaces
  | _ => []

/-- The data type and constructor names of the matched places of `b`, from the
    types of the environment `Ω`. -/
def matchCtorsOf (Ω : Expr) (b : List Print.PStmt) :
    MetaM (List (String × String × List (Option String))) := do
  let Ω ← Print.Decode.norm Ω
  unless Ω.isAppOfArity ``Env.mk 1 do return []
  let bindings ← (← Print.Decode.list Ω.appArg!).mapM fun x => do
    let (n, τ) ← Print.Decode.pair x
    return (← Print.Decode.str n, τ)
  let types ← crateTypes
  (b.flatMap matchPlaces).filterMapM fun p => do
    let some τ := bindings.lookup p.var | return none
    let some T ← (try placeTypeName τ p.elems catch _ => pure none) | return none
    let some cs := (types.find? (·.name == T)).bind (·.ctors) | return none
    let some pp := (Print.pPlace p).run (displayCtx types) |>.toOption | return none
    return some (pp, T, cs.map (·.name))

/-- A block, given literally or as the body `f.body` of a function. -/
def blockOf (e : Expr) : MetaM (List Print.PStmt) := do
  try Print.Decode.block e
  catch err =>
    -- a projection of a pair (a branch of a `switch`), or the body of a function
    let e ← whnfR (← Print.Decode.norm e)
    if e.isAppOfArity ``List.cons 3 || e.isAppOfArity ``List.nil 1 then
      return ← Print.Decode.block e
    unless e.isAppOfArity ``FunDecl.body 1 do throw err
    let some (_, b) := (← funDeclOf e.appArg!).body | throw err
    return b

@[app_delab BorrowCheck.BC.Tactics.WPBlock]
def delabWPBlock : Delab := do
  guard (← enabled)
  guard ((← getExpr).getAppNumArgs == 6)
  withCrate (← withNaryArg 0 getExpr) do
  let b ← try blockOf (← withNaryArg 4 getExpr) catch _ => failure
  let Ω ← withNaryArg 3 getExpr
  let mc ← try matchCtorsOf Ω b catch _ => pure []
  -- the initial environment `f.env`: the declared types of the variables
  let vars ← try (do
      let Ω ← Print.Decode.norm Ω
      unless Ω.isAppOfArity ``FunDecl.env 1 do return []
      let d ← funDeclOf Ω.appArg!
      return d.inputs ++ (d.body.map (·.1)).getD [] : MetaM _)
    catch _ => pure []
  let blk ← runDisplay (stxBlock b) mc vars
  let args ← #[0, 1, 2, 3].mapM fun i => withNaryArg i delab
  let Q ← withNaryArg 5 delab
  return ⟨kindNode `dWPBlock #[Syntax.atom .none "WPBlock", args[0]!.raw, args[1]!.raw,
    args[2]!.raw, args[3]!.raw, blk, Q.raw]⟩

@[app_delab BorrowCheck.BC.Tactics.SeqPost]
def delabSeqPost : Delab := do
  guard (← enabled)
  guard ((← getExpr).getAppNumArgs == 4)
  withCrate (← withNaryArg 0 getExpr) do
  let b ← try blockOf (← withNaryArg 2 getExpr) catch _ => failure
  let blk ← runDisplay (stxBlock b)
  let D ← withNaryArg 0 delab
  let Δ ← withNaryArg 1 delab
  let Q ← withNaryArg 3 delab
  return ⟨kindNode `dSeqPost #[Syntax.atom .none "SeqPost", D.raw, Δ.raw, blk, Q.raw]⟩

end BorrowCheck.BC.Syntax.Display
