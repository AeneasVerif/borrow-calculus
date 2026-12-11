/-
  BorrowCheck.BC.Syntax.Delab — Printing BC declarations in the Rust-like syntax

  Display only (not trusted):
  - `#bc_print X` prints the declarations of the crate `X` (the types, then the
    functions, in the order of `X.decls`) in the concrete syntax of
    `Grammar.lean`. The output can be pasted between `crate Y begin` and `end`
    and yields the same declarations. The printer reads the elaborated terms of
    the definitions (`Expr`), not the syntax of the crate.
  - Delaborators displaying the BC types `.adt`, `.cons`, `.tuple`, `.var` and
    `.fnPtr` (and the bound lifetimes `.bound ⟨d, i⟩`) in goals:
    `List<u32>`, `List::Cons<u32>(u32, Box (List<u32>))`, `(u32, bool)`, `T`,
    `for<1> fn(&⟨0, 0⟩ u32) -> u32 where …`. The constructor names come from the
    crate of the displayed goal (`pp.bc.crate`, set by the display of the goals
    of the tactics); otherwise the constructor index is displayed
    (`List::#1<u32>(…)`).
  - Delaborators displaying the blocks (lists of statements) and the statements
    in the concrete syntax, one statement per line, and the contexts of functions
    `Δ(f)` and `Γ(f)` as `Δ⟨T: Move + Forget⟩` and `Γ⟨live 'a 'b | frozen 'a 'b | 'b ≤ 'a⟩`
    (see also `BC/Tactics/Display.lean` for the goals of the tactics).
  The delaborators are controlled by the option `pp.bc.syntax` (default `true`).
-/
import BorrowCheck.BC.Syntax.Term
import BorrowCheck.BC.EnvFormat

register_option pp.bc.crate : String := {
  defValue := ""
  descr := "the crate (its declaration context `X.decls`) whose declarations name the \
    constructors of the displayed BC terms; set by the display of the goals"
}

register_option pp.bc.syntax : Bool := {
  defValue := true
  descr := "display BC types (ADTs, constructors, tuples, type variables, function \
    pointers) in the Rust-like syntax of `BorrowCheck.BC.Syntax`"
}

namespace BorrowCheck.BC.Syntax.Print

open Lean Meta Elab Command
open BorrowCheck.BC

/-! ### Decoding elaborated terms -/

/-- A statement, with the arms of `switch` and `match` as lists (the order of
    `PartialMap.ofList`). -/
inductive PStmt where
  | assign (p : Place) (rv : Rvalue)
  | abort
  | free (p : Place)
  | call (p : Place) (f : String) (αs : List Lifetime) (τs : List Ty) (ops : List Operand)
  | callPtr (p : Place) (op : Operand) (αs : List Lifetime) (ops : List Operand)
  | ret
  | brk (n : Nat)
  | cont (n : Nat)
  | nop
  | switch (p : Place) (arms : List (Literal.Val × List PStmt)) (fb : Option (List PStmt))
  | mtch (p : Place) (arms : List (Nat × List PStmt))
  | loop (b : List PStmt)
  deriving Inhabited

structure PField where
  name : Option String
  ty : Ty

structure PCtor where
  name : Option String
  /-- The existential lifetimes. -/
  exists_ : List String := []
  fields : List PField

/-- A type declaration; `ctors = none` for an external type. -/
structure PTypeDecl where
  name : String
  lifetimes : List (String × Variance)
  typeVars : List (String × Variance)
  ctors : Option (List PCtor)
  move : Option (List Bool)
  copy : Option (List Bool)
  forget : List String
  call : List String
  constraints : List LftConstraint

/-- A function declaration; `body = none` for an external function. -/
structure PFunDecl where
  name : String
  lifetimes : List String
  typeVars : List String
  inputs : List (String × Ty)
  output : Ty
  body : Option (List (String × Ty) × List PStmt)
  constraints : List LftConstraint
  move : List String
  copy : List String
  forget : List String

inductive PDecl where
  | ty (d : PTypeDecl)
  | fn (d : PFunDecl)

namespace Decode

partial def norm (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData
  match e with
  | .letE _ _ v b _ => norm (b.instantiate1 v)
  | _ => pure e.headBeta

def unexpected (what : String) (e : Expr) : MetaM α :=
  throwError "#bc_print: unexpected {what}: {e}"

def head (e : Expr) : MetaM (Name × Array Expr) := do
  let e ← norm e
  match e.getAppFn with
  | .const c _ => pure (c, e.getAppArgs)
  | _ => unexpected "term" e

partial def str (e : Expr) : MetaM String := do
  match ← norm e with
  | .lit (.strVal s) => pure s
  | e =>
    match ← whnfD e with
    | .lit (.strVal s) => pure s
    | _ => unexpected "string" e

partial def nat (e : Expr) : MetaM Nat := do
  let e ← norm e
  if let some n := e.rawNatLit? then return n
  if e.isAppOfArity ``OfNat.ofNat 3 then return ← nat e.appFn!.appArg!
  match ← (evalNat e).run with
  | some n => pure n
  | none => unexpected "natural number" e

partial def int (e : Expr) : MetaM Int := do
  let e ← norm e
  if e.isAppOfArity ``Neg.neg 3 then return - (← int e.appArg!)
  if e.isAppOfArity ``OfNat.ofNat 3 then return (← nat e.appFn!.appArg! : Int)
  if e.isAppOfArity ``Int.ofNat 1 then return (← nat e.appArg! : Int)
  if e.isAppOfArity ``Int.negSucc 1 then return Int.negSucc (← nat e.appArg!)
  unexpected "integer" e

def bool (e : Expr) : MetaM Bool := do
  let e ← norm e
  if e.isConstOf ``Bool.true then return true
  if e.isConstOf ``Bool.false then return false
  unexpected "Boolean" e

def isListLit (e : Expr) : MetaM Bool := do
  let e ← norm e
  return e.isAppOfArity ``List.nil 1 || e.isAppOfArity ``List.cons 3

partial def list (e : Expr) : MetaM (List Expr) := do
  let e ← norm e
  if e.isAppOfArity ``List.nil 1 then return []
  if e.isAppOfArity ``List.cons 3 then return e.appFn!.appArg! :: (← list e.appArg!)
  unexpected "list" e

def option (e : Expr) : MetaM (Option Expr) := do
  let e ← norm e
  if e.isAppOfArity ``Option.none 1 then return none
  if e.isAppOfArity ``Option.some 2 then return some e.appArg!
  unexpected "option" e

def pair (e : Expr) : MetaM (Expr × Expr) := do
  let e ← norm e
  if e.isAppOfArity ``Prod.mk 4 then return (e.appFn!.appArg!, e.appArg!)
  unexpected "pair" e

def intTy (e : Expr) : MetaM IntTy := do
  match ← norm e with
  | .const ``IntTy.u8 _ => pure .u8
  | .const ``IntTy.u16 _ => pure .u16
  | .const ``IntTy.u32 _ => pure .u32
  | .const ``IntTy.u64 _ => pure .u64
  | .const ``IntTy.u128 _ => pure .u128
  | .const ``IntTy.usize _ => pure .usize
  | .const ``IntTy.i8 _ => pure .i8
  | .const ``IntTy.i16 _ => pure .i16
  | .const ``IntTy.i32 _ => pure .i32
  | .const ``IntTy.i64 _ => pure .i64
  | .const ``IntTy.i128 _ => pure .i128
  | .const ``IntTy.isize _ => pure .isize
  | e => unexpected "integer type" e

def litTy (e : Expr) : MetaM Literal.Ty := do
  let (c, args) ← head e
  match c with
  | ``Literal.Ty.bool => pure .bool
  | ``Literal.Ty.int => return .int (← intTy args[0]!)
  | _ => unexpected "literal type" e

def litVal (e : Expr) : MetaM Literal.Val := do
  let (c, args) ← head e
  match c with
  | ``Literal.Val.bool => return .bool (← bool args[0]!)
  | ``Literal.Val.int =>
    let τ ← intTy args[0]!
    let (c', bvArgs) ← head args[1]!
    match c' with
    | ``BitVec.ofNat => return .int τ (BitVec.ofNat τ.width (← nat bvArgs[1]!))
    | ``BitVec.ofInt => return .int τ (BitVec.ofInt τ.width (← int bvArgs[1]!))
    | _ => unexpected "bit vector" args[1]!
  | _ => unexpected "literal" e

def lifetime (e : Expr) : MetaM Lifetime := do
  let (c, args) ← head e
  unless c == ``Lifetime.mk do unexpected "lifetime" e
  return ⟨← str args[0]!⟩

def lftVar (e : Expr) : MetaM LftVar := do
  let (c, args) ← head e
  match c with
  | ``LftVar.free => return .free (← lifetime args[0]!)
  | ``LftVar.bound =>
    let (c', bArgs) ← head args[0]!
    unless c' == ``BoundLft.mk do unexpected "bound lifetime" args[0]!
    return .bound ⟨← nat bArgs[0]!, ← nat bArgs[1]!⟩
  | _ => unexpected "lifetime" e

def optLftVar (e : Expr) : MetaM (Option LftVar) := do
  match ← option e with
  | some ℓ => some <$> lftVar ℓ
  | none => pure none

def lftVarConstraint (e : Expr) : MetaM LftVarConstraint := do
  let (c, args) ← head e
  unless c == ``LftVarConstraint.mk do unexpected "lifetime constraint" e
  return ⟨← optLftVar args[0]!, ← optLftVar args[1]!⟩

def lftConstraint (e : Expr) : MetaM LftConstraint := do
  let (c, args) ← head e
  unless c == ``LftConstraint.mk do unexpected "lifetime constraint" e
  return ⟨← lifetime args[0]!, ← lifetime args[1]!⟩

partial def value (e : Expr) : MetaM Ty := do
  let (c, args) ← head e
  match c with
  | ``Ty.lit => return .lit (← litTy args[0]!)
  | ``Ty.var => return .var (← str args[0]!)
  | ``Ty.tuple => return .tuple (← (← list args[0]!).mapM value)
  | ``Ty.mutBorrow =>
    return .mutBorrow (← optLftVar args[0]!) (← value args[1]!) (← value args[2]!)
  | ``Ty.mutLoan => return .mutLoan (← optLftVar args[0]!) (← value args[1]!)
  | ``Ty.shrLoan => return .shrLoan (← optLftVar args[0]!) (← value args[1]!)
  | ``Ty.bot => return .bot (← value args[0]!)
  | ``Ty.shrBorrow => return .shrBorrow (← optLftVar args[0]!) (← value args[1]!)
  | ``Ty.box => return .box (← value args[0]!)
  | ``Ty.adt =>
    return .adt (← str args[0]!) (← (← list args[1]!).mapM optLftVar)
      (← (← list args[2]!).mapM value)
  | ``Ty.fnPtr =>
    return .fnPtr (← nat args[0]!) (← (← list args[1]!).mapM lftVarConstraint)
      (← (← list args[2]!).mapM value) (← value args[3]!)
  | _ => throwError "#bc_print: the value{indentExpr e}\nis not a type of the concrete syntax"

def place (e : Expr) : MetaM Place := do
  let (c, args) ← head e
  unless c == ``Place.mk do unexpected "place" e
  let projs ← (← list args[1]!).mapM fun p => do
    let (c', pArgs) ← head p
    match c' with
    | ``Proj.deref => pure Proj.deref
    | ``Proj.tupleField => return .tupleField (← nat pArgs[0]!)
    | ``Proj.consField =>
      return .consField (← str pArgs[0]!) (← nat pArgs[1]!) (← nat pArgs[2]!)
    | _ => unexpected "projection" p
  return ⟨← str args[0]!, projs⟩

partial def operand (e : Expr) : MetaM Operand := do
  let (c, args) ← head e
  match c with
  | ``Operand.move => return .move (← place args[0]!)
  | ``Operand.copy => return .copy (← place args[0]!)
  | ``Operand.lit => return .lit (← litVal args[0]!)
  | ``Operand.tuple => return .tuple (← (← list args[0]!).mapM operand)
  | ``Operand.cons =>
    return .cons (← str args[0]!) (← nat args[1]!) (← (← list args[2]!).mapM value)
      (← (← list args[3]!).mapM operand)
  | _ => unexpected "operand" e

def binOp (e : Expr) : MetaM BinOp := do
  let (c, args) ← head e
  let (o, _) ← head args[0]!
  match c, o with
  | ``BinOp.arith, ``ArithOp.add => pure (.arith .add)
  | ``BinOp.arith, ``ArithOp.sub => pure (.arith .sub)
  | ``BinOp.arith, ``ArithOp.mul => pure (.arith .mul)
  | ``BinOp.arith, ``ArithOp.div => pure (.arith .div)
  | ``BinOp.arith, ``ArithOp.rem => pure (.arith .rem)
  | ``BinOp.cmp, ``CmpOp.lt => pure (.cmp .lt)
  | ``BinOp.cmp, ``CmpOp.le => pure (.cmp .le)
  | ``BinOp.cmp, ``CmpOp.gt => pure (.cmp .gt)
  | ``BinOp.cmp, ``CmpOp.ge => pure (.cmp .ge)
  | ``BinOp.cmp, ``CmpOp.eq => pure (.cmp .eq)
  | ``BinOp.cmp, ``CmpOp.ne => pure (.cmp .ne)
  | ``BinOp.bit, ``BitOp.and => pure (.bit .and)
  | ``BinOp.bit, ``BitOp.or => pure (.bit .or)
  | ``BinOp.bit, ``BitOp.xor => pure (.bit .xor)
  | ``BinOp.shift, ``ShiftOp.shl => pure (.shift .shl)
  | ``BinOp.shift, ``ShiftOp.shr => pure (.shift .shr)
  | _, _ => unexpected "binary operator" e

def rvalue (e : Expr) : MetaM Rvalue := do
  let (c, args) ← head e
  match c with
  | ``Rvalue.op => return .op (← operand args[0]!)
  | ``Rvalue.mutBorrow => return .mutBorrow (← place args[0]!)
  | ``Rvalue.shrBorrow => return .shrBorrow (← place args[0]!)
  | ``Rvalue.resBorrow => return .resBorrow (← place args[0]!)
  | ``Rvalue.binOp => return .binOp (← binOp args[0]!) (← operand args[1]!) (← operand args[2]!)
  | ``Rvalue.unOp =>
    let (u, _) ← head args[0]!
    let o ← operand args[1]!
    match u with
    | ``UnOp.not => return .unOp .not o
    | ``UnOp.neg => return .unOp .neg o
    | _ => unexpected "unary operator" args[0]!
  | ``Rvalue.cast => return .cast (← operand args[0]!) (← intTy args[1]!)
  | ``Rvalue.new => return .new (← operand args[0]!)
  | ``Rvalue.fnPtr =>
    return .fnPtr (← str args[0]!) (← nat args[1]!) (← (← list args[2]!).mapM lftVar)
      (← (← list args[3]!).mapM value)
  | _ => unexpected "rvalue" e

/-- The entries of `PartialMap.ofList l`. -/
def partialMap (e : Expr) : MetaM (List (Expr × Expr)) := do
  let e ← norm e
  unless e.isAppOf ``PartialMap.ofList do
    throwError "#bc_print: the arms{indentExpr e}\nare not of the form `PartialMap.ofList [...]`"
  (← list e.appArg!).mapM pair

mutual

partial def stmt (e : Expr) : MetaM PStmt := do
  let (c, args) ← head e
  match c with
  | ``Statement.assign => return .assign (← place args[0]!) (← rvalue args[1]!)
  | ``Statement.abort => pure .abort
  | ``Statement.free => return .free (← place args[0]!)
  | ``Statement.call =>
    return .call (← place args[0]!) (← str args[1]!) (← (← list args[2]!).mapM lifetime)
      (← (← list args[3]!).mapM value) (← (← list args[4]!).mapM operand)
  | ``Statement.callPtr =>
    return .callPtr (← place args[0]!) (← operand args[1]!) (← (← list args[2]!).mapM lifetime)
      (← (← list args[3]!).mapM operand)
  | ``Statement.return => pure .ret
  | ``Statement.break => return .brk (← nat args[0]!)
  | ``Statement.continue => return .cont (← nat args[0]!)
  | ``Statement.nop => pure .nop
  | ``Statement.switch =>
    let arms ← (← partialMap args[1]!).mapM fun (k, b) => return (← litVal k, ← block b)
    let fb ← match ← option args[2]! with
      | some b => some <$> block b
      | none => pure none
    return .switch (← place args[0]!) arms fb
  | ``Statement.match =>
    let arms ← (← partialMap args[1]!).mapM fun (k, b) => return (← nat k, ← block b)
    return .mtch (← place args[0]!) arms
  | ``Statement.loop => return .loop (← block args[0]!)
  | _ => unexpected "statement" e

partial def block (e : Expr) : MetaM (List PStmt) := do
  (← list e).mapM stmt

end

def variance (e : Expr) : MetaM Variance := do
  match ← norm e with
  | .const ``Variance.covariant _ => pure .covariant
  | .const ``Variance.contravariant _ => pure .contravariant
  | .const ``Variance.invariant _ => pure .invariant
  | e => unexpected "variance" e

def bools (e : Expr) : MetaM (List Bool) := do
  (← list e).mapM bool

def strs (e : Expr) : MetaM (List String) := do
  (← list e).mapM str

def typeDecl (e : Expr) : MetaM PTypeDecl := do
  let (c, args) ← head e
  unless c == ``TypeDecl.mk do unexpected "type declaration" e
  let lfts ← (← list args[1]!).mapM fun b => do
    let (_, bArgs) ← head b
    return ((← lifetime bArgs[0]!).name, ← variance bArgs[1]!)
  let tvs ← (← list args[2]!).mapM fun b => do
    let (_, bArgs) ← head b
    return (← str bArgs[0]!, ← variance bArgs[1]!)
  let ctors ← if ← isListLit args[3]! then
      some <$> (← list args[3]!).mapM fun c => do
        let (_, cArgs) ← head c
        let ex ← (← list cArgs[1]!).mapM fun γ => return (← lifetime γ).name
        let fs ← (← list cArgs[2]!).mapM fun f => do
          let (_, fArgs) ← head f
          return { name := ← (← option fArgs[0]!).mapM str, ty := ← value fArgs[1]! : PField }
        return { name := ← (← option cArgs[0]!).mapM str, exists_ := ex, fields := fs : PCtor }
    else pure none
  return {
    name := ← str args[0]!
    lifetimes := lfts
    typeVars := tvs
    ctors
    move := ← (← option args[7]!).mapM bools
    copy := ← (← option args[8]!).mapM bools
    forget := ← strs args[5]!
    call := ← strs args[6]!
    constraints := ← (← list args[4]!).mapM lftConstraint }

def funDecl (e : Expr) : MetaM PFunDecl := do
  let (c, args) ← head e
  unless c == ``FunDecl.mk do unexpected "function declaration" e
  let body ← if ← isListLit args[5]! then
      let locals ← (← list args[5]!).mapM fun l => do
        let (x, τ) ← pair l
        return (← str x, ← value τ)
      pure (some (locals, ← block args[6]!))
    else pure none
  return {
    name := ← str args[0]!
    lifetimes := (← (← list args[1]!).mapM lifetime).map (·.name)
    typeVars := ← (← list args[2]!).mapM str
    inputs := ← (← list args[3]!).mapM fun i => do
      let (x, τ) ← pair i
      return (← str x, ← value τ)
    output := ← value args[4]!
    body
    constraints := ← (← list args[7]!).mapM lftConstraint
    move := ← strs args[8]!
    copy := ← strs args[9]!
    forget := ← strs args[10]! }

/-- The body of a definition, under its arguments (`ext : X.Externals`). -/
def defBody (n : Name) (k : Expr → MetaM α) : MetaM α := do
  let some v := (← getEnv).find? n |>.bind (·.value?)
    | throwError "#bc_print: '{n}' is not a definition"
  lambdaTelescope v fun _ b => k b

/-- The declarations of a crate, from its declaration context `X.decls`. -/
def crateDecls (decls : Name) : MetaM (List PDecl) := do
  defBody decls fun b => do
    let (c, args) ← head b
    unless c == ``DeclCtx.mk do unexpected "declaration context" b
    let declName (e : Expr) : MetaM Name := do
      let e ← norm e
      let some n := e.getAppFn.constName? | unexpected "declaration" e
      pure n
    let tys ← (← list args[0]!).mapM fun t => do
      let n ← declName t
      PDecl.ty <$> defBody n typeDecl
    let fns ← (← list args[1]!).mapM fun f => do
      let n ← declName f
      PDecl.fn <$> defBody n funDecl
    return tys ++ fns

/-- The declarations of the crate of a declaration context `X.decls` (or
    `X.decls ext`). -/
def crateOf (D : Expr) : MetaM (List PDecl) := do
  let D ← norm D
  let some n := D.getAppFn.constName? | throwError "#bc_print: not a crate: {D}"
  crateDecls n

end Decode

/-- The resolution table of the declarations of a crate. -/
def tableOf (ds : List PDecl) : Table :=
  { types := (ds.filterMap fun | .ty d => some d | _ => none).toArray.map fun d =>
      { name := d.name
        lifetimes := (d.lifetimes.map (·.1)).toArray
        typeVars := (d.typeVars.map (·.1)).toArray
        ctors := ((d.ctors.getD []).map (·.name)).toArray
        fieldNames := ((d.ctors.getD []).map fun c => (c.fields.map (·.name)).toArray).toArray
        external := d.ctors.isNone }
    funs := (ds.filterMap fun | .fn d => some d | _ => none).toArray.map fun d =>
      { name := d.name, lifetimes := d.lifetimes.toArray, typeVars := d.typeVars.toArray } }

/-! ### Printing -/

/-- What may follow a type: only a closing delimiter or `;`, maybe a `,`, or
    maybe a `where` clause. A function-pointer type is parenthesized when its
    optional parts (`-> τ`, `where …`) would capture what follows. -/
inductive Follow where
  | closed
  | comma
  | whereNext
  deriving BEq

structure Ctx where
  types : List PTypeDecl := []
  tyVars : List String := []
  /-- The names of the lifetimes bound by the enclosing binders, innermost first. -/
  binders : List (List String) := []
  /-- The free lifetime names of the item, avoided by the bound names. -/
  avoid : List String := []
  /-- The types of the variables of the function. -/
  vars : List (String × Ty) := []
  /-- Display mode (goals): type variables need not be in scope, and the
      constructors of a `match` whose type is unknown are found with
      `matchCtors`, or displayed by their index. -/
  lenient : Bool := false
  /-- In display mode: the data type and constructor names of the matched places
      (by their display `pPlace`). -/
  matchCtors : List (String × String × List (Option String)) := []

abbrev PM := ReaderT Ctx (Except String)

def commaSep (xs : List String) : String := ", ".intercalate xs

/-- Fresh names `x0`, `x1`, … for `n` bound lifetimes. -/
def freshNames (n : Nat) : PM (List String) := do
  let s ← read
  let used := s.avoid ++ s.binders.flatten
  let rec go (fuel k : Nat) (acc : List String) : List String :=
    match fuel with
    | 0 => acc.reverse
    | fuel + 1 =>
      if acc.length == n then acc.reverse
      else
        let x := s!"x{k}"
        if used.contains x then go fuel (k + 1) acc else go fuel (k + 1) (x :: acc)
  pure (go (n + used.length + 1) 0 [])

def pLftVar : LftVar → PM String
  | .free α => pure s!"'{α.name}"
  | .bound ⟨d, i⟩ => do
    match (← read).binders[d]? |>.bind (·[i]?) with
    | some x => pure s!"'{x}"
    | none => throw s!"the bound lifetime ⟨{d}, {i}⟩ has no enclosing binder"

def pOptLft : Option LftVar → PM String
  | some ℓ => pLftVar ℓ
  | none => pure "∅"

/-- `'b <= 'a` for the constraint `⟨some 'b, some 'a⟩` (`'a` outlives `'b`). -/
def pLftVarConstraint (c : LftVarConstraint) : PM String := do
  return s!"{← pOptLft c.shorter} <= {← pOptLft c.longer}"

def pLftConstraint (c : LftConstraint) : String :=
  s!"'{c.shorter.name} <= '{c.longer.name}"

def withBinders (names : List String) (x : PM α) : PM α :=
  withReader (fun s => { s with binders := names :: s.binders }) x

partial def pTy (fl : Follow) : Ty → PM String
  | .lit .bool => pure "bool"
  | .lit (.int t) => pure t.fmt
  | .lit (.val _) => throw "a literal type has no concrete syntax"
  | .var x => do
    unless (← read).lenient || (← read).tyVars.contains x do
      throw s!"the type variable '{x}' is not in scope"
    pure x
  | .tuple [] => pure "()"
  | .tuple [τ] => return s!"({← pTy .comma τ},)"
  | .tuple τs => return s!"({commaSep (← τs.mapM (pTy .comma))})"
  | .mutBorrow ℓ τ_p τ_c =>
    -- same promised and current types (compared through their display)
    if τ_p.fmt == τ_c.fmt then return s!"&{← pOptLft ℓ} mut {← pTy fl τ_p}"
    else return s!"&{← pOptLft ℓ} mut ({← pTy .comma τ_p} | {← pTy .comma τ_c})"
  | .mutLoan ℓ τ => return s!"mut_loan {← pOptLft ℓ} {← pTy fl τ}"
  | .shrLoan ℓ τ => return s!"shared_loan {← pOptLft ℓ} {← pTy fl τ}"
  | .bot τ => return s!"⊥({← pTy .closed τ})"
  | .shrBorrow ℓ τ => return s!"&{← pOptLft ℓ} {← pTy fl τ}"
  | .box τ => return s!"Box<{← pTy .closed τ}>"
  | .adt T αs τs => do
    if αs.isEmpty && τs.isEmpty then
      if !(← read).lenient && (← read).tyVars.contains T then
        throw s!"the type '{T}' is shadowed by a type variable"
      pure T
    else
      let ls ← αs.mapM pOptLft
      let ts ← τs.mapM (pTy .comma)
      return s!"{T}<{commaSep (ls ++ ts)}>"
  | .fnPtr n C τs τ => do
    -- with constraints, the type is always parenthesized (`tyFnPtrWhere`);
    -- without, it never captures a following `where`
    let bare := C.isEmpty
    let fl' := if bare then fl else .closed
    let names ← freshNames n
    let s ← withBinders names do
      let ins ← τs.mapM (pTy .comma)
      let out ← match τ with
        | .tuple [] => pure ""
        | _ => pure s!" -> {← pTy (if C.isEmpty then fl' else .whereNext) τ}"
      let cs ← C.mapM pLftVarConstraint
      let binder := if n == 0 then "" else s!"for<{commaSep (names.map (s!"'{·}"))}> "
      let wh := if C.isEmpty then "" else s!" where {commaSep cs}"
      pure s!"{binder}fn({commaSep ins}){out}{wh}"
    pure (if bare then s else s!"({s})")
  | .resBorrow .. | .resLoan .. | .cons ..
  | .symbolic .. | .ifThenElse .. | .variants .. =>
    throw "this value is not a type of the concrete syntax"

def pLit : Literal.Val → String
  | .bool b => if b then "true" else "false"
  | .int τ n =>
    if τ.signed then
      if n.toInt < 0 then s!"(-{(-n.toInt).toNat}{τ.fmt})" else s!"{n.toInt}{τ.fmt}"
    else s!"{n.toNat}{τ.fmt}"

def findType (T : String) : PM PTypeDecl := do
  match (← read).types.find? (·.name == T) with
  | some d => pure d
  | none => throw s!"the type '{T}' is not declared in the crate"

/-- `::<'a, τ>`, or nothing without generic arguments. -/
def pTurbofish (ls : List String) (τs : List Ty) : PM String := do
  let ts ← τs.mapM (pTy .comma)
  if ls.isEmpty && ts.isEmpty then pure "" else pure s!"::<{commaSep (ls ++ ts)}>"

/-- `::C` (nothing for a struct): the constructor `n` of `T`, by its index when the
    type is unknown (display mode). -/
def pCtorSuffix (T : String) (n : Nat) : PM String := do
  match (← read).types.find? (·.name == T) with
  | some { ctors := some cs, .. } =>
    match cs[n]? with
    | some { name := some c, .. } => pure s!"::{c}"
    | some { name := none, .. } => pure ""
    | none => throw s!"'{T}' has no constructor {n}"
  | _ => if (← read).lenient then pure s!"::{n}" else throw s!"the constructors of '{T}' are not known"

def pPlace (p : Place) : PM String := do
  let mut s := p.var
  let mut lastDeref := false
  for pr in p.projs do
    match pr with
    | .deref =>
      s := s!"*{s}"
      lastDeref := true
    | .tupleField n =>
      s := if lastDeref then s!"({s}).{n}" else s!"{s}.{n}"
      lastDeref := false
    | .consField T n f =>
      s := s!"({s} as {T}{← pCtorSuffix T n}).{f}"
      lastDeref := false
  return s

partial def pOp : Operand → PM String
  | .move p => do pure s!"move {(← pPlace p)}"
  | .copy p => do pure s!"copy {(← pPlace p)}"
  | .lit l => pure (pLit l)
  | .tuple [] => pure "()"
  | .tuple [o] => return s!"({← pOp o},)"
  | .tuple os => return s!"({commaSep (← os.mapM pOp)})"
  | .cons T n τs ops => do
    let tf ← pTurbofish [] τs
    let args ← if ops.isEmpty then pure "" else pure s!"({commaSep (← ops.mapM pOp)})"
    let d ← try findType T catch e =>
      -- display mode, without the crate: the constructor index
      if (← read).lenient then return s!"{T}{tf}::#{n}{args}" else throw e
    let some cs := d.ctors | throw s!"the constructors of the external type '{T}' are not known"
    let some c := cs[n]? | throw s!"the type '{T}' has no constructor {n}"
    match c.name with
    | some C => pure s!"{T}{tf}::{C}{args}"
    | none =>
      unless cs.length == 1 do throw s!"the constructor {n} of '{T}' has no name"
      pure s!"{T}{tf}{args}"

def pBinOp : BinOp → String
  | .arith .add => "+" | .arith .sub => "-" | .arith .mul => "*" | .arith .div => "/"
  | .arith .rem => "%"
  | .cmp .lt => "<" | .cmp .le => "<=" | .cmp .gt => ">" | .cmp .ge => ">="
  | .cmp .eq => "==" | .cmp .ne => "!="
  | .bit .and => "&" | .bit .or => "|" | .bit .xor => "^"
  | .shift .shl => "<<" | .shift .shr => ">>"

def pRv : Rvalue → PM String
  | .op o => pOp o
  | .mutBorrow p => do pure s!"&mut {(← pPlace p)}"
  | .resBorrow p => do pure s!"&two_phase {(← pPlace p)}"
  | .shrBorrow p => do
    let s ← pPlace p
    pure (if s.startsWith "*" then s!"& {s}" else s!"&{s}")
  | .binOp o a b => return s!"{← pOp a} {pBinOp o} {← pOp b}"
  | .unOp .not a => return s!"!{← pOp a}"
  | .unOp .neg a => return s!"-{← pOp a}"
  | .cast a t => return s!"{← pOp a} as {t.fmt}"
  | .new a => return s!"Box::new({← pOp a})"
  | .fnPtr f n ℓs τs => do
    if n == 0 then
      return s!"{f}{← pTurbofish (← ℓs.mapM pLftVar) τs}"
    let names ← freshNames n
    withBinders names do
      return s!"for<{commaSep (names.map (s!"'{·}"))}> {f}{← pTurbofish (← ℓs.mapM pLftVar) τs}"

/-! #### Types of places, for `match` -/

partial def substTy (xs : List String) (τs : List Ty) : Ty → Ty
  | .var x => match xs.idxOf? x with
    | some j => τs[j]?.getD (.var x)
    | none => .var x
  | .tuple vs => .tuple (vs.map (substTy xs τs))
  | .mutBorrow ℓ τ τ' => .mutBorrow ℓ (substTy xs τs τ) (substTy xs τs τ')
  | .shrBorrow ℓ τ => .shrBorrow ℓ (substTy xs τs τ)
  | .box τ => .box (substTy xs τs τ)
  | .adt T αs vs => .adt T αs (vs.map (substTy xs τs))
  | v => v

def projTy (τ : Ty) (pr : Proj) : PM Ty := do
  match pr, τ with
  | .deref, .box τ => pure τ
  | .deref, .mutBorrow _ _ τ => pure τ
  | .deref, .shrBorrow _ τ => pure τ
  | .tupleField n, .tuple τs =>
    match τs[n]? with
    | some τ => pure τ
    | none => throw s!"no field {n} in a tuple of size {τs.length}"
  | .consField T' n f, .adt T _ τs => do
    unless T' == T do throw s!"a field of '{T'}' projected out of a value of type '{T}'"
    let d ← findType T
    let some cs := d.ctors | throw s!"the fields of the external type '{T}' are not known"
    let xs := d.typeVars.map (·.1)
    match cs[n]? >>= (·.fields[f]?) with
    | some fd => pure (substTy xs τs fd.ty)
    | none => throw s!"the constructor {n} of '{T}' has no field {f}"
  | _, _ => throw s!"cannot compute the type of a place projection of {τ.fmt}"

def placeTy (p : Place) : PM Ty := do
  let some τ := (← read).vars.lookup p.var | throw s!"unknown variable '{p.var}'"
  p.projs.foldlM projTy τ

/-! #### Statements and blocks -/

/-- The data type and constructor names of the matched place `p`. -/
def matchedCtors (p : Place) : PM (String × List (Option String)) := do
  try
    let τ ← placeTy p
    let .adt T _ _ := τ | throw s!"the matched place {(← pPlace p)} is not of a data type"
    let d ← findType T
    let some cs := d.ctors | throw s!"the constructors of the external type '{T}' are not known"
    return (T, cs.map (·.name))
  catch e =>
    match (← read).matchCtors.find? (·.1 == (← pPlace p)) with
    | some (_, r) => pure r
    | none => throw e

/-- `T::C`, the `n`-th constructor of the matched place `p` (in display mode,
    `#n` when unknown). -/
def pArmCtor (p : Place) (n : Nat) : PM String := do
  try
    let (T, cs) ← matchedCtors p
    let some C := cs[n]? |>.bind id | throw s!"the constructor {n} of '{T}' has no name"
    return s!"{T}::{C}"
  catch e =>
    if (← read).lenient then return s!"#{n}" else throw e

def isSimple : PStmt → Bool
  | .switch .. | .mtch .. | .loop _ => false
  | _ => true

def pCallArgs (ops : List Operand) : PM String := do
  return s!"({commaSep (← ops.mapM pOp)})"

mutual

partial def pStmt : PStmt → PM Format
  | .assign p rv => return s!"{(← pPlace p)} = {← pRv rv};"
  | .abort => pure "abort;"
  | .free p => do pure s!"free {(← pPlace p)};"
  | .call p f αs τs ops => do
    return s!"{(← pPlace p)} = {f}{← pTurbofish (αs.map (s!"'{·.name}")) τs}{← pCallArgs ops};"
  | .callPtr p op αs ops => do
    let gen := if αs.isEmpty then "" else s!"::<{commaSep (αs.map (s!"'{·.name}"))}>"
    return s!"{(← pPlace p)} = ({← pOp op}){gen}{← pCallArgs ops};"
  | .ret => pure "return;"
  | .brk n => pure (if n == 0 then "break;" else s!"break {n};")
  | .cont n => pure (if n == 0 then "continue;" else s!"continue {n};")
  | .nop => pure "nop;"
  | .switch p [(.bool true, []), (.bool false, [.abort])] none =>
    return f!"assert_abort!({(← pPlace p)});"
  | .switch p [(.bool true, bt), (.bool false, bf)] none => do
    let t ← pBlock bt
    if bf.isEmpty then return f!"if {(← pPlace p)} " ++ t
    return f!"if {(← pPlace p)} " ++ t ++ " else " ++ (← pBlock bf)
  | .switch p arms fb => do
    let mut lines : Array Format := #[]
    for (l, b) in arms do
      lines := lines.push (f!"{pLit l} => " ++ (← pBlock b))
    if let some b := fb then
      lines := lines.push (f!"_ => " ++ (← pBlock b))
    return braces f!"switch {(← pPlace p)} " lines.toList
  | .mtch p arms => do
    if arms.isEmpty then return f!"match {(← pPlace p)} \{ }"
    let mut lines : Array Format := #[]
    for (n, b) in arms do
      lines := lines.push (f!"{← pArmCtor p n} => " ++ (← pBlock b))
    return braces f!"match {(← pPlace p)} " lines.toList
  | .loop b => return "loop " ++ (← pBlock b)

/-- `{ s₀ s₁ … }`, on one line for at most one simple statement. -/
partial def pBlock (b : List PStmt) : PM Format := do
  match b with
  | [] => pure "{ }"
  | [s] =>
    if isSimple s then return "{ " ++ (← pStmt s) ++ " }"
    else return braces "" [← pStmt s]
  | _ => return braces "" (← b.mapM pStmt)

/-- `pre{`, the lines, indented, then `}`. -/
partial def braces (pre : Format) (lines : List Format) : Format :=
  if lines.isEmpty then pre ++ "{ }"
  else
    pre ++ "{" ++ Format.nest 2 (lines.foldl (fun acc l => acc ++ Format.line ++ l) .nil) ++
      Format.line ++ "}"

end

/-! #### Declarations -/

def pVariance : Variance → String
  | .covariant => "+"
  | .contravariant => "-"
  | .invariant => "="

/-- The type parameters selected by a clause. -/
def selected (what : String) (xs : List String) (cl : List String) : PM (List String) := do
  for a in cl do
    unless xs.contains a do
      throw s!"the {what} clause names '{a}', which is not a type parameter"
  return xs.filter cl.contains

/-- The parameters selected by a clause given as one boolean per parameter. -/
def selectedBools (what : String) (xs : List String) (cl : List Bool) : PM (List String) := do
  unless cl.length == xs.length do
    throw s!"the {what} clause has {cl.length} entries for {xs.length} type parameters"
  return (xs.zip cl).filterMap fun (x, b) => if b then some x else none

/-- A type parameter with its bounds: `A: B₀ + B₁ + …`. -/
def withBounds (a : String) (bs : List (String × List String)) : String :=
  match bs.filter (·.2.contains a) |>.map (·.1) with
  | [] => a
  | ns => s!"{a}: {" + ".intercalate ns}"

/-- The free lifetime names of a type. -/
partial def freeLftsTy : Ty → List String
  | .mutBorrow ℓ τ τ' => optFree ℓ ++ freeLftsTy τ ++ freeLftsTy τ'
  | .shrBorrow ℓ τ => optFree ℓ ++ freeLftsTy τ
  | .tuple τs => τs.flatMap freeLftsTy
  | .box τ => freeLftsTy τ
  | .adt _ αs τs => αs.flatMap optFree ++ τs.flatMap freeLftsTy
  | .fnPtr _ C τs τ =>
    C.flatMap (fun c => optFree c.shorter ++ optFree c.longer) ++ τs.flatMap freeLftsTy ++
      freeLftsTy τ
  | _ => []
where
  optFree : Option LftVar → List String
    | some (.free α) => [α.name]
    | _ => []

partial def freeLftsOp : Operand → List String
  | .tuple os => os.flatMap freeLftsOp
  | .cons _ _ τs os => τs.flatMap freeLftsTy ++ os.flatMap freeLftsOp
  | _ => []

def freeLftsRv : Rvalue → List String
  | .op o | .binOp _ o _ | .unOp _ o | .cast o _ | .new o => freeLftsOp o
  | .fnPtr _ _ ℓs τs =>
    ℓs.flatMap (fun | .free α => [α.name] | _ => []) ++ τs.flatMap freeLftsTy
  | _ => []

partial def freeLftsStmt : PStmt → List String
  | .assign _ rv => freeLftsRv rv
  | .call _ _ αs τs ops => αs.map (·.name) ++ τs.flatMap freeLftsTy ++ ops.flatMap freeLftsOp
  | .callPtr _ op αs ops => freeLftsOp op ++ αs.map (·.name) ++ ops.flatMap freeLftsOp
  | .switch _ arms fb =>
    arms.flatMap (·.2.flatMap freeLftsStmt) ++ (fb.getD []).flatMap freeLftsStmt
  | .mtch _ arms => arms.flatMap (·.2.flatMap freeLftsStmt)
  | .loop b => b.flatMap freeLftsStmt
  | _ => []

def pWhere (cs : List String) : String :=
  if cs.isEmpty then "" else s!" where {commaSep cs}"

def pTypeDecl (d : PTypeDecl) : PM Format := do
  let xs := d.typeVars.map (·.1)
  let allFields := (d.ctors.getD []).flatMap (·.fields.map (·.ty))
  let avoid := d.lifetimes.map (·.1) ++ d.constraints.flatMap (fun c => [c.shorter.name, c.longer.name]) ++
    allFields.flatMap freeLftsTy ++ (d.ctors.getD []).flatMap (·.exists_)
  withReader (fun s => { s with tyVars := xs, avoid }) do
  let hasClause (B : String) (sel : List String) : String :=
    if sel.isEmpty then s!"has {B}"
    else s!"has {B} if {" and ".intercalate (sel.map (s!"{·}: {B}"))}"
  let mut hs : Array String := #[]
  if let some cl := d.move then hs := hs.push (hasClause "Move" (← selectedBools "move" xs cl))
  if let some cl := d.copy then hs := hs.push (hasClause "Copy" (← selectedBools "copy" xs cl))
  let bs := [("Forget", ← selected "forget" xs d.forget), ("Call", ← selected "call" xs d.call)]
  let params := d.lifetimes.map (fun (a, v) => s!"{pVariance v}'{a}") ++
    d.typeVars.map (fun (a, v) => s!"{pVariance v}{withBounds a bs}")
  let gen := if params.isEmpty then "" else s!"<{commaSep params}>"
  -- the `where` clause, then the `has` clauses
  let wh := pWhere (d.constraints.map pLftConstraint) ++
    (if hs.isEmpty then "" else s!" {", ".intercalate hs.toList}")
  let pField (f : PField) : PM String := do
    let τ ← pTy .comma f.ty
    pure (match f.name with | some x => s!"{x}: {τ}" | none => τ)
  -- `exists 'g, …,` before the fields of a constructor with existential lifetimes
  let pExists (ex : List String) : String :=
    if ex.isEmpty then "" else s!"exists {commaSep (ex.map (s!"'{·}"))}, "
  let item ← match d.ctors with
    | none => pure f!"external type {d.name}{gen}{wh};"
    | some [⟨none, ex, fs⟩] =>
      if fs.isEmpty && ex.isEmpty then pure f!"struct {d.name}{gen}{wh};"
      else if fs.all (·.name.isNone) && !fs.isEmpty then
        pure f!"struct {d.name}{gen}({pExists ex}{commaSep (← fs.mapM pField)}){wh};"
      else
        pure (braces f!"struct {d.name}{gen}{wh} "
          ((if ex.isEmpty then [] else [f!"exists {commaSep (ex.map (s!"'{·}"))},"]) ++
            (← fs.mapM pField).map fun s => f!"{s},"))
    | some cs => do
      let lines ← cs.mapM fun c => do
        let some C := c.name | throw s!"a constructor of the enum '{d.name}' has no name"
        if c.fields.isEmpty && c.exists_.isEmpty then pure f!"{C},"
        else if c.fields.all (·.name.isNone) && !c.fields.isEmpty then
          pure f!"{C}({pExists c.exists_}{commaSep (← c.fields.mapM pField)}),"
        else pure f!"{C} \{ {pExists c.exists_}{commaSep (← c.fields.mapM pField)} },"
      pure (braces f!"enum {d.name}{gen}{wh} " lines)
  return item

def pFunDecl (d : PFunDecl) : PM Format := do
  let xs := d.typeVars
  let (locals, body) := d.body.getD ([], [])
  let avoid := d.lifetimes ++ d.constraints.flatMap (fun c => [c.shorter.name, c.longer.name]) ++
    (d.inputs ++ locals).flatMap (freeLftsTy ·.2) ++ freeLftsTy d.output ++
    body.flatMap freeLftsStmt
  let vars := d.inputs ++ locals ++ [(outVar, d.output)]
  withReader (fun s => { s with tyVars := xs, avoid, vars }) do
  let bs := [("Move", ← selected "move" xs d.move), ("Copy", ← selected "copy" xs d.copy),
    ("Forget", ← selected "forget" xs d.forget)]
  let params := d.lifetimes.map (s!"'{·}") ++ xs.map (withBounds · bs)
  let gen := if params.isEmpty then "" else s!"<{commaSep params}>"
  let ins ← d.inputs.mapM fun (x, τ) => return s!"{x}: {← pTy .comma τ}"
  let wh := pWhere (d.constraints.map pLftConstraint)
  let out ← match d.output with
    | .tuple [] => pure ""
    | τ => pure s!" -> {← pTy (if wh.isEmpty then .closed else .whereNext) τ}"
  let sig := s!"{d.name}{gen}({commaSep ins}){out}{wh}"
  match d.body with
  | none => return f!"external fn {sig};"
  | some _ =>
    let ls ← locals.mapM fun (x, τ) => return f!"let {x}: {← pTy .closed τ};"
    let ss ← body.mapM pStmt
    -- a blank line separates the locals from the statements
    let sep : List Format := if ls.isEmpty || ss.isEmpty then [] else [.nil]
    return braces f!"fn {sig} " (ls ++ sep ++ ss)

def pDecl : PDecl → PM Format
  | .ty d => pTypeDecl d
  | .fn d => pFunDecl d

def pCrate (ds : List PDecl) : Except String Format := do
  let types := ds.filterMap fun | .ty d => some d | _ => none
  let fs ← ds.mapM fun d => (pDecl d).run { types }
  return Format.joinSep fs (Format.line ++ Format.line)

/-! ### The `#bc_print` command -/

/-- `#bc_print X`: print the declarations of the crate `X` in the concrete
    syntax. -/
syntax (name := bcPrintCmd) "#bc_print " ident : command

@[command_elab bcPrintCmd]
def elabBcPrint : CommandElab := fun stx => do
  let X := stx[1].getId
  liftTermElabM do
    let decls ← try realizeGlobalConstNoOverloadWithInfo (mkIdent (X ++ `decls))
      catch _ => throwErrorAt stx[1] "'{X}' is not a crate (no '{X}.decls')"
    let ds ← Decode.crateDecls decls
    match pCrate ds with
    | .ok f =>
      -- blank lines carry no indentation
      let lines := (toString f).splitOn "\n" |>.map fun l =>
        if l.all (· == ' ') then "" else l
      logInfo m!"{"\n".intercalate lines}"
    | .error msg => throwError "#bc_print: {msg}"

end BorrowCheck.BC.Syntax.Print

/-! ### Delaborators for BC types -/

namespace BorrowCheck.BC.Syntax.Display

open Lean PrettyPrinter Delaborator SubExpr
open BorrowCheck.BC

/-! Display-only syntax kinds: the delaborators build their nodes directly, so the
    syntax is never activated for parsing. -/
namespace Kinds

/-- `List<u32>` -/
scoped syntax:max (name := dAdt) ident noWs "<" term,* ">" : term
/-- `List::Cons<u32>(…)` -/
scoped syntax:max (name := dCons) ident noWs "::" noWs ident noWs ("<" term,* ">")?
  noWs "(" term,* ")" : term
/-- `List::#1<u32>(…)`: a constructor without a known name. -/
scoped syntax:max (name := dConsIdx) ident noWs "::#" noWs num noWs ("<" term,* ">")?
  noWs "(" term,* ")" : term
/-- `Pair<u32>(…)`: the constructor of a struct. -/
scoped syntax:max (name := dStruct) ident noWs ("<" term,* ">")? noWs "(" term,* ")" : term
/-- `(u32, bool)`, `()` -/
scoped syntax:max (name := dTuple) "(" term,* ")" : term
/-- `(u32,)` -/
scoped syntax:max (name := dTuple1) "(" term ",)" : term
/-- `'b <= 'a` -/
scoped syntax (name := dOutlives) term:max " <= " term:max : term
/-- `for<n> fn(τ⃗) -> τ where …` -/
scoped syntax:lead (name := dFnPtr) ("for<" num "> ")? "fn(" term,* ")" " -> " term
  (" where " term,*)? : term

end Kinds

end BorrowCheck.BC.Syntax.Display

/-- Display-only categories of the statements and blocks of goals. -/
declare_syntax_cat bc_disp_stmt
declare_syntax_cat bc_disp_block

namespace BorrowCheck.BC.Syntax.Display

open Lean PrettyPrinter Delaborator SubExpr
open BorrowCheck.BC

namespace Kinds

/-- A statement or a `Δ`/`Γ` context, displayed verbatim. -/
scoped syntax:max (name := dText) str : term
/-! The nodes of a category are indented by the formatter: the blocks are
    dedented so that their lines are indented by two from the statement. -/
scoped syntax (name := dStmtText) str : bc_disp_stmt
scoped syntax (name := dIf) ppGroup("if" ppSpace str ppSpace) ppDedent(bc_disp_block)
  (ppGroup(ppSpace "else" ppSpace) ppDedent(bc_disp_block))? : bc_disp_stmt
scoped syntax (name := dLoop) "loop" ppSpace ppDedent(bc_disp_block) : bc_disp_stmt
scoped syntax (name := dArm) ppGroup(str ppSpace "=>" ppSpace) ppDedent(bc_disp_block) : bc_disp_stmt
scoped syntax (name := dSwitch) "switch" ppSpace str ppSpace "{"
  (ppHardLineUnlessUngrouped bc_disp_stmt)* ppDedent(ppHardLineUnlessUngrouped "}") : bc_disp_stmt
scoped syntax (name := dMatch) "match" ppSpace str ppSpace "{"
  (ppHardLineUnlessUngrouped bc_disp_stmt)* ppDedent(ppHardLineUnlessUngrouped "}") : bc_disp_stmt
scoped syntax (name := dBlock) "{" (ppHardLineUnlessUngrouped bc_disp_stmt)*
  ppDedent(ppHardLineUnlessUngrouped "}") : bc_disp_block
scoped syntax (name := dBlockEmpty) "{" ppSpace "}" : bc_disp_block
/-- A block of a single simple statement, on one line. -/
scoped syntax (name := dBlock1) "{" ppSpace bc_disp_stmt ppSpace "}" : bc_disp_block
scoped syntax:max (name := dBlockTerm) bc_disp_block : term
scoped syntax:max (name := dStmtTerm) bc_disp_stmt : term

end Kinds

def enabled : DelabM Bool := do
  return pp.bc.syntax.get (← getOptions)

/-- The type declarations of the crate of the displayed goal (`pp.bc.crate`), if
    any. -/
def crateTypes : MetaM (List Print.PTypeDecl) := do
  let n := pp.bc.crate.get (← getOptions)
  if n.isEmpty then return []
  try
    return (← Print.Decode.crateDecls n.toName).filterMap fun | .ty d => some d | _ => none
  catch _ => return []

/-- Display `x` with the crate of the declaration context `D` (`X.decls`). -/
def withCrate (D : Expr) (x : DelabM α) : DelabM α := do
  let some n := (← instantiateMVars D).getAppFn.constName? | x
  withTheReader Core.Context (fun c => { c with options := pp.bc.crate.set c.options n.toString }) x

private def identTerm (s : String) : Term :=
  ⟨Syntax.ident .none s.toRawSubstring (.mkSimple s) []⟩

private def kind (k : Name) : Name := `BorrowCheck.BC.Syntax.Display.Kinds ++ k

private def node (k : Name) (args : Array Syntax) : Term :=
  ⟨Syntax.node .none (kind k) args⟩

private def atom (s : String) : Syntax := Syntax.atom .none s

private def sep (ts : Array Term) : Syntax :=
  Syntax.mkSep (ts.map (·.raw)) (atom ",")

/-- The optional generic arguments `<…>` of a constructor. -/
private def optGenerics (τs : Array Term) : Syntax :=
  if τs.isEmpty then mkNullNode else mkNullNode #[atom "<", sep τs, atom ">"]

private def getStringArg (i : Nat) : DelabM String := do
  let .lit (.strVal s) ← withNaryArg i getExpr | failure
  pure s

/-- The elements of the list literal at the current position. -/
private partial def delabListElems (d : DelabM Term) : DelabM (Array Term) := do
  let e ← getExpr
  if e.isAppOfArity ``List.nil 1 then pure #[]
  else if e.isAppOfArity ``List.cons 3 then
    let h ← withNaryArg 1 d
    let t ← withNaryArg 2 (delabListElems d)
    pure (#[h] ++ t)
  else failure

/-- An optional lifetime: `'a`, a bound lifetime, or `none`. -/
private def delabOptLft : DelabM Term := do
  let e ← getExpr
  if e.isAppOfArity ``Option.some 2 then
    withNaryArg 1 do
      if (← getExpr).isAppOfArity ``LftVar.free 1 then withNaryArg 0 delab else delab
  else if e.isAppOfArity ``Option.none 1 then pure ⟨Syntax.node .none strLitKind #[atom "∅"]⟩
  else delab

@[app_delab BorrowCheck.BC.Ty.var]
def delabVar : Delab := do
  guard (← enabled)
  return identTerm (← getStringArg 0)

@[app_delab BorrowCheck.BC.Ty.adt]
def delabAdt : Delab := do
  guard (← enabled)
  let T ← getStringArg 0
  let αs ← withNaryArg 1 (delabListElems delabOptLft)
  let τs ← withNaryArg 2 (delabListElems delab)
  let args := αs ++ τs
  if args.isEmpty then return identTerm T
  return node `dAdt #[(identTerm T).raw, atom "<", sep args, atom ">"]

@[app_delab BorrowCheck.BC.Ty.cons]
def delabCons : Delab := do
  guard (← enabled)
  let T ← getStringArg 0
  let some n := (← withNaryArg 1 getExpr).nat? | failure
  let τs ← withNaryArg 2 (delabListElems delab)
  let υs ← withNaryArg 3 (delabListElems delab)
  let ti := (← crateTypes).find? (·.name == T)
  let args := #[atom "(", sep υs, atom ")"]
  match ti.bind (·.ctors) |>.bind (·[n]?) |>.map (·.name) with
  | some (some C) =>
    return node `dCons (#[(identTerm T).raw, atom "::", (identTerm C).raw, optGenerics τs] ++ args)
  | some none => return node `dStruct (#[(identTerm T).raw, optGenerics τs] ++ args)
  | none =>
    return node `dConsIdx
      (#[(identTerm T).raw, atom "::#", Syntax.mkNumLit (toString n), optGenerics τs] ++ args)

@[app_delab BorrowCheck.BC.Ty.tuple]
def delabTuple : Delab := do
  guard (← enabled)
  let τs ← withNaryArg 0 (delabListElems delab)
  if h : τs.size = 1 then return node `dTuple1 #[atom "(", τs[0].raw, atom ",)"]
  return node `dTuple #[atom "(", sep τs, atom ")"]

@[app_delab BorrowCheck.BC.LftVar.bound]
def delabBound : Delab := do
  guard (← enabled)
  let b ← withNaryArg 0 getExpr
  guard (b.isAppOfArity ``BoundLft.mk 2)
  let some d := b.appFn!.appArg!.nat? | failure
  let some i := b.appArg!.nat? | failure
  `(⟨$(quote d), $(quote i)⟩)

private def delabLftVarConstraint : DelabM Term := do
  let e ← getExpr
  guard (e.isAppOfArity ``LftVarConstraint.mk 2)
  let shorter ← withNaryArg 0 delabOptLft
  let longer ← withNaryArg 1 delabOptLft
  return node `dOutlives #[shorter.raw, atom "<=", longer.raw]

@[app_delab BorrowCheck.BC.Ty.fnPtr]
def delabFnPtr : Delab := do
  guard (← enabled)
  let some n := (← withNaryArg 0 getExpr).nat? | failure
  let cs ← withNaryArg 1 (delabListElems delabLftVarConstraint)
  let τs ← withNaryArg 2 (delabListElems delab)
  let τ ← withNaryArg 3 delab
  let binder := if n == 0 then mkNullNode
    else mkNullNode #[atom "for<", Syntax.mkNumLit (toString n), atom ">"]
  let wh := if cs.isEmpty then mkNullNode else mkNullNode #[atom "where", sep cs]
  return node `dFnPtr #[binder, atom "fn(", sep τs, atom ")", atom "->", τ.raw, wh]

/-! #### Statements, blocks, and the contexts `Δ` and `Γ` -/

/-- A string displayed verbatim (a string literal node, without the quotes). -/
def textNode (s : String) : Syntax := Syntax.node .none strLitKind #[atom s]

def kindNode (k : Name) (args : Array Syntax) : Syntax := Syntax.node .none (kind k) args

/-- `s` displayed verbatim, as a term. -/
def textTerm (s : String) : Term := ⟨kindNode `dText #[textNode s]⟩

open Print in
/-- The printing context of goals: the types of the crate of the goal, in display
    mode. -/
def displayCtx (types : List PTypeDecl)
    (matchCtors : List (String × String × List (Option String)) := [])
    (vars : List (String × Ty) := []) : Ctx :=
  { types, lenient := true, matchCtors, vars }

open Print in
mutual

partial def stxStmt : PStmt → PM Syntax
  | s@(.switch _ [(.bool true, []), (.bool false, [.abort])] none) => simple s
  | .switch p [(.bool true, bt), (.bool false, bf)] none => do
    let t ← stxBlock bt
    let els ← if bf.isEmpty then pure mkNullNode
      else pure (mkNullNode #[atom "else", ← stxBlock bf])
    return kindNode `dIf #[atom "if", textNode ((← pPlace p)), t, els]
  | .switch p arms fb => do
    let mut as := #[]
    for (l, b) in arms do
      as := as.push (kindNode `dArm #[textNode (pLit l), atom "=>", ← stxBlock b])
    if let some b := fb then
      as := as.push (kindNode `dArm #[textNode "_", atom "=>", ← stxBlock b])
    return kindNode `dSwitch #[atom "switch", textNode ((← pPlace p)), atom "{", mkNullNode as, atom "}"]
  | .mtch p arms => do
    let mut as := #[]
    for (n, b) in arms do
      as := as.push (kindNode `dArm #[textNode (← pArmCtor p n), atom "=>", ← stxBlock b])
    return kindNode `dMatch #[atom "match", textNode ((← pPlace p)), atom "{", mkNullNode as, atom "}"]
  | .loop b => return kindNode `dLoop #[atom "loop", ← stxBlock b]
  | s => simple s
where
  simple (s : PStmt) : PM Syntax := do
    return kindNode `dStmtText #[textNode (toString (← pStmt s))]

partial def stxBlock (b : List PStmt) : PM Syntax := do
  if b.isEmpty then return kindNode `dBlockEmpty #[atom "{", atom "}"]
  if let [s] := b then
    if isSimple s then return kindNode `dBlock1 #[atom "{", ← stxStmt s, atom "}"]
  return kindNode `dBlock #[atom "{", mkNullNode (← b.mapM stxStmt).toArray, atom "}"]

end

/-- Run a printing function in the display context, or fail. -/
def runDisplay (x : Print.PM α)
    (matchCtors : List (String × String × List (Option String)) := [])
    (vars : List (String × Ty) := []) : DelabM α := do
  match x.run (displayCtx (← crateTypes) matchCtors vars) with
  | .ok a => pure a
  | .error _ => failure

/-- A block, `{ s₀ s₁ … }`, with one statement per line. -/
def delabBlock : Delab := do
  guard (← enabled)
  let e ← getExpr
  guard ((e.isAppOfArity ``List.cons 3 || e.isAppOfArity ``List.nil 1) &&
    e.getAppArgs[0]!.isConstOf ``Statement)
  let b ← try Print.Decode.block e catch _ => failure
  return ⟨kindNode `dBlockTerm #[← runDisplay (stxBlock b)]⟩

@[app_delab List.cons] def delabBlockCons : Delab := delabBlock
@[app_delab List.nil] def delabBlockNil : Delab := delabBlock

/-- A statement. -/
def delabStmt : Delab := do
  guard (← enabled)
  let s ← try Print.Decode.stmt (← getExpr) catch _ => failure
  return ⟨kindNode `dStmtTerm #[← runDisplay (stxStmt s)]⟩

@[app_delab Statement.assign] def delabAssign : Delab := delabStmt
@[app_delab Statement.abort] def delabAbort : Delab := delabStmt
@[app_delab Statement.free] def delabFree : Delab := delabStmt
@[app_delab Statement.call] def delabCall : Delab := delabStmt
@[app_delab Statement.callPtr] def delabCallPtr : Delab := delabStmt
@[app_delab Statement.return] def delabReturn : Delab := delabStmt
@[app_delab Statement.break] def delabBreak : Delab := delabStmt
@[app_delab Statement.continue] def delabContinue : Delab := delabStmt
@[app_delab Statement.nop] def delabNop : Delab := delabStmt
@[app_delab Statement.switch] def delabSwitch : Delab := delabStmt
@[app_delab Statement.match] def delabMatch : Delab := delabStmt
@[app_delab Statement.loop] def delabLoop : Delab := delabStmt

/-- `Δ⟨A: Move + Forget, B⟩`: the type variables with their clauses. -/
def pTyVarCtx (xs : List String) (move copy forget : List String) : String :=
  let bs (x : String) : List String :=
    (if move.contains x then ["Move"] else []) ++
    (if copy.contains x then ["Copy"] else []) ++
    (if forget.contains x then ["Forget"] else [])
  let ps := xs.map fun x =>
    match bs x with
    | [] => x
    | b => s!"{x}: {" + ".intercalate b}"
  s!"Δ⟨{", ".intercalate ps}⟩"

/-- `Γ⟨live 'a 'b | frozen 'a | 'b ≤ 'a⟩`: the live lifetimes, the frozen ones and
    the constraints (`shorter ≤ longer`), without the empty parts. -/
def pLftCtx (live frozen : List String) (cs : List LftConstraint) : String :=
  let lfts (xs : List String) := " ".intercalate (xs.map (s!"'{·}"))
  let parts :=
    (if live.isEmpty then [] else [s!"live {lfts live}"]) ++
    (if frozen.isEmpty then [] else [s!"frozen {lfts frozen}"]) ++
    (if cs.isEmpty then [] else
      [", ".intercalate (cs.map fun c => s!"'{c.shorter.name} ≤ '{c.longer.name}")])
  s!"Γ⟨{" | ".intercalate parts}⟩"

/-- The declaration of a function given by its name (`X.Fn.f`). -/
def funDeclOf (e : Expr) : MetaM Print.PFunDecl := do
  let e ← instantiateMVars e
  let .const n _ := e | throwError "not a function declaration constant"
  Print.Decode.defBody n Print.Decode.funDecl

/-- `Δ(f)`, the type-variable context of a function. -/
@[app_delab BorrowCheck.BC.FunDecl.tyVarCtx]
def delabTyVarCtx : Delab := do
  guard (← enabled)
  let d ← try funDeclOf (← withNaryArg 0 getExpr) catch _ => failure
  return textTerm (pTyVarCtx d.typeVars d.move d.copy d.forget)

/-- `Γ(f)`, the lifetime context a function body is checked under. -/
@[app_delab BorrowCheck.BC.FunDecl.lftCtx]
def delabFunLftCtx : Delab := do
  guard (← enabled)
  let d ← try funDeclOf (← withNaryArg 0 getExpr) catch _ => failure
  return textTerm (pLftCtx d.lifetimes d.lifetimes d.constraints)

end BorrowCheck.BC.Syntax.Display
