/-
  BorrowCheck.BC.Syntax.Elab — Elaboration of the Rust-like BC syntax

  Part of the trusted computing base: a direct, syntax-directed translation of the
  grammar of `Grammar.lean` into BC declarations, with no inference. The only
  non-local information is a resolution table built from the items of the crate
  (type names with their parameters and constructor names, function names).

  Mapping table (syntax ↦ BC):

  Types
  - `bool`, `u8` … `isize`                ↦ `.lit .bool`, `.lit (.int .u8)` …
  - `T` (type parameter in scope)         ↦ `.var "T"`
  - `T`, `T<'a…, τ…>` (declared type)    ↦ `.adt "T" [some 'a…] [τ…]`
  - `Box<τ>`                              ↦ `.box τ`
  - `&'a mut τ`                           ↦ `.mutBorrow (some 'a) τ τ`
  - `&'a τ`                               ↦ `.shrBorrow (some 'a) τ`
  - `&'a mut (τ_p | τ_c)`                 ↦ `.mutBorrow (some 'a) τ_p τ_c`
  - `mut_loan 'a τ`, `shared_loan 'a τ`   ↦ `.mutLoan (some 'a) τ`, `.shrLoan (some 'a) τ`
  - `⊥(τ)`                                ↦ `.bot τ`
  - `∅` in place of a lifetime `'a` of a type ↦ `none` (the empty lifetime)
  - `()`, `(τ,)`, `(τ₀, τ₁, …)`           ↦ `.tuple […]`; `(τ)` ↦ `τ`
  - `for<'x…> fn(τ…) -> τ`                ↦ `.fnPtr n [] [τ…] τ`
  - `(for<'x…> fn(τ…) -> τ where 'b <= 'a)` ↦ `.fnPtr n [⟨some 'b, some 'a⟩] [τ…] τ`
    (`-> τ` omitted: `()`; `for<…>` omitted: `n = 0`; constraints only in the
    parenthesized form, so that they never capture the clause of an item)
  - a lifetime `'x` bound by the `d`-th enclosing `for<…>` (innermost: 0) at
    position `i` ↦ `.bound ⟨d, i⟩`; any other lifetime `'a` ↦ `.free ⟨"a"⟩`

  Places, operands, rvalues
  - `x` (an input or a local), `@out`, `*p`, `p.n` ↦ `⟨"x", []⟩`, `outPlace`, `p ++ [.deref]`, `p ++ [.tupleField n]`
  - `(p as T::C).k`, `(p as S).k`       ↦ `p ++ [.consField "T" n k]`, `n` the index of `C`
    (`0` for a struct `S`)
  - `move p`, `copy p`                    ↦ `.move p`, `.copy p`
  - `true`, `false`, `3u32`, `(-3i32)`    ↦ `.lit (.bool …)`, `.lit (.int .u32 3)`, …
  - `(op₀, op₁, …)`                       ↦ `.tuple […]` (as for types)
  - `T::<τ…>::C(op…)`                    ↦ `.cons "T" n [τ…] [op…]`, `n` the index of `C`
  - `S::<τ…>(op…)` (struct `S`)          ↦ `.cons "S" 0 [τ…] [op…]`
    (no lifetime arguments; the turbofish is mandatory when the type has type
    parameters, absent otherwise)
  - `&mut p`, `&two_phase p`, `&p`        ↦ `.mutBorrow p`, `.resBorrow p`, `.shrBorrow p`
  - `op ⊙ op`, `!op`, `-op`, `op as τ_int` ↦ `.binOp ⊙ …`, `.unOp .not …`, `.unOp .neg …`, `.cast …`
  - `Box::new(op)`                        ↦ `.new op`
  - `f::<'a…, τ…>` (no argument list)    ↦ `.fnPtr "f" 0 [.free 'a…] [τ…]`
  - `for<'x…> f::<ℓ…, τ…>`               ↦ `.fnPtr "f" n [ℓ…] [τ…]`

  Statements
  - `p = rv;`                             ↦ `.assign p rv`
  - `p = f::<'a…, τ…>(op…);`             ↦ `.call p "f" ['a…] [τ…] [op…]`
  - `p = (op)::<'a…>(op…);`              ↦ `.callPtr p op ['a…] [op…]`
  - `abort;`, `free p;`, `return;`, `nop;` ↦ `.abort`, `.free p`, `.return`, `.nop`
  - `break;`, `break n;`, `continue n;`   ↦ `.break 0`, `.break n`, `.continue n`
  - `switch p { lit => {b}, …, _ => {b} }` ↦ `.switch p (ofList [(lit, b), …]) (some b)`
  - `if p {b₁} else {b₂}`                 ↦ `.switch p (ofList [(true, b₁), (false, b₂)]) none`
    (`else` omitted: `b₂ = []`)
  - `assert_abort!(p);`                   ↦ `.switch p (ofList [(true, []), (false, [.abort])]) none`
  - `match p { T::C => {b}, … }`          ↦ `.match p (ofList [(n, b), …])`
  - `loop {b}`                            ↦ `.loop b`

  Declarations
  - `enum T<v 'a…, v A: B + …, …> where 'b <= 'a, A: B + … has … { C(τ…), D { x: τ }, … }`
    ↦ a `TypeDecl` whose constructors are the variants, in order; `struct S…`
    has a single unnamed constructor. A variant `C(τ…)` or `C { x: τ, … }` ↦
    `Constructor.mk (some "C") [] [Field.mk none τ, …]` (resp. `Field.mk (some "x") τ`),
    the constructor of a struct ↦ `Constructor.mk none [] […]`.
  - `C(exists 'g…, τ…)`, `C { exists 'g…, x: τ, … }` (also for structs) ↦
    `Constructor.mk (some "C") [⟨"g"⟩, …] […]`: the existential lifetimes of the
    constructor, pairwise distinct and distinct from the lifetime parameters, are
    free lifetimes `.free ⟨"g"⟩` in its fields only (not in the `where` clauses).
    Variances `v` are mandatory: `+`, `-`, `=`.
  - `fn f<'a…, A: B + …, …>(x: τ…) -> τ where 'b <= 'a, A: B + … { let y: τ; … }`
    ↦ a `FunDecl` (`-> τ` omitted: `()`).
  - Clauses are explicit (no defaults):
    - type: `forget` (resp. `call`) lists the parameters `A` with `A: Forget`
      (resp. `A: Call`), in parameter order (bounds of the parameters or of the
      `where` clauses; `Move` and `Copy` are rejected);
      `has Move if A₀: Move and A₁: Move …` ↦ `move = some sel`, where `sel[j]`
      iff `A_j` is a condition (`has Move`: no condition; no `has Move` clause:
      `move = none`); likewise `has Copy if A₀: Copy …` and `copy`.
    - function: `move`, `copy`, `forget` list the parameters `A` with `A: Move`,
      `A: Copy`, `A: Forget`, in parameter order (`Call` is rejected).
  - `'b <= 'a` (`'a` outlives `'b`)       ↦ the constraint `⟨'b, 'a⟩` (shorter, longer), in
    the list `lifetimeConstraints` of a type or function declaration, in order
  - `external fn …;`, `external type …;`: as above, the locals and body (resp.
    the constructors) being fields of the structure `X.Externals`.

  `crate X begin item* end` defines `X.Ty.T : TypeDecl` and `X.Fn.f : FunDecl`
  for every item, and `X.decls : DeclCtx` with the types and the functions in
  the order of the items. With external items, these items and `X.decls` take
  an argument `ext : X.Externals`, and `X.Externals.WellFormed ext` (resp.
  `X.Externals.BorrowChecks ext`) is the conjunction, in the order of the items,
  of `T_d.WellFormed (X.decls ext)` and `f_d.WellFormed (X.decls ext)` for the
  external types and functions (resp. of `∀ hwf, f_d.BorrowChecks (X.decls ext)
  hwf` for the external functions); `True` when there is none.
-/
import Lean
import BorrowCheck.BC.Syntax.Grammar
import BorrowCheck.BC.Declarations
import BorrowCheck.BC.FunDeclWellFormed
import BorrowCheck.BC.EvalStatement

namespace BorrowCheck.BC.Syntax

open Lean Elab Command Term Meta
open BorrowCheck.BC

/-! ### Resolution table -/

/-- What the elaborator needs to know about a type declaration. -/
structure TypeInfo where
  name : String
  lifetimes : Array String
  typeVars : Array String
  /-- The names of the constructors; `none` for the constructor of a struct. -/
  ctors : Array (Option String)
  /-- The names of the fields of each constructor. -/
  fieldNames : Array (Array (Option String))
  /-- External types have no known constructors. -/
  external : Bool
  deriving Inhabited, Repr

/-- What the elaborator needs to know about a function declaration. -/
structure FunInfo where
  name : String
  lifetimes : Array String
  typeVars : Array String
  deriving Inhabited, Repr

structure Table where
  types : Array TypeInfo := #[]
  funs : Array FunInfo := #[]
  deriving Inhabited

def Table.findType? (t : Table) (n : String) : Option TypeInfo :=
  t.types.find? (·.name == n)

def Table.findFun? (t : Table) (n : String) : Option FunInfo :=
  t.funs.find? (·.name == n)

/-! ### Scopes -/

structure Scope where
  table : Table
  /-- The type parameters in scope. -/
  tyVars : List String := []
  /-- The lifetimes bound by the enclosing `for<…>` binders, innermost first. -/
  binders : List (List String) := []
  /-- When set, every free lifetime must be one of these. -/
  freeLfts : Option (List String) := none
  /-- When set, every variable of a place must be one of these (or `@out`). -/
  vars : Option (List String) := none

abbrev TrM := ReaderT Scope TermElabM

/-! ### Syntax helpers -/

def identStr (stx : Syntax) : String := stx.getId.toString (escape := false)


/-- The text of the first atom of a syntax tree. -/
partial def firstAtom : Syntax → String
  | .atom _ v => v
  | .node _ _ args => args.foldl (fun acc a => if acc.isEmpty then firstAtom a else acc) ""
  | _ => ""

/-- The text of a `bcName`: an identifier or a display token. -/
def nameStr (stx : Syntax) : String :=
  let x := stx[0]
  if x.isIdent then identStr x else firstAtom x

/-- The parser may return a `choice` node with identical alternatives (a
    production reachable both from an identifier and from a non-reserved
    keyword); take the first one. -/
def unchoice (stx : Syntax) : Syntax :=
  if stx.getKind == choiceKind then stx[0] else stx

/-- The name of a lifetime `'a` (`lftP`). -/
def lftStr (stx : Syntax) : String := identStr stx[1]

def intTyOf? : String → Option (Name × Nat × Bool)
  | "u8" => some (``IntTy.u8, 8, false)
  | "u16" => some (``IntTy.u16, 16, false)
  | "u32" => some (``IntTy.u32, 32, false)
  | "u64" => some (``IntTy.u64, 64, false)
  | "u128" => some (``IntTy.u128, 128, false)
  -- the width of `usize`/`isize` is platform dependent: literals are checked
  -- against the smallest supported width
  | "usize" => some (``IntTy.usize, 32, false)
  | "i8" => some (``IntTy.i8, 8, true)
  | "i16" => some (``IntTy.i16, 16, true)
  | "i32" => some (``IntTy.i32, 32, true)
  | "i64" => some (``IntTy.i64, 64, true)
  | "i128" => some (``IntTy.i128, 128, true)
  | "isize" => some (``IntTy.isize, 32, true)
  | _ => none

def reservedTypeNames : List String :=
  ["bool", "Box", "mut_loan", "shared_loan", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32",
   "i64", "i128", "isize"]

def mkList (ts : Array Term) : TrM Term := `([$ts,*])

def checkNodup (what : String) (stxs : Array Syntax) (names : Array String) : TrM Unit := do
  for h : i in [0:names.size] do
    for j in [0:i] do
      if names[j]! == names[i] then
        throwErrorAt stxs[i]! "duplicate {what} '{names[i]}'"

/-! ### Lifetimes -/

def findBound (binders : List (List String)) (a : String) : Option (Nat × Nat) :=
  go binders 0
where
  go : List (List String) → Nat → Option (Nat × Nat)
    | [], _ => none
    | b :: bs, d => match b.idxOf? a with
      | some i => some (d, i)
      | none => go bs (d + 1)

def checkFreeLft (stx : Syntax) (a : String) : TrM Unit := do
  let s ← read
  if let some ls := s.freeLfts then
    unless ls.contains a do
      throwErrorAt stx "undeclared lifetime '{a}"

/-- A lifetime as a `Lifetime` (a free lifetime). -/
def trLifetime (stx : Syntax) : TrM Term := do
  let a := lftStr stx
  if (findBound (← read).binders a).isSome then
    throwErrorAt stx "the lifetime '{a} is bound by a function-pointer type here"
  checkFreeLft stx a
  `(Lifetime.mk $(quote a))

/-- A lifetime as a `LftVar`: bound by an enclosing binder, or free. -/
def trLftVar (stx : Syntax) : TrM Term := do
  let a := lftStr stx
  match findBound (← read).binders a with
  | some (d, i) => `(LftVar.bound (BoundLft.mk $(quote d) $(quote i)))
  | none =>
    checkFreeLft stx a
    `(LftVar.free (Lifetime.mk $(quote a)))

/-- The lifetime `'a` of a `bcLft` generic argument of a call, a constructor or
    a function pointer, which may not be `∅`. -/
def lftArg (stx : Syntax) : TrM Syntax := do
  let x := stx[0]
  unless x.getKind == ``lftP do
    throwErrorAt stx "the empty lifetime `∅` cannot be passed as an argument"
  return x

/-- An optional lifetime of a type (`bcLft`): `'a`, or `∅` (`none`). -/
def trOptLft (stx : Syntax) : TrM Term := do
  let x := stx[0]
  if x.getKind == ``lftP then `(some $(← trLftVar x)) else `(none)

/-- A lifetime constraint `'b <= 'a` of a function-pointer type. -/
def trLftVarConstraint (stx : Syntax) : TrM Term := do
  let b ← trLftVar stx[0]
  let a ← trLftVar stx[2]
  `(LftVarConstraint.mk (some $b) (some $a))

/-! ### Types -/

/-- Split the generic arguments of an application into lifetimes and types. -/
def splitGenericArgs (args : Array Syntax) : TrM (Array Syntax × Array Syntax) := do
  let mut lfts := #[]
  let mut tys := #[]
  for a in args do
    let a' := a[0]
    if a'.getKind == ``bcLft then
      unless tys.isEmpty do
        throwErrorAt a "lifetime arguments must come before type arguments"
      lfts := lfts.push a'
    else
      tys := tys.push a'
  return (lfts, tys)

mutual

partial def trTy (stx : Syntax) : TrM Term := do
  let stx := unchoice stx
  let k := stx.getKind
  if k == ``tyIdent then
    let n := nameStr stx[0]
    if n == "bool" then return ← `(Ty.lit Literal.Ty.bool)
    if let some (c, _, _) := intTyOf? n then
      return ← `(Ty.lit (Literal.Ty.int $(mkCIdent c)))
    let s ← read
    if s.tyVars.contains n then return ← `(Ty.var $(quote n))
    match s.table.findType? n with
    | some ti =>
      unless ti.lifetimes.isEmpty && ti.typeVars.isEmpty do
        throwErrorAt stx "missing generic arguments for '{n}'"
      `(Ty.adt $(quote n) [] [])
    | none => throwErrorAt stx "unknown type '{n}'"
  else if k == ``tyApp then
    let n := identStr stx[0]
    let (lfts, tys) ← splitGenericArgs stx[2].getSepArgs
    if n == "Box" then
      unless lfts.isEmpty && tys.size == 1 do
        throwErrorAt stx "Box takes exactly one type argument"
      return ← `(Ty.box $(← trTy tys[0]!))
    let some ti := (← read).table.findType? n
      | throwErrorAt stx[0] "unknown type '{n}'"
    unless lfts.size == ti.lifetimes.size && tys.size == ti.typeVars.size do
      throwErrorAt stx "'{n}' takes {ti.lifetimes.size} lifetime and {ti.typeVars.size} type arguments"
    let ls ← lfts.mapM trOptLft
    let ts ← tys.mapM trTy
    `(Ty.adt $(quote n) $(← mkList ls) $(← mkList ts))
  else if k == ``tyMutRef then
    let τ ← trTy stx[3]
    `(Ty.mutBorrow $(← trOptLft stx[1]) $τ $τ)
  else if k == ``tyShrRef then
    `(Ty.shrBorrow $(← trOptLft stx[1]) $(← trTy stx[2]))
  else if k == ``tyMutBorrow then
    `(Ty.mutBorrow $(← trOptLft stx[1]) $(← trTy stx[4]) $(← trTy stx[6]))
  else if k == ``tyMutLoan then
    `(Ty.mutLoan $(← trOptLft stx[1]) $(← trTy stx[2]))
  else if k == ``tyShrLoan then
    `(Ty.shrLoan $(← trOptLft stx[1]) $(← trTy stx[2]))
  else if k == ``tyBot then
    `(Ty.bot $(← trTy stx[2]))
  else if k == ``tyTuple then
    let elems := stx[1].getSepArgs
    if elems.size == 1 then trTy elems[0]!
    else `(Ty.tuple $(← mkList (← elems.mapM trTy)))
  else if k == ``tyTuple1 then
    `(Ty.tuple [$(← trTy stx[1])])
  else if k == ``tyFnPtr || k == ``tyFnPtrWhere then
    -- the parenthesized form has a leading `(`, a `where` and a closing `)`
    let o := if k == ``tyFnPtrWhere then 1 else 0
    let binderStx := if stx[o].getNumArgs == 0 then #[] else stx[o][2].getSepArgs
    let names := binderStx.map lftStr
    checkNodup "lifetime binder" binderStx names
    withReader (fun s => { s with binders := names.toList :: s.binders }) do
      let ins ← stx[o + 3].getSepArgs.mapM trTy
      let out ← if stx[o + 5].getNumArgs == 0 then `(Ty.tuple []) else trTy stx[o + 5][1]
      let cs ← if k == ``tyFnPtrWhere then stx[o + 7].getSepArgs.mapM trLftVarConstraint
        else pure #[]
      `(Ty.fnPtr $(quote names.size) $(← mkList cs) $(← mkList ins) $out)
  else throwErrorAt stx "unexpected type syntax"

end

/-! ### Literals and places -/

/-- A literal, with a key identifying its value (to detect duplicate arms). -/
def trLit (stx : Syntax) : TrM (Term × String) := do
  let stx := unchoice stx
  let k := stx.getKind
  if k == ``litTrue then return (← `(Literal.Val.bool true), "true")
  if k == ``litFalse then return (← `(Literal.Val.bool false), "false")
  let neg := k == ``litNegInt
  let (numStx, tyStx) := if neg then (stx[2], stx[3]) else (stx[0], stx[1])
  let some n := numStx.isNatLit? | throwErrorAt numStx "expected a natural number"
  let tyName := nameStr tyStx
  let some (c, w, signed) := intTyOf? tyName
    | throwErrorAt tyStx "unknown integer type '{tyName}'"
  if neg then
    unless signed do throwErrorAt stx "negative literal of unsigned type {tyName}"
    unless n ≤ 2 ^ (w - 1) do throwErrorAt stx "literal out of range for {tyName}"
    let t ← `(Literal.Val.int $(mkCIdent c) (BitVec.ofInt _ (-$(quote n))))
    return (t, s!"-{n}{tyName}")
  else
    unless n < 2 ^ (if signed then w - 1 else w) do
      throwErrorAt stx "literal out of range for {tyName}"
    let t ← `(Literal.Val.int $(mkCIdent c) (BitVec.ofNat _ $(quote n)))
    return (t, s!"{n}{tyName}")

/-! ### Operands and rvalues -/

/-- The parts of a name path `head::<args>::name(ops)`. -/
structure NamePathParts where
  head : Syntax
  generics : Option (Array Syntax)
  name : Option Syntax
  args : Option (Array Syntax)

def namePathParts (stx : Syntax) : NamePathParts :=
  { head := stx[0]
    generics := if stx[1].getNumArgs == 0 then none else some stx[1][0][2].getSepArgs
    name := if stx[2].getNumArgs == 0 then none else some stx[2][1]
    args := if stx[3].getNumArgs == 0 then none else some stx[3][1].getSepArgs }

/-- Generic arguments of a constructor or a call: free lifetimes and types, with
    the arity of the declaration. -/
def trGenerics (stx : Syntax) (what : String) (gen : Option (Array Syntax))
    (nLfts nTys : Nat) : TrM (Term × Term) := do
  let (lfts, tys) ← match gen with
    | none => pure (#[], #[])
    | some args => splitGenericArgs args
  if gen.isNone && (nLfts != 0 || nTys != 0) then
    throwErrorAt stx "{what}: explicit generic arguments `::<…>` are required"
  if gen.isSome && nLfts == 0 && nTys == 0 then
    throwErrorAt stx "{what} takes no generic arguments"
  unless lfts.size == nLfts && tys.size == nTys do
    throwErrorAt stx "{what} takes {nLfts} lifetime and {nTys} type arguments"
  return (← mkList (← lfts.mapM fun l => do trLifetime (← lftArg l)), ← mkList (← tys.mapM trTy))

/-- The constructor `T::C` (or the struct `S`) of a name path: the type, its entry in the
    table and the index of the constructor. -/
def trCtor (stx : Syntax) (p : NamePathParts) : TrM (String × TypeInfo × Nat) := do
  let T := identStr p.head
  let some ti := (← read).table.findType? T
    | throwErrorAt p.head "'{T}' is not a type (calls and function pointers are \
        only allowed as the right-hand side of an assignment)"
  if ti.external then throwErrorAt p.head "the constructors of '{T}' are not known"
  let n ← match p.name with
    | none =>
      unless ti.ctors.size == 1 && ti.ctors[0]! == none do
        throwErrorAt stx "'{T}' is not a struct: expected '{T}::C'"
      pure 0
    | some c =>
      let cn := identStr c
      match ti.ctors.findIdx? (· == some cn) with
      | some n => pure n
      | none => throwErrorAt c "'{T}' has no constructor '{cn}'"
  return (T, ti, n)

/-- A place, as its variable and its projections. -/
partial def trPlaceAux (stx : Syntax) : TrM (Term × Array Term) := do
  let stx := unchoice stx
  let k := stx.getKind
  if k == ``placeVar then
    let x := identStr stx[0]
    if let some vs := (← read).vars then
      unless vs.contains x do throwErrorAt stx "unknown variable '{x}'"
    return (quote x, #[])
  if k == ``placeOut then return (← `(outVar), #[])
  if k == ``placeParen then return ← trPlaceAux stx[1]
  if k == ``placeDeref then
    let (x, ps) ← trPlaceAux stx[1]
    return (x, ps.push (← `(Proj.deref)))
  if k == ``placeConsField then
    let (x, ps) ← trPlaceAux stx[1]
    let p : NamePathParts :=
      { head := stx[3]
        generics := none
        name := if stx[4].getNumArgs == 0 then none else some stx[4][1]
        args := none }
    let (T, ti, n) ← trCtor stx p
    let some f := stx[7][0].getAtomVal.toNat? | throwErrorAt stx[7] "expected a field index"
    unless f < ti.fieldNames[n]!.size do
      throwErrorAt stx[7] "the constructor has {ti.fieldNames[n]!.size} fields"
    return (x, ps.push (← `(Proj.consField $(quote T) $(quote n) $(quote f))))
  if k == ``placeField then
    let (x, ps) ← trPlaceAux stx[0]
    let some n := stx[2][0].getAtomVal.toNat? | throwErrorAt stx[2] "expected a field index"
    return (x, ps.push (← `(Proj.tupleField $(quote n))))
  throwErrorAt stx "unexpected place syntax"

def trPlace (stx : Syntax) : TrM Term := do
  let (x, ps) ← trPlaceAux stx
  `(Place.mk $x $(← mkList ps))

mutual

partial def trOp (stx : Syntax) : TrM Term := do
  let k := stx.getKind
  if k == choiceKind then
    -- `true` and `false` also parse as name paths
    match stx.getArgs.find? (·.getKind == ``opLit) with
    | some s => return ← trOp s
    | none => throwErrorAt stx "ambiguous operand"
  if k == ``opMove then return ← `(Operand.move $(← trPlace stx[1]))
  if k == ``opCopy then return ← `(Operand.copy $(← trPlace stx[1]))
  if k == ``opLit then return ← `(Operand.lit $((← trLit stx[0]).1))
  if k == ``opTuple then
    let elems := stx[1].getSepArgs
    if elems.size == 1 then return ← trOp elems[0]!
    return ← `(Operand.tuple $(← mkList (← elems.mapM trOp)))
  if k == ``opTuple1 then return ← `(Operand.tuple [$(← trOp stx[1])])
  if k == ``opNamePath then return ← trCons stx
  throwErrorAt stx "unexpected operand syntax"

/-- A name path in operand position: a constructor application. -/
partial def trCons (stx : Syntax) : TrM Term := do
  let p := namePathParts stx
  let (T, ti, n) ← trCtor stx p
  let (_, τs) ← trGenerics stx s!"'{T}'" p.generics 0 ti.typeVars.size
  let ops := p.args.getD #[]
  let nFields := ti.fieldNames[n]!.size
  unless ops.size == nFields do
    throwErrorAt stx "the constructor takes {nFields} arguments"
  `(Operand.cons $(quote T) $(quote n) $τs $(← mkList (← ops.mapM trOp)))

end

/-- The result of translating a right-hand side. -/
inductive RvRes where
  | rv : Term → RvRes
  /-- `f::<αs, τs>(ops)` -/
  | call : Term → Term → Term → Term → RvRes
  /-- `(op)::<αs>(ops)` -/
  | callPtr : Term → Term → Term → RvRes

def binOpOf? : String → Option Name
  | "+" => some ``BinOp.arith | "-" => some ``BinOp.arith | "*" => some ``BinOp.arith
  | "/" => some ``BinOp.arith | "%" => some ``BinOp.arith
  | "<" => some ``BinOp.cmp | "<=" => some ``BinOp.cmp | ">" => some ``BinOp.cmp
  | ">=" => some ``BinOp.cmp | "==" => some ``BinOp.cmp | "!=" => some ``BinOp.cmp
  | "&" => some ``BinOp.bit | "|" => some ``BinOp.bit | "^" => some ``BinOp.bit
  | "<<" => some ``BinOp.shift | ">>" => some ``BinOp.shift
  | _ => none

def binOpArg? : String → Option Name
  | "+" => some ``ArithOp.add | "-" => some ``ArithOp.sub | "*" => some ``ArithOp.mul
  | "/" => some ``ArithOp.div | "%" => some ``ArithOp.rem
  | "<" => some ``CmpOp.lt | "<=" => some ``CmpOp.le | ">" => some ``CmpOp.gt
  | ">=" => some ``CmpOp.ge | "==" => some ``CmpOp.eq | "!=" => some ``CmpOp.ne
  | "&" => some ``BitOp.and | "|" => some ``BitOp.or | "^" => some ``BitOp.xor
  | "<<" => some ``ShiftOp.shl | ">>" => some ``ShiftOp.shr
  | _ => none

def trRv (stx : Syntax) : TrM RvRes := do
  let stx := unchoice stx
  let k := stx.getKind
  if k == ``rvOp then
    let op := stx[0]
    if op.getKind == ``opNamePath then
      let p := namePathParts op
      let h := identStr p.head
      let s ← read
      -- `Box::new(op)` read as a name path: the token `Box::new` only exists where
      -- the notations of `RvalueFormat.lean` are open
      if h == "Box" && p.name.map identStr == some "new" && p.generics.isNone then
        match p.args with
        | some #[a] => return .rv (← `(Rvalue.new $(← trOp a)))
        | _ => throwErrorAt op "Box::new takes exactly one argument"
      if let some fi := s.table.findFun? h then
        if p.name.isSome then throwErrorAt op "unexpected '::' after a function name"
        match p.args with
        | some args =>
          let (αs, τs) ← trGenerics op s!"'{h}'" p.generics fi.lifetimes.size fi.typeVars.size
          return .call (quote h) αs τs (← mkList (← args.mapM trOp))
        | none =>
          let (lfts, tys) ← match p.generics with
            | none => pure (#[], #[])
            | some args => splitGenericArgs args
          unless lfts.size == fi.lifetimes.size && tys.size == fi.typeVars.size do
            throwErrorAt op "'{h}' takes {fi.lifetimes.size} lifetime and {fi.typeVars.size} type arguments"
          let ls ← lfts.mapM fun l => do trLftVar (← lftArg l)
          let ts ← tys.mapM trTy
          return .rv (← `(Rvalue.fnPtr $(quote h) 0 $(← mkList ls) $(← mkList ts)))
    return .rv (← `(Rvalue.op $(← trOp op)))
  if k == ``rvMutBorrow then return .rv (← `(Rvalue.mutBorrow $(← trPlace stx[1])))
  if k == ``rvBoxNew then return .rv (← `(Rvalue.new $(← trOp stx[2])))
  if k == ``rvResBorrow then return .rv (← `(Rvalue.resBorrow $(← trPlace stx[2])))
  if k == ``rvShrBorrow then return .rv (← `(Rvalue.shrBorrow $(← trPlace stx[1])))
  if k == ``rvBinOp then
    let o := (firstAtom stx[1]).trimAscii.toString
    let (some c, some a) := (binOpOf? o, binOpArg? o) | throwErrorAt stx[1] "unknown operator"
    return .rv (← `(Rvalue.binOp ($(mkCIdent c) $(mkCIdent a)) $(← trOp stx[0]) $(← trOp stx[2])))
  if k == ``rvNot then return .rv (← `(Rvalue.unOp UnOp.not $(← trOp stx[1])))
  if k == ``rvNeg then return .rv (← `(Rvalue.unOp UnOp.neg $(← trOp stx[1])))
  if k == ``rvCast then
    let n := nameStr stx[2]
    let some (c, _, _) := intTyOf? n | throwErrorAt stx[2] "expected an integer type"
    return .rv (← `(Rvalue.cast $(← trOp stx[0]) $(mkCIdent c)))
  if k == ``rvFnPtrFor then
    let binderStx := stx[2].getSepArgs
    let names := binderStx.map lftStr
    checkNodup "lifetime binder" binderStx names
    let f := identStr stx[4]
    let some fi := (← read).table.findFun? f | throwErrorAt stx[4] "unknown function '{f}'"
    let gen := if stx[5].getNumArgs == 0 then none else some stx[5][0][2].getSepArgs
    return ← withReader (fun s => { s with binders := names.toList :: s.binders }) do
      let (lfts, tys) ← match gen with
        | none => pure (#[], #[])
        | some args => splitGenericArgs args
      unless lfts.size == fi.lifetimes.size && tys.size == fi.typeVars.size do
        throwErrorAt stx "'{f}' takes {fi.lifetimes.size} lifetime and {fi.typeVars.size} type arguments"
      let ls ← lfts.mapM fun l => do trLftVar (← lftArg l)
      let ts ← tys.mapM trTy
      pure (.rv (← `(Rvalue.fnPtr $(quote f) $(quote names.size) $(← mkList ls) $(← mkList ts))))
  if k == ``rvCallPtr then
    let op ← trOp stx[1]
    let αs ← if stx[3].getNumArgs == 0 then pure #[] else stx[3][2].getSepArgs.mapM trLifetime
    let ops ← stx[5].getSepArgs.mapM trOp
    return .callPtr op (← mkList αs) (← mkList ops)
  throwErrorAt stx "unexpected rvalue syntax"

/-! ### Statements -/

mutual

partial def trBlock (stx : Syntax) : TrM Term := do
  -- `bcBlock`: `{ stmt* }`
  trStmts stx[1].getArgs

partial def trStmts (stmts : Array Syntax) : TrM Term := do
  mkList (← stmts.mapM trStmt)

partial def trStmt (stx : Syntax) : TrM Term := do
  let stx := unchoice stx
  let k := stx.getKind
  if k == ``stmtAssign then
    let p ← trPlace stx[0]
    match ← trRv stx[2] with
    | .rv rv => `(Statement.assign $p $rv)
    | .call f αs τs ops => `(Statement.call $p $f $αs $τs $ops)
    | .callPtr op αs ops => `(Statement.callPtr $p $op $αs $ops)
  else if k == ``stmtAbort then `(Statement.abort)
  else if k == ``stmtFree then `(Statement.free $(← trPlace stx[1]))
  else if k == ``stmtReturn then `(Statement.return)
  else if k == ``stmtBreak || k == ``stmtContinue then
    let n ← if stx[1].getNumArgs == 0 then pure 0 else
      match stx[1][0].isNatLit? with
      | some n => pure n
      | none => throwErrorAt stx[1] "expected a natural number"
    if k == ``stmtBreak then `(Statement.break $(quote n)) else `(Statement.continue $(quote n))
  else if k == ``stmtNop then `(Statement.nop)
  else if k == ``stmtSwitch then
    let p ← trPlace stx[1]
    let mut arms : Array Term := #[]
    let mut keys : Array String := #[]
    let mut keyStx : Array Syntax := #[]
    let mut fallback : Option Term := none
    let armStxs := stx[3].getArgs
    for h : i in [0:armStxs.size] do
      let arm := armStxs[i]
      let b ← trBlock arm[2]
      if arm[0].getKind == ``litTrue || arm[0].getKind == ``litFalse ||
          arm[0].getKind == ``litInt || arm[0].getKind == ``litNegInt then
        if fallback.isSome then throwErrorAt arm "the `_` arm must be the last one"
        let (lv, key) ← trLit arm[0]
        arms := arms.push (← `(($lv, $b)))
        keys := keys.push key
        keyStx := keyStx.push arm[0]
      else
        if fallback.isSome then throwErrorAt arm "duplicate `_` arm"
        fallback := some b
    checkNodup "switch arm" keyStx keys
    let fb ← match fallback with
      | some b => `(some $b)
      | none => `(none)
    `(Statement.switch $p (PartialMap.ofList $(← mkList arms)) $fb)
  else if k == ``stmtIf then
    let p ← trPlace stx[1]
    let bt ← trBlock stx[2]
    let bf ← if stx[3].getNumArgs == 0 then `([]) else trBlock stx[3][1]
    `(Statement.switch $p
        (PartialMap.ofList [(Literal.Val.bool true, $bt), (Literal.Val.bool false, $bf)]) none)
  else if k == ``stmtMatch then
    let p ← trPlace stx[1]
    let armStxs := stx[3].getArgs
    let mut arms : Array Term := #[]
    let mut keys : Array String := #[]
    let mut ty : Option String := none
    for arm in armStxs do
      let T := identStr arm[0]
      let cn := identStr arm[2]
      if let some T' := ty then
        unless T == T' do throwErrorAt arm[0] "all the arms must match on the same type '{T'}'"
      ty := some T
      let some ti := (← read).table.findType? T | throwErrorAt arm[0] "unknown type '{T}'"
      let some n := ti.ctors.findIdx? (· == some cn)
        | throwErrorAt arm[2] "'{T}' has no constructor '{cn}'"
      arms := arms.push (← `(($(quote n), $(← trBlock arm[4]))))
      keys := keys.push cn
    checkNodup "match arm" (armStxs.map (·[2])) keys
    `(Statement.match $p (PartialMap.ofList $(← mkList arms)))
  else if k == ``stmtLoop then `(Statement.loop $(← trBlock stx[1]))
  else if k == ``stmtAssertAbort then
    let p ← trPlace stx[2]
    `(Statement.switch $p
        (PartialMap.ofList [(Literal.Val.bool true, []), (Literal.Val.bool false, [Statement.abort])])
        none)
  else throwErrorAt stx "unexpected statement syntax"

end

/-! ### Declarations -/

/-- The `has` clauses of a type declaration: the parameters of the condition of
    `has Move` and of `has Copy` (`none` without the clause). -/
structure HasClauses where
  move : Option (Array Syntax) := none
  copy : Option (Array Syntax) := none

/-- The `has` clauses `(bcHas,+)?` of a type declaration. -/
def trHas (stx : Syntax) : TrM HasClauses := do
  let mut h : HasClauses := {}
  if stx.getNumArgs == 0 then return h
  for c in stx[0].getSepArgs do
    -- `has (Move|Copy) (if A: B and …)?`
    let which := firstAtom c[1]
    let conds := if c[2].getNumArgs == 0 then #[] else c[2][1].getSepArgs
    for cd in conds do
      unless firstAtom cd[2] == which do
        throwErrorAt cd "the conditions of `has {which}` are `{which}` bounds"
    let sel := conds.map (·[0])
    checkNodup "condition" sel (sel.map identStr)
    if which == "Move" then
      if h.move.isSome then throwErrorAt c "duplicate `has Move` clause"
      h := { h with move := some sel }
    else
      if h.copy.isSome then throwErrorAt c "duplicate `has Copy` clause"
      h := { h with copy := some sel }
  return h

/-- The bounds `B₀ + B₁ + …` of a `sepBy1(bcBound, " + ")` node. -/
def boundsOf (seps : Syntax) : Array (Syntax × String) :=
  seps.getSepArgs.map fun b => (b, firstAtom b)

/-- The clauses given by bounds: the parameters among `params` bounded by `b`,
    in parameter order. -/
def boundClause (params : Array String) (bounds : Array (String × String)) (b : String) :
    TrM Term := do
  mkList (← (params.filter fun a => bounds.contains (a, b)).mapM fun a => `($(quote a)))

/-- A clause selecting the parameters `sel` among `params`: one boolean per
    parameter. -/
def selClause (params : Array String) (sel : Array Syntax) : TrM Term := do
  for s in sel do
    unless params.contains (identStr s) do
      throwErrorAt s "'{identStr s}' is not a type parameter"
  let names := sel.map identStr
  mkList (← params.mapM fun a => if names.contains a then `(true) else `(false))

/-- `'b <= 'a` ↦ `⟨'b, 'a⟩`. -/
def trLftConstraint (stx : Syntax) : TrM Term := do
  `(LftConstraint.mk $(← trLifetime stx[0]) $(← trLifetime stx[2]))

/-- The parameters of a type declaration. -/
def tyParams (stx : Syntax) : Array (Syntax × String × Bool) :=
  -- (syntax, name, is a lifetime)
  if stx.getNumArgs == 0 then #[] else
  stx[1].getSepArgs.map fun p =>
    let x := p[1]
    if x.getKind == ``lftP then (p, lftStr x, true) else (p, identStr x[0], false)

/-- The bounds of the parameters of an item (`bcTyVar` nodes) and of its `where`
    clauses (`bcBounds` nodes): `(syntax, parameter, bound)`. -/
def itemBounds (tyVars : Array Syntax) (wheres : Array Syntax) :
    Array (Syntax × String × String) := Id.run do
  let mut bs := #[]
  for x in tyVars do
    if x[1].getNumArgs != 0 then
      for (b, n) in boundsOf x[1][1] do bs := bs.push (b, identStr x[0], n)
  for w in wheres do
    if w.getKind == ``bcBounds then
      for (b, n) in boundsOf w[2] do bs := bs.push (b, identStr w[0], n)
  return bs

/-- Check that the bounds are on type parameters, are among `allowed`, and are
    not repeated. -/
def checkBounds (tyVars : Array String) (allowed : Array String) (what : String)
    (bs : Array (Syntax × String × String)) : TrM (Array (String × String)) := do
  let mut seen := #[]
  for (b, a, n) in bs do
    unless tyVars.contains a do throwErrorAt b "'{a}' is not a type parameter"
    unless allowed.contains n do throwErrorAt b "{what} cannot have a `{n}` bound"
    if seen.contains (a, n) then throwErrorAt b "duplicate bound `{a}: {n}`"
    seen := seen.push (a, n)
  return seen

def trVariance (stx : Syntax) : TrM Term := do
  match firstAtom stx with
  | "+" => `(Variance.covariant)
  | "-" => `(Variance.contravariant)
  | _ => `(Variance.invariant)

/-- The fields of a variant or a struct: `(τ…)` or `{x: τ…}`. -/
def fieldsOf (stx : Syntax) : Array (Option String × Syntax) :=
  -- `group['(', (bcExists)?, null[τ…], ')']` or `group['{', (bcExists)?, null[bcField…], '}']`
  if firstAtom stx == "(" then stx[2].getSepArgs.map fun τ => (none, τ)
  else stx[2].getSepArgs.map fun f =>
    (if f[0].getNumArgs == 0 then none else some (identStr f[0][0]), f[1])

/-- The existential lifetimes `exists 'a, …,` of a variant or a struct (`lftP` nodes). -/
def existsOf (stx : Syntax) : Array Syntax :=
  -- `stx[1]` is `null[]` or `null[bcExists['exists', null[group[lftP, ',']…]]]`
  if stx[1].getNumArgs == 0 then #[] else stx[1][0][1].getArgs.map (·[0])

/-- A constructor of an item: its name, existential lifetimes and fields. -/
structure CtorSyntax where
  name : Option String
  exists_ : Array Syntax
  fields : Array (Option String × Syntax)

/-- The constructors of an item. -/
def itemCtors (stx : Syntax) : Array CtorSyntax :=
  let k := stx.getKind
  let ofGroup (n : Option String) (g : Syntax) : CtorSyntax := ⟨n, existsOf g, fieldsOf g⟩
  if k == ``itemEnum then
    stx[6].getSepArgs.map fun v =>
      if v[1].getNumArgs == 0 then ⟨some (identStr v[0]), #[], #[]⟩
      else ofGroup (some (identStr v[0])) v[1][0]
  else if k == ``itemStructTuple then
    #[ofGroup none (mkNullNode #[stx[3], stx[4], stx[5], stx[6]])]
  else if k == ``itemStructNamed then
    #[ofGroup none (mkNullNode #[stx[5], stx[6], stx[7], stx[8]])]
  else if k == ``itemStructUnit then #[⟨none, #[], #[]⟩]
  else #[]

def isTypeItem (stx : Syntax) : Bool :=
  stx.getKind == ``itemEnum || stx.getKind == ``itemStructTuple ||
  stx.getKind == ``itemStructNamed || stx.getKind == ``itemStructUnit ||
  stx.getKind == ``itemExternType

/-- The `where` clauses of an item. -/
def whereOf (stx : Syntax) : Array Syntax :=
  let k := stx.getKind
  let w :=
    if k == ``itemEnum then stx[3]
    else if k == ``itemStructTuple then stx[7]
    else if k == ``itemStructNamed then stx[3]
    else if k == ``itemStructUnit then stx[3]
    else if k == ``itemExternType then stx[4]
    else if k == ``itemFn then stx[7]
    else if k == ``itemExternFn then stx[8]
    else mkNullNode
  if w.getNumArgs == 0 then #[] else w[1].getSepArgs.map (·[0])

/-- The `has` clauses `(bcHas,+)?` of a type item. -/
def hasOf (stx : Syntax) : Syntax :=
  let k := stx.getKind
  if k == ``itemEnum then stx[4]
  else if k == ``itemStructTuple then stx[8]
  else if k == ``itemStructNamed then stx[4]
  else if k == ``itemStructUnit then stx[4]
  else if k == ``itemExternType then stx[5]
  else mkNullNode

/-- The name syntax of an item. -/
def itemName (stx : Syntax) : Syntax :=
  let k := stx.getKind
  if k == ``itemExternFn || k == ``itemExternType then stx[2] else stx[1]

def typeInfoOf (stx : Syntax) : TypeInfo :=
  let ps := tyParams (if stx.getKind == ``itemExternType then stx[3] else stx[2])
  let ctors := itemCtors stx
  { name := identStr (itemName stx)
    lifetimes := (ps.filter (·.2.2)).map (·.2.1)
    typeVars := (ps.filter (!·.2.2)).map (·.2.1)
    ctors := ctors.map (·.name)
    fieldNames := ctors.map fun c => c.fields.map (·.1)
    external := stx.getKind == ``itemExternType }

/-- The parameters of a function: lifetimes, and type parameters (`bcTyVar`
    nodes, with their bounds). -/
def fnParams (stx : Syntax) : Array Syntax × Array Syntax := Id.run do
  let gen := if stx.getKind == ``itemExternFn then stx[3] else stx[2]
  let mut lfts := #[]
  let mut tys := #[]
  if gen.getNumArgs != 0 then
    for p in gen[1].getSepArgs do
      let x := p[0]
      if x.getKind == ``lftP then lfts := lfts.push x
      else tys := tys.push x
  return (lfts, tys)

def funInfoOf (stx : Syntax) : FunInfo :=
  let (lfts, tys) := fnParams stx
  { name := identStr (itemName stx)
    lifetimes := lfts.map lftStr
    typeVars := tys.map (identStr ·[0]) }

def externalsFieldName (decl : String) (field : String) : Name :=
  Name.mkSimple s!"{decl}.{field}"

/-- Translate a type declaration. -/
def trTypeItem (stx : Syntax) (ext : Option (Name × Term)) : TrM Term := do
  let ti := typeInfoOf stx
  let ps := tyParams (if stx.getKind == ``itemExternType then stx[3] else stx[2])
  checkNodup "parameter" (ps.map (·.1)) (ps.map (·.2.1))
  for (p, a, isLft) in ps do
    if !isLft && reservedTypeNames.contains a then
      throwErrorAt p "'{a}' is a reserved type name"
  if reservedTypeNames.contains ti.name then
    throwErrorAt (itemName stx) "'{ti.name}' is a reserved type name"
  let has ← trHas (hasOf stx)
  withReader (fun s => { s with tyVars := ti.typeVars.toList,
                                freeLfts := some ti.lifetimes.toList }) do
    let lfts ← (ps.filter (·.2.2)).mapM fun (p, a, _) => do
      `(LftBinder.mk (Lifetime.mk $(quote a)) $(← trVariance p[0]))
    let tvs ← (ps.filter (!·.2.2)).mapM fun (p, a, _) => do
      `(TyVarBinder.mk $(quote a) $(← trVariance p[0]))
    let ctors ← if let some (S, e) := ext then
        pure ⟨Syntax.mkApp (mkIdent (S ++ externalsFieldName ti.name "constructors")) #[e]⟩
      else
        let cs := itemCtors stx
        checkNodup "constructor" (cs.map fun _ => stx) (cs.filterMap (·.name))
        mkList (← cs.mapM fun c => do
          -- the existential lifetimes are free lifetimes of the fields of their
          -- constructor only, distinct from each other and from the parameters
          let ex := c.exists_.map lftStr
          checkNodup "existential lifetime" c.exists_ ex
          for (l, a) in c.exists_.zip ex do
            if ti.lifetimes.contains a then
              throwErrorAt l "the existential lifetime '{a} is a lifetime parameter of '{ti.name}'"
          withReader (fun s => { s with freeLfts := some (ti.lifetimes ++ ex).toList }) do
            let fs' ← c.fields.mapM fun (fn, τ) => do `(Field.mk $(quote fn) $(← trTy τ))
            let exs ← ex.mapM fun a => `(Lifetime.mk $(quote a))
            `(Constructor.mk $(quote c.name) $(← mkList exs) $(← mkList fs')))
    let tvNames := ti.typeVars
    let move ← match has.move with
      | some sel => `(some $(← selClause tvNames sel))
      | none => `(none)
    let copy ← match has.copy with
      | some sel => `(some $(← selClause tvNames sel))
      | none => `(none)
    -- `Move` and `Copy` are clauses of the type (`has Move if …`, `has Copy if …`)
    let bounds ← checkBounds tvNames #["Forget", "Call"] "a type parameter"
      (itemBounds ((ps.filter (!·.2.2)).map (·.1[1])) (whereOf stx))
    let forget ← boundClause tvNames bounds "Forget"
    let call ← boundClause tvNames bounds "Call"
    let cs ← ((whereOf stx).filter (·.getKind == ``bcLftConstraint)).mapM trLftConstraint
    `({ name := $(quote ti.name)
        lifetimes := $(← mkList lfts)
        typeVars := $(← mkList tvs)
        constructors := $ctors
        lifetimeConstraints := $(← mkList cs)
        forget := $forget
        call := $call
        move := $move
        copy := $copy : TypeDecl })

/-- Translate a function declaration. -/
def trFunItem (stx : Syntax) (ext : Option (Name × Term)) : TrM Term := do
  let fi := funInfoOf stx
  let (lfts, tys) := fnParams stx
  checkNodup "lifetime parameter" lfts fi.lifetimes
  checkNodup "type parameter" (tys.map (·[0])) fi.typeVars
  for p in tys do
    if reservedTypeNames.contains (identStr p[0]) then
      throwErrorAt p[0] "'{identStr p[0]}' is a reserved type name"
  let ext' := stx.getKind == ``itemExternFn
  let off := if ext' then 1 else 0
  let inputsStx := stx[4 + off].getSepArgs
  let outStx := stx[6 + off]
  let wheres := whereOf stx
  -- the clauses, from the bounds of the parameters and of the `where` clauses
  let bounds ← checkBounds fi.typeVars #["Move", "Copy", "Forget"] "a function type parameter"
    (itemBounds tys wheres)
  let lftTerms ← fi.lifetimes.mapM fun a => `(Lifetime.mk $(quote a))
  withReader (fun s => { s with tyVars := fi.typeVars.toList }) do
    let sig ← withReader (fun s => { s with freeLfts := some fi.lifetimes.toList }) do
      let ins ← inputsStx.mapM fun i => do `(($(quote (identStr i[0])), $(← trTy i[2])))
      checkNodup "input" (inputsStx.map (·[0])) (inputsStx.map (identStr ·[0]))
      let out ← if outStx.getNumArgs == 0 then `(Ty.tuple []) else trTy outStx[1]
      let cs ← (wheres.filter (·.getKind == ``bcLftConstraint)).mapM trLftConstraint
      pure (ins, out, cs)
    let (ins, out, cs) := sig
    let (locals, body) ← if let some (S, e) := ext then
        pure (⟨Syntax.mkApp (mkIdent (S ++ externalsFieldName fi.name "locals")) #[e]⟩,
              ⟨Syntax.mkApp (mkIdent (S ++ externalsFieldName fi.name "body")) #[e]⟩)
      else
        let localStxs := stx[9].getArgs
        let ls ← localStxs.mapM fun l => do `(($(quote (identStr l[1])), $(← trTy l[3])))
        -- the places of the body name inputs and locals, pairwise distinct
        let varStxs := inputsStx.map (·[0]) ++ localStxs.map (·[1])
        let vars := varStxs.map identStr
        checkNodup "variable" varStxs vars
        let body ← withReader (fun s => { s with vars := some vars.toList }) do
          trStmts stx[10].getArgs
        pure (← mkList ls, body)
    let move ← boundClause fi.typeVars bounds "Move"
    let copy ← boundClause fi.typeVars bounds "Copy"
    let forget ← boundClause fi.typeVars bounds "Forget"
    `({ name := $(quote fi.name)
        lifetimes := $(← mkList lftTerms)
        typeVars := $(quote fi.typeVars.toList)
        inputs := $(← mkList ins)
        output := $out
        locals := $locals
        body := $body
        lifetimeConstraints := $(← mkList cs)
        move := $move
        copy := $copy
        forget := $forget : FunDecl })

/-! ### The `crate` command -/

@[command_elab crateCmd]
def elabCrate : CommandElab := fun stx => do
  let X := stx[1].getId
  let items := stx[3].getArgs
  -- first pass: the resolution table (references are by name, so the items may
  -- be mutually recursive)
  let mut table : Table := {}
  for it in items do
    if isTypeItem it then table := { table with types := table.types.push (typeInfoOf it) }
    else table := { table with funs := table.funs.push (funInfoOf it) }
  let tyNames := table.types.map (·.name)
  let fnNames := table.funs.map (·.name)
  let tyItems := items.filter isTypeItem
  let fnItems := items.filter (!isTypeItem ·)
  let scope : Scope := { table }
  liftTermElabM do
    (do checkNodup "type" (tyItems.map itemName) tyNames
        checkNodup "function" (fnItems.map itemName) fnNames
        -- `S(op)` must not be both a call and a constructor
        for it in fnItems do
          if tyNames.contains (identStr (itemName it)) then
            throwErrorAt (itemName it) "'{identStr (itemName it)}' is also a type"
        : TrM Unit).run scope
  -- the external declarations
  let hasExt := items.any fun it =>
    it.getKind == ``itemExternFn || it.getKind == ``itemExternType
  let extId := mkIdent (X ++ `Externals)
  let extVar := mkIdent `ext
  if hasExt then
    let mut fields : Array (TSyntax ``Lean.Parser.Command.structSimpleBinder) := #[]
    for it in items do
      if it.getKind == ``itemExternFn then
        let f := identStr (itemName it)
        fields := fields.push (← `(Lean.Parser.Command.structSimpleBinder|
          $(mkIdent (externalsFieldName f "locals")):ident : List (String × BorrowCheck.BC.Ty)))
        fields := fields.push (← `(Lean.Parser.Command.structSimpleBinder|
          $(mkIdent (externalsFieldName f "body")):ident : BorrowCheck.BC.Block))
      else if it.getKind == ``itemExternType then
        let T := identStr (itemName it)
        fields := fields.push (← `(Lean.Parser.Command.structSimpleBinder|
          $(mkIdent (externalsFieldName T "constructors")):ident :
            List BorrowCheck.BC.Constructor))
    elabCommand (← `(command|
      /-- The unknown parts of the external declarations of the crate. -/
      structure $extId where
        $[$fields]*))
  let binders ← if hasExt then `(Lean.Parser.Term.bracketedBinderF| ($extVar : $extId))
    else `(Lean.Parser.Term.bracketedBinderF| (_u : Unit))
  let mut tyRefs : Array Term := #[]
  let mut fnRefs : Array Term := #[]
  for it in items do
    let isExt := it.getKind == ``itemExternFn || it.getKind == ``itemExternType
    let e : Option (Name × Term) := if isExt then some (X ++ `Externals, extVar) else none
    let n := identStr (itemName it)
    if isTypeItem it then
      let body ← liftTermElabM ((trTypeItem it e).run scope)
      let id := mkIdent (X ++ `Ty ++ Name.mkSimple n)
      if isExt then
        elabCommand (← `(command| @[reducible] def $id $binders:bracketedBinder : BorrowCheck.BC.TypeDecl := $body))
        tyRefs := tyRefs.push (← `($id $extVar))
      else
        elabCommand (← `(command| @[reducible] def $id : BorrowCheck.BC.TypeDecl := $body))
        tyRefs := tyRefs.push id
    else
      let body ← liftTermElabM ((trFunItem it e).run scope)
      let id := mkIdent (X ++ `Fn ++ Name.mkSimple n)
      if isExt then
        elabCommand (← `(command| @[reducible] def $id $binders:bracketedBinder : BorrowCheck.BC.FunDecl := $body))
        fnRefs := fnRefs.push (← `($id $extVar))
      else
        elabCommand (← `(command| @[reducible] def $id : BorrowCheck.BC.FunDecl := $body))
        fnRefs := fnRefs.push id
  let declsId := mkIdent (X ++ `decls)
  if hasExt then
    elabCommand (← `(command|
      @[reducible] def $declsId $binders:bracketedBinder : BorrowCheck.BC.DeclCtx :=
        ⟨[$tyRefs,*], [$fnRefs,*]⟩))
    -- the hypotheses on the external declarations
    let mut wfs : Array Term := #[]
    let mut bcs : Array Term := #[]
    for it in items do
      let n := Name.mkSimple (identStr (itemName it))
      if it.getKind == ``itemExternType then
        let id := mkIdent (X ++ `Ty ++ n)
        wfs := wfs.push (← `(BorrowCheck.BC.TypeDecl.WellFormed ($declsId $extVar) ($id $extVar)))
      else if it.getKind == ``itemExternFn then
        let id := mkIdent (X ++ `Fn ++ n)
        wfs := wfs.push (← `(BorrowCheck.BC.FunDecl.WellFormed ($declsId $extVar) ($id $extVar)))
        bcs := bcs.push (← `(∀ hwf : BorrowCheck.BC.FunDecl.WellFormed ($declsId $extVar) ($id $extVar),
          BorrowCheck.BC.FunDecl.BorrowChecks ($declsId $extVar) ($id $extVar) hwf))
    let conj (ps : Array Term) : CommandElabM Term := do
      match ps.back? with
      | none => `(True)
      | some last => ps.pop.foldrM (fun p acc => `($p ∧ $acc)) last
    let wfId := mkIdent (X ++ `Externals ++ `WellFormed)
    let bcId := mkIdent (X ++ `Externals ++ `BorrowChecks)
    elabCommand (← `(command|
      /-- Every external declaration is well formed. -/
      @[reducible] def $wfId $binders:bracketedBinder : Prop := $(← conj wfs)))
    elabCommand (← `(command|
      /-- Every external function borrow-checks. -/
      @[reducible] def $bcId $binders:bracketedBinder : Prop := $(← conj bcs)))
  else
    elabCommand (← `(command|
      @[reducible] def $declsId : BorrowCheck.BC.DeclCtx := ⟨[$tyRefs,*], [$fnRefs,*]⟩))

end BorrowCheck.BC.Syntax
