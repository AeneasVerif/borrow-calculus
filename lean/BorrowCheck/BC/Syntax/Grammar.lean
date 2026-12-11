/-
  BorrowCheck.BC.Syntax.Grammar — Rust-like concrete syntax for BC crates

  The grammar only: the translation to BC declarations is in
  `BorrowCheck.BC.Syntax.Elab`. See `Elab.lean` for the mapping table.

  Lexical notes.
  - Lifetimes `'a` are read character by character (`lftP`): Lean's tokenizer
    would read `'a` as the start of a character literal.
  - The angle brackets of generic parameters and arguments are read character by
    character too (`ltP`, `gtP`), so that `List<Box<T>>` (`>>`), `E<-T>` (`<-`)
    and `E<=T>` (`<=`) do not hit Lean's multi-character tokens.
  - Every identifier-like keyword is non-reserving (`&"move"`, …) and every
    category uses `behavior := both`, so that importing this file does not turn
    `move`, `copy`, `free`, … into Lean keywords (`Operand.move` keeps working).
  - Opening `BorrowCheck.BC` activates the display notations of
    `RvalueFormat.lean`, whose tokens `u32`, `i32`, `&mut` and `Box::new` are
    accepted here too (`bcName`, `rvMutBorrow`, `rvBoxNew`).
-/
import Lean

namespace BorrowCheck.BC.Syntax

open Lean Parser

/-- `'a`: a lifetime. -/
def lftP : Parser := node `BorrowCheck.BC.Syntax.lftP (rawCh '\'' >> ident)

/-- An opening angle bracket, read as a single character. -/
def ltP : Parser := rawCh '<' (trailingWs := true)

/-- A closing angle bracket, read as a single character. -/
def gtP : Parser := rawCh '>' (trailingWs := true)

/-- The dot of a field projection, read as a single character: importing the BC
    formatting files makes `.0` and `.1` tokens. -/
def dotP : Parser := rawCh '.'

/-- A field index of a place projection (`x.0`), read as a sequence of digits
    (Lean's `fieldIdx` rejects `0`, and the number parser would read `0.1` as a
    decimal). -/
def projIdxFn : ParserFn := fun c s =>
  let initStackSz := s.stackSize
  let iniPos := s.pos
  let curr := c.get iniPos
  if curr.isDigit then
    let s := takeWhileFn (fun c => c.isDigit) c s
    mkNodeToken fieldIdxKind iniPos true c s
  else
    s.mkErrorAt "field index" iniPos initStackSz

def projIdx : Parser :=
  withAntiquot (mkAntiquot "fieldIdx" `fieldIdx) {
    fn := projIdxFn
    info := mkAtomicInfo "fieldIdx"
  }

open PrettyPrinter in
@[combinator_formatter projIdx]
def projIdx.formatter : Formatter := Formatter.visitAtom fieldIdxKind

open PrettyPrinter in
@[combinator_parenthesizer projIdx]
def projIdx.parenthesizer : Parenthesizer := Parenthesizer.visitToken

end BorrowCheck.BC.Syntax

namespace BorrowCheck.BC.Syntax
open Lean Parser

declare_syntax_cat bc_ty (behavior := both)
declare_syntax_cat bc_lit (behavior := both)
declare_syntax_cat bc_place (behavior := both)
declare_syntax_cat bc_op (behavior := both)
declare_syntax_cat bc_rv (behavior := both)
declare_syntax_cat bc_stmt (behavior := both)
declare_syntax_cat bc_item (behavior := both)

/-- An identifier, or one of the display tokens `u32`, `i32`. -/
syntax bcName := ident <|> &"u32" <|> &"i32"

/-! ### Generic arguments and lifetime constraints -/

/-- A lifetime of a type: `'a`, or the empty lifetime `∅` (which only arises
    from ending lifetimes). -/
syntax bcLft := lftP <|> "∅"
/-- A generic argument: a lifetime or a type. -/
syntax bcGenericArg := bcLft <|> bc_ty
/-- `::<'a, T>`: explicit generic arguments (turbofish). -/
syntax bcTurbofish := atomic("::" ltP) bcGenericArg,* gtP
/-- `'b <= 'a`: `'b` is shorter than `'a` (`'a` outlives `'b`). -/
syntax bcLftConstraint := lftP " <= " lftP

/-! ### Types -/

syntax (name := tyIdent) bcName : bc_ty
syntax (name := tyApp) ident noWs ltP bcGenericArg,* gtP : bc_ty
syntax (name := tyMutRef) "&" bcLft &"mut" bc_ty : bc_ty
syntax (name := tyShrRef) "&" bcLft bc_ty : bc_ty
/-! BC types that are not Rust types: a mutable borrow whose promised and current
    types differ, loans, and the bottom of a moved-out value. -/
syntax (name := tyMutBorrow) "&" bcLft &"mut" "(" bc_ty " | " bc_ty ")" : bc_ty
syntax (name := tyMutLoan) &"mut_loan" bcLft bc_ty : bc_ty
syntax (name := tyShrLoan) &"shared_loan" bcLft bc_ty : bc_ty
syntax (name := tyBot) "⊥" "(" bc_ty ")" : bc_ty
syntax (name := tyTuple) "(" bc_ty,* ")" : bc_ty
/-- A one-element tuple `(τ,)`. -/
syntax (name := tyTuple1) "(" bc_ty "," ")" : bc_ty
syntax (name := tyFnPtr)
  (&"for" ltP lftP,* gtP)? &"fn" "(" bc_ty,* ")" (" -> " bc_ty)? : bc_ty
/-- A function-pointer type with lifetime constraints is parenthesized, so that a
    `where` clause is never mistaken for the clause of the enclosing item:
    `(for<'x> fn(&'x u32) -> u32 where 'x <= 'a)`. -/
syntax (name := tyFnPtrWhere)
  "(" (&"for" ltP lftP,* gtP)? &"fn" "(" bc_ty,* ")" (" -> " bc_ty)?
    &"where" bcLftConstraint,+ ")" : bc_ty

/-! ### Literals -/

syntax (name := litTrue) &"true" : bc_lit
syntax (name := litFalse) &"false" : bc_lit
/-- `3u32`: an integer literal with its type as suffix. -/
syntax (name := litInt) num noWs bcName : bc_lit
/-- `(-3i32)`: a negative integer literal. -/
syntax (name := litNegInt) "(" "-" noWs num noWs bcName ")" : bc_lit

/-! ### Places -/

syntax:max (name := placeVar) ident : bc_place
/-- `@out`: the output variable of the function. -/
syntax:max (name := placeOut) "@" noWs &"out" : bc_place
syntax (name := placeDeref) "*" bc_place:lead : bc_place
syntax:max (name := placeField) bc_place:max noWs dotP projIdx : bc_place
syntax:max (name := placeParen) "(" bc_place ")" : bc_place
/-- `(p as T::C).k`, `(p as S).k`: the field `k` of a constructor. -/
syntax:max (name := placeConsField) "(" bc_place &" as " ident
  (atomic("::" ident))? ")" noWs dotP projIdx : bc_place

/-! ### Operands -/

syntax (name := opMove) &"move" bc_place : bc_op
syntax (name := opCopy) &"copy" bc_place : bc_op
syntax (name := opLit) bc_lit : bc_op
syntax (name := opTuple) "(" bc_op,* ")" : bc_op
syntax (name := opTuple1) "(" bc_op "," ")" : bc_op
/-- A name path `T::<τ>::C(op⃗)`, `S::<τ>(op⃗)`, `f::<'a, τ>(op⃗)`, …: a
    constructor application, a call or a function pointer, depending on what
    the head names (`Elab.lean`). -/
syntax (name := opNamePath) ident (bcTurbofish)? (atomic("::" ident))? ("(" bc_op,* ")")? : bc_op

/-! ### Rvalues -/

syntax (name := rvOp) bc_op : bc_rv
syntax (name := rvMutBorrow) ("&mut" <|> ("&" &"mut")) bc_place : bc_rv
syntax (name := rvResBorrow) "&" &"two_phase" bc_place : bc_rv
syntax (name := rvShrBorrow) "&" bc_place : bc_rv
syntax (name := rvBinOp) bc_op
  (" + " <|> " - " <|> " * " <|> " / " <|> " % " <|> " < " <|> " <= " <|> " > " <|>
   " >= " <|> " == " <|> " != " <|> " & " <|> " | " <|> " ^ " <|> " << " <|> " >> ")
  bc_op : bc_rv
syntax (name := rvNot) "!" bc_op : bc_rv
syntax (name := rvNeg) "-" bc_op : bc_rv
syntax (name := rvCast) bc_op &"as" bcName : bc_rv
/-- `Box::new(op)`: `Box::new` is a single token. -/
syntax (name := rvBoxNew) "Box::new" "(" bc_op ")" : bc_rv
/-- `for<'x> f::<'x, 'a, τ>`: a function pointer binding lifetimes. -/
syntax (name := rvFnPtrFor) &"for" ltP lftP,* gtP ident (bcTurbofish)? : bc_rv
/-- `(op)::<'a>(op⃗)`: a call through a function pointer (statement right-hand
    side only). -/
syntax (name := rvCallPtr) "(" bc_op ")" ("::" ltP lftP,* gtP)? "(" bc_op,* ")" : bc_rv

/-! ### Statements and blocks -/

syntax bcBlock := "{" bc_stmt* "}"
syntax bcSwitchArm := (bc_lit <|> "_") " => " bcBlock ","?
syntax bcMatchArm := ident "::" ident " => " bcBlock ","?

syntax (name := stmtAssign) bc_place " = " bc_rv ";" : bc_stmt
syntax (name := stmtAbort) &"abort" ";" : bc_stmt
syntax (name := stmtFree) &"free" bc_place ";" : bc_stmt
syntax (name := stmtReturn) &"return" ";" : bc_stmt
syntax (name := stmtBreak) &"break" (num)? ";" : bc_stmt
syntax (name := stmtContinue) &"continue" (num)? ";" : bc_stmt
syntax (name := stmtNop) &"nop" ";" : bc_stmt
syntax (name := stmtSwitch) &"switch" bc_place "{" bcSwitchArm* "}" : bc_stmt
syntax (name := stmtIf) &"if" bc_place bcBlock (&"else" bcBlock)? : bc_stmt
syntax (name := stmtMatch) &"match" bc_place "{" bcMatchArm* "}" : bc_stmt
syntax (name := stmtLoop) &"loop" bcBlock : bc_stmt
/-- `assert_abort!(p);`: abort unless the boolean place `p` holds. Named after
    Rust's `assert!`, which panics instead (BC has no panics). -/
syntax (name := stmtAssertAbort) &"assert_abort!" "(" bc_place ")" ";" : bc_stmt

/-! ### Declarations -/

/-- A clause bound on a type parameter. -/
syntax bcBound := &"Move" <|> &"Copy" <|> &"Forget" <|> &"Call"
/-- The bounds `A: B₀ + B₁ + …` of a type parameter. -/
syntax bcBounds := ident ":" sepBy1(bcBound, " + ")
/-- A type parameter, with its bounds. -/
syntax bcTyVar := ident (":" sepBy1(bcBound, " + "))?
/-- A variance annotation: `+` (covariant), `-` (contravariant), `=` (invariant). -/
syntax bcVariance := "+" <|> "-" <|> "="
syntax bcTyParam := bcVariance (lftP <|> bcTyVar)
syntax bcFnParam := lftP <|> bcTyVar
/-- A `where` clause: a lifetime constraint or bounds of a type parameter. -/
syntax bcWhere := bcLftConstraint <|> bcBounds
/-- A condition `A: Move` (resp. `A: Copy`) of a `has` clause. -/
syntax bcHasCond := ident ":" (&"Move" <|> &"Copy")
/-- `has Move if A: Move and B: Move` (resp. `Copy`): the type is moveable (resp.
    copyable) when `A`, `B` are; `has Move`: unconditionally (`Elab.lean`). -/
syntax bcHas := &"has" (&"Move" <|> &"Copy") (&"if" sepBy1(bcHasCond, " and ", &" and "))?
syntax bcField := (atomic(ident ":"))? bc_ty
/-- `exists 'a, 'b,`: the existential lifetimes of a constructor, before its fields
    (`Elab.lean`). -/
syntax bcExists := &"exists" (lftP ",")+
syntax bcVariant := ident (("(" (bcExists)? bc_ty,* ")") <|> ("{" (bcExists)? bcField,*,? "}"))?

syntax (name := itemEnum) &"enum" ident (ltP bcTyParam,* gtP)?
  (&"where" bcWhere,+)? (bcHas,+)? "{" bcVariant,*,? "}" : bc_item
syntax (name := itemStructTuple) &"struct" ident (ltP bcTyParam,* gtP)?
  "(" (bcExists)? bc_ty,* ")" (&"where" bcWhere,+)? (bcHas,+)? ";" : bc_item
syntax (name := itemStructNamed) &"struct" ident (ltP bcTyParam,* gtP)?
  (&"where" bcWhere,+)? (bcHas,+)? "{" (bcExists)? bcField,*,? "}" : bc_item
syntax (name := itemStructUnit) &"struct" ident (ltP bcTyParam,* gtP)?
  (&"where" bcWhere,+)? (bcHas,+)? ";" : bc_item
syntax bcLocal := &"let" ident ":" bc_ty ";"
syntax (name := itemFn) &"fn" ident (ltP bcFnParam,* gtP)?
  "(" (ident ":" bc_ty),* ")" (" -> " bc_ty)? (&"where" bcWhere,+)?
  "{" bcLocal* bc_stmt* "}" : bc_item
syntax (name := itemExternFn) &"external" &"fn" ident (ltP bcFnParam,* gtP)?
  "(" (ident ":" bc_ty),* ")" (" -> " bc_ty)? (&"where" bcWhere,+)? ";" : bc_item
syntax (name := itemExternType) &"external" &"type" ident (ltP bcTyParam,* gtP)?
  (&"where" bcWhere,+)? (bcHas,+)? ";" : bc_item

/-- `crate X begin item* end`: define the declaration context `X.decls`. -/
syntax (name := crateCmd) "crate " ident &"begin" bc_item* "end" : command

/-! ### Term-level syntax

For tests, hints and interactive use (untrusted; elaborated in `Term.lean`).
`Crate.lean` files only use `crate`. -/

syntax (name := termTy) "[bc_ty|" bc_ty "]" : term
syntax (name := termPlace) "[bc_place|" bc_place "]" : term
syntax (name := termOp) "[bc_op|" bc_op "]" : term
syntax (name := termRv) "[bc_rv|" bc_rv "]" : term
syntax (name := termStmts) "[bc_block|" bc_stmt* "]" : term

end BorrowCheck.BC.Syntax
