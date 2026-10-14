/-
  BorrowCheck.BC.Statement — Statements and blocks

  See `doc/BC/01-grammar.typ` (§ Statements, § Blocks) for the canonical grammar.
-/
module

public import BorrowCheck.BC.Rvalue
public import BorrowCheck.BC.PartialMap
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- Statements.

    A block is a *list* of statements, so `Block` would have to be defined
    mutually with `Statement`. Instead the recursive occurrences below are spelled
    `List Statement` — a nested inductive — and `Block` is introduced as an
    abbreviation for `List Statement` immediately afterwards. -/
inductive Statement where
  /-- `p := rv` -/
  | assign : Place → Rvalue → Statement
  /-- `abort`: stop the execution of the program. -/
  | abort : Statement
  /-- `free p`: free a box. -/
  | free : Place → Statement
  /-- `p := f⟨α⃗, τ⃗⟩(op⃗)`: a call to the function `f`. As for `Operand.cons`, the
      lifetime arguments are *concrete*: a call never passes an empty lifetime. -/
  | call : Place → String → List Lifetime → List Value → List Operand → Statement
  /-- `p := op⟨α?⃗⟩(op⃗)`: a call through the function pointer given by `op`,
      instantiating the lifetimes bound by its type with `α?⃗`. -/
  | callPtr : Place → Operand → List (Option Lifetime) → List Operand → Statement
  /-- `return` -/
  | «return» : Statement
  /-- `break n`: break out of the `n`-th enclosing loop. -/
  | «break» : Nat → Statement
  /-- `continue n`: continue the `n`-th enclosing loop. -/
  | «continue» : Nat → Statement
  /-- `nop` -/
  | nop : Statement
  /-- `switch p { |lit⃗ → b⃗ (| _ → b)? }`: an integer switch, which also covers
      if-then-else. The branches are a finite partial map from literal values
      to the blocks to run, so no two branches share a literal. -/
  | switch : Place → PartialMap Literal.Val (List Statement) →
      Option (List Statement) → Statement
  /-- `match p { |T.C_n⃗ → b⃗ }`: a case analysis on a data type. A branch selects
      a constructor by its *index*; the branches are a finite partial map from
      constructor indices to blocks, so no two branches share an index. Unlike a
      `switch`, a `match` has **no** fallback branch: it must cover every
      constructor of the type it analyses, which `Eval-Match-Adt` enforces. -/
  | «match» : Place → PartialMap Nat (List Statement) → Statement
  /-- `loop { b }` -/
  | loop : List Statement → Statement
  deriving Inhabited

/-- A block: a list of statements. -/
abbrev Block := List Statement

/-! ### DocGen annotations -/
attribute [typst "eassign" [false, true] false] Statement.assign
attribute [typst "eabort"] Statement.abort
attribute [typst "efree" [false] false] Statement.free
attribute [typst "ecall" [false, true, true, true, true] false] Statement.call
attribute [typst "ecallptr" [false, false, true, true] false] Statement.callPtr
attribute [typst "ereturn"] Statement.return
attribute [typst "ebreak" [true] false] Statement.break
attribute [typst "econtinue" [true] false] Statement.continue
attribute [typst "enop"] Statement.nop
attribute [typst "eswitch" [false, true, true] false] Statement.switch
attribute [typst "ematch" [false, true] false] Statement.match
attribute [typst "eloop" [true] false] Statement.loop

end BorrowCheck.BC

end
