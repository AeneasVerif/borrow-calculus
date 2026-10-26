/-
  BorrowCheck.BC.Syntax.Term — term-level BC syntax (untrusted)

  `[bc_ty| …]`, `[bc_place| …]`, `[bc_op| …]`, `[bc_rv| …]` and `[bc_block| …]`
  elaborate a fragment of the concrete syntax to a BC term, for tests, hints
  and interactive use. They reuse the translation of `Elab.lean`, resolving the
  declarations of a given crate: the crate of the goal for the hints of the
  tactics, no crate for the term syntax (only the built-in types are known). An
  identifier in type position which names neither a declared type nor a
  built-in type is a type variable; free lifetimes and the variables of places
  are unrestricted.
-/
import BorrowCheck.BC.Syntax.Elab

namespace BorrowCheck.BC.Syntax

open Lean Elab Term
open BorrowCheck.BC

/-- The identifiers in type position of a syntax tree. -/
partial def typeIdents (stx : Syntax) : List String :=
  if stx.getKind == ``tyIdent then [nameStr stx[0]]
  else stx.getArgs.toList.flatMap typeIdents

/-- Run a translation with the declarations `table` of a crate; the unknown type
    identifiers of `stx` are type variables. -/
def runTerm (stx : Syntax) (x : TrM Term) (table : Table := {}) : TermElabM Term := do
  let tyVars := (typeIdents stx).filter fun n =>
    (table.findType? n).isNone && !reservedTypeNames.contains n
  x.run { table, tyVars }

elab_rules : term
  | `([bc_ty| $t:bc_ty ]) => do elabTerm (← runTerm t (trTy t)) (some (mkConst ``Value))
  | `([bc_place| $p:bc_place ]) => do elabTerm (← runTerm p (trPlace p)) (some (mkConst ``Place))
  | `([bc_op| $o:bc_op ]) => do elabTerm (← runTerm o (trOp o)) (some (mkConst ``Operand))
  | `([bc_rv| $r:bc_rv ]) => do
    let t ← runTerm r do
      match ← trRv r with
      | .rv t => pure t
      | _ => throwErrorAt r "a call is a statement, not an rvalue"
    elabTerm t (some (mkConst ``Rvalue))
  | `([bc_block| $ss:bc_stmt* ]) => do
    let stx := mkNullNode (ss.map (·.raw))
    elabTerm (← runTerm stx (trStmts (ss.map (·.raw)))) (some (mkConst ``Block))

end BorrowCheck.BC.Syntax
