module

public import BorrowCheck.BL.Spec.InterpSubst
public import BorrowCheck.BL.Spec.FnCode
public import BorrowCheck.BL.Spec.LdWalkOrder

@[expose] public section

/-! The type side of `Rv-SharedBorrow-Fresh` at any BC place (`lodger-r12.md` §7.2, the column "carve layer" read on
    the type): BC's place derivation at `noDerefShr` and its write of `shrLoan α τ` give the interpretation of the
    written type as the type-side projection `TyC` of a walk (`WalkO`) at the new lender's atom. -/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

open BorrowCheck.BC (Shape)
open BorrowCheck.BC FromBC

section Place

variable [Adts] {W : Type*} {A : Type} [Worlds W A] {ι : Interp A}

open Worlds (dead)

theorem toFree_bind_free' (a : Option Lifetime) :
    LftVar.toFree? (a >>= fun x => pure (LftVar.free x)) = a := by
  cases a <;> rfl

end Place

end BorrowCheck.BL
