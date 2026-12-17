module

public import BorrowCheck.BL.Spec.PlainCode

@[expose] public section

/-! T4 part A: the counterexamples CE-0, CE-1, CE-2 of `theory/lender-law-on-paper.md` §3 and the positive instances
    (insolvent single key, solvent key, honest neighbour), decided by the kernel on `Down` over three or four atoms. -/

namespace BorrowCheck.BL.LenderLawTests

open Worlds (dead)

structure PO (n : Nat) where
  r : Fin n → Fin n → Bool
  refl : ∀ x, r x x = true
  trans : ∀ x y z, r x y = true → r y z = true → r x z = true

def PO.At {n : Nat} (_ : PO n) : Type := Fin n

section
variable {n : Nat} (p : PO n)

instance : Fintype p.At := inferInstanceAs (Fintype (Fin n))
instance : DecidableEq p.At := inferInstanceAs (DecidableEq (Fin n))
instance : Preorder p.At where
  le x y := p.r x y = true
  le_refl := p.refl
  le_trans := p.trans
instance : DecidableRel (α := p.At) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (p.r x y = true))

end

abbrev at_ {n : Nat} {p : PO n} (i : Fin n) : p.At := i

section Codes
variable {X : Type}

abbrev S (X : Type) := Share X Unit Unit
abbrev L0 : Layout Unit := .base ()
abbrev N : S X := .variant () [(0, []), (1, [])]
abbrev K1 : S X := .variant () [(1, [])]
abbrev J : S X := .variant () [(0, [])]
abbrev key (e : X) (C P : S X) (L : Layout Unit := L0) : S X := .life (.edit C P) e (.none L)
abbrev ln (a : X) (σ : S X) : S X := .life .none a σ

end Codes

/-! ## CE-2 (§3.2): atoms `a = 0`, `e = 1`, `g = 2`, `e ≤ g` only. -/

/-! ## CE-1 (§3.1): atoms `a = 0 ≤ f = 1 ≤ g = 2`. -/

/-! ## CE-0 (§3.3): atoms `a = 0`, `z = 1` unrelated. -/

/-! ## A4: the insolvent single key `key e K1 J` against `key e N J`, under a lender `a`. -/
namespace Insolvent

/-! The witness's atom on the other side: `e = 1 ≤ t = 2` (ending `t` ends `e`). -/

end Insolvent

/-! ## A5: the solvent key `key e K1 N` against `key e N N`; then in a tuple beside `key g N J` / `key g N N`. -/

/-! ## A6: the honest neighbour `tuple [&e K1⇢J, &g N⇢J]` against `tuple [&e N⇢J, &g N⇢J]`, narrowed at field 0. -/

end BorrowCheck.BL.LenderLawTests
