import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic

/-! Test driver for T4: Reorg-Subtype re-typing the current type of a `&mut` variable from a constructor `T::#n(..)` to
    the enum `T` (no parameters), by `Subtype-MutableBorrow` (current covariant), in BC and in the fragment. -/

namespace BorrowCheck.BL.Corpus.Ledger.T4

open Lean Elab Tactic BorrowCheck.BC

def widenTy : Ty → Ty
  | .mutBorrow α τ_p (.cons T _ _ _) => .mutBorrow α τ_p (.adt T [] [])
  | τ => τ

def widenCur (x : String) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun (y, τ) => if y == x then (y, widenTy τ) else (y, τ)⟩

elab "bct_widen " x:ident : tactic =>
  BorrowCheck.BC.Tactics.subtypeTo (widenCur (x.getId.toString (escape := false)))

elab "bcft_widen " x:ident : tactic =>
  BorrowCheck.BC.Tactics.Frag.subtypeTo (widenCur (x.getId.toString (escape := false)))

end BorrowCheck.BL.Corpus.Ledger.T4
