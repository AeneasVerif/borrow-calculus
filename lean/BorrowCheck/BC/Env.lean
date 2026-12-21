/-
  BorrowCheck.BC.Env — Environments

  See `doc/BC/02-environments.typ`.
-/
module

public import BorrowCheck.BC.Ty
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- A BC environment: a list of (variable name, type) pairs. BC bindings are always named;
    there are no anonymous bindings in the Borrow Calculus.

    As in the reference, a binding is addressed by its *position*: `pos(Ω, x)`
    (`Env.pos`) resolves a variable to the index of its binding, and `Ω[i]`
    (`Env.lookup`) / `Ω[i ← τ]` (`Env.update`) act at that index. -/
structure Env where
  bindings : List (String × Ty)
  deriving Inhabited

/-- `symbolic_ids(Ω)`: the symbolic ids occurring in the types of `Ω`. -/
@[typst "symbof" [true] false]
def Env.symbolicIds (Ω : Env) : Finset SymbolicId :=
  Ω.bindings.foldl (fun acc (_, τ) => acc ∪ τ.symbolicIds) ∅

/-- `lifetimes(Ω)`: the free lifetimes occurring in the types of `Ω`, ignoring
    layout annotations (`doc/BC/04-lifetimes.typ`, § Bound lifetimes). -/
@[typst "plfts" [true] false]
def Env.lifetimes (Ω : Env) : Finset Lifetime :=
  Ω.bindings.foldl (fun acc (_, τ) => acc ∪ τ.lifetimes) ∅

/-- Rename the symbolic ids of the types of `Ω`. -/
@[typst "tsubst" [true, true] false]
def Env.substSymbolicIds (σ : SymbolicId → SymbolicId) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun (x, τ) => (x, τ.substSymbolicIds σ)⟩

@[typst "elookup" [true, true] false]
def Env.lookup (Ω : Env) (i : Nat) : Option Ty :=
  (Ω.bindings[i]?).map Prod.snd

def Env.lookupVar (Ω : Env) (x : String) : Option Ty :=
  (Ω.bindings.find? (fun (y, _) => x = y)).map Prod.snd

@[typst "efindpos" [true, true] false]
def Env.pos (Ω : Env) (x : String) : Option Nat :=
  Ω.bindings.findIdx? (fun (y, _) => y == x)

@[typst "eupdate" [true, true, true] false]
def Env.update (Ω : Env) (i : Nat) (τ : Ty) : Env :=
  match Ω.bindings[i]? with
  | some (x, _) => { bindings := Ω.bindings.set i (x, τ) }
  | none => Ω

end BorrowCheck.BC

end
