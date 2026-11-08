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

    Where the reference writes `Ω[x]` and `Ω[x := τ]`, addressing a binding by
    *name*, this mechanization addresses it by *position*: `Env.findVarPos`
    resolves a variable to the index of its binding, and `Env.lookup` /
    `Env.update` act at that index. -/
structure Env where
  bindings : List (String × Value)
  deriving Inhabited

/-- `symbolic_ids(Ω)`: the symbolic ids occurring in the types of `Ω`. -/
@[typst "symbof" [true] false]
def Env.symbols (Ω : Env) : Finset SymbolId :=
  Ω.bindings.foldl (fun acc (_, τ) => acc ∪ τ.symbols) ∅

/-- Rename the symbolic ids of the types of `Ω`. -/
@[typst "tsubst" [true, true] false]
def Env.substSymbols (σ : SymbolId → SymbolId) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun (x, τ) => (x, τ.substSymbols σ)⟩

@[typst "elookup" [true, true] false]
def Env.lookup (Ω : Env) (i : Nat) : Option Value :=
  (Ω.bindings[i]?).map Prod.snd

def Env.lookupVar (Ω : Env) (x : String) : Option Value :=
  (Ω.bindings.find? (fun (y, _) => x = y)).map Prod.snd

@[typst "efindpos" [true, true] false]
def Env.findVarPos (Ω : Env) (x : String) : Option Nat :=
  Ω.bindings.findIdx? (fun (y, _) => y == x)

@[typst "eupdate" [true, true, true] false]
def Env.update (Ω : Env) (i : Nat) (τ : Value) : Env :=
  match Ω.bindings[i]? with
  | some (x, _) => { bindings := Ω.bindings.set i (x, τ) }
  | none => Ω

end BorrowCheck.BC

end
