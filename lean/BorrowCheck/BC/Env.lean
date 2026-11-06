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

@[typst "symbof" [true] false]
def Env.symbols (Ω : Env) : Finset SymbolId :=
  Ω.bindings.foldl (fun acc (_, τ) => acc ∪ τ.symbols) ∅

@[typst "tsubst" [true, true] false]
def Env.substSymbols (σ : SymbolId → SymbolId) (Ω : Env) : Env :=
  ⟨Ω.bindings.map fun (x, τ) => (x, τ.substSymbols σ)⟩

@[typst "elookup" [true, true] false]
def Env.lookup (env : Env) (i : Nat) : Option Value :=
  (env.bindings[i]?).map Prod.snd

def Env.lookupVar (env : Env) (x : String) : Option Value :=
  (env.bindings.find? (fun (y, _) => x = y)).map Prod.snd

@[typst "efindpos" [true, true] false]
def Env.findVarPos (env : Env) (x : String) : Option Nat :=
  env.bindings.findIdx? (fun (y, _) => y == x)

@[typst "eupdate" [true, true, true] false]
def Env.update (env : Env) (i : Nat) (τ : Value) : Env :=
  match env.bindings[i]? with
  | some (b, _) => { bindings := env.bindings.set i (b, τ) }
  | none => env

end BorrowCheck.BC

end
