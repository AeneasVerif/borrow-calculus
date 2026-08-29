module

public import BorrowCheck.BC.TypeVariable

@[expose] public section

namespace BorrowCheck.LLBCA

structure TyVarCtx where
  types : String → Option BC.Value
  constraints : Set BC.TyVarConstraint

@[typst "tyvarempty"]
def TyVarCtx.empty : TyVarCtx := ⟨fun _ => none, ∅⟩

@[typst "tyvarcontains" [true, true]]
def TyVarCtx.Contains (Δ : TyVarCtx) (name : String) : Prop :=
  ∃ τ, Δ.types name = some τ

@[typst "tyvartobc" [true] false]
def TyVarCtx.toBC (Δ : TyVarCtx) : BC.TyVarCtx :=
  { names := { name | Δ.Contains name }
    constraints := Δ.constraints }

@[typst "jtycopy" [true, true]]
abbrev TyVarCopy (Δ : TyVarCtx) (name : String) : Prop :=
  BC.TyVarCopy Δ.toBC name

@[typst "jtymove" [true, true]]
abbrev TyVarMove (Δ : TyVarCtx) (name : String) : Prop :=
  BC.TyVarMove Δ.toBC name

@[typst "jtyforget" [true, true, true]]
abbrev TyVarForget (Δ : TyVarCtx) (name : String) (inside : Bool) : Prop :=
  BC.TyVarForget Δ.toBC name inside

end BorrowCheck.LLBCA

end
