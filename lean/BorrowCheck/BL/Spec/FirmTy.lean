module

public import BorrowCheck.BL.Spec.Nominal

@[expose] public section

/-! Firm BC types under `Γ`: those whose share is firm while the lifetimes live in `Γ` are alive. -/

namespace BorrowCheck.BC

/-- A field of the declaration `T_d` whose share is firm at firm arguments while its lifetime parameters live. -/
def Ty.FirmField (T_d : TypeDecl) : Ty → Prop
  | .lit _ | .var _ | .fnPtr _ _ _ _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.FirmField T_d
  | .box τ => τ.FirmField T_d
  | .shrBorrow (some (.free β)) _ => ∃ i, T_d.lftIdx β = some i
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.FirmField T_d
  | .variants _ _ V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.FirmField T_d
  | .adt _ αs τs => (∀ α ∈ αs, ∃ γ i, α = some (.free γ) ∧ T_d.lftIdx γ = some i) ∧ ∀ τ ∈ τs, τ.FirmField T_d
  | _ => False

/-- Every field of every declaration of `D` is firm at firm arguments while its lifetime parameters live. -/
def DeclCtx.FirmDecls (D : DeclCtx) : Prop :=
  ∀ ⦃T : String⦄ ⦃T_d : TypeDecl⦄, D.HasTypeDecl T T_d → ∀ n, ∀ υ ∈ (T_d.ctor n).types, υ.FirmField T_d

/-- Firm types under `Γ`: no loan, no mutable or reserved reference, no type parameter, no empty place, a shared
    reference only at a lifetime live in `Γ`, a box only of a firm type. -/
inductive Ty.FirmTy (D : DeclCtx) (Γ : LftCtx) : Ty → Prop
  | lit (l : Literal.Ty) : Ty.FirmTy D Γ (.lit l)
  | symbolic (s : SymbolicId) (l : Literal.Ty) : Ty.FirmTy D Γ (.symbolic s l)
  | fnPtr (n : Nat) (C : List LftVarConstraint) (τs : List Ty) (τ : Ty) : Ty.FirmTy D Γ (.fnPtr n C τs τ)
  | tuple {τs : List Ty} : (∀ τ ∈ τs, Ty.FirmTy D Γ τ) → Ty.FirmTy D Γ (.tuple τs)
  | box {τ : Ty} : Ty.FirmTy D Γ τ → Ty.FirmTy D Γ (.box τ)
  | shrBorrow {α : Lifetime} (τ : Ty) : LftLive Γ α → Ty.FirmTy D Γ (.shrBorrow (some (.free α)) τ)
  | cons {T : String} {n : Nat} {τs υs : List Ty} : (∀ υ ∈ υs, Ty.FirmTy D Γ υ) →
      Ty.FirmTy D Γ (.cons T n τs υs)
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} :
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, Ty.FirmTy D Γ υ) → Ty.FirmTy D Γ (.variants T τs V)
  | ifThenElse {s : SymbolicId} {τ₀ τ₁ : Ty} : Ty.FirmTy D Γ τ₀ → Ty.FirmTy D Γ τ₁ → τ₀.shape = τ₁.shape →
      Ty.FirmTy D Γ (.ifThenElse s τ₀ τ₁)
  | adt {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} :
      D.HasTypeDecl T T_d → T_d.typeVars.length = τs.length → T_d.lifetimes.length ≤ αs.length →
      D.FirmDecls → (∀ α ∈ αs, ∃ β, α = some β ∧ LftLive Γ β) → (∀ τ ∈ τs, Ty.FirmTy D Γ τ) →
      Ty.FirmTy D Γ (.adt T (αs.map LftVar.ofOpt) τs)

end BorrowCheck.BC
