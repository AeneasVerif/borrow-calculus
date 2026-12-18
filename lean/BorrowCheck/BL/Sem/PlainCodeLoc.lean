module

public import BorrowCheck.BL.Sem.CopyI
public import BorrowCheck.BL.Sem.DnfLoc
public import BorrowCheck.BL.Spec.PlainCode
public import BorrowCheck.BL.Spec.InvertLe
public import BorrowCheck.BL.Spec.Syntax

@[expose] public noncomputable section

/-! Plain BC types and their codes. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BC

/-- A field of the declaration `T_d` whose code is plain at plain arguments while its lifetime parameters live: a
    shared reference at a lifetime parameter, a declared type at lifetime parameters. -/
def Ty.PlainField (T_d : TypeDecl) : Ty → Prop
  | .lit _ | .var _ | .fnPtr _ _ _ _ | .symbolic _ _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.PlainField T_d
  | .box τ => τ.PlainField T_d
  | .shrLoan _ τ => τ.PlainField T_d
  | .shrBorrow (some (.free β)) _ => ∃ i, T_d.lftIdx β = some i
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.PlainField T_d
  | .variants _ _ V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.PlainField T_d
  | .adt _ αs τs => (∀ α ∈ αs, ∃ γ i, α = some (.free γ) ∧ T_d.lftIdx γ = some i) ∧ ∀ τ ∈ τs, τ.PlainField T_d
  | _ => False
termination_by τ => τ.size
decreasing_by all_goals value_size_decreasing

/-- Every field of every declaration of `D` is plain at plain arguments while its lifetime parameters live. -/
def DeclCtx.PlainDecls (D : DeclCtx) : Prop :=
  ∀ ⦃T : String⦄ ⦃T_d : TypeDecl⦄, D.HasTypeDecl T T_d → ∀ n, ∀ υ ∈ (T_d.ctor n).types, υ.PlainField T_d

mutual
/-- The declared types a plain field unfolds: the names of its `adt`s outside shared references. -/
def Ty.adtNames : Ty → List String
  | .tuple τs => Ty.adtNamesL τs
  | .box τ => τ.adtNames
  | .shrLoan _ τ => τ.adtNames
  | .cons _ _ _ υs => Ty.adtNamesL υs
  | .variants _ _ V => Ty.adtNamesV V
  | .adt T _ τs => T :: Ty.adtNamesL τs
  | _ => []
def Ty.adtNamesL : List Ty → List String
  | [] => []
  | τ :: τs => τ.adtNames ++ Ty.adtNamesL τs
def Ty.adtNamesV : List (Option (List Ty)) → List String
  | [] => []
  | none :: V => Ty.adtNamesV V
  | some υs :: V => Ty.adtNamesL υs ++ Ty.adtNamesV V
end

/-- The declarations named in `S` have plain fields, which unfold only declared types named in `S`. -/
def DeclCtx.PlainOn (D : DeclCtx) (S : String → Prop) : Prop :=
  ∀ ⦃T : String⦄, S T → ∀ ⦃T_d : TypeDecl⦄, D.HasTypeDecl T T_d → ∀ n, ∀ υ ∈ (T_d.ctor n).types,
    υ.PlainField T_d ∧ ∀ x ∈ υ.adtNames, S x

/-- Plain types under `Γ`: their codes hold no loan, no borrower, no type parameter and no empty place, and a
    shared reference only at a lifetime live in `Γ`. -/
inductive Ty.PlainTy (D : DeclCtx) (Γ : LftCtx) : Ty → Prop
  | lit (l : Literal.Ty) : Ty.PlainTy D Γ (.lit l)
  | symbolic (s : SymbolicId) (l : Literal.Ty) : Ty.PlainTy D Γ (.symbolic s l)
  | fnPtr (n : Nat) (C : List LftVarConstraint) (τs : List Ty) (τ : Ty) : Ty.PlainTy D Γ (.fnPtr n C τs τ)
  | tuple {τs : List Ty} : (∀ τ ∈ τs, Ty.PlainTy D Γ τ) → Ty.PlainTy D Γ (.tuple τs)
  | box {τ : Ty} : Ty.PlainTy D Γ τ → Ty.PlainTy D Γ (.box τ)
  | shrLoan (α : Option LftVar) {τ : Ty} : Ty.PlainTy D Γ τ → Ty.PlainTy D Γ (.shrLoan α τ)
  | shrBorrow {α : Lifetime} (τ : Ty) : LftLive Γ α → Ty.PlainTy D Γ (.shrBorrow (some (.free α)) τ)
  | cons {T : String} {n : Nat} {τs υs : List Ty} : (∀ υ ∈ υs, Ty.PlainTy D Γ υ) →
      Ty.PlainTy D Γ (.cons T n τs υs)
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} :
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, Ty.PlainTy D Γ υ) →
      Ty.PlainTy D Γ (.variants T τs V)
  | ifThenElse {s : SymbolicId} {τ₀ τ₁ : Ty} : Ty.PlainTy D Γ τ₀ → Ty.PlainTy D Γ τ₁ → τ₀.shape = τ₁.shape →
      Ty.PlainTy D Γ (.ifThenElse s τ₀ τ₁)
  | adt {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} :
      D.HasTypeDecl T T_d → T_d.typeVars.length = τs.length → T_d.lifetimes.length ≤ αs.length →
      (∃ S, D.PlainOn S ∧ S T) → (∀ α ∈ αs, ∃ β, α = some β ∧ LftLive Γ β) → (∀ τ ∈ τs, Ty.PlainTy D Γ τ) →
      Ty.PlainTy D Γ (.adt T (αs.map LftVar.ofOpt) τs)

end BorrowCheck.BC

namespace BorrowCheck.BL

open BorrowCheck.BC (Shape)
open BorrowCheck.BC FromBC

section Types

variable [Adts] {D : DeclCtx}

open Sound (unfold_adt getD_lt codeAtoms_len declLfts_app declCa_slots)
open RawI (mem_declAlts)

/-- The atoms of the lifetimes live in `Γ`. -/
def liveIn (ι : Interp CAtom) (Γ : LftCtx) (a : Atom) : Prop := ∃ β, LftLive Γ β ∧ (ι.lft (some β)).atom = a

end Types

end BorrowCheck.BL
