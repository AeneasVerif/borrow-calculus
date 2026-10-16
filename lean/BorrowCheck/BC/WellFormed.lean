/-
  BorrowCheck.BC.WellFormed — Well-formedness of BC values

  See `doc/BC/12-well-formed.typ` for the canonical definition.
-/
module

public import BorrowCheck.BC.Compatibility
public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Termination
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- `well_formed(𝒟, Δ, τ)`: every type variable mentioned by `τ` is bound by `Δ`,
    the lifetimes of `τ` are not bound (except by its function pointers), the
    promised and current types of every mutable borrow and the two branches of
    every conditional are compatible, every ADT type and every ADT constructor
    have the proper number of arguments, and every constructor application has
    fields compatible with the types declared by the type declaration. The
    binder of a function pointer is opened with arbitrary lifetimes.
    See `doc/BC/12-well-formed.typ`. -/
@[typst "pwellformed" [true, true, true] false]
def Value.WellFormed (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop
  | .lit _ => True
  | .var a => a ∈ Δ.names
  | .tuple τs => ∀ τ ∈ τs, τ.WellFormed D Δ
  | .adt T αs τs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        (∀ α ∈ αs, LftVar.Closed α) ∧
        T_d.typeVars.length = τs.length ∧
        ∀ τ ∈ τs, τ.WellFormed D Δ
  | .cons T n τs υs =>
      (∀ τ ∈ τs, τ.WellFormed D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormed D Δ)
  | .box τ => τ.WellFormed D Δ
  | .mutBorrow α τ_p τ_c =>
      LftVar.Closed α ∧ Compat D τ_p τ_c ∧ τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ
  | .shrBorrow α τ => LftVar.Closed α ∧ τ.WellFormed D Δ
  | .mutLoan α τ => LftVar.Closed α ∧ τ.WellFormed D Δ
  | .shrLoan α τ => LftVar.Closed α ∧ τ.WellFormed D Δ
  | .resBorrow α τ_p β τ_f =>
      LftVar.Closed α ∧ LftVar.Closed β ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormed D Δ ∧ τ_f.WellFormed D Δ
  | .resLoan α τ_p τ_c β τ_f =>
      LftVar.Closed α ∧ LftVar.Closed β ∧ Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ ∧ τ_f.WellFormed D Δ
  | .bot τ => τ.WellFormed D Δ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      Compat D τ₀ τ₁ ∧ τ₀.WellFormed D Δ ∧ τ₁.WellFormed D Δ
  | .fnPtr n C τs τ =>
      ∃ βs : List Lifetime, βs.length = n ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
        (∀ τ' ∈ τs, (τ'.openBody (βs.map some)).WellFormed D Δ) ∧
        (τ.openBody (βs.map some)).WellFormed D Δ
  termination_by τ => τ.size
  decreasing_by value_size_decreasing

abbrev Values.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.WellFormed D Δ

/-- Well-formedness lifted pointwise to environments. -/
def Env.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.WellFormed D Δ)

end BorrowCheck.BC

end
