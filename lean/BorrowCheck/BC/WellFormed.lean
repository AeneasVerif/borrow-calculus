/-
  BorrowCheck.BC.WellFormed — Well-formedness of BC values

  See `doc/BC/12-well-formed.typ` for the canonical definition.
-/
module

public import BorrowCheck.BC.Compatibility
public import BorrowCheck.BC.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- `well_formed_rec(𝒟, Δ, τ)`: every type variable mentioned by `τ` is bound by `Δ`,
    the promised and current types of every mutable borrow are compatible, every
    ADT type has its declared type-argument arity, folded ADTs have their declared
    lifetime-argument arity, and every constructor application selects a declared
    constructor whose fields are compatible with the field types that constructor
    declares (with empty lifetimes for layout comparison). The predicate recursively
    checks both sides of mutable borrows, the type recorded by a bottom
    annotation, and all other type payloads. -/
@[typst "pwellformedr" [true, true, true] false]
def Value.WellFormedRec (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop
  | .lit _ => True
  | .var a => a ∈ Δ.names
  | .tuple τs => ∀ τ ∈ τs, τ.WellFormedRec D Δ
  | .mutBorrow _ τ_p τ_c =>
      Compat D τ_p τ_c ∧ τ_p.WellFormedRec D Δ ∧ τ_c.WellFormedRec D Δ
  | .shrBorrow _ τ => τ.WellFormedRec D Δ
  | .mutLoan _ τ => τ.WellFormedRec D Δ
  | .shrLoan _ τ => τ.WellFormedRec D Δ
  | .resBorrow _ τ_p _ τ_f =>
      Compat D τ_p τ_f ∧ τ_p.WellFormedRec D Δ ∧ τ_f.WellFormedRec D Δ
  | .resLoan _ τ_p τ_c _ τ_f =>
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormedRec D Δ ∧ τ_c.WellFormedRec D Δ ∧ τ_f.WellFormedRec D Δ
  | .box τ => τ.WellFormedRec D Δ
  | .adt T αs τs =>
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      ∀ τ ∈ τs, τ.WellFormedRec D Δ
  | .cons T n τs υs =>
      (∀ τ ∈ τs, τ.WellFormedRec D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormedRec D Δ)
  | .bot τ => τ.WellFormedRec D Δ
  | .fnPtr _ _ τs τ => (∀ τ' ∈ τs, τ'.WellFormedRec D Δ) ∧ τ.WellFormedRec D Δ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      Compat D τ₀ τ₁ ∧ τ₀.WellFormedRec D Δ ∧ τ₁.WellFormedRec D Δ
  termination_by τ => sizeOf τ
  decreasing_by
    all_goals
      simp only [Value.tuple.sizeOf_spec, Value.mutBorrow.sizeOf_spec,
        Value.shrBorrow.sizeOf_spec, Value.mutLoan.sizeOf_spec,
        Value.resLoan.sizeOf_spec, Value.resBorrow.sizeOf_spec,
        Value.shrLoan.sizeOf_spec, Value.box.sizeOf_spec,
        Value.adt.sizeOf_spec, Value.cons.sizeOf_spec, Value.bot.sizeOf_spec,
        Value.fnPtr.sizeOf_spec, Value.ifThenElse.sizeOf_spec]
    all_goals
      first
        | omega
        | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- `well_formed(𝒟, Δ, τ)`: `τ` is closed (`doc/BC/04-lifetimes.typ`, § Bound
    lifetimes) and satisfies `well_formed_rec(𝒟, Δ, τ)`. -/
@[typst "pwellformed" [true, true, true] false]
def Value.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (τ : Value) : Prop :=
  τ.LC [] ∧ τ.WellFormedRec D Δ

abbrev Values.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.WellFormed D Δ

/-- Well-formedness lifted pointwise to environments. -/
def Env.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.WellFormed D Δ)

end BorrowCheck.BC

end
