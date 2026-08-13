/-
  BorrowCheck.BC.Proofs.WellFormed — Well-formedness of BC values

  See `doc/BC/15-well-formed.typ` for the canonical definition.
-/
import BorrowCheck.BC.Subtyping
import BorrowCheck.BC.Env
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

/-- `well_formed(𝒟, τ)`: the promised and current types of every mutable borrow
    are compatible, and every ADT type (folded or unfolded) refers to a declared
    type with the arity declared for it. The predicate recursively checks both
    sides of mutable borrows and all other type payloads; bottom annotations are
    ignored. -/
@[typst "pwellformed" [true, true] false]
def Value.WellFormed (D : DeclCtx) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.WellFormed D
  | .mutBorrow _ τ_p τ_c =>
      Compat D τ_p τ_c ∧ τ_p.WellFormed D ∧ τ_c.WellFormed D
  | .shrBorrow _ τ => τ.WellFormed D
  | .mutLoan _ τ => τ.WellFormed D
  | .shrLoan _ τ => τ.WellFormed D
  | .box τ => τ.WellFormed D
  | .adt T αs τs =>
      (∃ T_d, D.lookup T = some T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      ∀ τ ∈ τs, τ.WellFormed D
  | .cons T _ αs τs υs =>
      (∃ T_d, D.lookup T = some T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      (∀ τ ∈ τs, τ.WellFormed D) ∧ (∀ υ ∈ υs, υ.WellFormed D)
  | .bot _ => True

abbrev Values.WellFormed (D : DeclCtx) (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.WellFormed D

/-- Well-formedness lifted pointwise to environments. -/
def Env.WellFormed (D : DeclCtx) (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.WellFormed D)

theorem Values.WellFormed.get {D : DeclCtx} {τs : List Value}
    (h : Values.WellFormed D τs) (i : Nat) (hi : i < τs.length) :
    τs[i].WellFormed D :=
  h τs[i] (List.getElem_mem hi)

end BorrowCheck.BC
