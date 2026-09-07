/-
  BorrowCheck.BC.Proofs.WellFormed — Lemmas about well-formedness of BC values

  See `doc/BC/12-well-formed.typ` for the canonical definition; the predicate
  itself lives in `BorrowCheck.BC.WellFormed`.
-/
module

public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.Declarations
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-! ### Unfolding lemmas

`Value.WellFormed` is defined by well-founded recursion (its constructor case
mentions the folded ADT, which is not a subterm), so it does not unfold
definitionally. These lemmas expose each equation. -/

@[simp] theorem Value.WellFormed.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value} :
    (Value.tuple τs).WellFormed D Δ ↔ ∀ τ ∈ τs, τ.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option Lifetime}
    {τ_p τ_c : Value} :
    (Value.mutBorrow α τ_p τ_c).WellFormed D Δ ↔
      Compat D τ_p τ_c ∧ τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option Lifetime} {τ : Value} :
    (Value.shrBorrow α τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option Lifetime} {τ : Value} :
    (Value.mutLoan α τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option Lifetime} {τ : Value} :
    (Value.shrLoan α τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.box τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.bot τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.lit_iff {D : DeclCtx} {Δ : TyVarCtx} {l : Literal.Ty} :
    (Value.lit l).WellFormed D Δ ↔ True := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.var_iff {D : DeclCtx} {Δ : TyVarCtx} {a : String} :
    (Value.var a).WellFormed D Δ ↔ a ∈ Δ.names := by
  rw [Value.WellFormed]

theorem Value.WellFormed.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} :
    (Value.adt T αs τs).WellFormed D Δ ↔
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ := by
  rw [Value.WellFormed]

theorem Value.WellFormed.cons_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value} :
    (Value.cons T n αs τs υs).WellFormed D Δ ↔
      (Value.adt T αs τs).WellFormed D Δ ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        n < T_d.constructors.length ∧
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormed D Δ) := by
  conv_lhs => rw [Value.WellFormed]

/-- The folded ADT of a well-formed constructor application is well formed. -/
theorem Value.WellFormed.ofCons {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value}
    (h : (Value.cons T n αs τs υs).WellFormed D Δ) :
    (Value.adt T αs τs).WellFormed D Δ :=
  (Value.WellFormed.cons_iff.mp h).1

theorem Values.WellFormed.get {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value}
    (h : Values.WellFormed D Δ τs) (i : Nat) (hi : i < τs.length) :
    τs[i].WellFormed D Δ :=
  h τs[i] (List.getElem_mem hi)

end BorrowCheck.BC

end
