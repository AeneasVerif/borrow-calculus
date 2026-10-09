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

`Value.WellFormed` is defined by well-founded recursion, so these lemmas expose
its recursive equations without unfolding the recursion machinery. -/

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

@[simp] theorem Value.WellFormed.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option Lifetime} {τ_p τ_c τ_f : Value} :
    (Value.resLoan α τ_p τ_c β τ_f).WellFormed D Δ ↔
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ ∧ τ_f.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option Lifetime} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormed D Δ ↔
      Compat D τ_p τ_f ∧ τ_p.WellFormed D Δ ∧ τ_f.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.bot τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.fnPtr_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value}
    {τ : Value} :
    (Value.fnPtr τs τ).WellFormed D Δ ↔ (∀ τ' ∈ τs, τ'.WellFormed D Δ) ∧ τ.WellFormed D Δ := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.lit_iff {D : DeclCtx} {Δ : TyVarCtx} {l : Literal.Ty} :
    (Value.lit l).WellFormed D Δ ↔ True := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.var_iff {D : DeclCtx} {Δ : TyVarCtx} {a : String} :
    (Value.var a).WellFormed D Δ ↔ a ∈ Δ.names := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.symbolic_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {l : Literal.Ty} :
    (Value.symbolic s l).WellFormed D Δ ↔ True := by
  rw [Value.WellFormed]

@[simp] theorem Value.WellFormed.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {τ₀ τ₁ : Value} :
    (Value.ifThenElse s τ₀ τ₁).WellFormed D Δ ↔
      Compat D τ₀ τ₁ ∧ τ₀.WellFormed D Δ ∧ τ₁.WellFormed D Δ := by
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
    {τs υs : List Value} :
    (Value.cons T n τs υs).WellFormed D Δ ↔
      (∀ τ ∈ τs, τ.WellFormed D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormed D Δ) := by
  conv_lhs => rw [Value.WellFormed]

/-- A well-formed constructor's layout arguments give a well-formed folded ADT
    at any lifetime vector of the declared arity. -/
theorem Value.WellFormed.ofCons {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs υs : List Value}
    (h : (Value.cons T n τs υs).WellFormed D Δ)
    (hD : D.HasTypeDecl T T_d) (hα : T_d.lifetimes.length = αs.length) :
    (Value.adt T αs τs).WellFormed D Δ := by
  obtain ⟨hargs, ⟨T_d', hD', hτ, -⟩, -⟩ := Value.WellFormed.cons_iff.mp h
  have heq := hD.unique hD'
  subst T_d'
  exact Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hD, hα, hτ⟩, hargs⟩

theorem Values.WellFormed.get {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value}
    (h : Values.WellFormed D Δ τs) (i : Nat) (hi : i < τs.length) :
    τs[i].WellFormed D Δ :=
  h τs[i] (List.getElem_mem hi)

end BorrowCheck.BC

end
