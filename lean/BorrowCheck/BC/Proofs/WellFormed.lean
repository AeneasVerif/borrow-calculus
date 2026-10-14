/-
  BorrowCheck.BC.Proofs.WellFormed — Lemmas about well-formedness of BC values

  See `doc/BC/12-well-formed.typ` for the canonical definition; the predicate
  itself lives in `BorrowCheck.BC.WellFormed`.
-/
module

public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.Declarations
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-! ### Unfolding lemmas

`Value.WellFormed` is local closure (`Value.LC []`) together with
`Value.WellFormedRec`, which is defined by well-founded recursion. These lemmas
expose its recursive equations without unfolding the recursion machinery. The
lifetimes stored in a value are locally closed under no binder, i.e. they are
not bound (`LftVar.LC_nil_iff`); this is recorded by a last conjunct. A function
pointer is well formed when its bodies are locally closed under its binder and
recursively well formed (`Value.WellFormed.fnPtr_iff`). -/

theorem Value.WellFormed.iff_LC_rec {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    τ.WellFormed D Δ ↔ τ.LC [] ∧ τ.WellFormedRec D Δ := Iff.rfl

theorem Values.WellFormed.iff_LC_rec {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value} :
    Values.WellFormed D Δ τs ↔ Values.LC [] τs ∧ ∀ τ ∈ τs, τ.WellFormedRec D Δ := by
  rw [Values.LC_iff]
  exact ⟨fun h => ⟨fun τ hτ => (h τ hτ).1, fun τ hτ => (h τ hτ).2⟩,
    fun h τ hτ => ⟨h.1 τ hτ, h.2 τ hτ⟩⟩

@[simp] theorem Value.WellFormed.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value} :
    (Value.tuple τs).WellFormed D Δ ↔ ∀ τ ∈ τs, τ.WellFormed D Δ := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec]
  exact Values.WellFormed.iff_LC_rec.symm

@[simp] theorem Value.WellFormed.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ_p τ_c : Value} :
    (Value.mutBorrow α τ_p τ_c).WellFormed D Δ ↔
      Compat D τ_p τ_c ∧ τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ ∧ LftVar.LC [] α := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Value.WellFormed, Value.WellFormed]
  tauto

@[simp] theorem Value.WellFormed.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Value} :
    (Value.shrBorrow α τ).WellFormed D Δ ↔ τ.WellFormed D Δ ∧ LftVar.LC [] α := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Value.WellFormed]
  tauto

@[simp] theorem Value.WellFormed.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Value} :
    (Value.mutLoan α τ).WellFormed D Δ ↔ τ.WellFormed D Δ ∧ LftVar.LC [] α := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Value.WellFormed]
  tauto

@[simp] theorem Value.WellFormed.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Value} :
    (Value.shrLoan α τ).WellFormed D Δ ↔ τ.WellFormed D Δ ∧ LftVar.LC [] α := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Value.WellFormed]
  tauto

@[simp] theorem Value.WellFormed.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.box τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Value.WellFormed]

@[simp] theorem Value.WellFormed.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    (Value.resLoan α τ_p τ_c β τ_f).WellFormed D Δ ↔
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ ∧ τ_f.WellFormed D Δ ∧
          LftVar.LC [] α ∧ LftVar.LC [] β := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Value.WellFormed, Value.WellFormed,
    Value.WellFormed]
  tauto

@[simp] theorem Value.WellFormed.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormed D Δ ↔
      Compat D τ_p τ_f ∧ τ_p.WellFormed D Δ ∧ τ_f.WellFormed D Δ ∧
        LftVar.LC [] α ∧ LftVar.LC [] β := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Value.WellFormed, Value.WellFormed]
  tauto

@[simp] theorem Value.WellFormed.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.bot τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Value.WellFormed]

/-- A function pointer is well formed when its constraints and bodies are
    locally closed under its binder and its bodies are recursively well formed.
    Its bodies are *not* well formed in general: they may contain the bound
    lifetimes of the pointer. -/
@[simp] theorem Value.WellFormed.fnPtr_iff {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value} :
    (Value.fnPtr n C τs τ).WellFormed D Δ ↔
      ((∀ c ∈ C, LftVar.LC [n] c.shorter ∧ LftVar.LC [n] c.longer) ∧
        Values.LC [n] τs ∧ Value.LC [n] τ) ∧
      (∀ τ' ∈ τs, τ'.WellFormedRec D Δ) ∧ τ.WellFormedRec D Δ := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec]

@[simp] theorem Value.WellFormed.lit_iff {D : DeclCtx} {Δ : TyVarCtx} {l : Literal.Ty} :
    (Value.lit l).WellFormed D Δ ↔ True := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec]
  simp

@[simp] theorem Value.WellFormed.var_iff {D : DeclCtx} {Δ : TyVarCtx} {a : String} :
    (Value.var a).WellFormed D Δ ↔ a ∈ Δ.names := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec]
  simp

@[simp] theorem Value.WellFormed.symbolic_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {l : Literal.Ty} :
    (Value.symbolic s l).WellFormed D Δ ↔ True := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec]
  simp

@[simp] theorem Value.WellFormed.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {τ₀ τ₁ : Value} :
    (Value.ifThenElse s τ₀ τ₁).WellFormed D Δ ↔
      Compat D τ₀ τ₁ ∧ τ₀.WellFormed D Δ ∧ τ₁.WellFormed D Δ := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Value.WellFormed, Value.WellFormed]
  tauto

theorem Value.WellFormed.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Value} :
    (Value.adt T αs τs).WellFormed D Δ ↔
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      (∀ τ ∈ τs, τ.WellFormed D Δ) ∧ ∀ α ∈ αs, LftVar.LC [] α := by
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Values.LC_iff]
  simp only [Value.WellFormed, forall_and]
  tauto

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
  rw [Value.WellFormed, Value.LC, Value.WellFormedRec, Values.LC_iff, Values.LC_iff]
  simp only [Value.WellFormed, forall_and]
  tauto

/-- A well-formed constructor's layout arguments give a well-formed folded ADT
    at any lifetime vector of the declared arity. -/
theorem Value.WellFormed.ofCons {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs υs : List Value}
    (h : (Value.cons T n τs υs).WellFormed D Δ)
    (hD : D.HasTypeDecl T T_d) (hα : T_d.lifetimes.length = αs.length)
    (hαLC : ∀ α ∈ αs, LftVar.LC [] α) :
    (Value.adt T αs τs).WellFormed D Δ := by
  obtain ⟨hargs, ⟨T_d', hD', hτ, -⟩, -⟩ := Value.WellFormed.cons_iff.mp h
  have heq := hD.unique hD'
  subst T_d'
  exact Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hD, hα, hτ⟩, hargs, hαLC⟩

/-! ### Unfolding lemmas for `Value.WellFormedRec`

The recursive part of well-formedness, which ignores lifetimes. It is the part
that survives under a function-pointer binder. -/

@[simp] theorem Value.WellFormedRec.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value} :
    (Value.tuple τs).WellFormedRec D Δ ↔ ∀ τ ∈ τs, τ.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ_p τ_c : Value} :
    (Value.mutBorrow α τ_p τ_c).WellFormedRec D Δ ↔
      Compat D τ_p τ_c ∧ τ_p.WellFormedRec D Δ ∧ τ_c.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar} {τ : Value} :
    (Value.shrBorrow α τ).WellFormedRec D Δ ↔ τ.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar} {τ : Value} :
    (Value.mutLoan α τ).WellFormedRec D Δ ↔ τ.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar} {τ : Value} :
    (Value.shrLoan α τ).WellFormedRec D Δ ↔ τ.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.box τ).WellFormedRec D Δ ↔ τ.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    (Value.resLoan α τ_p τ_c β τ_f).WellFormedRec D Δ ↔
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormedRec D Δ ∧ τ_c.WellFormedRec D Δ ∧ τ_f.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormedRec D Δ ↔
      Compat D τ_p τ_f ∧ τ_p.WellFormedRec D Δ ∧ τ_f.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.bot τ).WellFormedRec D Δ ↔ τ.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.fnPtr_iff {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value} :
    (Value.fnPtr n C τs τ).WellFormedRec D Δ ↔ (∀ τ' ∈ τs, τ'.WellFormedRec D Δ) ∧ τ.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.lit_iff {D : DeclCtx} {Δ : TyVarCtx} {l : Literal.Ty} :
    (Value.lit l).WellFormedRec D Δ ↔ True := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.var_iff {D : DeclCtx} {Δ : TyVarCtx} {a : String} :
    (Value.var a).WellFormedRec D Δ ↔ a ∈ Δ.names := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.symbolic_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {l : Literal.Ty} :
    (Value.symbolic s l).WellFormedRec D Δ ↔ True := by
  rw [Value.WellFormedRec]

@[simp] theorem Value.WellFormedRec.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {τ₀ τ₁ : Value} :
    (Value.ifThenElse s τ₀ τ₁).WellFormedRec D Δ ↔
      Compat D τ₀ τ₁ ∧ τ₀.WellFormedRec D Δ ∧ τ₁.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

theorem Value.WellFormedRec.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Value} :
    (Value.adt T αs τs).WellFormedRec D Δ ↔
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      ∀ τ ∈ τs, τ.WellFormedRec D Δ := by
  rw [Value.WellFormedRec]

theorem Value.WellFormedRec.cons_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {τs υs : List Value} :
    (Value.cons T n τs υs).WellFormedRec D Δ ↔
      (∀ τ ∈ τs, τ.WellFormedRec D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormedRec D Δ) := by
  conv_lhs => rw [Value.WellFormedRec]

/-- `Value.WellFormed.ofCons` for the recursive part of well-formedness. -/
theorem Value.WellFormedRec.ofCons {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs υs : List Value}
    (h : (Value.cons T n τs υs).WellFormedRec D Δ)
    (hD : D.HasTypeDecl T T_d) (hα : T_d.lifetimes.length = αs.length) :
    (Value.adt T αs τs).WellFormedRec D Δ := by
  obtain ⟨hargs, ⟨T_d', hD', hτ, -⟩, -⟩ := Value.WellFormedRec.cons_iff.mp h
  have heq := hD.unique hD'
  subst T_d'
  exact Value.WellFormedRec.adt_iff.mpr ⟨⟨T_d, hD, hα, hτ⟩, hargs⟩

theorem Value.WellFormed.toRec {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormed D Δ) : τ.WellFormedRec D Δ := h.2

theorem Value.WellFormed.toLC {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormed D Δ) : τ.LC [] := h.1

theorem Values.WellFormed.get {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value}
    (h : Values.WellFormed D Δ τs) (i : Nat) (hi : i < τs.length) :
    τs[i].WellFormed D Δ :=
  h τs[i] (List.getElem_mem hi)

end BorrowCheck.BC

end
