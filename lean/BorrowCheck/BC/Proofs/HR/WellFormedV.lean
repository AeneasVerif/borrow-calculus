/-
  BorrowCheck.BC.Proofs.HR.WellFormedV — well-formedness outside the layout
  annotations.

  `Value.WellFormedV D Δ τ` is `Value.WellFormed D Δ τ` with the local closedness
  `LC []` weakened to `LCv []` (closedness outside the bottom contents and the
  constructor layout arguments). The BC rules only constrain layout annotations up
  to compatibility (`Eval-Free`, `Subtype-Bot`, `SharedSubtype-Bot`,
  `SharedSubtype-Cons`), which ignores lifetimes, so full local closedness of an
  environment is not preserved by evaluation, while `LCv` is (`valid(τ) → LCv [] τ`,
  `Value.AllValidLifetimes.toLCv`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.BC

/-- `well_formed(𝒟, Δ, τ)` with local closedness only outside the layout
    annotations. Proof-only. -/
def Value.WellFormedV (D : DeclCtx) (Δ : TyVarCtx) (τ : Value) : Prop :=
  τ.LCv [] ∧ τ.WellFormedRec D Δ

theorem Value.WellFormed.toV {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormed D Δ) : τ.WellFormedV D Δ :=
  ⟨h.1.toLCv, h.2⟩

theorem Value.WellFormedV.toRec {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedV D Δ) : τ.WellFormedRec D Δ := h.2

theorem Value.WellFormedV.toLCv {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedV D Δ) : τ.LCv [] := h.1

/-- A valid, recursively well-formed type is well formed outside the layout
    annotations. -/
theorem Value.WellFormedV.of_valid {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Value}
    (hv : τ.AllValidLifetimes Γ) (hr : τ.WellFormedRec D Δ) : τ.WellFormedV D Δ :=
  ⟨hv.toLCv, hr⟩

@[simp] theorem Value.WellFormedV.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value} :
    (Value.tuple τs).WellFormedV D Δ ↔ ∀ τ ∈ τs, τ.WellFormedV D Δ := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Values.LCv_iff]
  simp only [Value.WellFormedV]
  exact ⟨fun h τ hτ => ⟨h.1 τ hτ, h.2 τ hτ⟩,
    fun h => ⟨fun τ hτ => (h τ hτ).1, fun τ hτ => (h τ hτ).2⟩⟩

@[simp] theorem Value.WellFormedV.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ_p τ_c : Value} :
    (Value.mutBorrow α τ_p τ_c).WellFormedV D Δ ↔
      Compat D τ_p τ_c ∧ τ_p.WellFormedV D Δ ∧ τ_c.WellFormedV D Δ ∧ LftVar.LC [] α := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Value.WellFormedV, Value.WellFormedV]
  tauto

@[simp] theorem Value.WellFormedV.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ : Value} :
    (Value.shrBorrow α τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ ∧ LftVar.LC [] α := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Value.WellFormedV]
  tauto

@[simp] theorem Value.WellFormedV.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ : Value} :
    (Value.mutLoan α τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ ∧ LftVar.LC [] α := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Value.WellFormedV]
  tauto

@[simp] theorem Value.WellFormedV.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ : Value} :
    (Value.shrLoan α τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ ∧ LftVar.LC [] α := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Value.WellFormedV]
  tauto

@[simp] theorem Value.WellFormedV.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.box τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Value.WellFormedV]

@[simp] theorem Value.WellFormedV.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    (Value.resLoan α τ_p τ_c β τ_f).WellFormedV D Δ ↔
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormedV D Δ ∧ τ_c.WellFormedV D Δ ∧ τ_f.WellFormedV D Δ ∧
          LftVar.LC [] α ∧ LftVar.LC [] β := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Value.WellFormedV,
    Value.WellFormedV, Value.WellFormedV]
  tauto

@[simp] theorem Value.WellFormedV.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormedV D Δ ↔
      Compat D τ_p τ_f ∧ τ_p.WellFormedV D Δ ∧ τ_f.WellFormedV D Δ ∧
        LftVar.LC [] α ∧ LftVar.LC [] β := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Value.WellFormedV,
    Value.WellFormedV]
  tauto

/-- The content of a bottom is a layout annotation: only its recursive
    well-formedness is recorded. -/
@[simp] theorem Value.WellFormedV.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.bot τ).WellFormedV D Δ ↔ τ.WellFormedRec D Δ := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec]
  simp

@[simp] theorem Value.WellFormedV.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {τ₀ τ₁ : Value} :
    (Value.ifThenElse s τ₀ τ₁).WellFormedV D Δ ↔
      Compat D τ₀ τ₁ ∧ τ₀.WellFormedV D Δ ∧ τ₁.WellFormedV D Δ := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Value.WellFormedV,
    Value.WellFormedV]
  tauto

theorem Value.WellFormedV.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Value} :
    (Value.adt T αs τs).WellFormedV D Δ ↔
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      (∀ τ ∈ τs, τ.WellFormedV D Δ) ∧ ∀ α ∈ αs, LftVar.LC [] α := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Values.LCv_iff]
  simp only [Value.WellFormedV, forall_and]
  tauto

/-- The layout arguments of a constructor are layout annotations: only their
    recursive well-formedness is recorded. -/
theorem Value.WellFormedV.cons_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {τs υs : List Value} :
    (Value.cons T n τs υs).WellFormedV D Δ ↔
      (∀ τ ∈ τs, τ.WellFormedRec D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormedV D Δ) := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec, Values.LCv_iff]
  simp only [Value.WellFormedV, forall_and]
  tauto

theorem Value.WellFormedV.fnPtr_iff {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value} :
    (Value.fnPtr n C τs τ).WellFormedV D Δ ↔
      ((∀ c ∈ C, LftVar.LC [n] c.shorter ∧ LftVar.LC [n] c.longer) ∧
        Values.LCv [n] τs ∧ Value.LCv [n] τ) ∧
      (∀ τ' ∈ τs, τ'.WellFormedRec D Δ) ∧ τ.WellFormedRec D Δ := by
  rw [Value.WellFormedV, Value.LCv, Value.WellFormedRec]

end BorrowCheck.BC

end
