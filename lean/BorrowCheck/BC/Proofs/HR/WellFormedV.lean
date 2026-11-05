/-
  BorrowCheck.BC.Proofs.HR.WellFormedV — well-formedness split into closedness and
  recursive (lifetime-insensitive) well-formedness.

  `Value.WellFormedV D Δ τ` is `τ.Closed ∧ τ.WellFormedL D Δ`, equivalent to
  `Value.WellFormed D Δ τ` (`Value.WellFormed.iff_closed_L`); the split form gives direct
  access to the components and has componentwise inversion lemmas. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.OpenMap

@[expose] public section

namespace BorrowCheck.BC

/-- `well_formed(𝒟, Δ, τ)`, split into closedness and recursive well-formedness.
    Proof-only. -/
def Value.WellFormedV (D : DeclCtx) (Δ : TyVarCtx) (τ : Value) : Prop :=
  τ.Closed ∧ τ.WellFormedL D Δ

theorem Value.WellFormed.toV {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormed D Δ) : τ.WellFormedV D Δ :=
  ⟨h.closed, h.toL⟩

theorem Value.WellFormedV.toL {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedV D Δ) : τ.WellFormedL D Δ := h.2

theorem Value.WellFormedV.closed {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedV D Δ) : τ.Closed := h.1

theorem Value.WellFormedV.toLCv {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedV D Δ) : τ.LCv [] := Value.ClosedIn.toLCv h.1

theorem Value.WellFormedV.toLayout {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedV D Δ) : τ.WellFormedLayout D Δ := h.2.toLayout h.1

theorem Value.WellFormedLayout.toV {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedLayout D Δ) : τ.WellFormedV D Δ :=
  ⟨h.closed _, h.toL⟩

theorem Value.WellFormedL.toV {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedL D Δ) (hc : τ.Closed) : τ.WellFormedV D Δ :=
  ⟨hc, h⟩

theorem Value.WellFormedV.toWF {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedV D Δ) : τ.WellFormed D Δ := h.2.toWF h.1

theorem Value.WellFormedV.iff_wellFormed {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    τ.WellFormedV D Δ ↔ τ.WellFormed D Δ :=
  ⟨Value.WellFormedV.toWF, Value.WellFormed.toV⟩

@[simp] theorem Value.WellFormedV.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value} :
    (Value.tuple τs).WellFormedV D Δ ↔ ∀ τ ∈ τs, τ.WellFormedV D Δ := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL,
    Values.LC_iff, forall_and]

@[simp] theorem Value.WellFormedV.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ_p τ_c : Value} :
    (Value.mutBorrow α τ_p τ_c).WellFormedV D Δ ↔
      Compat D τ_p τ_c ∧ τ_p.WellFormedV D Δ ∧ τ_c.WellFormedV D Δ ∧ LftVar.ClosedIn [] α := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL]
  tauto

@[simp] theorem Value.WellFormedV.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ : Value} :
    (Value.shrBorrow α τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ ∧ LftVar.ClosedIn [] α := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL]
  tauto

@[simp] theorem Value.WellFormedV.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ : Value} :
    (Value.mutLoan α τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ ∧ LftVar.ClosedIn [] α := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL]
  tauto

@[simp] theorem Value.WellFormedV.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ : Value} :
    (Value.shrLoan α τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ ∧ LftVar.ClosedIn [] α := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL]
  tauto

@[simp] theorem Value.WellFormedV.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.box τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL]

@[simp] theorem Value.WellFormedV.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    (Value.resLoan α τ_p τ_c β τ_f).WellFormedV D Δ ↔
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormedV D Δ ∧ τ_c.WellFormedV D Δ ∧ τ_f.WellFormedV D Δ ∧
          LftVar.ClosedIn [] α ∧ LftVar.ClosedIn [] β := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL]
  tauto

@[simp] theorem Value.WellFormedV.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormedV D Δ ↔
      Compat D τ_p τ_f ∧ τ_p.WellFormedV D Δ ∧ τ_f.WellFormedV D Δ ∧
        LftVar.ClosedIn [] α ∧ LftVar.ClosedIn [] β := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL]
  tauto

@[simp] theorem Value.WellFormedV.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.bot τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL]

@[simp] theorem Value.WellFormedV.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {τ₀ τ₁ : Value} :
    (Value.ifThenElse s τ₀ τ₁).WellFormedV D Δ ↔
      Compat D τ₀ τ₁ ∧ τ₀.WellFormedV D Δ ∧ τ₁.WellFormedV D Δ := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL]
  tauto

theorem Value.WellFormedV.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Value} :
    (Value.adt T αs τs).WellFormedV D Δ ↔
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      (∀ τ ∈ τs, τ.WellFormedV D Δ) ∧ ∀ α ∈ αs, LftVar.ClosedIn [] α := by
  simp only [Value.WellFormedV.iff_wellFormed, Value.WellFormed.adt_iff]

theorem Value.WellFormedV.cons_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {τs υs : List Value} :
    (Value.cons T n τs υs).WellFormedV D Δ ↔
      (∀ τ ∈ τs, τ.WellFormedV D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs (T_d.emptyExistsArgs n)).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs (T_d.emptyExistsArgs n)).length)
          (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs (T_d.emptyExistsArgs n))[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormedV D Δ) := by
  simp only [Value.WellFormedV, Value.Closed, Value.ClosedIn, Value.WellFormedL,
    Values.LC_iff, forall_and]
  tauto


end BorrowCheck.BC

end
