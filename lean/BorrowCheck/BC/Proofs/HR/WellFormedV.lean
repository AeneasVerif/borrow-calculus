/-
  BorrowCheck.BC.Proofs.HR.WellFormedV — well-formedness split into closedness and
  recursive (lifetime-insensitive) well-formedness.

  `Ty.WellFormedV D Δ τ` is `τ.Closed ∧ τ.WellFormedL D Δ`, equivalent to
  `Ty.WellFormed D Δ τ` (`Ty.WellFormed.iff_closed_L`); the split form gives direct
  access to the components and has componentwise inversion lemmas. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.OpenMap

@[expose] public section

namespace BorrowCheck.BC

/-- `well_formed(𝒟, Δ, τ)`, split into closedness and recursive well-formedness.
    Proof-only. -/
def Ty.WellFormedV (D : DeclCtx) (Δ : TyVarCtx) (τ : Ty) : Prop :=
  τ.Closed ∧ τ.WellFormedL D Δ

theorem Ty.WellFormed.toV {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormed D Δ) : τ.WellFormedV D Δ :=
  ⟨h.closed, h.toL⟩

theorem Ty.WellFormedV.toL {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedV D Δ) : τ.WellFormedL D Δ := h.2

theorem Ty.WellFormedV.closed {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedV D Δ) : τ.Closed := h.1

theorem Ty.WellFormedV.toLCv {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedV D Δ) : τ.LCv [] := Ty.ClosedIn.toLCv h.1

theorem Ty.WellFormedV.toLayout {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedV D Δ) : τ.WellFormedLayout D Δ := h.2.toLayout h.1

theorem Ty.WellFormedLayout.toV {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedLayout D Δ) : τ.WellFormedV D Δ :=
  ⟨h.closed _, h.toL⟩

theorem Ty.WellFormedL.toV {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedL D Δ) (hc : τ.Closed) : τ.WellFormedV D Δ :=
  ⟨hc, h⟩

theorem Ty.WellFormedV.toWF {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedV D Δ) : τ.WellFormed D Δ := h.2.toWF h.1

theorem Ty.WellFormedV.iff_wellFormed {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} :
    τ.WellFormedV D Δ ↔ τ.WellFormed D Δ :=
  ⟨Ty.WellFormedV.toWF, Ty.WellFormed.toV⟩

@[simp] theorem Ty.WellFormedV.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Ty} :
    (Ty.tuple τs).WellFormedV D Δ ↔ ∀ τ ∈ τs, τ.WellFormedV D Δ := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL,
    Tys.LC_iff, forall_and]

@[simp] theorem Ty.WellFormedV.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ_p τ_c : Ty} :
    (Ty.mutBorrow α τ_p τ_c).WellFormedV D Δ ↔
      Compat D τ_p τ_c ∧ τ_p.WellFormedV D Δ ∧ τ_c.WellFormedV D Δ ∧ LftVar.ClosedIn [] α := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL]
  tauto

@[simp] theorem Ty.WellFormedV.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ : Ty} :
    (Ty.shrBorrow α τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ ∧ LftVar.ClosedIn [] α := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL]
  tauto

@[simp] theorem Ty.WellFormedV.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ : Ty} :
    (Ty.mutLoan α τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ ∧ LftVar.ClosedIn [] α := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL]
  tauto

@[simp] theorem Ty.WellFormedV.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α : Option LftVar} {τ : Ty} :
    (Ty.shrLoan α τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ ∧ LftVar.ClosedIn [] α := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL]
  tauto

@[simp] theorem Ty.WellFormedV.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} :
    (Ty.box τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL]

@[simp] theorem Ty.WellFormedV.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
    (Ty.resLoan α τ_p τ_c β τ_f).WellFormedV D Δ ↔
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormedV D Δ ∧ τ_c.WellFormedV D Δ ∧ τ_f.WellFormedV D Δ ∧
          LftVar.ClosedIn [] α ∧ LftVar.ClosedIn [] β := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL]
  tauto

@[simp] theorem Ty.WellFormedV.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Ty} :
    (Ty.resBorrow α τ_p β τ_f).WellFormedV D Δ ↔
      Compat D τ_p τ_f ∧ τ_p.WellFormedV D Δ ∧ τ_f.WellFormedV D Δ ∧
        LftVar.ClosedIn [] α ∧ LftVar.ClosedIn [] β := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL]
  tauto

@[simp] theorem Ty.WellFormedV.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} :
    (Ty.bot τ).WellFormedV D Δ ↔ τ.WellFormedV D Δ := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL]

@[simp] theorem Ty.WellFormedV.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolicId} {τ₀ τ₁ : Ty} :
    (Ty.ifThenElse s τ₀ τ₁).WellFormedV D Δ ↔
      Compat D τ₀ τ₁ ∧ τ₀.WellFormedV D Δ ∧ τ₁.WellFormedV D Δ := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL]
  tauto

theorem Ty.WellFormedV.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Ty} :
    (Ty.adt T αs τs).WellFormedV D Δ ↔
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      (∀ τ ∈ τs, τ.WellFormedV D Δ) ∧ ∀ α ∈ αs, LftVar.ClosedIn [] α := by
  simp only [Ty.WellFormedV.iff_wellFormed, Ty.WellFormed.adt_iff]

theorem Ty.WellFormedV.cons_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {τs υs : List Ty} :
    (Ty.cons T n τs υs).WellFormedV D Δ ↔
      (∀ τ ∈ τs, τ.WellFormedV D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormedV D Δ) := by
  simp only [Ty.WellFormedV, Ty.Closed, Ty.ClosedIn, Ty.WellFormedL,
    Tys.LC_iff, forall_and]
  tauto


end BorrowCheck.BC

end
