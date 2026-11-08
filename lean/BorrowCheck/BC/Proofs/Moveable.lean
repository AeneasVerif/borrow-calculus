module

public import BorrowCheck.BC.Moveable
public import BorrowCheck.BC.Proofs.LftVar

/-!
# Inversion of `moveable`

`Value.isMoveable` is an inductive judgement whose lifetime metavariables are
optional free lifetimes. The lemmas below give its inversion at each head
constructor: a lifetime of the type must be closed (`LftVar.Closed`).
-/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

@[simp] theorem Value.isMoveable_lit {τ_lit : Literal.Ty} :
    Value.isMoveable D Δ (.lit τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .lit rfl⟩

@[simp] theorem Value.isMoveable_var {a : String} :
    Value.isMoveable D Δ (.var a) ↔ TyVarMove Δ a := by
  constructor
  · intro h
    cases h with
    | var heq h => cases heq; exact h
    | _ => cases ‹_ = _›
  · exact fun h => .var rfl h

theorem Value.isMoveable_tuple {τs : List Value} :
    Value.isMoveable D Δ (.tuple τs) ↔ ∀ τ ∈ τs, τ.isMoveable D Δ := by
  constructor
  · intro h
    cases h with
    | tuple heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .tuple rfl (List.forall_mem_iff_forall_getElem.mp h)

@[simp] theorem Value.isMoveable_mutBorrow {α : Option LftVar} {τ_p τ_c : Value} :
    Value.isMoveable D Δ (.mutBorrow α τ_p τ_c) ↔ LftVar.Closed α := by
  constructor
  · intro h
    cases h with
    | mutBorrow heq =>
      cases heq
      rw [LftVar.monadLift_eq_ofOpt]
      exact LftVar.closed_ofOpt _
    | _ => cases ‹_ = _›
  · intro h
    obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .mutBorrow rfl

@[simp] theorem Value.isMoveable_shrBorrow {α : Option LftVar} {τ : Value} :
    Value.isMoveable D Δ (.shrBorrow α τ) ↔ LftVar.Closed α := by
  constructor
  · intro h
    cases h with
    | shrBorrow heq =>
      cases heq
      rw [LftVar.monadLift_eq_ofOpt]
      exact LftVar.closed_ofOpt _
    | _ => cases ‹_ = _›
  · intro h
    obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .shrBorrow rfl

@[simp] theorem Value.isMoveable_resBorrow {α β : Option LftVar} {τ_p τ_f : Value} :
    Value.isMoveable D Δ (.resBorrow α τ_p β τ_f) ↔ LftVar.Closed α ∧ LftVar.Closed β := by
  constructor
  · intro h
    cases h with
    | resBorrow heq =>
      cases heq
      rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]
      exact ⟨LftVar.closed_ofOpt _, LftVar.closed_ofOpt _⟩
    | _ => cases ‹_ = _›
  · rintro ⟨hα, hβ⟩
    obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hα
    obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hβ
    rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
    exact .resBorrow rfl

@[simp] theorem Value.isMoveable_box {τ : Value} :
    Value.isMoveable D Δ (.box τ) ↔ True :=
  ⟨fun _ => trivial, fun _ => .box rfl⟩

@[simp] theorem Value.isMoveable_bot {τ : Value} :
    Value.isMoveable D Δ (.bot τ) ↔ True :=
  ⟨fun _ => trivial, fun _ => .bot rfl⟩

@[simp] theorem Value.isMoveable_fnPtr {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ : Value} :
    Value.isMoveable D Δ (.fnPtr n C τs τ) ↔ True :=
  ⟨fun _ => trivial, fun _ => .fnPtr rfl⟩

@[simp] theorem Value.isMoveable_symbolic {s : SymbolId} {τ_lit : Literal.Ty} :
    Value.isMoveable D Δ (.symbolic s τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .symbolic rfl⟩

@[simp] theorem Value.isMoveable_mutLoan {α : Option LftVar} {τ : Value} :
    Value.isMoveable D Δ (.mutLoan α τ) ↔ α = none ∧ τ.isMoveable D Δ := by
  constructor
  · intro h
    cases h with
    | mutLoan heq hα h =>
      cases heq
      rw [LftVar.monadLift_eq_ofOpt]
      exact ⟨hα, h⟩
    | _ => cases ‹_ = _›
  · rintro ⟨rfl, h⟩
    exact .mutLoan (α := none) rfl rfl h

@[simp] theorem Value.isMoveable_shrLoan {α : Option LftVar} {τ : Value} :
    Value.isMoveable D Δ (.shrLoan α τ) ↔ α = none ∧ τ.isMoveable D Δ := by
  constructor
  · intro h
    cases h with
    | shrLoan heq hα h =>
      cases heq
      rw [LftVar.monadLift_eq_ofOpt]
      exact ⟨hα, h⟩
    | _ => cases ‹_ = _›
  · rintro ⟨rfl, h⟩
    exact .shrLoan (α := none) rfl rfl h

@[simp] theorem Value.isMoveable_resLoan {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    Value.isMoveable D Δ (.resLoan α τ_p τ_c β τ_f) ↔
      α = none ∧ β = none ∧ τ_f.isMoveable D Δ := by
  constructor
  · intro h
    cases h with
    | resLoan heq hα hβ h =>
      cases heq
      rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]
      exact ⟨hα, hβ, h⟩
    | _ => cases ‹_ = _›
  · rintro ⟨rfl, rfl, h⟩
    exact .resLoan (α := none) (β := none) rfl rfl rfl h

theorem Value.isMoveable_adt {T : String} {αs : List (Option LftVar)} {τs : List Value} :
    Value.isMoveable D Δ (.adt T αs τs) ↔
      (∀ α ∈ αs, LftVar.Closed α) ∧
      ∃ T_d C, D.HasTypeDecl T T_d ∧ T_d.move = some C ∧
        τs.length = T_d.typeVars.length ∧
        ∀ j (hj : j < τs.length), C[j]? = some true → τs[j].isMoveable D Δ := by
  constructor
  · intro h
    cases h with
    | adt heq hd hmove hlen h =>
      cases heq
      exact ⟨fun α hα => LftVar.closed_of_mem_map_ofOpt hα, _, _, hd, hmove, hlen, h⟩
    | _ => cases ‹_ = _›
  · rintro ⟨hαs, T_d, C, hd, hmove, hlen, h⟩
    rw [← LftVar.map_ofOpt_toFree?_of_closed hαs]
    exact .adt rfl hd hmove hlen h

theorem Value.isMoveable_cons {T : String} {n : Nat} {τs υs : List Value} :
    Value.isMoveable D Δ (.cons T n τs υs) ↔ ∀ υ ∈ υs, υ.isMoveable D Δ := by
  constructor
  · intro h
    cases h with
    | cons heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .cons rfl (List.forall_mem_iff_forall_getElem.mp h)

@[simp] theorem Value.isMoveable_ifThenElse {s : SymbolId} {τ₀ τ₁ : Value} :
    Value.isMoveable D Δ (.ifThenElse s τ₀ τ₁) ↔ τ₀.isMoveable D Δ ∧ τ₁.isMoveable D Δ := by
  constructor
  · intro h
    cases h with
    | ifThenElse heq h₀ h₁ => cases heq; exact ⟨h₀, h₁⟩
    | _ => cases ‹_ = _›
  · exact fun h => .ifThenElse rfl h.1 h.2

end BorrowCheck.BC

end
