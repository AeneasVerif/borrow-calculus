module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.LftVar

/-!
# Inversion of `endable`

`Ty.Endable` is an inductive judgement whose lifetime metavariables are
optional free lifetimes. The lemmas below give its inversion at each head
constructor, the lifetimes of the type being embedded by `LftVar.ofOpt` (the
simp normal form of the coercion).
-/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

@[simp] theorem Ty.Endable_lit {τ_lit : Literal.Ty} :
    Ty.Endable D Δ Γ (.lit τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .lit rfl⟩

@[simp] theorem Ty.Endable_var {a : String} :
    Ty.Endable D Δ Γ (.var a) ↔ True :=
  ⟨fun _ => trivial, fun _ => .var rfl⟩

@[simp] theorem Ty.Endable_symbolic {s : SymbolicId} {τ_lit : Literal.Ty} :
    Ty.Endable D Δ Γ (.symbolic s τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .symbolic rfl⟩

@[simp] theorem Ty.Endable_bot {τ : Ty} :
    Ty.Endable D Δ Γ (.bot τ) ↔ True :=
  ⟨fun _ => trivial, fun _ => .bot rfl⟩

@[simp] theorem Ty.Endable_fnPtr {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} :
    Ty.Endable D Δ Γ (.fnPtr n C τs τ) ↔ True :=
  ⟨fun _ => trivial, fun _ => .fnPtr rfl⟩

@[simp] theorem Ty.Endable_shrBorrow {α : Option Lifetime} {τ : Ty} :
    Ty.Endable D Δ Γ (.shrBorrow (LftVar.ofOpt α) τ) ↔ True := by
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  rw [← LftVar.monadLift_eq_ofOpt]
  exact .shrBorrow rfl

theorem Ty.Endable_tuple {τs : List Ty} :
    Ty.Endable D Δ Γ (.tuple τs) ↔ ∀ τ ∈ τs, τ.Endable D Δ Γ := by
  constructor
  · intro h
    cases h with
    | tuple heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .tuple rfl (List.forall_mem_iff_forall_getElem.mp h)

theorem Ty.Endable_mutBorrow {α : Option Lifetime} {τ_p τ_c : Ty} :
    Ty.Endable D Δ Γ (.mutBorrow (LftVar.ofOpt α) τ_p τ_c) ↔
      (LftDead Γ α → Subtype D Δ Γ ∅ τ_c τ_p) ∧ τ_c.Endable D Δ Γ := by
  constructor
  · intro h
    cases h with
    | mutBorrow heq hd hc =>
      injection heq with hα hp hc'
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
      subst hα hp hc'
      exact ⟨hd, hc⟩
    | _ => cases ‹_ = _›
  · rintro ⟨hd, hc⟩
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .mutBorrow rfl hd hc

theorem Ty.Endable_mutLoan {α : Option Lifetime} {τ : Ty} :
    Ty.Endable D Δ Γ (.mutLoan (LftVar.ofOpt α) τ) ↔ τ.Endable D Δ Γ := by
  constructor
  · intro h
    cases h with
    | mutLoan heq h =>
      injection heq with _ hτ
      subst hτ
      exact h
    | _ => cases ‹_ = _›
  · intro h
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .mutLoan rfl h

theorem Ty.Endable_shrLoan {α : Option Lifetime} {τ : Ty} :
    Ty.Endable D Δ Γ (.shrLoan (LftVar.ofOpt α) τ) ↔ τ.Endable D Δ Γ := by
  constructor
  · intro h
    cases h with
    | shrLoan heq h =>
      injection heq with _ hτ
      subst hτ
      exact h
    | _ => cases ‹_ = _›
  · intro h
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .shrLoan rfl h

theorem Ty.Endable_resBorrow {α β : Option Lifetime} {τ_p τ_f : Ty} :
    Ty.Endable D Δ Γ (.resBorrow (LftVar.ofOpt α) τ_p (LftVar.ofOpt β) τ_f) ↔
      τ_p.Endable D Δ Γ ∧ (LftDead Γ β → Subtype D Δ Γ ∅ τ_p τ_f) := by
  constructor
  · intro h
    cases h with
    | resBorrow heq hp hd =>
      injection heq with _ hp' hβ hf'
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hβ
      subst hβ hp' hf'
      exact ⟨hp, hd⟩
    | _ => cases ‹_ = _›
  · rintro ⟨hp, hd⟩
    rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
    exact .resBorrow rfl hp hd

theorem Ty.Endable_resLoan {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} :
    Ty.Endable D Δ Γ (.resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f) ↔
      τ_c.Endable D Δ Γ ∧ τ_f.Endable D Δ Γ ∧
        (LftDead Γ α → Subtype D Δ Γ ∅
          (.mutBorrow (LftVar.ofOpt α) τ_p τ_c) (.bot (.mutBorrow (LftVar.ofOpt α) τ_p τ_c))) := by
  constructor
  · intro h
    cases h with
    | resLoan heq hc hf hd =>
      injection heq with hα hp' hc' _ hf'
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
      subst hα hp' hc' hf'
      rw [LftVar.monadLift_eq_ofOpt] at hd
      exact ⟨hc, hf, hd⟩
    | _ => cases ‹_ = _›
  · rintro ⟨hc, hf, hd⟩
    rw [← LftVar.monadLift_eq_ofOpt] at hd
    rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
    exact .resLoan rfl hc hf hd

@[simp] theorem Ty.Endable_box {τ : Ty} :
    Ty.Endable D Δ Γ (.box τ) ↔ τ.Endable D Δ Γ := by
  constructor
  · intro h
    cases h with
    | box heq h => cases heq; exact h
    | _ => cases ‹_ = _›
  · exact fun h => .box rfl h

theorem Ty.Endable_adt {T : String} {αs : List (Option Lifetime)} {τs : List Ty} :
    Ty.Endable D Δ Γ (.adt T (αs.map LftVar.ofOpt) τs) ↔
      ∃ T_d, D.HasTypeDecl T T_d ∧
        if AdtLftPending Γ αs then
          Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs)
        else
          ∀ j (hj : j < τs.length), T_d.varIsForget j = true → τs[j].Endable D Δ Γ := by
  constructor
  · intro h
    cases h with
    | adtPending heq hd hp hf =>
      injection heq with hT hαs hτs
      rw [LftVar.map_ofOpt_inj] at hαs
      subst hT hαs hτs
      exact ⟨_, hd, by rw [ite_eq_left hp]; exact hf⟩
    | adt heq hd hp h =>
      injection heq with hT hαs hτs
      rw [LftVar.map_ofOpt_inj] at hαs
      subst hT hαs hτs
      exact ⟨_, hd, by rw [ite_eq_right hp]; exact h⟩
    | _ => cases ‹_ = _›
  · rintro ⟨T_d, hd, h⟩
    by_cases hp : AdtLftPending Γ αs
    · rw [ite_eq_left hp] at h
      exact .adtPending rfl hd hp h
    · rw [ite_eq_right hp] at h
      exact .adt rfl hd hp h

theorem Ty.Endable_cons {T : String} {n : Nat} {τs υs : List Ty} :
    Ty.Endable D Δ Γ (.cons T n τs υs) ↔ ∀ υ ∈ υs, υ.Endable D Δ Γ := by
  constructor
  · intro h
    cases h with
    | cons heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .cons rfl (List.forall_mem_iff_forall_getElem.mp h)

@[simp] theorem Ty.Endable_ifThenElse {s : SymbolicId} {τ₀ τ₁ : Ty} :
    Ty.Endable D Δ Γ (.ifThenElse s τ₀ τ₁) ↔ τ₀.Endable D Δ Γ ∧ τ₁.Endable D Δ Γ := by
  constructor
  · intro h
    cases h with
    | ifThenElse heq h₀ h₁ => cases heq; exact ⟨h₀, h₁⟩
    | _ => cases ‹_ = _›
  · exact fun h => .ifThenElse rfl h.1 h.2

end BorrowCheck.BC

end
