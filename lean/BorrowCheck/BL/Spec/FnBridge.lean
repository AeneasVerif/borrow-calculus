module

public import BorrowCheck.BL.Spec.FnCollapse
public import BorrowCheck.BC.Proofs.FnPtrSame
public import BorrowCheck.BC.Proofs.HR.Ctx

@[expose] public section

set_option linter.unusedSectionVars false

/-! Pointer types that `replace_dead` identifies are equivalent: a dead name and `∅` are interchangeable in a pointer
    type. -/

namespace BorrowCheck.BC

/-- Two pointer types with the same `replace_dead` image are subtypes of each other, in every mode. -/
theorem SubtypeM.of_replaceDead_eq {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {τ₁ τ₂ : Ty} {γ : Lifetime} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (hγ : γ ∉ Γ.lifetimes ∪ τ₁.fullLifetimes ∪ τ₂.fullLifetimes)
    (h₁ : Ty.replaceDead Γ γ τ₁ = .fnPtr n C τs τ) (h₂ : Ty.replaceDead Γ γ τ₂ = .fnPtr n C τs τ)
    (hcl : ∀ βs : List Lifetime, βs.length = n → LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C)) :
    SubtypeM D Δ Γ Α m τ₁ τ₂ := by
  obtain ⟨βs, hl, hnd, hfr⟩ := Lifetime.exists_fresh_list
    ((Γ.freshBelow γ).lifetimes ∪ τ₁.fullLifetimes ∪ τ₂.fullLifetimes) n
  refine SubtypeM.fnPtr_same (βs := βs) hγ rfl h₁ h₂ rfl ⟨hl, hnd, ?_⟩ (hcl βs hl) rfl (hcl βs hl)
    (LftCtx.extend_satisfiesList_self _ _ _) (fun k hk => .refl) .refl
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  exact fun hx => hfr x hx

theorem LftCtx.replaceDead_replaceDead {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) (γ' : Lifetime)
    (x : Option Lifetime) : Γ.replaceDead γ' (Γ.replaceDead γ x) = Γ.replaceDead γ' x := by
  by_cases h : LftDead Γ x
  · simp [LftCtx.replaceDead, h, LftDead.dead rfl hγ]
  · simp [LftCtx.replaceDead, h]

/-- A pointer type and its replacement of the dead names are subtypes of each other. -/
theorem SubtypeM.replaceDead_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {τ : Ty} {γ γ' : Lifetime} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ₀ : Ty} (hγ : γ ∉ Γ.live)
    (hγ' : γ' ∉ Γ.lifetimes ∪ τ.fullLifetimes ∪ (Ty.replaceDead Γ γ τ).fullLifetimes)
    (h : Ty.replaceDead Γ γ' τ = .fnPtr n C τs τ₀)
    (hcl : ∀ βs : List Lifetime, βs.length = n → LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C)) :
    SubtypeM D Δ Γ Α m τ (Ty.replaceDead Γ γ τ) ∧ SubtypeM D Δ Γ Α m (Ty.replaceDead Γ γ τ) τ := by
  have e : Ty.replaceDead Γ γ' (Ty.replaceDead Γ γ τ) = .fnPtr n C τs τ₀ := by
    rw [← h]; simp only [Ty.replaceDead, Ty.mapOptLifetimes_comp, LftCtx.replaceDead_replaceDead hγ]
  refine ⟨SubtypeM.of_replaceDead_eq hγ' h e hcl, SubtypeM.of_replaceDead_eq ?_ e h hcl⟩
  simp only [Finset.mem_union, not_or] at hγ' ⊢
  exact ⟨⟨hγ'.1.1, hγ'.2⟩, hγ'.1.2⟩

end BorrowCheck.BC
