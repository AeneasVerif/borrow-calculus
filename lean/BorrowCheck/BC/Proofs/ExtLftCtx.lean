module

public import BorrowCheck.BC.Proofs.ExtSubtyping

@[expose] public section

/-!
# Extended lifetime contexts: extensions by constraints

`Γ ∪ {∅ ≤ η⃗}` adds no constraint (`Forgettable-Adt` and `ExtForgettable-Cons` at
`μ^? = ∅`).
-/

namespace BorrowCheck.BC

open Classical in
/-- Constraints `∅ ≤ η` are trivially satisfied: extending a context with them is
    the identity. -/
theorem LftCtx.extend_nil_leEach_none (Γ : LftCtx) (ηs : List Lifetime) :
    Γ.extend [] (LftOptConstraint.leEach none ηs) = Γ := by
  apply LftCtx.ext
  · simp [LftCtx.extend, LftCtx.killSet, LftOptConstraint.leEach]
  · simp [LftCtx.extend, LftCtx.killSet, LftOptConstraint.leEach]
  · simp [LftCtx.extend, LftCtx.killSet, LftOptConstraint.leEach]

/-- `ext(Γ₀) ∪ {∅ ≤ η⃗} = ext(Γ₀)`. -/
theorem ExtLftCtx.ext_extendC_leEach_none (Γ₀ : LftCtx) (ηs : List Lifetime) :
    (ExtLftCtx.ext Γ₀).extendC (LftOptConstraint.leEach none ηs) = .ext Γ₀ := by
  simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.ext, LftCtx.extend_nil_leEach_none]

/-- Constraints `μ^? ≤ γ` for no `γ` add nothing. -/
theorem LftCtx.extend_leEach_nil (Γ : LftCtx) (μ : Option Lifetime) :
    Γ.extend [] (LftOptConstraint.leEach μ []) = Γ := by
  simpa [LftOptConstraint.leEach] using LftCtx.extend_nil_leEach_none Γ []

/-- `Γ ∪ {β⃗, C}` depends on `C` only through its elements. -/
theorem LftCtx.extend_congr_mem (Γ : LftCtx) (βs : List Lifetime) {C C' : List LftOptConstraint}
    (h : ∀ c, c ∈ C ↔ c ∈ C') : Γ.extend βs C = Γ.extend βs C' := by
  have hC : ∀ f : LftOptConstraint → Option LftConstraint,
      (C.filterMap f).toFinset = (C'.filterMap f).toFinset := by
    intro f
    ext x
    simp only [List.mem_toFinset, List.mem_filterMap]
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, (h c).1 hc, hx⟩, fun ⟨c, hc, hx⟩ => ⟨c, (h c).2 hc, hx⟩⟩
  have hK : ∀ (Γ₁ : LftCtx) γ, (∃ c ∈ C, c.shorter = some γ ∧ LftDead Γ₁ c.longer) ↔
      (∃ c ∈ C', c.shorter = some γ ∧ LftDead Γ₁ c.longer) := by
    intro Γ₁ γ
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, (h c).1 hc, hx⟩, fun ⟨c, hc, hx⟩ => ⟨c, (h c).2 hc, hx⟩⟩
  unfold LftCtx.extend
  simp only [hC, hK]

/-- `Γ ∪ ({μ^? ≤ η_l | l} ∪ {μ^? ≤ γ_l | l}) = Γ ∪ {μ^? ≤ λ | λ ∈ η⃗ ++ γ⃗}` (Forgettable-Adt). -/
theorem ExtLftCtx.extendC_leEach_union (Γ : ExtLftCtx) (μ : Option Lifetime)
    (ηs γs : List Lifetime) :
    Γ.extendC (LftOptConstraint.leEach μ ηs ∪ LftOptConstraint.leEach μ γs) =
      Γ.extendC (LftOptConstraint.leEach μ (ηs ++ γs)) := by
  have h : ∀ c, c ∈ LftOptConstraint.leEach μ ηs ∪ LftOptConstraint.leEach μ γs ↔
      c ∈ LftOptConstraint.leEach μ (ηs ++ γs) := by
    intro c
    simp [LftOptConstraint.leEach, List.mem_union_iff]
  simp only [ExtLftCtx.extendC, ExtLftCtx.extend, LftCtx.extend_congr_mem _ _ h]

/-- `Γ ∪ ({μ^? ≤ η_l | l} ∪ {}) = Γ ∪ {μ^? ≤ η_l | l}` (Forgettable-Adt binding nothing). -/
theorem ExtLftCtx.extendC_leEach_union_nil (Γ : ExtLftCtx) (μ : Option Lifetime)
    (ηs : List Lifetime) :
    Γ.extendC (LftOptConstraint.leEach μ ηs ∪ LftOptConstraint.leEach μ []) =
      Γ.extendC (LftOptConstraint.leEach μ ηs) := by
  rw [ExtLftCtx.extendC_leEach_union, List.append_nil]

end BorrowCheck.BC

end
