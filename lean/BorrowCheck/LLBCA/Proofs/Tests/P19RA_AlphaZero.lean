/- Scratch (never imported, never committed). Refuter A of reports/p19-proposal-A.md,
   attack 1 (initial lifetimes `α₀`), see reports/p19-refute-A.md §1.

   In R2, the inner current `c = S⟨SB ℓ η τ₀ η τ⟩_[η]` holds a shared borrow whose
   shared loan `SL ℓ η` lies outside `c` (one-field `S`). Proposal A leaves `η` hidden
   (it renames only the ghost witness `g`). At the death of `α'` the moved value `w` must land
   on `τ'_f = S{&x u32}`, so its shared borrow needs a BC lifetime `α ≥ x`.

   Local well-formedness (`Value.WellFormed`, `.shrBorrow`: `α ≤ α₀`) and `sbToSl`
   (`α₀ ≤ β_SL`, with `β_SL = η` untouched) then force `x ≤ η`, impossible for a live
   `x ≠ η` when `η` is unconstrained (`hidden_wf` point 1). Whatever annotations `reannot`
   picks for the shared borrow of `w`, the give-back is not derivable from a well-formed
   state. -/
import BorrowCheck.LLBCA.WellFormed

open BorrowCheck BorrowCheck.BC

namespace P19RA

/-- Below an unconstrained live lifetime `η` there is only `η` itself and dead lifetimes. -/
theorem le_unconstrained {Γ : BC.LftCtx} {η : Lifetime}
    (hη : ∀ c ∈ Γ.constraints, c.longer ≠ η) {a b : Option Lifetime}
    (h : LftLe Γ a b) : b = some η → a = some η ∨ LftDead Γ a := by
  induction h with
  | refl heq => intro hb; exact Or.inl (heq ▸ hb)
  | assum hc =>
      intro hb
      cases hb
      exact absurd rfl (hη _ hc)
  | trans h₁ _ ih₁ ih₂ =>
      intro hb
      rcases ih₂ hb with hb' | hd
      · exact ih₁ hb'
      · exact Or.inr (LftDead.leDead hd h₁)
  | deadLe hd => intro _; exact Or.inr hd

/-- The shared borrow of the moved value cannot be typed at `&x` for a live `x ≠ η`. -/
theorem no_landing {Γ : BC.LftCtx} {η x α₀ : Lifetime} {α : Option Lifetime}
    (hη : ∀ c ∈ Γ.constraints, c.longer ≠ η)
    (hx : x ∈ Γ.live) (hxη : x ≠ η)
    -- `Value.WellFormed`, `.shrBorrow`
    (hwf : LftLe Γ α (some α₀))
    -- `Env.WellFormed.sbToSl`, the shared loan keeping its lifetime `η`
    (hsl : LftLe Γ (some α₀) (some η))
    -- `Subtype-SharedBorrow` towards `&x u32` (the landing on `τ'_f = S{&x u32}`)
    (hland : LftLe Γ (some x) α) : False := by
  have h := le_unconstrained hη (LftLe.trans hland (LftLe.trans hwf hsl)) rfl
  rcases h with h | h
  · exact hxη (Option.some.inj h)
  · cases h with
    | mem hn => exact hn hx

/-- The local well-formedness clause used above, read off the Lean definition. -/
example (D : BC.DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) (Α : BC.LftSet)
    (ℓ : LLBCA.LoanId) (α₀ : Lifetime) (τ₀ τ : BC.Value) (α : Option Lifetime) (b : Bool)
    (h : LLBCA.Value.WellFormed D Δ Γ Α (.shrBorrow ℓ α₀ τ₀ α τ) b) :
    LftLe Γ.toLftCtx α (some α₀) := by
  simp only [LLBCA.Value.WellFormed] at h
  exact h.1

end P19RA
