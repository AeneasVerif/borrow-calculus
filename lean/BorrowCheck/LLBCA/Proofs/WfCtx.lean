module

public import BorrowCheck.LLBCA.Proofs.Anchors

/-!
# The context `Env.wfCtx Γ Ω` of the simulation invariant

Proof-only. `Env.wfCtx Γ Ω` is irreducible: the proofs read it through the lemmas below. Each
lemma also holds of the hidden extension `Γ^Ω` (`Env.hctx`); its docstring names that twin.
`Env.wfCtx_eq_extend` exposes the body `Γ ∪ {hidden(Ω), ∅}`; a proof that uses it depends on the
body.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The body of `Env.wfCtx`. -/
theorem Env.wfCtx_eq_extend (Γ : LftCtx) (Ω : Env) : Env.wfCtx Γ Ω = Γ.extend Ω.hidden [] := by
  unfold Env.wfCtx
  rfl

/-- The hidden lifetimes of `Ω` are live in `Env.wfCtx Γ Ω` (twin: `Env.hctx_live`). -/
theorem Env.wfCtx_live (Γ : LftCtx) (Ω : Env) :
    (Env.wfCtx Γ Ω).live = Γ.live ∪ Ω.hidden.toFinset := by
  ext x
  rw [Env.wfCtx_eq_extend, BC.LftCtx.extend_nil_live, Finset.mem_union, List.mem_toFinset]

/-- Membership form of `Env.wfCtx_live` (twin: `Env.hctx_live_iff`). -/
theorem Env.wfCtx_live_iff (Γ : LftCtx) (Ω : Env) (x : Lifetime) :
    x ∈ (Env.wfCtx Γ Ω).live ↔ x ∈ Γ.live ∨ x ∈ Ω.hidden := by
  rw [Env.wfCtx_live, Finset.mem_union, List.mem_toFinset]

/-- `Env.wfCtx Γ Ω` has the frozen lifetimes of `Γ` (twin: `Env.hctx_frozen`, with `Γ.frozen ⊆`). -/
theorem Env.frozen_subset_wfCtx (Γ : LftCtx) (Ω : Env) : Γ.frozen ⊆ (Env.wfCtx Γ Ω).frozen := by
  rw [Env.wfCtx_eq_extend]
  simp [BC.LftCtx.extend, BC.LftCtx.killSet]

/-- `Env.wfCtx Γ Ω` has no frozen lifetime beyond those of `Γ`. Read off the body
    `Γ ∪ {hidden(Ω), ∅}`: `Γ^Ω` also freezes `frz(Γ, Ω)`. -/
theorem Env.wfCtx_frozen_subset (Γ : LftCtx) (Ω : Env) : (Env.wfCtx Γ Ω).frozen ⊆ Γ.frozen := by
  rw [Env.wfCtx_eq_extend]
  simp [BC.LftCtx.extend, BC.LftCtx.killSet]

/-- A frozen lifetime of `Env.wfCtx Γ Ω` is frozen in `Γ` or hidden (twin: `Env.hctx_frozen` with
    `Env.frz_subset_hidden`). -/
theorem Env.mem_wfCtx_frozen {Γ : LftCtx} {Ω : Env} {x : Lifetime}
    (hx : x ∈ (Env.wfCtx Γ Ω).frozen) : x ∈ Γ.frozen ∨ x ∈ Ω.hidden :=
  .inl (Env.wfCtx_frozen_subset Γ Ω hx)

/-- Off the hidden lifetimes of `Ω`, `Env.wfCtx Γ Ω` has the frozen lifetimes of `Γ`. -/
theorem Env.mem_wfCtx_frozen_of_not_hidden {Γ : LftCtx} {Ω : Env} {x : Lifetime}
    (hx : x ∉ Ω.hidden) : x ∈ (Env.wfCtx Γ Ω).frozen ↔ x ∈ Γ.frozen :=
  ⟨fun h => (Env.mem_wfCtx_frozen h).resolve_right hx, fun h => Env.frozen_subset_wfCtx Γ Ω h⟩

/-- `Γ ∪ {hidden(Ω), ∅}` derives the constraints of `Env.wfCtx Γ Ω` (twin: `Env.extend_le_hctx`). -/
theorem Env.extend_le_wfCtx (Γ : LftCtx) (Ω : Env) :
    BC.Ctx.Le (Γ.extend Ω.hidden []) (Env.wfCtx Γ Ω) := by
  rw [Env.wfCtx_eq_extend]
  exact BC.Ctx.Le.refl _

/-- `Env.wfCtx Γ Ω` derives the constraints of `Γ^Ω` (twin: `BC.Ctx.Le.refl`). -/
theorem Env.wfCtx_le_hctx (Γ : LftCtx) (Ω : Env) : BC.Ctx.Le (Env.wfCtx Γ Ω) (Env.hctx Γ Ω) := by
  rw [Env.wfCtx_eq_extend]
  exact Env.extend_le_hctx Γ Ω

/-- Validity only reads the live lifetimes (twin: `Value.AllValidLifetimes.hctx_iff`). -/
theorem Value.AllValidLifetimes.wfCtx_iff {Γ : LftCtx} {Ω : Env} {v : Value} :
    v.AllValidLifetimes (Env.wfCtx Γ Ω) ↔ v.AllValidLifetimes (Γ.extend Ω.hidden []) := by
  rw [Env.wfCtx_eq_extend]

/-- `Env.wfCtx Γ Ω` depends on `Ω` only through `Γ^Ω` (twin: trivial). -/
theorem Env.wfCtx_congr {Γ : LftCtx} {Ω₁ Ω₂ : Env} (h : Env.hctx Γ Ω₁ = Env.hctx Γ Ω₂) :
    Env.wfCtx Γ Ω₁ = Env.wfCtx Γ Ω₂ := by
  have hl := congrArg BC.LftCtx.live h
  simp only [Env.hctx_live] at hl
  rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend]
  simp only [BC.LftCtx.extend, hl]

/-- `Env.wfCtx Γ Ω` only depends on the hidden lifetimes of `Ω`. Read off the body
    `Γ ∪ {hidden(Ω), ∅}`: `Γ^Ω` also depends on the anchors (use `Env.wfCtx_congr`). -/
theorem Env.wfCtx_congr_hidden (Γ : LftCtx) {Ω₁ Ω₂ : Env} (h : ∀ a, a ∈ Ω₁.hidden ↔ a ∈ Ω₂.hidden) :
    Env.wfCtx Γ Ω₁ = Env.wfCtx Γ Ω₂ := by
  have hX : Ω₁.hidden.toFinset = Ω₂.hidden.toFinset := by
    ext a
    simp only [List.mem_toFinset]
    exact h a
  rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend]
  simp only [BC.LftCtx.extend, hX]

end BorrowCheck.LLBCA

end
