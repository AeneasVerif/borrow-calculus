module

public import BorrowCheck.LLBCA.Proofs.Anchors

/-!
# The context `Env.hctx Γ Ω` of the simulation invariant

Proof-only. Lemmas on the hidden extension `Γ^Ω` (`Env.hctx Γ Ω`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Extending first with the hidden lifetimes of `Ω` does not change `Γ^Ω`: the same live
    lifetimes, frozen lifetimes and constraints. -/
theorem Env.hctx_extend_hidden (Γ : BC.LftCtx) (Ω : Env) :
    Env.hctx (Γ.extend Ω.hidden []) Ω = Env.hctx Γ Ω := by
  have hlive : ∀ x, x ∈ (Γ.extend Ω.hidden []).live ∨ x ∈ Ω.hidden ↔ x ∈ Γ.live ∨ x ∈ Ω.hidden :=
    fun x => by rw [BC.LftCtx.extend_nil_live]; tauto
  apply BC.LftCtx.ext
  · ext x
    simp only [Env.hctx_live, Finset.mem_union, List.mem_toFinset]
    exact hlive x
  · have hf : (Γ.extend Ω.hidden []).frozen = Γ.frozen := by
      simp [BC.LftCtx.extend, BC.LftCtx.kill]
    rw [Env.hctx_frozen, Env.hctx_frozen, Env.frz, Env.frz, hf]
  · ext c
    simp only [Env.mem_hctx_constraints, BC.LftCtx.mem_extend_nil_constraints',
      BC.LftCtx.extend_nil_live]
    tauto

/-- **`Γ^Ω` is idempotent** (`reports/bc3-stage6-classification.md`, F2): the hidden lifetimes are
    already live, the anchor pairs already constraints, and `frz` is a closure. -/
theorem Env.hctx_idem (Γ : BC.LftCtx) (Ω : Env) : Env.hctx (Env.hctx Γ Ω) Ω = Env.hctx Γ Ω := by
  have hlive : ∀ x, x ∈ (Env.hctx Γ Ω).live ∨ x ∈ Ω.hidden ↔ x ∈ Γ.live ∨ x ∈ Ω.hidden :=
    fun x => by
      simp only [Env.hctx_live, Finset.mem_union, List.mem_toFinset]
      tauto
  apply BC.LftCtx.ext
  · ext x
    simp only [Env.hctx_live, Finset.mem_union, List.mem_toFinset]
    tauto
  · ext x
    rw [Env.hctx_frozen, Env.hctx_frozen]
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hx
      · obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hx
        rcases Finset.mem_union.mp hζ with hζ | hζ
        · exact Finset.mem_union_right _ (Env.mem_reach.mpr ⟨ζ, hζ, hr⟩)
        · obtain ⟨ζ₀, hζ₀, hr₀⟩ := Env.mem_reach.mp hζ
          exact Finset.mem_union_right _ (Env.mem_reach.mpr ⟨ζ₀, hζ₀, hr₀.trans hr⟩)
    · intro hx
      exact Finset.mem_union_left _ hx
  · ext c
    simp only [Env.mem_hctx_constraints, Env.hctx_live, Finset.mem_union, List.mem_toFinset]
    tauto

/-- Membership form of `Env.hctx_live` (twin: `Env.hctx_live_iff`). -/
theorem Env.hctx_live_mem_iff (Γ : LftCtx) (Ω : Env) (x : Lifetime) :
    x ∈ (Env.hctx Γ Ω).live ↔ x ∈ Γ.live ∨ x ∈ Ω.hidden := by
  rw [Env.hctx_live, Finset.mem_union, List.mem_toFinset]

/-- `Env.hctx Γ Ω` has the frozen lifetimes of `Γ` (twin: `Env.hctx_frozen`). -/
theorem Env.frozen_subset_hctx (Γ : LftCtx) (Ω : Env) : Γ.frozen ⊆ (Env.hctx Γ Ω).frozen := by
  rw [Env.hctx_frozen]
  exact Finset.subset_union_left

/-- A frozen lifetime of `Env.hctx Γ Ω` is frozen in `Γ` or hidden (twin: `Env.hctx_frozen` with
    `Env.frz_subset_hidden`). -/
theorem Env.mem_hctx_frozen {Γ : LftCtx} {Ω : Env} {x : Lifetime}
    (hx : x ∈ (Env.hctx Γ Ω).frozen) : x ∈ Γ.frozen ∨ x ∈ Ω.hidden := by
  rw [Env.hctx_frozen] at hx
  rcases Finset.mem_union.mp hx with h | h
  · exact .inl h
  · exact .inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h))

/-- Off the hidden lifetimes of `Ω`, `Env.hctx Γ Ω` has the frozen lifetimes of `Γ`. -/
theorem Env.mem_hctx_frozen_of_not_hidden {Γ : LftCtx} {Ω : Env} {x : Lifetime}
    (hx : x ∉ Ω.hidden) : x ∈ (Env.hctx Γ Ω).frozen ↔ x ∈ Γ.frozen :=
  ⟨fun h => (Env.mem_hctx_frozen h).resolve_right hx, fun h => Env.frozen_subset_hctx Γ Ω h⟩


/-- `Env.hctx Γ Ω` derives the constraints of `Γ^Ω` (twin: `BC.Ctx.Le.refl`). -/
theorem Env.hctx_le_hctx (Γ : LftCtx) (Ω : Env) : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω) := by
  exact BC.Ctx.Le.refl _

end BorrowCheck.LLBCA

end
