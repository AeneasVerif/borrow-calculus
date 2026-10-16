module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A proof-local context used only for the structural validity predicate. -/
def liveIntersection (Γ Ξ : BC.LftCtx) : BC.LftCtx where
  live := Γ.live ∩ Ξ.live
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

private theorem live_intersection {Γ Ξ : BC.LftCtx} {α : Lifetime}
    (hΓ : BC.LftLive Γ α) (hΞ : BC.LftLive Ξ α) :
    BC.LftLive (liveIntersection Γ Ξ) α := Finset.mem_inter.mpr ⟨hΓ, hΞ⟩

private theorem var_live_intersection {Γ Ξ : BC.LftCtx} {α : Option BC.LftVar}
    (hΓ : BC.LftLiveOpt Γ α) (hΞ : BC.LftLiveOpt Ξ α) :
    BC.LftLiveOpt (liveIntersection Γ Ξ) α := by
  rcases α with _ | (α | k)
  · trivial
  · exact live_intersection hΓ hΞ
  · exact hΓ.elim


private theorem bc_values_valid_iff {Γ : BC.LftCtx} {τs : List BC.Value} :
    BC.Values.AllValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ := by
  induction τs with
  | nil => simp [BC.Values.AllValidLifetimes]
  | cons τ τs ih => simp [BC.Values.AllValidLifetimes, ih]


private theorem values_valid_iff {Γ : BC.LftCtx} {vs : List Value} :
    Values.AllValidLifetimes Γ vs ↔ ∀ v ∈ vs, v.AllValidLifetimes Γ := by
  induction vs with
  | nil => simp [Values.AllValidLifetimes]
  | cons v vs ih => simp [Values.AllValidLifetimes, ih]

theorem runtime_valid_intersection {Γ Ξ : BC.LftCtx} (v : Value)
    (hΓ : v.AllValidLifetimes Γ) (hΞ : v.AllValidLifetimes Ξ) :
    v.AllValidLifetimes (liveIntersection Γ Ξ) := by
  cases v with
  | ifThenElse s b child τ_i_0 τ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | activatedResLoan α p c β f l =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | activatedResBorrow α p β f b =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | lit q l => trivial
  | fnPtr f τs τ_fn τ_fn_0 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | var name v => exact runtime_valid_intersection v hΓ hΞ
  | tuple vs =>
      exact values_valid_iff.mpr (fun v hv => runtime_valid_intersection v
        (values_valid_iff.mp hΓ v hv) (values_valid_iff.mp hΞ v hv))
  | mutLoan vis ℓ α₀ α τf τs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | mutBorrow ℓ α₀ α τp_0 τp v =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | deadMutBorrow α τ_p_0 τp τ_c_0 τc =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicMutLoan vis ℓ Α_c α τf τs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τp τ_c_0 τc v =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | virtualMutLoan α₀ α v τf τs =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | fakeMutLoan α v =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1, runtime_valid_intersection v hΓ.2 hΞ.2⟩
  | shrLoan vis ℓ α v =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1, runtime_valid_intersection v hΓ.2 hΞ.2⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | deadShrBorrow α τ₀ τ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | box v => exact runtime_valid_intersection v hΓ hΞ
  | adt T n cons αs τs vs =>
      cases αs with
      | none =>
          exact values_valid_iff.mpr (fun v hv => runtime_valid_intersection v
            (values_valid_iff.mp hΓ v hv) (values_valid_iff.mp hΞ v hv))
      | some αs =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | bot v τ =>
      cases v with
      | none => trivial
      | some v => exact runtime_valid_intersection v hΓ hΞ
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

/-- Frozen caller runtime names are fixed, while unconstrained bottom layout
names may still change. Validity in any original context is preserved. -/
theorem rename_preserves_original_validity {Γ Ξ : BC.LftCtx}
    {σ : Lifetime → Lifetime} {v : Value}
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α)
    (hf : v.AllValidLifetimes Γ.frozenOnly) (hv : v.AllValidLifetimes Ξ) :
    (v.substLifetimes σ).AllValidLifetimes Ξ := by
  apply Value.AllValidLifetimes.renameLive (Γ := liveIntersection Γ.frozenOnly Ξ) ?_
    (runtime_valid_intersection v hf hv)
  intro α hα
  obtain ⟨hΓ, hΞ⟩ := Finset.mem_inter.mp hα
  rw [hfixed α hΓ]
  exact hΞ

end BorrowCheck.LLBCA.Call
