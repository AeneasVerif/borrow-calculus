module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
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

private theorem var_live_intersection {Γ Ξ : BC.LftCtx} {α : Option Lifetime}
    (hΓ : BC.LftValid Γ α) (hΞ : BC.LftValid Ξ α) :
    BC.LftValid (liveIntersection Γ Ξ) α := by
  rcases α with _ | α
  · exact Or.inl rfl
  · exact BC.LftValid_some.mpr
      (live_intersection (BC.LftValid_some.mp hΓ) (BC.LftValid_some.mp hΞ))


theorem bc_valid_intersection {Γ Ξ : BC.LftCtx} {τ : BC.Ty}
    (hΓ : τ.ValidLifetimes Γ) (hΞ : τ.ValidLifetimes Ξ) :
    τ.ValidLifetimes (liveIntersection Γ Ξ) :=
  BC.Ty.ValidLifetimes.of_both τ (fun _ h₁ h₂ => live_intersection h₁ h₂) hΓ hΞ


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
      exact ⟨runtime_valid_intersection child hΓ.1 hΞ.1,
        bc_valid_intersection hΓ.2.1 hΞ.2.1, bc_valid_intersection hΓ.2.2 hΞ.2.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      exact ⟨live_intersection hΓ.1 hΞ.1, var_live_intersection hΓ.2.1 hΞ.2.1,
        live_intersection hΓ.2.2.1 hΞ.2.2.1, var_live_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
        runtime_valid_intersection c hΓ.2.2.2.2.1 hΞ.2.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.2.1 hΞ.2.2.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.2.2.1 hΞ.2.2.2.2.2.2.1,
        fun t ht => bc_valid_intersection (hΓ.2.2.2.2.2.2.2 t ht) (hΞ.2.2.2.2.2.2.2 t ht)⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      exact ⟨live_intersection hΓ.1 hΞ.1, live_intersection hΓ.2.1 hΞ.2.1,
        live_intersection hΓ.2.2.1 hΞ.2.2.1, var_live_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.1 hΞ.2.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.2.1 hΞ.2.2.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.2.2.1 hΞ.2.2.2.2.2.2.1,
        fun t ht => bc_valid_intersection (hΓ.2.2.2.2.2.2.2 t ht) (hΞ.2.2.2.2.2.2.2 t ht)⟩
  | activatedResLoan α p c β f l =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1, var_live_intersection hΓ.2.1 hΞ.2.1,
        runtime_valid_intersection l hΓ.2.2.1 hΞ.2.2.1,
        bc_valid_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.1 hΞ.2.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.2 hΞ.2.2.2.2.2⟩
  | activatedResBorrow α p β f b =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1, var_live_intersection hΓ.2.1 hΞ.2.1,
        runtime_valid_intersection b hΓ.2.2.1 hΞ.2.2.1,
        bc_valid_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2 hΞ.2.2.2.2⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      exact ⟨live_intersection hΓ.1 hΞ.1, live_intersection hΓ.2.1 hΞ.2.1,
        fun γ hγ => var_live_intersection (hΓ.2.2.1 γ hγ) (hΞ.2.2.1 γ hγ),
        runtime_valid_intersection c hΓ.2.2.2.1 hΞ.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.1 hΞ.2.2.2.2.1,
        fun t ht => bc_valid_intersection (hΓ.2.2.2.2.2 t ht) (hΞ.2.2.2.2.2 t ht)⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      exact ⟨live_intersection hΓ.1 hΞ.1, var_live_intersection hΓ.2.1 hΞ.2.1,
        fun γ hγ => var_live_intersection (hΓ.2.2.1 γ hγ) (hΞ.2.2.1 γ hγ),
        bc_valid_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.1 hΞ.2.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.2.1 hΞ.2.2.2.2.2.1,
        fun t ht => bc_valid_intersection (hΓ.2.2.2.2.2.2 t ht) (hΞ.2.2.2.2.2.2 t ht)⟩
  | lit q l => trivial
  | fnPtr f τs τ_fn τ_fn_0 =>
      exact ⟨fun τ ht => bc_valid_intersection (hΓ.1 τ ht) (hΞ.1 τ ht),
        bc_valid_intersection hΓ.2.1 hΞ.2.1, bc_valid_intersection hΓ.2.2 hΞ.2.2⟩
  | var name v => exact runtime_valid_intersection v hΓ hΞ
  | tuple vs =>
      exact values_valid_iff.mpr (fun v hv => runtime_valid_intersection v
        (values_valid_iff.mp hΓ v hv) (values_valid_iff.mp hΞ v hv))
  | mutLoan vis ℓ α₀ α τf τs =>
      exact ⟨live_intersection hΓ.1 hΞ.1, live_intersection hΓ.2.1 hΞ.2.1,
        bc_valid_intersection hΓ.2.2.1 hΞ.2.2.1,
        fun τ ht => bc_valid_intersection (hΓ.2.2.2 τ ht) (hΞ.2.2.2 τ ht)⟩
  | mutBorrow ℓ α₀ α τp_0 τp v =>
      exact ⟨live_intersection hΓ.1 hΞ.1, var_live_intersection hΓ.2.1 hΞ.2.1,
        bc_valid_intersection hΓ.2.2.1 hΞ.2.2.1,
        bc_valid_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
        runtime_valid_intersection v hΓ.2.2.2.2 hΞ.2.2.2.2⟩
  | deadMutBorrow α τ_p_0 τp τ_c_0 τc ov =>
      cases ov with
      | none =>
          exact ⟨var_live_intersection hΓ.1 hΞ.1,
            bc_valid_intersection hΓ.2.1 hΞ.2.1, bc_valid_intersection hΓ.2.2.1 hΞ.2.2.1,
            bc_valid_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
            bc_valid_intersection hΓ.2.2.2.2 hΞ.2.2.2.2⟩
      | some v =>
          exact ⟨var_live_intersection hΓ.1 hΞ.1,
            bc_valid_intersection hΓ.2.1 hΞ.2.1, bc_valid_intersection hΓ.2.2.1 hΞ.2.2.1,
            bc_valid_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
            bc_valid_intersection hΓ.2.2.2.2.1 hΞ.2.2.2.2.1,
            runtime_valid_intersection v hΓ.2.2.2.2.2 hΞ.2.2.2.2.2⟩
  | cyclicMutLoan vis ℓ Α_c α τf τs =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1,
        fun γ hγ => var_live_intersection (hΓ.2.1 γ hγ) (hΞ.2.1 γ hγ),
        bc_valid_intersection hΓ.2.2.1 hΞ.2.2.1,
        fun τ ht => bc_valid_intersection (hΓ.2.2.2 τ ht) (hΞ.2.2.2 τ ht)⟩
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τp τ_c_0 τc v =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1,
        fun γ hγ => var_live_intersection (hΓ.2.1 γ hγ) (hΞ.2.1 γ hγ),
        bc_valid_intersection hΓ.2.2.1 hΞ.2.2.1, bc_valid_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.1 hΞ.2.2.2.2.1, bc_valid_intersection hΓ.2.2.2.2.2.1 hΞ.2.2.2.2.2.1,
        runtime_valid_intersection v hΓ.2.2.2.2.2.2 hΞ.2.2.2.2.2.2⟩
  | pinnedMutBorrow ℓ α₀ β_c τp_0 τp τc v =>
      exact ⟨live_intersection hΓ.1 hΞ.1, var_live_intersection hΓ.2.1 hΞ.2.1,
        bc_valid_intersection hΓ.2.2.1 hΞ.2.2.1, bc_valid_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
        bc_valid_intersection hΓ.2.2.2.2.1 hΞ.2.2.2.2.1,
        runtime_valid_intersection v hΓ.2.2.2.2.2 hΞ.2.2.2.2.2⟩
  | virtualMutLoan α₀ α v τf τs =>
      exact ⟨live_intersection hΓ.1 hΞ.1, live_intersection hΓ.2.1 hΞ.2.1,
        runtime_valid_intersection v hΓ.2.2.1 hΞ.2.2.1,
        bc_valid_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
        fun τ ht => bc_valid_intersection (hΓ.2.2.2.2 τ ht) (hΞ.2.2.2.2 τ ht)⟩
  | fakeMutLoan α v =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1, runtime_valid_intersection v hΓ.2 hΞ.2⟩
  | shrLoan vis ℓ α v =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1, runtime_valid_intersection v hΓ.2 hΞ.2⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      exact ⟨live_intersection hΓ.1 hΞ.1, bc_valid_intersection hΓ.2.1 hΞ.2.1,
        var_live_intersection hΓ.2.2.1 hΞ.2.2.1, bc_valid_intersection hΓ.2.2.2 hΞ.2.2.2⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          exact ⟨var_live_intersection hΓ.1 hΞ.1, bc_valid_intersection hΓ.2.1 hΞ.2.1,
            bc_valid_intersection hΓ.2.2 hΞ.2.2⟩
      | some v =>
          exact ⟨var_live_intersection hΓ.1 hΞ.1, bc_valid_intersection hΓ.2.1 hΞ.2.1,
            bc_valid_intersection hΓ.2.2.1 hΞ.2.2.1,
            runtime_valid_intersection v hΓ.2.2.2 hΞ.2.2.2⟩
  | box v => exact runtime_valid_intersection v hΓ hΞ
  | adt T n cons αs τs vs ηs ζ φ =>
      cases αs with
      | none =>
          exact ⟨var_live_intersection hΓ.1 hΞ.1,
            values_valid_iff.mpr (fun v hv => runtime_valid_intersection v
              (values_valid_iff.mp hΓ.2 v hv) (values_valid_iff.mp hΞ.2 v hv))⟩
      | some αs =>
          exact ⟨fun α ha => var_live_intersection (hΓ.1 α ha) (hΞ.1 α ha),
            fun τ ht => bc_valid_intersection (hΓ.2.1 τ ht) (hΞ.2.1 τ ht),
            bc_valid_intersection hΓ.2.2.1 hΞ.2.2.1,
            var_live_intersection hΓ.2.2.2.1 hΞ.2.2.2.1,
            values_valid_iff.mpr (fun v hv => runtime_valid_intersection v
              (values_valid_iff.mp hΓ.2.2.2.2 v hv) (values_valid_iff.mp hΞ.2.2.2.2 v hv))⟩
  | variants T n τs vs V =>
      exact ⟨values_valid_iff.mpr (fun v hv => runtime_valid_intersection v
          (values_valid_iff.mp hΓ.1 v hv) (values_valid_iff.mp hΞ.1 v hv)),
        bc_valid_intersection hΓ.2 hΞ.2⟩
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
theorem rename_preserves_validity_of_fixed {Γf Ξ : BC.LftCtx}
    {σ : Lifetime → Lifetime} {v : Value}
    (hfixed : ∀ α ∈ Γf.live, σ α = α)
    (hf : v.AllValidLifetimes Γf) (hv : v.AllValidLifetimes Ξ) :
    (v.substLifetimes σ).AllValidLifetimes Ξ := by
  apply Value.AllValidLifetimes.renameLive (Γ := liveIntersection Γf Ξ) ?_
    (runtime_valid_intersection v hf hv)
  intro α hα
  obtain ⟨hΓ, hΞ⟩ := Finset.mem_inter.mp hα
  rw [hfixed α hΓ]
  exact hΞ

theorem rename_preserves_original_validity {Γ Ξ : BC.LftCtx}
    {σ : Lifetime → Lifetime} {v : Value}
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α)
    (hf : v.AllValidLifetimes Γ.frozenOnly) (hv : v.AllValidLifetimes Ξ) :
    (v.substLifetimes σ).AllValidLifetimes Ξ :=
  rename_preserves_validity_of_fixed hfixed hf hv

end BorrowCheck.LLBCA.Call
