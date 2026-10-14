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

private theorem valid_intersection {Γ Ξ : BC.LftCtx} {α : Option BC.LftVar}
    {A : List Nat} (hΓ : BC.LftValidOrBound Γ α A) (hΞ : BC.LftValidOrBound Ξ α A) :
    BC.LftValidOrBound (liveIntersection Γ Ξ) α A := by
  rcases α with _ | (α | k)
  · trivial
  · exact live_intersection hΓ hΞ
  · exact hΓ

private theorem bc_values_valid_iff {Γ : BC.LftCtx} {τs : List BC.Value} {A : List Nat} :
    BC.Values.AllValidLifetimes Γ τs A ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ A := by
  induction τs with
  | nil => simp [BC.Values.AllValidLifetimes]
  | cons τ τs ih => simp [BC.Values.AllValidLifetimes, ih]

theorem bc_valid_intersection {Γ Ξ : BC.LftCtx} {τ : BC.Value} {A : List Nat}
    (hΓ : τ.AllValidLifetimes Γ A) (hΞ : τ.AllValidLifetimes Ξ A) :
    τ.AllValidLifetimes (liveIntersection Γ Ξ) A := by
  induction τ using BC.Value.induct generalizing A with
  | symbolic => trivial
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      exact ⟨ih₀ hΓ.1 hΞ.1, ih₁ hΓ.2 hΞ.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      exact ⟨valid_intersection hΓ.1 hΞ.1, valid_intersection hΓ.2.1 hΞ.2.1,
        ihp hΓ.2.2.1 hΞ.2.2.1, ihc hΓ.2.2.2.1 hΞ.2.2.2.1,
        ihf hΓ.2.2.2.2 hΞ.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      exact ⟨valid_intersection hΓ.1 hΞ.1, valid_intersection hΓ.2.1 hΞ.2.1,
        ihp hΓ.2.2.1 hΞ.2.2.1, ihf hΓ.2.2.2 hΞ.2.2.2⟩
  | lit l => trivial
  | fnPtr n C τs τ ihs ih =>
      exact ⟨fun α ha => live_intersection (hΓ.1 α ha) (hΞ.1 α ha), hΓ.2.1,
        bc_values_valid_iff.mpr (fun τ' ht => ihs τ' ht
          (bc_values_valid_iff.mp hΓ.2.2.1 τ' ht) (bc_values_valid_iff.mp hΞ.2.2.1 τ' ht)),
        ih hΓ.2.2.2 hΞ.2.2.2⟩
  | var name => trivial
  | tuple τs ih =>
      exact bc_values_valid_iff.mpr (fun τ ht =>
        ih τ ht (bc_values_valid_iff.mp hΓ τ ht) (bc_values_valid_iff.mp hΞ τ ht))
  | mutBorrow α τp τc ihp ihc =>
      exact ⟨valid_intersection hΓ.1 hΞ.1,
        ihp hΓ.2.1 hΞ.2.1, ihc hΓ.2.2 hΞ.2.2⟩
  | shrBorrow α τ ih =>
      exact ⟨valid_intersection hΓ.1 hΞ.1, ih hΓ.2 hΞ.2⟩
  | mutLoan α τ ih =>
      exact ⟨valid_intersection hΓ.1 hΞ.1, ih hΓ.2 hΞ.2⟩
  | shrLoan α τ ih =>
      exact ⟨valid_intersection hΓ.1 hΞ.1, ih hΓ.2 hΞ.2⟩
  | box τ ih => exact ih hΓ hΞ
  | adt T αs τs ih =>
      exact ⟨fun α ha => valid_intersection (hΓ.1 α ha) (hΞ.1 α ha),
        bc_values_valid_iff.mpr (fun τ ht =>
          ih τ ht (bc_values_valid_iff.mp hΓ.2 τ ht) (bc_values_valid_iff.mp hΞ.2 τ ht))⟩
  | cons T n τs vs iht ihv =>
      exact bc_values_valid_iff.mpr (fun v hv =>
        ihv v hv (bc_values_valid_iff.mp hΓ v hv) (bc_values_valid_iff.mp hΞ v hv))
  | bot τ ih => trivial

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
  | deadMutBorrow α τ_p_0 τp τ_c_0 τc =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1,
        bc_valid_intersection hΓ.2.1 hΞ.2.1, bc_valid_intersection hΓ.2.2.1 hΞ.2.2.1,
        bc_valid_intersection hΓ.2.2.2.1 hΞ.2.2.2.1, bc_valid_intersection hΓ.2.2.2.2 hΞ.2.2.2.2⟩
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
  | virtualMutLoan α₀ α v τf τs =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1, var_live_intersection hΓ.2.1 hΞ.2.1,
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
  | deadShrBorrow α τ₀ τ =>
      exact ⟨var_live_intersection hΓ.1 hΞ.1, bc_valid_intersection hΓ.2.1 hΞ.2.1, bc_valid_intersection hΓ.2.2 hΞ.2.2⟩
  | box v => exact runtime_valid_intersection v hΓ hΞ
  | adt T n cons αs τs vs =>
      cases αs with
      | none =>
          exact values_valid_iff.mpr (fun v hv => runtime_valid_intersection v
            (values_valid_iff.mp hΓ v hv) (values_valid_iff.mp hΞ v hv))
      | some αs =>
          exact ⟨fun α ha => var_live_intersection (hΓ.1 α ha) (hΞ.1 α ha),
            fun τ ht => bc_valid_intersection (hΓ.2.1 τ ht) (hΞ.2.1 τ ht),
            values_valid_iff.mpr (fun v hv => runtime_valid_intersection v
              (values_valid_iff.mp hΓ.2.2 v hv) (values_valid_iff.mp hΞ.2.2 v hv))⟩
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
