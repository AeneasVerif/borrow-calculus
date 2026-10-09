module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.PreparationSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewConstruction

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem bc_values_valid_iff {Γ : BC.LftCtx} {τs : List BC.Value} :
    BC.Values.AllValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ := by
  induction τs with
  | nil => simp [BC.Values.AllValidLifetimes]
  | cons τ τs ih => simp [BC.Values.AllValidLifetimes, ih]

private theorem frozen_opt_valid {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftFrozenOpt Γ α) : BC.LftLiveOpt Γ.frozenOnly α := by
  cases α with
  | none => exact h.elim
  | some α => exact h

theorem bc_frozen_valid {Γ : BC.LftCtx} {τ : BC.Value}
    (h : BCValueAllFrozenDeep Γ τ) : τ.AllValidLifetimes Γ.frozenOnly := by
  induction τ using BC.Value.induct with
  | symbolic s l => trivial
  | ifThenElse s left right ihl ihr =>
      simp only [BCValueAllFrozenDeep] at h
      exact ⟨ihl h.1, ihr h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValueAllFrozenDeep] at h
      exact ⟨frozen_opt_valid h.1, frozen_opt_valid h.2.1,
        ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BCValueAllFrozenDeep] at h
      exact ⟨frozen_opt_valid h.1, frozen_opt_valid h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | lit l => trivial
  | var name => trivial
  | tuple τs ih =>
      simp only [BCValueAllFrozenDeep] at h
      exact bc_values_valid_iff.mpr (fun τ ht => ih τ ht (h τ ht))
  | fnPtr τs τ ihs ih =>
      simp only [BCValueAllFrozenDeep] at h
      exact ⟨bc_values_valid_iff.mpr (fun τ' ht => ihs τ' ht (h.1 τ' ht)), ih h.2⟩
  | mutBorrow α τp τc ihp ihc =>
      simp only [BCValueAllFrozenDeep] at h
      exact ⟨frozen_opt_valid h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      simp only [BCValueAllFrozenDeep] at h
      exact ⟨frozen_opt_valid h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at h
      exact ⟨frozen_opt_valid h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at h
      exact ⟨frozen_opt_valid h.1, ih h.2⟩
  | box τ ih =>
      simp only [BCValueAllFrozenDeep] at h
      exact ih h
  | adt T αs τs ih =>
      simp only [BCValueAllFrozenDeep] at h
      exact ⟨fun α ha => frozen_opt_valid (h.1 α ha),
        bc_values_valid_iff.mpr (fun τ ht => ih τ ht (h.2 τ ht))⟩
  | cons T n τs vs iht ihv =>
      simp only [BCValueAllFrozenDeep] at h
      exact bc_values_valid_iff.mpr (fun v hv => ihv v hv (h v hv))
  | bot τ ih => trivial

private theorem frozen_opt_intersection {Γ₀ Γ : BC.LftCtx} {α : Option Lifetime}
    (hf : BC.LftFrozenOpt Γ α) (hv : BC.LftLiveOpt Γ₀.frozenOnly α) :
    BC.LftFrozenOpt Γ₀ α := by
  cases α with
  | none => exact hf.elim
  | some α => exact hv

/-- Ambient strict frozenness excludes empty lifetimes; validity in the
original frozen-only context then recovers the original strict frozen set. -/
theorem bc_frozen_intersection {Γ₀ Γ : BC.LftCtx} {τ : BC.Value}
    (hf : BCValueAllFrozenDeep Γ τ) (hv : τ.AllValidLifetimes Γ₀.frozenOnly) :
    BCValueAllFrozenDeep Γ₀ τ := by
  induction τ using BC.Value.induct with
  | symbolic s l => simp only [BCValueAllFrozenDeep]
  | ifThenElse s left right ihl ihr =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨ihl hf.1 hv.1, ihr hf.2 hv.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨frozen_opt_intersection hf.1 hv.1, frozen_opt_intersection hf.2.1 hv.2.1,
        ihp hf.2.2.1 hv.2.2.1, ihc hf.2.2.2.1 hv.2.2.2.1, ihf hf.2.2.2.2 hv.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨frozen_opt_intersection hf.1 hv.1, frozen_opt_intersection hf.2.1 hv.2.1,
        ihp hf.2.2.1 hv.2.2.1, ihf hf.2.2.2 hv.2.2.2⟩
  | lit l => simp only [BCValueAllFrozenDeep]
  | var name => simp only [BCValueAllFrozenDeep]
  | tuple τs ih =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact fun τ ht => ih τ ht (hf τ ht) (bc_values_valid_iff.mp hv τ ht)
  | fnPtr τs τ ihs ih =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨fun τ' ht => ihs τ' ht (hf.1 τ' ht) (bc_values_valid_iff.mp hv.1 τ' ht),
        ih hf.2 hv.2⟩
  | mutBorrow α τp τc ihp ihc =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨frozen_opt_intersection hf.1 hv.1, ihp hf.2.1 hv.2.1,
        ihc hf.2.2 hv.2.2⟩
  | shrBorrow α τ ih =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | mutLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | shrLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | box τ ih =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ih hf hv
  | adt T αs τs ih =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ⟨fun α ha => frozen_opt_intersection (hf.1 α ha) (hv.1 α ha),
        fun τ ht => ih τ ht (hf.2 τ ht) (bc_values_valid_iff.mp hv.2 τ ht)⟩
  | cons T n τs vs iht ihv =>
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact fun v ht => ihv v ht (hf v ht) (bc_values_valid_iff.mp hv v ht)
  | bot τ ih => simp only [BCValueAllFrozenDeep]

/-- Original opaque provenance for an actual initial-view write, using the
universal validity and frozen guards retained by its real construction. -/
theorem initial_write_var_frozen
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ₀ τ'₀ τ : BC.Value}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hlive : ∀ Ξ, τ₀.AllValidLifetimes Ξ → τ'₀.AllValidLifetimes Ξ)
    (hguard : BCValueAllFrozenDeep Γ τ₀ → BCValueAllFrozenDeep Γ τ'₀)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w},
      Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ'₀ α τ) Ω') :
    ∀ b ∈ Ω'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀ := by
  apply write_var_frozen hvars hr hw
  · intro Q name w hread
    obtain ⟨he, hv⟩ := hread.shrBorrow_eq
    cases hv
  · intro hold
    have hambient := Value.Frozen.mono hf hold
    have hvalid := hlive Γ₀.frozenOnly (bc_frozen_valid hold.2.1)
    exact ⟨hold.1, bc_frozen_intersection (hguard hambient.2.1) hvalid, hold.2.2⟩

theorem initial_write_binding_validity
    {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ'₀ τ : BC.Value}
    (hlive : ∀ Ξ, τ₀.AllValidLifetimes Ξ → τ'₀.AllValidLifetimes Ξ)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ'₀ α τ) Ω') :
    List.Forall₂ (fun p q : Binder × Value =>
      ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) Ω.bindings Ω'.bindings := by
  cases hw with
  | @base root target hl hw he =>
      subst Ω'
      cases hr with
      | @base root' hl' hr =>
          have heq := Option.some.inj (hl'.symm.trans hl)
          subst root'
          have hlocal (Ξ : BC.LftCtx) (hv : root.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) :
              target.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ := by
            have hleaf := hv.read hr.eraseHidden.eraseCyclicSets
            simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets] at hleaf
            have hw' := hw.eraseHidden.eraseCyclicSets
            simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets] at hw'
            exact hv.write hw' ⟨hleaf.1, hlive Ξ hleaf.2.1, hleaf.2.2⟩
          obtain ⟨⟨b, old⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
          change old = root at heq
          subst old
          rw [Env.bindings_update _ _ _ hg]
          apply List.forall₂_iff_get.mpr
          refine ⟨by simp, ?_⟩
          intro i hi hi' Ξ hv
          simp only [List.get_eq_getElem] at hv ⊢
          by_cases heq : i = π.pos
          · subst i
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hg).2] at hv
            exact hlocal Ξ hv
          · simpa [List.getElem_set, Ne.symm heq] using hv

theorem initial_write_support
    {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ'₀ τ : BC.Value}
    (hlive : ∀ Ξ, τ₀.AllValidLifetimes Ξ → τ'₀.AllValidLifetimes Ξ)
    (hfrozen : ∀ Ξ, BCValueAllFrozenDeep Ξ τ₀ → BCValueAllFrozenDeep Ξ τ'₀)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ'₀ α τ) Ω') :
    PreparationSupport Ω Ω' := by
  refine ⟨?_, initial_write_binding_validity hlive hr hw⟩
  intro Γ₀ hvars
  apply write_var_frozen hvars hr hw
  · intro Q name w hread
    obtain ⟨he, hv⟩ := hread.shrBorrow_eq
    cases hv
  · intro hold
    exact ⟨hold.1, hfrozen Γ₀ hold.2.1, hold.2.2⟩

end BorrowCheck.LLBCA.Call
