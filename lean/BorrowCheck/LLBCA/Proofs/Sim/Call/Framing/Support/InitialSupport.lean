module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.PreparationSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem bc_values_valid_iff {Γ : BC.LftCtx} {τs : List BC.Value} :
    BC.Values.AllValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ := by
  induction τs with
  | nil => simp [BC.Values.AllValidLifetimes]
  | cons τ τs ih => simp [BC.Values.AllValidLifetimes, ih]

private theorem frozen_opt_valid {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (hlc : BC.LftVar.Closed α) (h : LftFrozenOrBound Γ α) :
    BC.LftLiveOpt Γ.frozenOnly α := by
  rcases α with _ | (α | b)
  · exact h.elim
  · exact h
  · exact hlc

/-- Frozen lifetimes are valid in the frozen-only context; bound ones are valid
    because the type is locally closed. -/
private theorem bc_frozen_valid_core :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, τ.ClosedIn [] → BCValueAllFrozenDeep Γ τ →
      τ.AllValidLifetimes Γ.frozenOnly := by
  intro τ
  induction τ using BC.Value.induct_open with
  | symbolic s l => intro Γ hlc h; rw [BC.Value.AllValidLifetimes]; trivial
  | ifThenElse s left right ihl ihr =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact ⟨ihl hlc.1 h.1, ihr hlc.2 h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact ⟨frozen_opt_valid hlc.1 h.1, frozen_opt_valid hlc.2.2.2.1 h.2.1,
        ihp hlc.2.1 h.2.2.1, ihc hlc.2.2.1 h.2.2.2.1, ihf hlc.2.2.2.2 h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact ⟨frozen_opt_valid hlc.1 h.1, frozen_opt_valid hlc.2.2.1 h.2.1,
        ihp hlc.2.1 h.2.2.1, ihf hlc.2.2.2 h.2.2.2⟩
  | lit l => intro Γ hlc h; rw [BC.Value.AllValidLifetimes]; trivial
  | var name => intro Γ hlc h; rw [BC.Value.AllValidLifetimes]; trivial
  | tuple τs ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact bc_values_valid_iff.mpr (fun τ ht => ih τ ht (hlc τ ht) (h τ ht))
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ hlc h
      simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hlc
      simp only [BCValueAllFrozenDeep] at h
      obtain ⟨βs, hβlen, hβnd, hβout⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
        (Γ.frozenOnly.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) n
      have hβ : BC.Fresh n βs
          (Γ.frozenOnly.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) :=
        ⟨hβlen, hβnd, Finset.eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨hxβ, hxX⟩ := Finset.mem_inter.mp hx
          exact hβout x (List.mem_toFinset.mp hxβ) hxX⟩
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (βs.map some)
      have hlive : ∀ α, BC.LftLive (BC.LftCtx.freezeWith Γ βs).frozenOnly α →
          BC.LftLive (Γ.frozenOnly.addLives βs) α := by
        intro α hα
        rcases Finset.mem_union.mp hα with hα | hα
        · exact BC.LftLive.addLives_iff.mpr (Or.inl hα)
        · exact BC.LftLive.addLives_iff.mpr (Or.inr (List.mem_toFinset.mp hα))
      have hmono : ∀ X : BC.Value,
          X.AllValidLifetimes (BC.LftCtx.freezeWith Γ βs).frozenOnly →
          X.AllValidLifetimes (Γ.frozenOnly.addLives βs) := fun X hX =>
        BC.Value.AllValidLifetimes.of_both X (fun α h₁ _ => hlive α h₁) hX hX
      have hopt : ∀ x : Option BC.LftVar, BC.LftVar.ClosedIn [n] x →
          (∀ a ∈ BC.LftVar.freeLifetimes x, a ∈ Γ.frozen) →
          BC.LftLiveOpt (Γ.frozenOnly.addLives βs) (x.bind (BC.LftVar.openLft 0 (βs.map some))) := by
        intro x hx hfx
        have hc : BC.LftVar.ClosedIn []
            (x.bind (BC.LftVar.openLft 0 (βs.map some))) :=
          BC.LftVar.closedIn_openLft (A := []) hβlen hx
        rcases hy : x.bind (BC.LftVar.openLft 0 (βs.map some)) with _ | ⟨y⟩ | b
        · trivial
        · have hmem : y ∈ BC.LftVar.freeLifetimes (x.bind (BC.LftVar.openLft 0 (βs.map some))) := by
            rw [hy]; simp
          rcases BC.LftVar.freeLifetimes_bind_openLft hmem with hy' | hy'
          · exact BC.LftLive.addLives_iff.mpr (Or.inl (hfx y hy'))
          · exact BC.LftLive.addLives_iff.mpr (Or.inr hy')
        · rw [hy] at hc
          exact (BorrowCheck.BC.LftVar.LC_nil_iff.mp hc b rfl).elim
      refine BC.Value.AllValidLifetimes.fnPtr_intro hβ ⟨?_, ?_, ?_⟩
      · intro c hc
        simp only [BorrowCheck.BC.LftVarConstraint.openBody,
          BorrowCheck.BC.LftVarConstraint.openLft, List.mem_map] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        exact ⟨hopt _ (hlc.1 c₀ hc₀).1 (fun a ha => h.1 a
            (BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl ha⟩)),
          hopt _ (hlc.1 c₀ hc₀).2 (fun a ha => h.1 a
            (BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr ha⟩))⟩
      · rw [BorrowCheck.BC.Values.allValid_iff]
        intro σ' hσ'
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
        exact hmono _ (ihτs σ hσ (BC.Value.closed_openBody hβlen (hlc.2.1 σ hσ))
          (BCValueAllFrozenDeep.openLft σ 0 (h.2.1 σ hσ)))
      · exact hmono _ (ihτ (BC.Value.closed_openBody hβlen hlc.2.2)
          (BCValueAllFrozenDeep.openLft τ 0 h.2.2))
  | mutBorrow α τp τc ihp ihc =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact ⟨frozen_opt_valid hlc.1 h.1, ihp hlc.2.1 h.2.1, ihc hlc.2.2 h.2.2⟩
  | shrBorrow α τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact ⟨frozen_opt_valid hlc.1 h.1, ih hlc.2 h.2⟩
  | mutLoan α τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact ⟨frozen_opt_valid hlc.1 h.1, ih hlc.2 h.2⟩
  | shrLoan α τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact ⟨frozen_opt_valid hlc.1 h.1, ih hlc.2 h.2⟩
  | box τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact ih hlc h
  | adt T αs τs ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact ⟨fun α ha => frozen_opt_valid (hlc.1 α ha) (h.1 α ha),
        bc_values_valid_iff.mpr (fun τ ht => ih τ ht (hlc.2 τ ht) (h.2 τ ht))⟩
  | cons T n τs vs iht ihv =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hlc
      rw [BC.Value.AllValidLifetimes]
      exact bc_values_valid_iff.mpr (fun v hv => ihv v hv (hlc.2 v hv) (h v hv))
  | bot τ ih => intro Γ hlc h; rw [BC.Value.AllValidLifetimes]; trivial

theorem bc_frozen_valid {Γ : BC.LftCtx} {τ : BC.Value}
    (hlc : τ.Closed) (h : BCValueAllFrozenDeep Γ τ) : τ.AllValidLifetimes Γ.frozenOnly :=
  bc_frozen_valid_core τ hlc h

private theorem frozen_opt_intersection {Γ₀ Γ : BC.LftCtx} {α : Option BC.LftVar} (hf : LftFrozenOrBound Γ α) (hv : BC.LftLiveOpt Γ₀.frozenOnly α) :
    LftFrozenOrBound Γ₀ α := by
  rcases α with _ | (α | b)
  · exact hf.elim
  · exact hv
  · trivial

/-- Ambient strict frozenness excludes empty lifetimes; validity in the
original frozen-only context then recovers the original strict frozen set. -/
private theorem bc_frozen_intersection_core :
    ∀ (τ : BC.Value) {Γ₀ Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ →
      τ.AllValidLifetimes Γ₀.frozenOnly → BCValueAllFrozenDeep Γ₀ τ := by
  intro τ
  induction τ using BC.Value.induct_open with
  | symbolic s l => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]
  | ifThenElse s left right ihl ihr =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes] at hv
      exact ⟨ihl hf.1 hv.1, ihr hf.2 hv.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes] at hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, frozen_opt_intersection hf.2.1 hv.2.1,
        ihp hf.2.2.1 hv.2.2.1, ihc hf.2.2.2.1 hv.2.2.2.1, ihf hf.2.2.2.2 hv.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes] at hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, frozen_opt_intersection hf.2.1 hv.2.1,
        ihp hf.2.2.1 hv.2.2.1, ihf hf.2.2.2 hv.2.2.2⟩
  | lit l => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]
  | var name => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]
  | tuple τs ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes, bc_values_valid_iff] at hv
      exact fun τ hτ => ih τ hτ (hf τ hτ) (hv τ hτ)
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      obtain ⟨βs, hβlen, hβnd, hβout⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
        (BC.Value.fnPtr n C τs τ).allLifetimes n
      obtain ⟨hC, hτs, hτ⟩ := BC.Value.AllValidLifetimes.fnPtr_at hv hβlen
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (βs.map some)
      have hlive : ∀ α, BC.LftLive (Γ₀.frozenOnly.addLives βs) α →
          BC.LftLive (BC.LftCtx.freezeWith Γ₀ βs).frozenOnly α := by
        intro α hα
        rcases BC.LftLive.addLives_iff.mp hα with hα | hα
        · exact Finset.mem_union_left _ hα
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hα)
      have hmono : ∀ X : BC.Value, X.AllValidLifetimes (Γ₀.frozenOnly.addLives βs) →
          X.AllValidLifetimes (BC.LftCtx.freezeWith Γ₀ βs).frozenOnly := fun X hX =>
        BC.Value.AllValidLifetimes.of_both X (fun α h₁ _ => hlive α h₁) hX hX
      have hfreshτ : ∀ σ ∈ τ :: τs, ∀ β ∈ βs, β ∉ σ.allLifetimes := by
        intro σ hσ β hβ hm
        refine hβout β hβ ?_
        simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union]
        rcases List.mem_cons.mp hσ with rfl | hσ
        · exact Or.inr hm
        · exact Or.inl (Or.inr (BorrowCheck.BC.Values.mem_foldl_allLifetimes hσ hm))
      refine ⟨fun α hα => ?_, fun σ hσ => ?_, ?_⟩
      · obtain ⟨c, hc, hαc⟩ := BorrowCheck.BC.LftVarConstraint.mem_lifetimes_iff.mp hα
        have hc' : (⟨c.shorter.bind (BC.LftVar.openLft 0 (βs.map some)),
            c.longer.bind (BC.LftVar.openLft 0 (βs.map some))⟩ : BC.LftVarConstraint) ∈
            BC.LftVarConstraint.openBody (βs.map some) C :=
          List.mem_map.mpr ⟨c, hc, rfl⟩
        have hαβ : α ∉ βs := fun h => hβout α h (by
          simp only [BorrowCheck.BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inl (Or.inl hα))
        have hl : BC.LftLive (Γ₀.frozenOnly.addLives βs) α := by
          rcases hαc with hαc | hαc
          · rw [BorrowCheck.BC.LftVar.mem_freeLifetimes] at hαc
            have := (hC _ hc').1
            simp only [hαc, Option.bind_some, BorrowCheck.BC.LftVar.openLft] at this
            exact this
          · rw [BorrowCheck.BC.LftVar.mem_freeLifetimes] at hαc
            have := (hC _ hc').2
            simp only [hαc, Option.bind_some, BorrowCheck.BC.LftVar.openLft] at this
            exact this
        rcases BC.LftLive.addLives_iff.mp hl with hl | hl
        · exact hl
        · exact (hαβ hl).elim
      · have hv' := (BorrowCheck.BC.Values.allValid_iff.mp hτs) _ (List.mem_map_of_mem hσ)
        exact BCValueAllFrozenDeep.of_openLft σ 0 (hfreshτ σ (List.mem_cons_of_mem _ hσ))
          (ihτs σ hσ (BCValueAllFrozenDeep.openLft σ 0 (hf.2.1 σ hσ)) (hmono _ hv'))
      · exact BCValueAllFrozenDeep.of_openLft τ 0 (hfreshτ τ List.mem_cons_self)
          (ihτ (BCValueAllFrozenDeep.openLft τ 0 hf.2.2) (hmono _ hτ))
  | mutBorrow α τp τc ihp ihc =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes] at hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ihp hf.2.1 hv.2.1, ihc hf.2.2 hv.2.2⟩
  | shrBorrow α τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes] at hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | mutLoan α τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes] at hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | shrLoan α τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes] at hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | box τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes] at hv
      exact ih hf hv
  | adt T αs τs ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes, bc_values_valid_iff] at hv
      exact ⟨fun α ha => frozen_opt_intersection (hf.1 α ha) (hv.1 α ha),
        fun τ hτ => ih τ hτ (hf.2 τ hτ) (hv.2 τ hτ)⟩
  | cons T n τs vs iht ihv =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes, bc_values_valid_iff] at hv
      exact fun v hv' => ihv v hv' (hf v hv') (hv v hv')
  | bot τ ih => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]

theorem bc_frozen_intersection {Γ₀ Γ : BC.LftCtx} {τ : BC.Value}
    (hf : BCValueAllFrozenDeep Γ τ) (hv : τ.AllValidLifetimes Γ₀.frozenOnly) :
    BCValueAllFrozenDeep Γ₀ τ :=
  bc_frozen_intersection_core τ hf hv

/-- Original opaque provenance for an actual initial-view write, using the
universal validity and frozen guards retained by its real construction. -/
theorem initial_write_var_frozen
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ₀ τ'₀ τ : BC.Value}
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hlc : τ₀.ClosedIn [])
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
    have hvalid := hlive Γ₀.frozenOnly (bc_frozen_valid hlc hold.2.1)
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
