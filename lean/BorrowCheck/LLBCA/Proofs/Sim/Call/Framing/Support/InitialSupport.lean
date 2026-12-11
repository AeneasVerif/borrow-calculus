module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.PreparationSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem frozen_opt_valid {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (hlc : BC.LftVar.Closed α) (h : BC.LftFrozenOpt Γ (BC.LftVar.toFree? α)) :
    BC.LftValidV Γ.frozenOnly α := by
  rw [← BC.LftVar.ofOpt_toFree?_of_closed hlc, BC.LftValidV_ofOpt]
  cases hα : BC.LftVar.toFree? α with
  | none => exact Or.inl rfl
  | some a =>
      rw [hα] at h
      exact BC.LftValid_some.mpr h

private theorem frozenOnly_lifetimes_subset (Γ : BC.LftCtx) :
    Γ.frozenOnly.lifetimes ⊆ Γ.lifetimes := by
  intro x hx
  simp only [BC.LftCtx.lifetimes, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inr hx
  · exact Or.inr hx

/-- The opened constraints of a deep-frozen function pointer are valid in the
    frozen-only context extended with the opening lifetimes. -/
private theorem allValid_of_frozen {Γ : BC.LftCtx} {βs : List Lifetime}
    {C : List BC.LftVarConstraint} (hC : BC.LftVarConstraint.Closed C)
    (hfz : ∀ α ∈ BC.LftVarConstraint.lifetimes C, α ∈ (Γ.addFrozen βs).frozen) :
    BC.LftVarConstraint.AllValid (Γ.frozenOnly.addLives βs) C := by
  have hlive : ∀ (c : BC.LftVarConstraint), c ∈ C → ∀ (x : Option BC.LftVar) (a : Option Lifetime),
      (x = c.shorter ∨ x = c.longer) → x = (a >>= fun y => pure (BC.LftVar.free y)) →
      BC.LftValid (Γ.frozenOnly.addLives βs) a := by
    intro c hc x a hx ha
    cases a with
    | none => exact Or.inl rfl
    | some y =>
        have hy : y ∈ BC.LftVarConstraint.lifetimes C := by
          refine BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, ?_⟩
          rcases hx with rfl | rfl
          · left; rw [ha]; simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
          · right; rw [ha]; simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
        have := hfz y hy
        simp only [BC.LftCtx.addFrozen, Finset.mem_union, List.mem_toFinset] at this
        exact (BC.LftValid_some.mpr ((BC.LftLive.addLives_iff (Γ := Γ.frozenOnly)).mpr this))
  intro c hc
  obtain ⟨a, ha⟩ := BC.LftVar.exists_monadLift_of_closed (hC c hc).1
  obtain ⟨b, hb⟩ := BC.LftVar.exists_monadLift_of_closed (hC c hc).2
  refine ⟨a, b, ?_, hlive c hc _ a (Or.inl rfl) ha, hlive c hc _ b (Or.inr rfl) hb⟩
  cases c
  simp only at ha hb
  rw [ha, hb]

/-- Frozen lifetimes are valid in the frozen-only context; bound ones are valid
    because the type is locally closed. -/
private theorem bc_frozen_valid_core :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx}, τ.ClosedIn [] → BCValueAllFrozenDeep Γ τ →
      τ.ValidLifetimes Γ.frozenOnly := by
  intro τ
  induction τ using BC.Ty.induct_open with
  | symbolic s l => intro Γ hlc h; exact BC.Ty.ValidLifetimes_symbolic.mpr trivial
  | ifThenElse s left right ihl ihr =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn] at hlc
      exact BC.Ty.ValidLifetimes_ifThenElse.mpr ⟨ihl hlc.1 h.1, ihr hlc.2 h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn] at hlc
      exact BC.Ty.ValidLifetimes_resLoan.mpr ⟨frozen_opt_valid hlc.1 h.1,
        frozen_opt_valid hlc.2.2.2.1 h.2.1, ihp hlc.2.1 h.2.2.1, ihc hlc.2.2.1 h.2.2.2.1,
        ihf hlc.2.2.2.2 h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn] at hlc
      exact BC.Ty.ValidLifetimes_resBorrow.mpr ⟨frozen_opt_valid hlc.1 h.1,
        frozen_opt_valid hlc.2.2.1 h.2.1, ihp hlc.2.1 h.2.2.1, ihf hlc.2.2.2 h.2.2.2⟩
  | lit l => intro Γ hlc h; exact BC.Ty.ValidLifetimes_lit.mpr trivial
  | var name => intro Γ hlc h; exact BC.Ty.ValidLifetimes_var.mpr trivial
  | tuple τs ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn, BC.Tys.LC_iff] at hlc
      exact BC.Ty.ValidLifetimes_tuple.mpr (fun τ ht => ih τ ht (hlc τ ht) (h τ ht))
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ hlc h
      simp only [BC.Ty.ClosedIn, BC.Tys.LC_iff] at hlc
      simp only [BCValueAllFrozenDeep] at h
      obtain ⟨βs, C_o, hβ, hCo, hfz, hτs, hτ⟩ := h
      have hC := (BC.LftVarConstraint.openFree_of_openBody_eq hCo).1
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (βs.map some)
      have hmono : ∀ X : BC.Ty,
          X.ValidLifetimes (Γ.addFrozen βs).frozenOnly →
          X.ValidLifetimes (Γ.frozenOnly.addLives βs) := fun X hX =>
        BC.Ty.ValidLifetimes.of_both X (fun α h₁ _ => by
          simp only [BC.LftLive, BC.LftCtx.frozenOnly, BC.LftCtx.addFrozen, Finset.mem_union,
            List.mem_toFinset] at h₁
          exact BC.LftLive.addLives_iff.mpr h₁) hX hX
      refine BC.Ty.ValidLifetimes.fnPtr_intro
        (hβ.mono (Finset.union_subset_union (frozenOnly_lifetimes_subset Γ) subset_rfl))
        ⟨allValid_of_frozen hC hfz, ?_, ?_⟩
      · rw [BorrowCheck.BC.Tys.allValid_iff]
        intro σ' hσ'
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
        exact hmono _ (ihτs σ hσ (BC.Ty.closed_openBody hβ.1 (hlc.2.1 σ hσ)) (hτs σ hσ))
      · exact hmono _ (ihτ (BC.Ty.closed_openBody hβ.1 hlc.2.2) hτ)
  | mutBorrow α τp τc ihp ihc =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn] at hlc
      exact BC.Ty.ValidLifetimes_mutBorrow.mpr
        ⟨frozen_opt_valid hlc.1 h.1, ihp hlc.2.1 h.2.1, ihc hlc.2.2 h.2.2⟩
  | shrBorrow α τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn] at hlc
      exact BC.Ty.ValidLifetimes_shrBorrow.mpr ⟨frozen_opt_valid hlc.1 h.1, ih hlc.2 h.2⟩
  | mutLoan α τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn] at hlc
      exact BC.Ty.ValidLifetimes_mutLoan.mpr ⟨frozen_opt_valid hlc.1 h.1, ih hlc.2 h.2⟩
  | shrLoan α τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn] at hlc
      exact BC.Ty.ValidLifetimes_shrLoan.mpr ⟨frozen_opt_valid hlc.1 h.1, ih hlc.2 h.2⟩
  | box τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn] at hlc
      exact BC.Ty.ValidLifetimes_box.mpr (ih hlc h)
  | adt T αs τs ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn, BC.Tys.LC_iff] at hlc
      exact BC.Ty.ValidLifetimes_adt.mpr ⟨fun α ha => frozen_opt_valid (hlc.1 α ha) (h.1 α ha),
        fun τ ht => ih τ ht (hlc.2 τ ht) (h.2 τ ht)⟩
  | cons T n τs vs iht ihv =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn, BC.Tys.LC_iff] at hlc
      exact BC.Ty.ValidLifetimes_cons.mpr (fun v hv => ihv v hv (hlc.2 v hv) (h v hv))
  | bot τ ih => intro Γ hlc h; exact BC.Ty.ValidLifetimes_bot.mpr trivial
  | variants T τs V iht ihV =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Ty.ClosedIn, BC.Tys.LC_iff, BC.Variants.LC_iff] at hlc
      exact BC.Ty.ValidLifetimes_variants.mpr
        (fun υs hυs υ hυ => ihV υs hυs υ hυ (hlc.2 υs hυs υ hυ) (h υs hυs υ hυ))

theorem bc_frozen_valid {Γ : BC.LftCtx} {τ : BC.Ty}
    (hlc : τ.Closed) (h : BCValueAllFrozenDeep Γ τ) : τ.ValidLifetimes Γ.frozenOnly :=
  bc_frozen_valid_core τ hlc h

private theorem frozen_opt_intersection {Γ₀ Γ : BC.LftCtx} {α : Option BC.LftVar}
    (hf : BC.LftFrozenOpt Γ (BC.LftVar.toFree? α)) (hv : BC.LftValidV Γ₀.frozenOnly α) :
    BC.LftFrozenOpt Γ₀ (BC.LftVar.toFree? α) := by
  rcases α with _ | (a | b)
  · exact hf.elim
  · exact BC.LftValidV_free.mp hv
  · exact hf.elim

/-- Ambient strict frozenness excludes empty lifetimes; validity in the
original frozen-only context then recovers the original strict frozen set. -/
private theorem bc_frozen_intersection_core :
    ∀ (τ : BC.Ty) {Γ₀ Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ →
      τ.ValidLifetimes Γ₀.frozenOnly → BCValueAllFrozenDeep Γ₀ τ := by
  intro τ
  induction τ using BC.Ty.induct_open with
  | symbolic s l => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]
  | ifThenElse s left right ihl ihr =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_ifThenElse.mp hv
      exact ⟨ihl hf.1 hv.1, ihr hf.2 hv.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_resLoan.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, frozen_opt_intersection hf.2.1 hv.2.1,
        ihp hf.2.2.1 hv.2.2.1, ihc hf.2.2.2.1 hv.2.2.2.1, ihf hf.2.2.2.2 hv.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_resBorrow.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, frozen_opt_intersection hf.2.1 hv.2.1,
        ihp hf.2.2.1 hv.2.2.1, ihf hf.2.2.2 hv.2.2.2⟩
  | lit l => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]
  | var name => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]
  | tuple τs ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_tuple.mp hv
      exact fun τ hτ => ih τ hτ (hf τ hτ) (hv τ hτ)
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ₀ Γ hf hv
      obtain ⟨βs, hβ⟩ := BC.Fresh.exists
        (Γ.lifetimes ∪ Γ₀.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).fullLifetimes) n
      have hβΓ : BC.Fresh n βs (Γ.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes) :=
        hβ.mono (by
          intro x hx
          have := BC.Ty.lifetimes_subset_fullLifetimes (BC.Ty.fnPtr n C τs τ) (x := x)
          simp only [Finset.mem_union] at hx ⊢
          tauto)
      have hβΓ₀ : BC.Fresh n βs (Γ₀.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes) :=
        hβ.mono (by
          intro x hx
          have := BC.Ty.lifetimes_subset_fullLifetimes (BC.Ty.fnPtr n C τs τ) (x := x)
          simp only [Finset.mem_union] at hx ⊢
          tauto)
      obtain ⟨hC, hfz, hτsf, hτf⟩ := BCValueAllFrozenDeep.fnPtr_forall hf hβΓ
      obtain ⟨hCv, hτsv, hτv⟩ := BC.Ty.ValidLifetimes.fnPtr_at hv hC
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (βs.map some)
      have hmono : ∀ X : BC.Ty, X.ValidLifetimes (Γ₀.frozenOnly.addLives βs) →
          X.ValidLifetimes (Γ₀.addFrozen βs).frozenOnly := fun X hX =>
        BC.Ty.ValidLifetimes.of_both X (fun α h₁ _ => by
          simp only [BC.LftLive, BC.LftCtx.frozenOnly, BC.LftCtx.addFrozen, Finset.mem_union,
            List.mem_toFinset]
          exact BC.LftLive.addLives_iff.mp h₁) hX hX
      simp only [BCValueAllFrozenDeep]
      refine ⟨βs, _, hβΓ₀, (BC.LftVarConstraint.map_toFree_toVar_of_closed hC).symm,
        fun α hα => ?_, fun σ hσ => ?_, ?_⟩
      · obtain ⟨c, hc, hαc⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hα
        obtain ⟨a, b, hcab, ha, hb⟩ := hCv c hc
        have hlive : BC.LftLive (Γ₀.frozenOnly.addLives βs) α := by
          rcases hαc with hαc | hαc
          · rw [hcab] at hαc
            simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?_monadLift] at hαc
            cases a with
            | none => simp at hαc
            | some a =>
                simp only [Option.toList_some, List.toFinset_cons, List.toFinset_nil,
                  insert_empty_eq, Finset.mem_singleton] at hαc
                subst hαc
                exact (BC.LftValid_some.mp (ha))
          · rw [hcab] at hαc
            simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?_monadLift] at hαc
            cases b with
            | none => simp at hαc
            | some b =>
                simp only [Option.toList_some, List.toFinset_cons, List.toFinset_nil,
                  insert_empty_eq, Finset.mem_singleton] at hαc
                subst hαc
                exact (BC.LftValid_some.mp (hb))
        simp only [BC.LftCtx.addFrozen, Finset.mem_union, List.mem_toFinset]
        exact BC.LftLive.addLives_iff.mp hlive
      · have hv' := (BorrowCheck.BC.Tys.allValid_iff.mp hτsv) _ (List.mem_map_of_mem hσ)
        exact ihτs σ hσ (hτsf σ hσ) (hmono _ hv')
      · exact ihτ hτf (hmono _ hτv)
  | mutBorrow α τp τc ihp ihc =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_mutBorrow.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ihp hf.2.1 hv.2.1, ihc hf.2.2 hv.2.2⟩
  | shrBorrow α τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_shrBorrow.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | mutLoan α τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_mutLoan.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | shrLoan α τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_shrLoan.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | box τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ih hf (BC.Ty.ValidLifetimes_box.mp hv)
  | adt T αs τs ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_adt.mp hv
      exact ⟨fun α ha => frozen_opt_intersection (hf.1 α ha) (hv.1 α ha),
        fun τ hτ => ih τ hτ (hf.2 τ hτ) (hv.2 τ hτ)⟩
  | cons T n τs vs iht ihv =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_cons.mp hv
      exact fun v hv' => ihv v hv' (hf v hv') (hv v hv')
  | bot τ ih => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]
  | variants T τs V iht ihV =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Ty.ValidLifetimes_variants.mp hv
      exact fun υs hυs υ hυ => ihV υs hυs υ hυ (hf υs hυs υ hυ) (hv υs hυs υ hυ)

theorem bc_frozen_intersection {Γ₀ Γ : BC.LftCtx} {τ : BC.Ty}
    (hf : BCValueAllFrozenDeep Γ τ) (hv : τ.ValidLifetimes Γ₀.frozenOnly) :
    BCValueAllFrozenDeep Γ₀ τ :=
  bc_frozen_intersection_core τ hf hv

/-- Original opaque provenance for an actual initial-view write, using the
universal validity and frozen guards retained by its real construction. -/
theorem initial_write_var_frozen
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ₀ τ'₀ τ : BC.Ty}
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hlc : τ₀.ClosedIn [])
    (hlive : ∀ Ξ, τ₀.ValidLifetimes Ξ → τ'₀.ValidLifetimes Ξ)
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
    {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ'₀ τ : BC.Ty}
    (hlive : ∀ Ξ, τ₀.ValidLifetimes Ξ → τ'₀.ValidLifetimes Ξ)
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
    {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ'₀ τ : BC.Ty}
    (hlive : ∀ Ξ, τ₀.ValidLifetimes Ξ → τ'₀.ValidLifetimes Ξ)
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
