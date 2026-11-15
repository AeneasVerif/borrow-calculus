module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.PreparationSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem frozen_opt_valid {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (hlc : BC.LftVar.Closed α) (h : BC.LftFrozenOpt Γ (BC.LftVar.toFree? α)) :
    BC.LftLiveOptV Γ.frozenOnly α := by
  refine ⟨BC.LftVar.toFree? α, (BC.LftVar.ofOpt_toFree?_of_closed hlc).symm, ?_⟩
  cases hα : BC.LftVar.toFree? α with
  | none => rw [hα] at h; exact h.elim
  | some a => rw [hα] at h; exact h

private theorem frozenOnly_lifetimes_subset (Γ : BC.LftCtx) :
    Γ.frozenOnly.lifetimes ⊆ Γ.lifetimes := by
  intro x hx
  simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
    Finset.mem_image] at hx ⊢
  rcases hx with (hx | hx) | (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact Or.inl (Or.inr hx)
  · exact Or.inl (Or.inr hx)
  · exact Or.inl (Or.inr (Γ.frozenOnly.liveValid c hc).1)
  · exact Or.inl (Or.inr (Γ.frozenOnly.liveValid c hc).2)

/-- The opened constraints of a deep-frozen function pointer are valid in the
    frozen-only context extended with the opening lifetimes. -/
private theorem allValid_of_frozen {Γ : BC.LftCtx} {βs : List Lifetime}
    {C : List BC.LftVarConstraint} (hC : BC.LftVarConstraint.Closed C)
    (hfz : ∀ α ∈ BC.LftVarConstraint.lifetimes C, α ∈ (Γ.addFrozen βs).frozen) :
    BC.LftVarConstraint.AllValid (Γ.frozenOnly.addLives βs) C := by
  have hlive : ∀ (c : BC.LftVarConstraint), c ∈ C → ∀ (x : Option BC.LftVar) (a : Option Lifetime),
      (x = c.shorter ∨ x = c.longer) → x = (a >>= fun y => pure (BC.LftVar.free y)) →
      BC.LftLiveOpt (Γ.frozenOnly.addLives βs) a := by
    intro c hc x a hx ha
    cases a with
    | none => trivial
    | some y =>
        have hy : y ∈ BC.LftVarConstraint.lifetimes C := by
          refine BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, ?_⟩
          rcases hx with rfl | rfl
          · left; rw [ha]; simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
          · right; rw [ha]; simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
        have := hfz y hy
        simp only [BC.LftCtx.addFrozen, Finset.mem_union, List.mem_toFinset] at this
        exact BC.LftLive.addLives_iff.mpr this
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
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, τ.ClosedIn [] → BCValueAllFrozenDeep Γ τ →
      τ.AllValidLifetimes Γ.frozenOnly := by
  intro τ
  induction τ using BC.Value.induct_open with
  | symbolic s l => intro Γ hlc h; exact BC.Value.AllValidLifetimes_symbolic.mpr trivial
  | ifThenElse s left right ihl ihr =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      exact BC.Value.AllValidLifetimes_ifThenElse.mpr ⟨ihl hlc.1 h.1, ihr hlc.2 h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      exact BC.Value.AllValidLifetimes_resLoan.mpr ⟨frozen_opt_valid hlc.1 h.1,
        frozen_opt_valid hlc.2.2.2.1 h.2.1, ihp hlc.2.1 h.2.2.1, ihc hlc.2.2.1 h.2.2.2.1,
        ihf hlc.2.2.2.2 h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      exact BC.Value.AllValidLifetimes_resBorrow.mpr ⟨frozen_opt_valid hlc.1 h.1,
        frozen_opt_valid hlc.2.2.1 h.2.1, ihp hlc.2.1 h.2.2.1, ihf hlc.2.2.2 h.2.2.2⟩
  | lit l => intro Γ hlc h; exact BC.Value.AllValidLifetimes_lit.mpr trivial
  | var name => intro Γ hlc h; exact BC.Value.AllValidLifetimes_var.mpr trivial
  | tuple τs ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hlc
      exact BC.Value.AllValidLifetimes_tuple.mpr (fun τ ht => ih τ ht (hlc τ ht) (h τ ht))
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ hlc h
      simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hlc
      simp only [BCValueAllFrozenDeep] at h
      obtain ⟨βs, hβ, hC, hfz, hτs, hτ⟩ := h
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (βs.map some)
      have hmono : ∀ X : BC.Value,
          X.AllValidLifetimes (Γ.addFrozen βs).frozenOnly →
          X.AllValidLifetimes (Γ.frozenOnly.addLives βs) := fun X hX =>
        BC.Value.AllValidLifetimes.of_both X (fun α h₁ _ => by
          simp only [BC.LftLive, BC.LftCtx.frozenOnly, BC.LftCtx.addFrozen, Finset.mem_union,
            List.mem_toFinset] at h₁
          exact BC.LftLive.addLives_iff.mpr h₁) hX hX
      refine BC.Value.AllValidLifetimes.fnPtr_intro
        (hβ.mono (Finset.union_subset_union (frozenOnly_lifetimes_subset Γ) subset_rfl))
        ⟨allValid_of_frozen hC hfz, ?_, ?_⟩
      · rw [BorrowCheck.BC.Values.allValid_iff]
        intro σ' hσ'
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hσ'
        exact hmono _ (ihτs σ hσ (BC.Value.closed_openBody hβ.1 (hlc.2.1 σ hσ)) (hτs σ hσ))
      · exact hmono _ (ihτ (BC.Value.closed_openBody hβ.1 hlc.2.2) hτ)
  | mutBorrow α τp τc ihp ihc =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr
        ⟨frozen_opt_valid hlc.1 h.1, ihp hlc.2.1 h.2.1, ihc hlc.2.2 h.2.2⟩
  | shrBorrow α τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr ⟨frozen_opt_valid hlc.1 h.1, ih hlc.2 h.2⟩
  | mutLoan α τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      exact BC.Value.AllValidLifetimes_mutLoan.mpr ⟨frozen_opt_valid hlc.1 h.1, ih hlc.2 h.2⟩
  | shrLoan α τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      exact BC.Value.AllValidLifetimes_shrLoan.mpr ⟨frozen_opt_valid hlc.1 h.1, ih hlc.2 h.2⟩
  | box τ ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn] at hlc
      exact BC.Value.AllValidLifetimes_box.mpr (ih hlc h)
  | adt T αs τs ih =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hlc
      exact BC.Value.AllValidLifetimes_adt.mpr ⟨fun α ha => frozen_opt_valid (hlc.1 α ha) (h.1 α ha),
        fun τ ht => ih τ ht (hlc.2 τ ht) (h.2 τ ht)⟩
  | cons T n τs vs iht ihv =>
      intro Γ hlc h
      simp only [BCValueAllFrozenDeep] at h
      simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hlc
      exact BC.Value.AllValidLifetimes_cons.mpr (fun v hv => ihv v hv (hlc.2 v hv) (h v hv))
  | bot τ ih => intro Γ hlc h; exact BC.Value.AllValidLifetimes_bot.mpr trivial

theorem bc_frozen_valid {Γ : BC.LftCtx} {τ : BC.Value}
    (hlc : τ.Closed) (h : BCValueAllFrozenDeep Γ τ) : τ.AllValidLifetimes Γ.frozenOnly :=
  bc_frozen_valid_core τ hlc h

private theorem frozen_opt_intersection {Γ₀ Γ : BC.LftCtx} {α : Option BC.LftVar}
    (hf : BC.LftFrozenOpt Γ (BC.LftVar.toFree? α)) (hv : BC.LftLiveOptV Γ₀.frozenOnly α) :
    BC.LftFrozenOpt Γ₀ (BC.LftVar.toFree? α) := by
  obtain ⟨a, rfl, ha⟩ := hv
  rw [BC.LftVar.toFree?_ofOpt] at hf ⊢
  cases a with
  | none => exact hf.elim
  | some a => exact ha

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
      have hv := BC.Value.AllValidLifetimes_ifThenElse.mp hv
      exact ⟨ihl hf.1 hv.1, ihr hf.2 hv.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Value.AllValidLifetimes_resLoan.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, frozen_opt_intersection hf.2.1 hv.2.1,
        ihp hf.2.2.1 hv.2.2.1, ihc hf.2.2.2.1 hv.2.2.2.1, ihf hf.2.2.2.2 hv.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Value.AllValidLifetimes_resBorrow.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, frozen_opt_intersection hf.2.1 hv.2.1,
        ihp hf.2.2.1 hv.2.2.1, ihf hf.2.2.2 hv.2.2.2⟩
  | lit l => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]
  | var name => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]
  | tuple τs ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Value.AllValidLifetimes_tuple.mp hv
      exact fun τ hτ => ih τ hτ (hf τ hτ) (hv τ hτ)
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ₀ Γ hf hv
      obtain ⟨βs, hβ⟩ := BC.Fresh.exists
        (Γ.lifetimes ∪ Γ₀.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) n
      have hβΓ : BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) :=
        hβ.mono (by
          intro x hx
          simp only [Finset.mem_union] at hx ⊢
          tauto)
      have hβΓ₀ : BC.Fresh n βs (Γ₀.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) :=
        hβ.mono (by
          intro x hx
          simp only [Finset.mem_union] at hx ⊢
          tauto)
      obtain ⟨hC, hfz, hτsf, hτf⟩ := BCValueAllFrozenDeep.fnPtr_forall hf hβΓ
      obtain ⟨hCv, hτsv, hτv⟩ := BC.Value.AllValidLifetimes.fnPtr_at hv hβ.1
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (βs.map some)
      have hmono : ∀ X : BC.Value, X.AllValidLifetimes (Γ₀.frozenOnly.addLives βs) →
          X.AllValidLifetimes (Γ₀.addFrozen βs).frozenOnly := fun X hX =>
        BC.Value.AllValidLifetimes.of_both X (fun α h₁ _ => by
          simp only [BC.LftLive, BC.LftCtx.frozenOnly, BC.LftCtx.addFrozen, Finset.mem_union,
            List.mem_toFinset]
          exact BC.LftLive.addLives_iff.mp h₁) hX hX
      simp only [BCValueAllFrozenDeep]
      refine ⟨βs, hβΓ₀, hC, fun α hα => ?_, fun σ hσ => ?_, ?_⟩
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
                exact ha
          · rw [hcab] at hαc
            simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?_monadLift] at hαc
            cases b with
            | none => simp at hαc
            | some b =>
                simp only [Option.toList_some, List.toFinset_cons, List.toFinset_nil,
                  insert_empty_eq, Finset.mem_singleton] at hαc
                subst hαc
                exact hb
        simp only [BC.LftCtx.addFrozen, Finset.mem_union, List.mem_toFinset]
        exact BC.LftLive.addLives_iff.mp hlive
      · have hv' := (BorrowCheck.BC.Values.allValid_iff.mp hτsv) _ (List.mem_map_of_mem hσ)
        exact ihτs σ hσ (hτsf σ hσ) (hmono _ hv')
      · exact ihτ hτf (hmono _ hτv)
  | mutBorrow α τp τc ihp ihc =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Value.AllValidLifetimes_mutBorrow.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ihp hf.2.1 hv.2.1, ihc hf.2.2 hv.2.2⟩
  | shrBorrow α τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Value.AllValidLifetimes_shrBorrow.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | mutLoan α τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Value.AllValidLifetimes_mutLoan.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | shrLoan α τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Value.AllValidLifetimes_shrLoan.mp hv
      exact ⟨frozen_opt_intersection hf.1 hv.1, ih hf.2 hv.2⟩
  | box τ ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      exact ih hf (BC.Value.AllValidLifetimes_box.mp hv)
  | adt T αs τs ih =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Value.AllValidLifetimes_adt.mp hv
      exact ⟨fun α ha => frozen_opt_intersection (hf.1 α ha) (hv.1 α ha),
        fun τ hτ => ih τ hτ (hf.2 τ hτ) (hv.2 τ hτ)⟩
  | cons T n τs vs iht ihv =>
      intro Γ₀ Γ hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      have hv := BC.Value.AllValidLifetimes_cons.mp hv
      exact fun v hv' => ihv v hv' (hf v hv') (hv v hv')
  | bot τ ih => intro Γ₀ Γ hf hv; simp only [BCValueAllFrozenDeep]

theorem bc_frozen_intersection {Γ₀ Γ : BC.LftCtx} {τ : BC.Value}
    (hf : BCValueAllFrozenDeep Γ τ) (hv : τ.AllValidLifetimes Γ₀.frozenOnly) :
    BCValueAllFrozenDeep Γ₀ τ :=
  bc_frozen_intersection_core τ hf hv

/-- Original opaque provenance for an actual initial-view write, using the
universal validity and frozen guards retained by its real construction. -/
theorem initial_write_var_frozen
    {Γ₀ Γ : LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ₀ τ'₀ τ : BC.Value}
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hlc : τ₀.ClosedIn [])
    (hlive : ∀ Ξ, τ₀.AllValidLifetimes Ξ → τ'₀.AllValidLifetimes Ξ)
    (hguard : BCValueAllFrozenDeep Γ.hiddenFrozen τ₀ → BCValueAllFrozenDeep Γ.hiddenFrozen τ'₀)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w},
      Read b.2 Q (.var name w) → w.FrozenValue Γ₀)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ'₀ α τ) Ω') :
    ∀ b ∈ Ω'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.FrozenValue Γ₀ := by
  apply write_var_frozen hvars hr hw
  · intro Q name w hread
    obtain ⟨he, hv⟩ := hread.shrBorrow_eq
    cases hv
  · intro _
    refine ⟨fun hold => ?_, (by
        rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))))]
        exact Finset.empty_subset _)⟩
    have hambient := Value.FrozenIn.mono (Γ' := Γ.hiddenFrozen)
      (fun _ hx => Finset.mem_union_left _ (hf hx)) hold
    have hvalid := hlive Γ₀.toLftCtx.frozenOnly (bc_frozen_valid hlc hold.2.1)
    exact ⟨hold.1, bc_frozen_intersection (hguard hambient.2.1) hvalid, hold.2.2⟩

/-- An initial-view write keeps the initial-lifetime checks of every binding: the rewritten
    shared borrow keeps its initial lifetime. -/
theorem initial_write_inits
    {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ'₀ τ : BC.Value}
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ'₀ α τ) Ω') :
    List.Forall₂ (fun p q : Binder × Value => InitsTransport p.2 q.2) Ω.bindings Ω'.bindings := by
  cases hw with
  | @base root target hl hw he =>
      subst Ω'
      cases hr with
      | @base root' hl' hr =>
          have heq := Option.some.inj (hl'.symm.trans hl)
          subst root'
          obtain ⟨⟨b, old⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
          change old = root at heq
          subst old
          rw [Env.bindings_update _ _ _ hg]
          apply List.forall₂_iff_get.mpr
          refine ⟨by simp, ?_⟩
          intro i hi hi'
          simp only [List.get_eq_getElem]
          by_cases heq : i = π.pos
          · subst i
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hg).2]
            exact ⟨fun F X => ⟨fun h => h.write_node hr hw fun h' =>
                .shrBorrow rfl (Value.InitsFrozen.shrBorrow_inv h'),
              fun h => h.write_node hr hw fun _ => .shrBorrow rfl⟩,
              fun S h => h.write_node hr hw fun h' => Value.KeptHeadsIn.of_leaf
                (fun e => by
                  cases e with
                  | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                (fun x hx => h' [] (.shrBorrow ℓ α₀ τ₀ α τ) (.base rfl rfl) x hx)⟩
          · simp only [List.getElem_set_ne (Ne.symm heq)]
            exact InitsTransport.refl _

theorem initial_write_support
    {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ'₀ τ : BC.Value}
    (hfrozen : ∀ Ξ, BCValueAllFrozenDeep Ξ τ₀ → BCValueAllFrozenDeep Ξ τ'₀)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ'₀ α τ) Ω') :
    PreparationSupport Ω Ω' := by
  refine ⟨?_, initial_write_inits hr hw⟩
  intro Γ₀ hvars
  apply write_var_frozen hvars hr hw
  · intro Q name w hread
    obtain ⟨he, hv⟩ := hread.shrBorrow_eq
    cases hv
  · intro _
    exact ⟨fun hold => ⟨hold.1, hfrozen Γ₀.toLftCtx hold.2.1, hold.2.2⟩, (by
        rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))))]
        exact Finset.empty_subset _)⟩

end BorrowCheck.LLBCA.Call
