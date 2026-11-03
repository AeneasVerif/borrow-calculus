module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ValidityIntersection
public import BorrowCheck.LLBCA.Proofs.Frozen
import BorrowCheck.Tactics.Termination

@[expose] public section

/-!
# Frozen values restricted to their valid lifetimes

A value frozen in `Γ₁` whose lifetimes are valid in `Γ₂` is frozen in every `Γ₃`
containing the frozen lifetimes of `Γ₁` that are live in `Γ₂`. After a call whose
callee revealed (and ended) hidden lifetimes of the caller, this restricts the frozen
provenance of the opaque payloads to the hidden lifetimes that survive in the caller's
context.
-/

namespace BorrowCheck.LLBCA.Call

private theorem lftFrozenOptV_of_valid {Γ₁ Γ₂ Γ₃ : BC.LftCtx}
    (hmap : ∀ x ∈ Γ₁.frozen, BC.LftLive Γ₂ x → x ∈ Γ₃.frozen) {α : Option BC.LftVar}
    (hf : BC.LftFrozenOpt Γ₁ (BC.LftVar.toFree? α)) (hv : BC.LftLiveOptV Γ₂ α) :
    BC.LftFrozenOpt Γ₃ (BC.LftVar.toFree? α) := by
  obtain ⟨a, rfl, hl⟩ := hv
  rw [BC.LftVar.toFree?_ofOpt] at hf ⊢
  rcases a with _ | a
  · exact hf.elim
  · exact hmap a hf hl

/-- A deeply frozen BC type whose lifetimes are valid in `Γ₂` is deeply frozen in every
    context containing the frozen lifetimes live in `Γ₂`. -/
theorem BCValueAllFrozenDeep.of_valid :
    ∀ (τ : BC.Value) {Γ₁ Γ₂ Γ₃ : BC.LftCtx},
      (∀ x ∈ Γ₁.frozen, BC.LftLive Γ₂ x → x ∈ Γ₃.frozen) →
      BCValueAllFrozenDeep Γ₁ τ → τ.AllValidLifetimes Γ₂ → BCValueAllFrozenDeep Γ₃ τ := by
  intro τ
  induction τ using BC.Value.induct_open with
  | lit => intros; simp only [BCValueAllFrozenDeep]
  | var => intros; simp only [BCValueAllFrozenDeep]
  | symbolic => intros; simp only [BCValueAllFrozenDeep]
  | bot => intros; simp only [BCValueAllFrozenDeep]
  | tuple τs ih =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_tuple] at hv
      exact fun τ hτ => ih τ hτ hmap (hf τ hτ) (hv τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hv
      exact ⟨lftFrozenOptV_of_valid hmap hf.1 hv.1, ihp hmap hf.2.1 hv.2.1,
        ihc hmap hf.2.2 hv.2.2⟩
  | shrBorrow α τ ih =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hv
      exact ⟨lftFrozenOptV_of_valid hmap hf.1 hv.1, ih hmap hf.2 hv.2⟩
  | mutLoan α τ ih =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_mutLoan] at hv
      exact ⟨lftFrozenOptV_of_valid hmap hf.1 hv.1, ih hmap hf.2 hv.2⟩
  | shrLoan α τ ih =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_shrLoan] at hv
      exact ⟨lftFrozenOptV_of_valid hmap hf.1 hv.1, ih hmap hf.2 hv.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_resLoan] at hv
      exact ⟨lftFrozenOptV_of_valid hmap hf.1 hv.1, lftFrozenOptV_of_valid hmap hf.2.1 hv.2.1,
        ihp hmap hf.2.2.1 hv.2.2.1, ihc hmap hf.2.2.2.1 hv.2.2.2.1,
        ihf hmap hf.2.2.2.2 hv.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_resBorrow] at hv
      exact ⟨lftFrozenOptV_of_valid hmap hf.1 hv.1, lftFrozenOptV_of_valid hmap hf.2.1 hv.2.1,
        ihp hmap hf.2.2.1 hv.2.2.1, ihf hmap hf.2.2.2 hv.2.2.2⟩
  | box τ ih =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_box] at hv
      exact ih hmap hf hv
  | adt T αs τs ih =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_adt] at hv
      exact ⟨fun α hα => lftFrozenOptV_of_valid hmap (hf.1 α hα) (hv.1 α hα),
        fun τ hτ => ih τ hτ hmap (hf.2 τ hτ) (hv.2 τ hτ)⟩
  | cons T n τs υs ihτ ihυ =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_cons] at hv
      exact fun υ hυ => ihυ υ hυ hmap (hf υ hυ) (hv υ hυ)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      simp only [BCValueAllFrozenDeep] at hf ⊢
      rw [BC.Value.AllValidLifetimes_ifThenElse] at hv
      exact ⟨ih₀ hmap hf.1 hv.1, ih₁ hmap hf.2 hv.2⟩
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ₁ Γ₂ Γ₃ hmap hf hv
      obtain ⟨βs, hfr⟩ := BC.Fresh.exists (Γ₁.lifetimes ∪ Γ₂.lifetimes ∪ Γ₃.lifetimes ∪
        (BC.Value.fnPtr n C τs τ).allLifetimes) n
      obtain ⟨hCc, hCf, hτsf, hτf⟩ := hf.fnPtr_forall (hfr.mono (by
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        tauto))
      obtain ⟨hCv, hτsv, hτv⟩ := hv.fnPtr_forall (hfr.mono (by
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        tauto))
      have hmap' : ∀ x ∈ (Γ₁.addFrozen βs).frozen, BC.LftLive (Γ₂.addLives βs) x →
          x ∈ (Γ₃.addFrozen βs).frozen := by
        intro x hx hl
        simp only [BC.LftCtx.addFrozen, Finset.mem_union, List.mem_toFinset] at hx ⊢
        rcases hx with hx | hx
        · rcases BC.LftLive.addLives_iff.mp hl with hl | hl
          · exact Or.inl (hmap x hx hl)
          · exact Or.inr hl
        · exact Or.inr hx
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (βs.map some)
      simp only [BCValueAllFrozenDeep]
      refine ⟨βs, hfr.mono (by
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        tauto), hCc, ?_, fun τ' hτ' => ihτs τ' hτ' hmap' (hτsf τ' hτ') (hτsv τ' hτ'),
        ihτ hmap' hτf hτv⟩
      intro α hα
      refine hmap' α (hCf α hα) ?_
      obtain ⟨c, hc, hm⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hα
      obtain ⟨a, b, rfl, ha, hb⟩ := hCv c hc
      rcases hm with hm | hm
      · rcases a with _ | a
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
          subst hm
          exact ha
      · rcases b with _ | b
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
          subst hm
          exact hb

private theorem values_frozenIn_iff {Γ : BC.LftCtx} {vs : List Value} :
    Values.FrozenIn Γ vs ↔ ∀ v ∈ vs, v.FrozenIn Γ := by
  induction vs with
  | nil => simp [Values.FrozenIn]
  | cons v vs ih => simp [Values.FrozenIn, ih]

private theorem values_valid_iff' {Γ : BC.LftCtx} {vs : List Value} :
    Values.AllValidLifetimes Γ vs ↔ ∀ v ∈ vs, v.AllValidLifetimes Γ := by
  induction vs with
  | nil => simp [Values.AllValidLifetimes]
  | cons v vs ih => simp [Values.AllValidLifetimes, ih]

private theorem lftFrozenOpt_of_valid {Γ₁ Γ₂ Γ₃ : BC.LftCtx}
    (hmap : ∀ x ∈ Γ₁.frozen, BC.LftLive Γ₂ x → x ∈ Γ₃.frozen) {α : Option Lifetime}
    (hf : BC.LftFrozenOpt Γ₁ α) (hv : BC.LftLiveOpt Γ₂ α) : BC.LftFrozenOpt Γ₃ α := by
  rcases α with _ | a
  · exact hf.elim
  · exact hmap a hf hv

/-- **Intersection lemma (frozen provenance).** An LLBCα value frozen in `Γ₁` whose
    lifetimes are valid in `Γ₂` is frozen in every context containing the frozen
    lifetimes of `Γ₁` live in `Γ₂`. -/
theorem Value.FrozenIn.of_valid {Γ₁ Γ₂ Γ₃ : BC.LftCtx}
    (hmap : ∀ x ∈ Γ₁.frozen, BC.LftLive Γ₂ x → x ∈ Γ₃.frozen) (v : Value)
    (hf : v.FrozenIn Γ₁) (hv : v.AllValidLifetimes Γ₂) : v.FrozenIn Γ₃ := by
  cases v with
  | lit q l => trivial
  | var name v => exact Value.FrozenIn.of_valid hmap v hf hv
  | tuple vs =>
      exact values_frozenIn_iff.mpr (fun v hm => Value.FrozenIn.of_valid hmap v
        (values_frozenIn_iff.mp hf v hm) (values_valid_iff'.mp hv v hm))
  | mutLoan vis ℓ α₀ α τ_f τs =>
      exact ⟨hmap α₀ hf.1 hv.1, hmap α hf.2.1 hv.2.1,
        BCValueAllFrozenDeep.of_valid τ_f hmap hf.2.2.1 hv.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.of_valid τ hmap (hf.2.2.2 τ hτ) (hv.2.2.2 τ hτ)⟩
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      exact ⟨hmap α₀ hf.1 hv.1, lftFrozenOpt_of_valid hmap hf.2.1 hv.2.1,
        BCValueAllFrozenDeep.of_valid τ_p_0 hmap hf.2.2.1 hv.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_p hmap hf.2.2.2.1 hv.2.2.2.1,
        Value.FrozenIn.of_valid hmap v hf.2.2.2.2 hv.2.2.2.2⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      exact ⟨lftFrozenOpt_of_valid hmap hf.1 hv.1,
        BCValueAllFrozenDeep.of_valid τ_p_0 hmap hf.2.1 hv.2.1,
        BCValueAllFrozenDeep.of_valid τ_p hmap hf.2.2.1 hv.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_c_0 hmap hf.2.2.2.1 hv.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_c hmap hf.2.2.2.2 hv.2.2.2.2⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact hf.elim
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      exact ⟨lftFrozenOpt_of_valid hmap hf.1 hv.1,
        BCValueAllFrozenDeep.of_valid τ_p_0 hmap hf.2.1 hv.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_p hmap hf.2.2.1 hv.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_c_0 hmap hf.2.2.2.1 hv.2.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_c hmap hf.2.2.2.2.1 hv.2.2.2.2.2.1,
        Value.FrozenIn.of_valid hmap v hf.2.2.2.2.2 hv.2.2.2.2.2.2⟩
  | virtualMutLoan α₀ α v τ_f τs =>
      exact ⟨hmap α₀ hf.1 hv.1, hmap α hf.2.1 hv.2.1,
        Value.FrozenIn.of_valid hmap v hf.2.2.1 hv.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_f hmap hf.2.2.2.1 hv.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.of_valid τ hmap (hf.2.2.2.2 τ hτ) (hv.2.2.2.2 τ hτ)⟩
  | fakeMutLoan α v =>
      exact ⟨lftFrozenOpt_of_valid hmap hf.1 hv.1, Value.FrozenIn.of_valid hmap v hf.2 hv.2⟩
  | shrLoan vis ℓ α v =>
      exact ⟨hf.1.imp id (fun h => lftFrozenOpt_of_valid hmap h hv.1),
        Value.FrozenIn.of_valid hmap v hf.2 hv.2⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      exact ⟨hmap α₀ hf.1 hv.1, BCValueAllFrozenDeep.of_valid τ₀ hmap hf.2.1 hv.2.1,
        lftFrozenOpt_of_valid hmap hf.2.2.1 hv.2.2.1,
        BCValueAllFrozenDeep.of_valid τ hmap hf.2.2.2 hv.2.2.2⟩
  | deadShrBorrow α τ₀ τ =>
      exact ⟨lftFrozenOpt_of_valid hmap hf.1 hv.1,
        BCValueAllFrozenDeep.of_valid τ₀ hmap hf.2.1 hv.2.1,
        BCValueAllFrozenDeep.of_valid τ hmap hf.2.2 hv.2.2⟩
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      exact ⟨hmap α₀ hf.1 hv.1, hmap α hf.2.1 hv.2.1, hmap β₀ hf.2.2.1 hv.2.2.1,
        lftFrozenOpt_of_valid hmap hf.2.2.2.1 hv.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_p hmap hf.2.2.2.2.1 hv.2.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_f_0 hmap hf.2.2.2.2.2.1 hv.2.2.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_f hmap hf.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.of_valid τ hmap (hf.2.2.2.2.2.2.2 τ hτ)
          (hv.2.2.2.2.2.2.2 τ hτ)⟩
  | activatedResBorrow α τ_p β τ_f v_b =>
      exact ⟨lftFrozenOpt_of_valid hmap hf.1 hv.1, lftFrozenOpt_of_valid hmap hf.2.1 hv.2.1,
        Value.FrozenIn.of_valid hmap v_b hf.2.2.1 hv.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_p hmap hf.2.2.2.1 hv.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_f hmap hf.2.2.2.2 hv.2.2.2.2⟩
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      exact ⟨hmap β₀ hf.1 hv.1, lftFrozenOpt_of_valid hmap hf.2.1 hv.2.1,
        BCValueAllFrozenDeep.of_valid τ_f_0 hmap hf.2.2.1 hv.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_f hmap hf.2.2.2.1 hv.2.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_p hmap hf.2.2.2.2.1 hv.2.2.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.of_valid τ hmap (hf.2.2.2.2.2 τ hτ)
          (hv.2.2.2.2.2.2 τ hτ)⟩
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      exact ⟨hmap α₀ hf.1 hv.1, lftFrozenOpt_of_valid hmap hf.2.1 hv.2.1,
        hmap β₀ hf.2.2.1 hv.2.2.1, lftFrozenOpt_of_valid hmap hf.2.2.2.1 hv.2.2.2.1,
        Value.FrozenIn.of_valid hmap v_c hf.2.2.2.2.1 hv.2.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_p hmap hf.2.2.2.2.2.1 hv.2.2.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_f hmap hf.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.of_valid τ hmap (hf.2.2.2.2.2.2.2 τ hτ)
          (hv.2.2.2.2.2.2.2 τ hτ)⟩
  | activatedResLoan α τ_p τ_c β τ_f v_l =>
      exact ⟨lftFrozenOpt_of_valid hmap hf.1 hv.1, lftFrozenOpt_of_valid hmap hf.2.1 hv.2.1,
        Value.FrozenIn.of_valid hmap v_l hf.2.2.1 hv.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_p hmap hf.2.2.2.1 hv.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_c hmap hf.2.2.2.2.1 hv.2.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_f hmap hf.2.2.2.2.2 hv.2.2.2.2.2⟩
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      exact ⟨hmap β₀ hf.1 hv.1, hmap β hf.2.1 hv.2.1,
        Value.FrozenIn.of_valid hmap v_c hf.2.2.1 hv.2.2.2.1,
        BCValueAllFrozenDeep.of_valid τ_f hmap hf.2.2.2.1 hv.2.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.of_valid τ hmap (hf.2.2.2.2 τ hτ)
          (hv.2.2.2.2.2 τ hτ)⟩
  | box v => exact Value.FrozenIn.of_valid hmap v hf hv
  | adt T n cons αs? τs vs ηs τ_h_0? =>
      cases αs? with
      | none =>
          refine ⟨values_frozenIn_iff.mpr (fun v hm => Value.FrozenIn.of_valid hmap v
            (values_frozenIn_iff.mp hf.1 v hm) (values_valid_iff'.mp hv.1 v hm)),
            fun η hη => hmap η (hf.2.1 η hη) (hv.2 η hη), ?_, ?_⟩
          · intro hc
            obtain ⟨αs, hsome, -⟩ := hf.2.2.1 hc
            cases hsome
          · intro hc
            obtain ⟨αs, hsome, -⟩ := hf.2.2.1 hc
            cases hsome
      | some αs =>
          refine ⟨values_frozenIn_iff.mpr (fun v hm => Value.FrozenIn.of_valid hmap v
            (values_frozenIn_iff.mp hf.1 v hm) (values_valid_iff'.mp hv.2.2.1 v hm)),
            fun η hη => hmap η (hf.2.1 η hη) (hv.2.2.2.1 η hη), ?_, ?_⟩
          · intro hc
            obtain ⟨αs', hsome, hlfts, htypes⟩ := hf.2.2.1 hc
            cases hsome
            exact ⟨αs, rfl, fun α hα => lftFrozenOpt_of_valid hmap (hlfts α hα) (hv.1 α hα),
              fun τ hτ => BCValueAllFrozenDeep.of_valid τ hmap (htypes τ hτ) (hv.2.1 τ hτ)⟩
          · intro hc hne τ_h hτ_h
            exact BCValueAllFrozenDeep.of_valid τ_h hmap (hf.2.2.2 hc hne τ_h hτ_h)
              (hv.2.2.2.2 τ_h hτ_h)
  | bot v τ =>
      cases v with
      | none => trivial
      | some v => exact Value.FrozenIn.of_valid hmap v hf hv
  | fnPtr f τs τ_fn τ_fn_0 =>
      exact ⟨fun τ hτ => BCValueAllFrozenDeep.of_valid τ hmap (hf.1 τ hτ) (hv.1 τ hτ),
        BCValueAllFrozenDeep.of_valid τ_fn hmap hf.2.1 hv.2.1,
        BCValueAllFrozenDeep.of_valid τ_fn_0 hmap hf.2.2 hv.2.2⟩
  | ifThenElse s b v τ_i_0 τ =>
      exact ⟨Value.FrozenIn.of_valid hmap v hf.1 hv.1,
        BCValueAllFrozenDeep.of_valid τ_i_0 hmap hf.2.1 hv.2.1,
        BCValueAllFrozenDeep.of_valid τ hmap hf.2.2 hv.2.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

end BorrowCheck.LLBCA.Call

end
