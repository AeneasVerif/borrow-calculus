module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyContext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LinkRestoration
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem values_wf_of_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simp; omega))⟩

/-- Weakening the context only drops members of a lifetime filter that became dead. -/
private theorem filterLe_ctx_restore {Γ Γ' : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {μ : Option Lifetime} {Α : BC.LftSet} :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α,
      BC.LftDead Γ' β ∨ ∃ γ ∈ BC.LftSet.filterLe Γ' μ Α, BC.LftLe Γ' β γ := by
  intro β hβ
  rcases BC.LftSet.filterLe_ctxLe hΓ β hβ with hm | hd
  · exact Or.inr ⟨β, hm, BC.LftLe.refl rfl⟩
  · exact Or.inl hd

/-- Context transport needs no global frozen-set inclusion when each opaque
payload retains its own frozen evidence at the target context. -/
theorem value_wf_restore {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ) (hgh : Γ.ghosts = Γ'.ghosts)
    (hfrz : ∀ r ∈ Γ.frozen, r ∈ Γ'.live → r ∈ Γ'.frozen)
    (hvars : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ')
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have hdead : ∀ α, BC.LftDead Γ' α → BC.LftDead Γ α := fun _ hd => hΓ'.lftDead hd
  have hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts := by
    rw [LftCtx.killGhosts_def, LftCtx.killGhosts_def, ← hgh]
    exact hΓ.killSet _
  have hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts :=
    ⟨hgh ▸ subset_rfl, fun _ _ _ _ _ hle => hΓ'.lftLe hle, hfrz, fun r hr => by
      by_contra hn
      exact (hΓ'.2 r hn).not_live (Γ.toLftCtx.frozenLive hr)⟩
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      exact ⟨value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.ifThenElse rfl rfl hr)) h.1, h.2.1,
        h.2.2.1, h.2.2.2.1.mono hΓ hg, h.2.2.2.2⟩
  | resLoan res ℓ a₀ α p current vis b₀ β f ts =>
      obtain ⟨ha, hb, hab, hc, hcp, hpf, hseq, hh, hvis, hp, hf, hts⟩ := h
      refine ⟨hΓ.lftLe ha, hΓ.lftLe hb, hΓ.lftLe hab,
        (value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.resLoan rfl rfl hr)) hc).change_alpha
          (filterLe_ctx_restore hΓ),
        hcp, hpf, hseq.mono hΓ hg hO1, ?_, (fun hv => hΓ.lftDead (hvis hv)), hp, hf, hts⟩
      intro hv
      obtain ⟨hd, ht, hforget⟩ := hh hv
      exact ⟨hΓ.lftDead hd, ht.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1, hforget.mono hΓ hg⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      exact ⟨hΓ.lftLe h.1, hΓ.lftLe h.2.1, hΓ.lftLe h.2.2.1,
        fun hr => hΓ.lftDead (h.2.2.2.1 hr),
        (h.2.2.2.2.1.mono hΓ hg hO1).retarget_alpha (filterLe_ctx_restore hΓ), h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1, h.2.2.2.2.2.2.2⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts current =>
      exact ⟨hΓ.lftLe h.1, fun hv => hΓ.lftDead (h.2.1 hv), h.2.2.1.mono hΓ hg hO1,
        value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.cyclicResLoan rfl rfl hr)) h.2.2.2.1,
        h.2.2.2.2.1.mono hΓ hg, h.2.2.2.2.2⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      exact ⟨hΓ.lftLe h.1,
        (CyclicCover.mono hΓ (fun _ => hdead) h.2.1).retarget (filterLe_ctx_restore hΓ),
        h.2.2.1, h.2.2.2.1.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1,
        (h.2.2.2.2.1.mono hΓ hg hO1).retarget_alpha (filterLe_ctx_restore hΓ), h.2.2.2.2.2⟩
  | activatedResLoan α p c β f current =>
      exact ⟨hΓ.lftDead h.1, h.2.1,
        value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.activatedResLoan rfl rfl hr)) h.2.2.1,
        h.2.2.2.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
  | activatedResBorrow α p β f current =>
      exact ⟨h.1,
        value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.activatedResBorrow rfl rfl hr)) h.2.1,
        h.2.2.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
  | lit q l => trivial
  | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_mono_equiv hΓ hΓ' hg hO1 hgh.subset h
  | var name v =>
      obtain ⟨τ, ht, hw, htype, hf, hwt, hforget⟩ := h
      have hw' := value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.var rfl rfl hr)) hw
      exact ⟨τ, ht, hw', htype.mono hΓ hg, hvars (.base rfl rfl), hwt,
        fun hi => (hforget hi).mono hΓ hg⟩
  | tuple vs =>
      apply values_wf_of_get
      intro i hi
      exact value_wf_restore hD hΓ hΓ' hgh hfrz
        (fun hr => hvars (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr))
        (Values.WellFormed.get h i hi)
  | mutLoan vis ℓ α₀ α τ_f τs =>
      exact ⟨hΓ.lftLe h.1, fun hv => hΓ.lftDead (h.2.1 hv),
        h.2.2.1.mono hΓ hg hO1, h.2.2.2.1, h.2.2.2.2⟩
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      exact ⟨hΓ.lftLe h.1, h.2.1, h.2.2.1.mono hΓ hg,
        (value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.derefMutBorrow rfl rfl hr))
          h.2.2.2.1).change_alpha (filterLe_ctx_restore hΓ), h.2.2.2.2⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      exact ⟨h.1, hΓ.lftDead h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.mono hΓ hg,
        h.2.2.2.2.2.1.mono hΓ hg, h.2.2.2.2.2.2⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      exact ⟨fun hv => hΓ.lftDead (h.1 hv), CyclicCover.mono hΓ (fun _ => hdead) h.2.1,
        h.2.2.1.mono hΓ hg hO1, h.2.2.2.1, h.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      exact ⟨h.1, hΓ.lftDead h.2.1, h.2.2.1.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1,
        value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.cyclicMutBorrow rfl rfl hr))
          h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1.mono hΓ hg,
        h.2.2.2.2.2.2.2.1.mono hΓ hg, h.2.2.2.2.2.2.2.2⟩
  | virtualMutLoan α₀ α v τ_f τs =>
      exact ⟨value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.virtualMutLoan rfl rfl hr)) h.1,
        hΓ.lftLe h.2.1,
        h.2.2.1.transport_pm_kill hΓ (LftCtx.killGhosts_kill_mono hg _)
          (AlphaRetargetIn.refl _ _) hO1, h.2.2.2.1.mono hΓ hg hO1,
        h.2.2.2.2.1.mono hΓ hg, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | fakeMutLoan α v =>
      change v.WellFormed D Δ Γ Α allowDead at h
      change v.WellFormed D Δ Γ' Α allowDead
      exact value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.fakeMutLoan rfl rfl hr)) h
  | shrLoan vis ℓ α v =>
      refine ⟨?_, value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.shrLoan rfl rfl hr)) h.2⟩
      intro hv
      rcases h.1 hv with hd | ⟨γ, hγ, hl, hn⟩
      · exact Or.inl ⟨hd.1, hΓ.lftDead hd.2⟩
      · exact Or.inr ⟨γ, hγ, hΓ.lftLe hl, fun hd => hn (hdead γ hd)⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      exact ⟨hΓ.lftLe h.1, h.2.1.mono hΓ hg, h.2.2.1, h.2.2.2⟩
  | deadShrBorrow α τ₀ τ => exact ⟨hΓ.lftDead h.1, h.2.1, h.2.2.1.mono hΓ hg, h.2.2.2⟩
  | box v =>
      change v.WellFormed D Δ Γ Α allowDead at h
      change v.WellFormed D Δ Γ' Α allowDead
      exact value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.derefBox rfl rfl hr)) h
  | adt T n cons αs τs vs =>
      obtain ⟨⟨T_d, hd, hshape, hα, hτ, hmlt, hfields⟩, hvs, hwt⟩ := h
      refine ⟨⟨T_d, hd, hshape, hα, hτ, hmlt, ?_⟩, ?_, hwt⟩
      · dsimp only
        intro τf he
        obtain ⟨hlen, hc, ht⟩ := hfields τf he
        exact ⟨hlen, hc, fun hcons i hi hi' => (ht hcons i hi hi').transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
      · apply values_wf_of_get
        intro i hi
        exact value_wf_restore hD hΓ hΓ' hgh hfrz
          (fun hr => hvars (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr))
          (hvs.get i hi)
  | bot v τ =>
      cases v with
      | none => exact h
      | some v =>
          exact ⟨h.1.mono hΓ hg, h.2.1,
            value_wf_restore hD hΓ hΓ' hgh hfrz (fun hr => hvars (.bot rfl rfl hr)) h.2.2.1,
            h.2.2.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
      | decreasing_tactic
      | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec]
        omega

/-- All cross-frame linkage transports with semantic context order; only
opaque payloads and the unchanged concretization require frozen provenance. -/
theorem wellFormedAndLive_restore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LLBCA.LftCtx} {Ω : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ) (hgh : Γ.ghosts = Γ'.ghosts)
    (hfrz : ∀ r ∈ Γ.frozen, r ∈ Γ'.live → r ∈ Γ'.frozen)
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hvars : ∀ p ∈ Ω.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ')
    (h : Env.WellFormedAndLive D Δ Γ Ω)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    Env.WellFormedAndLive D Δ Γ' Ω := by
  have hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts := by
    rw [LftCtx.killGhosts_def, LftCtx.killGhosts_def, ← hgh]
    exact hΓ.killSet _
  have hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α := by
    intro α ha
    by_contra hn
    cases hΓ'.2 α hn with
    | mem hd => exact hd ha
  have hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts :=
    ⟨hgh ▸ subset_rfl, fun _ _ _ _ _ hle => hΓ'.lftLe hle, hfrz, fun r hr => by
      by_contra hn
      exact (hΓ'.2 r hn).not_live (Γ.toLftCtx.frozenLive hr)⟩
  refine
    { declsWf := h.declsWf
      tyVarsWf := hty
      bindingsWf := fun p hp => value_wf_restore h.declsWf hΓ hΓ' hgh hfrz (hvars p hp)
        (h.bindingsWf p hp)
      symbolicAgreement := h.symbolicAgreement
      symbolicConditionalAgreement := h.symbolicConditionalAgreement
      conditionalAgreement := h.conditionalAgreement
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := by
        intro π res vis ℓ a₀ b₀ b α p f ts current hr
        obtain ⟨π_b, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hp, hf⟩ := h.rlToRb hr
        exact ⟨π_b, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hp.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1, hf.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
      rbToRl := by
        intro π res_b ℓ a₀ α b₀ β p f_0 f ts hr
        obtain ⟨π_l, res, vis, a_l, b_l, p_l, f_l, ts_l, current, hl, hp, hf⟩ := h.rbToRl hr
        exact ⟨π_l, res, vis, a_l, b_l, p_l, f_l, ts_l, current, hl, hp.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1, hf.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
      crlToCrb := by
        intro π vis ℓ A b₀ β f ts current hr
        obtain ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrb hr
        exact ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, ht.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1, hf.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
      crbToCrl := by
        intro π ℓ A b₀ β f_0 f p ts hr
        obtain ⟨π_l, vis, b_l, f_l, ts_l, current, hl, ht, hf⟩ := h.crbToCrl hr
        exact ⟨π_l, vis, b_l, f_l, ts_l, current, hl, ht.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1, hf.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      sbToSl := ?_
      allLive := fun p hp => Value.AllValidLifetimes.monoLive hlive (h.allLive p hp) }
  · intro π vis ℓ α₀ α τ_f τs hr
    obtain ⟨π', β₀, β, τ_p₀, τ_p, v, hr', hrel⟩ := h.mlToMb hr
    exact ⟨π', β₀, β, τ_p₀, τ_p, v, hr', hrel.1, hrel.2.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
  · intro π ℓ α₀ α τ_p₀ τ_p v hr
    obtain ⟨π', vis, β₀, β, τ_f, τs, hr', hrel⟩ := h.mbToMl hr
    exact ⟨π', vis, β₀, β, τ_f, τs, hr', hrel.1, hrel.2.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
  · intro π vis ℓ A α τ_f τs hr
    obtain ⟨π', β, τ_p_0, τ_p, τ_c_0, τ_c, v, hr', ht⟩ := h.cmlToCmb hr
    exact ⟨π', β, τ_p_0, τ_p, τ_c_0, τ_c, v, hr', ht.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
  · intro π ℓ A β τ_p_0 τ_p τ_c_0 τ_c v hr
    obtain ⟨π', vis, α, τ_f, τs, hr', ht⟩ := h.cmbToCml hr
    exact ⟨π', vis, α, τ_f, τs, hr', ht.transport_pm_le hΓ hg (AlphaRetargetIn.refl _ _) hO1⟩
  · intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π_l, vis, β, v_l, hr', hl, hs⟩ := h.sbToSl hr
    exact ⟨π_l, vis, β, v_l, hr', hΓ.lftLe hl,
      hs.mono hΓ hg hO1 hgh.subset⟩

/-- Restore the full held invariant without discarding the selected result
or any original-context frozen obligation. The provenance inputs must be
established by the selected realization, not inferred from an arbitrary body. -/
theorem simInvariant_restore_held {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LLBCA.LftCtx} {held : List Value} {Ω : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ) (hgh : Γ.ghosts = Γ'.ghosts)
    (hfrz : ∀ r ∈ Γ.frozen, r ∈ Γ'.live → r ∈ Γ'.frozen)
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hvars : ∀ p ∈ (Env.consAnonList held Ω).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ')
    (houter : Env.OuterFramesFrozen Γ' Ω) (hgf : Γ'.GhostsFrozen)
    (h : Env.SimInvariant D Δ Γ held Ω)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    Env.SimInvariant D Δ Γ' held Ω := by
  exact ⟨⟨wellFormedAndLive_restore hΓ hΓ' hgh hfrz hty hvars
    h.core.wellFormedAndLive,
    Env.AnonDroppable.mono hΓ
      (by rw [LftCtx.killGhosts_def, LftCtx.killGhosts_def, ← hgh]; exact hΓ.killSet _)
      h.core.anonDroppable, houter⟩, h.closedCycles,
    h.borrowDepAcyclic, hgf⟩

/-- Original caller well-formedness supplies frozen provenance for every
opaque payload, including payloads inside a held argument. -/
theorem var_payload_frozen_of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v w : Value} {P : PathElems} {name : String}
    (hw : v.WellFormed D Δ Γ Α allowDead) (hr : Read v P (.var name w)) :
    w.Frozen Γ := by
  obtain ⟨Α', hv⟩ := hw.read hr
  obtain ⟨τ, ht, hv, htype, hf, hwt, hforget⟩ := hv
  exact hf

/-- Return-context inclusion gives the semantic order needed by restoration,
but deliberately makes no false assertion about frozen-set inclusion. The body
context also derives the constraints of the caller (`hcon`), so the two contexts
derive the same orderings. -/
theorem return_context_transport {Γ_b Γ : BC.LftCtx} (h : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer)) :
    BC.Ctx.Le Γ_b Γ ∧ BC.Ctx.Le Γ Γ_b := by
  have hl : ∀ α, BC.LftLive Γ_b α ↔ BC.LftLive Γ α :=
    fun α => lftCtx_le_live_iff h α
  have hback : BC.Ctx.Le Γ.freeze Γ :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  refine ⟨⟨?_, ?_⟩, hcon, ?_⟩
  · intro c hc
    have he := h.2.2 (some c.shorter) (some c.longer) (.assum hc)
    exact hback.lftLe he
  · intro α hn
    exact .mem (fun ha => hn ((hl α).mpr ha))
  · intro α hn
    exact .mem (fun ha => hn ((hl α).mp ha))

/-- Once a selected body retains opaque-payload and outer-frame provenance,
return restores the original caller context while keeping arbitrary held
values and their counted dependency graph unchanged. -/
theorem return_restore_held {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx}
    {held : List Value} {Ω : Env}
    (hΓ : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ p ∈ (Env.consAnonList held Ω).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ)
    (houter : Env.OuterFramesFrozen Γ Ω) (hgf : Γ.GhostsFrozen)
    (h : Env.SimInvariant D Δ Γ_b held Ω) :
    Env.SimInvariant D Δ Γ held Ω := by
  obtain ⟨hc, hc'⟩ := return_context_transport hΓ.toBC hcon
  /- PN-TODO(link-transport-O1-return): the links (`Value.LinksAt`, `Env.CrossLinksAt`: the
     `±Γ_b` subtypings and typings and the `+Γ_b` pins) of the restored environment cannot be
     transported from the body context `Γ_b` to the caller context `Γ`: their
     `-FnPtr-Neg-Kill` leaves may be protected by a caller-live lifetime frozen in `Γ_b` only
     (`Γ_b ≤ freeze(Γ)`; test `O1ReturnCex`), so they are required at `Γ` directly
     (`simInvariant_relink`); every other conjunct is transported. Missing:
     (b) caller frames (`Ω`): their links are those of the caller environment before the call
         (well formed at `Γ`), up to hidden-loan lifetimes, cyclic sets (restricted to the
         lifetimes valid in the body, enlarged), dropped dead hidden loans and the renaming of
         non-frozen lifetimes. Needs a certificate of the body realization preserving
         `Value.LinksAt` at the caller context, and the caller-side invariant passed here from
         `restore_call_return_framed` (proof-only, no rule or invariant change). The
         certificate cannot be a context-free field of `FrameTransport`: the cyclic payloads'
         links are read at their stored sets, which `select_metadata_outer` restricts to the
         lifetimes valid in the current body context; only the caller-live members (frozen
         throughout the body) are kept, so it must be indexed by the caller's live set;
     (c) the held result (`held`, built in the callee): its links were derived in body
         contexts only and may be anchored at `σ('a) ∈ Γ.live \ Γ.frozen`; no caller-side
         derivation exists (`reports/o1-return-design.md` § 1.4, RC-11 candidate: an anchor
         set in the invariant, an owner decision);
     (b+c) cross links between a loan and a borrow are needed for every matched pair, and a
         pair may straddle the held result and the caller frames. -/
  have hlinksΩ : ∀ p ∈ Ω.bindings, p.2.LinksAt D Δ Γ ∅ false := sorry
  have hlinksHeld : ∀ v ∈ held, v.LinksAt D Δ Γ ∅ false := sorry
  have hcross : Env.CrossLinksAt D Δ Γ (Env.consAnonList held Ω) := sorry
  have hlinks : ∀ p ∈ (Env.consAnonList held Ω).bindings, p.2.LinksAt D Δ Γ ∅ false := by
    intro p hp
    rw [Env.bindings_consAnonList, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      exact hlinksHeld v hv
    · exact hlinksΩ p hp
  exact simInvariant_relink hc hc' hΓ.ghosts hty hvars hlinks hcross houter hgf h

end BorrowCheck.LLBCA.Call

end
