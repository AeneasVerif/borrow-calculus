module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyContext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.KillCarry
import BorrowCheck.Tactics.Termination
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Stage7Fields
public import BorrowCheck.LLBCA.Proofs.Sim.Call.R2cKitB
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerLandedCarry

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem values_wf_of_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
  · exact Or.inr ⟨β, hm, BC.LftLe.refl⟩
  · exact Or.inl hd

/-- Context transport needs no global frozen-set inclusion when each opaque
payload retains its own frozen evidence at the target context. -/
theorem value_wf_restore {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ)
    (hvars : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ')
    (hhid : ∀ {P w}, Read v P w → w.HiddenLive Γ)
    (h : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have hlive : ∀ x ∈ Γ.live, x ∈ Γ'.live := by
    intro x hx
    by_contra hn
    cases hΓ'.2 x hn with
    | dead hdeq hd => cases hdeq; exact hd hx
    | emptyDead hdeq => cases hdeq
  have hHL' : ∀ {P w}, Read v P w → w.HiddenLive Γ' := fun hr η hη => hlive η (hhid hr η hη)
  have hdead : ∀ α, BC.LftDead Γ' α → BC.LftDead Γ α := fun _ hd => hΓ'.lftDead hd
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      exact ⟨value_wf_restore hD hΓ hΓ' (fun hr => hvars (.ifThenElse rfl rfl hr))
          (fun hr => hhid (.ifThenElse rfl rfl hr)) h.1, h.2.1,
        h.2.2.1, h.2.2.2.1.mono hΓ, h.2.2.2.2⟩
  | resLoan res ℓ a₀ α p current vis b₀ β f ts =>
      obtain ⟨ha, hb, hab, hc, hcp, hpf, hseq, hh, hvis, hp, hf, hts⟩ := h
      refine ⟨hΓ.lftLe ha, hΓ.lftLe hb, hΓ.lftLe hab,
        (value_wf_restore hD hΓ hΓ' (fun hr => hvars (.resLoan rfl rfl hr))
          (fun hr => hhid (.resLoan rfl rfl hr)) hc).change_alpha
          (hHL := hHL' (.resLoan rfl rfl (.base rfl rfl))) (filterLe_ctx_restore hΓ),
        hcp, hpf, hseq.mono hΓ, ?_, (fun hv => hΓ.lftDead (hvis hv)), hp, hf, hts⟩
      intro hv
      obtain ⟨hd, ht, hforget⟩ := hh hv
      exact ⟨hΓ.lftDead hd, ht.mono hΓ, hforget.mono (hrev := fun η _ hl => hlive η hl) hΓ⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      exact ⟨hΓ.lftLe h.1, hΓ.lftLe h.2.1, hΓ.lftLe h.2.2.1,
        fun hr => hΓ.lftDead (h.2.2.2.1 hr),
        (h.2.2.2.2.1.mono hΓ).retarget_alpha (filterLe_ctx_restore hΓ), h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1.mono hΓ, h.2.2.2.2.2.2.2⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts current =>
      exact ⟨hΓ.lftLe h.1, fun hv => hΓ.lftDead (h.2.1 hv), h.2.2.1.mono hΓ,
        value_wf_restore hD hΓ hΓ' (fun hr => hvars (.cyclicResLoan rfl rfl hr))
          (fun hr => hhid (.cyclicResLoan rfl rfl hr)) h.2.2.2.1,
        h.2.2.2.2.1.mono (hrev := fun η _ hl => hlive η hl) hΓ, h.2.2.2.2.2⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      exact ⟨hΓ.lftLe h.1,
        (CyclicCover.mono hΓ (fun _ => hdead) h.2.1).retarget (filterLe_ctx_restore hΓ),
        h.2.2.1, h.2.2.2.1.mono hΓ,
        (h.2.2.2.2.1.mono hΓ).retarget_alpha (filterLe_ctx_restore hΓ), h.2.2.2.2.2⟩
  | activatedResLoan α p c β f current =>
      exact ⟨hΓ.lftDead h.1, h.2.1,
        value_wf_restore hD hΓ hΓ' (fun hr => hvars (.activatedResLoan rfl rfl hr))
          (fun hr => hhid (.activatedResLoan rfl rfl hr)) h.2.2.1,
        h.2.2.2.mono hΓ⟩
  | activatedResBorrow α p β f current =>
      exact ⟨h.1,
        value_wf_restore hD hΓ hΓ' (fun hr => hvars (.activatedResBorrow rfl rfl hr))
          (fun hr => hhid (.activatedResBorrow rfl rfl hr)) h.2.1,
        h.2.2.mono hΓ⟩
  | lit q l => trivial
  | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_mono_equiv hΓ hΓ' h
  | var name v =>
      obtain ⟨τ, ht, hw, htype, hf, hwt, hforget, hcopy⟩ := h
      have hw' := value_wf_restore hD hΓ hΓ' (fun hr => hvars (.var rfl rfl hr))
          (fun hr => hhid (.var rfl rfl hr)) hw
      exact ⟨τ, ht, hw', htype.mono hΓ, hvars (.base rfl rfl), hwt,
        fun hi => (hforget hi).mono (hrev := fun η _ hl => hlive η hl) hΓ, hcopy⟩
  | tuple vs =>
      apply values_wf_of_get
      intro i hi
      exact value_wf_restore hD hΓ hΓ'
        (fun hr => hvars (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr))
        (fun hr => hhid (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr))
        (Values.WellFormed.get h i hi)
  | mutLoan vis ℓ α₀ α τ_f τs =>
      exact ⟨hΓ.lftLe h.1, fun hv => hΓ.lftDead (h.2.1 hv),
        h.2.2.1.mono hΓ, h.2.2.2.1, h.2.2.2.2⟩
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      exact ⟨hΓ.lftLe h.1, h.2.1, h.2.2.1.mono hΓ,
        (value_wf_restore hD hΓ hΓ' (fun hr => hvars (.derefMutBorrow rfl rfl hr))
          (fun hr => hhid (.derefMutBorrow rfl rfl hr))
          h.2.2.2.1).change_alpha (hHL := hHL' (.derefMutBorrow rfl rfl (.base rfl rfl)))
          (filterLe_ctx_restore hΓ), h.2.2.2.2⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none =>
          exact ⟨h.1, hΓ.lftDead h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.mono hΓ,
            h.2.2.2.2.2.1.mono hΓ, h.2.2.2.2.2.2.1, trivial⟩
      | some v =>
          exact ⟨h.1, hΓ.lftDead h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.mono hΓ,
            h.2.2.2.2.2.1.mono hΓ, h.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.1.mono hΓ (fun η _ hl => hlive η hl),
            h.2.2.2.2.2.2.2.2.1,
            value_wf_restore hD hΓ hΓ' (fun hr => hvars (.deadMutBorrow rfl rfl hr))
              (fun hr => hhid (.deadMutBorrow rfl rfl hr)) h.2.2.2.2.2.2.2.2.2⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      exact ⟨fun hv => hΓ.lftDead (h.1 hv), CyclicCover.mono hΓ (fun _ => hdead) h.2.1,
        h.2.2.1.mono hΓ, h.2.2.2.1, h.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      exact ⟨h.1, hΓ.lftDead h.2.1, h.2.2.1.mono hΓ,
        value_wf_restore hD hΓ hΓ' (fun hr => hvars (.cyclicMutBorrow rfl rfl hr))
          (fun hr => hhid (.cyclicMutBorrow rfl rfl hr))
          h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1.mono hΓ,
        h.2.2.2.2.2.2.2.1.mono hΓ, h.2.2.2.2.2.2.2.2⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      exact ⟨h.1.mono hΓ, h.2.1, h.2.2.1.mono hΓ,
        (value_wf_restore hD hΓ hΓ' (fun hr => hvars (.pinnedMutBorrow rfl rfl hr))
          (fun hr => hhid (.pinnedMutBorrow rfl rfl hr))
          h.2.2.2.1).change_alpha (hHL := hHL' (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
          (filterLe_ctx_restore hΓ), h.2.2.2.2.1, h.2.2.2.2.2.1, hΓ.lftDead h.2.2.2.2.2.2⟩
  | virtualMutLoan α₀ α v τ_f τs =>
      exact ⟨value_wf_restore hD hΓ hΓ' (fun hr => hvars (.virtualMutLoan rfl rfl hr))
          (fun hr => hhid (.virtualMutLoan rfl rfl hr)) h.1,
        hΓ.lftLe h.2.1, h.2.2.1.mono (hΓ.kill _), h.2.2.2.1.mono hΓ,
        h.2.2.2.2.1.mono (hrev := fun η _ hl => hlive η hl) hΓ, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | fakeMutLoan α v =>
      change v.WellFormed D Δ Γ Α allowDead at h
      change v.WellFormed D Δ Γ' Α allowDead
      exact value_wf_restore hD hΓ hΓ' (fun hr => hvars (.fakeMutLoan rfl rfl hr))
          (fun hr => hhid (.fakeMutLoan rfl rfl hr)) h
  | shrLoan vis ℓ α v =>
      refine ⟨?_, value_wf_restore hD hΓ hΓ' (fun hr => hvars (.shrLoan rfl rfl hr))
          (fun hr => hhid (.shrLoan rfl rfl hr)) h.2⟩
      intro hv
      rcases h.1 hv with hd | ⟨γ, hγ, hl, hn⟩
      · exact Or.inl ⟨hd.1, hΓ.lftDead hd.2⟩
      · exact Or.inr ⟨γ, hγ, hΓ.lftLe hl, fun hd => hn (hdead γ hd)⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      exact ⟨hΓ.lftLe h.1, h.2.1.mono hΓ, h.2.2.1, h.2.2.2⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => exact ⟨hΓ.lftDead h.1, h.2.1, h.2.2.1.mono hΓ, h.2.2.2.1, trivial⟩
      | some v =>
          exact ⟨hΓ.lftDead h.1, h.2.1, h.2.2.1.mono hΓ, h.2.2.2.1,
            h.2.2.2.2.1.mono hΓ (fun η _ hl => hlive η hl), h.2.2.2.2.2.1,
            value_wf_restore hD hΓ hΓ' (fun hr => hvars (.deadShrBorrow rfl rfl hr))
              (fun hr => hhid (.deadShrBorrow rfl rfl hr)) h.2.2.2.2.2.2⟩
  | box v =>
      change v.WellFormed D Δ Γ Α allowDead at h
      change v.WellFormed D Δ Γ' Α allowDead
      exact value_wf_restore hD hΓ hΓ' (fun hr => hvars (.derefBox rfl rfl hr))
          (fun hr => hhid (.derefBox rfl rfl hr)) h
  | adt T n cons αs τs vs ηs ζ φ =>
      have hvs := h.adt_values
      obtain ⟨T_d, hd, hshape, hα, hτ, hmlt, hcons₃, hnc, hlen, hc, ht, -, hwt⟩ := h
      refine ⟨T_d, hd, hshape,
        fun αs θ₀ he => let h := hα αs θ₀ he; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hΓ⟩,
        hτ, hmlt, hcons₃, hnc, hlen, hc,
        fun hcons i hi hi' => (ht hcons i hi hi').mono (hΓ.kill ζ), ?_, hwt⟩
      apply values_wf_of_get
      intro i hi
      exact value_wf_restore hD hΓ hΓ'
        (fun hr => hvars (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr))
        (fun hr => hhid (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr))
        (hvs.get i hi)
  | bot v τ =>
      cases v with
      | none => exact h
      | some v =>
          exact ⟨h.1.mono (hrev := fun η _ hl => hlive η hl) hΓ, h.2.1,
            value_wf_restore hD hΓ hΓ' (fun hr => hvars (.bot rfl rfl hr))
          (fun hr => hhid (.bot rfl rfl hr)) h.2.2.1,
            h.2.2.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
      | decreasing_tactic
      | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.tuple.sizeOf_spec]
        omega
      | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.adt.sizeOf_spec]
        omega

/-- All cross-frame linkage transports with semantic context order; only
opaque payloads and the unchanged concretization require frozen provenance. -/
theorem wellFormedAndLive_restore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ)
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hvars : ∀ p ∈ Ω.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ')
    (hfresh : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ' Ω := by
  have hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α := by
    intro α ha
    by_contra hn
    exact (hΓ'.2 α hn).not_live ha
  have hlive' : ∀ α, BC.LftLive Γ' α → BC.LftLive Γ α := by
    intro α ha
    by_contra hn
    cases hΓ.2 α hn with
    | dead hdeq hd => cases hdeq; exact hd ha
    | emptyDead hdeq => cases hdeq
  have hfresh' : ∀ x ∈ Ω.hidden, x ∉ Γ'.live := fun x hx hl => hfresh x hx (hlive' x hl)
  have hΓh := Env.hctx_le_mono (Ω := Ω) hΓ hfresh hfresh'
  have hΓ'h := Env.hctx_le_mono (Ω := Ω) hΓ' hfresh' hfresh
  have hliveh : ∀ α, BC.LftLive (Env.hctx Γ Ω) α →
      BC.LftLive (Env.hctx Γ' Ω) α := by
    intro α hl
    rcases (Env.hctx_live_mem_iff Γ _ _).1 hl with hl | hl
    · exact (Env.hctx_live_mem_iff Γ' _ _).2 (Or.inl (hlive α hl))
    · exact (Env.hctx_live_mem_iff Γ' _ _).2 (Or.inr hl)
  refine
    { declsWf := h.declsWf
      tyVarsWf := hty
      bindingsWf := fun p hp => value_wf_restore h.declsWf hΓh hΓ'h
        (fun hr => (hvars p hp hr).mono (Env.frozen_subset_hctx Γ' Ω))
        (fun hr η hη => (Env.hctx_live_mem_iff _ _ η).2
          (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hr.hidden_subset η hη⟩)))
        (h.bindingsWf p hp)
      symbolicAgreement := h.symbolicAgreement
      symbolicConditionalAgreement := h.symbolicConditionalAgreement
      conditionalAgreement := h.conditionalAgreement
      mlToMbH := ?_
      mbToMlH := ?_
      cmlToCmbH := ?_
      cmbToCmlH := ?_
      rlToRbH := by
        intro π res vis ℓ a₀ b₀ b α p f ts current hr
        obtain ⟨π_b, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hp, hf⟩ := h.rlToRbH hr
        exact ⟨π_b, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hp.mono hΓh, hf.mono hΓh⟩
      rbToRlH := by
        intro π res_b ℓ a₀ α b₀ β p f_0 f ts hr
        obtain ⟨π_l, res, vis, a_l, b_l, p_l, f_l, ts_l, current, hl, hp, hf⟩ := h.rbToRlH hr
        exact ⟨π_l, res, vis, a_l, b_l, p_l, f_l, ts_l, current, hl, hp.mono hΓh, hf.mono hΓh⟩
      crlToCrbH := by
        intro π vis ℓ A b₀ β f ts current hr
        obtain ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrbH hr
        exact ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, ht.mono hΓh, hf.mono hΓh⟩
      crbToCrlH := by
        intro π ℓ A b₀ β f_0 f p ts hr
        obtain ⟨π_l, vis, b_l, f_l, ts_l, current, hl, ht, hf⟩ := h.crbToCrlH hr
        exact ⟨π_l, vis, b_l, f_l, ts_l, current, hl, ht.mono hΓh, hf.mono hΓh⟩
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      sbToSlH := ?_
      allLive := fun p hp => Value.AllValidLifetimes.hctx_iff.mpr <|
        Value.AllValidLifetimes.hctx_iff.mp <| Value.AllValidLifetimes.monoLive hliveh <|
          Value.AllValidLifetimes.hctx_iff.mpr (Value.AllValidLifetimes.hctx_iff.mp <| h.allLive p hp) }
  · intro π vis ℓ α₀ α τ_f τs hr
    obtain ⟨π', β₀, β, τ_p₀, τ_p, v, hr', hrel⟩ := h.mlToMbH hr
    exact ⟨π', β₀, β, τ_p₀, τ_p, v, hr', hrel.mono hΓh⟩
  · intro π ℓ α₀ α τ_p₀ τ_p v hr
    obtain ⟨π', vis, β₀, β, τ_f, τs, hr', hrel⟩ := h.mbToMlH hr
    exact ⟨π', vis, β₀, β, τ_f, τs, hr', hrel.mono hΓh⟩
  · intro π vis ℓ A α τ_f τs hr
    obtain ⟨π', β, τ_p_0, τ_p, τ_c_0, τ_c, v, hr', ht⟩ := h.cmlToCmbH hr
    exact ⟨π', β, τ_p_0, τ_p, τ_c_0, τ_c, v, hr', ht.mono hΓh⟩
  · intro π ℓ A β τ_p_0 τ_p τ_c_0 τ_c v hr
    obtain ⟨π', vis, α, τ_f, τs, hr', ht⟩ := h.cmbToCmlH hr
    exact ⟨π', vis, α, τ_f, τs, hr', ht.mono hΓh⟩
  · intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π_l, vis, β, v_l, hr', hl, hs⟩ := h.sbToSlH hr
    exact ⟨π_l, vis, β, v_l, hr', hΓh.lftLe hl, hs.mono hΓh⟩

/-- The held values lie in the current frame. -/
private theorem held_le_curFrame (held : List Value) (Ω : Env) :
    held.length ≤ (Env.consAnonList held Ω).curFrame.bindings.length := by
  induction held with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
      simp only [Env.consAnonList]
      rw [Env.curFrame_consAnon]
      simp only [Env.consAnon, Env.bindings_cons_binding, List.length_cons]
      exact Nat.succ_le_succ ih

/-- Proof-only: the part of `outer_revealed_covered` in the caller's context `Γ` that the callee's
    invariant does not carry, for the hard initial lifetimes frozen in the callee's context (`F`)
    but not in `Γ`, with the hidden lifetimes `X`, typed in `G` (the counterpart of
    `Env.CallerKillSteps`). -/
def Env.CallerRevealedCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (F : Finset Lifetime) (X : List Lifetime) (G : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value) (Q₀ : PathElems) (e : PathElem) (R : PathElems)
    (y c u : Value),
    (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
    root.VisibleAlong Q₀ → Read root Q₀ y → y.IsContentContainer → y.childAt e = some c →
    Read c R u → root.ForgetFreeAlong (Q₀ ++ e :: R) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (∃ a ∈ u.hardInitLfts, a ∈ F ∧ a ∉ Γ.frozen ∧ a ∉ X) →
    ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC

/-- **The E2 family at the return** (R2c, w1; route K from the callee's `sim_inv` plus the call's
    stored facts). `Γ` (the callee's context) and `Γ'` (the caller's) have the same live lifetimes
    and derivable orderings, so `dead_forms` and `pinned_dead_forms` move from `Γ` to `Γ'` (`prot`
    is unchanged). `dead_forms_outer` moves too, except for an initial lifetime
    in the class `Γ.frozen ∪ frz(Γ, Ω)` of the callee but not in the class of `Γ'`: if it is in
    `Γ.frozen` (a caller-live lifetime frozen at the call), a visible position is frozen in `Γ'`
    by `outer_frozen` (`houter`), and an invisible one is typed by the caller's stored kill-steps
    (`hkill`).

    The remaining subjects, a dead borrow outside the current frame whose initial lifetime is in
    `frz(Γ, Ω) \ (Γ'.frozen ∪ frz(Γ', Ω))` (a hidden lifetime reached from a caller-live lifetime
    only), were the residue **R-RET-FRZ**, routed through the bridge
    `Env.CoreSimInvariant.kitTODO` until round 13. No state-local source exists at the restored
    state (`reports/bc3-w1-r12.md` Checkpoint 6): the callee's `dead_forms_outer` stores only the
    frozen escape. They take the caller's own `dead_forms_outer` at the call, carried across the
    body at its hidden subjects by `Env.KillCarry.outer` (`Env.OuterFormsCarry`, typed in the body's
    own contexts with the escape relative to the caller's frozen set) and converted to `Γ'` once,
    at the return (`hdo`, `ExecutionStep`'s `hdo_b`; `reports/bc3-w1-r13.md` Checkpoint 4). -/
theorem restore_e2_family {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {held : List Value} {Ω : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hlive' : ∀ x ∈ Γ'.live, x ∈ Γ.live)
    (houter : Env.OuterFrozen Γ' (Env.consAnonList held Ω))
    (hkill : Env.CallerKillSteps D Δ Γ' Γ.frozen (Env.hctx Γ' (Env.consAnonList held Ω))
      (Env.consAnonList held Ω))
    (hdo : Env.OuterFormsF D Δ (Env.hctx Γ' (Env.consAnonList held Ω)) Γ'.frozen 1
      (Env.consAnonList held Ω))
    (h : Env.SimInvariant D Δ Γ held Ω)
    (hkT : Env.SimKitB D Δ Γ' (Env.consAnonList held Ω)) :
    Env.SimKitH D Δ Γ' held Ω := by
  have hle := Env.hctx_le_mono hΓ h.hiddenWf.not_live
    fun x hx hl => h.hiddenWf.not_live x hx (hlive' x hl)
  have hback : ∀ {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead (Env.consAnonList held Ω) π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      (Env.consAnonList held Ω).OutsideCurFrame π_b → α₀ ∈ Γ.frozen →
      HasType D Δ (Env.hctx Γ' (Env.consAnonList held Ω)) ∅ w τ_p ∨
        α₀ ∈ Γ'.frozen ∪ Env.frz Γ' (Env.consAnonList held Ω) := by
    rintro ⟨i, Q⟩ ℓ α₀ τ_p_0 τ_p w hr hout hfr
    by_cases hfr' : α₀ ∈ Γ'.frozen
    · exact .inr (Finset.mem_union_left _ hfr')
    by_cases hvis : (Env.consAnonList held Ω).VisiblePath ⟨i, Q⟩
    · obtain ⟨x, root, hroot, hva⟩ := hvis
      obtain ⟨b, v, hb, hrv⟩ := EnvRead.iff_bindings.mp hr
      change (Env.consAnonList held Ω).bindings[i]? = _ at hroot
      rw [hb] at hroot
      cases hroot
      have hi : (Env.consAnonList held Ω).curFrame.bindings.length ≤ i := by
        unfold Env.OutsideCurFrame at hout
        simpa using hout
      have hmem : (BC.Binder.named x, root) ∈ (Env.consAnonList held Ω).outFrames.bindings := by
        rw [(Env.consAnonList held Ω).bindings_eq_curFrame_append,
          List.getElem?_append_right hi] at hb
        rw [Env.outFrames_bindings]
        exact List.mem_of_getElem? hb
      have h0 := houter x root hmem (Finset.mem_union_right _ (Read.mutBorrow_initLft hrv hva))
      rw [Env.hctx_frozen] at h0
      exact .inr h0
    · exact .inl ((hkill ⟨i, Q⟩ ℓ α₀ none τ_p_0 τ_p w hr hvis hout hfr hfr' (.inl rfl)).1 (.inl rfl))
  refine ⟨hkT.pmbAnchorsHidden, hkT.phiFoldExists, .of_deadFormsOuter ?_⟩
  · intro π_b ℓ α₀ τ_p_0 τ_p w hr hx hout
    rcases h.deadFormsOuter π_b ℓ α₀ τ_p_0 τ_p w hr hx hout with hf | hz
    · exact .inl (HasType.mono hle hf)
    rcases Finset.mem_union.mp hz with hfr | hfrz
    · exact hback hr hout hfr
    exact hdo.deadFormsOuter hr hx hout
      (List.mem_toFinset.mp (Env.frz_subset_hidden Γ (Env.consAnonList held Ω) hfrz))

/-- Restore the full held invariant without discarding the selected result
or any original-context frozen obligation. The provenance inputs must be
established by the selected realization, not inferred from an arbitrary body. -/
theorem simInvariant_restore_held {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {held : List Value} {Ω : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ)
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hvars : ∀ p ∈ (Env.consAnonList held Ω).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ')
    (houter : Env.OuterFrozen Γ' (Env.consAnonList held Ω))
    (hanch : Env.OuterAnchStoredP_m155I Γ' (Env.consAnonList held Ω))
    (hkill : Env.CallerKillSteps D Δ Γ' Γ.frozen (Env.hctx Γ' (Env.consAnonList held Ω))
      (Env.consAnonList held Ω))
    (hrev : Env.CallerRevealedCovered D Δ Γ' Γ.frozen (Env.consAnonList held Ω).hidden
      (Env.hctx Γ' (Env.consAnonList held Ω)) (Env.consAnonList held Ω))
    (hkillV : Env.CallerKillStepsV D Δ (fun α₀ a => α₀ ∉ (Env.consAnonList held Ω).hidden ∧
        a ∈ Γ.frozen ∧ α₀ ∈ Γ.frozen ∧ (a ∉ Γ'.frozen ∨ α₀ ∉ Γ'.frozen))
      (Env.hctx Γ' (Env.consAnonList held Ω)) (Env.consAnonList held Ω))
    (hdo : Env.OuterFormsF D Δ (Env.hctx Γ' (Env.consAnonList held Ω)) Γ'.frozen 1
      (Env.consAnonList held Ω))
    (h : Env.SimInvariant D Δ Γ held Ω)
    (hgap : Env.RestoreLandedGap_m21w3 D Γ'.live Γ'.frozen (Env.consAnonList held Ω)) :
    Env.SimInvariant D Δ Γ' held Ω := by
  have hlive' : ∀ x ∈ Γ'.live, x ∈ Γ.live := by
    intro α ha
    by_contra hn
    cases hΓ.2 α hn with
    | dead hdeq hd => cases hdeq; exact hd ha
    | emptyDead hdeq => cases hdeq
  have hlive : Γ.live ⊆ Γ'.live := by
    intro α ha
    by_contra hn
    cases hΓ'.2 α hn with
    | dead hdeq hd => cases hdeq; exact hd ha
    | emptyDead hdeq => cases hdeq
  obtain ⟨hnd, hdisj, hnamed, hanchors⟩ := h.hiddenWf
  have hdisj' : (Env.consAnonList held Ω).hidden.toFinset ∩ Γ'.lifetimes = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨hxh, hxl⟩ := Finset.mem_inter.mp hx
    have hxΓ : x ∈ Γ.lifetimes :=
      (BC.LftCtx.mem_lifetimes_iff_live Γ).2 (hlive' x ((BC.LftCtx.mem_lifetimes_iff_live Γ').1 hxl))
    have hmem : x ∈ (Env.consAnonList held Ω).hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨hxh, hxΓ⟩
    rw [hdisj] at hmem
    exact Finset.notMem_empty x hmem
  have hleX := BC.Ctx.Le.extend_nil_mono hΓ h.hiddenWf.not_live
    fun x hx hl => h.hiddenWf.not_live x hx (hlive' x hl)
  have hle := Env.hctx_le_mono hΓ h.hiddenWf.not_live
    fun x hx hl => h.hiddenWf.not_live x hx (hlive' x hl)
  have hcore : Env.CoreSimInvariant D Δ Γ' held Ω :=
    ⟨wellFormedAndLive_restore hΓ hΓ' hty hvars h.hiddenWf.not_live
      h.core.wellFormedAndLive,
      Env.AnonDroppable.mono hle h.core.anonDroppable
        (fun η hη => (Env.hctx_live_mem_iff _ _ η).2
          (Or.inr (by rw [Env.hidden_consAnonList]; exact List.mem_append_right _ hη))), houter, hanch⟩
  have hkT : Env.SimKitB D Δ Γ' (Env.consAnonList held Ω) :=
    ⟨h.pmbAnchorsHidden.mono fun x hx => (Env.hctx_live_mem_iff Γ _ x).2
        ((Env.hctx_live_mem_iff Γ' _ x).1 hx |>.imp_left (hlive' x)),
      h.phiFoldExists⟩
  have hkh : Env.SimKitH D Δ Γ' held Ω :=
    restore_e2_family hΓ hlive' houter hkill hdo h hkT
  -- the caller's stored landing clauses (w3's landing carry, round m22; stored form, m98I)
  obtain ⟨hlo, hplo⟩ := h.restoreLandedOuter_m98I hlive' hgap
  refine Env.SimInvariant.Base.toSimBO_m98I (hk := hkT) (hkh := hkh) (hhh := h.hiddenWfHeld)
    (hlo := hlo) (hplo := hplo)
    /- `fks_view_hid` (round m114D): no carry, `restore_m112D`'s argument — the live lifetimes
       grow (`hlive`), so does `prot`, and the form moves along `hle` -/
    (hfva := fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hh hnp ha hex =>
      HasType.mono (hle.kill _) (h.fksViewHidUnprot π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hh
        (fun hp => hnp (Env.reach_mono hlive hp)) ha hex)) ⟨hcore,
    h.closedCycles, h.borrowDepAcyclic, ⟨hnd, hdisj', hnamed, hanchors⟩,
    h.hiddenPinned.mono_live hlive, ?_, ?_,
    ?_, fun b v hv => (h.anchorsContained b v hv).ctxLe (Env.hctx_le hleX fun _ _ h _ => .inl h), hvars,
    h.hiddenPinned2.of_named (fun _ _ hi => .inl hi) (fun _ ha => ha) (fun _ ha => ha)
      (fun _ hp => hp) hlive, h.anchorsAcyclic, Env.FrozenKillSteps2W.ofReal ?_⟩
  · intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
    obtain ⟨π_l, vis, α_l, τ_f, τs, hl, hsub, htyp⟩ :=
      h.pinnedLinks π_b ℓ α₀ _ τ_p_0 τ_p τ_c v_c hr
    exact ⟨π_l, vis, α_l, τ_f, τs, hl, BC.Subtype.mono hle hsub, HasType.mono hle htyp⟩
  · /- The borrows outside the current frame whose initial lifetime is frozen in `Γ` (the
       callee's context) but not in `Γ'` (the caller's) keep the kill-steps carried across the
       call (`hkill`); the others keep those of `Γ`. -/
    have hfks := h.frozenKillSteps
    have hP : Env.prot Γ' (Env.consAnonList held Ω) = Env.prot Γ (Env.consAnonList held Ω) :=
      Env.prot_congr (Finset.Subset.antisymm (fun x hx => hlive' x hx) hlive) rfl rfl
    refine ⟨?_, ?_⟩
    · intro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcase, hfold⟩
      by_cases hres_case : (Env.consAnonList held Ω).OutsideCurFrame π_b ∧ α₀ ∈ Γ.frozen ∧
          α₀ ∉ Γ'.frozen
      · obtain ⟨hout, hfrΓ, hfrΓ'⟩ := hres_case
        exact hkill π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hfrΓ hfrΓ'
          (.inr fun hi => hfold hi.chain)
      · have hcase' : α₀ ∈ (Env.consAnonList held Ω).hidden.toFinset \
              Env.prot Γ (Env.consAnonList held Ω) ∨
            ((Env.consAnonList held Ω).OutsideCurFrame π_b ∧
              α₀ ∉ Γ.frozen ∪ (Env.consAnonList held Ω).hidden.toFinset) := by
          rcases hcase with hh | ⟨hout, hfr'⟩
          · simp only [hP] at hh
            exact Or.inl hh
          · refine Or.inr ⟨hout, fun hm => ?_⟩
            rcases Finset.mem_union.mp hm with hfr | hh
            · exact hres_case ⟨hout, hfr, fun h' => hfr' (Finset.mem_union_left _ h')⟩
            · exact hfr' (Finset.mem_union_right _ hh)
        obtain ⟨h₁, h₂⟩ := hfks.1 π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcase', hfold⟩
        exact ⟨fun hc => HasType.mono hle (h₁ hc),
          fun hα => HasType.mono (hle.kill (some α₀)) (h₂ hα)⟩
    · intro π_b ℓ α₀ α τ_p_0 τ_p w hr hcase hfold hheld
      have hcase' : α₀ ∈ (Env.consAnonList held Ω).hidden.toFinset \
            Env.prot Γ (Env.consAnonList held Ω) ∨
          ((Env.consAnonList held Ω).OutsideCurFrame π_b ∧
            α₀ ∉ Γ.frozen ∪ (Env.consAnonList held Ω).hidden.toFinset) := by
        rcases hcase with hh | ⟨hout, -⟩
        · simp only [hP] at hh
          exact Or.inl hh
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpos, -, hlt, -⟩ := hheld
          have hle₀ := held_le_curFrame held Ω
          unfold Env.OutsideCurFrame at hout
          omega
      exact HasType.mono hle (hfks.2 π_b ℓ α₀ α τ_p_0 τ_p w hr hcase' hfold hheld)
  · /- The hard lifetimes frozen in `Γ` but not in `Γ'` are covered by the carried copy
       (`hrev`); the others by `outer_revealed_covered` in `Γ`. -/
    intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, hfz, hh⟩
    by_cases hfr : a ∈ Γ.frozen
    · obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ :=
        hrev x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb ⟨a, ha, hfr, hfz, hh⟩
      exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩
    · obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ :=
        h.outerRevealedCovered x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb
          ⟨a, ha, hfr, hh⟩
      exact ⟨R₁, R₂, w, hR, hw, Α, inside, hf.mono hle⟩
  · /- FKS v2 (design v17.1 lemma 27): a subject of `Γ'` whose initial lifetime is frozen in `Γ`
       (the callee's context) but not in `Γ'` takes the carried kill-steps (`hkill`); an
       outer-view subject of `Γ'` that is none of `Γ` has both lifetimes frozen in `Γ` and takes
       the carried outer-view kill-steps (`hkillV`, G-10); the others are subjects of `Γ`. -/
    have hS := h.fks2
    have hP : Env.prot Γ' (Env.consAnonList held Ω) = Env.prot Γ (Env.consAnonList held Ω) :=
      Env.prot_congr (Finset.Subset.antisymm (fun x hx => hlive' x hx) hlive) rfl rfl
    refine Env.FrozenKillStepsHeld2.of_parts ?_ ?_
    · intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hcase hfold
      by_cases hres_case : (Env.consAnonList held Ω).OutsideCurFrame π_b ∧ α₀ ∈ Γ.frozen ∧
          α₀ ∉ Γ'.frozen
      · obtain ⟨hout, hfrΓ, hfrΓ'⟩ := hres_case
        obtain ⟨h₁, h₂⟩ := hkill π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hfrΓ hfrΓ'
          (.inr fun hi => hfold hi.chain)
        refine ⟨fun hl => h₁ ?_, h₂⟩
        rcases hl with hl | hl | hl | ⟨hh, -⟩
        · exact .inl hl
        · exact .inr hl
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpos, -, hlt, -⟩ := hl
          have hle₀ := held_le_curFrame held Ω
          unfold Env.OutsideCurFrame at hout
          omega
        · exact absurd (Γ.frozenLive hfrΓ) (h.hiddenWf.not_live α₀ (List.mem_toFinset.mp hh))
      · have hcase' : Env.FksSubject Γ (Env.consAnonList held Ω) π_b α₀ := by
          rcases hcase with hh | ⟨hout, hfr'⟩
          · exact .inl (hP ▸ hh)
          · refine .inr ⟨hout, fun hm => ?_⟩
            rcases Finset.mem_union.mp hm with hfr | hh
            · exact hres_case ⟨hout, hfr, fun h' => hfr' (Finset.mem_union_left _ h')⟩
            · exact hfr' (Finset.mem_union_right _ hh)
        obtain ⟨h₁, h₂⟩ := hS.main π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hcase' hfold
        exact ⟨fun hc => HasType.mono hle (h₁ hc),
          fun hα => HasType.mono (hle.kill (some α₀)) (h₂ hα)⟩
    · rintro π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, hout, hh, hfr⟩
      by_cases hold : a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen
      · exact HasType.mono (hle.kill (some a))
          (hS.outer π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, hout, hh, hold⟩)
      · simp only [not_or, not_not] at hold
        exact hkillV π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout
          ⟨fun hm => hh (List.mem_toFinset.mpr hm), hold.1, hold.2, hfr⟩

/-- Original caller well-formedness supplies frozen provenance for every
opaque payload, including payloads inside a held argument. -/
theorem var_payload_frozen_of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v w : Value} {P : PathElems} {name : String}
    (hw : v.WellFormed D Δ Γ Α allowDead) (hr : Read v P (.var name w))
    (hD : D.WellFormed := by assumption) :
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
    ⟨fun _ hc => .assum hc, fun _ hn => .dead rfl hn⟩
  refine ⟨⟨?_, ?_⟩, hcon, ?_⟩
  · intro c hc
    have he := h.2.2 c.shorter c.longer (.assum hc)
    exact hback.lftLe he
  · intro α hn
    exact .dead rfl (fun ha => hn ((hl α).mpr ha))
  · intro α hn
    exact .dead rfl (fun ha => hn ((hl α).mp ha))

/-- Once a selected body retains opaque-payload and outer-frame provenance,
return restores the original caller context while keeping arbitrary held
values and their counted dependency graph unchanged. -/
theorem return_restore_held {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : BC.LftCtx}
    {held : List Value} {Ω : Env}
    (hΓ : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ p ∈ (Env.consAnonList held Ω).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ)
    (houter : Env.OuterFrozen Γ (Env.consAnonList held Ω))
    (hanch : Env.OuterAnchStoredP_m155I Γ (Env.consAnonList held Ω))
    (hkill : Env.CallerKillSteps D Δ Γ Γ_b.frozen (Env.hctx Γ (Env.consAnonList held Ω))
      (Env.consAnonList held Ω))
    (hrev : Env.CallerRevealedCovered D Δ Γ Γ_b.frozen (Env.consAnonList held Ω).hidden
      (Env.hctx Γ (Env.consAnonList held Ω)) (Env.consAnonList held Ω))
    (hkillV : Env.CallerKillStepsV D Δ (fun α₀ a => α₀ ∉ (Env.consAnonList held Ω).hidden ∧
        a ∈ Γ_b.frozen ∧ α₀ ∈ Γ_b.frozen ∧ (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen))
      (Env.hctx Γ (Env.consAnonList held Ω)) (Env.consAnonList held Ω))
    (hdo : Env.OuterFormsF D Δ (Env.hctx Γ (Env.consAnonList held Ω)) Γ.frozen 1
      (Env.consAnonList held Ω))
    (h : Env.SimInvariant D Δ Γ_b held Ω)
    (hgap : Env.RestoreLandedGap_m21w3 D Γ.live Γ.frozen (Env.consAnonList held Ω)) :
    Env.SimInvariant D Δ Γ held Ω := by
  obtain ⟨hc, hc'⟩ := return_context_transport hΓ hcon
  exact simInvariant_restore_held hc hc' hty hvars houter hanch hkill hrev hkillV hdo h hgap

end BorrowCheck.LLBCA.Call

end
