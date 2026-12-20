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
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RForms297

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
  | variants T n τs vs V =>
      obtain ⟨hnone, hdecl, hvs⟩ := h
      refine ⟨hnone, hdecl, ?_⟩
      apply values_wf_of_get
      intro i hi
      exact value_wf_restore hD hΓ hΓ'
        (fun hr => hvars (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl hr))
        (fun hr => hhid (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl hr))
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
      | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.variants.sizeOf_spec]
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
  have hΓh := Env.hctx_le_mono (Ω := Ω) hΓ hfresh hfresh' (fun c _ h => hlive _ h)
  have hΓ'h := Env.hctx_le_mono (Ω := Ω) hΓ' hfresh' hfresh (fun c _ h => hlive' _ h)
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
    (hΓ : BC.Ctx.Le Γ Γ') (hlive : ∀ x ∈ Γ.live, x ∈ Γ'.live) (hlive' : ∀ x ∈ Γ'.live, x ∈ Γ.live)
    (houter : Env.OuterFrozen Γ' (Env.consAnonList held Ω))
    (hkill : Env.CallerKillSteps D Δ Γ' Γ.frozen (Env.hctx Γ' (Env.consAnonList held Ω))
      (Env.consAnonList held Ω))
    (hdo : Env.OuterFormsF D Δ (Env.hctx Γ' (Env.consAnonList held Ω)) Γ'.frozen 1
      (Env.consAnonList held Ω))
    (h : Env.SimInvariant D Δ Γ held Ω)
    (hkT : Env.SimKitB D Δ Γ' (Env.consAnonList held Ω)) :
    Env.SimKitH D Δ Γ' held Ω := by
  have hle := Env.hctx_le_mono hΓ h.hiddenWf.not_live
    (fun x hx hl => h.hiddenWf.not_live x hx (hlive' x hl)) (fun c _ hl => hlive _ hl)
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

end BorrowCheck.LLBCA.Call

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### The kill-step kit at the return: the split (round m226B; moved here from
    `Call/Frame/RestoreKS226.lean` by round m290B, where the return reads it) -/

section RestoreSplit

variable {D : BC.DeclCtx} {Δ : TyVarCtx}


/-- Class (a): the KS-a subjects of the caller's context `Γ'` whose initial lifetime is
    frozen-reached in the callee's context `Γ`. -/
def Env.RestoreClassA_m209C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : LftCtx) (E : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ¬ E.InsideFoldedHidingChain π_b α₀ → E.OutsideCurFrame π_b → ¬ E.VisiblePath π_b →
    α₀ ∈ E.hidden.toFinset → α₀ ∈ Env.prot Γ' E → α₀ ∉ Γ'.frozen ∪ Env.frz Γ' E →
    α₀ ∈ Env.frz Γ E →
    HasType D Δ ((Env.hctx Γ' E).killOpt (some α₀)) ∅ w τ_p

/-- Class (a′) (round m287A, `reports/bc3-wI-m281.md` cp. 5): the P2-K-H subjects of the caller's
    context `Γ'` whose initial lifetime is frozen-reached in the callee's context `Γ` — the pairs of
    class (a) at a hidden view, concluded at the view. A ghost carry (`reports/bc3-wC-m283.md`
    cp. 3), supplied by row `Env.SimKitOpen.bridge` until round m342B, now from the body's
    reach-tracked carry (`Env.restoreClassAH_of_rForms_m297A`). -/
def Env.RestoreClassAH_m287A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : LftCtx) (E : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    E.OutsideCurFrame π_b → ¬ E.VisiblePath π_b →
    a ∈ E.hidden.toFinset → a ∈ Env.prot Γ' E → a ∉ Env.frz Γ' E →
    a ≠ α₀ → a ∈ Env.frz Γ E →
    HasType D Δ ((Env.hctx Γ' E).killOpt (some a)) ∅ w τ_p

/-- Class (b): the KS-b subjects of `Γ'` whose view is frozen in the callee's context `Γ` (P2-K-W
    since round m278B: no protection gate). -/
def Env.RestoreClassB_m209C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : LftCtx) (E : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ E.VisiblePath π_b →
    E.OutsideCurFrame π_b → α₀ ∈ E.hidden.toFinset →
    a ∉ E.hidden.toFinset → a ∉ Γ'.frozen → a ∈ Γ.frozen →
    HasType D Δ ((Env.hctx Γ' E).killOpt (some a)) ∅ w τ_p

/-- The live lifetimes of a killed context only shrink along a context order whose target has no
    more live lifetimes. -/
theorem BC.LftCtx.kill_live_subset_m209C {Γ Γ' : LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    (hlive' : ∀ x ∈ Γ'.live, x ∈ Γ.live) (A : Finset Lifetime) :
    (Γ'.kill A).live ⊆ (Γ.kill A).live := by
  intro x hx
  simp only [BC.LftCtx.kill, Finset.mem_filter] at hx ⊢
  refine ⟨hlive' x hx.1, fun ⟨α, hα, hle⟩ => hx.2 ⟨α, hα, hΓ.lftLe hle⟩⟩

/-- **The split at the return** (the case analysis `Call.simInvariant_restore_held` would do
    inline): the three kill-step conjuncts at the caller's context from the callee's and the three
    new-subject classes ((a′) since round m287A). No row. -/
theorem Env.simKitKS_restore_split_m209C {Γ Γ' : LftCtx} {E : Env}
    (hlive' : ∀ x ∈ Γ'.live, x ∈ Γ.live) (hlive : Γ.live ⊆ Γ'.live)
    (hle : BC.Ctx.Le (Env.hctx Γ E) (Env.hctx Γ' E))
    (hnl : ∀ x ∈ E.hidden, x ∉ Γ.live)
    (hA₀ : Env.OuterProtKillForms D Δ Γ E) (hB₀ : Env.FksViewKillProt D Δ Γ E)
    (hAH₀ : Env.OuterProtKillFormsH_m281I D Δ Γ E)
    (hA : Env.RestoreClassA_m209C D Δ Γ Γ' E) (hB : Env.RestoreClassB_m209C D Δ Γ Γ' E)
    (hAH : Env.RestoreClassAH_m287A D Δ Γ Γ' E) :
    Env.OuterProtKillForms D Δ Γ' E ∧ Env.FksViewKillProt D Δ Γ' E ∧
      Env.OuterProtKillFormsH_m281I D Δ Γ' E := by
  have hP : Env.prot Γ' E = Env.prot Γ E :=
    Env.prot_congr (Finset.Subset.antisymm (fun x hx => hlive' x hx) hlive) rfl rfl
  refine ⟨?_, ?_, ?_⟩
  · intro π ℓ α₀ a τ0 τp w hr hifhc hout hnv hh hp hnf
    by_cases hz : α₀ ∈ Env.frz Γ E
    · exact hA π ℓ α₀ a τ0 τp w hr hifhc hout hnv hh hp hnf hz
    · refine HasType.mono (hle.kill _) (hA₀ π ℓ α₀ a τ0 τp w hr hifhc hout hnv hh (hP ▸ hp) ?_)
      intro hm
      rcases Finset.mem_union.mp hm with hfr | hfz
      · exact hnl α₀ (List.mem_toFinset.mp hh) (Γ.frozenLive hfr)
      · exact hz hfz
  · intro π ℓ α₀ a τ0 τp w hr hnv hout hh hah haf
    by_cases hz : a ∈ Γ.frozen
    · exact hB π ℓ α₀ a τ0 τp w hr hnv hout hh hah haf hz
    · exact HasType.mono (hle.kill _) (hB₀ π ℓ α₀ a τ0 τp w hr hnv hout hh hah hz)
  · intro π ℓ α₀ a τ0 τp w hr hout hnv ha hp hnf hne
    by_cases hz : a ∈ Env.frz Γ E
    · exact hAH π ℓ α₀ a τ0 τp w hr hout hnv ha hp hnf hne hz
    · exact HasType.mono (hle.kill _)
        (hAH₀ π ℓ α₀ a τ0 τp w hr hout hnv ha (hP ▸ hp) hz hne)

/-- **Class (b) from the view-tracked carry** (round m290B): the carried kill-steps at the views
    frozen in the callee only (`Call.Env.KillStepsCarryVT`, every initial lifetime) are class (b). -/
theorem Env.restoreClassB_of_viewCarry_m290B {Γ Γ' : LftCtx} {E : Env}
    (h : Call.Env.CallerKillStepsV D Δ (fun _ a => a ∈ Γ.frozen \ Γ'.frozen) (Env.hctx Γ' E) E) :
    Env.RestoreClassB_m209C D Δ Γ Γ' E := by
  intro π ℓ α₀ a τ0 τp w hr hnv hout _ _ haf hz
  exact h π ℓ α₀ a τ0 τp w hr hnv hout (Finset.mem_sdiff.mpr ⟨hz, haf⟩)

end RestoreSplit

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/- Round m342B: moved here from `Call/Frame/RReturn297.lean` (same names). -/

/-- **Class (a) at the return from the reach-tracked forms** (round m297A): at a hidden view the
    forms give the kill-step at the view, which is below `α₀` (`viewLe`); otherwise at `α₀`. -/
theorem _root_.BorrowCheck.LLBCA.Env.restoreClassA_of_rForms_m297A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E : Env} {allowDead : Bool}
    (_hwf : Env.WellFormed D Δ Γ E allowDead)
    (_hle : BC.Ctx.Le (Env.hctx Γ E) (Env.hctx Γ' E))
    (hR : Env.RFormsS_m297A D Δ (E.reach (Γ.frozen \ Γ'.frozen)) E.hidden.toFinset
      (Env.hctx Γ' E) E) :
    Env.RestoreClassA_m209C D Δ Γ Γ' E := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr _ hout hnv _ _ hnf hz
  have hs : α₀ ∈ E.reach (Γ.frozen \ Γ'.frozen) :=
    Env.mem_reach_sdiff_m297A hz fun h => hnf (Finset.mem_union_right _ h)
  exact hR.1 π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hs

/-- **Class (a′) at the return from the reach-tracked forms** (round m297A): the view is hidden and
    reached from `Γ.frozen \ Γ'.frozen`, and the second conjunct gives the kill-step at it. -/
theorem _root_.BorrowCheck.LLBCA.Env.restoreClassAH_of_rForms_m297A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {E : Env}
    (hR : Env.RFormsS_m297A D Δ (E.reach (Γ.frozen \ Γ'.frozen)) E.hidden.toFinset
      (Env.hctx Γ' E) E) :
    Env.RestoreClassAH_m287A D Δ Γ Γ' E := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hout hnv _ _ hnf _ hz
  have hs : a ∈ E.reach (Γ.frozen \ Γ'.frozen) := Env.mem_reach_sdiff_m297A hz hnf
  exact hR.2 π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hs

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
    (hkillB : Env.CallerKillStepsV D Δ (fun _ a => a ∈ Γ.frozen \ Γ'.frozen)
      (Env.hctx Γ' (Env.consAnonList held Ω)) (Env.consAnonList held Ω))
    (hRS : Env.RFormsS_m297A D Δ ((Env.consAnonList held Ω).reach (Γ.frozen \ Γ'.frozen))
      (Env.consAnonList held Ω).hidden.toFinset (Env.hctx Γ' (Env.consAnonList held Ω))
      (Env.consAnonList held Ω))
    (hdo : Env.OuterFormsF D Δ (Env.hctx Γ' (Env.consAnonList held Ω)) Γ'.frozen 1
      (Env.consAnonList held Ω))
    (h : Env.SimInvariant D Δ Γ held Ω)
    (hgap : Env.RestoreLandedGap_m21w3 D Γ'.live Γ'.frozen (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ' (Env.consAnonList held Ω))
    /- round m372B (`reports/bc3-wB-m372.md`, goal 3): the caller's syntactic clauses at the
       popped environment, the Return payload carried along the body at depth `2` -/
    (hnfR : Env.OuterNFSyn_m349I Γ' (Env.consAnonList held Ω))
    (hmbR : Env.OuterMbSyn_m353I Γ' (Env.consAnonList held Ω)) :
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
  have hle := Env.hctx_le_mono hΓ h.hiddenWf.not_live
    (fun x hx hl => h.hiddenWf.not_live x hx (hlive' x hl)) (fun c _ hl => hlive hl)
  have hP_eq : Env.prot Γ' (Env.consAnonList held Ω) = Env.prot Γ (Env.consAnonList held Ω) :=
    Env.prot_congr (Finset.Subset.antisymm (fun x hx => hlive' x hx) hlive) rfl rfl
  have hup' : Env.UpWf Γ' (Env.consAnonList held Ω) :=
    ⟨fun c hc => ⟨(h.upWf.1 c hc).1, hlive (h.upWf.1 c hc).2⟩,
     fun c hc β hleβ x v hb hβ => h.upWf.2.1 c hc β (hΓ'.lftLe hleβ) x v hb hβ,
     fun β hβ c hc hr => hΓ.lftLe (h.upWf.2.2 β (hlive' β hβ) c hc hr)⟩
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
    restore_e2_family hΓ (fun x hx => hlive hx) hlive' houter hkill hdo h hkT
  -- the caller's stored landing clauses (w3's landing carry, round m22; stored form, m98I)
  obtain ⟨hlo, hplo⟩ := h.restoreLandedOuter_m98I hlive' hgap
  /- round m290B (RET-KS, V1, `reports/bc3-wB-m290.md`): the kill-step kit at the caller's context
     by the split — the callee's kit moved along `hle`, class (b) from the body's view-tracked
     carry (`hkillB`, P2-K-W's new subjects). Round m342B (RET-KS V2, R5 of
     `reports/bc3-wI-m311.md`): classes (a) and (a′) (F-OUT2 / P2-K-H subjects whose hidden `α₀`
     the callee froze-reached) from the body's reach-tracked carry (`hRS`,
     `Env.restoreClassA_of_rForms_m297A`, `Env.restoreClassAH_of_rForms_m297A`); the row
     `Env.SimKitOpen.bridge` is not read any more -/
  have hks : Env.SimKitKS D Δ Γ' held Ω := by
    have hwfE : Env.WellFormed D Δ Γ (Env.consAnonList held Ω) false :=
      h.core.wellFormedAndLive.toWellFormed
    obtain ⟨h1, h2, h3⟩ := Env.simKitKS_restore_split_m209C hlive' hlive hle
      (fun x hx => h.hiddenWf.not_live x hx) h.outerProtKillForms h.fksViewKillProt
      h.outerProtKillFormsH (Env.restoreClassA_of_rForms_m297A hwfE hle hRS)
      (Env.restoreClassB_of_viewCarry_m290B hkillB) (Env.restoreClassAH_of_rForms_m297A hRS)
    exact ⟨h1, h2, h3⟩
  refine Env.SimInvariant.Base.toSimBO_m98I (hk := hkT) (hkh := hkh) (hhh := h.hiddenWfHeld)
    (hlo := hlo) (hplo := hplo) (hks := hks)
    /- round m262B: the caller's `outer_unexposed`, from the body's N carry at depth 1
       (`Env.TrackedUnexposedR_m210C.callReturn_m262B`, built at the return) -/
    (hou := hou)
    /- round m354A / m367B: `outer_nf_syn` / `outer_mb_syn` at the caller's context. Round m372B
       (`reports/bc3-wB-m372.md`, goal 3): the caller's clauses, carried along the body at depth
       `2` (`Env.SynCarry_m372B`, the Return payload) and passed by the return; the temporary rows
       `outerNFSynTODO_m352A` / `outerMbSynTODO_m364A` (deleted, round m394B) are not read here
       any more -/
    (hnf := hnfR) (hmb := hmbR)
    /- round m418B: `rb_hidden_eq` (the environment is kept, only the context changes) -/
    (hrb := h.rbHiddenEq)
    /- `fks_view_hid` (round m114D): no carry, `restore_m112D`'s argument — the live lifetimes
       grow (`hlive`), so does `prot`, and the form moves along `hle` -/
    (hfva := fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hne hnp =>
      HasType.mono (hle.kill _) (h.fksViewHidUnprot π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hne
        (hnp.imp
          (fun ⟨hh, hp, hex⟩ => ⟨hh, fun h' => hp (Env.reach_mono hlive h'), hex⟩)
          (fun ⟨hh, hp, hex⟩ => ⟨hh, fun h' => hp (Env.reach_mono hlive h'), hex⟩))))
    (hpin2V := fun π_b ℓ α₀ a τ₀ τ w hr ho hp ha =>
      hP_eq ▸ h.curHiddenPinned2V π_b ℓ α₀ a τ₀ τ w hr ho hp ha)
    (hhpin2V := fun v hv P ℓ α₀ a τ₀ τ w hr hp ha =>
      hP_eq ▸ h.heldHiddenPinned2V v hv P ℓ α₀ a τ₀ τ w hr hp ha) ⟨hcore,
    h.closedCycles, h.borrowDepAcyclic, ⟨hnd, hdisj', hnamed, hanchors⟩,
    h.hiddenPinned.mono_live hlive, ?_, ?_,
    ?_, fun b v hv => (h.anchorsContained b v hv).ctxLe hle, hvars,
    h.hiddenPinned2.of_named (fun _ _ hi => .inl hi) (fun _ ha => ha) (fun _ ha => ha)
      (fun _ hp => hp) hlive, h.anchorsAcyclic, Env.FrozenKillSteps2W.ofReal ?_, hup'⟩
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
    · rintro π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, hout, hh, hah, hfr⟩
      by_cases hold : a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen
      · exact HasType.mono (hle.kill (some a))
          (hS.outer π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, hout, hh, hah, hold⟩)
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
    (hkillB : Env.CallerKillStepsV D Δ (fun _ a => a ∈ Γ_b.frozen \ Γ.frozen)
      (Env.hctx Γ (Env.consAnonList held Ω)) (Env.consAnonList held Ω))
    (hRS : Env.RFormsS_m297A D Δ ((Env.consAnonList held Ω).reach (Γ_b.frozen \ Γ.frozen))
      (Env.consAnonList held Ω).hidden.toFinset (Env.hctx Γ (Env.consAnonList held Ω))
      (Env.consAnonList held Ω))
    (hdo : Env.OuterFormsF D Δ (Env.hctx Γ (Env.consAnonList held Ω)) Γ.frozen 1
      (Env.consAnonList held Ω))
    (h : Env.SimInvariant D Δ Γ_b held Ω)
    (hgap : Env.RestoreLandedGap_m21w3 D Γ.live Γ.frozen (Env.consAnonList held Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω))
    (hnfR : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω))
    (hmbR : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω)) :
    Env.SimInvariant D Δ Γ held Ω := by
  obtain ⟨hc, hc'⟩ := return_context_transport hΓ hcon
  exact simInvariant_restore_held hc hc' hty hvars houter hanch hkill hrev hkillV hkillB hRS hdo h
    hgap hou hnfR hmbR

end BorrowCheck.LLBCA.Call

end
