module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Monotonicity
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

@[expose] public section

open scoped Classical

namespace BorrowCheck.LLBCA

private theorem bindingsToBC_mem_named
    {bindings : List (Binder × Value)}
    {x : String} {v : Value}
    (hmem : (.named x, v) ∈ bindings) :
    (x, v.toBC) ∈ bindingsToBC bindings := by
  induction bindings with
  | nil =>
      simp at hmem
  | cons p bindings ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simp [bindingsToBC]
      · obtain ⟨b, w⟩ := p
        cases b with
        | anon =>
            simpa [bindingsToBC] using ih hmem
        | named y =>
            change (x, v.toBC) ∈
              (y, w.toBC) :: bindingsToBC bindings
            simp only [List.mem_cons]
            exact Or.inr (ih hmem)

/-- BC's endability of `Ω.toBC` carries back to LLBCα.

    BC sees the current frame only, and so does `endable(D, Δ, Γ, Α, Ω)`
    (`doc/Proofs/llbca.typ`, § Reorganizations), so the two match binding for
    binding. -/
theorem Env.SimInvariant.endable_of_toBC {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω.toBC) :
    Endable D Δ (Γ.kill Alpha) Ω := by
  intro x v hp
  have hvalueEnd : v.toBC.Endable D Δ.toBC (Γ.kill Alpha) :=
    hall x v.toBC (bindingsToBC_mem_named hp)
  have hvalueWf := hwf.bindingsWf (.named x, v)
    (Env.mem_bindings_of_mem_curFrame hp)
  refine Value.Endable.of_toBC_vars rfl (fun w hw _ => ?_) hvalueWf hgroup hvalueEnd
  obtain ⟨name, P, hr⟩ := Call.mem_payloads_read v hw
  exact hvf _ (Env.mem_bindings_of_mem_curFrame hp) hr

private theorem Env.WellFormed.mono {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {allowDead : Bool} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hTyFrozen : ∀ {name : String} {τ : BC.Ty},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (hTyForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty
          Γ'.frozenOnly ∅ false τ)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hX' : ∀ x ∈ Ω.hidden, x ∉ Γ'.live)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ'.live)
    (h : Env.WellFormed D Δ Γ Ω allowDead) :
    Env.WellFormed D Δ Γ' Ω allowDead := by
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω) :=
    Env.hctx_le (BC.Ctx.Le.extend_nil_mono hΓΓ' hX hX') (fun _ _ h _ => .inl h)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun _ hx => .inl hx)
        fun c hc _ hnh => ⟨hup_live c hc, hnh⟩)
  have hfrozen : (Env.hctx Γ Ω).frozen ⊆ (Env.hctx Γ' Ω).frozen :=
    Env.hctx_frozen_mono_left hFrozenSubset
  have hdead : allowDead = false → ∀ α : Option Lifetime,
      BC.LftDead (Env.hctx Γ' Ω) α → BC.LftDead (Env.hctx Γ Ω) α := by
    intro hm α hd
    rw [BC.LftDead.hctx_iff] at hd ⊢
    have hd' := hDeadBack hm α (BC.LftDead.of_extend_nil hd)
    cases hd with
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
    | dead hdeq hn =>
        cases hdeq
        rename_i a
        have ha : a ∉ Ω.hidden :=
          fun hx => hn ((BC.LftCtx.extend_nil_live Γ' Ω.hidden a).2 (Or.inr hx))
        cases hd' with
        | dead hdeq hn' =>
            cases hdeq
            exact .dead rfl fun hl => ((BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 hl).elim hn' ha
        | emptyDead hdeq => cases hdeq
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf.withLifetimes hTyFrozen hTyForget
      bindingsWf := ?_
      mlToMbH := ?_
      mbToMlH := ?_
      cmlToCmbH := ?_
      cmbToCmlH := ?_
      rlToRbH := ?_
      rbToRlH := ?_
      crlToCrbH := ?_
      crbToCrlH := ?_
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      symbolicAgreement := h.symbolicAgreement
      symbolicConditionalAgreement := h.symbolicConditionalAgreement
      conditionalAgreement := h.conditionalAgreement
      sbToSlH := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).mono h.declsWf hle hfrozen hdead
      (fun η hη _ => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (List.mem_flatMap.mpr ⟨_, hp, hη⟩)))
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMbH hread
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel.mono hle⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMlH hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.mono hle⟩
  · intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hty⟩ :=
      h.cmlToCmbH hread
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hty.mono hle⟩
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, hty⟩ :=
      h.cmbToCmlH hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, hty.mono hle⟩
  · intro π res vis ℓ α₀ β₀ β α p f ts c hr
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := h.rlToRbH hr
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp.mono hle, hf.mono hle⟩
  · intro π res_b ℓ α₀ α β₀ β p f₀ f ts hr
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := h.rbToRlH hr
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp.mono hle, hf.mono hle⟩
  · intro π vis ℓ Α_c β₀ β f ts c hr
    obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrbH hr
    exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht.mono hle, hf.mono hle⟩
  · intro π ℓ Α_c β₀ β f₀ f p ts hr
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := h.crbToCrlH hr
    exact ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht.mono hle, hf.mono hle⟩
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hloan, hle', hsub⟩ := h.sbToSlH hread
    exact ⟨π_l, vis, β, v_l, hloan, hle.lftLe hle', hsub.mono hle⟩
/-- **The entry lift of the phase endability** from `kill(Γ, Α)` to `Env.hctx (kill(Γ, Α)) Ω`: the
    named bindings of the current frame have hidden-free BC views (`hidden_wf_end`), so BC
    endability lifts (`BC.Ty.Endable.hctx_of_not_mem`; twin `hctx_of_not_mem`); the no-hard and
    covered disjuncts are already read in `Env.hctx (kill(Γ, Α)) Ω`. -/
theorem Env.EndableOrNoHard.lift_hctx {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hD : D.WellFormed) (hhw : Env.HiddenWfEnd Γ Alpha Ω)
    (hbw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ true)
    (h : Env.EndableOrNoHard D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    Env.EndableOrNoHard D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Env.hctx (Γ.kill Alpha) Ω) Ω := by
  intro x v hmem
  have hmemΩ : (BC.Binder.named x, v) ∈ Ω.bindings := by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_left _ hmem
  have hwf := hbw _ hmemΩ
  have hfree : ∀ a ∈ Ω.hidden, a ∉ v.toBC.lifetimes := fun a ha hm => by
    have hin : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hm⟩
    rw [hhw.2.2.1 x v hmemΩ] at hin
    simp at hin
  rcases h hmem with hend | hnh | hcov
  · have hbc := BC.Ty.Endable.hctx_of_not_mem (Ω := Ω) hD
      (Value.Endable.toBC hwf hend) hfree
      (hwf.weak hD).toBCWF.toL (hwf.weak hD).toBC_closed
    have h := Value.Endable.of_toBC (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
      rfl (subset_refl _) hwf
      (fun α hα => by
        rw [BC.LftCtx.killSet_empty]
        exact (Env.hctx (Γ.kill Alpha) Ω).frozenLive hα)
      (by rw [BC.LftCtx.killSet_empty]; exact hbc)
    rw [BC.LftCtx.killSet_empty] at h
    exact .inl h
  · exact .inr (.inl hnh)
  · exact .inr (.inr hcov)

/-- Entry into the lifetime-ending phase, given the relaxed endability of the
    named bindings directly (`Env.EndableOrNoHard`). -/
theorem Env.SimInvariant.toReorgInvariantOf {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.kill Alpha)
      (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω.toBC Ω'_r)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
    have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    exact hhw.not_live
  have hfrozenSubset :
      Γ.frozen ⊆ (Γ.kill Alpha).frozen := by
    rw [hgroup.killSet_frozen]
  have hallFrozen : ∀ {τ : BC.Ty},
      τ.AllFrozen Γ → τ.AllFrozen (Γ.kill Alpha) := by
    intro τ hτ
    have hopt : ∀ {β : Option BC.LftVar},
        BC.LftFrozenOptOrBound Γ β →
        BC.LftFrozenOptOrBound (Γ.kill Alpha) β := by
      intro β hβ
      rcases β with _ | ⟨β⟩ | b
      · exact hβ
      · exact hfrozenSubset hβ
      · exact hβ
    induction τ using BC.Ty.induct with
    | lit => simp only [BC.Ty.AllFrozen]
    | var => simp only [BC.Ty.AllFrozen]
    | tuple τs ihs =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        intro τ hmem
        exact ihs τ hmem (hτ τ hmem)
    | mutBorrow β τ_p τ_c ihp ihc =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, ihp hτ.2.1, ihc hτ.2.2⟩
    | shrBorrow β τ ih
    | mutLoan β τ ih
    | shrLoan β τ ih =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, ih hτ.2⟩
    | resLoan α p c β f ihp ihc ihf =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, hopt hτ.2.1, ihp hτ.2.2.1, ihc hτ.2.2.2.1, ihf hτ.2.2.2.2⟩
    | resBorrow α p β f ihp ihf =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, hopt hτ.2.1, ihp hτ.2.2.1, ihf hτ.2.2.2⟩
    | box τ ih =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        exact ih hτ
    | fnPtr n C τs τ ihs ih =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        exact ⟨fun α hα => hfrozenSubset (hτ.1 α hα),
          fun τ' hτ' => ihs τ' hτ' (hτ.2.1 τ' hτ'), ih hτ.2.2⟩
    | adt T αs τs ihs =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        exact ⟨fun β hβ => hopt (hτ.1 β hβ),
          fun τ' hτ' => ihs τ' hτ' (hτ.2 τ' hτ')⟩
    | cons T n τs υs ihτ ihυ =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        exact fun υ hυ => ihυ υ hυ (hτ υ hυ)
    | variants T τs V _ ihV =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        exact fun υs hυs υ hυ => ihV υs hυs υ hυ (hτ υs hυs υ hυ)
    | bot => simp only [BC.Ty.AllFrozen]
    | symbolic => simp only [BC.Ty.AllFrozen]
    | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
        simp only [BC.Ty.AllFrozen] at hτ ⊢
        exact ⟨ih₀ hτ.1, ih₁ hτ.2⟩
  have hfrozenCtx :
      BC.Ctx.Le Γ.frozenOnly (Γ.kill Alpha).frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
        ⟨hfrozenSubset hc.1, hfrozenSubset hc.2.1,
          (BC.Ctx.Le.killSet_self Γ Alpha).lftLe hc.2.2⟩)
    · intro β hβ
      exact BC.LftDead.dead rfl (fun hlive => hβ (Finset.mem_filter.mp hlive).1)
  have hclosed : Env.ClosedCycles Ω := hinv.closedCycles
  have hwfK : Env.WellFormed D Δ (Γ.kill Alpha) Ω true :=
    Env.WellFormed.mono (BC.Ctx.Le.killSet_self Γ Alpha)
      hfrozenSubset
      (fun hmode => absurd hmode (by simp))
      (fun hlookup => hallFrozen (hwf.tyVarsWf.frozen hlookup))
      (fun hconstraint => by
        obtain ⟨τ, hlookup, hforget⟩ :=
          hwf.tyVarsWf.forget hconstraint
        exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)
      hX (fun x hx hl => hX x hx (Finset.mem_filter.mp hl).1) hup_live
      hwf.toWellFormed.mono_allowDead
  have hupΩ : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hhwEnd : Env.HiddenWfEnd Γ Alpha Ω :=
    (by simpa [Env.consAnonList] using hinv.hiddenWf : Env.HiddenWf Γ Ω).toEnd Alpha
      (hinv.anchorsContained_end hX hupΩ Alpha hup_live)
  have hleK : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le (BC.Ctx.Le.extend_nil_mono (BC.Ctx.Le.killSet_self Γ Alpha) hX
        (fun x hx hl => hX x hx (Finset.mem_filter.mp hl).1)) (fun _ _ h _ => .inl h)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun _ hx => .inl hx)
        fun c hc _ hnh => ⟨hup_live c hc, hnh⟩)
  exact ⟨hgroup,
    Env.EndableOrNoHard.lift_hctx hwf.declsWf hhwEnd hwfK.bindingsWf hendable,
    hwf.allLive,
    ⟨Ω.toBC, rfl, hend⟩,
    /- `Env.ReorgInvariant` asks for the *permissive* mode: `ReorgEnd-SharedLoan`
       retargets a shared loan of a dead lifetime while preserving its
       visibility, so hidden dead shared loans exist transiently inside the
       phase. Entering it is exactly `Env.WellFormed.mono_allowDead`, and it has
       to be taken **before** the context weakening: `Γ.killSet Alpha` kills
       lifetimes, so the strict mode's "no dead shared loan" condition — which
       is anti-monotone in the context — does not survive the weakening, while
       at the permissive mode it is vacuous. -/
    hwfK,
    Env.AnonDroppable.mono hleK
      hinv.core.anonDroppable (fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr hη)),
    hwf.toWellFormed.cyclicResPairsUnderVar_of_closed hclosed,
    hinv.borrowDepAcyclic,
    hhwEnd,
    by
      have hlinks : Env.PinnedLinks D Δ Γ Ω := by simpa [Env.consAnonList] using hinv.pinnedLinks
      intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
      obtain ⟨π_l, vis, α_l, τ_f, τs, hl, hs, ht⟩ := hlinks _ _ _ _ _ _ _ _ hr
      exact ⟨π_l, vis, α_l, τ_f, τs, hl, hs.mono hleK, ht.mono hleK⟩, hinv.varFrozen,
      by simpa [Env.consAnonList] using hinv.anchorsAcyclic,
      ⟨hupΩ, hup_live⟩⟩

/-- The phase-start endability in `kill(Γ, Α)`, from BC's `endable(kill(Γ, Α), Ω)`. -/
theorem Env.SimInvariant.endableOrNoHard_of_toBC {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω.toBC) :
    Env.EndableOrNoHard D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω) Ω :=
  Endable.endableOrNoHard (Env.SimInvariant.endable_of_toBC
    (by simpa [Env.consAnonList] using hinv.core.wellFormedAndLive) hgroup hinv.varFrozen hall)

theorem Env.SimInvariant.toReorgInvariant {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω.toBC Ω'_r)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω :=
  hinv.toReorgInvariantOf hgroup (hinv.endableOrNoHard_of_toBC hgroup hall) hend hup_live

end BorrowCheck.LLBCA

end
