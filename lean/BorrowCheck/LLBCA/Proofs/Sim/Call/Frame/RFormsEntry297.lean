module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RForms297
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.UnfoldRevealOpen279

/-!
# The reach-tracked kill-step forms at a state of the invariant (round m297A)

At a state of the simulation invariant in `Γ`, the reach-tracked forms (`Env.RFormsS_m297A`) at
the subjects reached from live non-frozen lifetimes `F` (with `H` the hidden lifetimes) hold:
- the subjects are F-OUT2 subjects: a lifetime reached from `F` is protected, and it is not
  frozen-reached (`Env.reach_inter_m297A`: anchor pairs have unique predecessors, so a hidden
  lifetime is reached from a single non-hidden root);
- off the folds hiding their chain: F-OUT2 at `α₀` (a non-hidden view), F-OUT2 at the view `α₀`,
  P2-K-H at another hidden view;
- inside a fold hiding their chain: that fold is anchored (`Env.ifhc_anchored_of_reach_m297A`:
  an unanchored fold's hidden lifetime has no predecessor, so it reaches no non-hidden root), an
  anchored fold lies below a bottom (`hidden_wf`), and below a forgettable blocker the kill-step at
  the view holds (`Env.killStep_forgetBlocked_m279I`) — at `α₀` too, along `viewLe`.

`Env.SimInvariant.rForms_m297A` is the entry of the body carry at a call. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- A reach path is an anchor path. -/
theorem Env.transGen_anchors_of_reach_m297A {Ω : Env} {ζ η : Lifetime}
    (h : Relation.TransGen (Env.AnchorStep Ω) ζ η) :
    Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) ζ η :=
  Relation.TransGen.mono (fun _ _ h => h.1) _ _ h

/-- The target of an anchor path is hidden. -/
theorem Env.mem_hidden_of_transGen_anchors_m297A {Ω : Env} {ζ η : Lifetime}
    (h : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) ζ η) : η ∈ Ω.hidden := by
  obtain ⟨c, -, hc⟩ := Relation.TransGen.tail'_iff.mp h
  exact Env.mem_hidden_of_mem_anchors hc

/-- **A hidden lifetime is reached from a single non-hidden root**: if it is reached from `F` and
    from `G`, both without hidden lifetimes, then `F` and `G` meet (unique anchor predecessors,
    `hidden_wf`). -/
theorem Env.reach_inter_m297A {Ω : Env} (hnd : Ω.hidden.Nodup) {F G : Finset Lifetime}
    (hFh : ∀ z ∈ F, z ∉ Ω.hidden) (hGh : ∀ z ∈ G, z ∉ Ω.hidden) {α₀ : Lifetime}
    (h₁ : α₀ ∈ Ω.reach F) (h₂ : α₀ ∈ Ω.reach G) : ∃ z ∈ F, z ∈ G := by
  obtain ⟨r, hr, hp⟩ := Env.mem_reach.mp h₁
  obtain ⟨s, hs, hq⟩ := Env.mem_reach.mp h₂
  have hdet : ∀ u u' v, (u, v) ∈ Ω.anchors → (u', v) ∈ Ω.anchors → u = u' :=
    fun _ _ _ h h' => Env.anchor_unique hnd h h'
  rcases transGen_det_m279I hdet (Env.transGen_anchors_of_reach_m297A hq).to_reflTransGen
      (Env.transGen_anchors_of_reach_m297A hp) with hrs | hsr
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrs with rfl | hrs
    · exact ⟨s, hr, hs⟩
    · exact absurd (Env.mem_hidden_of_transGen_anchors_m297A hrs) (hGh s hs)
  · exact absurd (Env.mem_hidden_of_transGen_anchors_m297A hsr) (hFh r hr)

/-- The folds read in `Ω` are folds of `Ω`. -/
theorem Env.mem_folds_of_read_m297A {Ω : Env} {ρ : Path} {T : String} {n : Nat} {c : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (h : EnvRead Ω ρ (.adt T n c αs τs υs ηs ζ φ)) :
    (ηs, ζ) ∈ Ω.folds := by
  cases h with
  | base hl hrd =>
      obtain ⟨⟨b, root⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
        (Read.folds_subset hrd _ (by simp [Value.folds]))

/-- **A fold hiding the chain of a reached lifetime is anchored**: the lifetime it hides lies on
    the backward anchor path of `α₀`, which ends at a non-hidden root; were its fold unanchored,
    that lifetime would have no predecessor. -/
theorem Env.ifhc_anchored_of_reach_m297A {Ω : Env} (hnd : Ω.hidden.Nodup)
    {F : Finset Lifetime} (hFh : ∀ z ∈ F, z ∉ Ω.hidden) {α₀ : Lifetime}
    (hR : α₀ ∈ Ω.reach F) {π_f : Path} {Tf : String} {nf : Nat} {αsf : Option AdtHeader}
    {τsf : List BC.Ty} {υsf : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φf : Bool}
    (hrf : EnvRead Ω π_f (.adt Tf nf false αsf τsf υsf ηs ζ φf))
    (hmem : α₀ ∈ ηs ∨ ∃ η ∈ ηs, η ∈ Env.chain Ω α₀) :
    ∃ z, ζ = some z := by
  have hfF : (ηs, ζ) ∈ Ω.folds := Env.mem_folds_of_read_m297A hrf
  obtain ⟨x, hxη, hx⟩ : ∃ x ∈ ηs,
      Relation.ReflTransGen (fun a b => (a, b) ∈ Ω.anchors) x α₀ := by
    rcases hmem with h | ⟨η, hη, hc⟩
    · exact ⟨α₀, h, .refl⟩
    · exact ⟨η, hη, (Relation.TransGen.mono (fun _ _ h => h.1) _ _
        (Env.mem_chain.mp hc)).to_reflTransGen⟩
  obtain ⟨r, hr, hp⟩ := Env.mem_reach.mp hR
  have hdet : ∀ u u' v, (u, v) ∈ Ω.anchors → (u', v) ∈ Ω.anchors → u = u' :=
    fun _ _ _ h h' => Env.anchor_unique hnd h h'
  have hxH : x ∈ Ω.hidden := by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨(ηs, ζ), hfF, hxη⟩
  rcases transGen_det_m279I hdet hx (Env.transGen_anchors_of_reach_m297A hp) with hrx | hxr
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrx with rfl | hrx
    · exact absurd hxH (hFh _ hr)
    · obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.mp hrx
      obtain ⟨ηs', hf', hx'⟩ := Env.mem_anchors.mp hz
      have he := Env.fold_unique hnd hf' hfF hx' hxη
      exact ⟨z, (Prod.mk.inj he).2.symm⟩
  · exact absurd (Env.mem_hidden_of_transGen_anchors_m297A hxr) (hFh r hr)

/-- **Inside a fold hiding its chain, a reached subject has its kill-step at its view** (from the
    stored WF facts alone): the fold is anchored, so below a bottom, so the path crosses a
    forgettable blocker (`Env.killStep_forgetBlocked_m279I`). -/
theorem Env.ifhc_killStep_of_reach_m297A {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hac : Env.AnchorsContained Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {F : Finset Lifetime} (hFh : ∀ z ∈ F, z ∉ Ω.hidden)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hR : α₀ ∈ Ω.reach F)
    (hc : Ω.InsideFoldedHidingChain π α₀) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p := by
  obtain ⟨π_f, e, S, Tf, nf, αsf, τsf, υsf, ηs, ζ, φf, hpos, hprojs, hrf, hmem⟩ := hc
  obtain ⟨z, rfl⟩ := Env.ifhc_anchored_of_reach_m297A hhw.1 hFh hR hrf hmem
  obtain ⟨b, v, hget, hrv⟩ := EnvRead.iff_bindings.mp hr
  obtain ⟨bf, vf, hgetf, hrvf⟩ := EnvRead.iff_bindings.mp hrf
  rw [hpos, hget] at hgetf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hgetf)
  have hbot : PathElem.bot ∈ π_f.projs :=
    hhw.bot_mem_of_anchored_m279I (List.mem_of_getElem? hget) hrvf
  have hbotb : PathElem.bot ∈ π.projs := by
    rw [hprojs]
    exact List.mem_append_left _ hbot
  exact Env.killStep_forgetBlocked_m279I hwf hhw hac hvf hpmb hget hrv
    (Env.mem_reach.mp hR).mem_hidden (Value.forgetBlockedAlong_of_bot_mem_m279I hrv hbotb)

/-- **Inside a fold hiding the view's chain, a reached view has its kill-step at its view**. -/
theorem Env.ifhc_killStep_of_reach_view_m297A {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hac : Env.AnchorsContained Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {F : Finset Lifetime} (hFh : ∀ z ∈ F, z ∉ Ω.hidden)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hR : a ∈ Ω.reach F)
    (hc : Ω.InsideFoldedHidingChain π a) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p := by
  obtain ⟨π_f, e, S, Tf, nf, αsf, τsf, υsf, ηs, ζ, φf, hpos, hprojs, hrf, hmem⟩ := hc
  obtain ⟨z, rfl⟩ := Env.ifhc_anchored_of_reach_m297A hhw.1 hFh hR hrf hmem
  obtain ⟨b, v, hget, hrv⟩ := EnvRead.iff_bindings.mp hr
  obtain ⟨bf, vf, hgetf, hrvf⟩ := EnvRead.iff_bindings.mp hrf
  rw [hpos, hget] at hgetf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hgetf)
  have hbot : PathElem.bot ∈ π_f.projs :=
    hhw.bot_mem_of_anchored_m279I (List.mem_of_getElem? hget) hrvf
  have hbotb : PathElem.bot ∈ π.projs := by
    rw [hprojs]
    exact List.mem_append_left _ hbot
  exact Env.killStep_forgetBlocked_view_m279I hwf hhw hac hvf hpmb hget hrv
    (.inr ⟨a, rfl, (Env.mem_reach.mp hR).mem_hidden⟩)
    (Value.forgetBlockedAlong_of_bot_mem_m279I hrv hbotb)

/-- **The reach-tracked forms at a state of the invariant** (round m297A): at the subjects reached
    from live lifetimes `F` that `Γ` does not freeze, with `H` the hidden lifetimes. The entry of the
    body carry at a call (`F` the caller's live lifetimes the callee freezes). -/
theorem Env.SimInvariant.rForms_m297A {Γ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ held Ω) {F : Finset Lifetime} (hF : F ⊆ Γ.live)
    (hFf : ∀ z ∈ F, z ∉ Γ.frozen) :
    Env.RFormsS_m297A D Δ ((Env.consAnonList held Ω).reach F)
      (Env.consAnonList held Ω).hidden.toFinset
      (Env.hctx Γ (Env.consAnonList held Ω)) (Env.consAnonList held Ω) := by
  have hwf := h.core.wellFormedAndLive
  have hnl : ∀ x ∈ (Env.consAnonList held Ω).hidden, x ∉ Γ.live := h.hiddenWf.not_live
  have hFh : ∀ z ∈ F, z ∉ (Env.consAnonList held Ω).hidden := fun z hz hzh => hnl z hzh (hF hz)
  refine ⟨fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hR => ?_,
    fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hout haR => ?_⟩
  · have hh : α₀ ∈ (Env.consAnonList held Ω).hidden := (Env.mem_reach.mp hR).mem_hidden
    have hp : α₀ ∈ Env.prot Γ (Env.consAnonList held Ω) := Env.reach_mono hF hR
    have hnf : α₀ ∉ Γ.frozen ∪ Env.frz Γ (Env.consAnonList held Ω) := by
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact hnl α₀ hh (Γ.frozenLive hm)
      · obtain ⟨z, hzF, hzG⟩ := Env.reach_inter_m297A h.hiddenWf.1 hFh
          (fun z hz hzh => hnl z hzh (Γ.frozenLive hz)) hR hm
        exact hFf z hzF hzG
    have hviewLe := hwf.toWellFormed.viewLe_m107B hr
    by_cases hc : (Env.consAnonList held Ω).InsideFoldedHidingChain π α₀
    · have hv := Env.ifhc_killStep_of_reach_m297A hwf h.hiddenWf h.anchorsContained h.varFrozen
        h.pmbAnchorsHidden hFh hr hR hc
      exact (Env.estPair_of_killStep_m107B hviewLe hv).2 (Option.some_ne_none _)
    · exact h.outerProtKillForms π ℓ α₀ a τ_p_0 τ_p w hr hc hout hnv (List.mem_toFinset.mpr hh)
        hp hnf
  · have hah : a ∈ (Env.consAnonList held Ω).hidden := (Env.mem_reach.mp haR).mem_hidden
    have hap : a ∈ Env.prot Γ (Env.consAnonList held Ω) := Env.reach_mono hF haR
    have hanf : a ∉ Env.frz Γ (Env.consAnonList held Ω) := fun hm => by
      obtain ⟨z, hzF, hzG⟩ := Env.reach_inter_m297A h.hiddenWf.1 hFh
        (fun z hz hzh => hnl z hzh (Γ.frozenLive hz)) haR hm
      exact hFf z hzF hzG
    by_cases hne : a = α₀
    · subst hne
      have hnf : a ∉ Γ.frozen ∪ Env.frz Γ (Env.consAnonList held Ω) := fun hm => by
        rcases Finset.mem_union.mp hm with hm | hm
        · exact hnl a hah (Γ.frozenLive hm)
        · exact hanf hm
      by_cases hc : (Env.consAnonList held Ω).InsideFoldedHidingChain π a
      · exact Env.ifhc_killStep_of_reach_m297A hwf h.hiddenWf h.anchorsContained h.varFrozen
          h.pmbAnchorsHidden hFh hr haR hc
      · exact h.outerProtKillForms π ℓ a a τ_p_0 τ_p w hr hc hout hnv
          (List.mem_toFinset.mpr hah) hap hnf
    · exact h.outerProtKillFormsH π ℓ α₀ a τ_p_0 τ_p w hr hout hnv
        (List.mem_toFinset.mpr hah) hap hanf hne

end BorrowCheck.LLBCA

end
