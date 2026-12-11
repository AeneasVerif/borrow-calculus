module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19LiveKS401
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.KillCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBValues
public import BorrowCheck.LLBCA.Proofs.FrzMono

/-!
# The entry and the read of the view-less live forms of a call (round m401B, route O)

`reports/bc3-wB-m401.md`, design `reports/bc3-wI-m397.md` cp. 2 (kernel-checked there as scratch).
At a state of the invariant, every view-less mutable borrow with a hidden initial lifetime, off the
folded values hiding its chain, has its live form or its initial lifetime protected
(`frozen_kill_steps`, `hidden_pinned`); when no anchor pair starts in `G`, a protected lifetime is
reached from `Γ.live \ G` (`Env.outerFormsF_entry_m401`). Read at depth `1` (the caller's frames
in the callee's environment), the outer forms give the container facts of the caller's named
bindings (`Env.OuterFormsF.containerLiveForms_m401`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **No anchor pair starts in `G`**: a lifetime reached from `Z` is reached from `Z \ G`. -/
theorem Env.reach_sdiff_of_noStart_m401 {Ω : Env} {Z G : Finset Lifetime}
    (hG : ∀ p ∈ Ω.anchors, p.1 ∉ G) : Ω.reach Z ⊆ Ω.reach (Z \ G) := by
  intro η hη
  obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hη
  refine Env.mem_reach.mpr ⟨ζ, Finset.mem_sdiff.mpr ⟨hζ, fun hg => ?_⟩, hr⟩
  obtain ⟨b, hb⟩ : ∃ b, Env.AnchorStep Ω ζ b := by
    clear hη
    induction hr with
    | single h => exact ⟨_, h⟩
    | tail _ _ ih => exact ih
  exact hG _ hb.1 hg

/-- **The entry**: at a state with `frozen_kill_steps` (first conjunct) and `hidden_pinned`,
    from which no anchor pair starts in `G`, every view-∅ borrow with a hidden initial lifetime,
    off the folds hiding its chain, has its live form or its initial lifetime reached from
    `Γ.live \ G`. -/
theorem Env.outerFormsF_entry_m401 {Γ : BC.LftCtx} {Ω : Env} {G : Finset Lifetime}
    (hfks : Env.FrozenKillStepsV1 D Δ Γ Ω) (hpin : Env.HiddenPinned Γ Ω)
    (hG : ∀ p ∈ Ω.anchors, p.1 ∉ G) :
    Env.OuterFormsF D Δ (Env.hctx Γ Ω) (Γ.live \ G) 0 Ω := by
  intro π ℓ α₀ τ_p_0 τ_p w _ hr hex hh
  by_cases hp : α₀ ∈ Env.prot Γ Ω
  · exact .inr (Finset.mem_union_right _ (Env.reach_sdiff_of_noStart_m401 hG hp))
  · refine .inl ?_
    by_cases hv : Ω.VisiblePath π
    · exfalso
      obtain ⟨x, v, hb, hva⟩ := hv
      obtain ⟨b', v', hb', hrv⟩ := EnvRead.iff_bindings.mp hr
      rw [hb] at hb'
      cases hb'
      have hi : α₀ ∈ v.initLfts := Read.initLfts_of_visible hrv hva
      exact hp (hpin x v (List.mem_of_getElem? hb)
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hi⟩))
    · exact (hfks π ℓ α₀ none τ_p_0 τ_p w
        ⟨hr, hv, .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh, hp⟩), hex⟩).1 (.inl rfl)

/-- **The depth shift at the callee entry**: the frames below the callee's are the caller's
    environment without its held values (`Ω_e.outFrames = L`); a depth-`≥ 1` position of `Ω_e`
    is the same binding of `consAnonList held L`, after the held values. -/
theorem Env.OuterFormsF.entryShift_m401 {K K' : BC.LftCtx} {F : Finset Lifetime}
    {held : List Value} {L Ω_e : Env} (hout : Ω_e.outFrames = L)
    (hanc : ∀ p ∈ (Env.consAnonList held L).anchors, p ∈ Ω_e.anchors)
    (hhid : ∀ a ∈ Ω_e.hidden, a ∈ (Env.consAnonList held L).hidden) (hle : BC.Ctx.Le K K')
    (h : Env.OuterFormsF D Δ K F 0 (Env.consAnonList held L)) :
    Env.OuterFormsF D Δ K' F (0 + 1) Ω_e := by
  refine Env.OuterFormsF.of_map (fun i => held.length + (i - Call.Env.outOffset 1 Ω_e))
    (fun i b v hd hb => ?_) hanc hhid hle h
  have hi : i < Ω_e.bindings.length := (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨hoff, -⟩ := Env.outOffset_le_of_depth_ofc 1 Ω_e hi (by omega)
  have hb' : L.bindings[i - Call.Env.outOffset 1 Ω_e]? = some (b, v) := by
    have h₁ := Env.iterate_outFrames_getElem? 1 Ω_e (i - Call.Env.outOffset 1 Ω_e)
    rw [Nat.add_sub_cancel' hoff, hb, Function.iterate_one, hout] at h₁
    exact h₁
  refine ⟨?_, Nat.zero_le _⟩
  rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
  simpa only [List.length_map, Nat.add_sub_cancel_left] using hb'

/-- **The escape is refuted**: `α₀` not live (hidden) and not protected in `Θ`, while the
    escape set lies in `Θ.live`. -/
theorem Env.outerFormsF_noEscape_m401 {Θ : BC.LftCtx} {Ω : Env} {E : Finset Lifetime}
    {α₀ : Lifetime} (hE : E ⊆ Θ.live) (hnl : α₀ ∉ Θ.live) (hnp : α₀ ∉ Env.prot Θ Ω)
    (h : α₀ ∈ E ∪ Ω.reach E) : False := by
  rcases Finset.mem_union.mp h with h | h
  · exact hnl (hE h)
  · exact hnp (Env.reach_mono hE h)

/-- **The outer forms read at a named binding of the frames below**: below a typed container at a
    visible path of the binding, the folded values hiding a borrow's chain in the environment are
    those of the container's value-level form (`Env.insideFoldedHidingChain_iff_value`, no folded
    value above a visible path). -/
theorem Env.OuterFormsF.containerLiveForms_m401 {K : BC.LftCtx} {F : Finset Lifetime} {Ω : Env}
    (h : Env.OuterFormsF D Δ K F (0 + 1) Ω) {x : String} {r : Value}
    (hmem : (BC.Binder.named x, r) ∈ Ω.outFrames.bindings) :
    r.ContainerLiveForms_m401 D Δ K Ω F := by
  intro Q₀ e R y c ℓ α₀ τ_p_0 τ_p w hvis hy hct hyc hr hnh hh
  obtain ⟨i, hi, hget⟩ := Call.Env.exists_pos_of_mem_outFrames hmem
  have hlook : Ω.lookup i = some r := by simp [Env.lookup, hget]
  have hread : EnvRead Ω ⟨i, Q₀ ++ e :: R⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
    .base hlook (hy.append (Read.cons_iff.mpr ⟨c, hyc, hr⟩))
  refine h _ ℓ α₀ τ_p_0 τ_p w (Env.depth_of_outsideCurFrame hread hi) hread (fun hi' => hnh ?_) hh
  obtain ⟨b, v, hb, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi'
  rw [hget] at hb
  cases hb
  exact (Value.InsideFoldedHidingIn.append_iff hy hvis).mp hin

end BorrowCheck.LLBCA

end
