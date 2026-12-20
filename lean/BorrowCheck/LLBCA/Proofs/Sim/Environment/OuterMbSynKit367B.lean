module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynKit354
public import BorrowCheck.LLBCA.Proofs.FrzMono

@[expose] public section

/-! # Transports of the stored clause `outer_mb_syn` (round m367B)

Proof-only. Round m367B (`reports/bc3-wB-m367.md`; rounds B2 / B3 of `reports/bc3-wI-m353.md`):
the generic transports of `Env.OuterMbSyn_m353I` (field `Env.SimInvariant.outerMbSyn`) used by the
producers of `Env.SimInvariant` — the borrow twins of round m354A's `Env.OuterNFSyn_m349I` kit
(`Environment/OuterNFSynKit354.lean`). The clause reads only the named bindings outside the
current frame, the frozen lifetimes and the frozen-reached ones `Env.frz` (its class is the
complement of their union) and, through its chain disjunct, the anchor chains `Env.chain`. So it
is kept by every step that maps each outer binding of the target to an outer binding of the source
with the same value (`Env.OuterMbSyn_m353I.of_outerMap`), does not unfreeze a lifetime, does not
shrink `frz` (`Env.frz_mono_of_anchors`: the anchor pairs are kept) and does not shrink the anchor
chains. -/

namespace BorrowCheck.LLBCA

/-- The hiding-chain disjunct only reads the anchor chains of the environment (the `outer_mb_syn`
    form of `Value.InsideFoldedHidingChainAlong.of_chain_m354A`). -/
theorem Value.synMb_of_chain_m367B {E E' : Env} {root : Value} {P : PathElems} {a : Lifetime}
    (h : ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P a)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) :
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E' P a := by
  rcases h with h1 | ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h1
  · refine .inr ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩
    rcases hη with hη | ⟨η, hm, hc⟩
    · exact .inl hη
    · exact .inr ⟨η, hm, hC a hc⟩

/-- **`outer_mb_syn` across a step mapping each outer binding of the target to an outer binding of
    the source** with the same binder and value, not unfreezing a lifetime, not shrinking `frz` and
    not shrinking the anchor chains. -/
theorem Env.OuterMbSyn_m353I.of_outerMap {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω)
    (hs : ∀ j, Ω'.curFrame.bindings.length ≤ j →
      ∃ j', Ω.curFrame.bindings.length ≤ j' ∧ Ω'.bindings[j]? = Ω.bindings[j']?)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hfz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω')
    (hch : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a) :
    Env.OuterMbSyn_m353I Γ' Ω' := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr
  obtain ⟨j', hj', hbj⟩ := hs i hi
  have h' := h j' x root P ℓ α₀ α τ_p_0 τ_p w hj' (by rw [← hbj]; exact hb) hr
  exact ⟨fun hfr hfrz => Value.synMb_of_chain_m367B
      (h'.1 (fun hm => hfr (hf hm)) (fun hm => hfrz (hfz hm))) hch,
    fun a ha hfr hfrz => Value.synMb_of_chain_m367B
      (h'.2 a ha (fun hm => hfr (hf hm)) (fun hm => hfrz (hfz hm))) hch⟩

/-- **`outer_mb_syn` across a step keeping the bindings of the frames below the current one**. -/
theorem Env.OuterMbSyn_m353I.of_outFrames_m367B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hfz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω')
    (hch : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a) :
    Env.OuterMbSyn_m353I Γ' Ω' := by
  refine h.of_outerMap (fun j hj => ⟨j - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length,
    Nat.le_add_left _ _, ?_⟩) hf hfz hch
  rw [Env.bindings_outer_m354A Ω' hj, Env.bindings_outer_m354A Ω (Nat.le_add_left _ _), hout,
    Nat.add_sub_cancel]

/-- `frz` grows along a change keeping (up to permutation) the anchor pairs. -/
theorem Env.frz_sub_of_iff_m367B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (hf : Γ.frozen ⊆ Γ'.frozen)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : Env.frz Γ Ω ⊆ Env.frz Γ' Ω' :=
  Env.frz_mono_of_anchors hf fun p hp => (hA p).mpr hp

/-- `Env.OuterMbSyn_m353I.of_outFrames_m367B` from an equality of the outer frames, with the hidden
    lifetimes and the anchor pairs compared up to permutation. -/
theorem Env.OuterMbSyn_m353I.of_outFramesIff_m367B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : Env.OuterMbSyn_m353I Γ' Ω' :=
  h.of_outFrames_m367B (by rw [hout]) hf (Env.frz_sub_of_iff_m367B hf hA)
    (Env.chain_sub_of_iff_m354A hH hA)

/-- **`outer_mb_syn` across a step keeping the outer frames' bindings, with the hidden lifetimes
    and the anchor pairs only growing**. -/
theorem Env.OuterMbSyn_m353I.of_outFramesSub_m367B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.OuterMbSyn_m353I Γ' Ω' :=
  h.of_outFrames_m367B hout hf (Env.frz_mono_of_anchors hf hA) (Env.chain_sub_m354A hH hA)

/-- **`outer_mb_syn` after pushing an anonymous value** (a held value: the outer frames, the hidden
    lifetimes and the anchor pairs below it are kept). -/
theorem Env.OuterMbSyn_m353I.consAnon_m367B {Γ : BC.LftCtx} {E : Env} {u : Value}
    (h : Env.OuterMbSyn_m353I Γ E) : Env.OuterMbSyn_m353I Γ (Env.consAnon u E) :=
  h.of_outFramesSub_m367B (Env.outFrames_bindings_consAnon u E) subset_rfl
    (fun x hx => by rw [Env.hidden_consAnon]; exact List.mem_append_right _ hx)
    (fun p hp => by rw [Env.anchors_consAnon]; exact List.mem_append_right _ hp)

/-- **`outer_mb_syn` across a change of the held values** with the same hidden lifetimes and
    anchor pairs. -/
theorem Env.OuterMbSyn_m353I.heldSwap_m367B {Γ : BC.LftCtx} {held held' : List Value} {Ω : Env}
    (h : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω))
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω).hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω).anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.OuterMbSyn_m353I Γ (Env.consAnonList held' Ω) :=
  h.of_outFramesIff_m367B (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList])
    subset_rfl hH hA

/-- **`outer_mb_syn` after popping an anonymous value hiding no lifetime**. -/
theorem Env.OuterMbSyn_m353I.popAnon_m367B {Γ : BC.LftCtx} {E : Env} {u : Value}
    (h : Env.OuterMbSyn_m353I Γ (Env.consAnon u E)) (hu : u.hidden = []) :
    Env.OuterMbSyn_m353I Γ E :=
  h.of_outFramesSub_m367B (Env.outFrames_bindings_consAnon u E).symm subset_rfl
    (fun x hx => by rw [Env.hidden_consAnon, hu, List.nil_append] at hx; exact hx)
    (fun p hp => by
      rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append] at hp
      exact hp)

/-- **`outer_mb_syn` at an environment reading no mutable borrow** (the fixtures of the namespace
    regressions: no subject at all). -/
theorem Env.OuterMbSyn_m353I.of_noMB_m367B {Γ : BC.LftCtx} {Ω : Env}
    (hnmb : ∀ π ℓ α₀ α τ_p_0 τ_p w, ¬ EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.OuterMbSyn_m353I Γ Ω := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w _ hb hr
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  exact absurd (.base hl hr) (hnmb ⟨i, P⟩ ℓ α₀ α τ_p_0 τ_p w)

/-- **`outer_mb_syn` at an environment with no binding outside the current frame** (e.g. the
    wrapper's single-frame state): the clause is vacuous. -/
theorem Env.OuterMbSyn_m353I.of_noOuter_m367B {Γ : BC.LftCtx} {Ω : Env}
    (hno : Ω.bindings.length ≤ Ω.curFrame.bindings.length) : Env.OuterMbSyn_m353I Γ Ω := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb _
  have := (List.getElem?_eq_some_iff.mp hb).1
  omega

/-- **`outer_mb_syn` across a step keeping the outer bindings, not shrinking `frz` and keeping the
    anchor chains of the lifetimes still hidden** (the reveals: the plain unfold and policy P
    before it; twin of `Env.OuterNFSyn_m349I.of_outerMapHid_m354A`). -/
theorem Env.OuterMbSyn_m353I.of_outerMapHid_m367B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω)
    (hsm : ∀ j, Ω'.curFrame.bindings.length ≤ j →
      ∃ j', Ω.curFrame.bindings.length ≤ j' ∧ Ω'.bindings[j]? = Ω.bindings[j']?)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hfz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω')
    (hch : ∀ a η, η ∈ Env.chain Ω a → η ∈ Ω'.hidden → η ∈ Env.chain Ω' a) :
    Env.OuterMbSyn_m353I Γ' Ω' := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr
  obtain ⟨j', hj', hbj⟩ := hsm i hi
  have h' := h j' x root P ℓ α₀ α τ_p_0 τ_p w hj' (by rw [← hbj]; exact hb) hr
  have htr : ∀ a, (¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a) →
      ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω' P a := by
    intro a ha
    rcases ha with h1 | ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
    · exact .inl h1
    · refine .inr ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩
      rcases hη with hη | ⟨η, hm, hc⟩
      · exact .inl hη
      · have hl : Ω'.lookup i = some root := by simp [Env.lookup, hb]
        exact .inr ⟨η, hm, hch a η hc
          (Env.mem_hidden_of_lookup hl η (hrQ.hidden_subset η (by simp [Value.hidden, hm])))⟩
  exact ⟨fun hfr hfrz => htr α₀ (h'.1 (fun hm => hfr (hf hm)) (fun hm => hfrz (hfz hm))),
    fun a ha hfr hfrz => htr a (h'.2 a ha (fun hm => hfr (hf hm)) (fun hm => hfrz (hfz hm)))⟩

/-- `Env.OuterMbSyn_m353I.of_outerMapHid_m367B` with the outer bindings kept at their positions. -/
theorem Env.OuterMbSyn_m353I.of_outerHid_m367B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hfz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω')
    (hch : ∀ a η, η ∈ Env.chain Ω a → η ∈ Ω'.hidden → η ∈ Env.chain Ω' a) :
    Env.OuterMbSyn_m353I Γ' Ω' :=
  h.of_outerMapHid_m367B
    (fun j hj => ⟨j, by rw [← hcur]; exact hj, hout j (by rw [← hcur]; exact hj)⟩) hf hfz hch

/-- `Env.OuterMbSyn_m353I.of_outerMapHid_m367B` with the outer frames kept. -/
theorem Env.OuterMbSyn_m353I.of_outFramesHid_m367B {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hfz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω')
    (hch : ∀ a η, η ∈ Env.chain Ω a → η ∈ Ω'.hidden → η ∈ Env.chain Ω' a) :
    Env.OuterMbSyn_m353I Γ' Ω' := by
  refine h.of_outerMapHid_m367B (fun j hj => ⟨j - Ω'.curFrame.bindings.length +
    Ω.curFrame.bindings.length, Nat.le_add_left _ _, ?_⟩) hf hfz hch
  rw [Env.bindings_outer_m354A Ω' hj, Env.bindings_outer_m354A Ω (Nat.le_add_left _ _), hout,
    Nat.add_sub_cancel]

/-- The field at a `sim_inv` state without held values. -/
theorem Env.SimInvariant.outerMbSyn_nil_m367B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.OuterMbSyn_m353I Γ Ω := by
  simpa only [Env.consAnonList_nil] using hinv.outerMbSyn

/-- **`outer_mb_syn` across a step keeping the outer frames' bindings**, the current frame's
    length, the hidden lifetimes and the anchor pairs, at a `sim_inv` source with no held value
    (the hypotheses of `Env.SimKitKS.of_outerSame`). -/
theorem Env.SimInvariant.outerMbSyn_outerSame_m367B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω') := by
  rw [Env.consAnonList_nil]
  exact hinv.outerMbSyn_nil_m367B.of_outerMap
    (fun j hj => ⟨j, by rw [← hcur]; exact hj, hout j (by rw [← hcur]; exact hj)⟩) subset_rfl
    (Env.frz_sub_of_iff_m367B subset_rfl hA) (Env.chain_sub_of_iff_m354A hH hA)

/-- **`outer_mb_syn` at a target with the source's outer frames, hidden lifetimes and anchor pairs**
    (the hypotheses of `Env.SimKitKS.of_outFramesB`). -/
theorem Env.SimInvariant.outerMbSyn_outFramesB_m367B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {held held' : List Value} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hoF : (Env.consAnonList held' Ω').outFrames.bindings =
      (Env.consAnonList held Ω).outFrames.bindings)
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω').hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω').anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.OuterMbSyn_m353I Γ (Env.consAnonList held' Ω') :=
  hinv.outerMbSyn.of_outFrames_m367B hoF subset_rfl (Env.frz_sub_of_iff_m367B subset_rfl hA)
    (Env.chain_sub_of_iff_m354A hH hA)

/-! ### V1's exemption-free borrow clause (round m402A, N0 of `reports/bc3-wI-m399.md`) -/

/-- **V1's borrow clause** (m353I's `Env.OuterMbSynA_m353I`, verbatim): `outer_mb_syn` without the
    activated-content disjunct. -/
def Env.OuterMbSynA_m399I (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  Env.OuterMbSyn_m353I Γ Ω

/-- V1's clause is the stored one (round m402A: the stored clause is V1's form). -/
theorem Env.OuterMbSynA_m399I.toB {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterMbSynA_m399I Γ Ω) :
    Env.OuterMbSyn_m353I Γ Ω := h

/-- The stored clause is V1's (round m402A). -/
theorem Env.OuterMbSyn_m353I.toA_m402A {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterMbSyn_m353I Γ Ω) :
    Env.OuterMbSynA_m399I Γ Ω := h

end BorrowCheck.LLBCA

end
