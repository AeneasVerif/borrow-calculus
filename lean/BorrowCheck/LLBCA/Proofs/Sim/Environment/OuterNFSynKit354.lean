module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.FrzMono

@[expose] public section

/-! # Transports of the stored clause `outer_nf_syn` (round m354A)

Proof-only. Round m354A (`reports/bc3-wA-m354.md`; rounds H3–H6 of `reports/bc3-wI-m349.md`): the
generic transports of `Env.OuterNFSyn_m349I` (field `Env.SimInvariant.outerNFSyn`) used by the
producers of `Env.SimInvariant`. The clause reads only the named bindings outside the current frame,
the frozen lifetimes (its class is the complement) and, through its chain disjunct, the anchor
chains `Env.chain`. So it is kept by every step that maps each outer binding of the target to an
outer binding of the source with the same value (`Env.OuterNFSyn_m349I.of_outerMap`), does not
unfreeze a lifetime, and does not shrink the anchor chains. -/

namespace BorrowCheck.LLBCA

/-- The bindings outside the current frame are those of `Ω.outFrames`, shifted by the current
    frame's length. -/
theorem Env.bindings_outer_m354A (Ω : Env) {j : Nat} (hj : Ω.curFrame.bindings.length ≤ j) :
    Ω.bindings[j]? = Ω.outFrames.bindings[j - Ω.curFrame.bindings.length]? := by
  rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append Ω, List.getElem?_append_right hj]

/-- **`outer_nf_syn` across a step mapping each outer binding of the target to an outer binding of
    the source** with the same binder and value, not unfreezing a lifetime and not shrinking the
    anchor chains. -/
theorem Env.OuterNFSyn_m349I.of_outerMap {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω)
    (hs : ∀ j, Ω'.curFrame.bindings.length ≤ j →
      ∃ j', Ω.curFrame.bindings.length ≤ j' ∧ Ω'.bindings[j]? = Ω.bindings[j']?)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hfz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω')
    (hch : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a) :
    Env.OuterNFSyn_m349I Γ' Ω' := by
  intro i x root P a hi hb hsub
  obtain ⟨j', hj', hbj⟩ := hs i hi
  have hsub' : (root.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
      (root.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) := by
    rcases hsub with ⟨hl, hfr⟩ | ⟨hr, hfr, hfrz⟩
    · exact .inl ⟨hl, fun hm => hfr (hf hm)⟩
    · exact .inr ⟨hr, fun hm => hfr (hf hm), fun hm => hfrz (hfz hm)⟩
  rcases h j' x root P a hj' (by rw [← hbj]; exact hb) hsub' with h1 |
      ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h1
  · refine .inr ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩
    rcases hη with hη | ⟨η, hm, hc⟩
    · exact .inl hη
    · exact .inr ⟨η, hm, hch a hc⟩

/-- **`outer_nf_syn` across a step keeping the bindings of the frames below the current one**. -/
theorem Env.OuterNFSyn_m349I.of_outFrames_m354A {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hfz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω')
    (hch : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a) :
    Env.OuterNFSyn_m349I Γ' Ω' := by
  refine h.of_outerMap (fun j hj => ⟨j - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length,
    Nat.le_add_left _ _, ?_⟩) hf hfz hch
  rw [Env.bindings_outer_m354A Ω' hj, Env.bindings_outer_m354A Ω (Nat.le_add_left _ _), hout,
    Nat.add_sub_cancel]

/-- The anchor chains grow with the hidden lifetimes and the anchor pairs (`Env.chain_mono`), in
    the form the transports take. -/
theorem Env.chain_sub_m354A {Ω Ω' : Env} (hh : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a :=
  Env.chain_mono hh ha

/-- Equal hidden lifetimes and anchor pairs (up to permutation) give equal anchor chains. -/
theorem Env.chain_sub_of_iff_m354A {Ω Ω' : Env} (hh : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden)
    (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a :=
  fun a => (Env.chain_congr_perm (fun x => (hh x).symm) (fun p => (ha p).symm) a).subset

/-- `Env.OuterNFSyn_m349I.of_outFrames_m354A` from an equality of the outer frames, with the hidden
    lifetimes and the anchor pairs compared up to permutation. -/
theorem Env.OuterNFSyn_m349I.of_outFramesIff_m354A {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : Env.OuterNFSyn_m349I Γ' Ω' :=
  h.of_outFrames_m354A (by rw [hout]) hf
    (Env.frz_mono_of_anchors hf fun p hp => (hA p).mpr hp)
    (Env.chain_sub_of_iff_m354A hH hA)

/-- **`outer_nf_syn` after pushing an anonymous value** (a held value: the outer frames, the hidden
    lifetimes and the anchor pairs below it are kept). -/
theorem Env.OuterNFSyn_m349I.consAnon_m354A {Γ : BC.LftCtx} {E : Env} {u : Value}
    (h : Env.OuterNFSyn_m349I Γ E) : Env.OuterNFSyn_m349I Γ (Env.consAnon u E) :=
  h.of_outFrames_m354A (Env.outFrames_bindings_consAnon u E) subset_rfl
    (Env.frz_mono_of_anchors subset_rfl fun p hp => by
      rw [Env.anchors_consAnon]; exact List.mem_append_right _ hp)
    (Env.chain_sub_m354A (fun x hx => by rw [Env.hidden_consAnon]; exact List.mem_append_right _ hx)
      (fun p hp => by rw [Env.anchors_consAnon]; exact List.mem_append_right _ hp))

/-- **`outer_nf_syn` across a change of the held values** with the same hidden lifetimes and
    anchor pairs (twin of `Env.MembersUnexposed_m210C.heldSwap_m248B`). -/
theorem Env.OuterNFSyn_m349I.heldSwap_m354A {Γ : BC.LftCtx} {held held' : List Value} {Ω : Env}
    (h : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω))
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω).hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω).anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.OuterNFSyn_m349I Γ (Env.consAnonList held' Ω) :=
  h.of_outFramesIff_m354A (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList])
    subset_rfl hH hA

/-- **`outer_nf_syn` after popping an anonymous value hiding no lifetime** (twin of
    `Env.MembersUnexposed_m210C.popNoHidden_m248B`). -/
theorem Env.OuterNFSyn_m349I.popAnon_m354A {Γ : BC.LftCtx} {E : Env} {u : Value}
    (h : Env.OuterNFSyn_m349I Γ (Env.consAnon u E)) (hu : u.hidden = []) :
    Env.OuterNFSyn_m349I Γ E :=
  h.of_outFrames_m354A (Env.outFrames_bindings_consAnon u E).symm subset_rfl
    (Env.frz_mono_of_anchors subset_rfl fun p hp => by
      rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append] at hp
      exact hp)
    (Env.chain_sub_m354A
      (fun x hx => by rw [Env.hidden_consAnon, hu, List.nil_append] at hx; exact hx)
      (fun p hp => by
        rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append] at hp
        exact hp))

/-- **`outer_nf_syn` at an environment reading no loan** (no (virtual) mutable loan, reserved loan
    or cyclic reserved loan: no landing subject at all; the fixtures of the namespace regressions),
    and no reserved borrow (round m402A: a reserved borrow with distinct lifetimes is a subject). -/
theorem Env.OuterNFSyn_m349I.of_noLoans_m354A {Γ : BC.LftCtx} {Ω : Env}
    (hnml : ∀ π vis ℓ α₀ α τ_f τs, ¬ EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs))
    (hnvml : ∀ π α₀ α v τ_f τs, ¬ EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs))
    (hnrl : ∀ π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs,
      ¬ EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hncrl : ∀ π vis ℓ Α_c β₀ β τ_f τs v_c,
      ¬ EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c))
    (hnrb : ∀ π res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f,
      ¬ EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    Env.OuterNFSyn_m349I Γ Ω := by
  intro i x root P a _ hb hsub
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  exfalso
  rcases hsub with ⟨hsub, -⟩ | ⟨⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hn, -⟩, -⟩
  swap
  · exact hnrb ⟨i, P⟩ res ℓ a α τ_p τs β₀ β τ_f_0 τ_f (.base hl hn)
  rcases hsub with (((⟨vis, ℓ, α, τ_f, τs, hn⟩ | ⟨α, v, τ_f, τs, hn⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hn, -⟩) |
    (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hn⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hn⟩))
  · exact hnml ⟨i, P⟩ vis ℓ a α τ_f τs (.base hl hn)
  · exact hnvml ⟨i, P⟩ a α v τ_f τs (.base hl hn)
  · exact hnrl ⟨i, P⟩ true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs (.base hl hn)
  · exact hnrl ⟨i, P⟩ false ℓ a α τ_p v_c vis β₀ β τ_f τs (.base hl hn)
  · exact hncrl ⟨i, P⟩ vis ℓ Α_c a β τ_f τs v_c (.base hl hn)

/-- **`outer_nf_syn` at an environment with no binding outside the current frame** (round m394B,
    route W of `reports/bc3-wI-m393.md`; twin of `Env.OuterMbSyn_m353I.of_noOuter_m367B`): the
    clause speaks only of outer bindings. The auto-param of `Env.SimInvariant.Base.toSimB`. -/
theorem Env.OuterNFSyn_m349I.of_noOuter_m393I {Γ : BC.LftCtx} {Ω : Env}
    (hno : Ω.bindings.length ≤ Ω.curFrame.bindings.length) : Env.OuterNFSyn_m349I Γ Ω := by
  intro i x root P a hi hb _
  have := (List.getElem?_eq_some_iff.mp hb).1
  omega

/-- **`outer_nf_syn` across a step keeping the outer bindings and the anchor chains of the
    lifetimes still hidden** (round m354A; the reveals: the plain unfold and policy P before it).
    A chain-landed outer subject keeps its fold (the binding is kept), whose hidden lifetimes are
    hidden in the target, hence still chain members by `hch` (e.g. `Env.chain_of_hidden` with
    `Env.not_anchor_target_of_fold_none`: no anchor-pair target is hidden by the unanchored fold the
    unfold reveals). -/
theorem Env.OuterNFSyn_m349I.of_outerMapHid_m354A {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω)
    (hsm : ∀ j, Ω'.curFrame.bindings.length ≤ j →
      ∃ j', Ω.curFrame.bindings.length ≤ j' ∧ Ω'.bindings[j]? = Ω.bindings[j']?)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hfz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω')
    (hch : ∀ a η, η ∈ Env.chain Ω a → η ∈ Ω'.hidden → η ∈ Env.chain Ω' a) :
    Env.OuterNFSyn_m349I Γ' Ω' := by
  intro i x root P a hi hb hs
  obtain ⟨j', hj', hbj⟩ := hsm i hi
  have hs' : (root.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
      (root.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) := by
    rcases hs with ⟨hl, hfr⟩ | ⟨hr, hfr, hfrz⟩
    · exact .inl ⟨hl, fun hm => hfr (hf hm)⟩
    · exact .inr ⟨hr, fun hm => hfr (hf hm), fun hm => hfrz (hfz hm)⟩
  rcases h j' x root P a hj' (by rw [← hbj]; exact hb) hs' with
    h1 | ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h1
  · refine .inr ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩
    rcases hη with hη | ⟨η, hm, hc⟩
    · exact .inl hη
    · have hl : Ω'.lookup i = some root := by simp [Env.lookup, hb]
      exact .inr ⟨η, hm, hch a η hc
        (Env.mem_hidden_of_lookup hl η (hr.hidden_subset η (by simp [Value.hidden, hm])))⟩

/-- `Env.OuterNFSyn_m349I.of_outerMapHid_m354A` with the outer bindings kept at their positions. -/
theorem Env.OuterNFSyn_m349I.of_outerHid_m354A {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hfz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω')
    (hch : ∀ a η, η ∈ Env.chain Ω a → η ∈ Ω'.hidden → η ∈ Env.chain Ω' a) :
    Env.OuterNFSyn_m349I Γ' Ω' :=
  h.of_outerMapHid_m354A (fun j hj => ⟨j, by rw [← hcur]; exact hj, hout j (by rw [← hcur]; exact hj)⟩)
    hf hfz hch

/-- `Env.OuterNFSyn_m349I.of_outerMapHid_m354A` with the outer frames kept. -/
theorem Env.OuterNFSyn_m349I.of_outFramesHid_m354A {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hf : Γ.frozen ⊆ Γ'.frozen) (hfz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω')
    (hch : ∀ a η, η ∈ Env.chain Ω a → η ∈ Ω'.hidden → η ∈ Env.chain Ω' a) :
    Env.OuterNFSyn_m349I Γ' Ω' := by
  refine h.of_outerMapHid_m354A (fun j hj => ⟨j - Ω'.curFrame.bindings.length +
    Ω.curFrame.bindings.length, Nat.le_add_left _ _, ?_⟩) hf hfz hch
  rw [Env.bindings_outer_m354A Ω' hj, Env.bindings_outer_m354A Ω (Nat.le_add_left _ _), hout,
    Nat.add_sub_cancel]

/-- The field at a `sim_inv` state without held values. -/
theorem Env.SimInvariant.outerNFSyn_nil_m354A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.OuterNFSyn_m349I Γ Ω := by
  simpa only [Env.consAnonList_nil] using hinv.outerNFSyn

/-- **`outer_nf_syn` across a step keeping the outer frames' bindings**, the current frame's
    length, the hidden lifetimes and the anchor pairs, at a `sim_inv` source with no held value
    (the hypotheses of `Env.SimKitKS.of_outerSame`). -/
theorem Env.SimInvariant.outerNFSyn_outerSame_m354A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω') := by
  rw [Env.consAnonList_nil]
  exact hinv.outerNFSyn_nil_m354A.of_outerMap
    (fun j hj => ⟨j, by rw [← hcur]; exact hj, hout j (by rw [← hcur]; exact hj)⟩) subset_rfl
    (Env.frz_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
    (Env.chain_sub_of_iff_m354A hH hA)

/-- **`outer_nf_syn` at a target with the source's outer frames, hidden lifetimes and anchor pairs**
    (the hypotheses of `Env.SimKitKS.of_outFramesB`). -/
theorem Env.SimInvariant.outerNFSyn_outFramesB_m354A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {held held' : List Value} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hoF : (Env.consAnonList held' Ω').outFrames.bindings =
      (Env.consAnonList held Ω).outFrames.bindings)
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω').hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω').anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.OuterNFSyn_m349I Γ (Env.consAnonList held' Ω') :=
  hinv.outerNFSyn.of_outFrames_m354A hoF subset_rfl
    (Env.frz_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
    (Env.chain_sub_of_iff_m354A hH hA)

end BorrowCheck.LLBCA

end
