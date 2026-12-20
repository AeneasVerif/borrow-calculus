module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitOuterWrap

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The new `sim_inv` fields across steps keeping the outer frames

Transports of `tracked_uncrossable` (`Env.TrackedUncrossableD`, design R27.36 I1), of the live half
of `outer_prot_forms` (`Env.OuterProtKillForms`, F-OUT2, R27.37 §5) and of the gate G₂ of
`frozen_kill_steps` (`Env.FksViewKillProt`, P2-K) along a step that keeps the outer frames'
bindings, the current frame's length, the hidden lifetimes and the anchor pairs (the twins of
`Env.OuterProtForms.of_outerSame`). They let the producers rewriting the current frame pass the
fields to their builders (`hlo`, `hks`). (Round m346B, docstring only: the bridge accessors these
transports first replaced, `…loansLandedOuterTODO` and `…killStepFieldsTODO` of the former
`Env.CoreSimInvariant.simKitsTODO`, were deleted in round m342B, `Environment/Invariant.lean`;
the builders take the fields as arguments.) Proof-only. -/

/-- Updating a binding of the current frame leaves the outer frames alone (the Environment-level
    copy of `Env.outFrames_update_of_lt`, `EndLifetimes/Core/KillStepsOuter.lean`). -/
theorem Env.outFrames_update_of_lt_cur_kst :
    ∀ (Ω : Env) (i : Nat) (v : Value), i < Ω.curFrame.bindings.length →
      (Ω.update i v).outFrames = Ω.outFrames
  | ⟨[], _⟩, _, _, h => by simp [Env.curFrame, Env.bindings] at h
  | ⟨.frame :: _, _⟩, _, _, h => by simp [Env.curFrame, Env.bindings] at h
  | ⟨.binding _ _ :: _, _⟩, 0, _, _ => rfl
  | ⟨.binding _ _ :: rest, U⟩, i + 1, v, h => by
      have hrest : i < (Env.mk rest U).curFrame.bindings.length := by
        simpa [Env.curFrame, Env.bindings] using h
      exact Env.outFrames_update_of_lt_cur_kst ⟨rest, U⟩ i v hrest

/-- An update writing back the value a binding already holds leaves the elements unchanged. -/
theorem Env.updateElems_self_kst :
    ∀ (elems : List EnvElem) (i : Nat) (v : Value),
      (Env.mk (Env.updateElems elems i v) ∅).bindings[i]? = (Env.mk elems ∅).bindings[i]? →
      Env.updateElems elems i v = elems
  | [], _, _, _ => rfl
  | .frame :: t, i, v, h => by
      simp only [Env.updateElems]
      exact congrArg (List.cons .frame)
        (Env.updateElems_self_kst t i v (by simpa [Env.updateElems] using h))
  | .binding b w :: t, 0, v, h => by
      simp only [Env.updateElems, Env.bindings_cons_binding, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq, true_and] at h
      subst h
      rfl
  | .binding b w :: t, i + 1, v, h => by
      simp only [Env.updateElems]
      exact congrArg (List.cons (.binding b w))
        (Env.updateElems_self_kst t i v (by simpa [Env.updateElems] using h))

/-- **The outer frames of a one-binding update of the current frame**: an update at `k` agreeing
    with `Ω` off a position `i` of the current frame keeps the outer frames (at `k = i` it is a
    current-frame update; otherwise it writes back the value already there). -/
theorem Env.outFrames_update_of_rest_kst {Ω : Env} {k i : Nat} {v : Value}
    (hi : i < Ω.curFrame.bindings.length)
    (hrest : ∀ j, j ≠ i → (Ω.update k v).bindings[j]? = Ω.bindings[j]?) :
    (Ω.update k v).outFrames = Ω.outFrames := by
  by_cases hk : k = i
  · subst hk
    exact Env.outFrames_update_of_lt_cur_kst Ω k v hi
  · have hself : Ω.update k v = Ω := by
      cases Ω with
      | mk elems U =>
          exact congrArg (fun es => Env.mk es U) (Env.updateElems_self_kst elems k v (hrest k hk))
    rw [hself]

/-- With the outer frames and the current frame's length kept, the bindings outside the current
    frame are kept. -/
theorem Env.bindings_outside_of_outFrames_kst {Ω Ω' : Env}
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hoF : Ω'.outFrames.bindings = Ω.outFrames.bindings) :
    ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]? := by
  intro j hj
  rw [Ω'.bindings_eq_curFrame_append, Ω.bindings_eq_curFrame_append,
    List.getElem?_append_right (hcur ▸ hj), List.getElem?_append_right hj, hcur,
    ← Env.outFrames_bindings, ← Env.outFrames_bindings, hoF]

/-- **`tracked_uncrossable` across a step keeping the outer frames** and the current frame's
    length: at depth `0` the subjects are outer bindings, kept; at depth `k + 1` the environment
    `outFrames^[k + 1]` is kept. -/
theorem Env.TrackedUncrossableD.of_outFrames {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.TrackedUncrossableD D L Φ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hoF : Ω'.outFrames = Ω.outFrames) : Env.TrackedUncrossableD D L Φ Ω' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ht
  cases k with
  | zero =>
      have ho₀ : Ω.OutsideCurFrame π := by
        unfold Env.OutsideCurFrame at ho ⊢
        simp only [Function.iterate_zero, id] at ho
        rwa [← hcur]
      have hb₀ : Ω.bindings[π.pos]? = some (.named x, root) := by
        simp only [Function.iterate_zero, id] at hb
        rw [← Env.bindings_outside_of_outFrames_kst hcur (by rw [hoF]) π.pos ho₀]
        exact hb
      exact h 0 π x root ℓ α₀ α τ_p_0 τ_p w ho₀ hb₀ hr ht
  | succ k =>
      rw [Function.iterate_succ_apply, hoF] at ho hb
      exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w (by rwa [Function.iterate_succ_apply])
        (by rwa [Function.iterate_succ_apply]) hr ht

/-- **The live half of `outer_prot_forms` across a step keeping the outer frames' bindings**, the
    current frame's length, the hidden lifetimes and the anchor pairs (twin of
    `Env.OuterProtForms.of_outerSame`). -/
theorem Env.OuterProtKillForms.of_outerSame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.OuterProtKillForms D Δ Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterProtKillForms D Δ Γ Ω' := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hfold ho hvis hh hp hnf
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [← hcur]
  have hb := hout π_b.pos ho₀
  have hread : ∀ {ρ : Path} {x : Value}, ρ.pos = π_b.pos → (EnvRead Ω' ρ x ↔ EnvRead Ω ρ x) :=
    fun hρ => by rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hρ, hb]
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  refine h π_b ℓ α₀ a τ_p_0 τ_p w ((hread rfl).mp hr) ?_ ho₀ ?_
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh))) hp hnf
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩
    exact hfold ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, (hread hpos).mpr hrQ,
      by rwa [Env.chain_congr_perm hH hA α₀]⟩
  · rintro ⟨x, v, hv, hvv⟩
    exact hvis ⟨x, v, by rw [hb]; exact hv, hvv⟩

/-- **The gate G₂ of `frozen_kill_steps` across a step keeping the outer frames' bindings**, the
    current frame's length, the hidden lifetimes and the anchor pairs. -/
theorem Env.FksViewKillProt.of_outerSame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.FksViewKillProt D Δ Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.FksViewKillProt D Δ Γ Ω' := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hH hA hU
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hvis ho hh ha hf
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [← hcur]
  have hb := hout π_b.pos ho₀
  have hread : EnvRead Ω' π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ↔
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hb]
  rw [hK]
  refine h π_b ℓ α₀ a τ_p_0 τ_p w (hread.mp hr) ?_ ho₀
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)))
    (fun hm => ha (List.mem_toFinset.mpr ((hH a).mpr (List.mem_toFinset.mp hm)))) hf
  rintro ⟨x, v, hv, hvv⟩
  exact hvis ⟨x, v, by rw [hb]; exact hv, hvv⟩

/-- **P2-K-H across a step keeping the outer frames' bindings**, the current frame's length, the
    hidden lifetimes and the anchor pairs (round m287A; twin of
    `Env.OuterProtKillForms.of_outerSame`). -/
theorem Env.OuterProtKillFormsH_m281I.of_outerSame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.OuterProtKillFormsH_m281I D Δ Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterProtKillFormsH_m281I D Δ Γ Ω' := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr ho hvis ha hp hnf hne
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [← hcur]
  have hb := hout π_b.pos ho₀
  have hread : ∀ {ρ : Path} {x : Value}, ρ.pos = π_b.pos → (EnvRead Ω' ρ x ↔ EnvRead Ω ρ x) :=
    fun hρ => by rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hρ, hb]
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  refine h π_b ℓ α₀ a τ_p_0 τ_p w ((hread rfl).mp hr) ho₀ ?_
    (List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp ha))) hp hnf hne
  rintro ⟨x, v, hv, hvv⟩
  exact hvis ⟨x, v, by rw [hb]; exact hv, hvv⟩

/-- **`outer_nf_syn` across a step keeping the outer frames' bindings**, the current frame's
    length, the hidden lifetimes and the anchor pairs (round m352A; twin of
    `Env.OuterProtKillFormsH_m281I.of_outerSame`): the clause reads only the outer bindings, the
    frozen set and the anchor chains (`Env.chain_congr_perm`). -/
theorem Env.OuterNFSyn_m349I.of_outerSame {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.OuterNFSyn_m349I Γ Ω' := by
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro i x root P a hi hb hs
  have hi₀ : Ω.curFrame.bindings.length ≤ i := by rw [← hcur]; exact hi
  rw [hF] at hs
  rcases h i x root P a hi₀ (by rw [← hout i hi₀]; exact hb) hs with h1 |
      ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h1
  · exact .inr ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr,
      by rwa [Env.chain_congr_perm hH hA a]⟩

/-- **`outer_mb_syn` across a step keeping the outer frames' bindings**, the current frame's
    length, the hidden lifetimes and the anchor pairs (round m364A; twin of
    `Env.OuterNFSyn_m349I.of_outerSame`): the clause reads only the outer bindings, the frozen set,
    the frozen-reached set (`Env.frz`, a function of the anchor pairs) and the anchor chains. -/
theorem Env.OuterMbSyn_m353I.of_outerSame {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.OuterMbSyn_m353I Γ Ω' := by
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr
  have hi₀ : Ω.curFrame.bindings.length ≤ i := by rw [← hcur]; exact hi
  have h' := h i x root P ℓ α₀ α τ_p_0 τ_p w hi₀ (by rw [← hout i hi₀]; exact hb) hr
  refine ⟨fun hf hz => ?_, fun a ha hf hz => ?_⟩
  · rw [hF] at hz
    rcases h'.1 hf hz with h1 | ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr', hη⟩
    · exact .inl h1
    · exact .inr ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr',
        by rwa [Env.chain_congr_perm hH hA α₀]⟩
  · rw [hF] at hz
    rcases h'.2 a ha hf hz with h1 | ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr', hη⟩
    · exact .inl h1
    · exact .inr ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr',
        by rwa [Env.chain_congr_perm hH hA a]⟩

/-- **The kill-step kit at the target of a step keeping the outer frames** (the retargetings and
    rewrites of the current frame), from the source's `sim_inv`. -/
theorem Env.SimKitKS.of_outerSame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimKitKS D Δ Γ [] Ω' := by
  have hc : ∀ E : Env, Env.consAnonList [] E = E := Env.consAnonList_nil
  have hk : Env.OuterProtKillForms D Δ Γ Ω := by simpa only [hc] using hinv.outerProtKillForms
  have hv : Env.FksViewKillProt D Δ Γ Ω := by simpa only [hc] using hinv.fksViewKillProt
  have hkH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [hc] using hinv.outerProtKillFormsH
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
    exact hk.of_outerSame hcur hout hH hA hU
  · rw [hc]
    exact hv.of_outerSame hcur hout hH hA hU
  · rw [hc]
    exact hkH.of_outerSame hcur hout hH hA hU

/-- P2-K-H of a kit with no held value (round m287A). -/
theorem Env.SimKitKS.outerProtKillFormsH_nil {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.SimKitKS D Δ Γ [] Ω) : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
  simpa only [Env.consAnonList_nil] using h.outerProtKillFormsH

/-- The live half of `outer_prot_forms` of a kit with no held value. -/
theorem Env.SimKitKS.outerProtKillForms_nil {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.SimKitKS D Δ Γ [] Ω) : Env.OuterProtKillForms D Δ Γ Ω := by
  simpa only [Env.consAnonList_nil] using h.outerProtKillForms

/-! ### The live kill-step fields across a one-binding update reading back -/

/-- Proof-only: every live mutable borrow of `v'` (not visible when the binder `b` is named) reads
    back in `v` at the same path, with the visibility kept backward, the folds hiding a chain kept
    forward, and every typing of the source content at its promise in a kill-step context of `K`
    kept by the target content — or has its kill-step at its view in `K` directly, the view being
    below the initial lifetime (the live twin of `Value.OuterBackF`, for the kill-step fields). -/
def Value.OuterBackL (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (b : BC.Binder)
    (v v' : Value) : Prop :=
  ∀ (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read v' P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → (∀ x, b = .named x → ¬ v'.VisibleAlong P) →
    (HasType D Δ (K.killOpt (some a)) ∅ w' τ_p ∧ BC.LftLe K (some a) (some α₀)) ∨
    ∃ w, Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      (∀ x, b = .named x → v.VisibleAlong P → v'.VisibleAlong P) ∧
      (∀ y ch, v.InsideFoldedHidingIn y ch P → v'.InsideFoldedHidingIn y ch P) ∧
      ∀ x, HasType D Δ (K.killOpt x) ∅ w τ_p → HasType D Δ (K.killOpt x) ∅ w' τ_p

/-- Proof-only: `Value.OuterBackL` with the source path free (`P₀`): a live mutable borrow of
    `v'` reads back in `v` at some path, e.g. one level up across a hidden wrap. -/
def Value.OuterBackLS (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (b : BC.Binder)
    (v v' : Value) : Prop :=
  ∀ (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read v' P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → (∀ x, b = .named x → ¬ v'.VisibleAlong P) →
    (HasType D Δ (K.killOpt (some a)) ∅ w' τ_p ∧ BC.LftLe K (some a) (some α₀)) ∨
    ∃ P₀ w, Read v P₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      (∀ x, b = .named x → v.VisibleAlong P₀ → v'.VisibleAlong P) ∧
      (∀ y ch, v.InsideFoldedHidingIn y ch P₀ → v'.InsideFoldedHidingIn y ch P) ∧
      ∀ x, HasType D Δ (K.killOpt x) ∅ w τ_p → HasType D Δ (K.killOpt x) ∅ w' τ_p

/-- `Value.OuterBackL` is the same-path instance of `Value.OuterBackLS`. -/
theorem Value.OuterBackL.toLS {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {b : BC.Binder}
    {v v' : Value} (h : Value.OuterBackL D Δ K b v v') : Value.OuterBackLS D Δ K b v v' :=
  fun P ℓ α₀ a τ_p_0 τ_p w' hr hnv =>
    (h P ℓ α₀ a τ_p_0 τ_p w' hr hnv).imp_right fun ⟨w, hrd, hv, hi, ht⟩ => ⟨P, w, hrd, hv, hi, ht⟩

/-- A subject of a kill-step field after a one-binding update reading back
    (`Value.OuterBackLS`) has its kill-step forms directly, or is a source subject at the same
    position with the same classes. -/
private theorem Env.update_backL_subject_kst {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {i : Nat}
    {K : BC.LftCtx} {b : BC.Binder} {v v' : Value} (hget : Ω.bindings[i]? = some (b, v))
    (hb : Value.OuterBackLS D Δ K b v v') (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hr : EnvRead (Ω.update i v') π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w'))
    (hvis : ¬ (Ω.update i v').VisiblePath π_b) :
    (HasType D Δ (K.killOpt (some a)) ∅ w' τ_p ∧ BC.LftLe K (some a) (some α₀)) ∨
    ∃ π₀ w, π₀.pos = π_b.pos ∧ EnvRead Ω π₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      ¬ Ω.VisiblePath π₀ ∧
      (∀ y, Ω.InsideFoldedHidingChain π₀ y → (Ω.update i v').InsideFoldedHidingChain π_b y) ∧
      ∀ x, HasType D Δ (K.killOpt x) ∅ w τ_p → HasType D Δ (K.killOpt x) ∅ w' τ_p := by
  have hC : Env.chain (Ω.update i v') = Env.chain Ω :=
    funext fun a => Env.chain_congr_perm hH hA a
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨k, Q⟩ := π_b
  obtain ⟨b', u', hb', hrd'⟩ := EnvRead.iff_bindings.mp hr
  by_cases hki : k = i
  · subst hki
    rw [hbind, List.getElem?_set_self hlt] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have hnv : ∀ x, b = .named x → ¬ v'.VisibleAlong Q := by
      rintro x rfl hv
      exact hvis ⟨x, v', by rw [hbind, List.getElem?_set_self hlt], hv⟩
    rcases hb Q ℓ α₀ a τ_p_0 τ_p w' hrd' hnv with hform | ⟨P₀, w, hrd, hvb, hib, htr⟩
    · exact .inl hform
    refine .inr ⟨⟨k, P₀⟩, w, rfl, EnvRead.iff_bindings.mpr ⟨b, v, hget, hrd⟩,
      fun ⟨x, u, hu, hvu⟩ => ?_, fun y hi => ?_, htr⟩
    · rw [hget] at hu
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
      exact hnv x rfl (hvb x rfl hvu)
    · obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
      rw [hget] at hb₀
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀)
      refine Env.insideFoldedHidingChain_iff_value.mpr
        ⟨b, v', by rw [hbind, List.getElem?_set_self hlt], ?_⟩
      rw [hC]
      exact hib y _ hin
  · have hne : (Ω.update i v').bindings[k]? = Ω.bindings[k]? := by
      rw [hbind, List.getElem?_set_ne (Ne.symm hki)]
    rw [hne] at hb'
    refine .inr ⟨⟨k, Q⟩, w', rfl, EnvRead.iff_bindings.mpr ⟨b', u', hb', hrd'⟩,
      fun ⟨x, u, hu, hvu⟩ => hvis ⟨x, u, hne.trans hu, hvu⟩, fun y hi => ?_, fun _ h => h⟩
    obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
    refine Env.insideFoldedHidingChain_iff_value.mpr ⟨b₀, v₀, ?_, ?_⟩
    · exact (show (Ω.update i v').bindings[(⟨k, Q⟩ : Path).pos]? = _ from hne).trans hb₀
    · rw [hC]
      exact hin

/-- **The live half of `outer_prot_forms` across a one-binding update** keeping the hidden lifetimes
    and the anchor pairs, whose new value reads back (`Value.OuterBackL`; twin of
    `Env.OuterProtForms.update_of_backFH`). -/
theorem Env.OuterProtKillForms.update_of_backL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value} (h : Env.OuterProtKillForms D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hb : Value.OuterBackLS D Δ (Env.hctx Γ Ω) b v v') :
    Env.OuterProtKillForms D Δ Γ (Ω.update i v') := by
  have hK : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hP : Env.prot Γ (Ω.update i v') = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ (Ω.update i v') = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  have hcur := Env.curFrame_bindings_length_update Ω i v'
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hr hfold ho hvis hh hp hnf
  rw [hK]
  obtain ⟨hform, hle⟩ | ⟨π₀, w, hpos, hr₀, hnv₀, hch, htr⟩ :=
    Env.update_backL_subject_kst hget hb hH hA hr hvis
  · unfold HasType at hform ⊢
    exact hform.mono (BC.Ctx.Le.kill_le hle)
  have ho₀ : Ω.OutsideCurFrame π₀ := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [hcur, ← hpos] at ho
  rw [hP] at hp
  rw [hF] at hnf
  exact htr _ (h π₀ ℓ α₀ a τ_p_0 τ_p w hr₀ (fun hi => hfold (hch α₀ hi)) ho₀ hnv₀
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh))) hp hnf)

/-- **P2-K-H across a one-binding update** keeping the hidden lifetimes and the anchor pairs, whose
    new value reads back (`Value.OuterBackLS`; round m287A, twin of
    `Env.OuterProtKillForms.update_of_backL`: a direct form is at the view already). -/
theorem Env.OuterProtKillFormsH_m281I.update_of_backL {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value}
    (h : Env.OuterProtKillFormsH_m281I D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hb : Value.OuterBackLS D Δ (Env.hctx Γ Ω) b v v') :
    Env.OuterProtKillFormsH_m281I D Δ Γ (Ω.update i v') := by
  have hK : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hP : Env.prot Γ (Ω.update i v') = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ (Ω.update i v') = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  have hcur := Env.curFrame_bindings_length_update Ω i v'
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hr ho hvis ha hp hnf hne
  rw [hK]
  obtain ⟨hform, -⟩ | ⟨π₀, w, hpos, hr₀, hnv₀, -, htr⟩ :=
    Env.update_backL_subject_kst hget hb hH hA hr hvis
  · exact hform
  have ho₀ : Ω.OutsideCurFrame π₀ := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [hcur, ← hpos] at ho
  rw [hP] at hp
  rw [hF] at hnf
  exact htr _ (h π₀ ℓ α₀ a τ_p_0 τ_p w hr₀ ho₀ hnv₀
    (List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp ha))) hp hnf hne)

/-- **The gate G₂ of `frozen_kill_steps` across a one-binding update** keeping the hidden lifetimes
    and the anchor pairs, whose new value reads back (`Value.OuterBackL`). -/
theorem Env.FksViewKillProt.update_of_backL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value} (h : Env.FksViewKillProt D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hb : Value.OuterBackLS D Δ (Env.hctx Γ Ω) b v v') :
    Env.FksViewKillProt D Δ Γ (Ω.update i v') := by
  have hK : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hcur := Env.curFrame_bindings_length_update Ω i v'
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hr hvis ho hh ha hf
  rw [hK]
  obtain ⟨hform, -⟩ | ⟨π₀, w, hpos, hr₀, hnv₀, -, htr⟩ :=
    Env.update_backL_subject_kst hget hb hH hA hr hvis
  · exact hform
  have ho₀ : Ω.OutsideCurFrame π₀ := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [hcur, ← hpos] at ho
  exact htr _ (h π₀ ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ ho₀
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)))
    (fun hm => ha (List.mem_toFinset.mpr ((hH a).mpr (List.mem_toFinset.mp hm)))) hf)

/-- **`fks_view_all` (FKS-VA) across a one-binding update** keeping the hidden lifetimes and the
    anchor pairs, whose new value reads back (`Value.OuterBackLS`; round m22, w1): a subject of the
    target has its kill-step form directly, or is a source subject, its exemption pulled back. -/
theorem Env.FksViewAll.update_of_backL_m22 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value} (h : Env.FksViewAll D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hb : Value.OuterBackLS D Δ (Env.hctx Γ Ω) b v v') :
    Env.FksViewAll D Δ Γ (Ω.update i v') := by
  have hK : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω := Env.hctx_congr hH hA
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hr hvis hh ha hf
  rw [hK]
  obtain ⟨hform, -⟩ | ⟨π₀, w, -, hr₀, hnv₀, hch, htr⟩ :=
    Env.update_backL_subject_kst hget hb hH hA hr hvis
  · exact hform
  exact htr _ (h π₀ ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh))) ha fun hi => hf (hch α₀ hi))

/-- **`fks_view_hid` (F‴ₕ) across a one-binding update** keeping the hidden lifetimes and the anchor
    pairs, whose new value reads back (round m114D; the twin of
    `Env.FksViewAll.update_of_backL_m22`): `prot` is kept (same live lifetimes and anchors). -/
theorem Env.FksViewHidUnprot_m112D.update_of_backL_m114D {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value}
    (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hb : Value.OuterBackLS D Δ (Env.hctx Γ Ω) b v v') :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i v') := by
  have hK : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hP : Env.prot Γ (Ω.update i v') = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hr hvis hne hnp
  rw [hK]
  obtain ⟨hform, -⟩ | ⟨π₀, w, -, hr₀, hnv₀, hch, htr⟩ :=
    Env.update_backL_subject_kst hget hb hH hA hr hvis
  · exact hform
  have hnp' : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π₀ α₀) ∨
      (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π₀ a) :=
    hnp.imp
      (fun ⟨hh, hp, hf⟩ => ⟨List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)),
        hP ▸ hp, fun hi => hf (hch α₀ hi)⟩)
      (fun ⟨hh, hp, hf⟩ => ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp hh)),
        hP ▸ hp, fun hi => hf (hch a hi)⟩)
  exact htr _ (h π₀ ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ hne hnp')

/-- The kill-step kit across a one-binding update reading back at shifted paths
    (`Value.OuterBackLS`), from the source's `sim_inv`. -/
theorem Env.SimKitKS.update_of_backLS {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {i : Nat} {b : BC.Binder} {v v' : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hb : Value.OuterBackLS D Δ (Env.hctx Γ Ω) b v v') :
    Env.SimKitKS D Δ Γ [] (Ω.update i v') := by
  have hc : ∀ E : Env, Env.consAnonList [] E = E := Env.consAnonList_nil
  have hk : Env.OuterProtKillForms D Δ Γ Ω := by simpa only [hc] using hinv.outerProtKillForms
  have hv : Env.FksViewKillProt D Δ Γ Ω := by simpa only [hc] using hinv.fksViewKillProt
  have hkH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [hc] using hinv.outerProtKillFormsH
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
    exact hk.update_of_backL hget hH hA hb
  · rw [hc]
    exact hv.update_of_backL hget hH hA hb
  · rw [hc]
    exact hkH.update_of_backL hget hH hA hb

/-- The kill-step kit across a one-binding update reading back, from the source's `sim_inv`. -/
theorem Env.SimKitKS.update_of_backL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {i : Nat} {b : BC.Binder} {v v' : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hb : Value.OuterBackL D Δ (Env.hctx Γ Ω) b v v') :
    Env.SimKitKS D Δ Γ [] (Ω.update i v') :=
  Env.SimKitKS.update_of_backLS hinv hget hH hA hb.toLS

/-- The kill-step kit and `fks_view_hid` (round m114D; before, `fks_view_all`) across a
    one-binding update reading back (`Value.OuterBackL`), from the source's `sim_inv` (round m22). -/
theorem Env.SimKitKS.update_of_backL_fva_m22 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hb : Value.OuterBackL D Δ (Env.hctx Γ Ω) b v v') :
    Env.SimKitKS D Δ Γ [] (Ω.update i v') ∧
      Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i v') :=
  ⟨Env.SimKitKS.update_of_backL hinv hget hH hA hb,
    (show Env.FksViewHidUnprot_m112D D Δ Γ Ω by simpa only [Env.consAnonList_nil] using
      hinv.fksViewHidUnprot).update_of_backL_m114D hget hH hA hb.toLS⟩

/-- **A hidden wrap reads back for the live kill-step fields** (`Value.OuterBackLS`; live twin of
    `Value.OuterBack.hiddenWrap`): a borrow outside the wrapped value is the source's, with a
    content of the same BC view; one inside it is the source's one `.loan` step up. -/
theorem Value.OuterBackLS.hiddenWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {b : BC.Binder} {root root' v_a : Value} {Q : PathElems} {ℓ : LoanId} {α : Option Lifetime}
    (hW : Write root Q (hwrap ℓ α v_a) root') (hr : Read root Q v_a) :
    Value.OuterBackLS D Δ K b root root' := by
  intro P ℓ' α₀ a τ_p_0 τ_p w' h _
  rcases Write.hiddenWrap_mb_back ℓ α hW hr h with ⟨w, hS, hrd, hwt⟩ | ⟨T, rfl, hrd⟩
  · refine .inr ⟨P, w, hrd, fun _ _ => (Write.visibleAlong_nonext hW hS).mpr,
      fun _ ch hi => Value.InsideFoldedHidingIn.hiddenWrap_nonext ℓ α hW hr hS hi, fun _ ht => ?_⟩
    unfold HasType at ht ⊢
    rw [hwt]
    exact ht
  · refine .inr ⟨Q ++ T, w', hrd, fun _ _ hv => ?_,
      fun _ ch hi => Value.InsideFoldedHidingIn.hiddenWrap_ext ℓ α hW hr hi, fun _ ht => ht⟩
    obtain ⟨hvQ, hvT⟩ := (Read.visibleAlong_append hr T).mp hv
    refine (Read.visibleAlong_append hW.readback (.loan :: T)).mpr ⟨?_, ?_⟩
    · refine (Write.visibleAlong_iff hW Q fun e S hS => ?_).mpr hvQ
      have := congrArg List.length hS
      simp at this
    · exact (hwrap_visibleAlong ℓ α).mpr hvT

/-- **A node rewrite keeping the children and the BC view reads back** for the live kill-step
    fields (live twin of `Value.OuterBackD.ofNode`), when the visibility of every position is kept
    backward (`hvb`). Instance: PIN at an invisible position. -/
theorem Value.OuterBackL.ofNode {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {b : BC.Binder}
    {root root' old nt : Value} {Q : PathElems}
    (hW : Write root Q nt root') (hr : Read root Q old)
    (hch : ∀ e, nt.childAt e = old.childAt e) (hbc : nt.toBC = old.toBC)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hold : ∀ T n αs τs υs ηs ζ φ, old ≠ .adt T n false αs τs υs ηs ζ φ)
    (hvb : ∀ P, root.VisibleAlong P → root'.VisibleAlong P) :
    Value.OuterBackL D Δ K b root root' := by
  intro P ℓ α₀ a τ_p_0 τ_p w' h _
  have hfwd := fun y ch => Write.insideFoldedHidingIn_fwd_node (α₀ := y) (P := P) hW hr hch hold ch
  by_cases hS : ∀ T, P ≠ Q ++ T
  · obtain ⟨r, hrd, hrel⟩ := hW.read_back_nonext hr hS h
    have hrel' : Value.WrapRel nt old r _ :=
      hrel.imp id fun ⟨T, _, hw, hrT⟩ => ⟨T, hw, hrT⟩
    obtain ⟨w, rfl, hw⟩ := hrel'.mutBorrow_back hnt rfl
    refine .inr ⟨w, hrd, fun _ _ => hvb P, hfwd, fun _ ht => ?_⟩
    unfold HasType at ht ⊢
    rw [hw.toBC_eq hbc]
    exact ht
  · push Not at hS
    obtain ⟨T, rfl⟩ := hS
    obtain ⟨m, hm, hmT⟩ := Read.split h
    obtain rfl := Read.det hm hW.readback
    cases T with
    | nil =>
        cases Read.det hmT (.base rfl rfl)
        exact absurd rfl (hnt _ _ _ _ _ _)
    | cons e T =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmT
        exact .inr ⟨w', hr.append (Read.cons_iff.mpr ⟨c, (hch e).symm.trans hc, hcT⟩),
          fun _ _ => hvb _, hfwd, fun _ ht => ht⟩

/-! ### `loans_landed` across a one-binding update of the current frame -/

/-- Landedness only reads the environment through the anchor chain. -/
theorem Value.LandedAt.of_chain_kst {D : BC.DeclCtx} {Ω Ω' : Env} {root : Value} {P : PathElems}
    {α₀ : Lifetime} (h : root.LandedAt D Ω P α₀) (hC : Env.chain Ω α₀ ⊆ Env.chain Ω' α₀) :
    root.LandedAt D Ω' P α₀ := by
  rcases h with h | h | h | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩))
    rcases hη with hη | ⟨η, hm, hc⟩
    · exact .inl hη
    · exact .inr ⟨η, hm, hC hc⟩

/-! ### Fix B of `reports/bc3-inv-entrycut.md`: landing read in the whole environment -/

/-- (E1) A non-empty anchor chain of `α₀` makes `α₀` hidden. -/
theorem Env.hidden_of_mem_chain_kst {E : Env} {α₀ η : Lifetime} (h : η ∈ Env.chain E α₀) :
    α₀ ∈ E.hidden := by
  rw [Env.mem_chain] at h
  cases h with
  | single hs => exact Env.mem_hidden_of_mem_anchors hs.1
  | tail _ hs => exact Env.mem_hidden_of_mem_anchors hs.1

/-- (E2) At an unhidden `α₀` landing does not depend on the environment read. -/
theorem Value.LandedAt.env_indep_kst {D : BC.DeclCtx} {E : Env} {root : Value} {P : PathElems}
    {α₀ : Lifetime} (hn : α₀ ∉ E.hidden) (h : root.LandedAt D E P α₀) (E' : Env) :
    root.LandedAt D E' P α₀ := by
  rcases h with h | h | h | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩))
    rcases hη with hη | ⟨η, -, hc⟩
    · exact .inl hη
    · exact absurd (Env.hidden_of_mem_chain_kst hc) hn

/-- The bindings of the frames below the current one follow the current frame's. -/
theorem Env.bindings_split_kst (Ω : Env) :
    Ω.bindings = Ω.curFrame.bindings ++ Ω.outFrames.bindings := by
  rw [Env.outFrames_bindings]
  exact Env.bindings_eq_curFrame_append Ω

/-- A binding of the frames below the current one at depth `k` is a binding outside the current
    frame of the whole environment. -/
theorem Env.outer_index_kst (k : Nat) {Ω : Env} {j : Nat} {b : BC.Binder × Value}
    (hb : (Env.outFrames^[k] Ω).bindings[j]? = some b)
    (ho : (Env.outFrames^[k] Ω).curFrame.bindings.length ≤ j) :
    ∃ i, Ω.bindings[i]? = some b ∧ Ω.curFrame.bindings.length ≤ i := by
  induction k generalizing Ω with
  | zero => exact ⟨j, hb, ho⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply] at hb ho
      obtain ⟨i, hi, -⟩ := ih hb ho
      refine ⟨Ω.curFrame.bindings.length + i, ?_, by omega⟩
      rw [Env.bindings_split_kst Ω, List.getElem?_append_right (by omega)]
      simpa using hi

/-- The anchor chains of the frames below the current one are chains of the whole environment. -/
theorem Env.chain_outFrames_sub_kst (Ω : Env) (α₀ : Lifetime) :
    Env.chain Ω.outFrames α₀ ⊆ Env.chain Ω α₀ := by
  have hm : ∀ p ∈ Ω.outFrames.bindings, p ∈ Ω.bindings := fun p hp => by
    rw [Env.bindings_split_kst Ω]
    exact List.mem_append_right _ hp
  refine Env.chain_mono (fun x hx => ?_) (fun p hp => ?_) α₀
  · simp only [Env.hidden, List.mem_flatMap] at hx ⊢
    obtain ⟨q, hq, hx⟩ := hx
    exact ⟨q, hm q hq, hx⟩
  · simp only [Env.anchors, Env.folds, List.mem_flatMap] at hp ⊢
    obtain ⟨f, ⟨q, hq, hf⟩, hp⟩ := hp
    exact ⟨f, ⟨q, hm q hq, hf⟩, hp⟩

/-- (E3) **`outer_loans_landed` follows from `loans_landed`** (Fix B, claim EC-5): every depth's
    loan of a named binding outside the current frame, whose lifetime is not frozen, is one of
    `loans_landed`'s outer clause. -/
theorem Env.OuterLoansLandedD.of_loansLanded_kst {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Ω : Env} (h : Env.LoansLanded D Γ Ω)
    (hΦ : ∀ k, Γ.frozen ⊆ Φ k) : Env.OuterLoansLandedD D Φ Ω := by
  intro k π x root α₀ ho hb hl hn
  obtain ⟨i, hi, hle⟩ := Env.outer_index_kst k hb ho
  exact h i x root π.projs α₀ hi hl (.inr ⟨hle, fun hm => hn (hΦ k hm)⟩)

/-- (K11 §1.2) **`promise_landed` gives the per-depth `Env.TrackedCrossPromise`** at the constant
    families `(Γ.live, Γ.frozen)`: a binding of the frames below the current one at depth `k` is a
    binding outside the current frame of the whole environment (`Env.outer_index_kst`), its
    tracked borrows are subjects, its untracked loans are subjects, and both read the hiding chain
    in the whole environment (Fix B). -/
theorem Env.PromiseLandedInv.outer {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.PromiseLandedInv D Γ Ω) :
    Env.TrackedCrossPromise D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr htr hexp hl ha
  obtain ⟨i, hi, hle⟩ := Env.outer_index_kst k hb ho
  exact h i x root π.projs ℓ α₀ α τ_p_0 τ_p w X a hi hr (.inr ⟨hle, htr⟩) hexp hl (.inr ⟨hle, ha⟩)

/-- (E3, round m90I) `Env.OuterLoansLandedD.of_loansLanded_kst` from the stored clause of the frames
    below the current one alone (the only part it reads). -/
theorem Env.OuterLoansLandedD.of_loansLandedOuter_m90I {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Ω : Env} (h : Env.LoansLandedOuter D Γ Ω)
    (hΦ : ∀ k, Γ.frozen ⊆ Φ k) : Env.OuterLoansLandedD D Φ Ω := by
  intro k π x root α₀ ho hb hl hn
  obtain ⟨i, hi, hle⟩ := Env.outer_index_kst k hb ho
  exact h i x root π.projs α₀ hi hl hle (.inr fun hm => hn (hΦ k hm))

/-- (round m90I) `Env.PromiseLandedInv.outer` from the stored clause of the frames below the current
    one alone (the only part it reads). -/
theorem Env.PromiseLandedOuter.outer_m90I {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.PromiseLandedOuter D Γ Ω) :
    Env.TrackedCrossPromise D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr htr hexp hl ha
  obtain ⟨i, hi, hle⟩ := Env.outer_index_kst k hb ho
  exact h i x root π.projs ℓ α₀ α τ_p_0 τ_p w X a hi hr hle (.inr ⟨hle, htr⟩) hexp hl (.inr ha)

/-- **P3D in the K11 form from `sim_inv`** (`reports/bc3-design-k11.md` §K′2 "Derived"): the
    promise half from `promise_landed` (`Env.PromiseLandedInv.outer`), the landing half from
    `loans_landed` (E3, Fix B); since round m90I from the stored outer clauses only (no bridge). -/
theorem Env.SimInvariant.p3DK {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) :
    Env.P3DK D (fun _ => Γ.live) (fun _ => Γ.frozen) (Env.consAnonList held Ω) :=
  ⟨Env.PromiseLandedOuter.outer_m90I h.promiseLandedOuter,
    Env.OuterLoansLandedD.of_loansLandedOuter_m90I h.loansLandedOuter fun _ => subset_rfl⟩

/-- The per-step value fact of `loans_landed` at a rewrite `root ↦ out` of a binding of the current
    frame (design R27.36 §3.1, claim X8, `.curMove`): when every hard loan of `root` whose
    lifetime is hidden is landed, so is every such loan of `out`. -/
def Value.HiddenLandedKept (D : BC.DeclCtx) (Ω : Env) (root out : Value) : Prop :=
  (∀ P α₀, root.LandSubjectAt P α₀ → α₀ ∈ Ω.hidden → root.LandedAt D Ω P α₀) →
    ∀ P α₀, out.LandSubjectAt P α₀ → α₀ ∈ Ω.hidden → out.LandedAt D Ω P α₀

/-- **`loans_landed` across a one-binding update of the current frame** keeping the hidden lifetimes
    and the anchor pairs, given the per-step value fact (`Value.HiddenLandedKept`). -/
theorem Env.LoansLanded.of_updateCur_kst {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hi : i < Ω.curFrame.bindings.length)
    (hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hkept : Value.HiddenLandedKept D Ω root out) :
    Env.LoansLanded D Γ (Ω.update i out) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hcur := Env.curFrame_bindings_length_update Ω i out
  have hbind := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x r P α₀ hb hl hc
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH α₀).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hbx, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hbx
    have hh : α₀ ∈ Ω.hidden := hc₀.resolve_right fun ⟨hj, _⟩ => by omega
    have hroot : ∀ P α₀, root.LandSubjectAt P α₀ → α₀ ∈ Ω.hidden → root.LandedAt D Ω P α₀ :=
      fun P a hl ha => h j x root P a hget hl (.inl ha)
    exact (hkept hroot P α₀ hl hh).of_chain_kst (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x r P α₀ hb hl hc₀).of_chain_kst (hC α₀)

/-- The gate G₂ of `frozen_kill_steps` of a kit with no held value. -/
theorem Env.SimKitKS.fksViewKillProt_nil {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.SimKitKS D Δ Γ [] Ω) : Env.FksViewKillProt D Δ Γ Ω := by
  simpa only [Env.consAnonList_nil] using h.fksViewKillProt

/-! ### Steps keeping the outer frames, the current frame's length may change

The eval steps push and pop held values and locals of the current frame: the bindings outside it are
the same up to the shift of the current frame's length. -/

/-- A binding outside the current frame of `Ω'` is the binding of `Ω` at the shifted position when
    the outer frames' bindings are kept. -/
theorem Env.bindings_outside_shift_kst {Ω Ω' : Env}
    (hoF : Ω'.outFrames.bindings = Ω.outFrames.bindings) {k : Nat}
    (hk : Ω'.curFrame.bindings.length ≤ k) :
    Ω'.bindings[k]? =
      Ω.bindings[k - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length]? := by
  have hk₀ : Ω.curFrame.bindings.length ≤
      k - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length := by omega
  rw [Ω'.bindings_eq_curFrame_append, Ω.bindings_eq_curFrame_append,
    List.getElem?_append_right hk, List.getElem?_append_right hk₀,
    ← Env.outFrames_bindings, ← Env.outFrames_bindings, hoF,
    Nat.add_sub_cancel]

/-- The source subject of an outer subject of `Ω'` (shifted position, same binding). -/
private theorem Env.outer_shift_subject_kst {Ω Ω' : Env}
    (hoF : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    {π_b : Path} {u : Value} {α₀ : Lifetime} (ho : Ω'.OutsideCurFrame π_b)
    (hr : EnvRead Ω' π_b u) :
    ∃ π₀ : Path, EnvRead Ω π₀ u ∧ Ω.OutsideCurFrame π₀ ∧
      (Ω.VisiblePath π₀ → Ω'.VisiblePath π_b) ∧
      (Ω.InsideFoldedHidingChain π₀ α₀ → Ω'.InsideFoldedHidingChain π_b α₀) := by
  obtain ⟨k, Q⟩ := π_b
  have hk : Ω'.curFrame.bindings.length ≤ k := ho
  have hb := Env.bindings_outside_shift_kst hoF hk
  have hC : Env.chain Ω' = Env.chain Ω := funext fun a => Env.chain_congr_perm hH hA a
  refine ⟨⟨k - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length, Q⟩, ?_,
    show Ω.curFrame.bindings.length ≤
      k - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length by omega, ?_, ?_⟩
  · obtain ⟨b, v, hbv, hrd⟩ := EnvRead.iff_bindings.mp hr
    exact EnvRead.iff_bindings.mpr ⟨b, v, hb ▸ hbv, hrd⟩
  · rintro ⟨x, v, hv, hvv⟩
    exact ⟨x, v, hb.trans hv, hvv⟩
  · intro hi
    obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
    refine Env.insideFoldedHidingChain_iff_value.mpr ⟨b₀, v₀, hb.trans hb₀, ?_⟩
    rw [hC]
    exact hin

/-- **The live half of `outer_prot_forms` across a step keeping the outer frames' bindings** (the
    current frame may grow or shrink), the hidden lifetimes and the anchor pairs. -/
theorem Env.OuterProtKillForms.of_outFramesB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.OuterProtKillForms D Δ Γ Ω)
    (hoF : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterProtKillForms D Δ Γ Ω' := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hfold ho hvis hh hp hnf
  obtain ⟨π₀, hr₀, ho₀, hvb, hib⟩ :=
    Env.outer_shift_subject_kst (α₀ := α₀) hoF hH hA ho hr
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  exact h π₀ ℓ α₀ a τ_p_0 τ_p w hr₀ (fun hi => hfold (hib hi)) ho₀ (fun hv => hvis (hvb hv))
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh))) hp hnf

/-- **The gate G₂ of `frozen_kill_steps` across a step keeping the outer frames' bindings** (the
    current frame may grow or shrink), the hidden lifetimes and the anchor pairs. -/
theorem Env.FksViewKillProt.of_outFramesB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.FksViewKillProt D Δ Γ Ω)
    (hoF : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.FksViewKillProt D Δ Γ Ω' := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hH hA hU
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hvis ho hh ha hf
  obtain ⟨π₀, hr₀, ho₀, hvb, -⟩ :=
    Env.outer_shift_subject_kst (α₀ := α₀) hoF hH hA ho hr
  rw [hK]
  exact h π₀ ℓ α₀ a τ_p_0 τ_p w hr₀ (fun hv => hvis (hvb hv)) ho₀
    (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)))
    (fun hm => ha (List.mem_toFinset.mpr ((hH a).mpr (List.mem_toFinset.mp hm)))) hf

/-- **P2-K-H across a step keeping the outer frames' bindings** (the current frame may grow or
    shrink), the hidden lifetimes and the anchor pairs (round m287A). -/
theorem Env.OuterProtKillFormsH_m281I.of_outFramesB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.OuterProtKillFormsH_m281I D Δ Γ Ω)
    (hoF : Ω'.outFrames.bindings = Ω.outFrames.bindings)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterProtKillFormsH_m281I D Δ Γ Ω' := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr ho hvis ha hp hnf hne
  obtain ⟨π₀, hr₀, ho₀, hvb, -⟩ :=
    Env.outer_shift_subject_kst (α₀ := α₀) hoF hH hA ho hr
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  exact h π₀ ℓ α₀ a τ_p_0 τ_p w hr₀ ho₀ (fun hv => hvis (hvb hv))
    (List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp ha))) hp hnf hne

/-- **`tracked_uncrossable` across a step keeping the outer frames** (the current frame may grow or
    shrink): at depth `0` the subjects are outer bindings at shifted positions; at depth `k + 1`
    the environment `outFrames^[k + 1]` is kept. -/
theorem Env.TrackedUncrossableD.of_outFramesE {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.TrackedUncrossableD D L Φ Ω) (hoF : Ω'.outFrames = Ω.outFrames) :
    Env.TrackedUncrossableD D L Φ Ω' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ht
  cases k with
  | zero =>
      simp only [Function.iterate_zero, id] at ho hb
      have hk : Ω'.curFrame.bindings.length ≤ π.pos := ho
      have hb₀ := (Env.bindings_outside_shift_kst (Ω := Ω) (Ω' := Ω')
        (by rw [hoF]) hk).symm.trans hb
      refine h 0 ⟨π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length, π.projs⟩
        x root ℓ α₀ α τ_p_0 τ_p w (show Ω.curFrame.bindings.length ≤
          π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length by omega) hb₀ hr ht
  | succ k =>
      rw [Function.iterate_succ_apply, hoF] at ho hb
      exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w (by rwa [Function.iterate_succ_apply])
        (by rwa [Function.iterate_succ_apply]) hr ht

/-- **The kill-step kit at the target of an eval step** keeping the outer frames' bindings, the
    hidden lifetimes and the anchor pairs (held values and current frame may change). -/
theorem Env.SimKitKS.of_outFramesB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held held' : List Value} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hoF : (Env.consAnonList held' Ω').outFrames.bindings =
      (Env.consAnonList held Ω).outFrames.bindings)
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω').hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω').anchors ↔ p ∈ (Env.consAnonList held Ω).anchors)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimKitKS D Δ Γ held' Ω' :=
  have hU' : (Env.consAnonList held' Ω').upConstraints = (Env.consAnonList held Ω).upConstraints := by
    simpa only [Env.upConstraints_consAnonList] using hU
  ⟨hinv.outerProtKillForms.of_outFramesB hoF hH hA hU',
    hinv.fksViewKillProt.of_outFramesB hoF hH hA hU',
    hinv.outerProtKillFormsH.of_outFramesB hoF hH hA hU'⟩

/-- The kill-step kit after pushing a held value hiding no lifetime. -/
theorem Env.SimKitKS.pushPlain_kst {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {u : Value} (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hu : u.hidden = []) : Env.SimKitKS D Δ Γ (u :: held) Ω := by
  have hT : Env.consAnonList (u :: held) Ω = Env.consAnon u (Env.consAnonList held Ω) := rfl
  refine Env.SimKitKS.of_outFramesB hinv
    (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) (fun a => ?_) (fun p => ?_)
  · rw [hT, Env.hidden_consAnon, hu, List.nil_append]
  · rw [hT, Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]

/-- The kill-step kit after popping a held value hiding no lifetime. -/
theorem Env.SimKitKS.popPlain_kst {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {u : Value} (hinv : Env.SimInvariant D Δ Γ (u :: held) Ω)
    (hu : u.hidden = []) : Env.SimKitKS D Δ Γ held Ω := by
  have hT : Env.consAnonList (u :: held) Ω = Env.consAnon u (Env.consAnonList held Ω) := rfl
  refine Env.SimKitKS.of_outFramesB hinv
    (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) (fun a => ?_) (fun p => ?_)
  · rw [hT, Env.hidden_consAnon, hu, List.nil_append]
  · rw [hT, Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]

/-- The kill-step kit after a rewrite of the held values only (same base environment), keeping
    the hidden lifetimes and the anchor pairs. -/
theorem Env.SimKitKS.heldOnly_kst {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held held' : List Value} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω).hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω).anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.SimKitKS D Δ Γ held' Ω :=
  Env.SimKitKS.of_outFramesB hinv
    (by rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]) hH hA

/-- A write in the current frame keeps the outer frames. -/
theorem EnvWrite.outFrames_of_lt_kst {Ω Ω' : Env} {π : Path} {v : Value}
    (hw : EnvWrite Ω π v Ω') (h : π.pos < Ω.curFrame.bindings.length) :
    Ω'.outFrames = Ω.outFrames := by
  cases hw with
  | base _ _ hΩ =>
      subst hΩ
      exact Env.outFrames_update_of_lt_cur_kst Ω _ _ h

/-- The kill-step kit after pushing an anonymous value hiding no lifetime onto no held value. -/
theorem Env.SimKitKS.push_kst {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {u : Value}
    (h : Env.SimKitKS D Δ Γ [] Ω) (hu : u.hidden = []) : Env.SimKitKS D Δ Γ [u] Ω := by
  have hT : Env.consAnonList [u] Ω = Env.consAnon u (Env.consAnonList [] Ω) := rfl
  have hoF : (Env.consAnonList [u] Ω).outFrames.bindings =
      (Env.consAnonList [] Ω).outFrames.bindings := by
    rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]
  have hH : ∀ a, a ∈ (Env.consAnonList [u] Ω).hidden ↔ a ∈ (Env.consAnonList [] Ω).hidden :=
    fun a => by rw [hT, Env.hidden_consAnon, hu, List.nil_append]
  have hA : ∀ p, p ∈ (Env.consAnonList [u] Ω).anchors ↔ p ∈ (Env.consAnonList [] Ω).anchors :=
    fun p => by rw [hT, Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]
  exact ⟨h.outerProtKillForms.of_outFramesB hoF hH hA (by simp),
    h.fksViewKillProt.of_outFramesB hoF hH hA (by simp),
    h.outerProtKillFormsH.of_outFramesB hoF hH hA (by simp)⟩

/-! ### Environments with no mutable borrow (fixtures) -/

/-- A binding of an outer environment `outFrames^[k] Ω` is a binding of `Ω`. -/
theorem Env.mem_bindings_of_mem_outFrames_iter {Ω : Env} {p : BC.Binder × Value} :
    ∀ k, p ∈ (Env.outFrames^[k] Ω).bindings → p ∈ Ω.bindings
  | 0, h => h
  | k + 1, h => by
      rw [Function.iterate_succ_apply'] at h
      exact Env.mem_bindings_of_mem_outFrames_iter k (Env.mem_bindings_of_mem_outFrames h)

/-- **The kill-step kit of an environment with no mutable borrow.** -/
theorem Env.SimKitKS.of_noMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : ∀ π ℓ α₀ α τ_p_0 τ_p w, ¬ EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.SimKitKS D Δ Γ [] Ω :=
  ⟨fun _ _ _ _ _ _ _ hr => absurd hr (h _ _ _ _ _ _ _),
    fun _ _ _ _ _ _ _ hr => absurd hr (h _ _ _ _ _ _ _),
    fun _ _ _ _ _ _ _ hr => absurd hr (h _ _ _ _ _ _ _)⟩

/-- **The promise kit of an environment with no mutable borrow** (no subject borrow). -/
theorem Env.SimKitPL.of_noMutBorrow {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env}
    (h : ∀ π ℓ α₀ α τ_p_0 τ_p w, ¬ EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.SimKitPL D Γ [] Ω := by
  refine ⟨fun i x root S ℓ α₀ α τ_p_0 τ_p w _ _ hb hr _ _ _ _ => ?_, .nil _ _⟩
  have hb' : Ω.bindings[i]? = some (.named x, root) := hb
  exact (h ⟨i, S⟩ _ _ _ _ _ _ (.base (by simp [Env.lookup, hb']) hr)).elim

/-- **The landing kit of an environment with no landing subject**: no mutable loan, virtual
    mutable loan, reservation or cyclic reserved loan. -/
theorem Env.SimKitP3.of_noMutBorrowLoan {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env}
    (hml : ∀ π vis ℓ α₀ α τ_f τs, ¬ EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs))
    (hvml : ∀ π α₀ α v τ_f τs, ¬ EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs))
    (hrl : ∀ π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs,
      ¬ EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hcrl : ∀ π vis ℓ Α_c β₀ β τ_f τs v_c,
      ¬ EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)) :
    Env.SimKitP3 D Γ [] Ω := by
  refine ⟨fun i x root P α₀ hb hl _ => ?_, .nil _ _⟩
  have hb' : Ω.bindings[i]? = some (.named x, root) := hb
  have hlk : Ω.lookup i = some root := by simp [Env.lookup, hb']
  rcases hl with ((⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀', α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, -⟩) | hs
  · exact absurd (.base hlk hr) (hml ⟨i, P⟩ _ _ _ _ _ _)
  · exact absurd (.base hlk hr) (hvml ⟨i, P⟩ _ _ _ _ _)
  · exact absurd (.base hlk hr) (hrl ⟨i, P⟩ _ _ _ _ _ _ _ _ _ _ _)
  · obtain ⟨n, hr, hn⟩ := Value.softLoanAt_iff.mp hs
    cases n with
    | resLoan => exact absurd (.base hlk hr) (hrl ⟨i, P⟩ _ _ _ _ _ _ _ _ _ _ _)
    | cyclicResLoan => exact absurd (.base hlk hr) (hcrl ⟨i, P⟩ _ _ _ _ _ _ _ _)
    | _ => exact hn.elim

/-! ### `fks_view_all` across a pushed binding (round m23, w1) -/

/-- **FKS-VA after pushing an anonymous value hiding no lifetime** (round m23): a subject of the
    old bindings is the source's, one position further (the anonymous binding is visible nowhere,
    and the hidden lifetimes, anchors and chains are kept); a subject of the pushed value takes its
    own kill-step form (`hown`). -/
theorem Env.FksViewAll.consAnon_m23 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {u : Value} (h : Env.FksViewAll D Δ Γ Ω) (hu : u.hidden = [])
    (hown : ∀ (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read u P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → α₀ ∈ Ω.hidden → a ≠ α₀ →
      ¬ (Env.consAnon u Ω).InsideFoldedHidingChain ⟨0, P⟩ α₀ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p) :
    Env.FksViewAll D Δ Γ (Env.consAnon u Ω) := by
  have hHe : (Env.consAnon u Ω).hidden = Ω.hidden := by
    rw [Env.hidden_consAnon, hu, List.nil_append]
  have hAe : (Env.consAnon u Ω).anchors = Ω.anchors := by
    rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]
  have hK : Env.hctx Γ (Env.consAnon u Ω) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hHe]) (fun p => by rw [hAe])
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hh ha hf
  rw [hK]
  rw [hHe] at hh
  obtain ⟨p, P⟩ := π_b
  cases p with
  | zero =>
      exact hown P ℓ α₀ a τ_p_0 τ_p w (consAnon_envRead_zero.mp hr) (List.mem_toFinset.mp hh) ha
        hf
  | succ i =>
      refine h ⟨i, P⟩ ℓ α₀ a τ_p_0 τ_p w (consAnon_envRead_succ.mp hr)
        (fun ⟨x, v, hb, hv⟩ => hnv ⟨x, v, by simpa using hb, hv⟩) hh ha fun hi => hf ?_
      obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hη⟩ := hi
      refine ⟨⟨π_f.pos + 1, π_f.projs⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, ?_, hprojs,
        consAnon_envRead_succ.mpr hrf, ?_⟩
      · change π_f.pos + 1 = i + 1
        rw [hpos]
      · rwa [Env.chain_congr hHe hAe]

/-- **`fks_view_hid` (F‴ₕ) after pushing an anonymous value hiding no lifetime** (round m114D;
    the twin of `Env.FksViewAll.consAnon_m23`): the hidden lifetimes and anchors, hence `prot`,
    are kept. -/
theorem Env.FksViewHidUnprot_m112D.consAnon_m114D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {u : Value} (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hu : u.hidden = [])
    (hown : ∀ (P : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read u P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → a ≠ α₀ →
      ((α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧
          ¬ (Env.consAnon u Ω).InsideFoldedHidingChain ⟨0, P⟩ α₀) ∨
       (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧
          ¬ (Env.consAnon u Ω).InsideFoldedHidingChain ⟨0, P⟩ a)) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnon u Ω) := by
  have hHe : (Env.consAnon u Ω).hidden = Ω.hidden := by
    rw [Env.hidden_consAnon, hu, List.nil_append]
  have hAe : (Env.consAnon u Ω).anchors = Ω.anchors := by
    rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]
  have hK : Env.hctx Γ (Env.consAnon u Ω) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hHe]) (fun p => by rw [hAe])
  have hP : Env.prot Γ (Env.consAnon u Ω) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl (fun p => by rw [hAe])
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hne hnp
  rw [hK]
  obtain ⟨p, P⟩ := π_b
  cases p with
  | zero =>
      exact hown P ℓ α₀ a τ_p_0 τ_p w (consAnon_envRead_zero.mp hr) hne
        (hnp.imp (fun ⟨hh, hp, hf⟩ => ⟨hHe ▸ hh, hP ▸ hp, hf⟩)
          fun ⟨hh, hp, hf⟩ => ⟨hHe ▸ hh, hP ▸ hp, hf⟩)
  | succ i =>
      have hift : ∀ (y : Lifetime), Ω.InsideFoldedHidingChain ⟨i, P⟩ y →
          (Env.consAnon u Ω).InsideFoldedHidingChain ⟨i + 1, P⟩ y := by
        intro y ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hη⟩
        refine ⟨⟨π_f.pos + 1, π_f.projs⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, ?_, hprojs,
          consAnon_envRead_succ.mpr hrf, ?_⟩
        · change π_f.pos + 1 = i + 1
          rw [hpos]
        · rwa [Env.chain_congr hHe hAe]
      exact h ⟨i, P⟩ ℓ α₀ a τ_p_0 τ_p w (consAnon_envRead_succ.mp hr)
        (fun ⟨x, v, hb, hv⟩ => hnv ⟨x, v, by simpa using hb, hv⟩) hne
        (hnp.imp (fun ⟨hh, hp, hf⟩ => ⟨hHe ▸ hh, hP ▸ hp, fun hi => hf (hift α₀ hi)⟩)
          fun ⟨hh, hp, hf⟩ => ⟨hHe ▸ hh, hP ▸ hp, fun hi => hf (hift a hi)⟩)

/-- **`fks_view_hid` (F‴ₕ) below a pushed anonymous value with no hidden lifetime and no anchor
    pair** (round m114D; the twin of `Env.FksViewAll.of_consAnon_m26w3`; `prot` is kept). -/
theorem Env.FksViewHidUnprot_m112D.of_consAnon_m114D {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} {Ω : Env}
    (h : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnon v Ω))
    (hH : (Env.consAnon v Ω).hidden = Ω.hidden) (hA : (Env.consAnon v Ω).anchors = Ω.anchors)
    (hK : Env.hctx Γ (Env.consAnon v Ω) = Env.hctx Γ Ω) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hne hnp
  obtain ⟨k, P⟩ := π
  have hC : ∀ y, Env.chain (Env.consAnon v Ω) y = Env.chain Ω y := Env.chain_congr hH hA
  have hP : Env.prot Γ (Env.consAnon v Ω) = Env.prot Γ Ω := Env.prot_congr rfl hH hA
  have h' := h ⟨k + 1, P⟩ ℓ α₀ a τ_p_0 τ_p w (consAnon_envRead_succ.mpr hr)
    (fun hv => hnv (Env.visiblePath_consAnon_succ.mp hv)) hne
    (hnp.imp
      (fun ⟨hh, hp, hnc⟩ => ⟨by rw [hH]; exact hh, by rw [hP]; exact hp,
        fun hc => hnc ((Env.insideFoldedHidingChain_consAnon_succ (hC α₀)).mp hc)⟩)
      (fun ⟨hh, hp, hnc⟩ => ⟨by rw [hH]; exact hh, by rw [hP]; exact hp,
        fun hc => hnc ((Env.insideFoldedHidingChain_consAnon_succ (hC a)).mp hc)⟩))
  rwa [hK] at h'

/-- **`fks_view_hid` after pushing a held value hiding no lifetime and holding no mutable borrow**
    (round m114D; the twin of `Env.FksViewAll.pushNoMB_m23`). -/
theorem Env.FksViewHidUnprot_m112D.pushNoMB_m114D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {u : Value} (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hu : u.hidden = [])
    (hnm : ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read u P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → False) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList (u :: held) Ω) :=
  hinv.fksViewHidUnprot.consAnon_m114D hu fun P ℓ α₀ _ τ_p_0 τ_p w hr _ _ =>
    (hnm P ℓ α₀ _ τ_p_0 τ_p w hr).elim

/-- **FKS-VA after pushing a held value hiding no lifetime and holding no mutable borrow**
    (round m23; copies and literals). -/
theorem Env.FksViewAll.pushNoMB_m23 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {u : Value}
    (hfva : Env.FksViewAll D Δ Γ (Env.consAnonList held Ω)) (hu : u.hidden = [])
    (hnm : ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read u P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → False) :
    Env.FksViewAll D Δ Γ (Env.consAnonList (u :: held) Ω) :=
  hfva.consAnon_m23 hu fun P ℓ α₀ _ τ_p_0 τ_p w hr _ _ _ =>
    (hnm P ℓ α₀ _ τ_p_0 τ_p w hr).elim

/-- FKS-VA of an environment with no mutable borrow (round m23). -/
theorem Env.FksViewAll.of_noMutBorrow_m23 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : ∀ π ℓ α₀ α τ_p_0 τ_p w, ¬ EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.FksViewAll D Δ Γ Ω :=
  fun _ _ _ _ _ _ _ hr => absurd hr (h _ _ _ _ _ _ _)

end BorrowCheck.LLBCA

end
