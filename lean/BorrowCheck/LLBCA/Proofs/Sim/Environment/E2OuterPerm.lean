module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms
public import BorrowCheck.LLBCA.Proofs.FrzMono
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # `dead_forms_outer` along a correspondence of its subjects (round 12)

`Env.DeadFormsOuter.of_perm_w2` (also used by the Call producers, `Call/Framing/KitE2Call.lean`); the
reduction `Env.DeadFormsOuter.of_fks_w2` and, since round 13, the derived
`Env.SimInvariant.deadFormsOuter` (from the stored `outer_prot_forms`). -/

/-- **`dead_forms_outer` from a correspondence of its subjects** keeping the hidden lifetimes and the
    anchor pairs (up to permutation): every target subject outside the current frame is a source
    subject outside the current frame, not inside a folded value hiding its chain there. -/
theorem Env.DeadFormsOuter.of_perm_w2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {E E' : Env} (ho : Env.DeadFormsOuter D Δ Γ E)
    (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (hA : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors)
    (hcorr : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead E' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → ¬ E'.InsideFoldedHidingChain π' α₀ →
      (E'.OutsideCurFrame π' ∨ E'.EntersPinnedContent π') →
      ∃ π, EnvRead E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ E.InsideFoldedHidingChain π α₀ ∧
        (E'.OutsideCurFrame π' → E.OutsideCurFrame π) ∧
        (E'.EntersPinnedContent π' → E.EntersPinnedContent π))
    (hU : E'.upConstraints = E.upConstraints := by rfl) :
    Env.DeadFormsOuter D Δ Γ E' := by
  have hK : Env.hctx Γ E' = Env.hctx Γ E := Env.hctx_congr hH hA hU
  have hF : Env.frz Γ E' = Env.frz Γ E := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π' ℓ α₀ τ_p_0 τ_p w hr hex hout
  obtain ⟨π, hr₀, hex₀, hout₀, -⟩ := hcorr π' ℓ α₀ τ_p_0 τ_p w hr hex (.inl hout)
  rw [hK, hF]
  exact ho π ℓ α₀ τ_p_0 τ_p w hr₀ hex₀ (hout₀ hout)

/-- A position below the head of `Env.consAnon v X` inside a folded value hiding the chain of
    `α₀` is so below the head of `Env.consAnon u X`, when the chains agree. -/
theorem Env.insideFoldedHidingChain_consAnon_swap_succ {X : Env} {u v : Value} {k : Nat}
    {Q : PathElems} {α₀ : Lifetime}
    (hC : Env.chain (Env.consAnon u X) α₀ = Env.chain (Env.consAnon v X) α₀)
    (h : (Env.consAnon u X).InsideFoldedHidingChain ⟨k + 1, Q⟩ α₀) :
    (Env.consAnon v X).InsideFoldedHidingChain ⟨k + 1, Q⟩ α₀ := by
  obtain ⟨⟨pf, P⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprj, hrf, hη⟩ := h
  simp only at hpos
  subst hpos
  exact ⟨⟨k + 1, P⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprj,
    consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hrf), by rwa [← hC]⟩

/-- **`outer_prot_forms` across a change of the head binding** `Env.consAnon v X ⇝ Env.consAnon u X`
    keeping the hidden lifetimes and the anchor pairs (up to permutation): the subjects outside the
    current frame lie in `X`, at the same paths, with the same visibility and classes. -/
theorem Env.OuterProtForms.consAnon_swap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {X : Env} {u v : Value} (h : Env.OuterProtForms D Δ Γ (Env.consAnon v X))
    (hH : ∀ a, a ∈ (Env.consAnon u X).hidden ↔ a ∈ (Env.consAnon v X).hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u X).anchors ↔ p ∈ (Env.consAnon v X).anchors) :
    Env.OuterProtForms D Δ Γ (Env.consAnon u X) := by
  have hK : Env.hctx Γ (Env.consAnon u X) = Env.hctx Γ (Env.consAnon v X) := Env.hctx_congr hH hA
  have hP : Env.prot Γ (Env.consAnon u X) = Env.prot Γ (Env.consAnon v X) :=
    Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ (Env.consAnon u X) = Env.frz Γ (Env.consAnon v X) := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  rintro ⟨k, Q⟩ ℓ α₀ τ_p_0 τ_p w hr hex ho hvis hh hp hnf
  cases k with
  | zero => exact absurd ho Env.not_outsideCurFrame_consAnon_zero
  | succ k =>
      rw [hK]
      rw [hP] at hp
      rw [hF] at hnf
      exact h ⟨k + 1, Q⟩ ℓ α₀ τ_p_0 τ_p w
        (consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr))
        (fun hi => hex (Env.insideFoldedHidingChain_consAnon_swap_succ
          (Env.chain_congr_perm (fun a => (hH a).symm) (fun p => (hA p).symm) α₀) hi))
        (Env.outsideCurFrame_consAnon_succ.mpr (Env.outsideCurFrame_consAnon_succ.mp ho))
        (fun hv => hvis (Env.visiblePath_consAnon_succ.mpr (Env.visiblePath_consAnon_succ.mp hv)))
        (List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh))) hp hnf

/-- **`dead_forms_outer` from `frozen_kill_steps` and `outer_frozen`, up to one class** (round 12,
    `reports/bc3-w2-r12.md` §2): a dead plain mutable borrow outside the current frame, not inside a
    folded value hiding its chain, has its form or a frozen initial lifetime, given the target's
    FKS v1 and `outer_frozen`, except when its path is not visible and `α₀ ∈ hidden(Ω) ∩ prot(Γ, Ω)`;
    that class is the premise `hres`. The cases: `α₀ ∈ Γ.frozen` (escape); a visible path, in a named
    outer binding (`outer_frozen`: `α₀ ∈ initLfts ⊆ frozen(Γ^Ω)`); not visible with `α₀` not hidden
    (FKS's outer class) or hidden and not protected (FKS's hidden class). -/
theorem Env.DeadFormsOuter.of_fks_w2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hfks : Env.FrozenKillStepsV1 D Δ Γ Ω) (hof : Env.OuterFrozen Γ Ω)
    (hres : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
      Ω.OutsideCurFrame π_b → ¬ Ω.VisiblePath π_b → α₀ ∈ Ω.hidden.toFinset → α₀ ∈ Env.prot Γ Ω →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨ α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω) :
    Env.DeadFormsOuter D Δ Γ Ω := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hex ho
  by_cases hfr : α₀ ∈ Γ.frozen
  · exact .inr (Finset.mem_union_left _ hfr)
  by_cases hvis : Ω.VisiblePath π_b
  · obtain ⟨x, root, hb, hva⟩ := hvis
    obtain ⟨b, root', hb', hrv⟩ := EnvRead.iff_bindings.mp hr
    rw [hb] at hb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have hi : Ω.curFrame.bindings.length ≤ π_b.pos := ho
    have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
      rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hi] at hb
      rw [Env.outFrames_bindings]
      exact List.mem_of_getElem? hb
    have h0 := hof x root hmem (Finset.mem_union_right _ (Read.mutBorrow_initLft hrv hva))
    rw [Env.hctx_frozen] at h0
    exact .inr h0
  by_cases hh : α₀ ∈ Ω.hidden.toFinset
  · by_cases hp : α₀ ∈ Env.prot Γ Ω
    · exact hres π_b ℓ α₀ τ_p_0 τ_p w hr hex ho hvis hh hp
    · exact .inl ((hfks π_b ℓ α₀ none τ_p_0 τ_p w
        ⟨hr, hvis, .inl (Finset.mem_sdiff.mpr ⟨hh, hp⟩), hex⟩).1 (.inl rfl))
  · exact .inl ((hfks π_b ℓ α₀ none τ_p_0 τ_p w
      ⟨hr, hvis, .inr ⟨ho, fun hm => (Finset.mem_union.mp hm).elim hfr hh⟩, hex⟩).1 (.inl rfl))

/-- **`dead_forms_outer` from `outer_prot_forms`** (R27.31 (d), R27.32 §2.3): given FKS v1 and
    `outer_frozen`, the stored `outer_prot_forms` is exactly the class `hres` of
    `Env.DeadFormsOuter.of_fks_w2`. -/
theorem Env.DeadFormsOuter.of_outerProtForms {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hfks : Env.FrozenKillStepsV1 D Δ Γ Ω) (hof : Env.OuterFrozen Γ Ω)
    (hop : Env.OuterProtForms D Δ Γ Ω) : Env.DeadFormsOuter D Δ Γ Ω :=
  Env.DeadFormsOuter.of_fks_w2 hfks hof
    fun π_b ℓ α₀ τ_p_0 τ_p w hr hex ho hvis hh hp => by
      by_cases hfz : α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω
      · exact .inr hfz
      · exact .inl (hop π_b ℓ α₀ τ_p_0 τ_p w hr hex ho hvis hh hp hfz)

/-- **`dead_forms_outer` is derived** (R27.31 (d), round 13): from `frozen_kill_steps` (v1),
    `outer_frozen` and the stored `outer_prot_forms`. -/
theorem Env.SimInvariant.deadFormsOuter {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) :
    Env.DeadFormsOuter D Δ Γ (Env.consAnonList held Ω) :=
  .of_outerProtForms h.frozenKillSteps.1 h.core.outerFrozen h.outerProtForms

/-- `Env.SimInvariant.deadFormsOuter` without the P3D and outer kill-step fields. -/
theorem Env.SimInvariantNoP3.deadFormsOuter {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariantNoP3 D Δ Γ held Ω) :
    Env.DeadFormsOuter D Δ Γ (Env.consAnonList held Ω) :=
  .of_outerProtForms h.frozenKillSteps.1 h.core.outerFrozen h.outerProtForms

/-- **`dead_forms_outer` from the kit** (R27.32 §2.3): the kit stores `outer_prot_forms` only; the
    rest of `dead_forms_outer` comes from FKS v1 and `outer_frozen`. -/
theorem Env.SimKitH.deadFormsOuter {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (hk : Env.SimKitH D Δ Γ held Ω)
    (hfks : Env.FrozenKillStepsV1 D Δ Γ (Env.consAnonList held Ω))
    (hof : Env.OuterFrozen Γ (Env.consAnonList held Ω)) :
    Env.DeadFormsOuter D Δ Γ (Env.consAnonList held Ω) :=
  .of_outerProtForms hfks hof hk.outerProtForms

/-- The invariant kit of an invariant. -/
theorem Env.SimInvariant.kitH {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) : Env.SimKitH D Δ Γ held Ω :=
  ⟨h.pmbAnchorsHidden, h.phiFoldExists, h.outerProtForms⟩

end BorrowCheck.LLBCA

end
