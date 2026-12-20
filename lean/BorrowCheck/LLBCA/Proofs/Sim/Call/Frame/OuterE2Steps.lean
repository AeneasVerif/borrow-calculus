module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameDeadFormsCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# The outer-frame touch cases of `dead_forms_outer` and `pinned_dead_forms` (C1–C3)

Proof-only. `reports/bc3-hcs-design-v17.md` R27.22 §3 (the three ways a callee reaches a caller
frame), R27.25 §1 (row *outer frames*, R-PDF-OUT) and R27.27 §2 priority 4 (the touch cases of the
generic transfer `DeadFormsOuter.of_outerKept`). Stated over the R1 definitions of
`Sim/Environment/DeadForms.lean` only.

* `Env.OuterFormsAt D Δ Γ k Ω`: the conclusion of `dead_forms_outer` for the subjects at frame
  depth `≥ k` (`k ≥ 1`); at `k = 1` it is `dead_forms_outer` (`Env.outerFormsAt_one_iff`).
* **`pinned_dead_forms` has no outer touch case**
  (`Env.OuterFormsAt.pinned`, `Env.PinnedDeadForms.of_outer`): outside the current frame its
  subjects (`α₀ ∈ hidden ∖ prot`) are `dead_forms_outer` subjects whose frozen escape is
  impossible (`frozen ⊆ live` is disjoint from `hidden`, and `frz ⊆ prot`). So only
  `dead_forms_outer` has to be carried across a callee step, and the caller part of
  `pinned_dead_forms` follows at the post-state.
* **The touch contract** `Env.OuterTouchForms`: every depth-`k` subject of the post-state that is
  not *kept* (`Env.OuterKept`: the same subject — loan, initial lifetime, promises, content — at a
  depth-`k` position of the pre-state, outside every folded value hiding its chain there) has its
  form or a frozen escape. With a weakening of the hidden extensions and a growing
  `frozen ∪ frz`, it carries `Env.OuterFormsAt` (`Env.OuterFormsAt.of_touch`): these are the
  facts the generic `of_outerKept` (w2, `Sim/Environment/E2Transfers.lean`) needs at the touched
  subjects.
* **(C1) wraps** and every other callee step that keeps the subjects: `Env.OuterTouchForms.of_kept`,
  `Env.OuterFormsAt.wrap`.
* **(C2) the callee Unfold rename** (a permutation of the lifetimes, `reveal_normalize`):
  `Env.OuterFormsAt.rename`, `.reveal`, `Env.DeadFormsOuter.rename`, `.reveal`; no touch case.
* **(C3) callee Ends**:
  - the context kill `Γ ↦ Γ.kill Α` (S2 at the outer frames: an initial lifetime losing its
    protection) is no touch case (`Env.OuterFormsAt.ctx`, `Env.OuterFormsAt.killSet`);
  - the runtime steps keep `Γ^Ω`, `frz` and the anchor chains (`Env.oe2_endStep_hctx`,
    `Env.oe2_endStep_frz`), so a subject kept at its position keeps its conclusion; a caller
    borrow made dead at its position by ReorgEnd-MutableBorrow-Keep has its form from the
    phase-level facts `Env.OuterEndPhase` (`Env.outerEndStep_madeDead`).
  - Round 13: the phase-level carry of this file (`Env.OuterFormsAt.endStep(s)/endPhase(At)`,
    `Env.FrameDeadForms.endPhase`, `Env.rPdfOut_of_endPhase`) and its residue R-PDF-OUT
    (`Env.outerEndStepTouch_TODO`) had no consumer and are removed: the caller's
    `dead_forms_outer` is now carried across a callee body by `Call.Env.KillCarry.outer`
    (`Call.Env.OuterFormsCarry`, `OuterFormsCarry.lean`), whose End-step case is the `endStep`
    case of the residue `Call.Env.OuterFormsCarry.touchOpen_TODO` (`OuterFormsTouch.lean`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The depth-`k` part of `dead_forms_outer` -/

/-- `dead_forms_outer` restricted to the subjects at frame depth `≥ k`. -/
def Env.OuterFormsAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (k : Nat) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    k ≤ Ω.frameDepth π_b.pos →
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨ α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω

/-- At depth `1`, the depth-`k` part is `dead_forms_outer`. -/
theorem Env.outerFormsAt_one_iff {Γ : LftCtx} {Ω : Env} :
    Env.OuterFormsAt D Δ Γ 1 Ω ↔ Env.DeadFormsOuter D Δ Γ Ω :=
  ⟨fun h π_b ℓ α₀ τ_p_0 τ_p w hr hex hout =>
      h π_b ℓ α₀ τ_p_0 τ_p w (Env.depth_of_outsideCurFrame hr hout) hr hex,
    fun h π_b ℓ α₀ τ_p_0 τ_p w hd hr hex =>
      h π_b ℓ α₀ τ_p_0 τ_p w hr hex (Env.outsideCurFrame_of_depth hd)⟩

/-- `dead_forms_outer` gives the depth-`k` part at every depth `k ≥ 1`. -/
theorem Env.DeadFormsOuter.outerFormsAt {Γ : LftCtx} {Ω : Env} {k : Nat} (hk : 1 ≤ k)
    (h : Env.DeadFormsOuter D Δ Γ Ω) : Env.OuterFormsAt D Δ Γ k Ω :=
  fun π_b ℓ α₀ τ_p_0 τ_p w hd hr hex =>
    h π_b ℓ α₀ τ_p_0 τ_p w hr hex (Env.outsideCurFrame_of_depth (hk.trans hd))

/-- The `outer` field of the depth-`k` carry is the depth-`k` part (`k ≥ 1`). -/
theorem Env.FrameDeadForms.outerFormsAt {Γ : LftCtx} {Ω : Env} {k : Nat} (hk : 1 ≤ k)
    (h : Env.FrameDeadForms D Δ Γ k Ω) : Env.OuterFormsAt D Δ Γ k Ω :=
  fun π_b ℓ α₀ τ_p_0 τ_p w hd hr hex =>
    h.outer π_b ℓ α₀ τ_p_0 τ_p w hd hr hex (Env.outsideCurFrame_of_depth (hk.trans hd))

/-! ### `pinned_dead_forms` has no outer touch case -/

/-- A lifetime of `frozen ∪ frz` is not hidden and unprotected, when the hidden lifetimes are not
    live (`hidden_wf`): `frozen ⊆ live`, and `frz ⊆ prot`. -/
theorem Env.oe2_not_hiddenUnprot_of_frozen {Γ : LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) {α₀ : Lifetime}
    (hz : α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω) : α₀ ∉ Ω.hidden.toFinset \ Env.prot Γ Ω := by
  intro hα
  obtain ⟨hh, hp⟩ := Finset.mem_sdiff.mp hα
  rcases Finset.mem_union.mp hz with hf | hf
  · exact hnl α₀ (List.mem_toFinset.mp hh) (Γ.frozenLive hf)
  · exact hp (Env.frz_subset_prot Γ Ω hf)

/-- **The outer part of `pinned_dead_forms` follows from `dead_forms_outer`.** A depth-`k` subject
    with `α₀ ∈ hidden ∖ prot` has its form: its frozen escape is impossible. -/
theorem Env.OuterFormsAt.pinned {Γ : LftCtx} {Ω : Env} {k : Nat}
    (h : Env.OuterFormsAt D Δ Γ k Ω) (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hd : k ≤ Ω.frameDepth π_b.pos) (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hex : ¬ Ω.InsideFoldedHidingChain π_b α₀) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p :=
  (h π_b ℓ α₀ τ_p_0 τ_p w hd hr hex).resolve_right
    fun hz => Env.oe2_not_hiddenUnprot_of_frozen hnl hz hα

/-- **`pinned_dead_forms` from `dead_forms_outer` and its current-frame part.** At a callee state,
    the caller part of `pinned_dead_forms` needs no carry of its own. -/
theorem Env.PinnedDeadForms.of_outer {Γ : LftCtx} {Ω : Env} (ho : Env.DeadFormsOuter D Δ Γ Ω)
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hcur : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      ¬ Ω.OutsideCurFrame π_b →
      EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → Ω.EntersPinnedContent π_b →
      α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) :
    Env.PinnedDeadForms D Δ Γ Ω := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hpc hα hex
  by_cases hout : Ω.OutsideCurFrame π_b
  · exact (Env.outerFormsAt_one_iff.mpr ho).pinned hnl (Env.depth_of_outsideCurFrame hr hout)
      hr hα hex
  · exact hcur π_b ℓ α₀ τ_p_0 τ_p w hout hr hpc hα hex

/-! ### The touch contract -/

/-- The depth-`k` subject `(ℓ, α₀, τ_p_0, τ_p, w)` of the post-state is **kept** from `Ω`: the same
    subject is at a depth-`k` position of `Ω`, outside every folded value hiding its chain. -/
def Env.OuterKept (k : Nat) (Ω : Env) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) : Prop :=
  ∃ π : Path, k ≤ Ω.frameDepth π.pos ∧ EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
    ¬ Ω.InsideFoldedHidingChain π α₀

/-- **The touch facts of a step `Ω → Ω'`** (in the context `Γ'` of the post-state): every
    depth-`k` subject of `Ω'` that is not kept from `Ω` has its form or a frozen escape. -/
def Env.OuterTouchForms (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ' : LftCtx) (k : Nat) (Ω Ω' : Env) :
    Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    k ≤ Ω'.frameDepth π'.pos →
    EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ Ω'.InsideFoldedHidingChain π' α₀ →
    ¬ Env.OuterKept k Ω ℓ α₀ τ_p_0 τ_p w →
    HasType D Δ (Env.hctx Γ' Ω') ∅ w τ_p ∨ α₀ ∈ Γ'.frozen ∪ Env.frz Γ' Ω'

/-- **The generic outer carry**: the kept subjects keep their conclusions along a weakening of the
    hidden extensions and a growing `frozen ∪ frz`; the touched ones are the touch facts. -/
theorem Env.OuterFormsAt.of_touch {Γ Γ' : LftCtx} {Ω Ω' : Env} {k : Nat}
    (h : Env.OuterFormsAt D Δ Γ k Ω) (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω'))
    (hfz : Γ.frozen ∪ Env.frz Γ Ω ⊆ Γ'.frozen ∪ Env.frz Γ' Ω')
    (ht : Env.OuterTouchForms D Δ Γ' k Ω Ω') : Env.OuterFormsAt D Δ Γ' k Ω' := by
  intro π' ℓ α₀ τ_p_0 τ_p w hd hr hex
  by_cases hk : Env.OuterKept k Ω ℓ α₀ τ_p_0 τ_p w
  · obtain ⟨π, hd₀, hr₀, hex₀⟩ := hk
    exact (h π ℓ α₀ τ_p_0 τ_p w hd₀ hr₀ hex₀).imp (HasType.mono hle) (fun hz => hfz hz)
  · exact ht π' ℓ α₀ τ_p_0 τ_p w hd hr hex hk

/-- A step keeping every depth-`k` subject has no touch fact. -/
theorem Env.OuterTouchForms.of_kept {Γ' : LftCtx} {Ω Ω' : Env} {k : Nat}
    (hback : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      k ≤ Ω'.frameDepth π'.pos → EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ Ω'.InsideFoldedHidingChain π' α₀ → Env.OuterKept k Ω ℓ α₀ τ_p_0 τ_p w) :
    Env.OuterTouchForms D Δ Γ' k Ω Ω' :=
  fun π' ℓ α₀ τ_p_0 τ_p w hd hr hex hnk => absurd (hback π' ℓ α₀ τ_p_0 τ_p w hd hr hex) hnk

/-- **A context change at a fixed state** (no touch case): the depth-`k` part follows a weakening
    of the hidden extension and a growing `frozen ∪ frz`. -/
theorem Env.OuterFormsAt.ctx {Γ Γ' : LftCtx} {Ω : Env} {k : Nat}
    (h : Env.OuterFormsAt D Δ Γ k Ω) (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω))
    (hfz : Γ.frozen ∪ Env.frz Γ Ω ⊆ Γ'.frozen ∪ Env.frz Γ' Ω) :
    Env.OuterFormsAt D Δ Γ' k Ω :=
  fun π_b ℓ α₀ τ_p_0 τ_p w hd hr hex =>
    (h π_b ℓ α₀ τ_p_0 τ_p w hd hr hex).imp (HasType.mono hle) (fun hz => hfz hz)

/-! ### (C1) Wraps -/

/-- **(C1) A callee wrap** (or any callee step keeping the folds and every depth-`k` subject). -/
theorem Env.OuterFormsAt.wrap {Γ : LftCtx} {Ω Ω' : Env} {k : Nat}
    (h : Env.OuterFormsAt D Δ Γ k Ω) (hf : Ω'.folds = Ω.folds)
    (hback : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      k ≤ Ω'.frameDepth π'.pos → EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ Ω'.InsideFoldedHidingChain π' α₀ → Env.OuterKept k Ω ℓ α₀ τ_p_0 τ_p w)
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.OuterFormsAt D Δ Γ k Ω' := by
  refine h.of_touch ?_ ?_ (Env.OuterTouchForms.of_kept hback)
  · rw [Env.hctx_eq_of_folds hf hU]
    exact BC.Ctx.Le.refl _
  · simp only [Env.frz, Env.reach_eq_of_folds_fdc hf]
    exact subset_rfl

/-! ### (C2) The callee Unfold rename -/

/-- **(C2) A rename** by a permutation of the lifetimes: the depth-`k` part is equivariant. -/
theorem Env.OuterFormsAt.rename (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env} {k : Nat}
    (h : Env.OuterFormsAt D Δ Γ k Ω) :
    Env.OuterFormsAt D Δ (Γ.substLifetimes σ) k (Ω.substLifetimes σ) := by
  intro π' ℓ α₀ τ_p_0 τ_p w hd hr hex
  obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
  obtain ⟨α₀', α', p0, p, w', rfl, rfl, hα', rfl, rfl, rfl⟩ :=
    Value.substLifetimes_eq_mutBorrow hv
  rw [Option.map_eq_none_iff] at hα'
  subst hα'
  rw [Env.frameDepth_substLifetimes] at hd
  exact Env.outerForm_rename σ (h π' ℓ α₀' p0 p w' hd hr₀ (fun hi => hex (hi.substLifetimes σ)))

/-- **(C2) A callee reveal**, as simulated (`reveal_normalize`): a permutation fixing the lifetimes
    of `Γ` keeps the context. -/
theorem Env.OuterFormsAt.reveal (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env} {k : Nat}
    (hfix : ∀ a ∈ Γ.lifetimes, σ a = a) (h : Env.OuterFormsAt D Δ Γ k Ω) :
    Env.OuterFormsAt D Δ Γ k (Ω.substLifetimes σ) := by
  have h' := h.rename σ
  rwa [BC.LftCtx.substLifetimes_eq_self σ hfix] at h'

/-- `dead_forms_outer` along a permutation of the lifetimes. -/
theorem Env.DeadFormsOuter.rename (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env}
    (h : Env.DeadFormsOuter D Δ Γ Ω) :
    Env.DeadFormsOuter D Δ (Γ.substLifetimes σ) (Ω.substLifetimes σ) :=
  Env.outerFormsAt_one_iff.mp ((Env.outerFormsAt_one_iff.mpr h).rename σ)

/-- `dead_forms_outer` along a callee reveal (a permutation fixing the lifetimes of `Γ`). -/
theorem Env.DeadFormsOuter.reveal (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env}
    (hfix : ∀ a ∈ Γ.lifetimes, σ a = a) (h : Env.DeadFormsOuter D Δ Γ Ω) :
    Env.DeadFormsOuter D Δ Γ (Ω.substLifetimes σ) :=
  Env.outerFormsAt_one_iff.mp ((Env.outerFormsAt_one_iff.mpr h).reveal σ hfix)

/-! ### (C3) Callee Ends: the context kill -/

/-- **(C3) The context kill of an End** (no touch case at the outer frames): the depth-`k` part
    moves to `Γ.kill Α`, at the same state. An outer subject whose initial lifetime loses its
    protection (S2) had its form or a frozen escape, and frozen lifetimes are not killed. -/
theorem Env.OuterFormsAt.killSet {Γ : LftCtx} {Ω : Env} {Α : Finset Lifetime} {k : Nat}
    (hhw : Env.HiddenWf Γ Ω) (hno : BC.NoOutliveFrozen Γ Α)
    (hup : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Α).live)
    (h : Env.OuterFormsAt D Δ Γ k Ω) :
    Env.OuterFormsAt D Δ (Γ.kill Α) k Ω :=
  h.ctx (Env.hctx_le_of_le hhw (BC.Ctx.Le.killSet_self Γ Α) fun c hc _ => hup c hc)
    (Env.frozen_frz_killSet_of_folds hno rfl)

/-! ### (C3) Callee Ends: the runtime steps -/

private theorem Env.depthAt_updateElems_oe2 (v : Value) :
    ∀ (es : List EnvElem) (i j : Nat), Env.depthAt (Env.updateElems es i v) j = Env.depthAt es j
  | [], _, _ => rfl
  | .frame :: es, i, j => by
      simp only [Env.updateElems, Env.depthAt, Env.depthAt_updateElems_oe2 v es i j]
  | .binding _ _ :: _, 0, 0 => rfl
  | .binding _ _ :: _, 0, _ + 1 => rfl
  | .binding _ _ :: _, _ + 1, 0 => rfl
  | .binding _ _ :: es, i + 1, j + 1 => by
      simp only [Env.updateElems, Env.depthAt, Env.depthAt_updateElems_oe2 v es i j]

/-- A write keeps the frame depths. -/
theorem EnvWrite.frameDepth_oe2 {Ω Ω' : Env} {π : Path} {v : Value} (hw : EnvWrite Ω π v Ω')
    (i : Nat) : Ω'.frameDepth i = Ω.frameDepth i := by
  cases hw with
  | base _ _ hΩ =>
      subst hΩ
      exact Env.depthAt_updateElems_oe2 _ _ _ _

/-- Enlarging cyclic sets keeps the frame depths. -/
theorem EnlargeCyclicSets.frameDepth_oe2 {Γ : LftCtx} {Ω Ω' : Env} (h : EnlargeCyclicSets Γ Ω Ω')
    (i : Nat) : Ω'.frameDepth i = Ω.frameDepth i := by
  induction h with
  | refl => rfl
  | tail _ hlast ih =>
      cases hlast with
      | mutable _ _ _ _ hw₀ hw₁ =>
          rw [hw₁.frameDepth_oe2, hw₀.frameDepth_oe2, ih]
      | reserved _ _ _ _ hw₀ hw₁ =>
          rw [hw₁.frameDepth_oe2, hw₀.frameDepth_oe2, ih]

/-- **A runtime step of `Reorg-EndLifetimes` keeps the frame depths.** -/
theorem DirectReorgEnd.frameDepth_oe2 {Ξ : LftCtx} {Ω Ω' : Env}
    (hs : DirectReorgEnd D Δ Ξ Ω Ω') (i : Nat) : Ω'.frameDepth i = Ω.frameDepth i := by
  cases hs with
  | deadMutBorrow _ hw => exact hw.frameDepth_oe2 i
  | pinnedMutBorrowReset _ _ hw => exact hw.frameDepth_oe2 i
  | deadShrBorrow _ hw => exact hw.frameDepth_oe2 i
  | shrBorrowKeep _ _ _ hw => exact hw.frameDepth_oe2 i
  | shrBorrowKill _ _ hw => exact hw.frameDepth_oe2 i
  | shrLoan _ _ hw => exact hw.frameDepth_oe2 i
  | mutBorrowKeep _ _ _ hw => exact hw.frameDepth_oe2 i
  | mutBorrowKill _ _ _ _ _ hw₀ _ _ _ hw₁ =>
      rw [hw₁.frameDepth_oe2, hw₀.frameDepth_oe2]
  | virtualMutLoan _ _ _ _ _ _ hw => exact hw.frameDepth_oe2 i
  | fakeMutLoan _ _ hw => exact hw.frameDepth_oe2 i
  | cyclicMutBorrowKeep _ hw => exact hw.frameDepth_oe2 i
  | cyclicMutLoan _ _ hw => exact hw.frameDepth_oe2 i
  | mutBorrowCyclic _ _ _ _ _ hw => exact hw.frameDepth_oe2 i
  | pinnedMutBorrowKill _ _ _ _ _ hw₀ _ _ _ hw₁ =>
      rw [hw₁.frameDepth_oe2, hw₀.frameDepth_oe2]
  | pinnedMutBorrowCyclic _ _ _ _ _ hw => exact hw.frameDepth_oe2 i
  | cyclicMutBorrow _ _ _ hw₀ _ _ _ hw₁ =>
      rw [hw₁.frameDepth_oe2, hw₀.frameDepth_oe2]
  | resBorrowKeep _ _ _ hw => exact hw.frameDepth_oe2 i
  | resBorrowActivate _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw₀ hw₁ =>
      rw [hw₁.frameDepth_oe2, hw₀.frameDepth_oe2]
  | resBorrowCyclic _ _ _ _ _ _ _ _ _ _ _ hw => exact hw.frameDepth_oe2 i
  | cyclicResBorrow _ _ _ _ _ _ hw₀ hw₁ =>
      rw [hw₁.frameDepth_oe2, hw₀.frameDepth_oe2]
  | cyclicResBorrowMutReturn _ _ _ _ _ _ _ _ _ _ hw => exact hw.frameDepth_oe2 i
  | cyclicResBorrowKeep _ _ _ hw => exact hw.frameDepth_oe2 i
  | activatedResBorrow _ _ _ hw => exact hw.frameDepth_oe2 i
  | resLoanKeep _ _ _ hw => exact hw.frameDepth_oe2 i
  | activatedResLoan _ _ _ hw => exact hw.frameDepth_oe2 i
  | enlargeCyclicSets h => exact h.frameDepth_oe2 i

/-- A runtime step of `Reorg-EndLifetimes` keeps `Γ^Ω` (`Env.HiddenEndStep.hctx_eq`). -/
theorem Env.oe2_endStep_hctx {Ξ Γ : LftCtx} {Ω Ω' : Env} (hs : DirectReorgEnd D Δ Ξ Ω Ω') :
    Env.hctx Γ Ω' = Env.hctx Γ Ω :=
  (DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl) hs).hctx_eq

/-- `frz` only reads the frozen lifetimes and the anchor pairs, up to permutation. -/
theorem Env.oe2_frz_congr {Γ : LftCtx} {Ω Ω' : Env} (ha : ∀ p, p ∈ Ω.anchors ↔ p ∈ Ω'.anchors) :
    Env.frz Γ Ω = Env.frz Γ Ω' :=
  Finset.Subset.antisymm (Env.reach_mono_of_anchors subset_rfl fun p h => (ha p).mp h)
    (Env.reach_mono_of_anchors subset_rfl fun p h => (ha p).mpr h)

/-- A runtime step of `Reorg-EndLifetimes` keeps `frz`. -/
theorem Env.oe2_endStep_frz {Ξ Γ : LftCtx} {Ω Ω' : Env} (hs : DirectReorgEnd D Δ Ξ Ω Ω') :
    Env.frz Γ Ω' = Env.frz Γ Ω :=
  Env.oe2_frz_congr fun p =>
    ((DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl) hs).anchorsPerm.mem_iff (a := p))

/-- A runtime step of `Reorg-EndLifetimes` keeps the hidden lifetimes, as a set. -/
theorem Env.oe2_endStep_hidden {Ξ : LftCtx} {Ω Ω' : Env} (hs : DirectReorgEnd D Δ Ξ Ω Ω')
    (a : Lifetime) : a ∈ Ω'.hidden ↔ a ∈ Ω.hidden :=
  hs.hidden_perm.mem_iff

/-- `Reorg-EndLifetimes` keeps the hidden lifetimes, as a set. -/
theorem ReorgEnd.hidden_iff_oe2 {Ξ : LftCtx} {Ω Ω' : Env} (hend : ReorgEnd D Δ Ξ Ω Ω')
    (a : Lifetime) : a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := by
  induction hend with
  | refl => exact Iff.rfl
  | tail _ hlast ih => exact (Env.oe2_endStep_hidden hlast a).trans ih

/-- `Reorg-EndLifetimes` keeps `frz`. -/
theorem ReorgEnd.frz_eq_oe2 {Ξ Γ : LftCtx} {Ω Ω' : Env} (hend : ReorgEnd D Δ Ξ Ω Ω') :
    Env.frz Γ Ω' = Env.frz Γ Ω := by
  induction hend with
  | refl => rfl
  | tail _ hlast ih => exact (Env.oe2_endStep_frz hlast).trans ih

/-- The phase-level facts of a callee `Reorg-EndLifetimes` phase `(Γ, Ω₀) → (Γ.kill Α, Ω_fin)`
    reached by the simulation, as available at the uses of the removed `Env.rPdfOut_TODO`:
    well-formedness at both ends, `hidden_wf`, `NoOutliveFrozen`, `outer_frozen`,
    `pinned_dead_forms` and the depth-`k` carry at the entry; since round 10 (R27.29 §4, the
    restatement of R-PDF-OUT) also, at every state `Ω` of the runtime phase:
    * `wfRun`: well-formedness in the run context (`Env.KillCarry.reorgEndStep`'s `hwf`);
    * `killStepsV`: the outer-view kill-steps of the borrows whose view ends in the phase
      (`Call.Env.CallerKillStepsV` with `a` dead in the phase context `(Γ.kill Α)^Ω₀`, in the
      phase's entry context; round 12: it was `a ∈ Α`, which misses a view `a ≤ α ∈ Α` that dies
      with `Α`). Source at the uses: the call-entry stored form carried by
      `Call.Env.KillCarry.stepsV`, which tracks a pair only if `α₀` is not hidden
      (`Env.SimInvariant.callerKillStepsV`); a view killed in the callee is not frozen there. The
      discharge for a borrow with a **hidden** `α₀` is open (no current consumer supplies this
      field);
    * `outerFrozenRun` (round 12): `outer_frozen` of the entry, stored in `Γ^Ω₀`, at every state
      of the run. Source at the uses: `outerFrozen₀.stored`, kept by each step
      (`DirectReorgEnd.outerFramesFrozen_of_live`, with `Ω₀.OuterCycleFree` from `sim_inv`'s closed
      cycles; the frozen lifetimes of `Γ^Ω₀` are live in the phase context). -/
structure Env.OuterEndPhase (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : Finset Lifetime)
    (k : Nat) (Ω₀ Ω_fin : Env) : Prop where
  wf₀ : Env.WellFormed D Δ Γ Ω₀
  hiddenWf₀ : Env.HiddenWf Γ Ω₀
  noOutlive : BC.NoOutliveFrozen Γ Α
  outerFrozen₀ : Env.OuterFrozen Γ Ω₀
  pinned₀ : Env.PinnedDeadForms D Δ Γ Ω₀
  carry₀ : Env.FrameDeadForms D Δ Γ k Ω₀
  wfFin : Env.WellFormed D Δ (Γ.kill Α) Ω_fin
  wfRun : ∀ Ω, ReorgEnd D Δ (Env.hctx (Γ.kill Α) Ω₀) Ω₀ Ω →
    Env.WellFormed D Δ (Env.hctx (Γ.kill Α) Ω₀) Ω true
  killStepsV : ∀ Ω, ReorgEnd D Δ (Env.hctx (Γ.kill Α) Ω₀) Ω₀ Ω →
    Call.Env.CallerKillStepsV D Δ (fun _ a => BC.LftDead (Env.hctx (Γ.kill Α) Ω₀) (some a))
      (Env.hctx Γ Ω₀) Ω
  outerFrozenRun : ∀ Ω, ReorgEnd D Δ (Env.hctx (Γ.kill Α) Ω₀) Ω₀ Ω →
    Env.OuterFramesFrozen (Env.hctx Γ Ω₀) Ω
  upLive : ∀ c ∈ Ω₀.upConstraints, c.longer ∈ (Γ.kill Α).live

/-- **R-PDF-OUT slice (ii), closed: a caller borrow made dead at its position** (ReorgEnd-
    MutableBorrow-Keep, or any step whose source reads the subject at the same position with a
    current lifetime `a` dead in the phase context). It is not at a visible path of a named
    binding: there `a` would be frozen in `Γ^Ω₀` (`outerFrozenRun`), hence live in the phase
    context. So it has the outer-view kill-step at `a` (`killStepsV`), which is its form in the
    phase context, where `a` is dead (`BC.LftCtx.kill_eq_of_dead`), and the step keeps `Θ^Ω`. The
    form is stated in any **fixed outer context** `Θ` weaker than the phase context at the entry
    (`hle`; the phase context itself, or a caller's context, round 12 part 3). -/
theorem Env.outerEndStep_madeDead {Γ Θ : LftCtx} {Α : Finset Lifetime} {Ω₀ Ω Ω' Ω_fin : Env}
    {k : Nat} (hk : 1 ≤ k) (hP : Env.OuterEndPhase D Δ Γ Α k Ω₀ Ω_fin)
    (hle : BC.Ctx.Le (Env.hctx (Γ.kill Α) Ω₀) (Env.hctx Θ Ω₀))
    (hbefore : ReorgEnd D Δ (Env.hctx (Γ.kill Α) Ω₀) Ω₀ Ω)
    (hs : DirectReorgEnd D Δ (Env.hctx (Γ.kill Α) Ω₀) Ω Ω')
    {π' : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hd : k ≤ Ω'.frameDepth π'.pos) (hr : EnvRead Ω π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (ha : BC.LftDead (Env.hctx (Γ.kill Α) Ω₀) (some a)) :
    HasType D Δ (Env.hctx Θ Ω') ∅ w τ_p := by
  have hd₀ : 1 ≤ Ω.frameDepth π'.pos := by
    rw [← hs.frameDepth_oe2]
    exact hk.trans hd
  have hout : Ω.OutsideCurFrame π' := Env.outsideCurFrame_of_depth hd₀
  have hnv : ¬ Ω.VisiblePath π' := by
    rintro ⟨x, root, hget, hvis⟩
    obtain ⟨b, v, hb, hrv⟩ := EnvRead.iff_bindings.mp hr
    change Ω.bindings[π'.pos]? = _ at hget
    rw [hb] at hget
    cases hget
    have hm : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings :=
      Env.mem_outFrames_of_ge hout hb
    have haR : a ∈ root.toBC.lifetimes := Read.toBC_lifetimes_subset hrv hvis
      (by simp [Value.toBC, BC.Ty.lifetimes])
    have hz := hP.outerFrozenRun Ω hbefore x root hm (Finset.mem_union_left _ haR)
    rw [Env.hctx_frozen] at hz
    have hlive : a ∈ (Env.hctx (Γ.kill Α) Ω₀).live := by
      rcases Finset.mem_union.mp hz with hf | hf
      · exact (Env.hctx_live_mem_iff _ _ a).2 (Or.inl (hP.noOutlive.frozen_live hf))
      · exact (Env.hctx_live_mem_iff _ _ a).2
          (Or.inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω₀ hf)))
    cases ha with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn hlive
  have hkv := hP.killStepsV Ω hbefore π' ℓ α₀ a τ_p_0 τ_p w hr hnv hout ha
  have hle₀ : BC.Ctx.Le (Env.hctx Γ Ω₀) (Env.hctx (Γ.kill Α) Ω₀) :=
    Env.hctx_le_of_le hP.hiddenWf₀ (BC.Ctx.Le.killSet_self Γ Α) fun c hc _ => hP.upLive c hc
  have h := HasType.mono (hle₀.kill (some a)) hkv
  rw [BC.LftCtx.kill_eq_of_dead ha] at h
  rw [ReorgEnd.hctx_eq (hbefore.tail hs)]
  exact HasType.mono hle h

/-! ### The two `Θ` claims for a caller's context (round 13)

`reports/bc3-hcs-design-v17.md` R27.31 (c): for `Θ` the caller's context at depth `k + 1`, the
premise `hle` of the (round-12, since removed) fixed-context End lemma
`Env.OuterFormsAt.endPhaseAt` at a callee End `(Γ, Ω₀) → (Γ.kill Α, ·)` splits into
(i) its dead half, every lifetime not live in the killed callee context is dead in `Θ^Ω₀`, and
(ii) its constraint half, every constraint of the killed callee context derives in `Θ^Ω₀`.
(i) holds (`Env.thetaClaimDead_oe2`): the caller's live lifetimes are frozen in the callee
(`freeze`, and frozen sets only grow along nested calls) and survive its Ends (`NoOutliveFrozen`).
(ii) is **false** (`Env.thetaClaimConstraint_fails_oe2`,
`Env.thetaClaimConstraint_counterexample_oe2`):
a callee may bind a caller-live lifetime `a` below a callee-born `b` (Reorg-FreshLifetime `b`, then
Reorg-AddConstraint `⟨a, b⟩`, both live); `b` cannot end while `a` is frozen (`NoOutliveFrozen`),
so the constraint survives every callee End, and it does not derive in the caller's context,
where `b` is dead and `a` live (`BC.LftDead.leDead`). `Env.hctx_le_fixed_oe2` gives `hle` from (i)
and the constraint half as a premise. -/

/-- **Claim (i)**: if `Θ`'s live lifetimes are frozen in the callee context `Γ` and the End does
    not outlive a frozen lifetime, a lifetime not live in the killed callee context
    `(Γ.kill Α)^Ω₀` is dead in `Θ^Ω₀`. -/
theorem Env.thetaClaimDead_oe2 {Γ Θ : LftCtx} {Α : Finset Lifetime} {Ω₀ : Env}
    (hΘ : Θ.live ⊆ Γ.frozen) (hno : BC.NoOutliveFrozen Γ Α) :
    ∀ x, ¬ BC.LftLive (Env.hctx (Γ.kill Α) Ω₀) x → BC.LftDead (Env.hctx Θ Ω₀) (some x) := by
  intro x hx
  refine .dead rfl fun hl => hx ?_
  rcases (Env.hctx_live_mem_iff Θ Ω₀ x).1 hl with h | h
  · exact (Env.hctx_live_mem_iff _ Ω₀ x).2 (.inl (hno.frozen_live (hΘ h)))
  · exact (Env.hctx_live_mem_iff _ Ω₀ x).2 (.inr h)

/-- `hle` of the (removed) fixed-context End lemmas for a caller's context `Θ`, from claim (i) and
    the constraint half (claim (ii), which is not true in general:
    `Env.thetaClaimConstraint_fails_oe2`). -/
theorem Env.hctx_le_fixed_oe2 {Γ Θ : LftCtx} {Α : Finset Lifetime} {Ω₀ : Env}
    (hΘ : Θ.live ⊆ Γ.frozen) (hno : BC.NoOutliveFrozen Γ Α)
    (hcon : ∀ c ∈ (Env.hctx (Γ.kill Α) Ω₀).constraints,
      BC.LftLe (Env.hctx Θ Ω₀) (some c.shorter) (some c.longer)) :
    BC.Ctx.Le (Env.hctx (Γ.kill Α) Ω₀) (Env.hctx Θ Ω₀) :=
  ⟨hcon, Env.thetaClaimDead_oe2 hΘ hno⟩

/-- **Claim (ii) fails**: a constraint `a ≤ b` of the killed callee context with `a` live and `b`
    dead in `Θ^Ω₀` refutes `hle`. -/
theorem Env.thetaClaimConstraint_fails_oe2 {Γ Θ : LftCtx} {Α : Finset Lifetime} {Ω₀ : Env}
    {a b : Lifetime} (hc : (⟨a, b⟩ : BC.LftConstraint) ∈ (Γ.kill Α).constraints)
    (ha : a ∈ Θ.live) (hb : b ∉ Θ.live) (hbh : b ∉ Ω₀.hidden) :
    ¬ BC.Ctx.Le (Env.hctx (Γ.kill Α) Ω₀) (Env.hctx Θ Ω₀) := by
  intro hle
  have hle' := hle.1 ⟨a, b⟩ (Env.mem_hctx_constraints.mpr (.inl hc))
  have hbd : BC.LftDead (Env.hctx Θ Ω₀) (some b) := .dead rfl fun hl => by
    rcases (Env.hctx_live_mem_iff Θ Ω₀ b).1 hl with h | h
    · exact hb h
    · exact hbh h
  cases BC.LftDead.leDead hbd hle' with
  | emptyDead hα_eq => cases hα_eq
  | dead hα_eq hn => cases hα_eq; exact hn ((Env.hctx_live_mem_iff Θ Ω₀ a).2 (.inl ha))

/-- **An instance of the failure**: the context `freeze(Θ)` extended as Reorg-FreshLifetime `b` and
    Reorg-AddConstraint `⟨a, b⟩` produce it (for a caller-live `a`) satisfies the premises of claim
    (i) at the End of no lifetime, but not `hle`. Argued, not proved here: the two reorganizations
    apply in a callee body (`b ∉ Θ.live` is fresh for `freeze(Θ)`, both endpoints are live), and the
    constraint survives every End the callee may perform (killing `b` would kill `a`, which
    `NoOutliveFrozen` forbids), so `hle` fails at every later callee End. -/
theorem Env.thetaClaimConstraint_counterexample_oe2 (Θ : LftCtx) (Ω₀ : Env) {a b : Lifetime}
    (ha : a ∈ Θ.live) (hb : b ∉ Θ.live) (hbh : b ∉ Ω₀.hidden) :
    ∃ Γ : LftCtx, Γ = (Θ.freeze.addLive b).addConstraint ⟨a, b⟩
        (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self b _) ∧
      Θ.live ⊆ Γ.frozen ∧ BC.NoOutliveFrozen Γ ∅ ∧
      ¬ BC.Ctx.Le (Env.hctx (Γ.kill ∅) Ω₀) (Env.hctx Θ Ω₀) := by
  refine ⟨_, rfl, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · exact Finset.mem_union_left _ hx
  · simp only [BC.LftLive, BC.LftCtx.kill, Finset.notMem_empty, false_and, exists_false,
      not_false_eq_true, Finset.filter_true]
    exact (_ : BC.LftCtx).frozenLive hx
  · refine Env.thetaClaimConstraint_fails_oe2 ?_ ha hb hbh
    simp [BC.LftCtx.kill, BC.LftCtx.addConstraint]

end BorrowCheck.LLBCA

end
