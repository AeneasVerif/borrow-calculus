module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryLevels
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameDeadFormsR0
public import BorrowCheck.LLBCA.Proofs.ProtWP2
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# The caller-frame carry of the outer E2 conjuncts (`FrameDeadForms k`)

Proof-only. `reports/bc3-hcs-design-v17.md` R27.22 §3 (the three ways a callee reaches a caller
frame), R27.25 §1 (row *outer frames*: R-PDF-OUT) and R27.26 §4 (R2a, w1). Stated over the R1
definitions of `Sim/Environment/DeadForms.lean` (`Env.DeadFormsOuter`, `Env.PinnedDeadForms`,
`Env.UnfitFrozen`, `Env.BadHeaderClass`, `Env.EntersPinnedContent`).

* `Env.FrameDeadForms D Δ Γ k Ω`: the parts of `dead_forms_outer`, `pinned_dead_forms` and
  `unfit_frozen` whose subject lies in a frame of depth `≥ k` (`Env.frameDepth`, `0` the current
  frame). At `k = 0` it is the three conjuncts (`Env.FrameDeadForms.zero_iff`); at `k = 1` it is
  their caller-frame parts, which a callee step must carry (`Env.FrameDeadForms.combine` puts them
  back together with the callee's own current-frame parts).
* `Env.FrameDeadForms.carry`: the generic carry. Every depth-`k` subject of the post-state is either
  *carried* (`Env.FdfCarried`: a subject of the pre-state with the same loan, initial lifetime,
  promise and content, whose premises map back), or covered by the residue `Env.RPdfOut`. Contexts
  only need to weaken (`BC.Ctx.Le` of the hidden extensions) and `frozen ∪ frz` to grow.
* The three callee steps of R27.22 §3:
  - **(C1) wraps** (`Env.FrameDeadForms.wrap`): folds kept, every subject carried;
  - **(C2) renames** (`Env.FrameDeadForms.substLifetimes`, `.reveal`): proved outright for every
    permutation, from the equivariance lemmas of `FrameDeadFormsR0.lean`;
  - **(C3) callee Ends** (`OuterE2Steps.lean`, through `Env.OuterFormsAt`; the protection loss of
    an initial lifetime is proved there): the subjects a runtime step does not keep (a give-back
    landing in a caller frame, PMB-Kill included, a caller borrow made dead, a write into a caller
    dead borrow's content) are **R-PDF-OUT** (`Env.RPdfOut`). Round 13: the caller's
    `dead_forms_outer` is carried across a callee body by `Call.Env.KillCarry.outer`
    (`OuterFormsCarry.lean`); R-PDF-OUT is the `endStep` case of its residue
    `Call.Env.OuterFormsCarry.touchOpen_TODO` (`OuterFormsTouch.lean`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Frame depth and the current frame -/

private theorem Env.depthAt_outside_fdc : ∀ (es : List EnvElem) (i : Nat),
    1 ≤ Env.depthAt es i → (Env.mk es ∅).curFrame.bindings.length ≤ i
  | [], _, h => by simp [Env.depthAt] at h
  | .frame :: _, _, _ => by simp [Env.curFrame, Env.bindings]
  | .binding _ _ :: _, 0, h => by simp [Env.depthAt] at h
  | .binding _ _ :: es, i + 1, h => by
      have ih := Env.depthAt_outside_fdc es i (by simpa [Env.depthAt] using h)
      simpa [Env.curFrame, Env.bindings] using ih

private theorem Env.depthAt_of_outside_fdc : ∀ (es : List EnvElem) (i : Nat),
    i < (Env.mk es ∅).bindings.length → (Env.mk es ∅).curFrame.bindings.length ≤ i →
      1 ≤ Env.depthAt es i
  | [], _, h, _ => by simp [Env.bindings] at h
  | .frame :: _, _, _, _ => by simp [Env.depthAt]
  | .binding _ _ :: _, 0, _, h => by simp [Env.curFrame, Env.bindings] at h
  | .binding _ _ :: es, i + 1, h₁, h₂ => by
      simp only [Env.depthAt]
      exact Env.depthAt_of_outside_fdc es i (by simpa [Env.bindings] using h₁)
        (by simpa [Env.curFrame, Env.bindings] using h₂)

/-- A position of a frame of depth `≥ 1` lies outside the current frame. -/
theorem Env.outsideCurFrame_of_depth {Ω : Env} {π : Path} (h : 1 ≤ Ω.frameDepth π.pos) :
    Ω.OutsideCurFrame π := by
  obtain ⟨es, _⟩ := Ω
  exact Env.depthAt_outside_fdc es π.pos h

/-- A read position outside the current frame lies in a frame of depth `≥ 1`. -/
theorem Env.depth_of_outsideCurFrame {Ω : Env} {π : Path} {v : Value} (hr : EnvRead Ω π v)
    (h : Ω.OutsideCurFrame π) : 1 ≤ Ω.frameDepth π.pos := by
  obtain ⟨es, U⟩ := Ω
  have hlt : π.pos < (Env.mk es U).bindings.length := by
    cases hr with
    | base hlook _ =>
        by_contra hge
        simp [Env.lookup, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hlook
  exact Env.depthAt_of_outside_fdc es π.pos hlt h

/-! ### The depth-`k` parts of the outer conjuncts -/

/-- `FrameDeadForms D Δ Γ k Ω` (R27.22 §3, R27.26 R2a): `dead_forms_outer`, `pinned_dead_forms` and
    `unfit_frozen` restricted to the subjects lying in a frame of depth `≥ k`. -/
structure Env.FrameDeadForms (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (k : Nat) (Ω : Env) :
    Prop where
  outer : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    k ≤ Ω.frameDepth π_b.pos →
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ → Ω.OutsideCurFrame π_b →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨ α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω
  pinned : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    k ≤ Ω.frameDepth π_b.pos →
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → Ω.EntersPinnedContent π_b →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p
  unfit : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    k ≤ Ω.frameDepth π_b.pos →
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    (∃ x u, Ω.bindings[π_b.pos]? = some (BC.Binder.named x, u)) →
    Env.BadHeaderClass Γ Ω π_b α₀

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The three conjuncts give their parts at every depth. -/
theorem Env.FrameDeadForms.of_conjuncts {Γ : LftCtx} {Ω : Env}
    (ho : Env.DeadFormsOuter D Δ Γ Ω) (hp : Env.PinnedDeadForms D Δ Γ Ω)
    (hu : Env.UnfitFrozen D Δ Γ Ω) (k : Nat) : Env.FrameDeadForms D Δ Γ k Ω where
  outer π_b ℓ α₀ τ_p_0 τ_p w _ hr hex hout := ho π_b ℓ α₀ τ_p_0 τ_p w hr hex hout
  pinned π_b ℓ α₀ τ_p_0 τ_p w _ hr hpc hα hex := hp π_b ℓ α₀ τ_p_0 τ_p w hr hpc hα hex
  unfit π_b ℓ α₀ τ_p_0 τ_p w _ hr hnf hex hn := hu π_b ℓ α₀ τ_p_0 τ_p w hr hnf hex hn

/-- The parts at a depth give the parts at every greater depth. -/
theorem Env.FrameDeadForms.mono_depth {Γ : LftCtx} {Ω : Env} {k k' : Nat} (hkk : k ≤ k')
    (h : Env.FrameDeadForms D Δ Γ k Ω) : Env.FrameDeadForms D Δ Γ k' Ω where
  outer π_b ℓ α₀ τ_p_0 τ_p w hd := h.outer π_b ℓ α₀ τ_p_0 τ_p w (hkk.trans hd)
  pinned π_b ℓ α₀ τ_p_0 τ_p w hd := h.pinned π_b ℓ α₀ τ_p_0 τ_p w (hkk.trans hd)
  unfit π_b ℓ α₀ τ_p_0 τ_p w hd := h.unfit π_b ℓ α₀ τ_p_0 τ_p w (hkk.trans hd)

/-- At depth `0`, the parts are the three conjuncts. -/
theorem Env.FrameDeadForms.zero_iff {Γ : LftCtx} {Ω : Env} :
    Env.FrameDeadForms D Δ Γ 0 Ω ↔
      Env.DeadFormsOuter D Δ Γ Ω ∧ Env.PinnedDeadForms D Δ Γ Ω ∧ Env.UnfitFrozen D Δ Γ Ω := by
  constructor
  · intro h
    exact ⟨fun π_b ℓ α₀ τ_p_0 τ_p w => h.outer π_b ℓ α₀ τ_p_0 τ_p w (Nat.zero_le _),
      fun π_b ℓ α₀ τ_p_0 τ_p w => h.pinned π_b ℓ α₀ τ_p_0 τ_p w (Nat.zero_le _),
      fun π_b ℓ α₀ τ_p_0 τ_p w => h.unfit π_b ℓ α₀ τ_p_0 τ_p w (Nat.zero_le _)⟩
  · intro ⟨ho, hp, hu⟩
    exact Env.FrameDeadForms.of_conjuncts ho hp hu 0

/-- **Recombination at a callee state.** The caller-frame parts (depth `≥ 1`) and the callee's own
    current-frame parts of `pinned_dead_forms` and `unfit_frozen` give the three conjuncts
    (`dead_forms_outer` has no current-frame part). -/
theorem Env.FrameDeadForms.combine {Γ : LftCtx} {Ω : Env} (h : Env.FrameDeadForms D Δ Γ 1 Ω)
    (hpin : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      ¬ Ω.OutsideCurFrame π_b →
      EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → Ω.EntersPinnedContent π_b →
      α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    (hunf : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      ¬ Ω.OutsideCurFrame π_b →
      EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
      (∃ x u, Ω.bindings[π_b.pos]? = some (BC.Binder.named x, u)) →
      Env.BadHeaderClass Γ Ω π_b α₀) :
    Env.DeadFormsOuter D Δ Γ Ω ∧ Env.PinnedDeadForms D Δ Γ Ω ∧ Env.UnfitFrozen D Δ Γ Ω := by
  refine ⟨?_, ?_, ?_⟩
  · intro π_b ℓ α₀ τ_p_0 τ_p w hr hex hout
    exact h.outer π_b ℓ α₀ τ_p_0 τ_p w (Env.depth_of_outsideCurFrame hr hout) hr hex hout
  · intro π_b ℓ α₀ τ_p_0 τ_p w hr hpc hα hex
    by_cases hout : Ω.OutsideCurFrame π_b
    · exact h.pinned π_b ℓ α₀ τ_p_0 τ_p w (Env.depth_of_outsideCurFrame hr hout) hr hpc hα hex
    · exact hpin π_b ℓ α₀ τ_p_0 τ_p w hout hr hpc hα hex
  · intro π_b ℓ α₀ τ_p_0 τ_p w hr hnf hex hn
    by_cases hout : Ω.OutsideCurFrame π_b
    · exact h.unfit π_b ℓ α₀ τ_p_0 τ_p w (Env.depth_of_outsideCurFrame hr hout) hr hnf hex hn
    · exact hunf π_b ℓ α₀ τ_p_0 τ_p w hout hr hnf hex hn

/-! ### The generic carry -/

/-- The depth-`k` subject `π'` of `Ω'` (loan `ℓ`, initial lifetime `α₀`, promises `τ_p_0`/`τ_p`,
    content `w`) is **carried** from `Ω`: it is a depth-`k` subject of `Ω` at some `π`, with the
    same data, and its premises map back (a folded value hiding its chain stays, a pinned or
    cyclic container was already there, a named binding was named, a hidden unprotected `α₀` was
    hidden and unprotected). -/
def Env.FdfCarried (Γ Γ' : LftCtx) (k : Nat) (Ω Ω' : Env) (π' : Path) (ℓ : LoanId)
    (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ π : Path, k ≤ Ω.frameDepth π.pos ∧ EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
    (Ω.InsideFoldedHidingChain π α₀ → Ω'.InsideFoldedHidingChain π' α₀) ∧
    (Ω'.EntersPinnedContent π' → Ω.EntersPinnedContent π) ∧
    ((∃ x u, Ω'.bindings[π'.pos]? = some (BC.Binder.named x, u)) →
      ∃ x u, Ω.bindings[π.pos]? = some (BC.Binder.named x, u)) ∧
    (α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ' Ω' → α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)

/-- **R-PDF-OUT** (R27.25 §1, row *outer frames*; merges R-OUT-PMB-C3), as a property of a step
    `(Γ, Ω) → (Γ', Ω')`: every depth-`k` dead plain mutable borrow of `Ω'` that is not carried
    from `Ω` (`Env.FdfCarried`) and is not inside a folded value hiding its chain has its
    give-back typing, or a frozen or frozen-reached initial lifetime that is not a
    `pinned_dead_forms` subject. These are the subjects created in a caller frame by a callee
    step: a give-back landing (PMB-Kill, CMB-End, MB-Kill), a borrow made dead (Keep), an initial
    lifetime that loses its protection. -/
def Env.RPdfOut (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : LftCtx) (k : Nat) (Ω Ω' : Env) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    k ≤ Ω'.frameDepth π'.pos →
    EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ Env.FdfCarried Γ Γ' k Ω Ω' π' ℓ α₀ τ_p_0 τ_p w →
    ¬ Ω'.InsideFoldedHidingChain π' α₀ →
    HasType D Δ (Env.hctx Γ' Ω') ∅ w τ_p ∨
      (α₀ ∈ Γ'.frozen ∪ Env.frz Γ' Ω' ∧
        ¬ (Ω'.EntersPinnedContent π' ∧ α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ' Ω'))

/-- **The generic carry** (depth `k ≥ 1`): the carried subjects keep their conclusions along a
    weakening of the hidden extensions and a growing `frozen ∪ frz`; the other ones are the
    residue `Env.RPdfOut`. -/
theorem Env.FrameDeadForms.carry {Γ Γ' : LftCtx} {Ω Ω' : Env} {k : Nat} (hk : 1 ≤ k)
    (h : Env.FrameDeadForms D Δ Γ k Ω)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω'))
    (hfz : Γ.frozen ∪ Env.frz Γ Ω ⊆ Γ'.frozen ∪ Env.frz Γ' Ω')
    (hres : Env.RPdfOut D Δ Γ Γ' k Ω Ω') : Env.FrameDeadForms D Δ Γ' k Ω' where
  outer π' ℓ α₀ τ_p_0 τ_p w hd hr hex _ := by
    by_cases hc : Env.FdfCarried Γ Γ' k Ω Ω' π' ℓ α₀ τ_p_0 τ_p w
    · obtain ⟨π, hd₀, hr₀, hifhc, -, -, -⟩ := hc
      rcases h.outer π ℓ α₀ τ_p_0 τ_p w hd₀ hr₀ (fun hi => hex (hifhc hi))
          (Env.outsideCurFrame_of_depth (hk.trans hd₀)) with hf | hz
      · exact .inl (HasType.mono hle hf)
      · exact .inr (hfz hz)
    · rcases hres π' ℓ α₀ τ_p_0 τ_p w hd hr hc hex with hf | ⟨hz, -⟩
      · exact .inl hf
      · exact .inr hz
  pinned π' ℓ α₀ τ_p_0 τ_p w hd hr hpc hα hex := by
    by_cases hc : Env.FdfCarried Γ Γ' k Ω Ω' π' ℓ α₀ τ_p_0 τ_p w
    · obtain ⟨π, hd₀, hr₀, hifhc, hpc₀, -, hα₀⟩ := hc
      exact HasType.mono hle
        (h.pinned π ℓ α₀ τ_p_0 τ_p w hd₀ hr₀ (hpc₀ hpc) (hα₀ hα) (fun hi => hex (hifhc hi)))
    · rcases hres π' ℓ α₀ τ_p_0 τ_p w hd hr hc hex with hf | ⟨-, hnot⟩
      · exact hf
      · exact absurd ⟨hpc, hα⟩ hnot
  unfit π' ℓ α₀ τ_p_0 τ_p w hd hr hnf hex hn := by
    have hout' : Ω'.OutsideCurFrame π' := Env.outsideCurFrame_of_depth (hk.trans hd)
    refine ⟨fun _ => ?_, fun hin => absurd hout' hin⟩
    by_cases hc : Env.FdfCarried Γ Γ' k Ω Ω' π' ℓ α₀ τ_p_0 τ_p w
    · obtain ⟨π, hd₀, hr₀, hifhc, -, hn₀, -⟩ := hc
      have hb := h.unfit π ℓ α₀ τ_p_0 τ_p w hd₀ hr₀ (fun hf => hnf (HasType.mono hle hf))
        (fun hi => hex (hifhc hi)) (hn₀ hn)
      exact hfz (hb.1 (Env.outsideCurFrame_of_depth (hk.trans hd₀)))
    · rcases hres π' ℓ α₀ τ_p_0 τ_p w hd hr hc hex with hf | ⟨hz, -⟩
      · exact absurd hf hnf
      · exact hz

/-- The residue is empty when every depth-`k` subject of the post-state is carried. -/
theorem Env.RPdfOut.of_carried {Γ Γ' : LftCtx} {Ω Ω' : Env} {k : Nat}
    (hback : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      k ≤ Ω'.frameDepth π'.pos → EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      Env.FdfCarried Γ Γ' k Ω Ω' π' ℓ α₀ τ_p_0 τ_p w) :
    Env.RPdfOut D Δ Γ Γ' k Ω Ω' :=
  fun π' ℓ α₀ τ_p_0 τ_p w hd hr hc _ => absurd (hback π' ℓ α₀ τ_p_0 τ_p w hd hr) hc

/-- **The carry without residue**: every depth-`k` subject is carried. -/
theorem Env.FrameDeadForms.transport {Γ Γ' : LftCtx} {Ω Ω' : Env} {k : Nat} (hk : 1 ≤ k)
    (h : Env.FrameDeadForms D Δ Γ k Ω)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω'))
    (hfz : Γ.frozen ∪ Env.frz Γ Ω ⊆ Γ'.frozen ∪ Env.frz Γ' Ω')
    (hback : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      k ≤ Ω'.frameDepth π'.pos → EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      Env.FdfCarried Γ Γ' k Ω Ω' π' ℓ α₀ τ_p_0 τ_p w) :
    Env.FrameDeadForms D Δ Γ' k Ω' :=
  h.carry hk hle hfz (Env.RPdfOut.of_carried hback)

/-! ### (C1) Wraps -/

/-- `frz` and `prot` depend only on the folds. -/
theorem Env.reach_eq_of_folds_fdc {Ω Ω' : Env} (hf : Ω'.folds = Ω.folds) (Z : Finset Lifetime) :
    Ω'.reach Z = Ω.reach Z := by
  have hh : Ω'.hidden = Ω.hidden := by rw [Env.hidden_eq_folds, Env.hidden_eq_folds, hf]
  have ha : Ω'.anchors = Ω.anchors := by simp only [Env.anchors, hf]
  have hstep : Env.AnchorStep Ω' = Env.AnchorStep Ω := by
    funext ζ η
    simp only [Env.AnchorStep, ha, hh]
  ext η
  simp only [Env.mem_reach, Env.Reaches, hstep]

/-- **(C1) A callee wrap** (R27.22 §3: a WRAP of `SL`/`RL` through a shared or two-phase borrow,
    or any other callee step keeping the context and the folds) carries the caller-frame parts
    when every depth-`k` subject after it is carried. -/
theorem Env.FrameDeadForms.wrap {Γ : LftCtx} {Ω Ω' : Env} {k : Nat} (hk : 1 ≤ k)
    (h : Env.FrameDeadForms D Δ Γ k Ω) (hf : Ω'.folds = Ω.folds)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl)
    (hback : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      k ≤ Ω'.frameDepth π'.pos → EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      Env.FdfCarried Γ Γ k Ω Ω' π' ℓ α₀ τ_p_0 τ_p w) :
    Env.FrameDeadForms D Δ Γ k Ω' := by
  refine h.transport hk ?_ ?_ hback
  · rw [Env.hctx_eq_of_folds hf hu]
    exact BC.Ctx.Le.refl _
  · simp only [Env.frz, Env.reach_eq_of_folds_fdc hf]
    exact subset_rfl

/-! ### (C2) Renames -/

private theorem Env.depthAt_substLifetimes_fdc (σ : Lifetime → Lifetime) :
    ∀ (es : List EnvElem) (i : Nat),
      Env.depthAt ((Env.mk es ∅).substLifetimes σ).elems i = Env.depthAt es i
  | [], _ => rfl
  | .frame :: es, i => by
      have ih := Env.depthAt_substLifetimes_fdc σ es i
      simp only [Env.substLifetimes, List.map_cons] at ih ⊢
      simp only [Env.depthAt, ih]
  | .binding _ _ :: _, 0 => rfl
  | .binding _ _ :: es, i + 1 => by
      have ih := Env.depthAt_substLifetimes_fdc σ es i
      simp only [Env.substLifetimes, List.map_cons] at ih ⊢
      simp only [Env.depthAt, ih]

/-- A lifetime substitution keeps the frame depths. -/
theorem Env.frameDepth_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) (i : Nat) :
    (Ω.substLifetimes σ).frameDepth i = Ω.frameDepth i := by
  obtain ⟨es, -⟩ := Ω
  exact Env.depthAt_substLifetimes_fdc σ es i

/-- A folded value hiding a chain stays so along a lifetime substitution. -/
theorem Env.InsideFoldedHidingChain.substLifetimes (σ : Lifetime → Lifetime) {Ω : Env}
    {π_b : Path} {α₀ : Lifetime} (hi : Ω.InsideFoldedHidingChain π_b α₀) :
    (Ω.substLifetimes σ).InsideFoldedHidingChain π_b (σ α₀) := by
  obtain ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hP, hrQ, hη⟩ := hi
  have hrQ' := EnvRead.substLifetimes σ hrQ
  simp only [Value.substLifetimes] at hrQ'
  exact ⟨ρ, e, S, T, n, _, _, _, ηs.map σ, _, φ, hpos, hP, hrQ',
    hη.imp List.mem_map_of_mem fun ⟨η, hm, hc⟩ =>
      ⟨σ η, List.mem_map_of_mem hm, Env.chain_substLifetimes_of hc⟩⟩

private theorem Value.substLifetimes_pinnedOrCyclic_fdc {σ : Lifetime → Lifetime} {u : Value}
    (h : (∃ ℓ α₀ β τ_p_0 τ_p τ_c v,
        u.substLifetimes σ = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v) ∨
      (∃ ℓ Α_c β τ_p_0 τ_c_0 τ_p τ_c v,
        u.substLifetimes σ = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_c_0 τ_p τ_c v)) :
    (∃ ℓ α₀ β τ_p_0 τ_p τ_c v, u = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v) ∨
      (∃ ℓ Α_c β τ_p_0 τ_c_0 τ_p τ_c v, u = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_c_0 τ_p τ_c v) := by
  rcases h with ⟨_, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · obtain ⟨α₀', β', p0, p, c, v', rfl, -, -⟩ := Value.substLifetimes_eq_pinnedMutBorrow h
    exact .inl ⟨_, α₀', β', p0, p, c, v', rfl⟩
  · obtain ⟨Α', β', p0, p, c0, c, v', rfl, -⟩ := Value.substLifetimes_eq_cyclicMutBorrow h
    exact .inr ⟨_, Α', β', p0, p, c0, c, v', rfl⟩

/-- Entering a pinned or cyclic content is reflected by a lifetime substitution. -/
theorem Env.EntersPinnedContent.of_substLifetimes (σ : Lifetime → Lifetime) {Ω : Env} {π : Path}
    (h : (Ω.substLifetimes σ).EntersPinnedContent π) : Ω.EntersPinnedContent π := by
  obtain ⟨b, root, P₁, e, P₂, u, hb, hP, hR, hu⟩ := h
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
  obtain ⟨⟨b₀, root₀⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨u₀, hR₀, rfl⟩ := Read.substLifetimes_inv σ P₁ hR
  exact ⟨b₀, root₀, P₁, e, P₂, u₀, hb₀, hP, hR₀, Value.substLifetimes_pinnedOrCyclic_fdc hu⟩

/-- A named binding is reflected by a lifetime substitution. -/
theorem Env.named_of_substLifetimes (σ : Lifetime → Lifetime) {Ω : Env} {i : Nat}
    (h : ∃ x u, (Ω.substLifetimes σ).bindings[i]? = some (BC.Binder.named x, u)) :
    ∃ x u, Ω.bindings[i]? = some (BC.Binder.named x, u) := by
  obtain ⟨x, u, hu⟩ := h
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hu
  obtain ⟨⟨b, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hu
  simp only [Prod.mk.injEq] at he
  exact ⟨x, v, he.1 ▸ hv⟩

/-- Hidden-and-unprotected is reflected by a permutation. -/
theorem Env.mem_hidden_sdiff_prot_of_rename (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env}
    {α₀ : Lifetime}
    (h : σ α₀ ∈ (Ω.substLifetimes σ).hidden.toFinset \
      Env.prot (Γ.substLifetimes σ) (Ω.substLifetimes σ)) :
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω := by
  rw [Env.prot_rename, Env.hidden_substLifetimes, Finset.mem_sdiff, List.mem_toFinset] at h
  obtain ⟨hh, hp⟩ := h
  refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ?_, fun hm => hp (Finset.mem_image_of_mem σ hm)⟩
  obtain ⟨a, ha, hσ⟩ := List.mem_map.mp hh
  rwa [σ.injective hσ] at ha

/-- `unfit_frozen`'s class condition along a permutation. -/
theorem Env.BadHeaderClass.rename (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env} {π : Path}
    {α₀ : Lifetime} (h : Env.BadHeaderClass Γ Ω π α₀) :
    Env.BadHeaderClass (Γ.substLifetimes σ) (Ω.substLifetimes σ) π (σ α₀) := by
  refine ⟨fun ho => Env.mem_frozen_frz_rename σ
    (h.1 ((Env.outsideCurFrame_substLifetimes σ Ω π).mp ho)), fun hno => ?_⟩
  rw [Env.prot_rename, Env.hidden_substLifetimes, List.mem_toFinset]
  rcases h.2 (fun ho => hno ((Env.outsideCurFrame_substLifetimes σ Ω π).mpr ho)) with hh | hp
  · left
    intro hm
    obtain ⟨a, ha, hσ⟩ := List.mem_map.mp hm
    rw [σ.injective hσ] at ha
    exact hh (List.mem_toFinset.mpr ha)
  · exact .inr (Finset.mem_image_of_mem σ hp)

/-- **(C2) A rename** (R27.22 §3): the depth-`k` parts are equivariant along every permutation of
    the lifetimes, at every depth. The subjects after it are the images of the subjects before it
    (`EnvRead.substLifetimes_inv`); the forms follow `HasType.rename`, the frozen escape
    `Env.mem_frozen_frz_rename`, and `hidden ∖ prot` is reflected (`Env.prot_rename`). -/
theorem Env.FrameDeadForms.substLifetimes (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env}
    {k : Nat} (h : Env.FrameDeadForms D Δ Γ k Ω) :
    Env.FrameDeadForms D Δ (Γ.substLifetimes σ) k (Ω.substLifetimes σ) where
  outer π' ℓ α₀ τ_p_0 τ_p w hd hr hex hout := by
    obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨α₀', α', p0, p, w', rfl, rfl, hα', rfl, rfl, rfl⟩ :=
      Value.substLifetimes_eq_mutBorrow hv
    rw [Option.map_eq_none_iff] at hα'
    subst hα'
    rw [Env.frameDepth_substLifetimes] at hd
    exact Env.outerForm_rename σ (h.outer π' ℓ α₀' p0 p w' hd hr₀
      (fun hi => hex (hi.substLifetimes σ))
      ((Env.outsideCurFrame_substLifetimes σ Ω π').mp hout))
  pinned π' ℓ α₀ τ_p_0 τ_p w hd hr hpc hα hex := by
    obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨α₀', α', p0, p, w', rfl, rfl, hα', rfl, rfl, rfl⟩ :=
      Value.substLifetimes_eq_mutBorrow hv
    rw [Option.map_eq_none_iff] at hα'
    subst hα'
    rw [Env.frameDepth_substLifetimes] at hd
    exact HasType.rename σ (h.pinned π' ℓ α₀' p0 p w' hd hr₀
      (Env.EntersPinnedContent.of_substLifetimes σ hpc)
      (Env.mem_hidden_sdiff_prot_of_rename σ hα) (fun hi => hex (hi.substLifetimes σ)))
  unfit π' ℓ α₀ τ_p_0 τ_p w hd hr hnf hex hn := by
    obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨α₀', α', p0, p, w', rfl, rfl, hα', rfl, rfl, rfl⟩ :=
      Value.substLifetimes_eq_mutBorrow hv
    rw [Option.map_eq_none_iff] at hα'
    subst hα'
    rw [Env.frameDepth_substLifetimes] at hd
    exact (h.unfit π' ℓ α₀' p0 p w' hd hr₀ (fun hf => hnf (HasType.rename σ hf))
      (fun hi => hex (hi.substLifetimes σ)) (Env.named_of_substLifetimes σ hn)).rename σ

/-- **(C2) A callee reveal**, as simulated (`reveal_normalize`, `Reorg/RenameInv.lean`): a
    permutation fixing the lifetimes of `Γ` keeps the context, and carries the parts. -/
theorem Env.FrameDeadForms.reveal (σ : Equiv.Perm Lifetime) {Γ : LftCtx} {Ω : Env} {k : Nat}
    (hfix : ∀ a ∈ Γ.lifetimes, σ a = a) (h : Env.FrameDeadForms D Δ Γ k Ω) :
    Env.FrameDeadForms D Δ Γ k (Ω.substLifetimes σ) := by
  have h' := h.substLifetimes σ
  rwa [BC.LftCtx.substLifetimes_eq_self σ hfix] at h'

/-! ### (C3) Callee Ends -/

/-- `frozen ∪ frz` grows into a killed context when the folds are kept. -/
theorem Env.frozen_frz_killSet_of_folds {Γ : LftCtx} {Ω Ω' : Env} {Α : Finset Lifetime}
    (hno : BC.NoOutliveFrozen Γ Α) (hf : Ω'.folds = Ω.folds) :
    Γ.frozen ∪ Env.frz Γ Ω ⊆ (Γ.kill Α).frozen ∪ Env.frz (Γ.kill Α) Ω' := by
  have hsub : Γ.frozen ⊆ (Γ.kill Α).frozen := hno.killSet_frozen.symm.subset
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_left _ (hsub ha)
  · refine Finset.mem_union_right _ ?_
    simp only [Env.frz, Env.reach_eq_of_folds_fdc hf]
    exact Env.reach_mono hsub ha

/-- The hidden extensions weaken into a killed context when the folds and upward hidden constraints
    are kept and upward targets stay live. -/
theorem Env.hctx_le_killSet_of_folds {Γ : LftCtx} {Ω Ω' : Env} {Α : Finset Lifetime}
    (hhw : Env.HiddenWf Γ Ω) (hf : Ω'.folds = Ω.folds)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∈ (Γ.kill Α).live) :
    BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Α) Ω') := by
  rw [Env.hctx_eq_of_folds hf hu]
  exact Env.hctx_le_of_le hhw (BC.Ctx.Le.killSet_self Γ Α) hup_live

end BorrowCheck.LLBCA

end
