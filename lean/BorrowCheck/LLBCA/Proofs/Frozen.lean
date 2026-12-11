module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.BC.Proofs.Frozen
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.VariantsPointwise

@[expose] public section

/-!
# Frozen and mut-loan-live LLBCα values

The remaining `MutLoansLive` predicates have **no counterpart in
`doc/Proofs/llbca.typ`** (LLBCα audit MINOR-8): they exist only to state and prove the simulation lemmas under
`LLBCA/Proofs/`, so — per
`.github/skills/mechanizing-in-lean/SKILL.md`, "Separate definitions from proofs"
— they live here rather than in the LLBCα definition layer.
-/

namespace BorrowCheck.LLBCA

/-- Lean-only: `outer_frozen(Γ, Ω)` read in the stored `Γ` instead of `Γ^Ω` (`Env.OuterFrozen`).
    It gives `Env.OuterFrozen` (`Env.OuterFramesFrozen.toHctx`), and conversely under `hidden_wf`
    and `hidden_pinned`, which keep the hidden lifetimes out of the outer named bindings
    (`Env.OuterFrozen.toStored`). The framing lemmas are stated with it. -/
def Env.OuterFramesFrozen (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
    v.toBC.lifetimes ∪ v.initLfts ⊆ Γ.frozen

/-- `outer_frozen` in the stored `Γ` gives it in `Γ^Ω`, whose frozen lifetimes include `Γ`'s. -/
theorem Env.OuterFramesFrozen.toHctx {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterFramesFrozen Γ Ω) :
    Env.OuterFrozen Γ Ω :=
  fun x v hm => (h x v hm).trans Finset.subset_union_left

mutual
/-- Every concrete mutable loan nested in a value has a live current lifetime.
    Unlike `AllValidLifetimes`, this deliberately imposes no condition on
    borrows, virtual/fake loans, shared loans, or BC-type annotations. -/
def Value.MutLoansLive (Γ : BC.LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.MutLoansLive Γ
  | .tuple vs => Values.MutLoansLive Γ vs
  | .mutLoan _ _ _ α _ _ => BC.LftLive Γ α
  | .mutBorrow _ _ _ _ _ v => v.MutLoansLive Γ
  | .deadMutBorrow _ _ _ _ _ none => True
  | .deadMutBorrow _ _ _ _ _ (some v) => v.MutLoansLive Γ
  | .virtualMutLoan _ _ v _ _ => v.MutLoansLive Γ
  | .cyclicMutLoan _ _ _ _ _ _ => True
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => v.MutLoansLive Γ
  | .pinnedMutBorrow _ _ _ _ _ _ v => v.MutLoansLive Γ
  | .fakeMutLoan _ v => v.MutLoansLive Γ
  | .shrLoan _ _ _ v => v.MutLoansLive Γ
  | .shrBorrow _ _ _ _ _ => True
  | .deadShrBorrow _ _ _ none => True
  | .deadShrBorrow _ _ _ (some v) => v.MutLoansLive Γ
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.MutLoansLive Γ
  | .resBorrow _ _ _ _ _ _ _ _ _ _ => True
  | .activatedResLoan _ _ _ _ _ v => v.MutLoansLive Γ
  | .activatedResBorrow _ _ _ _ v => v.MutLoansLive Γ
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.MutLoansLive Γ
  | .cyclicResBorrow _ _ _ _ _ _ _ _ => True
  | .box v => v.MutLoansLive Γ
  | .adt _ _ _ _ _ vs _ _ _ => Values.MutLoansLive Γ vs
  | .variants _ _ _ vs _ => Values.MutLoansLive Γ vs
  | .bot none _ => True
  | .bot (some v) _ => v.MutLoansLive Γ
  | .fnPtr .. => True
  | .ifThenElse _ _ v _ _ => v.MutLoansLive Γ

def Values.MutLoansLive (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.MutLoansLive Γ ∧ Values.MutLoansLive Γ vs
end

/-! ### Monotonicity of `AllValidLifetimes` in the live set

`Value.AllValidLifetimes` only ever inspects `Γ.live`, so growing the live set
preserves it. This is what makes `Value.FrozenLifetimes` — which is
`Value.AllValidLifetimes` at `Γ.frozenOnly`
(`doc/Proofs/llbca.typ`, § Environments) — monotone in `Γ.frozen`, and hence
preserved by every reorganization step that only grows the lifetime context. -/

private theorem liveOpt_mono {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    {α : Option BC.Lifetime} (h : BC.LftValid Γ α) : BC.LftValid Γ' α := by
  cases α with
  | none => exact BC.LftValid_none
  | some α => exact BC.LftValid_some.mpr (hlive α (BC.LftValid_some.mp h))

theorem BC.Ty.ValidLifetimes.monoLive {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α) :
    ∀ {τ : BC.Ty}, BC.Ty.ValidLifetimes Γ τ →
      BC.Ty.ValidLifetimes Γ' τ :=
  fun h => h.mono hlive
theorem Value.AllValidLifetimes.monoLive {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    {v : Value} (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes Γ' v := by
  have key : ∀ n v, sizeOf v < n →
      Value.AllValidLifetimes Γ v →
      Value.AllValidLifetimes Γ' v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize h
        cases v with
        | lit => trivial
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih v (by simp at hsize; omega) h.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2⟩
        | var name v =>
            exact ih v (by
              simp only [Value.var.sizeOf_spec] at hsize
              omega) h
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.AllValidLifetimes Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.AllValidLifetimes Γ' vs := by
              intro vs
              induction vs with
              | nil =>
                  intro hall hsize
                  trivial
              | cons v vs ihTail =>
                  intro hall hsize
                  exact ⟨ih v (by simp at hsize; omega) hall.1,
                    ihTail hall.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs h hsize
        | mutLoan vis ℓ α₀ α τ_f τs =>
            exact ⟨hlive α₀ h.1, hlive α h.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.1,
              fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive
                (h.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            refine ⟨hlive α₀ h.1, ?_,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.1,
              ih v (by
                simp [Value.mutBorrow.sizeOf_spec] at hsize ⊢
                omega) h.2.2.2.2⟩
            exact liveOpt_mono hlive h.2.1
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
            have hα : BC.LftValid Γ α → BC.LftValid Γ' α := liveOpt_mono hlive
            cases v? with
            | none =>
                exact ⟨hα h.1,
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.1,
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.2.1,
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.1,
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.2⟩
            | some v =>
                exact ⟨hα h.1,
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.1,
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.2.1,
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.1,
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.2.1,
                  ih v (by
                    simp [Value.deadMutBorrow.sizeOf_spec] at hsize ⊢
                    omega) h.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            refine ⟨?_, fun γ hγ => liveOpt_mono hlive (h.2.1 γ hγ),
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.1,
              fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive
                (h.2.2.2 τ hτ)⟩
            exact liveOpt_mono hlive h.1
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            refine ⟨?_, fun γ hγ => liveOpt_mono hlive (h.2.1 γ hγ),
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.2.2.1,
              ih v (by
                simp [Value.cyclicMutBorrow.sizeOf_spec] at hsize ⊢
                omega) h.2.2.2.2.2.2⟩
            exact liveOpt_mono hlive h.1
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
            exact ⟨hlive α₀ h.1, liveOpt_mono hlive h.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.2.1,
              ih v (by
                simp [Value.pinnedMutBorrow.sizeOf_spec] at hsize ⊢
                omega) h.2.2.2.2.2⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            exact ⟨hlive α₀ h.1, hlive α h.2.1,
              ih v (by
                simp [Value.virtualMutLoan.sizeOf_spec] at hsize ⊢
                omega) h.2.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2.1,
              fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive
                (h.2.2.2.2 τ hτ)⟩
        | fakeMutLoan α v =>
            refine ⟨?_, ih v (by
              simp [Value.fakeMutLoan.sizeOf_spec] at hsize ⊢
              omega) h.2⟩
            exact liveOpt_mono hlive h.1
        | shrLoan vis ℓ α v =>
            refine ⟨?_, ih v (by
              simp [Value.shrLoan.sizeOf_spec] at hsize ⊢
              omega) h.2⟩
            exact liveOpt_mono hlive h.1
        | shrBorrow ℓ α₀ τ₀ α τ =>
            refine ⟨hlive α₀ h.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.1, ?_,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2.2⟩
            exact liveOpt_mono hlive h.2.2.1
        | deadShrBorrow α τ₀ τ v? =>
            have hα : BC.LftValid Γ α → BC.LftValid Γ' α := liveOpt_mono hlive
            cases v? with
            | none =>
                exact ⟨hα h.1, BC.Ty.ValidLifetimes.monoLive hlive h.2.1,
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.2⟩
            | some v =>
                exact ⟨hα h.1, BC.Ty.ValidLifetimes.monoLive hlive h.2.1,
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.2.1,
                  ih v (by
                    simp [Value.deadShrBorrow.sizeOf_spec] at hsize ⊢
                    omega) h.2.2.2⟩
        | box v =>
            exact ih v (by
              simp [Value.box.sizeOf_spec] at hsize ⊢
              omega) h
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            obtain ⟨ha₀, ha, hb₀, hb, hc, hp, hf, hs⟩ := h
            exact ⟨hlive α₀ ha₀, liveOpt_mono hlive ha, hlive β₀ hb₀,
              liveOpt_mono hlive hb, ih v_c (by simp at hsize; omega) hc,
              BC.Ty.ValidLifetimes.monoLive hlive hp,
              BC.Ty.ValidLifetimes.monoLive hlive hf,
              fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive (hs τ hτ)⟩
        | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            obtain ⟨ha₀, ha, hb₀, hb, hp, hf₀, hf, hs⟩ := h
            exact ⟨hlive α₀ ha₀, hlive α ha, hlive β₀ hb₀,
              liveOpt_mono hlive hb, BC.Ty.ValidLifetimes.monoLive hlive hp,
              BC.Ty.ValidLifetimes.monoLive hlive hf₀,
              BC.Ty.ValidLifetimes.monoLive hlive hf,
              fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive (hs τ hτ)⟩
        | activatedResLoan α τ_p τ_c β τ_f v_l =>
            obtain ⟨ha, hb, hv, hp, hc, hf⟩ := h
            exact ⟨liveOpt_mono hlive ha, liveOpt_mono hlive hb,
              ih v_l (by simp at hsize; omega) hv,
              BC.Ty.ValidLifetimes.monoLive hlive hp,
              BC.Ty.ValidLifetimes.monoLive hlive hc,
              BC.Ty.ValidLifetimes.monoLive hlive hf⟩
        | activatedResBorrow α τ_p β τ_f v_b =>
            obtain ⟨ha, hb, hv, hp, hf⟩ := h
            exact ⟨liveOpt_mono hlive ha, liveOpt_mono hlive hb,
              ih v_b (by simp at hsize; omega) hv,
              BC.Ty.ValidLifetimes.monoLive hlive hp,
              BC.Ty.ValidLifetimes.monoLive hlive hf⟩
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            obtain ⟨hb₀, hb, hA, hc, hf, hs⟩ := h
            exact ⟨hlive β₀ hb₀, hlive β hb, fun γ hγ => liveOpt_mono hlive (hA γ hγ),
              ih v_c (by simp at hsize; omega) hc,
              BC.Ty.ValidLifetimes.monoLive hlive hf,
              fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive (hs τ hτ)⟩
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            obtain ⟨hb₀, hb, hA, hf₀, hf, hp, hs⟩ := h
            exact ⟨hlive β₀ hb₀, liveOpt_mono hlive hb,
              fun γ hγ => liveOpt_mono hlive (hA γ hγ),
              BC.Ty.ValidLifetimes.monoLive hlive hf₀,
              BC.Ty.ValidLifetimes.monoLive hlive hf,
              BC.Ty.ValidLifetimes.monoLive hlive hp,
              fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive (hs τ hτ)⟩
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ih v (by
                  simp [Value.bot.sizeOf_spec] at hsize ⊢
                  omega) h
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact ⟨fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive (h.1 τ hτ),
              BC.Ty.ValidLifetimes.monoLive hlive h.2.1,
              BC.Ty.ValidLifetimes.monoLive hlive h.2.2⟩
        | adt T n? cns αs τs vs ηs ζ φ =>
            have hlft : ∀ γs : List (Option Lifetime),
                (∀ α ∈ γs, BC.LftValid Γ α) →
                ∀ α ∈ γs, BC.LftValid Γ' α := by
              intro γs hall α hα
              exact liveOpt_mono hlive (hall α hα)
            have hvals : ∀ vs : List Value,
                Values.AllValidLifetimes Γ vs → sizeOf vs < n →
                Values.AllValidLifetimes Γ' vs := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hall hsizeList
                  exact ⟨ih w (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            cases αs with
            | none => exact ⟨liveOpt_mono hlive h.1, hvals vs h.2 (by simp at hsize ⊢; omega)⟩
            | some hd =>
                obtain ⟨αs, θ₀⟩ := hd
                exact ⟨hlft αs h.1,
                  fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive (h.2.1 τ hτ),
                  BC.Ty.ValidLifetimes.monoLive hlive h.2.2.1,
                  liveOpt_mono hlive h.2.2.2.1,
                  hvals vs h.2.2.2.2 (by simp at hsize ⊢; omega)⟩
        | variants T m τs vs V =>
            have hvals : ∀ vs : List Value,
                Values.AllValidLifetimes Γ vs → sizeOf vs < n →
                Values.AllValidLifetimes Γ' vs := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hall hsizeList
                  exact ⟨ih w (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            exact ⟨hvals vs h.1 (by simp at hsize ⊢; omega),
              BC.Ty.ValidLifetimes.monoLive hlive h.2⟩
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

/-- **`frozen_lifetimes` is monotone in the frozen set.** -/
theorem BC.Ty.FrozenLifetimes.mono {Γ Γ' : BC.LftCtx}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) {τ : BC.Ty}
    (h : BC.Ty.FrozenLifetimes Γ τ) :
    BC.Ty.FrozenLifetimes Γ' τ := by
  refine BC.Ty.allLifetimes_mono (fun α hα => ?_) τ h
  rcases α with _ | (a | b)
  · trivial
  · exact hfrozen hα
  · trivial

/-- The LLBCα counterpart of `BC.Ty.FrozenLifetimes.mono`. -/
theorem Value.FrozenLifetimes.mono {Γ Γ' : BC.LftCtx}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) {v : Value}
    (h : Value.FrozenLifetimes Γ v) :
    Value.FrozenLifetimes Γ' v :=
  Value.AllValidLifetimes.monoLive (fun _ hα => hfrozen hα) h

/-- Frozen lifetimes up to `X` are monotone in the frozen set and in `X`. -/
theorem Value.FrozenLifetimesH.mono {Γ Γ' : BC.LftCtx} {X Y : List Lifetime}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hXY : ∀ a ∈ X, a ∈ Y) {v : Value}
    (h : Value.FrozenLifetimesH Γ X v) : Value.FrozenLifetimesH Γ' Y v := by
  refine Value.AllValidLifetimes.monoLive (fun α hα => ?_) h
  unfold BC.LftLive at hα ⊢
  rcases (BC.LftCtx.extend_nil_live _ X α).mp hα with hα | hα
  · exact (BC.LftCtx.extend_nil_live _ Y α).mpr (Or.inl (hfrozen hα))
  · exact (BC.LftCtx.extend_nil_live _ Y α).mpr (Or.inr (hXY α hα))

/-- Frozen lifetimes are frozen up to any `X`. -/
theorem Value.FrozenLifetimes.toH {Γ : BC.LftCtx} (X : List Lifetime) {v : Value}
    (h : Value.FrozenLifetimes Γ v) : Value.FrozenLifetimesH Γ X v := by
  refine Value.AllValidLifetimes.monoLive (fun α hα => ?_) h
  exact (BC.LftCtx.extend_nil_live _ X α).mpr (Or.inl hα)

/-- **The *outer frames are frozen* invariant is monotone in the frozen set.**
    `Reorg-FreshLifetime` and `Reorg-AddConstraint` leave `Ω` untouched and only grow `Γ`;
    neither shrinks `Γ.frozen`, so the invariant survives (`doc/Proofs/llbca.typ`,
    § Environments). -/
theorem Env.OuterFramesFrozen.mono {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (h : Env.OuterFramesFrozen Γ Ω) :
    Env.OuterFramesFrozen Γ' Ω :=
  fun x v hp => (h x v hp).trans hfrozen

/-- The invariant only depends on the named bindings of the outer frames. -/
theorem Env.OuterFramesFrozen.of_outFrames {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesFrozen Γ Ω)
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings) :
    Env.OuterFramesFrozen Γ Ω' :=
  fun x v hp => h x v (hout _ hp)

/-- **The invariant transports across a replacement of the current frame.** `Reorg-Subtype`'s
    retargeting rewrites the current frame only (`Env.exists_retargeted`), and the outer frames
    are carried through unchanged. -/
theorem Env.OuterFramesFrozen.withCurFrame {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) (bl : List (Binder × Value)) :
    Env.OuterFramesFrozen Γ (Ω.withCurFrame bl) :=
  h.of_outFrames (fun p hp => by rwa [Env.outFrames_bindings_withCurFrame] at hp)

/-- **The invariant transports across an update of a current-frame binding.** Writing through
    a place evaluated from a source-level variable can only reach the current frame
    (`Place-Base` looks the variable up in `Env.curFrame`), so the outer frames are untouched. -/
theorem Env.OuterFramesFrozen.update_of_lt {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {v : Value} (h : Env.OuterFramesFrozen Γ Ω)
    (hlt : i < Ω.curFrame.bindings.length) :
    Env.OuterFramesFrozen Γ (Ω.update i v) :=
  h.of_outFrames (fun p hp => by rwa [Env.outFrames_bindings_update_of_lt Ω i v hlt] at hp)

/-- **The invariant transports across an update of a single binding**: the new value of a
    named outer binding must keep its BC view and the initial lifetimes BC sees frozen. -/
theorem Env.OuterFramesFrozen.update {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {root new : Value} (h : Env.OuterFramesFrozen Γ Ω)
    (hlook : Ω.lookup i = some root)
    (hnew : root.toBC.lifetimes ∪ root.initLfts ⊆ Γ.frozen →
      new.toBC.lifetimes ∪ new.initLfts ⊆ Γ.frozen) :
    Env.OuterFramesFrozen Γ (Ω.update i new) := by
  intro x v hp
  rcases Env.mem_outFrames_bindings_update Ω i new (BC.Binder.named x, v) hp with
    hp | ⟨hv, w, hmem, hlook'⟩
  · exact h x v hp
  · have hw : w = root := Option.some.inj (hlook'.symm.trans hlook)
    subst hw
    simp only at hv
    rw [hv]
    exact hnew (h x w hmem)

/-- Pushing an anonymous binding is a current-frame operation. -/
theorem Env.OuterFramesFrozen.pushAnon {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) (v : Value) :
    Env.OuterFramesFrozen Γ (Ω.pushAnon v) :=
  h.of_outFrames (fun _ hp => hp)


theorem Env.outFrames_consAnonList (held : List Value) (Ω : Env) :
    (Env.consAnonList held Ω).outFrames = Ω.outFrames := by
  induction held with
  | nil => rfl
  | cons v vs ih => exact ih

/-- The invariant of an environment with held values only depends on the outer frames of its
    base. -/
theorem Env.OuterFramesFrozen.consAnonList {Γ : BC.LftCtx} {held held' : List Value}
    {Ω Ω' : Env} (h : Env.OuterFramesFrozen Γ (Env.consAnonList held Ω))
    (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings) :
    Env.OuterFramesFrozen Γ (Env.consAnonList held' Ω') :=
  h.of_outFrames (fun q hq => by
    rw [Env.outFrames_consAnonList] at hq ⊢
    exact hout q hq)

/-! ### `BCValueAllFrozenDeep` and the opening lifetimes of function pointers

`BCValueAllFrozenDeep` opens the binder of a function pointer with *some* fresh
lifetimes; it holds at every fresh choice, by invariance under renaming along a
permutation. -/

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

/-- Opening with frozen lifetimes commutes with renaming along a permutation. -/
theorem LftCtx.addFrozen_substLifetimes (ρ : Equiv.Perm Lifetime) (Γ : LftCtx)
    (βs : List Lifetime) :
    (Γ.addFrozen βs).substLifetimes ρ = (Γ.substLifetimes ρ).addFrozen (βs.map ρ) := by
  ext x
  · simp [LftCtx.addFrozen, LftCtx.substLifetimes, Finset.image_union]
  · simp [LftCtx.addFrozen, LftCtx.substLifetimes, Finset.image_union]
  · simp [LftCtx.addFrozen, LftCtx.substLifetimes]

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The opened constraints of a function pointer which are the coercion of
    constraints between optional free lifetimes are closed. -/
private theorem closed_of_eq_toVar {C : List BC.LftVarConstraint}
    {C_o : List BC.LftOptConstraint} (h : C = C_o.map BC.LftOptConstraint.toVar) :
    BC.LftVarConstraint.Closed C :=
  h ▸ BC.LftVarConstraint.closed_map_toVar C_o

/-- `BCValueAllFrozenDeep` is invariant under renaming along a permutation. -/
theorem BCValueAllFrozenDeep.substLifetimes_perm (ρ : Equiv.Perm Lifetime) :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep (Γ.substLifetimes ρ) (τ.substLifetimes ρ) := by
  have hopt : ∀ {Γ : BC.LftCtx} {α : Option BC.LftVar},
      BC.LftFrozenOpt Γ (BC.LftVar.toFree? α) →
      BC.LftFrozenOpt (Γ.substLifetimes ρ) (BC.LftVar.toFree? (α.map (BC.LftVar.rename ρ))) := by
    intro Γ α h
    rw [BC.LftVar.toFree?_map_rename]
    cases hα : BC.LftVar.toFree? α with
    | none => rw [hα] at h; exact h.elim
    | some a =>
        rw [hα] at h
        exact Finset.mem_image_of_mem ρ h
  refine BC.Ty.induct_open (motive := fun τ => ∀ {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep (Γ.substLifetimes ρ) (τ.substLifetimes ρ)) ?lit ?var ?mutBorrow ?mutLoan
    ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic
    ?ifThenElse ?variants
  case lit => intros; simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep]
  case var => intros; simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep]
  case bot => intros; simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep, List.forall_mem_map] at h ⊢
    exact fun τ hτ => ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α p c ihp ihc Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, ih h.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case resBorrow =>
    intro α p β f ihp ihf Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case box =>
    intro τ ih Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ih h
  case adt =>
    intro T αs τs ih Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep, List.forall_mem_map] at h ⊢
    exact ⟨fun α hα => hopt (h.1 α hα), fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep, List.forall_mem_map] at h ⊢
    exact fun υ hυ => ihυ υ hυ (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  case variants =>
    intro T τs V _ ihV Γ h
    rw [BC.Ty.substLifetimes_variants]
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact BC.Variants.forall_map_optMap_of (fun υs hυs υ hυ hf => ihV υs hυs υ hυ hf) h
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    simp only [BCValueAllFrozenDeep] at h
    obtain ⟨βs, C_o, hfr, hCo, hfz, hτs, hτ⟩ := h
    have hC := closed_of_eq_toVar hCo
    have hfr' := BC.Fresh.substLifetimes_fnPtr ρ (τ := BC.Ty.fnPtr n C τs τ) hfr
    simp only [BC.Ty.substLifetimes] at hfr'
    simp only [BC.Ty.substLifetimes, BCValueAllFrozenDeep]
    refine ⟨βs.map ρ, _, hfr', (BC.LftVarConstraint.map_toFree_toVar_of_closed ?_).symm, ?_, ?_,
      ?_⟩
    · change BC.LftVarConstraint.Closed (BC.LftVarConstraint.open ((βs.map ρ).map some) 0
        (BC.LftVarConstraint.substLifetimes ρ C))
      rw [← BC.LftVarConstraint.substLifetimes_openBody' ρ βs C]
      exact BC.LftVarConstraint.closed_substLifetimes_iff.mpr hC
    · intro α hα
      change α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.open ((βs.map ρ).map some) 0
        (BC.LftVarConstraint.substLifetimes ρ C)) at hα
      rw [← BC.LftVarConstraint.substLifetimes_openBody' ρ βs C,
        BC.LftVarConstraint.lifetimes_substLifetimes] at hα
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hα
      rw [← BC.LftCtx.addFrozen_substLifetimes]
      exact Finset.mem_image_of_mem ρ (hfz a ha)
    · intro τ' hτ'
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
      have := (ihop 0 (βs.map some)).1 σ hσ (hτs σ hσ)
      rwa [BC.LftCtx.addFrozen_substLifetimes,
        BC.Ty.substLifetimes_openBody] at this
    · have := (ihop 0 (βs.map some)).2 hτ
      rwa [BC.LftCtx.addFrozen_substLifetimes,
        BC.Ty.substLifetimes_openBody] at this

/-- **Deep frozenness ignores the layout annotations.** -/
theorem BCValueAllFrozenDeep.eraseLayout_iff :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx},
      BCValueAllFrozenDeep Γ τ.eraseLayout ↔ BCValueAllFrozenDeep Γ τ := by
  refine BC.Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intros; simp only [BC.Ty.eraseLayout]
  case var => intros; simp only [BC.Ty.eraseLayout]
  case symbolic => intros; simp only [BC.Ty.eraseLayout]
  case bot => intros; simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, List.forall_mem_map]
    exact forall₂_congr fun τ hτ => ih τ hτ
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, ihp, ihc]
  case shrBorrow =>
    intro α τ ih Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, ih]
  case mutLoan =>
    intro α τ ih Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, ih]
  case shrLoan =>
    intro α τ ih Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, ih]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, ihp, ihc, ihf]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, ihp, ihf]
  case box =>
    intro τ ih Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, ih]
  case adt =>
    intro T αs τs ih Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, List.forall_mem_map]
    exact and_congr_right fun _ => forall₂_congr fun τ hτ => ih τ hτ
  case cons =>
    intro T n τs υs _ ihυ Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, List.forall_mem_map]
    exact forall₂_congr fun υ hυ => ihυ υ hυ
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, ih₀, ih₁]
  case variants =>
    intro T τs V _ ihV Γ
    rw [BC.Ty.eraseLayout_variants]
    simp only [BCValueAllFrozenDeep]
    rw [BC.Variants.forall_mem_map_optMap]
    exact forall₂_congr fun υs hυs => forall₂_congr fun υ hυ => ihV υs hυs υ hυ
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ
    have hlft : (BC.Ty.fnPtr n C (τs.map BC.Ty.eraseLayout) τ.eraseLayout).lifetimes =
        (BC.Ty.fnPtr n C τs τ).lifetimes := by
      have := BC.Ty.lifetimes_eraseLayout_eq (.fnPtr n C τs τ)
      simpa only [BC.Ty.eraseLayout] using this
    simp only [BC.Ty.eraseLayout, BCValueAllFrozenDeep, hlft]
    constructor
    · rintro ⟨βs, C_o, hfr, hC, hfz, hτs, hτ⟩
      refine ⟨βs, C_o, hfr, hC, hfz, fun τ' hτ' => ?_, ?_⟩
      · exact ((ihop 0 (βs.map some)).1 τ' hτ').mp
          (by rw [BC.Ty.eraseLayout_openLft]; exact hτs _ (List.mem_map_of_mem hτ'))
      · exact ((ihop 0 (βs.map some)).2).mp (by rw [BC.Ty.eraseLayout_openLft]; exact hτ)
    · rintro ⟨βs, C_o, hfr, hC, hfz, hτs, hτ⟩
      refine ⟨βs, C_o, hfr, hC, hfz, fun x hx => ?_, ?_⟩
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hx
        rw [← BC.Ty.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).1 τ₀ hτ₀).mpr (hτs τ₀ hτ₀)
      · rw [← BC.Ty.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).2).mpr hτ

/-- `BCValueAllFrozenDeep` of a function pointer holds at every fresh choice of
    opening lifetimes. -/
theorem BCValueAllFrozenDeep.fnPtr_forall {Γ : BC.LftCtx} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Ty} {τ : BC.Ty}
    (h : BCValueAllFrozenDeep Γ (.fnPtr n C τs τ)) {βs' : List Lifetime}
    (hfr' : BC.Fresh n βs' (Γ.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes)) :
    BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (βs'.map some) 0 C) ∧
      (∀ α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.open (βs'.map some) 0 C),
        α ∈ (Γ.addFrozen βs').frozen) ∧
      (∀ τ' ∈ τs, BCValueAllFrozenDeep (Γ.addFrozen βs') (τ'.open (βs'.map some))) ∧
      BCValueAllFrozenDeep (Γ.addFrozen βs') (τ.open (βs'.map some)) := by
  simp only [BCValueAllFrozenDeep] at h
  obtain ⟨βs, C_o, hfr, hCo, hfz, hτs, hτ⟩ := h
  have hC := closed_of_eq_toVar hCo
  obtain ⟨ρ, hβ, hΓ, hCρ, hτsρ, hτρ⟩ := BC.fnPtr_fresh_swap_eraseLayout hfr hfr'
  have hctx : (Γ.addFrozen βs).substLifetimes ρ = Γ.addFrozen βs' := by
    rw [BC.LftCtx.addFrozen_substLifetimes, hΓ, hβ]
  -- `ρ` fixes the components up to their layout annotations, which are ignored
  have hopen : ∀ σ : BC.Ty, (σ.substLifetimes ρ).eraseLayout = σ.eraseLayout →
      BCValueAllFrozenDeep (Γ.addFrozen βs) (σ.open (βs.map some)) →
      BCValueAllFrozenDeep (Γ.addFrozen βs') (σ.open (βs'.map some)) := by
    intro σ hσ hv
    have := BCValueAllFrozenDeep.substLifetimes_perm ρ _ hv
    rw [hctx, BC.Ty.substLifetimes_openBody, hβ, ← BCValueAllFrozenDeep.eraseLayout_iff,
      BC.Ty.eraseLayout_openBody_congr _ hσ] at this
    exact (BCValueAllFrozenDeep.eraseLayout_iff _).mp this
  refine ⟨?_, ?_, fun τ' hτ' => hopen τ' (hτsρ τ' hτ') (hτs τ' hτ'), hopen τ hτρ hτ⟩
  · rw [← BC.fnPtr_fresh_swap_constraints hβ hCρ]
    exact BC.LftVarConstraint.closed_substLifetimes_iff.mpr hC
  · intro α hα
    rw [← BC.fnPtr_fresh_swap_constraints hβ hCρ,
      BC.LftVarConstraint.lifetimes_substLifetimes] at hα
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hα
    rw [← hctx]
    exact Finset.mem_image_of_mem ρ (hfz a ha)

/-- Deep frozen BC types remain frozen when the frozen set grows. -/
theorem BCValueAllFrozenDeep.mono_core :
    ∀ (τ : BC.Ty) {Γ Γ' : BC.LftCtx}, Γ.frozen ⊆ Γ'.frozen →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ' τ := by
  have hopt : ∀ {Γ Γ' : BC.LftCtx} {α : Option Lifetime}, Γ.frozen ⊆ Γ'.frozen →
      BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' α := by
    intro Γ Γ' α hΓΓ' hα
    rcases α with _ | a
    · exact hα.elim
    · exact hΓΓ' hα
  refine BC.Ty.induct_open (motive := fun τ => ∀ {Γ Γ' : BC.LftCtx}, Γ.frozen ⊆ Γ'.frozen →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ' τ) ?lit ?var ?mutBorrow ?mutLoan
    ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic
    ?ifThenElse ?variants
  case lit => intros; simp only [BCValueAllFrozenDeep]
  case var => intros; simp only [BCValueAllFrozenDeep]
  case bot => intros; simp only [BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BCValueAllFrozenDeep]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨ih₀ hΓΓ' h.1, ih₁ hΓΓ' h.2⟩
  case variants =>
    intro T τs V _ ihV Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact fun υs hυs υ hυ => ihV υs hυs υ hυ hΓΓ' (h υs hυs υ hυ)
  case tuple =>
    intro τs ihs Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact fun τ hmem => ihs τ hmem hΓΓ' (h τ hmem)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt hΓΓ' h.1, ihp hΓΓ' h.2.1, ihc hΓΓ' h.2.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt hΓΓ' h.1, hopt hΓΓ' h.2.1, ihp hΓΓ' h.2.2.1, ihc hΓΓ' h.2.2.2.1,
      ihf hΓΓ' h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt hΓΓ' h.1, hopt hΓΓ' h.2.1, ihp hΓΓ' h.2.2.1, ihf hΓΓ' h.2.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt hΓΓ' h.1, ih hΓΓ' h.2⟩
  case mutLoan =>
    intro α τ ih Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt hΓΓ' h.1, ih hΓΓ' h.2⟩
  case shrLoan =>
    intro α τ ih Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt hΓΓ' h.1, ih hΓΓ' h.2⟩
  case box =>
    intro τ ih Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ih hΓΓ' h
  case adt =>
    intro T αs τs ihs Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨fun α hα => hopt hΓΓ' (h.1 α hα), fun τ hτ => ihs τ hτ hΓΓ' (h.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact fun υ hυ => ihυ υ hυ hΓΓ' (h υ hυ)
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' hΓΓ' h
    obtain ⟨βs, hfr⟩ := BC.Fresh.exists
      (Γ.lifetimes ∪ Γ'.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes) n
    obtain ⟨hC, hfz, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono (by
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto))
    have hmono : (Γ.addFrozen βs).frozen ⊆ (Γ'.addFrozen βs).frozen := by
      intro x hx
      simp only [BC.LftCtx.addFrozen, Finset.mem_union] at hx ⊢
      exact hx.imp_left (fun h => hΓΓ' h)
    simp only [BCValueAllFrozenDeep]
    refine ⟨βs, _, hfr.mono (by
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto), (BC.LftVarConstraint.map_toFree_toVar_of_closed hC).symm,
      fun α hα => hmono (hfz α hα), fun τ' hτ' => ?_, ?_⟩
    · exact (ihop 0 (βs.map some)).1 τ' hτ' hmono (hτs τ' hτ')
    · exact (ihop 0 (βs.map some)).2 hmono hτ

theorem BCValueAllFrozenDeep.mono {Γ Γ' : BC.LftCtx} {τ : BC.Ty}
    (hΓΓ' : Γ.frozen ⊆ Γ'.frozen)
    (h : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ' τ :=
  BCValueAllFrozenDeep.mono_core τ hΓΓ' h


/-- A frozen-preserving lifetime map keeps the free view of a lifetime frozen. -/
theorem BC.LftFrozenOpt.toFree_mapFree {Γ : BC.LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (g α))
    {x : Option BC.LftVar} (hx : BC.LftFrozenOpt Γ (BC.LftVar.toFree? x)) :
    BC.LftFrozenOpt Γ (BC.LftVar.toFree? (BC.LftVar.mapFree g x)) := by
  rcases x with _ | (a | b)
  · exact hx.elim
  · simp only [BC.LftVar.mapFree, BC.LftVar.toFree?_ofOpt]
    exact hg (some a) hx
  · exact hx.elim

/-- **Deep frozenness along a lifetime map** sending `∅` to `∅` and frozen lifetimes
    to frozen lifetimes (the layout annotations, which `BCValueAllFrozenDeep` ignores,
    are mapped as well). The binder of a function pointer is opened at lifetimes fresh
    for both sides, on which the map is made the identity (`Lifetime.fixOn`). -/
theorem BCValueAllFrozenDeep.mapOpt {Γ : BC.LftCtx}
    {g : Option Lifetime → Option Lifetime} (hg0 : g none = none)
    (hg : ∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (g α)) :
    ∀ (τ : BC.Ty), BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.mapOptLifetimes g) := by
  suffices H : ∀ (τ : BC.Ty) (Γ : BC.LftCtx) (g : Option Lifetime → Option Lifetime),
      g none = none → (∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (g α)) →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ (τ.mapOptLifetimes g) from
    fun τ => H τ Γ g hg0 hg
  refine BC.Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intros; simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep]
  case var => intros; simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep]
  case bot => intros; simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
    exact ih σ hσ Γ g hg0 hg (h σ hσ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, ihp Γ g hg0 hg h.2.1, ihc Γ g hg0 hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case mutLoan =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case shrLoan =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, BC.LftFrozenOpt.toFree_mapFree hg h.2.1,
      ihp Γ g hg0 hg h.2.2.1, ihc Γ g hg0 hg h.2.2.2.1, ihf Γ g hg0 hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, BC.LftFrozenOpt.toFree_mapFree hg h.2.1,
      ihp Γ g hg0 hg h.2.2.1, ihf Γ g hg0 hg h.2.2.2⟩
  case box =>
    intro τ ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ih Γ g hg0 hg h
  case adt =>
    intro T αs τs ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact BC.LftFrozenOpt.toFree_mapFree hg (h.1 β hβ)
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ Γ g hg0 hg (h.2 σ hσ)
  case cons =>
    intro T n τs υs _ ihυ Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    intro υ hυ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
    exact ihυ σ hσ Γ g hg0 hg (h σ hσ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨ih₀ Γ g hg0 hg h.1, ih₁ Γ g hg0 hg h.2⟩
  case variants =>
    intro T τs V _ ihV Γ g hg0 hg h
    rw [BC.Ty.mapOptLifetimes_variants]
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact BC.Variants.forall_map_optMap_of
      (fun υs hυs υ hυ hf => ihV υs hυs υ hυ Γ g hg0 hg hf) h
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ g hg0 hg h
    obtain ⟨βs, hfr⟩ := BC.Fresh.exists (Γ.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).fullLifetimes ∪
      ((BC.Ty.fnPtr n C τs τ).mapOptLifetimes g).lifetimes) n
    obtain ⟨hC, hfz, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono ((Finset.union_subset_union subset_rfl
      (BC.Ty.lifetimes_subset_fullLifetimes _)).trans Finset.subset_union_left))
    have hfr' : BC.Fresh n βs (Γ.lifetimes ∪
        ((BC.Ty.fnPtr n C τs τ).mapOptLifetimes g).lifetimes) :=
      hfr.mono fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx
    obtain ⟨hlC, hlτs, hlτ⟩ := BC.Ty.fullLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (BC.Ty.fnPtr n C τs τ).fullLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' : ∀ α : Option Lifetime, BC.LftFrozenOpt (Γ.addFrozen βs) α →
        BC.LftFrozenOpt (Γ.addFrozen βs) (BC.Lifetime.fixOn βs g α) := by
      intro α hα
      rcases α with _ | b
      · exact hα.elim
      · by_cases hb : b ∈ βs
        · simp only [BC.Lifetime.fixOn, hb, if_true]
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr hb)
        · rw [BC.Lifetime.fixOn_of_not_mem g hb]
          have hbΓ : b ∈ Γ.frozen := by
            rcases Finset.mem_union.mp hα with h' | h'
            · exact h'
            · exact absurd (List.mem_toFinset.mp h') hb
          have := hg (some b) hbΓ
          rcases hgb : g (some b) with _ | c
          · rw [hgb] at this; exact this.elim
          · rw [hgb] at this; exact Finset.mem_union_left _ this
    have hg0' : BC.Lifetime.fixOn βs g none = none := hg0
    have hcomp : ∀ v : BC.Ty,
        (∀ x ∈ v.fullLifetimes, x ∈ (BC.Ty.fnPtr n C τs τ).fullLifetimes) →
        BCValueAllFrozenDeep (Γ.addFrozen βs)
          ((v.open (βs.map some)).mapOptLifetimes (BC.Lifetime.fixOn βs g)) →
        BCValueAllFrozenDeep (Γ.addFrozen βs)
          ((v.mapOptLifetimes g).open (βs.map some)) := by
      intro v hv hval
      have hfix := BC.Ty.mapOptLifetimes_fixOn g (τ := v)
        fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix]
      have h' := BC.Ty.mapOptLifetimes_openLft (BC.Lifetime.fixOn βs g) (βs.map some) v 0
      rw [BC.Lifetime.fixOn_map βs g] at h'
      rw [← h']
      exact hval
    have hCeq : BC.LftVarConstraint.open (βs.map some) 0 (BC.LftVarConstraint.mapFree g C) =
        BC.LftVarConstraint.mapFree (BC.Lifetime.fixOn βs g)
          (BC.LftVarConstraint.open (βs.map some) 0 C) := by
      rw [← BC.LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← BC.LftVarConstraint.mapFree_openBody _ (BC.Lifetime.fixOn_map βs g)]
    simp only [BC.Ty.mapOptLifetimes, BCValueAllFrozenDeep]
    refine ⟨βs, _, ?_, (BC.LftVarConstraint.map_toFree_toVar_of_closed ?_).symm, ?_, ?_, ?_⟩
    · simpa only [BC.Ty.mapOptLifetimes] using hfr'
    · rw [hCeq]
      exact BC.LftVarConstraint.LC_mapFree hC
    · intro α hα
      rw [hCeq, BC.LftVarConstraint.mem_lifetimes_iff] at hα
      obtain ⟨c, hc, hα⟩ := hα
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hend : ∀ e : Option BC.LftVar,
          (∀ a ∈ BC.LftVar.freeLifetimes e, a ∈ BC.LftVarConstraint.lifetimes
            (BC.LftVarConstraint.open (βs.map some) 0 C)) →
          α ∈ BC.LftVar.freeLifetimes (BC.LftVar.mapFree (BC.Lifetime.fixOn βs g) e) →
          α ∈ (Γ.addFrozen βs).frozen := by
        intro e he hαe
        rcases e with _ | (a | b)
        · exfalso
          simp only [BC.LftVar.mapFree] at hαe
          rw [hg0', BC.LftVar.ofOpt_none] at hαe
          simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hαe
        · have ha := hg' (some a) (hfz a (he a (by
            simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))
          simp only [BC.LftVar.mapFree] at hαe
          rcases hfa : BC.Lifetime.fixOn βs g (some a) with _ | x
          · rw [hfa] at ha; exact ha.elim
          · rw [hfa] at ha hαe
            simp [BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?] at hαe
            exact hαe ▸ ha
        · simp [BC.LftVar.mapFree, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hαe
      rcases hα with hα | hα
      · exact hend _ (fun a ha => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl ha⟩) hα
      · exact hend _ (fun a ha => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr ha⟩) hα
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact hcomp τ' (hlτs τ' hτ')
        ((ihop 0 (βs.map some)).1 τ' hτ' _ _ hg0' hg' (hτs τ' hτ'))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 _ _ hg0' hg' hτ)


/-- A deep-frozen lifetime of a type is free. -/
theorem BC.LftFrozenOpt.toFree_closed {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (h : BC.LftFrozenOpt Γ (BC.LftVar.toFree? α)) : BC.LftVar.ClosedIn [] α := by
  rcases α with _ | (a | b)
  · exact h.elim
  · simp [BC.LftVar.ClosedIn]
  · exact h.elim

/-- **A deep-frozen type is closed outside its layout annotations.** -/
theorem BCValueAllFrozenDeep.closed_eraseLayout :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ → τ.eraseLayout.ClosedIn [] := by
  refine BC.Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intros; simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
  case var => intros; simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
  case symbolic => intros; simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
  case bot => intros; simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn, BC.Tys.ClosedIn]
  case tuple =>
    intro τs ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn, BC.Tys.LC_iff, List.forall_mem_map]
    exact fun τ hτ => ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ih h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ihp h.2.2.1, ihc h.2.2.2.1,
      BC.LftFrozenOpt.toFree_closed h.2.1, ihf h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ihp h.2.2.1, BC.LftFrozenOpt.toFree_closed h.2.1,
      ihf h.2.2.2⟩
  case box =>
    intro τ ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
    exact ih h
  case adt =>
    intro T αs τs ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn, BC.Tys.LC_iff, List.forall_mem_map]
    exact ⟨fun α hα => BC.LftFrozenOpt.toFree_closed (h.1 α hα), fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn, BC.Tys.LC_iff, List.forall_mem_map]
    exact ⟨fun _ h' => by simp at h', fun υ hυ => ihυ υ hυ (h υ hυ)⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn]
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  case variants =>
    intro T τs V _ ihV Γ h
    simp only [BCValueAllFrozenDeep] at h
    rw [BC.Ty.eraseLayout_variants]
    simp only [BC.Ty.ClosedIn, BC.Variants.LC_iff]
    exact ⟨trivial, BC.Variants.forall_map_optMap_of (fun υs hυs υ hυ hf => ihV υs hυs υ hυ hf) h⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    simp only [BCValueAllFrozenDeep] at h
    obtain ⟨βs, C_o, hfr, hCo, -, hτs, hτ⟩ := h
    have hC := closed_of_eq_toVar hCo
    have hβ : (βs.map some).length = n := by simp [hfr.1]
    have hopen : ∀ v : BC.Ty, (v.open (βs.map some)).eraseLayout.ClosedIn [] →
        v.eraseLayout.ClosedIn [n] := by
      intro v hv
      rw [BC.Ty.eraseLayout_openLft] at hv
      exact BC.Ty.closedIn_of_openLft hβ _ [] hv
    simp only [BC.Ty.eraseLayout, BC.Ty.ClosedIn, BC.Tys.LC_iff, List.forall_mem_map]
    exact ⟨BC.LftVarConstraint.closedIn_of_openBody hfr.1 hC,
      fun τ' hτ' => hopen τ' ((ihop 0 (βs.map some)).1 τ' hτ' (hτs _ hτ')),
      hopen τ ((ihop 0 (βs.map some)).2 hτ)⟩

/-- Closing a deep-frozen type at `βs` and opening it back at `βs` keeps it
    deep-frozen (it only changes its layout annotations). -/
theorem BCValueAllFrozenDeep.openBody_closeBody {Γ : BC.LftCtx} {τ : BC.Ty}
    (βs : List BC.Lifetime) (h : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ ((τ.close βs).open (βs.map some)) := by
  have hc := BCValueAllFrozenDeep.closed_eraseLayout τ h
  rw [← BCValueAllFrozenDeep.eraseLayout_iff, BC.Ty.eraseLayout_openLft, BC.Ty.eraseLayout_closeLft]
  have := BC.Ty.openLft_closeLft βs τ.eraseLayout [] hc
  simp only [List.length_nil] at this
  rw [this, BCValueAllFrozenDeep.eraseLayout_iff]
  exact h

end BorrowCheck.LLBCA

end
