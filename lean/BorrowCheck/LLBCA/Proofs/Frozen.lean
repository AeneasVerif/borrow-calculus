module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.BC.Proofs.Frozen
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.DocGen.Attr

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
  | .deadMutBorrow _ _ _ _ _ => True
  | .virtualMutLoan _ _ v _ _ => v.MutLoansLive Γ
  | .cyclicMutLoan _ _ _ _ _ _ => True
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => v.MutLoansLive Γ
  | .fakeMutLoan _ v => v.MutLoansLive Γ
  | .shrLoan _ _ _ v => v.MutLoansLive Γ
  | .shrBorrow _ _ _ _ _ => True
  | .deadShrBorrow _ _ _ => True
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.MutLoansLive Γ
  | .resBorrow _ _ _ _ _ _ _ _ _ _ => True
  | .activatedResLoan _ _ _ _ _ v => v.MutLoansLive Γ
  | .activatedResBorrow _ _ _ _ v => v.MutLoansLive Γ
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.MutLoansLive Γ
  | .cyclicResBorrow _ _ _ _ _ _ _ _ => True
  | .box v => v.MutLoansLive Γ
  | .adt _ _ _ _ _ vs => Values.MutLoansLive Γ vs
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
    {α : Option Lifetime} (h : BC.LftLiveOpt Γ α) : BC.LftLiveOpt Γ' α := by
  cases α with
  | none => trivial
  | some α => exact hlive α h

theorem BC.Value.AllValidLifetimes.monoLive {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α) :
    ∀ {τ : BC.Value}, BC.Value.AllValidLifetimes Γ τ →
      BC.Value.AllValidLifetimes Γ' τ := by
  intro τ h
  have key : ∀ n (τ : BC.Value), sizeOf τ < n →
      BC.Value.AllValidLifetimes Γ τ → BC.Value.AllValidLifetimes Γ' τ := by
    intro n
    induction n with
    | zero =>
        intro τ hsize
        omega
    | succ n ih =>
        intro τ hsize h
        cases τ with
        | lit => trivial
        | symbolic s l => trivial
        | ifThenElse s τ₀ τ₁ =>
            exact ⟨ih τ₀ (by simp at hsize; omega) h.1,
              ih τ₁ (by simp at hsize; omega) h.2⟩
        | var => trivial
        | tuple τs =>
            have listKey : ∀ τs : List BC.Value,
                BC.Values.AllValidLifetimes Γ τs →
                sizeOf (BC.Value.tuple τs) < n + 1 →
                BC.Values.AllValidLifetimes Γ' τs := by
              intro τs
              induction τs with
              | nil =>
                  intro hall hsize
                  trivial
              | cons τ τs ihTail =>
                  intro hall hsize
                  exact ⟨ih τ (by simp at hsize; omega) hall.1,
                    ihTail hall.2 (by simp at hsize ⊢; omega)⟩
            exact listKey τs h hsize
        | mutBorrow α τ_p τ_c =>
            cases α with
            | none =>
                exact ⟨trivial,
                  ih τ_p (by simp_all; omega) h.2.1,
                  ih τ_c (by simp_all; omega) h.2.2⟩
            | some α =>
                exact ⟨hlive α h.1,
                  ih τ_p (by simp_all; omega) h.2.1,
                  ih τ_c (by simp_all; omega) h.2.2⟩
        | shrBorrow α τ =>
            cases α with
            | none =>
                exact ⟨trivial, ih τ (by simp_all; omega) h.2⟩
            | some α =>
                exact ⟨hlive α h.1,
                  ih τ (by simp_all; omega) h.2⟩
        | mutLoan α τ =>
            cases α with
            | none =>
                exact ⟨trivial, ih τ (by simp_all; omega) h.2⟩
            | some α =>
                exact ⟨hlive α h.1,
                  ih τ (by simp_all; omega) h.2⟩
        | shrLoan α τ =>
            cases α with
            | none =>
                exact ⟨trivial, ih τ (by simp_all; omega) h.2⟩
            | some α =>
                exact ⟨hlive α h.1,
                  ih τ (by simp_all; omega) h.2⟩
        | box τ =>
            exact ih τ (by simp_all; omega) h
        | resLoan α τ_p τ_c β τ_f =>
            exact ⟨liveOpt_mono hlive h.1, liveOpt_mono hlive h.2.1,
              ih τ_p (by simp at hsize; omega) h.2.2.1,
              ih τ_c (by simp at hsize; omega) h.2.2.2.1,
              ih τ_f (by simp at hsize; omega) h.2.2.2.2⟩
        | resBorrow α τ_p β τ_f =>
            exact ⟨liveOpt_mono hlive h.1, liveOpt_mono hlive h.2.1,
              ih τ_p (by simp at hsize; omega) h.2.2.1,
              ih τ_f (by simp at hsize; omega) h.2.2.2⟩
        | bot => trivial
        | adt T αs τs =>
            have hvals : ∀ τs : List BC.Value,
                BC.Values.AllValidLifetimes Γ τs → sizeOf τs < n →
                BC.Values.AllValidLifetimes Γ' τs := by
              intro τs
              induction τs with
              | nil => intro _ _; trivial
              | cons τ τs ihTail =>
                  intro hall hsizeList
                  exact ⟨ih τ (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            refine ⟨fun α hα => ?_, hvals τs h.2 (by simp at hsize ⊢; omega)⟩
            cases α with
            | none => trivial
            | some α => exact hlive α (h.1 (some α) hα)
        | cons T m τs υs =>
            have hvals : ∀ τs : List BC.Value,
                BC.Values.AllValidLifetimes Γ τs → sizeOf τs < n →
                BC.Values.AllValidLifetimes Γ' τs := by
              intro τs
              induction τs with
              | nil => intro _ _; trivial
              | cons τ τs ihTail =>
                  intro hall hsizeList
                  exact ⟨ih τ (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            exact hvals υs h (by simp at hsize ⊢; omega)
        | fnPtr τs τ =>
            have hvals : ∀ τs : List BC.Value,
                BC.Values.AllValidLifetimes Γ τs → sizeOf τs < n →
                BC.Values.AllValidLifetimes Γ' τs := by
              intro τs
              induction τs with
              | nil => intro _ _; trivial
              | cons τ τs ihTail =>
                  intro hall hsizeList
                  exact ⟨ih τ (by simp at hsizeList; omega) hall.1,
                    ihTail hall.2 (by simp at hsizeList ⊢; omega)⟩
            exact ⟨hvals τs h.1 (by simp at hsize ⊢; omega),
              ih τ (by simp at hsize; omega) h.2⟩
  exact key (sizeOf τ + 1) τ (Nat.lt_succ_self _) h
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
              BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2⟩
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
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive
                (h.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            refine ⟨hlive α₀ h.1, ?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2.1,
              ih v (by
                simp [Value.mutBorrow.sizeOf_spec] at hsize ⊢
                omega) h.2.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.2.1
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            refine ⟨?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            refine ⟨?_, fun γ hγ => liveOpt_mono hlive (h.2.1 γ hγ),
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive
                (h.2.2.2 τ hτ)⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            refine ⟨?_, fun γ hγ => liveOpt_mono hlive (h.2.1 γ hγ),
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2.2.2.1,
              ih v (by
                simp [Value.cyclicMutBorrow.sizeOf_spec] at hsize ⊢
                omega) h.2.2.2.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact hlive β h.1
        | virtualMutLoan α₀ α v τ_f τs =>
            exact ⟨hlive α₀ h.1, hlive α h.2.1,
              ih v (by
                simp [Value.virtualMutLoan.sizeOf_spec] at hsize ⊢
                omega) h.2.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive
                (h.2.2.2.2 τ hτ)⟩
        | fakeMutLoan α v =>
            refine ⟨?_, ih v (by
              simp [Value.fakeMutLoan.sizeOf_spec] at hsize ⊢
              omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | shrLoan vis ℓ α v =>
            refine ⟨?_, ih v (by
              simp [Value.shrLoan.sizeOf_spec] at hsize ⊢
              omega) h.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | shrBorrow ℓ α₀ τ₀ α τ =>
            refine ⟨hlive α₀ h.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.1, ?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.2.2.1
        | deadShrBorrow α τ₀ τ =>
            refine ⟨?_, BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | box v =>
            exact ih v (by
              simp [Value.box.sizeOf_spec] at hsize ⊢
              omega) h
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            obtain ⟨ha₀, ha, hb₀, hb, hc, hp, hf, hs⟩ := h
            exact ⟨hlive α₀ ha₀, liveOpt_mono hlive ha, hlive β₀ hb₀,
              liveOpt_mono hlive hb, ih v_c (by simp at hsize; omega) hc,
              BC.Value.AllValidLifetimes.monoLive hlive hp,
              BC.Value.AllValidLifetimes.monoLive hlive hf,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (hs τ hτ)⟩
        | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            obtain ⟨ha₀, ha, hb₀, hb, hp, hf₀, hf, hs⟩ := h
            exact ⟨hlive α₀ ha₀, hlive α ha, hlive β₀ hb₀,
              liveOpt_mono hlive hb, BC.Value.AllValidLifetimes.monoLive hlive hp,
              BC.Value.AllValidLifetimes.monoLive hlive hf₀,
              BC.Value.AllValidLifetimes.monoLive hlive hf,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (hs τ hτ)⟩
        | activatedResLoan α τ_p τ_c β τ_f v_l =>
            obtain ⟨ha, hb, hv, hp, hc, hf⟩ := h
            exact ⟨liveOpt_mono hlive ha, liveOpt_mono hlive hb,
              ih v_l (by simp at hsize; omega) hv,
              BC.Value.AllValidLifetimes.monoLive hlive hp,
              BC.Value.AllValidLifetimes.monoLive hlive hc,
              BC.Value.AllValidLifetimes.monoLive hlive hf⟩
        | activatedResBorrow α τ_p β τ_f v_b =>
            obtain ⟨ha, hb, hv, hp, hf⟩ := h
            exact ⟨liveOpt_mono hlive ha, liveOpt_mono hlive hb,
              ih v_b (by simp at hsize; omega) hv,
              BC.Value.AllValidLifetimes.monoLive hlive hp,
              BC.Value.AllValidLifetimes.monoLive hlive hf⟩
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            obtain ⟨hb₀, hb, hA, hc, hf, hs⟩ := h
            exact ⟨hlive β₀ hb₀, hlive β hb, fun γ hγ => liveOpt_mono hlive (hA γ hγ),
              ih v_c (by simp at hsize; omega) hc,
              BC.Value.AllValidLifetimes.monoLive hlive hf,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (hs τ hτ)⟩
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            obtain ⟨hb₀, hb, hA, hf₀, hf, hp, hs⟩ := h
            exact ⟨hlive β₀ hb₀, liveOpt_mono hlive hb,
              fun γ hγ => liveOpt_mono hlive (hA γ hγ),
              BC.Value.AllValidLifetimes.monoLive hlive hf₀,
              BC.Value.AllValidLifetimes.monoLive hlive hf,
              BC.Value.AllValidLifetimes.monoLive hlive hp,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (hs τ hτ)⟩
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ih v (by
                  simp [Value.bot.sizeOf_spec] at hsize ⊢
                  omega) h
        | fnPtr f αs τs τ_fn =>
            refine ⟨fun α hα => ?_,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (h.2.1 τ hτ),
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α (h.1 (some α) hα)
        | adt T n? cns αs τs vs =>
            have hlft : ∀ γs : List (Option Lifetime),
                (∀ α ∈ γs, BC.LftLiveOpt Γ α) →
                ∀ α ∈ γs, BC.LftLiveOpt Γ' α := by
              intro γs hall α hα
              cases α with
              | none => trivial
              | some α => exact hlive α (hall (some α) hα)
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
            | none => exact hvals vs h (by simp at hsize ⊢; omega)
            | some αs =>
                exact ⟨hlft αs h.1,
                  fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (h.2.1 τ hτ),
                  hvals vs h.2.2 (by simp at hsize ⊢; omega)⟩
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

/-- **`frozen_lifetimes` is monotone in the frozen set.** -/
theorem BC.Value.FrozenLifetimes.mono {Γ Γ' : BC.LftCtx}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) {τ : BC.Value}
    (h : BC.Value.FrozenLifetimes Γ τ) :
    BC.Value.FrozenLifetimes Γ' τ :=
  BC.Value.AllValidLifetimes.monoLive (fun _ hα => hfrozen hα) h

/-- The LLBCα counterpart of `BC.Value.FrozenLifetimes.mono`. -/
theorem Value.FrozenLifetimes.mono {Γ Γ' : BC.LftCtx}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) {v : Value}
    (h : Value.FrozenLifetimes Γ v) :
    Value.FrozenLifetimes Γ' v :=
  Value.AllValidLifetimes.monoLive (fun _ hα => hfrozen hα) h

/-- **The *outer frames are frozen* invariant is monotone in the frozen set.**
    `Reorg-FreshLifetime` and `Reorg-AddConstraint` leave `Ω` untouched and only
    grow `Γ`; neither shrinks `Γ.frozen`, so the invariant survives
    (`doc/Proofs/llbca.typ`, § Environments). -/
theorem Env.OuterFramesFrozen.mono {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (h : Env.OuterFramesFrozen Γ Ω) :
    Env.OuterFramesFrozen Γ' Ω :=
  fun p hp =>
    Value.FrozenLifetimes.mono hfrozen (h p hp)

/-- **The invariant transports across a replacement of the current frame.**
    `Reorg-Subtype`'s retargeting rewrites the current frame only
    (`Env.exists_retargeted`), and the outer frames are carried through
    unchanged, so the invariant holds of the rebuilt environment as soon as it
    held of the original. -/
theorem Env.OuterFramesFrozen.withCurFrame {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) (bl : List (Binder × Value)) :
    Env.OuterFramesFrozen Γ (Ω.withCurFrame bl) := by
  intro p hp
  exact h p (by rwa [Env.outFrames_bindings_withCurFrame] at hp)

/-- **The invariant transports across an update of a current-frame binding.**
    Writing through a place evaluated from a source-level variable can only
    reach the current frame (`Place-Base` looks the variable up in
    `Env.curFrame`), so the outer frames are untouched. -/
theorem Env.OuterFramesFrozen.update_of_lt {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {v : Value} (h : Env.OuterFramesFrozen Γ Ω)
    (hlt : i < Ω.curFrame.bindings.length) :
    Env.OuterFramesFrozen Γ (Ω.update i v) := by
  intro p hp
  exact h p (by rwa [Env.outFrames_bindings_update_of_lt Ω i v hlt] at hp)


/-- **The invariant transports across an update of a single binding.**
    A binding of an outer frame may only be overwritten by a value that is
    itself frozen; the hypothesis is discharged per rule, and for every
    lifetime-ending rule it is either structural — the rule rebuilds the value
    out of frozen components and empty lifetimes — or vacuous, because the
    rule's `dead(α)` premise contradicts the frozenness of the value it fires
    on. -/
theorem Env.OuterFramesFrozen.update {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {root new : Value} (h : Env.OuterFramesFrozen Γ Ω)
    (hlook : Ω.lookup i = some root)
    (hnew : Value.FrozenLifetimes Γ root → Value.FrozenLifetimes Γ new) :
    Env.OuterFramesFrozen Γ (Ω.update i new) := by
  intro p hp
  rcases Env.mem_outFrames_bindings_update Ω i new p hp with hp | ⟨hv, w, hmem, hlook'⟩
  · exact h p hp
  · have hw : w = root := Option.some.inj (hlook'.symm.trans hlook)
    subst hw
    rw [hv]
    exact hnew (h (p.1, w) hmem)

/-- Pushing an anonymous binding is a current-frame operation. -/
theorem Env.OuterFramesFrozen.pushAnon {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) (v : Value) :
    Env.OuterFramesFrozen Γ (Ω.pushAnon v) := h


end BorrowCheck.LLBCA

end
