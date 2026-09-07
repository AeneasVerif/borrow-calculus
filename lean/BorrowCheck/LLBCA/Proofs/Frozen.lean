module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.BC.Proofs.Frozen
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

/-!
# Frozen and mut-loan-live LLBCα values

These predicates have **no counterpart in `doc/Proofs/llbca.typ`** (LLBCα audit
MINOR-8): they exist only to state and prove the simulation lemmas under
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
  | .lit _ => True
  | .var _ v => v.MutLoansLive Γ
  | .tuple vs => Values.MutLoansLive Γ vs
  | .mutLoan _ _ _ α _ _ => BC.LftLive Γ α
  | .mutBorrow _ _ _ _ v => v.MutLoansLive Γ
  | .deadMutBorrow _ _ _ none => True
  | .deadMutBorrow _ _ _ (some v) => v.MutLoansLive Γ
  | .virtualMutLoan _ _ v _ _ => v.MutLoansLive Γ
  | .cyclicMutLoan _ _ _ _ _ => True
  | .cyclicMutBorrow _ _ _ _ v => v.MutLoansLive Γ
  | .fakeMutLoan _ v => v.MutLoansLive Γ
  | .shrLoan _ _ _ v => v.MutLoansLive Γ
  | .shrBorrow _ _ _ _ _ _ => True
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some v) => v.MutLoansLive Γ
  | .box v => v.MutLoansLive Γ
  | .adt _ _ _ _ _ vs => Values.MutLoansLive Γ vs
  | .bot none _ => True
  | .bot (some v) _ => v.MutLoansLive Γ

def Values.MutLoansLive (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.MutLoansLive Γ ∧ Values.MutLoansLive Γ vs
end

/-! ### Frozen values hidden by type variables -/

/-- Every lifetime in a BC type is concrete and frozen. Bottom annotations are
    layout-only witnesses, so their lifetimes are ignored, exactly as in
    `BC.Value.AllFrozen`, `BC.Value.AllValidLifetimes` and `Value.noLifetimeFor`. -/
def BCValueAllFrozenDeep (Γ : BC.LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .mutBorrow α τ_p τ_c =>
      BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c
  | .shrBorrow α τ =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .mutLoan α τ =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .shrLoan α τ =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .box τ => BCValueAllFrozenDeep Γ τ
  | .adt _ αs τs =>
      (∀ α ∈ αs, BC.LftFrozenOpt Γ α) ∧ (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ)
  | .cons _ _ αs τs υs =>
      (∀ α ∈ αs, BC.LftFrozenOpt Γ α) ∧ (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) ∧
      (∀ υ ∈ υs, BCValueAllFrozenDeep Γ υ)
  | .bot _ => True

mutual
/-- Every lifetime anywhere in an LLBCα value is concrete and frozen. The BC
    type carried by a bottom is a layout-only witness, so its lifetimes are
    ignored: `EndValue-Bottom-None` and `EndValue-Bottom-Some` may replace that
    annotation by any compatible type. -/
@[typst "pvaluefrozen" [true, true]]
def Value.Frozen (Γ : BC.LftCtx) : Value → Prop
  | .lit _ => True
  | .var _ v => v.Frozen Γ
  | .tuple vs => Values.Frozen Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧
      BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .mutBorrow _ α₀ α τ_p v =>
      α₀ ∈ Γ.frozen ∧ BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p ∧ v.Frozen Γ
  | .deadMutBorrow α τ_p τ_c none =>
      BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c
  | .deadMutBorrow α τ_p τ_c (some v) =>
      BC.LftFrozenOpt Γ α ∧
      BCValueAllFrozenDeep Γ τ_p ∧
      BCValueAllFrozenDeep Γ τ_c ∧ v.Frozen Γ
  | .cyclicMutLoan _ _ _ _ _ =>
      -- A cyclic mutable loan is never frozen. This mirrors the *derived* fact
      -- that a cyclic mutable borrow is never frozen in a well-formed value (its
      -- retained lifetime is dead, and `LftFrozenOpt Γ none = False`), and it is
      -- what `EnvWrite.endWrite_preserves` needs at the write that dissolves a
      -- broken cycle: for a *visible* cyclic mutable loan the obligation
      -- `old.Frozen → new.Frozen` is otherwise not dischargeable, because
      -- `Value.Frozen` is not preserved by `Subtype`.
      False
  | .cyclicMutBorrow _ β τ_p τ_c v =>
      BC.LftFrozenOpt Γ β ∧
      BCValueAllFrozenDeep Γ τ_p ∧ BCValueAllFrozenDeep Γ τ_c ∧ v.Frozen Γ
  | .virtualMutLoan α₀ α v τ_f τs =>
      α₀ ∈ Γ.frozen ∧ α ∈ Γ.frozen ∧ v.Frozen Γ ∧
      BCValueAllFrozenDeep Γ τ_f ∧
      ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ
  | .fakeMutLoan α v =>
      BC.LftFrozenOpt Γ α ∧ v.Frozen Γ
  | .shrLoan _ _ α v =>
      BC.LftFrozenOpt Γ α ∧ v.Frozen Γ
  | .shrBorrow _ _ α₀ τ₀ α τ =>
      α₀ ∈ Γ.frozen ∧ BCValueAllFrozenDeep Γ τ₀ ∧
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .deadShrBorrow α τ none =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ
  | .deadShrBorrow α τ (some v) =>
      BC.LftFrozenOpt Γ α ∧ BCValueAllFrozenDeep Γ τ ∧ v.Frozen Γ
  | .box v => v.Frozen Γ
  | .adt _ _ _ αs τs vs =>
      (∀ α ∈ αs, BC.LftFrozenOpt Γ α) ∧
      (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) ∧
      Values.Frozen Γ vs
  | .bot none _ => True
  | .bot (some v) _ => v.Frozen Γ

def Values.Frozen (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.Frozen Γ ∧ Values.Frozen Γ vs
end

/-! ### Monotonicity of `AllValidLifetimes` in the live set

`Value.AllValidLifetimes` only ever inspects `Γ.live`, so growing the live set
preserves it. This is what makes `Value.FrozenLifetimes` — which is
`Value.AllValidLifetimes` at `Γ[live := Γ.frozen]`
(`doc/Proofs/llbca.typ`, § Environments) — monotone in `Γ.frozen`, and hence
preserved by every reorganization step that only grows the lifetime context. -/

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
        | cons T m αs τs υs =>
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
            refine ⟨fun α hα => ?_,
              hvals τs h.2.1 (by simp at hsize ⊢; omega),
              hvals υs h.2.2 (by simp at hsize ⊢; omega)⟩
            cases α with
            | none => trivial
            | some α => exact hlive α (h.1 (some α) hα)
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
        | mutBorrow ℓ α₀ α τ_p v =>
            refine ⟨hlive α₀ h.1, ?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
              ih v (by
                simp [Value.mutBorrow.sizeOf_spec] at hsize ⊢
                omega) h.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.2.1
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none =>
                refine ⟨?_,
                  BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
                  BC.Value.AllValidLifetimes.monoLive hlive h.2.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
            | some v =>
                refine ⟨?_,
                  BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
                  BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
                  ih v (by
                    simp [Value.deadMutBorrow.sizeOf_spec] at hsize ⊢
                    omega) h.2.2.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
        | cyclicMutLoan vis ℓ α τ_f τs =>
            refine ⟨?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive
                (h.2.2 τ hτ)⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.1
        | cyclicMutBorrow ℓ β τ_p τ_c v =>
            refine ⟨?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.1,
              ih v (by
                simp [Value.cyclicMutBorrow.sizeOf_spec] at hsize ⊢
                omega) h.2.2.2⟩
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
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            refine ⟨hlive α₀ h.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.1, ?_,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2.2⟩
            cases α with
            | none => trivial
            | some α => exact hlive α h.2.2.1
        | deadShrBorrow α τ inner =>
            cases inner with
            | none =>
                refine ⟨?_, BC.Value.AllValidLifetimes.monoLive hlive h.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
            | some v =>
                refine ⟨?_, BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
                  ih v (by
                    simp [Value.deadShrBorrow.sizeOf_spec] at hsize ⊢
                    omega) h.2.2⟩
                cases α with
                | none => trivial
                | some α => exact hlive α h.1
        | box v =>
            exact ih v (by
              simp [Value.box.sizeOf_spec] at hsize ⊢
              omega) h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ih v (by
                  simp [Value.bot.sizeOf_spec] at hsize ⊢
                  omega) h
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
    ⟨Value.FrozenLifetimes.mono hfrozen (h p hp).1,
      BC.Value.FrozenLifetimes.mono hfrozen (h p hp).2⟩

/-- **The invariant transports across a replacement of the current frame.**
    `Reorg-Subtype`'s retargeting rewrites the current frame only
    (`Env.exists_retargeted`), and the outer frames are carried through
    unchanged, so the invariant holds of the rebuilt environment as soon as it
    held of the original. -/
theorem Env.OuterFramesFrozen.withCurFrame {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) (bl : List (TypedBinder × Value)) :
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
    refine ⟨?_, (h (p.1, w) hmem).2⟩
    rw [hv]
    exact hnew (h (p.1, w) hmem).1

/-- Pushing an anonymous binding is a current-frame operation. -/
theorem Env.OuterFramesFrozen.pushAnon {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) (τ : BC.Value) (v : Value) :
    Env.OuterFramesFrozen Γ (Ω.pushAnon τ v) := h


end BorrowCheck.LLBCA

end
