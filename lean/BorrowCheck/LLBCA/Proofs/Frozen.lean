module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.BC.Proofs.Frozen
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.BC.Proofs.Equivariance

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
    {α : Option BC.Lifetime} (h : BC.LftLiveOpt Γ α) : BC.LftLiveOpt Γ' α := by
  match α with
  | none => trivial
  | some α => exact hlive α h

theorem BC.Value.AllValidLifetimes.monoLive {Γ Γ' : BC.LftCtx}
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α) :
    ∀ {τ : BC.Value}, BC.Value.AllValidLifetimes Γ τ →
      BC.Value.AllValidLifetimes Γ' τ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry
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
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact ⟨fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (h.1 τ hτ),
              BC.Value.AllValidLifetimes.monoLive hlive h.2.1,
              BC.Value.AllValidLifetimes.monoLive hlive h.2.2⟩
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

/-- `BCValueAllFrozenDeep` is invariant under renaming along a permutation. -/
theorem BCValueAllFrozenDeep.substLifetimes_perm (ρ : Equiv.Perm Lifetime) :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ →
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
  refine BC.Value.induct_open (motive := fun τ => ∀ {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep (Γ.substLifetimes ρ) (τ.substLifetimes ρ)) ?lit ?var ?tuple ?mutBorrow
    ?shrBorrow ?mutLoan ?shrLoan ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic
    ?ifThenElse
  case lit => intros; simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  case var => intros; simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  case bot => intros; simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep, List.forall_mem_map] at h ⊢
    exact fun τ hτ => ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α p c ihp ihc Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, ih h.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case resBorrow =>
    intro α p β f ihp ihf Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨hopt h.1, hopt h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case box =>
    intro τ ih Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ih h
  case adt =>
    intro T αs τs ih Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep, List.forall_mem_map] at h ⊢
    exact ⟨fun α hα => hopt (h.1 α hα), fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep, List.forall_mem_map] at h ⊢
    exact fun υ hυ => ihυ υ hυ (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    simp only [BCValueAllFrozenDeep] at h
    obtain ⟨βs, hfr, hC, hfz, hτs, hτ⟩ := h
    have hfr' := BC.Fresh.substLifetimes_fnPtr ρ (τ := BC.Value.fnPtr n C τs τ) hfr
    simp only [BC.Value.substLifetimes] at hfr'
    simp only [BC.Value.substLifetimes, BCValueAllFrozenDeep]
    refine ⟨βs.map ρ, hfr', ?_, ?_, ?_, ?_⟩
    · change BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody ((βs.map ρ).map some)
        (BC.LftVarConstraint.substLifetimes ρ C))
      rw [← BC.LftVarConstraint.substLifetimes_openBody' ρ βs C]
      exact BC.LftVarConstraint.closed_substLifetimes_iff.mpr hC
    · intro α hα
      change α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.openBody ((βs.map ρ).map some)
        (BC.LftVarConstraint.substLifetimes ρ C)) at hα
      rw [← BC.LftVarConstraint.substLifetimes_openBody' ρ βs C,
        BC.LftVarConstraint.lifetimes_substLifetimes] at hα
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hα
      rw [← BC.LftCtx.addFrozen_substLifetimes]
      exact Finset.mem_image_of_mem ρ (hfz a ha)
    · intro τ' hτ'
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
      have := (ihop 0 (βs.map some)).1 σ hσ (hτs σ hσ)
      rwa [BC.LftCtx.addFrozen_substLifetimes, ← BC.Value.openBody,
        BC.Value.substLifetimes_openBody] at this
    · have := (ihop 0 (βs.map some)).2 hτ
      rwa [BC.LftCtx.addFrozen_substLifetimes, ← BC.Value.openBody,
        BC.Value.substLifetimes_openBody] at this

/-- `BCValueAllFrozenDeep` of a function pointer holds at every fresh choice of
    opening lifetimes. -/
theorem BCValueAllFrozenDeep.fnPtr_forall {Γ : BC.LftCtx} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value}
    (h : BCValueAllFrozenDeep Γ (.fnPtr n C τs τ)) {βs' : List Lifetime}
    (hfr' : BC.Fresh n βs' (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes)) :
    BC.LftVarConstraint.Closed (BC.LftVarConstraint.openBody (βs'.map some) C) ∧
      (∀ α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.openBody (βs'.map some) C),
        α ∈ (Γ.addFrozen βs').frozen) ∧
      (∀ τ' ∈ τs, BCValueAllFrozenDeep (Γ.addFrozen βs') (τ'.openBody (βs'.map some))) ∧
      BCValueAllFrozenDeep (Γ.addFrozen βs') (τ.openBody (βs'.map some)) := by
  simp only [BCValueAllFrozenDeep] at h
  obtain ⟨βs, hfr, hC, hfz, hτs, hτ⟩ := h
  obtain ⟨ρ, hβ, hΓ, hCρ, hτsρ, hτρ⟩ := BC.fnPtr_fresh_swap hfr hfr'
  have hctx : (Γ.addFrozen βs).substLifetimes ρ = Γ.addFrozen βs' := by
    rw [BC.LftCtx.addFrozen_substLifetimes, hΓ, hβ]
  have hopen : ∀ σ : BC.Value, σ.substLifetimes ρ = σ →
      (σ.openBody (βs.map some)).substLifetimes ρ = σ.openBody (βs'.map some) := by
    intro σ hσ
    rw [BC.Value.substLifetimes_openBody, hσ, hβ]
  refine ⟨?_, ?_, fun τ' hτ' => ?_, ?_⟩
  · rw [← BC.fnPtr_fresh_swap_constraints hβ hCρ]
    exact BC.LftVarConstraint.closed_substLifetimes_iff.mpr hC
  · intro α hα
    rw [← BC.fnPtr_fresh_swap_constraints hβ hCρ,
      BC.LftVarConstraint.lifetimes_substLifetimes] at hα
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hα
    rw [← hctx]
    exact Finset.mem_image_of_mem ρ (hfz a ha)
  · have := BCValueAllFrozenDeep.substLifetimes_perm ρ _ (hτs τ' hτ')
    rwa [hctx, hopen τ' (hτsρ τ' hτ')] at this
  · have := BCValueAllFrozenDeep.substLifetimes_perm ρ _ hτ
    rwa [hctx, hopen τ hτρ] at this

end BorrowCheck.LLBCA

end
