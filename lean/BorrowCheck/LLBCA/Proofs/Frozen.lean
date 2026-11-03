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
  | .adt _ _ _ _ _ vs _ _ => Values.MutLoansLive Γ vs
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
      BC.Value.AllValidLifetimes Γ' τ :=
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
        | adt T n? cns αs τs vs ηs =>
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
            | none =>
                exact ⟨hvals vs h.1 (by simp at hsize ⊢; omega), fun η hη => hlive η (h.2 η hη)⟩
            | some αs =>
                exact ⟨hlft αs h.1,
                  fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (h.2.1 τ hτ),
                  hvals vs h.2.2.1 (by simp at hsize ⊢; omega),
                  fun η hη => hlive η (h.2.2.2.1 η hη),
                  fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (h.2.2.2.2 τ hτ)⟩
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

/-- **`frozen_lifetimes` is monotone in the frozen set.** -/
theorem BC.Value.FrozenLifetimes.mono {Γ Γ' : BC.LftCtx}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) {τ : BC.Value}
    (h : BC.Value.FrozenLifetimes Γ τ) :
    BC.Value.FrozenLifetimes Γ' τ :=
  BC.Value.AllValidLifetimes.monoLive (fun _ hα => hfrozen hα) h

/-- The LLBCα counterpart of `BC.Value.FrozenLifetimes.mono`. -/
theorem Value.FrozenLifetimes.mono {Γ Γ' : LftCtx}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hhidden : Γ.hidden ⊆ Γ'.hidden) {v : Value}
    (h : Value.FrozenLifetimes Γ v) :
    Value.FrozenLifetimes Γ' v :=
  Value.AllValidLifetimes.monoLive (fun _ hα => Finset.union_subset_union hfrozen hhidden hα) h

/-! ### The framing rule (`doc/Proofs/llbca.typ`, § Environments) -/

/-- `inits_frozen(Γ, X, v)` is monotone in the frozen set and in `X`. -/
theorem Value.InitsFrozen.mono {Γ Γ' : BC.LftCtx} {X X' : Finset Lifetime}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hX : X ⊆ X') {v : Value}
    (h : v.InitsFrozen Γ X) : v.InitsFrozen Γ' X' := by
  induction h with
  | lit hv => exact .lit hv
  | var hv => exact .var hv
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | deadMutBorrow hv => exact .deadMutBorrow hv
  | deadShrBorrow hv => exact .deadShrBorrow hv
  | cyclicMutLoan hv => exact .cyclicMutLoan hv
  | cyclicMutBorrow hv => exact .cyclicMutBorrow hv
  | cyclicResBorrow hv => exact .cyclicResBorrow hv
  | activatedResBorrow hv => exact .activatedResBorrow hv
  | adtFolded hv => exact .adtFolded hv
  | tuple hv _ ih => exact .tuple hv ih
  | adt hv _ ih => exact .adt hv ih
  | box hv _ ih => exact .box hv ih
  | fakeMutLoan hv _ ih => exact .fakeMutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | ifThenElse hv _ ih => exact .ifThenElse hv ih
  | mutBorrow hv hα _ ih =>
      exact .mutBorrow hv (hα.imp (fun h => hfrozen h) (fun h => ⟨h.1, hX h.2⟩)) ih
  | shrBorrow hv hα => exact .shrBorrow hv (hα.imp id (fun h => hfrozen h))
  | mutLoan hv hα => exact .mutLoan hv (hfrozen hα)
  | virtualMutLoan hv hα => exact .virtualMutLoan hv (hfrozen hα)
  | resBorrow hv hα hβ => exact .resBorrow hv (hfrozen hα) (hfrozen hβ)
  | activatedResLoan hv => exact .activatedResLoan hv
  | resLoan hv hα hβ _ ih => exact .resLoan hv (hfrozen hα) (hfrozen hβ) ih
  | cyclicResLoan hv hβ => exact .cyclicResLoan hv (hfrozen hβ)

/-- `lists(Ω)` is the union of the `lists(v)` of the bindings of `Ω`. -/
theorem Env.mem_hiddenLists {Ω : Env} {η : Lifetime} :
    η ∈ Ω.hiddenLists ↔ ∃ p ∈ Ω.bindings, η ∈ p.2.hiddenLists := by
  unfold Env.hiddenLists
  induction Ω.bindings with
  | nil => simp
  | cons p ps ih => simp [List.foldr_cons, ih]

/-- **The framing rule only reads the outer named bindings, `Γ.frozen` and the set
    `hidden(Γ) ∖ lists(Ω)`.** It transports to any environment whose outer named bindings
    are bindings of the original one, as long as `frozen` and `hidden(Γ) ∖ lists(Ω)` do not
    shrink. -/
theorem Env.OuterFramesViewFrozen.of_subset {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesViewFrozen Γ Ω)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ'.hidden \ Ω'.hiddenLists)
    (hout : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.outFrames.bindings →
      (.named x, v) ∈ Ω.outFrames.bindings) :
    Env.OuterFramesViewFrozen Γ' Ω' := by
  intro x v hmem
  obtain ⟨hview, hinits⟩ := h x v (hout x v hmem)
  exact ⟨hview.trans hfrozen, hinits.mono hfrozen hX⟩

/-- **The framing rule is monotone in the lifetime context.** `Reorg-FreshLifetime` and
    `Reorg-AddConstraint` leave `Ω` untouched and neither shrinks `Γ.frozen` nor
    `hidden(Γ)` (`doc/Proofs/llbca.typ`, § Environments). -/
theorem Env.OuterFramesViewFrozen.mono {Γ Γ' : LftCtx} {Ω : Env}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hhidden : Γ.hidden ⊆ Γ'.hidden)
    (h : Env.OuterFramesViewFrozen Γ Ω) :
    Env.OuterFramesViewFrozen Γ' Ω :=
  h.of_subset hfrozen (Finset.sdiff_subset_sdiff hhidden (subset_refl _))
    (fun _ _ hmem => hmem)

/-- **The framing rule transports across a replacement of the current frame** that lists
    no new hidden lifetime. `Reorg-Subtype`'s retargeting rewrites the current frame only
    (`Env.exists_retargeted`), and the outer frames are carried through unchanged. -/
theorem Env.OuterFramesViewFrozen.withCurFrame {Γ : LftCtx} {Ω : Env}
    (h : Env.OuterFramesViewFrozen Γ Ω) (bl : List (Binder × Value))
    (hlists : (Ω.withCurFrame bl).hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen Γ (Ω.withCurFrame bl) :=
  h.of_subset (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)
    (fun x v hmem => by rwa [Env.outFrames_bindings_withCurFrame] at hmem)

/-- **The framing rule transports across an update of a current-frame binding** that
    lists no new hidden lifetime. Writing through a place evaluated from a source-level
    variable can only reach the current frame (`Place-Base` looks the variable up in
    `Env.curFrame`), so the outer frames are untouched. -/
theorem Env.OuterFramesViewFrozen.update_of_lt {Γ : LftCtx} {Ω : Env}
    {i : Nat} {v : Value} (h : Env.OuterFramesViewFrozen Γ Ω)
    (hlt : i < Ω.curFrame.bindings.length)
    (hlists : (Ω.update i v).hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen Γ (Ω.update i v) :=
  h.of_subset (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)
    (fun x w hmem => by rwa [Env.outFrames_bindings_update_of_lt Ω i v hlt] at hmem)

/-- **The framing rule transports across an update of a single binding** that lists no
    new hidden lifetime, as long as an outer named binding is only overwritten by a value
    that satisfies the framing rule again. -/
theorem Env.OuterFramesViewFrozen.update {Γ : LftCtx} {Ω : Env}
    {i : Nat} {root new : Value} (h : Env.OuterFramesViewFrozen Γ Ω)
    (hlook : Ω.lookup i = some root)
    (hlists : (Ω.update i new).hiddenLists ⊆ Ω.hiddenLists)
    (hnew : ∀ x : String, (.named x, root) ∈ Ω.outFrames.bindings →
      root.toBC.lifetimes ⊆ Γ.frozen →
      root.InitsFrozen Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists) →
      new.toBC.lifetimes ⊆ Γ.frozen ∧
        new.InitsFrozen Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists)) :
    Env.OuterFramesViewFrozen Γ (Ω.update i new) := by
  have hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ.hidden \ (Ω.update i new).hiddenLists :=
    Finset.sdiff_subset_sdiff (subset_refl _) hlists
  intro x v hmem
  rcases Env.mem_outFrames_bindings_update Ω i new (.named x, v) hmem with
    hold | ⟨hv, w, hw, hlook'⟩
  · obtain ⟨hview, hinits⟩ := h x v hold
    exact ⟨hview, hinits.mono (subset_refl _) hX⟩
  · have hwr : w = root := Option.some.inj (hlook'.symm.trans hlook)
    subst hwr
    have hv' : v = new := hv
    subst hv'
    obtain ⟨hview, hinits⟩ := h x w hw
    obtain ⟨hview', hinits'⟩ := hnew x hw hview hinits
    exact ⟨hview', hinits'.mono (subset_refl _) hX⟩

/-- Pushing an anonymous binding whose hidden lists are already lists of `Ω` is a
    current-frame operation. -/
theorem Env.OuterFramesViewFrozen.pushAnon {Γ : LftCtx} {Ω : Env}
    (h : Env.OuterFramesViewFrozen Γ Ω) (v : Value) (hlists : v.hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen Γ (Ω.pushAnon v) := by
  refine h.of_subset (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) ?_)
    (fun _ _ hmem => hmem)
  intro η hη
  obtain ⟨p, hp, hηp⟩ := Env.mem_hiddenLists.mp hη
  rw [Env.bindings_pushAnon] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hlists hηp
  · exact Env.mem_hiddenLists.mpr ⟨p, hp, hηp⟩

/-- `inits_kept(Γ, X, v)` is monotone in the frozen set and in `X`. -/
theorem Value.InitsKept.mono {Γ Γ' : BC.LftCtx} (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    {X X' : Finset Lifetime} (hX : X ⊆ X') {v : Value}
    (h : v.InitsKept Γ X) : v.InitsKept Γ' X' := by
  have hmem : ∀ {Y Y' : Finset Lifetime}, Y ⊆ Y' → ∀ {α : Lifetime},
      α ∈ Γ.frozen ∪ Y → α ∈ Γ'.frozen ∪ Y' :=
    fun hY _ hα => Finset.union_subset_union hfrozen hY hα
  induction h generalizing X' with
  | lit hv => exact .lit hv
  | var hv => exact .var hv
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | deadMutBorrow hv => exact .deadMutBorrow hv
  | deadShrBorrow hv => exact .deadShrBorrow hv
  | cyclicMutLoan hv => exact .cyclicMutLoan hv
  | cyclicMutBorrow hv => exact .cyclicMutBorrow hv
  | cyclicResBorrow hv => exact .cyclicResBorrow hv
  | shrBorrow hv => exact .shrBorrow hv
  | tuple hv _ ih => exact .tuple hv (fun i hi => ih i hi hX)
  | adt hv _ ih => exact .adt hv (fun k hk => ih k hk hX)
  | adtFolded hv _ ih =>
      exact .adtFolded hv (fun k hk => ih k hk (Finset.union_subset_union hX (subset_refl _)))
  | box hv _ ih => exact .box hv (ih hX)
  | fakeMutLoan hv _ ih => exact .fakeMutLoan hv (ih hX)
  | shrLoan hv _ ih => exact .shrLoan hv (ih hX)
  | ifThenElse hv _ ih => exact .ifThenElse hv (ih hX)
  | activatedResBorrow hv _ ih => exact .activatedResBorrow hv (ih hX)
  | activatedResLoan hv _ ih => exact .activatedResLoan hv (ih hX)
  | mutBorrow hv hα _ ih => exact .mutBorrow hv (hmem hX hα) (ih hX)
  | mutLoan hv hα => exact .mutLoan hv (hmem hX hα)
  | virtualMutLoan hv hα₀ hα => exact .virtualMutLoan hv (hmem hX hα₀) (hmem hX hα)
  | resBorrow hv hα hβ => exact .resBorrow hv (hmem hX hα) (hmem hX hβ)
  | resLoan hv hα hβ _ ih => exact .resLoan hv (hmem hX hα) (hmem hX hβ) (ih hX)
  | cyclicResLoan hv hβ => exact .cyclicResLoan hv (hmem hX hβ)

/-- **The third conjunct of the framing rule only reads the outer named bindings,
    `Γ.frozen` and `hidden(Γ) ∖ lists(Ω)`** (`Env.OuterFramesViewFrozen.of_subset`). -/
theorem Env.OuterFramesInitsKept.of_subset {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesInitsKept Γ Ω)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ'.hidden \ Ω'.hiddenLists)
    (hout : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.outFrames.bindings →
      (.named x, v) ∈ Ω.outFrames.bindings) :
    Env.OuterFramesInitsKept Γ' Ω' :=
  fun x v hmem => (h x v (hout x v hmem)).mono hfrozen hX

/-- `Env.OuterFramesViewFrozen.mono` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.mono {Γ Γ' : LftCtx} {Ω : Env}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hhidden : Γ.hidden ⊆ Γ'.hidden)
    (h : Env.OuterFramesInitsKept Γ Ω) :
    Env.OuterFramesInitsKept Γ' Ω :=
  h.of_subset hfrozen (Finset.sdiff_subset_sdiff hhidden (subset_refl _))
    (fun _ _ hmem => hmem)

/-- `Env.OuterFramesViewFrozen.withCurFrame` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.withCurFrame {Γ : LftCtx} {Ω : Env}
    (h : Env.OuterFramesInitsKept Γ Ω) (bl : List (Binder × Value))
    (hlists : (Ω.withCurFrame bl).hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesInitsKept Γ (Ω.withCurFrame bl) :=
  h.of_subset (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)
    (fun x v hmem => by rwa [Env.outFrames_bindings_withCurFrame] at hmem)

/-- `Env.OuterFramesViewFrozen.update_of_lt` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.update_of_lt {Γ : LftCtx} {Ω : Env}
    {i : Nat} {v : Value} (h : Env.OuterFramesInitsKept Γ Ω)
    (hlt : i < Ω.curFrame.bindings.length)
    (hlists : (Ω.update i v).hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesInitsKept Γ (Ω.update i v) :=
  h.of_subset (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)
    (fun x w hmem => by rwa [Env.outFrames_bindings_update_of_lt Ω i v hlt] at hmem)

/-- `Env.OuterFramesViewFrozen.update` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.update {Γ : LftCtx} {Ω : Env}
    {i : Nat} {root new : Value} (h : Env.OuterFramesInitsKept Γ Ω)
    (hlook : Ω.lookup i = some root)
    (hlists : (Ω.update i new).hiddenLists ⊆ Ω.hiddenLists)
    (hnew : ∀ x : String, (.named x, root) ∈ Ω.outFrames.bindings →
      root.InitsKept Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists) →
      new.InitsKept Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists)) :
    Env.OuterFramesInitsKept Γ (Ω.update i new) := by
  have hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ.hidden \ (Ω.update i new).hiddenLists :=
    Finset.sdiff_subset_sdiff (subset_refl _) hlists
  intro x v hmem
  rcases Env.mem_outFrames_bindings_update Ω i new (.named x, v) hmem with
    hold | ⟨hv, w, hw, hlook'⟩
  · exact (h x v hold).mono (subset_refl _) hX
  · have hwr : w = root := Option.some.inj (hlook'.symm.trans hlook)
    subst hwr
    have hv' : v = new := hv
    subst hv'
    exact (hnew x hw (h x w hw)).mono (subset_refl _) hX

/-- `Env.OuterFramesViewFrozen.pushAnon` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.pushAnon {Γ : LftCtx} {Ω : Env}
    (h : Env.OuterFramesInitsKept Γ Ω) (v : Value) (hlists : v.hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesInitsKept Γ (Ω.pushAnon v) := by
  refine h.of_subset (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) ?_)
    (fun _ _ hmem => hmem)
  intro η hη
  obtain ⟨p, hp, hηp⟩ := Env.mem_hiddenLists.mp hη
  rw [Env.bindings_pushAnon] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hlists hηp
  · exact Env.mem_hiddenLists.mpr ⟨p, hp, hηp⟩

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
      BCValueAllFrozenDeep (Γ.substLifetimes ρ) (τ.substLifetimes ρ)) ?lit ?var ?mutBorrow ?mutLoan
    ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic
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

/-- Deep frozen BC types remain frozen when the frozen set grows. -/
theorem BCValueAllFrozenDeep.mono_core :
    ∀ (τ : BC.Value) {Γ Γ' : BC.LftCtx}, Γ.frozen ⊆ Γ'.frozen →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ' τ := by
  have hopt : ∀ {Γ Γ' : BC.LftCtx} {α : Option Lifetime}, Γ.frozen ⊆ Γ'.frozen →
      BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' α := by
    intro Γ Γ' α hΓΓ' hα
    rcases α with _ | a
    · exact hα.elim
    · exact hΓΓ' hα
  refine BC.Value.induct_open (motive := fun τ => ∀ {Γ Γ' : BC.LftCtx}, Γ.frozen ⊆ Γ'.frozen →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ' τ) ?lit ?var ?mutBorrow ?mutLoan
    ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic
    ?ifThenElse
  case lit => intros; simp only [BCValueAllFrozenDeep]
  case var => intros; simp only [BCValueAllFrozenDeep]
  case bot => intros; simp only [BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BCValueAllFrozenDeep]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' hΓΓ' h
    simp only [BCValueAllFrozenDeep] at h ⊢
    exact ⟨ih₀ hΓΓ' h.1, ih₁ hΓΓ' h.2⟩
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
      (Γ.lifetimes ∪ Γ'.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) n
    obtain ⟨hC, hfz, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono (by
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto))
    have hmono : (Γ.addFrozen βs).frozen ⊆ (Γ'.addFrozen βs).frozen := by
      intro x hx
      simp only [BC.LftCtx.addFrozen, Finset.mem_union] at hx ⊢
      exact hx.imp_left (fun h => hΓΓ' h)
    simp only [BCValueAllFrozenDeep]
    refine ⟨βs, hfr.mono (by
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      tauto), hC, fun α hα => hmono (hfz α hα), fun τ' hτ' => ?_, ?_⟩
    · exact (ihop 0 (βs.map some)).1 τ' hτ' hmono (hτs τ' hτ')
    · exact (ihop 0 (βs.map some)).2 hmono hτ

theorem BCValueAllFrozenDeep.mono {Γ Γ' : BC.LftCtx} {τ : BC.Value}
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
    ∀ (τ : BC.Value), BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.mapOptLifetimes g) := by
  suffices H : ∀ (τ : BC.Value) (Γ : BC.LftCtx) (g : Option Lifetime → Option Lifetime),
      g none = none → (∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (g α)) →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ (τ.mapOptLifetimes g) from
    fun τ => H τ Γ g hg0 hg
  refine BC.Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep]
  case var => intros; simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep]
  case bot => intros; simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
    exact ih σ hσ Γ g hg0 hg (h σ hσ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, ihp Γ g hg0 hg h.2.1, ihc Γ g hg0 hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case mutLoan =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case shrLoan =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, BC.LftFrozenOpt.toFree_mapFree hg h.2.1,
      ihp Γ g hg0 hg h.2.2.1, ihc Γ g hg0 hg h.2.2.2.1, ihf Γ g hg0 hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨BC.LftFrozenOpt.toFree_mapFree hg h.1, BC.LftFrozenOpt.toFree_mapFree hg h.2.1,
      ihp Γ g hg0 hg h.2.2.1, ihf Γ g hg0 hg h.2.2.2⟩
  case box =>
    intro τ ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ih Γ g hg0 hg h
  case adt =>
    intro T αs τs ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact BC.LftFrozenOpt.toFree_mapFree hg (h.1 β hβ)
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ Γ g hg0 hg (h.2 σ hσ)
  case cons =>
    intro T n τs υs _ ihυ Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    intro υ hυ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
    exact ihυ σ hσ Γ g hg0 hg (h σ hσ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep] at h ⊢
    exact ⟨ih₀ Γ g hg0 hg h.1, ih₁ Γ g hg0 hg h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ g hg0 hg h
    obtain ⟨βs, hfr⟩ := BC.Fresh.exists (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
      ((BC.Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes) n
    obtain ⟨hC, hfz, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono fun x hx => Finset.mem_union_left _ hx)
    have hfr' : BC.Fresh n βs (Γ.lifetimes ∪
        ((BC.Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes) :=
      hfr.mono fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx
    obtain ⟨hlC, hlτs, hlτ⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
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
    have hcomp : ∀ v : BC.Value,
        (∀ x ∈ v.allLifetimes, x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes) →
        BCValueAllFrozenDeep (Γ.addFrozen βs)
          ((v.openBody (βs.map some)).mapOptLifetimes (BC.Lifetime.fixOn βs g)) →
        BCValueAllFrozenDeep (Γ.addFrozen βs)
          ((v.mapOptLifetimes g).openBody (βs.map some)) := by
      intro v hv hval
      have hfix := BC.Value.mapOptLifetimes_fixOn g (τ := v)
        fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix, BC.Value.openBody]
      have h' := BC.Value.mapOptLifetimes_openLft (BC.Lifetime.fixOn βs g) (βs.map some) v 0
      rw [BC.Lifetime.fixOn_map βs g] at h'
      rw [← h']
      exact hval
    have hCeq : BC.LftVarConstraint.openBody (βs.map some) (BC.LftVarConstraint.mapFree g C) =
        BC.LftVarConstraint.mapFree (BC.Lifetime.fixOn βs g)
          (BC.LftVarConstraint.openBody (βs.map some) C) := by
      rw [← BC.LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← BC.LftVarConstraint.mapFree_openBody _ (BC.Lifetime.fixOn_map βs g)]
    simp only [BC.Value.mapOptLifetimes, BCValueAllFrozenDeep]
    refine ⟨βs, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [BC.Value.mapOptLifetimes] using hfr'
    · rw [hCeq]
      exact BC.LftVarConstraint.LC_mapFree hC
    · intro α hα
      rw [hCeq, BC.LftVarConstraint.mem_lifetimes_iff] at hα
      obtain ⟨c, hc, hα⟩ := hα
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hend : ∀ e : Option BC.LftVar,
          (∀ a ∈ BC.LftVar.freeLifetimes e, a ∈ BC.LftVarConstraint.lifetimes
            (BC.LftVarConstraint.openBody (βs.map some) C)) →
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
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, BCValueAllFrozenDeep Γ τ → τ.eraseLayout.ClosedIn [] := by
  refine BC.Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
  case var => intros; simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
  case symbolic => intros; simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
  case bot => intros; simp only [BC.Value.eraseLayout, BC.Value.ClosedIn, BC.Values.ClosedIn]
  case tuple =>
    intro τs ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map]
    exact fun τ hτ => ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ih h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ihp h.2.2.1, ihc h.2.2.2.1,
      BC.LftFrozenOpt.toFree_closed h.2.1, ihf h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
    exact ⟨BC.LftFrozenOpt.toFree_closed h.1, ihp h.2.2.1, BC.LftFrozenOpt.toFree_closed h.2.1,
      ihf h.2.2.2⟩
  case box =>
    intro τ ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
    exact ih h
  case adt =>
    intro T αs τs ih Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map]
    exact ⟨fun α hα => BC.LftFrozenOpt.toFree_closed (h.1 α hα), fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map]
    exact ⟨fun _ h' => by simp at h', fun υ hυ => ihυ υ hυ (h υ hυ)⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    simp only [BCValueAllFrozenDeep] at h
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn]
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    simp only [BCValueAllFrozenDeep] at h
    obtain ⟨βs, hfr, hC, -, hτs, hτ⟩ := h
    have hβ : (βs.map some).length = n := by simp [hfr.1]
    have hopen : ∀ v : BC.Value, (v.openBody (βs.map some)).eraseLayout.ClosedIn [] →
        v.eraseLayout.ClosedIn [n] := by
      intro v hv
      rw [BC.Value.openBody, BC.Value.eraseLayout_openLft] at hv
      exact BC.Value.closedIn_of_openLft hβ _ [] hv
    simp only [BC.Value.eraseLayout, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map]
    exact ⟨BC.LftVarConstraint.closedIn_of_openBody hfr.1 hC,
      fun τ' hτ' => hopen τ' ((ihop 0 (βs.map some)).1 τ' hτ' (hτs _ hτ')),
      hopen τ ((ihop 0 (βs.map some)).2 hτ)⟩

/-- **Deep frozenness ignores the layout annotations.** -/
theorem BCValueAllFrozenDeep.eraseLayout_iff :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx},
      BCValueAllFrozenDeep Γ τ.eraseLayout ↔ BCValueAllFrozenDeep Γ τ := by
  refine BC.Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [BC.Value.eraseLayout]
  case var => intros; simp only [BC.Value.eraseLayout]
  case symbolic => intros; simp only [BC.Value.eraseLayout]
  case bot => intros; simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, List.forall_mem_map]
    exact forall₂_congr fun τ hτ => ih τ hτ
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, ihp, ihc]
  case shrBorrow =>
    intro α τ ih Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, ih]
  case mutLoan =>
    intro α τ ih Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, ih]
  case shrLoan =>
    intro α τ ih Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, ih]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, ihp, ihc, ihf]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, ihp, ihf]
  case box =>
    intro τ ih Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, ih]
  case adt =>
    intro T αs τs ih Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, List.forall_mem_map]
    exact and_congr_right fun _ => forall₂_congr fun τ hτ => ih τ hτ
  case cons =>
    intro T n τs υs _ ihυ Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, List.forall_mem_map]
    exact forall₂_congr fun υ hυ => ihυ υ hυ
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ
    simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep, ih₀, ih₁]
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ
    obtain ⟨βs, hfr⟩ := BC.Fresh.exists (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) n
    have hfr' : BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).eraseLayout.allLifetimes) := by
      refine hfr.mono fun x hx => ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (BC.Value.allLifetimes_eraseLayout _ x hx)
    constructor
    · intro h
      obtain ⟨hC, hfz, hτs, hτ⟩ := BCValueAllFrozenDeep.fnPtr_forall
        (by simpa only [BC.Value.eraseLayout] using h) (by simpa only [BC.Value.eraseLayout] using hfr')
      simp only [BCValueAllFrozenDeep]
      refine ⟨βs, hfr, hC, hfz, ?_, ?_⟩
      · intro τ' hτ'
        exact ((ihop 0 (βs.map some)).1 τ' hτ').mp
          (by rw [BC.Value.eraseLayout_openLft]; exact hτs _ (List.mem_map_of_mem hτ'))
      · exact ((ihop 0 (βs.map some)).2).mp (by rw [BC.Value.eraseLayout_openLft]; exact hτ)
    · intro h
      obtain ⟨hC, hfz, hτs, hτ⟩ := h.fnPtr_forall hfr
      simp only [BC.Value.eraseLayout, BCValueAllFrozenDeep]
      refine ⟨βs, by simpa only [BC.Value.eraseLayout] using hfr', hC, hfz, ?_, ?_⟩
      · intro x hx
        obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hx
        rw [BC.Value.openBody, ← BC.Value.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).1 τ₀ hτ₀).mpr (hτs τ₀ hτ₀)
      · rw [BC.Value.openBody, ← BC.Value.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).2).mpr hτ

/-- Closing a deep-frozen type at `βs` and opening it back at `βs` keeps it
    deep-frozen (it only changes its layout annotations). -/
theorem BCValueAllFrozenDeep.openBody_closeBody {Γ : BC.LftCtx} {τ : BC.Value}
    (βs : List BC.Lifetime) (h : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ ((τ.closeBody βs).openBody (βs.map some)) := by
  have hc := BCValueAllFrozenDeep.closed_eraseLayout τ h
  rw [← BCValueAllFrozenDeep.eraseLayout_iff, BC.Value.openBody, BC.Value.eraseLayout_openLft,
    BC.Value.closeBody, BC.Value.eraseLayout_closeLft]
  have := BC.Value.openLft_closeLft βs τ.eraseLayout [] hc
  simp only [List.length_nil] at this
  rw [this, BCValueAllFrozenDeep.eraseLayout_iff]
  exact h

/-- `LftFrozenOpt` is monotone in the frozen set. -/
theorem BC.LftFrozenOpt.mono {Γ Γ' : BC.LftCtx} (hΓΓ' : Γ.frozen ⊆ Γ'.frozen)
    {α : Option Lifetime} (h : BC.LftFrozenOpt Γ α) : BC.LftFrozenOpt Γ' α := by
  cases α with
  | none => exact h.elim
  | some α => exact hΓΓ' h

mutual
/-- `frozen_local` is monotone in the frozen set. -/
theorem Value.FrozenLocal.mono {Γ Γ' : BC.LftCtx} (hΓΓ' : Γ.frozen ⊆ Γ'.frozen) :
    ∀ v : Value, v.FrozenLocal Γ → v.FrozenLocal Γ'
  | .lit _ _, h => h
  | .var _ v, h => Value.FrozenLocal.mono hΓΓ' v h
  | .tuple vs, h => Values.FrozenLocal.mono hΓΓ' vs h
  | .mutLoan _ _ _ _ _ _, h =>
      ⟨hΓΓ' h.1, hΓΓ' h.2.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (h.2.2.2 τ hτ)⟩
  | .mutBorrow _ _ _ _ _ v, h =>
      ⟨hΓΓ' h.1, BC.LftFrozenOpt.mono hΓΓ' h.2.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
        BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1, Value.FrozenLocal.mono hΓΓ' v h.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _, h =>
      ⟨BC.LftFrozenOpt.mono hΓΓ' h.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
        BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
        BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h =>
      ⟨BC.LftFrozenOpt.mono hΓΓ' h.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
        BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
        BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.2.1, Value.FrozenLocal.mono hΓΓ' v h.2.2.2.2.2⟩
  | .virtualMutLoan _ _ v _ _, h =>
      ⟨hΓΓ' h.1, hΓΓ' h.2.1, Value.FrozenLocal.mono hΓΓ' v h.2.2.1,
        BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (h.2.2.2.2 τ hτ)⟩
  | .fakeMutLoan _ v, h => ⟨BC.LftFrozenOpt.mono hΓΓ' h.1, Value.FrozenLocal.mono hΓΓ' v h.2⟩
  | .shrLoan _ _ _ v, h =>
      ⟨h.1.imp id (BC.LftFrozenOpt.mono hΓΓ'), Value.FrozenLocal.mono hΓΓ' v h.2⟩
  | .shrBorrow _ _ _ _ _, h =>
      ⟨hΓΓ' h.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.1, BC.LftFrozenOpt.mono hΓΓ' h.2.2.1,
        BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2⟩
  | .deadShrBorrow _ _ _, h =>
      ⟨BC.LftFrozenOpt.mono hΓΓ' h.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
        BCValueAllFrozenDeep.mono hΓΓ' h.2.2⟩
  | .resBorrow _ _ _ _ _ _ _ _ _ _, h => by
      obtain ⟨ha₀, ha, hb₀, hb, hp, hf₀, hf, hs⟩ := h
      exact ⟨hΓΓ' ha₀, hΓΓ' ha, hΓΓ' hb₀, BC.LftFrozenOpt.mono hΓΓ' hb,
        BCValueAllFrozenDeep.mono hΓΓ' hp, BCValueAllFrozenDeep.mono hΓΓ' hf₀,
        BCValueAllFrozenDeep.mono hΓΓ' hf,
        fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
  | .activatedResBorrow _ _ _ _ v, h => by
      obtain ⟨ha, hb, hv, hp, hf⟩ := h
      exact ⟨BC.LftFrozenOpt.mono hΓΓ' ha, BC.LftFrozenOpt.mono hΓΓ' hb,
        Value.FrozenLocal.mono hΓΓ' v hv, BCValueAllFrozenDeep.mono hΓΓ' hp,
        BCValueAllFrozenDeep.mono hΓΓ' hf⟩
  | .cyclicResBorrow _ _ _ _ _ _ _ _, h => by
      obtain ⟨hb₀, hb, hf₀, hf, hp, hs⟩ := h
      exact ⟨hΓΓ' hb₀, BC.LftFrozenOpt.mono hΓΓ' hb, BCValueAllFrozenDeep.mono hΓΓ' hf₀,
        BCValueAllFrozenDeep.mono hΓΓ' hf, BCValueAllFrozenDeep.mono hΓΓ' hp,
        fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h => by
      obtain ⟨ha₀, ha, hb₀, hb, hc, hp, hf, hs⟩ := h
      exact ⟨hΓΓ' ha₀, BC.LftFrozenOpt.mono hΓΓ' ha, hΓΓ' hb₀, BC.LftFrozenOpt.mono hΓΓ' hb,
        Value.FrozenLocal.mono hΓΓ' v hc, BCValueAllFrozenDeep.mono hΓΓ' hp,
        BCValueAllFrozenDeep.mono hΓΓ' hf,
        fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
  | .activatedResLoan _ _ _ _ _ v, h => by
      obtain ⟨ha, hb, hv, hp, hc, hf⟩ := h
      exact ⟨BC.LftFrozenOpt.mono hΓΓ' ha, BC.LftFrozenOpt.mono hΓΓ' hb,
        Value.FrozenLocal.mono hΓΓ' v hv, BCValueAllFrozenDeep.mono hΓΓ' hp,
        BCValueAllFrozenDeep.mono hΓΓ' hc, BCValueAllFrozenDeep.mono hΓΓ' hf⟩
  | .cyclicResLoan _ _ _ _ _ _ _ v, h => by
      obtain ⟨hb₀, hb, hc, hf, hs⟩ := h
      exact ⟨hΓΓ' hb₀, hΓΓ' hb, Value.FrozenLocal.mono hΓΓ' v hc,
        BCValueAllFrozenDeep.mono hΓΓ' hf,
        fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
  | .box v, h => Value.FrozenLocal.mono hΓΓ' v h
  | .adt _ _ true _ _ vs _ _, h =>
      ⟨Values.FrozenLocal.mono hΓΓ' vs h.1, fun η hη => hΓΓ' (h.2 η hη)⟩
  | .adt _ _ false _ _ vs ηs _, h => by
      obtain ⟨hvs, ⟨αs, hsome, hlfts, htypes⟩, hpin⟩ := h
      exact ⟨Values.FrozenLocal.mono (Finset.union_subset_union hΓΓ' (subset_refl _)) vs hvs,
        ⟨αs, hsome, fun α hα => BC.LftFrozenOpt.mono hΓΓ' (hlfts α hα),
          fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (htypes τ hτ)⟩,
        fun hne τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hpin hne τ hτ)⟩
  | .bot none _, h => h
  | .bot (some v) _, h => Value.FrozenLocal.mono hΓΓ' v h
  | .fnPtr _ _ _ _, h =>
      ⟨fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (h.1 τ hτ),
        BCValueAllFrozenDeep.mono hΓΓ' h.2.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.2⟩
  | .ifThenElse _ _ v _ _, h =>
      ⟨Value.FrozenLocal.mono hΓΓ' v h.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
        BCValueAllFrozenDeep.mono hΓΓ' h.2.2⟩

/-- `Value.FrozenLocal.mono` on lists. -/
theorem Values.FrozenLocal.mono {Γ Γ' : BC.LftCtx} (hΓΓ' : Γ.frozen ⊆ Γ'.frozen) :
    ∀ vs : List Value, Values.FrozenLocal Γ vs → Values.FrozenLocal Γ' vs
  | [], h => h
  | v :: vs, h => ⟨Value.FrozenLocal.mono hΓΓ' v h.1, Values.FrozenLocal.mono hΓΓ' vs h.2⟩
end

/-- `valuefrozen` is monotone in the frozen set (it does not read the hidden set). -/
theorem Value.FrozenValue.mono {Γ Γ' : LftCtx} {v : Value}
    (hΓΓ' : Γ.frozen ⊆ Γ'.frozen) (h : v.FrozenValue Γ) : v.FrozenValue Γ' :=
  ⟨BCValueAllFrozenDeep.mono hΓΓ' h.1, h.2.1.mono hΓΓ' (subset_refl _),
    Value.FrozenLocal.mono hΓΓ' v h.2.2⟩

end BorrowCheck.LLBCA

end
