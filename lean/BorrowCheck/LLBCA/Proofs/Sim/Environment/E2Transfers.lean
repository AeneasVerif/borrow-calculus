module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Generic transfers of `pinned_dead_forms` and `dead_forms_outer` (R27.27 §2, priority 2)

`reports/bc3-hcs-design-v17.md` R27.27 §2. Proof-only; stated over existing definitions
(`Env.PinnedDeadForms`, `Env.DeadFormsOuter`, `Sim/Environment/DeadForms.lean`). No rule, invariant
or theorem statement is changed.

A step `(Γ, Ω) ⇝ (Γ', Ω')` that keeps the subjects of a stored E2 conjunct and only weakens the
context (or adds fresh lifetimes) carries the conjunct. The premises are split as the design states
them:
* **subjects kept** (`Env.PinnedContentsKept`, `Env.OuterSubjectsKept`): every subject of the
  conjunct in the post-state is a subject of it in the pre-state with the same content `w` and
  current promise `τ_p` (the step adds no subject: no hide, no End, no write of a PMB/CMB content,
  no write of an outer frame);
* **forms transfer** (`Env.FormsTransfer`): a give-back typing in `Γ^Ω` holds in `Γ'^Ω'`
  (`form_transfer`: `HasType.hctx_of_le` for a weakening, `HasType.restrict_fresh` for fresh
  lifetimes, `HasType.renameLifetimes` for a renaming);
* for `dead_forms_outer`, also **frozen kept** (`Env.FrozenKept`): the alternative
  `α₀ ∈ Γ.frozen ∪ frz(Γ, Ω)` of a kept subject still holds after the step.

* `Env.PinnedDeadForms.of_contentsKept`, `Env.DeadFormsOuter.of_outerKept`,
  `Env.OuterProtForms.of_outerKept` (with `Env.OuterProtSubjectsKept.of_outerKept`): the transfers.
* `Env.FormsTransfer.of_le` (`E2TransfersLe.lean`): the weakening instance (same hidden extension,
  `hidden_wf`). This file only imports `DeadForms.lean`, so the evaluation and reorganization producers
  can use the transfers. -/

/-- **Subjects of `pinned_dead_forms` kept by a step** `(Γ, Ω) ⇝ (Γ', Ω')`: every dead plain mutable
    borrow entering a PMB/CMB content of `Ω'`, with `α₀ ∈ hidden(Ω') \ prot(Γ', Ω')` and not IFHC,
    is such a subject of `Ω` (for some initial lifetime `α₀'`, path and promise `τ_p_0'`) with the
    same content `w` and promise `τ_p`. -/
def Env.PinnedContentsKept (Γ Γ' : LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
    EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → Ω'.EntersPinnedContent π' →
    α₀ ∈ Ω'.hidden.toFinset \ Env.prot Γ' Ω' → ¬ Ω'.InsideFoldedHidingChain π' α₀ →
    ∃ (π : Path) (ℓ' : LoanId) (α₀' : Lifetime) (τ_p_0' : BC.Value),
      EnvRead Ω π (.mutBorrow ℓ' α₀' none τ_p_0' τ_p w) ∧ Ω.EntersPinnedContent π ∧
      α₀' ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π α₀'

/-- **Subjects of `dead_forms_outer` kept by a step** `(Γ, Ω) ⇝ (Γ', Ω')`: every dead plain mutable
    borrow of `Ω'` outside the current frame and not IFHC is such a subject of `Ω`, with the same
    initial lifetime `α₀`, content `w` and promise `τ_p`. -/
def Env.OuterSubjectsKept (Ω Ω' : Env) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
    EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ Ω'.InsideFoldedHidingChain π' α₀ → Ω'.OutsideCurFrame π' →
    ∃ (π : Path) (ℓ' : LoanId) (τ_p_0' : BC.Value),
      EnvRead Ω π (.mutBorrow ℓ' α₀ none τ_p_0' τ_p w) ∧
      ¬ Ω.InsideFoldedHidingChain π α₀ ∧ Ω.OutsideCurFrame π

/-- **Forms transfer** along a step: a give-back typing (at `∅`) in `Γ^Ω` holds in `Γ'^Ω'`. -/
def Env.FormsTransfer (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (w : Value) (τ : BC.Value), HasType D Δ (Env.hctx Γ Ω) ∅ w τ → HasType D Δ (Env.hctx Γ' Ω') ∅ w τ

/-- **Frozen kept** along a step: a frozen or frozen-reached lifetime stays so. -/
def Env.FrozenKept (Γ Γ' : LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ a, a ∈ Γ.frozen ∪ Env.frz Γ Ω → a ∈ Γ'.frozen ∪ Env.frz Γ' Ω'

/-- **`Env.PinnedDeadForms.of_contentsKept`** (R27.27 §2): `pinned_dead_forms` is carried by a step
    that keeps its subjects (`Env.PinnedContentsKept`) and transfers forms (`Env.FormsTransfer`). -/
theorem Env.PinnedDeadForms.of_contentsKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω Ω' : Env} (h : Env.PinnedDeadForms D Δ Γ Ω) (hkept : Env.PinnedContentsKept Γ Γ' Ω Ω')
    (hft : Env.FormsTransfer D Δ Γ Γ' Ω Ω') : Env.PinnedDeadForms D Δ Γ' Ω' := by
  intro π' ℓ α₀ τ_p_0 τ_p w hr hp hh hnifhc
  obtain ⟨π, ℓ', α₀', τ_p_0', hr₀, hp₀, hh₀, hnifhc₀⟩ := hkept π' ℓ α₀ τ_p_0 τ_p w hr hp hh hnifhc
  exact hft w τ_p (h π ℓ' α₀' τ_p_0' τ_p w hr₀ hp₀ hh₀ hnifhc₀)

/-- **`Env.DeadFormsOuter.of_outerKept`** (R27.27 §2): `dead_forms_outer` is carried by a step that
    keeps its subjects (`Env.OuterSubjectsKept`), transfers forms (`Env.FormsTransfer`) and keeps the
    frozen alternative (`Env.FrozenKept`). -/
theorem Env.DeadFormsOuter.of_outerKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω Ω' : Env} (h : Env.DeadFormsOuter D Δ Γ Ω) (hkept : Env.OuterSubjectsKept Ω Ω')
    (hft : Env.FormsTransfer D Δ Γ Γ' Ω Ω') (hfrz : Env.FrozenKept Γ Γ' Ω Ω') :
    Env.DeadFormsOuter D Δ Γ' Ω' := by
  intro π' ℓ α₀ τ_p_0 τ_p w hr hnifhc ho
  obtain ⟨π, ℓ', τ_p_0', hr₀, hnifhc₀, ho₀⟩ := hkept π' ℓ α₀ τ_p_0 τ_p w hr hnifhc ho
  rcases h π ℓ' α₀ τ_p_0' τ_p w hr₀ hnifhc₀ ho₀ with hf | hf
  · exact .inl (hft w τ_p hf)
  · exact .inr (hfrz α₀ hf)

/-- **Subjects of `outer_prot_forms` kept by a step** `(Γ, Ω) ⇝ (Γ', Ω')` (R27.32 §2.3): every
    subject of the class of `outer_prot_forms` in `Ω'` (outside the current frame, not IFHC, not
    visible, `α₀` hidden and protected, neither frozen nor frozen-reached) is such a subject of `Ω`
    with the same content `w` and promise `τ_p`. -/
def Env.OuterProtSubjectsKept (Γ Γ' : LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
    EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ Ω'.InsideFoldedHidingChain π' α₀ → Ω'.OutsideCurFrame π' → ¬ Ω'.VisiblePath π' →
    α₀ ∈ Ω'.hidden.toFinset → α₀ ∈ Env.prot Γ' Ω' → α₀ ∉ Γ'.frozen ∪ Env.frz Γ' Ω' →
    ∃ (π : Path) (ℓ' : LoanId) (α₀' : Lifetime) (τ_p_0' : BC.Value),
      EnvRead Ω π (.mutBorrow ℓ' α₀' none τ_p_0' τ_p w) ∧
      ¬ Ω.InsideFoldedHidingChain π α₀' ∧ Ω.OutsideCurFrame π ∧ ¬ Ω.VisiblePath π ∧
      α₀' ∈ Ω.hidden.toFinset ∧ α₀' ∈ Env.prot Γ Ω ∧ α₀' ∉ Γ.frozen ∪ Env.frz Γ Ω

/-- **`Env.OuterProtForms.of_outerKept`** (R27.32 §2.3): `outer_prot_forms` is carried by a step
    that keeps its subjects (`Env.OuterProtSubjectsKept`) and transfers forms. -/
theorem Env.OuterProtForms.of_outerKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω Ω' : Env} (h : Env.OuterProtForms D Δ Γ Ω) (hkept : Env.OuterProtSubjectsKept Γ Γ' Ω Ω')
    (hft : Env.FormsTransfer D Δ Γ Γ' Ω Ω') : Env.OuterProtForms D Δ Γ' Ω' := by
  intro π' ℓ α₀ τ_p_0 τ_p w hr hnifhc ho hvis hh hp hnf
  obtain ⟨π, ℓ', α₀', τ_p_0', hr₀, hnifhc₀, ho₀, hvis₀, hh₀, hp₀, hnf₀⟩ :=
    hkept π' ℓ α₀ τ_p_0 τ_p w hr hnifhc ho hvis hh hp hnf
  exact hft w τ_p (h π ℓ' α₀' τ_p_0' τ_p w hr₀ hnifhc₀ ho₀ hvis₀ hh₀ hp₀ hnf₀)

/-- **`outer_prot_forms`' subjects kept, from the subjects of `dead_forms_outer` kept with their
    visibility** (`outerProtForms_of_outerKept`, R27.32 §2.3): the outer subjects correspond with
    the same initial lifetime (`Env.OuterSubjectsKept`) and a visible source position stays
    visible (`hvis`); the hidden lifetimes and the protected ones do not grow (`hH`, `hP`), and
    the frozen alternative is kept (`Env.FrozenKept`, read backwards). -/
theorem Env.OuterProtSubjectsKept.of_outerKept {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (hkept : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ Ω'.InsideFoldedHidingChain π' α₀ → Ω'.OutsideCurFrame π' →
      ∃ (π : Path) (ℓ' : LoanId) (τ_p_0' : BC.Value),
        EnvRead Ω π (.mutBorrow ℓ' α₀ none τ_p_0' τ_p w) ∧
        ¬ Ω.InsideFoldedHidingChain π α₀ ∧ Ω.OutsideCurFrame π ∧
        (Ω.VisiblePath π → Ω'.VisiblePath π'))
    (hH : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hP : Env.prot Γ' Ω' ⊆ Env.prot Γ Ω)
    (hfrz : Env.FrozenKept Γ Γ' Ω Ω') : Env.OuterProtSubjectsKept Γ Γ' Ω Ω' := by
  intro π' ℓ α₀ τ_p_0 τ_p w hr hnifhc ho hvis hh hp hnf
  obtain ⟨π, ℓ', τ_p_0', hr₀, hnifhc₀, ho₀, hvis₀⟩ := hkept π' ℓ α₀ τ_p_0 τ_p w hr hnifhc ho
  exact ⟨π, ℓ', α₀, τ_p_0', hr₀, hnifhc₀, ho₀, fun hv => hvis (hvis₀ hv),
    List.mem_toFinset.mpr (hH α₀ (List.mem_toFinset.mp hh)), hP hp, fun hf => hnf (hfrz α₀ hf)⟩

/-- **The weakening instance of `Env.FrozenKept`**: the frozen-reached set only depends on the
    frozen lifetimes and the anchor chains (`Env.frz Γ Ω = Ω.reach Γ.frozen`), so a step keeping the
    frozen lifetimes and the reach of `Ω` keeps the frozen alternative. -/
theorem Env.FrozenKept.of_eq {Γ Γ' : LftCtx} {Ω Ω' : Env} (hfr : Γ'.frozen = Γ.frozen)
    (hreach : Ω'.reach Γ.frozen = Ω.reach Γ.frozen) : Env.FrozenKept Γ Γ' Ω Ω' := by
  intro a ha
  simpa only [Env.frz, hfr, hreach] using ha

end BorrowCheck.LLBCA

end
