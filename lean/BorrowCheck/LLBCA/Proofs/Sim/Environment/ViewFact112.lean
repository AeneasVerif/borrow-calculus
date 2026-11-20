module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact108
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact107Pre

@[expose] public section

/-! # Alternative F″ refuted at call entry; the protection-gated view clause (round m112D)

Proof-only (`reports/bc3-wD-m112.md`). Round m108D proposes alternative F″
(`Env.FksViewUnseenNP_m108D`): F′ whose hidden half is asked only at non-pinnable positions.

* `Env.FksViewUnseenNP_m108D.outer_hidden_m112D`: **the outer half of F″ re-admits the pinnable
  members**. A hidden lifetime is not frozen, so every borrow outside the current frame with a
  hidden view is a subject of the outer half, whatever its position. A pinnable member of the
  caller (class H3 of round m103B, not a subject in its own frame) is a subject as soon as a
  callee's frame is pushed: F″ is not closed under call entry, and it is false at the entry state
  reached from crate MP of round m108D after the realization step at `y`.
* `Env.FksViewUnprot_m112D` (**alternative F‴**, the statement proposed by this round): F′ with a
  protection gate on the hidden views — in the current frame the initial lifetime is not
  protected, outside it the initial lifetime is not frozen-reached. It is implied by F′
  (`Env.FksViewUnseen_m99B.unprot_m112D`) and by F″ with `hidden_pinned` conjunct 2
  (`Env.FksViewUnseenNP_m108D.unprot_m112D`).
* `Env.FksVAChangedUnprot_m112D.of_pinnable`: the residue of a realization step under F‴ is
  vacuous when the changed borrows are pinnable borrows of the current frame.
* `Env.FksViewUnprot_m112D.of_hidden_freeze_m112D`: at `Γ.freeze` (call entry) F‴ is its
  frame-independent part (a hidden view, an unprotected initial lifetime).
* The consumers served: `ReorgEnd.EntryViewFormsH_m19.of_unprot_m112D` (C1),
  `ReorgEnd.ksClassAF_entry_m112D` (C2, class unchanged), `ReorgEnd.ksClassM41U_entry_m112D` (C3,
  on the class `ReorgEnd.KSClassM41U_m112D`).
* `Env.FksViewHidUnprot_m112D` (**F‴ₕ**, the hidden part alone: the gate of the first conjunct
  of `frozen_kill_steps`, concluded at the view), `Env.FksViewHidUnprot_m112D.restore_m112D` (no
  carry at call entry / return), `ReorgEnd.EntryViewFormsH_m19.of_hidUnprot_m112D` (C1).
* `Value.FoldedSpineAlong.pinBlocks_fold_m112D`: a value that blocks pinning on a folded spine is
  a folded value hiding one of the lifetimes (the spines of the realization steps cross no other
  blocker; activated contents do not block).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ## F″ at a borrow outside the current frame -/

/-- **The outer half of F″ asks every hidden view** (round m112D): a hidden lifetime is not
    frozen, so a borrow outside the current frame whose view is hidden is a subject of
    `Env.FksViewUnseenNP_m108D` at **every** position, pinnable or not. So the restriction of
    the hidden half to the non-pinnable positions is lost once the borrow's frame is not the
    current one (call entry). -/
theorem Env.FksViewUnseenNP_m108D.outer_hidden_m112D {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (h : Env.FksViewUnseenNP_m108D D Δ Γ Ω)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π)
    (hh : α₀ ∈ Ω.hidden.toFinset) (hne : a ≠ α₀) (hex : ¬ Ω.InsideFoldedHidingChain π α₀)
    (hout : Ω.OutsideCurFrame π) (ha : a ∈ Ω.hidden) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p :=
  h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex
    (.inr ⟨hout, fun hf => hnl a ha (Γ.frozenLive hf)⟩)

/-! ## The protection-gated clause F‴ -/

/-- Proof-only (round m112D): **alternative F‴** — F′ (`Env.FksViewUnseen_m99B`) with a protection
    gate on the hidden views:
    * a hidden view, the initial lifetime **not protected** (any frame); or
    * outside the current frame, a view that is not frozen, and, when that view is hidden, an
      initial lifetime that is **not frozen-reached**.
    A hidden view of a borrow whose initial lifetime is protected by a lifetime of its own frame
    cannot be revealed before that lifetime ends, and it ends in the borrow's own frame, where
    BC's `Endable` is at hand; such a borrow is not a subject. The subjects with a hidden view in
    the current frame are the subjects of the first conjunct of `frozen_kill_steps` (which gives
    the kill-step at `α₀`); by `hidden_pinned` conjunct 2 they are at non-pinnable positions.
    Verdict: TRUE-argued (weaker than F′ and than F″). -/
def Env.FksViewUnprot_m112D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    ((a ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω) ∨
      (Ω.OutsideCurFrame π_b ∧ a ∉ Γ.frozen ∧ (a ∈ Ω.hidden → α₀ ∉ Env.frz Γ Ω))) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- F′ implies F‴. -/
theorem Env.FksViewUnseen_m99B.unprot_m112D {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FksViewUnseen_m99B D Δ Γ Ω) : Env.FksViewUnprot_m112D D Δ Γ Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hs
  refine h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex ?_
  rcases hs with ⟨hah, -⟩ | ⟨hout, hnf, -⟩
  · exact .inl hah
  · exact .inr ⟨hout, hnf⟩

/-- **F″ implies F‴** given `hidden_pinned` conjunct 2: a mutable borrow whose initial lifetime is
    hidden and not protected is at a non-pinnable position. -/
theorem Env.FksViewUnseenNP_m108D.unprot_m112D {Γ : BC.LftCtx} {Ω : Env}
    (hp2 : Env.HiddenPinned2 Γ Ω) (h : Env.FksViewUnseenNP_m108D D Δ Γ Ω) :
    Env.FksViewUnprot_m112D D Δ Γ Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hs
  refine h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex ?_
  rcases hs with ⟨hah, hnp⟩ | ⟨hout, hnf, -⟩
  · exact .inl ⟨hah, fun hpin =>
      hnp (hp2 π ℓ α₀ (some a) τ_p_0 τ_p w hr hpin (List.mem_toFinset.mp hh))⟩
  · exact .inr ⟨hout, hnf⟩

/-- **A pinnable borrow of the current frame is not a subject of F‴** (`hidden_pinned`
    conjunct 2): the gate of `Env.FksViewUnprot_m112D` fails at it. -/
theorem Env.HiddenPinned2.not_subject_m112D {Γ : BC.LftCtx} {Ω : Env}
    (hp2 : Env.HiddenPinned2 Γ Ω) {π : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hh : α₀ ∈ Ω.hidden.toFinset)
    (hpin : Ω.PinnablePath α₀ π) (hcur : ¬ Ω.OutsideCurFrame π) :
    ¬ ((a ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω) ∨
      (Ω.OutsideCurFrame π ∧ a ∉ Γ.frozen ∧ (a ∈ Ω.hidden → α₀ ∉ Env.frz Γ Ω))) := by
  rintro (⟨-, hnp⟩ | ⟨hout, -, -⟩)
  · exact hnp (hp2 π ℓ α₀ (some a) τ_p_0 τ_p w hr hpin (List.mem_toFinset.mp hh))
  · exact hcur hout

/-- **A borrow outside the current frame whose initial lifetime is frozen-reached and whose view
    is hidden is not a subject of F‴** (the class-H3 member of a caller during a call: its
    initial lifetime is protected by a lifetime of the caller, frozen in the callee). -/
theorem Env.FksViewUnprot_m112D.not_subject_frz_m112D {Γ : BC.LftCtx} {Ω : Env} {π : Path}
    {α₀ a : Lifetime} (ha : a ∈ Ω.hidden) (hfz : α₀ ∈ Env.frz Γ Ω) :
    ¬ ((a ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω) ∨
      (Ω.OutsideCurFrame π ∧ a ∉ Γ.frozen ∧ (a ∈ Ω.hidden → α₀ ∉ Env.frz Γ Ω))) := by
  rintro (⟨-, hnp⟩ | ⟨-, -, hn⟩)
  · exact hnp (Env.frz_subset_prot Γ Ω hfz)
  · exact hn ha hfz

/-! ## The residue of the realization steps under F‴ -/

/-- Proof-only (round m112D): round m77B's residue under F‴ — the clause of F‴ for the live
    mutable borrows read at the same position before and after a step whose content's BC view
    changed. -/
def Env.FksVAChangedUnprot_m112D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → w'.toBC ≠ w.toBC →
    ¬ Ω'.VisiblePath π → α₀ ∈ Ω'.hidden.toFinset → a ≠ α₀ →
    ¬ Ω'.InsideFoldedHidingChain π α₀ →
    ((a ∈ Ω'.hidden ∧ α₀ ∉ Env.prot Γ Ω') ∨
      (Ω'.OutsideCurFrame π ∧ a ∉ Γ.frozen ∧ (a ∈ Ω'.hidden → α₀ ∉ Env.frz Γ Ω'))) →
    HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p

/-- **The residue under F‴ is vacuous** when the borrows whose content view changed are in the
    current frame and their hidden initial lifetimes are protected at the target. -/
theorem Env.FksVAChangedUnprot_m112D.of_prot {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hprot : ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → w'.toBC ≠ w.toBC →
      α₀ ∈ Ω'.hidden.toFinset → α₀ ∈ Env.prot Γ Ω' ∧ ¬ Ω'.OutsideCurFrame π) :
    Env.FksVAChangedUnprot_m112D D Δ Γ Ω Ω' := by
  intro π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hvis hh ha hf hs
  obtain ⟨hp, hcur⟩ := hprot π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hh
  rcases hs with ⟨-, hnp⟩ | ⟨hout, -, -⟩
  · exact absurd hp hnp
  · exact absurd hout hcur

/-- **The residue under F‴ is vacuous** when the borrows whose content view changed are at
    pinnable positions of the current frame (the hypothesis of round m108D's
    `Env.FksVAChangedUnseenNP_m108D.of_pinnable`), by `hidden_pinned` conjunct 2 at the target. -/
theorem Env.FksVAChangedUnprot_m112D.of_pinnable {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hp2 : Env.HiddenPinned2 Γ Ω')
    (hpin : ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → w'.toBC ≠ w.toBC →
      Ω'.PinnablePath α₀ π ∧ ¬ Ω'.OutsideCurFrame π) :
    Env.FksVAChangedUnprot_m112D D Δ Γ Ω Ω' :=
  Env.FksVAChangedUnprot_m112D.of_prot fun π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hh =>
    ⟨hp2 π ℓ α₀ (some a) τ_p_0 τ_p w' hr' (hpin π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne).1
        (List.mem_toFinset.mp hh),
      (hpin π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne).2⟩

/-- The residue under F″ implies the residue under F‴ (`hidden_pinned` conjunct 2 at the
    target). -/
theorem Env.FksVAChangedUnseenNP_m108D.unprot_m112D {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hp2 : Env.HiddenPinned2 Γ Ω') (h : Env.FksVAChangedUnseenNP_m108D D Δ Γ Ω Ω') :
    Env.FksVAChangedUnprot_m112D D Δ Γ Ω Ω' := by
  intro π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hvis hh ha hf hs
  refine h π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hvis hh ha hf ?_
  rcases hs with ⟨hah, hnp⟩ | ⟨hout, hnf, -⟩
  · exact .inl ⟨hah, fun hpin =>
      hnp (hp2 π ℓ α₀ (some a) τ_p_0 τ_p w' hr' hpin (List.mem_toFinset.mp hh))⟩
  · exact .inr ⟨hout, hnf⟩

/-! ## Call entry -/

/-- **At `Γ.freeze` F‴ is its frame-independent part** (call entry): the view of a mutable borrow
    is live in `Γ^Ω`, so a view that is not frozen in `Γ.freeze` is hidden; and a hidden lifetime
    that is not frozen-reached in `Γ.freeze` is not protected. So the call entry needs the clause
    only for the hidden views with an unprotected initial lifetime — the subjects of the
    caller's state, read in any frame. -/
theorem Env.FksViewUnprot_m112D.of_hidden_freeze_m112D {Γ : BC.LftCtx} {Ω : Env}
    {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ.freeze Ω allowDead)
    (h : ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
      a ∈ Ω.hidden → α₀ ∉ Env.prot Γ.freeze Ω →
      HasType D Δ ((Env.hctx Γ.freeze Ω).killOpt (some a)) ∅ w τ_p) :
    Env.FksViewUnprot_m112D D Δ Γ.freeze Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hs
  rcases hs with ⟨hah, hnp⟩ | ⟨-, hnf, hfz⟩
  · exact h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hah hnp
  · have hv := BC.LftValid_some.mp (hwf.allLive_read_hctx hr).2.1
    have ha : a ∈ Ω.hidden := by
      rcases (Env.hctx_live_mem_iff Γ.freeze Ω a).mp hv with hl | hh'
      · exact absurd (Finset.mem_union_left _ hl) hnf
      · exact hh'
    exact h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex ha fun hp =>
      hfz ha (Env.reach_mono (fun _ hx => Finset.mem_union_left _ hx) hp)

/-! ## The consumers of the view clause, from F‴ -/

/-- **Consumer C1 from F‴** (the twin of `ReorgEnd.EntryViewFormsH_m19.of_unseen_m107B`): a member
    of KSClass's hidden part has its initial lifetime hidden and unprotected, so its view is
    hidden (`Env.SimInvariant.view_unprot_m99B`): the first disjunct of F‴'s gate. -/
theorem ReorgEnd.EntryViewFormsH_m19.of_unprot_m112D {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hU : Env.FksViewUnprot_m112D D Δ Γ Ω) :
    ReorgEnd.EntryViewFormsH_m19 D Δ Γ Alpha Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha hh
  rcases hc.1 with hc₁ | ⟨-, hnf⟩
  · have hnp := (Finset.mem_sdiff.mp hc₁).2
    have hv := hinv.view_unprot_m99B hr (List.mem_toFinset.mp hh) hnp
    have hf := hU π ℓ α₀ a τ_p_0 τ_p w hr hnv hh ha (Env.not_ifhChain_m231B hc.2) (.inl ⟨hv.1, hnp⟩)
    unfold HasType at hf ⊢
    exact hf.mono (hle.kill (some a))
  · exact absurd (Finset.mem_union_right _ hh) hnf

/-- **Consumer C2 from F‴** (the twin of `ReorgEnd.ksClassAF_entry_m107B`, class unchanged): the
    outer protected class has its initial lifetime neither frozen nor frozen-reached, so at a
    view `a ≠ α₀` that is not frozen it is a subject of the second disjunct of F‴'s gate. -/
theorem ReorgEnd.ksClassAF_entry_m112D {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hU : Env.FksViewUnprot_m112D D Δ Γ Ω) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSClassAF_m107B Γ Ω) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtForms
  have hok : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  obtain ⟨⟨hout, hh, hp, hfz, hex⟩, hview⟩ := hc
  have hnv' : ¬ Ω.VisiblePath π := hnv.resolve_right id
  cases α with
  | none =>
      have h := hop π ℓ α₀ τ_p_0 τ_p w hr (Env.not_ifhChain_m231B hex) hout hnv' hh hp hfz
      unfold HasType at h ⊢
      exact h.mono (hle.kill none)
  | some a =>
      by_cases ha : a = α₀
      · subst ha
        have h := hok π ℓ a a τ_p_0 τ_p w hr (Env.not_ifhChain_m231B hex) hout hnv' hh hp hfz
        unfold HasType at h ⊢
        exact h.mono (hle.kill (some a))
      · have hnf : a ∉ Γ.frozen := by
          rcases hview with h | h | ⟨a', h, hnf⟩
          · cases h
          · exact absurd (Option.some.inj h) ha
          · obtain rfl := Option.some.inj h
            exact hnf
        have h := hU π ℓ α₀ a τ_p_0 τ_p w hr hnv' hh ha (Env.not_ifhChain_m231B hex)
          (.inr ⟨hout, hnf, fun _ hz => hfz (Finset.mem_union_right _ hz)⟩)
        unfold HasType at h ⊢
        exact h.mono (hle.kill (some a))

/-- Proof-only (round m112D): **M5's class under F‴** — `ReorgEnd.KSClassM41F_m107B` whose hidden
    views are asked only when the initial lifetime is not frozen-reached. It contains every
    member a MutableBorrow-Keep step reads (a view that is dead in the phase context is not
    hidden). -/
def ReorgEnd.KSClassM41U_m112D (Γ : BC.LftCtx) (Ω₀ : Env) :
    Path → Lifetime → Option Lifetime → Prop :=
  fun π α₀ α => Ω₀.OutsideCurFrame π ∧ α₀ ∈ Ω₀.hidden ∧
    ∃ a, α = some a ∧ a ≠ α₀ ∧ a ∉ Γ.frozen ∧ (a ∈ Ω₀.hidden → α₀ ∉ Env.frz Γ Ω₀)

/-- **Consumer C3 from F‴** (the twin of `ReorgEnd.ksClassM41F_entry_m107B` on the class
    `ReorgEnd.KSClassM41U_m112D`). -/
theorem ReorgEnd.ksClassM41U_entry_m112D {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hIF : ReorgEnd.EntryIFHCM41 D Δ Γ Alpha Ω) (hU : Env.FksViewUnprot_m112D D Δ Γ Ω) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (fun _ π α₀ α => ReorgEnd.KSClassM41U_m112D Γ Ω π α₀ α) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  obtain ⟨hout, hh, a, rfl, ha, hnf, hfz⟩ := hc
  have hnv' : ¬ Ω.VisiblePath π := hnv.resolve_right id
  by_cases hex : Ω.InsideFoldedHidingChain π α₀
  · exact hIF π ℓ α₀ a τ_p_0 τ_p w hr hnv' hout hh ha hex
  · have hf := hU π ℓ α₀ a τ_p_0 τ_p w hr hnv' (List.mem_toFinset.mpr hh) ha hex
      (.inr ⟨hout, hnf, hfz⟩)
    unfold HasType at hf ⊢
    exact hf.mono (hle.kill (some a))

/-- **A view that is dead in the phase context is not hidden** (the hidden lifetimes are live in
    `kill(Γ, Α)^Ω`): a member read by a MutableBorrow-Keep step is in
    `ReorgEnd.KSClassM41U_m112D` as soon as it is in `ReorgEnd.KSClassM41F_m107B`. -/
theorem ReorgEnd.dead_not_hidden_m112D {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    {a : Lifetime} (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a)) : a ∉ Ω.hidden :=
  fun hh => hd.not_live ((Env.hctx_live_mem_iff (Γ.kill Alpha) Ω a).mpr (.inr hh))

/-! ## The hidden part alone: the view form of the first conjunct of `frozen_kill_steps` -/

/- `Env.FksViewHidUnprot_m112D` (**the hidden part of F‴**, alternative F‴ₕ) was defined here; round
   m114D moved it into `Invariant.lean` (name and statement unchanged), where it is the conjunct
   `fksViewHidUnprot` of `Env.SimInvariant`. -/

/-- F‴ implies its hidden part (the view of a subject is hidden). -/
theorem Env.FksViewUnprot_m112D.hidUnprot_m112D {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (h : Env.FksViewUnprot_m112D D Δ Γ Ω) : Env.FksViewHidUnprot_m112D D Δ Γ Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hnp hne hex =>
    h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex
      (.inl ⟨(hwf.view_unprot_m107B hhw hr (List.mem_toFinset.mp hh) hnp).1, hnp⟩)

/-- **The hidden part is moved by a context order that does not enlarge the protected set**
    (call entry `Γ ↦ Γ.freeze`, context restoration at a return: same live lifetimes): no carry
    is needed, unlike the outer half of F′ / F″ (`Env.CallerViewUnseen_m103B`). -/
theorem Env.FksViewHidUnprot_m112D.restore_m112D {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω)) (hprot : Env.prot Γ Ω ⊆ Env.prot Γ' Ω)
    (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) : Env.FksViewHidUnprot_m112D D Δ Γ' Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hnp hne hex
  have hf := h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh (fun hp => hnp (hprot hp)) hne hex
  unfold HasType at hf ⊢
  exact hf.mono (hle.kill (some a))

/-- **Consumer C1 from the hidden part alone** (`ReorgEnd.EntryViewFormsH_m19`): the class's
    hidden part is exactly the gate of `Env.FksViewHidUnprot_m112D`. -/
theorem ReorgEnd.EntryViewFormsH_m19.of_hidUnprot_m112D {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hU : Env.FksViewHidUnprot_m112D D Δ Γ Ω) :
    ReorgEnd.EntryViewFormsH_m19 D Δ Γ Alpha Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha hh
  rcases hc.1 with hc₁ | ⟨-, hnf⟩
  · have hf := hU π ℓ α₀ a τ_p_0 τ_p w hr hnv hh (Finset.mem_sdiff.mp hc₁).2 ha
      (Env.not_ifhChain_m231B hc.2)
    unfold HasType at hf ⊢
    exact hf.mono (hle.kill (some a))
  · exact absurd (Finset.mem_union_right _ hh) hnf

/- Round m119D: `Value.FoldedSpineAlong.pinBlocks_fold_m112D` and
   `Value.FoldedSpineAlong.blocker_ownHidden_m112D` (names and statements unchanged) moved upstream
   to `HidingShapesKeepHid119.lean`, where the realization pass's step keeping uses them. -/

end BorrowCheck.LLBCA

end
