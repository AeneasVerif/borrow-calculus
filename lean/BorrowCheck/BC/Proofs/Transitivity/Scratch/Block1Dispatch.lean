import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Both

/-!
# §DISPATCH — the value-head dispatcher for `both` / `base@invariant`

⭐ Owner: `laneWire`.  The serve side for `both` is complete (`Block1Both`'s combiners); this
module builds the **dispatcher** that decides *which* combiner fires, by the value heads: each
congruence view's payload pins `PLift (a = …)`, so two views on the same endpoint disagree ⇒
`Value.noConfusion`.  Reusable standalone lemmas about `both` elements.
⛔ Nothing here touches `Step/Loans.lean` / `FallThrough.lean`.
-/

namespace BorrowCheck.BC
namespace Block1Dispatch

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}

/-! ## §1 — `asXF? ↔ asXLeF?` isSome bridges (box, tuple)

`asBoxF?` (strict `Descends`) and `asBoxLeF?` (non-strict `Weakens`) fire on the IDENTICAL
constructors — both peel one `flip` and match `base`/`subst`-box/`declSub`-box — so their
`isSome` agree.  The combiner `both_box_covered` wants `asBoxLeF?` on the second half; the IH gives
`asBoxF?`.  These bridges cross that gap. -/

/-- `asBox?` and `asBoxLe?` fire on the same constructors. -/
theorem asBoxLe?_isSome_of_asBox? {p : Variance} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (h : (g.asBox? hnr).isSome = true) : g.asBoxLe?.isSome = true := by
  cases g with
  | base h' =>
      simp only [Gen.asBox?] at h; simp only [Gen.asBoxLe?]
      cases hv : SubtypeVT.asBox? h' with
      | none => rw [hv] at h; exact absurd h (by simp)
      | some v => rfl
  | subst T_d σ =>
      cases σ <;> simp_all [Gen.asBox?, Gen.asBoxLe?]
  | declSub T_d σc σp =>
      cases σc <;> cases σp <;> simp_all [Gen.asBox?, Gen.asBoxLe?]
  | flip g₀ => simp only [Gen.asBox?] at h; exact absurd h (by simp)
  | both g₀ g₁ => simp only [Gen.asBox?] at h; exact absurd h (by simp)

/-- ⭐ `asBoxF?.isSome → asBoxLeF?.isSome` (peels one `flip`, then §1). -/
theorem asBoxLeF?_isSome_of_asBoxF? {p : Variance} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (h : (g.asBoxF? hnr).isSome = true) : g.asBoxLeF?.isSome = true := by
  cases g with
  | flip g₀ =>
      simp only [Gen.asBoxF?] at h; simp only [Gen.asBoxLeF?]
      cases hv : g₀.asBox? (Gen.isRefl?_of_flip_eq_none hnr) with
      | none => rw [hv] at h; exact absurd h (by simp)
      | some v =>
          have := asBoxLe?_isSome_of_asBox? g₀ (Gen.isRefl?_of_flip_eq_none hnr) (by rw [hv]; rfl)
          cases hw : g₀.asBoxLe? with
          | none => rw [hw] at this; exact absurd this (by simp)
          | some w => rfl
  | base h' => simp only [Gen.asBoxF?] at h; simp only [Gen.asBoxLeF?]
               exact asBoxLe?_isSome_of_asBox? _ hnr h
  | subst T_d σ => simp only [Gen.asBoxF?] at h; simp only [Gen.asBoxLeF?]
                   exact asBoxLe?_isSome_of_asBox? _ hnr h
  | declSub T_d σc σp => simp only [Gen.asBoxF?] at h; simp only [Gen.asBoxLeF?]
                         exact asBoxLe?_isSome_of_asBox? _ hnr h
  | both g₀ g₁ => simp only [Gen.asBoxF?] at h; simp only [Gen.asBoxLeF?]
                  exact asBoxLe?_isSome_of_asBox? _ hnr h

/-- `asTuple?` and `asTupleLe?` fire on the same constructors. -/
theorem asTupleLe?_isSome_of_asTuple? {p : Variance} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (h : (g.asTuple? hnr).isSome = true) :
    g.asTupleLe?.isSome = true := by
  cases g with
  | base h' =>
      simp only [Gen.asTuple?] at h; simp only [Gen.asTupleLe?]
      cases hv : SubtypeVT.asTuple? h' with
      | none => rw [hv] at h; exact absurd h (by simp)
      | some v => rfl
  | subst T_d σ => cases σ <;> simp_all [Gen.asTuple?, Gen.asTupleLe?]
  | declSub T_d σc σp => cases σc <;> cases σp <;> simp_all [Gen.asTuple?, Gen.asTupleLe?]
  | flip g₀ => simp only [Gen.asTuple?] at h; exact absurd h (by simp)
  | both g₀ g₁ => simp only [Gen.asTuple?] at h; exact absurd h (by simp)

/-- ⭐ `asTupleF?.isSome → asTupleLeF?.isSome`. -/
theorem asTupleLeF?_isSome_of_asTupleF? {p : Variance} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (h : (g.asTupleF? hnr).isSome = true) :
    g.asTupleLeF?.isSome = true := by
  cases g with
  | flip g₀ =>
      simp only [Gen.asTupleF?] at h; simp only [Gen.asTupleLeF?]
      cases hv : g₀.asTuple? (Gen.isRefl?_of_flip_eq_none hnr) with
      | none => rw [hv] at h; exact absurd h (by simp)
      | some v =>
          have := asTupleLe?_isSome_of_asTuple? g₀ (Gen.isRefl?_of_flip_eq_none hnr) (by rw [hv]; rfl)
          cases hw : g₀.asTupleLe? with
          | none => rw [hw] at this; exact absurd this (by simp)
          | some w => rfl
  | base h' => simp only [Gen.asTupleF?] at h; simp only [Gen.asTupleLeF?]
               exact asTupleLe?_isSome_of_asTuple? _ hnr h
  | subst T_d σ => simp only [Gen.asTupleF?] at h; simp only [Gen.asTupleLeF?]
                   exact asTupleLe?_isSome_of_asTuple? _ hnr h
  | declSub T_d σc σp => simp only [Gen.asTupleF?] at h; simp only [Gen.asTupleLeF?]
                         exact asTupleLe?_isSome_of_asTuple? _ hnr h
  | both g₀ g₁ => simp only [Gen.asTupleF?] at h; simp only [Gen.asTupleLeF?]
                  exact asTupleLe?_isSome_of_asTuple? _ hnr h

/-! ## §2 — ⭐⭐ THE HEAD-EXTRACTION FAMILY: `asYB?.isSome → first endpoint = Y-shape`

The completeness direction the dispatcher's collapse needs, and reusable independently: each
congruence view's payload pins `PLift (a = …)`, so its `isSome` yields the first endpoint's head.
⚠ Verified at source per view (the pinning depth differs): box/tuple pin at `.2.2.1`, the loans at
`.2.2.2.2.1`, `mutBorrow` at `.2.2.2.2.2.2.1`, `shrBorrow` at `.2.2.2.2.1`.  ⭐ With these, "`g'`
reads shape Y" and "`g`'s endpoint is box" collapse to `Value.noConfusion`. -/

/-- `asBoxB?` fires ⟹ first endpoint is a `box`. -/
theorem head_of_asBoxB {p : Variance} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (h : (g.asBoxB? hnr).isSome = true) : ∃ τ, a = .box τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.2.1.down⟩

/-- `asTupleB?` fires ⟹ first endpoint is a `tuple`. -/
theorem head_of_asTupleB {p : Variance} (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (h : (g.asTupleB? hnr).isSome = true) : ∃ σs, a = .tuple σs := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.2.1.down⟩

/-- `asMutLoanB?` fires ⟹ first endpoint is a `mutLoan`. -/
theorem head_of_asMutLoanB {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanB?.isSome = true) : ∃ α τ, a = .mutLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.1, w.2.2.2.2.1.down⟩

/-- `asShrLoanB?` fires ⟹ first endpoint is a `shrLoan`. -/
theorem head_of_asShrLoanB {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asShrLoanB?.isSome = true) : ∃ α τ, a = .shrLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.1, w.2.2.2.2.1.down⟩

/-- `asMutBorrowB?` fires ⟹ first endpoint is a `mutBorrow`. -/
theorem head_of_asMutBorrowB {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asMutBorrowB?.isSome = true) : ∃ α τp τc, a = .mutBorrow α τp τc := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.2.2.2.1.down⟩

/-- `asShrBorrowB?` fires ⟹ first endpoint is a `shrBorrow`. -/
theorem head_of_asShrBorrowB {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asShrBorrowB?.isSome = true) : ∃ α τ, a = .shrBorrow α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.1, w.2.2.2.2.1.down⟩

/-! ### The positional loan views — ⚠ `Last` pins the SECOND endpoint `b`, `First` the FIRST `a`
    (RULE-39-adjacent: the name's `Last`/`First` matches which endpoint the payload pins). -/

/-- `asMutLoanSameLast?` fires ⟹ SECOND endpoint is a `mutLoan`. -/
theorem head_of_asMutLoanSameLast {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanSameLast?.isSome = true) : ∃ α τ, b = .mutLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.1, w.2.2.2.1.down⟩

/-- `asShrLoanRightLast?` fires ⟹ SECOND endpoint is a `shrLoan`. -/
theorem head_of_asShrLoanRightLast {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asShrLoanRightLast?.isSome = true) : ∃ α τ, b = .shrLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.1, w.2.2.2.1.down⟩

/-- `asMutLoanDeadLeftFirst?` fires ⟹ FIRST endpoint is a `mutLoan`. -/
theorem head_of_asMutLoanDeadLeftFirst {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanDeadLeftFirst?.isSome = true) : ∃ α τ, a = .mutLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.1, w.2.2.2.1.down⟩

/-- `asShrLoanDeadLeftFirst?` fires ⟹ FIRST endpoint is a `shrLoan`. -/
theorem head_of_asShrLoanDeadLeftFirst {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asShrLoanDeadLeftFirst?.isSome = true) : ∃ α τ, a = .shrLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.1, w.2.2.2.1.down⟩

/-- `asMutLoanRightLast?` fires ⟹ SECOND endpoint is a `mutLoan`. -/
theorem head_of_asMutLoanRightLast {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanRightLast?.isSome = true) : ∃ α τ, b = .mutLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.1, w.2.2.2.1.down⟩

/-- `asMutLoanRightFirst?` fires ⟹ FIRST endpoint is a `mutLoan`. -/
theorem head_of_asMutLoanRightFirst {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asMutLoanRightFirst?.isSome = true) : ∃ α τ, a = .mutLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h; exact ⟨w.1, w.2.1, w.2.2.2.1.down⟩

/-! ### The gate view — ⭐⭐ pins the SECOND endpoint to `bot`/`mutBorrow`/`shrBorrow`, NEVER box/…

⭐ **This RETIRES last turn's "shape/gate overlap is a genuine gap".**  That was an over-read:
`ForgettableT` does have a `box` constructor, but `SubtypeVT.asForgetGate?` (`ForgetBack.lean:217`)
fires ONLY on covariant `bot`/`mutBorrowDeadRight`/`shrBorrowDeadRight`, whose SECOND endpoint is
`bot`/`mutBorrow`/`shrBorrow` (`SubtypeT.lean:85-105`).  ⇒ a box/tuple/loan-shaped second endpoint
is **never** gate-readable, so the gate view is head-exclusive with the congruence views after all —
the dispatcher's collapse is complete. -/
theorem head_of_asForgetGate {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asForgetGate?.isSome = true) :
    (∃ τ, b = .bot τ) ∨ (∃ α τp τc, b = .mutBorrow α τp τc) ∨ (∃ α τ, b = .shrBorrow α τ) := by
  cases g with
  | base h' =>
      simp only [Gen.asForgetGate?] at h
      cases h' with
      | covariant h₀ =>
          cases h₀ with
          | bot h1 h2 h3 h4 => exact Or.inl ⟨_, h2⟩
          | mutBorrowDeadRight h1 h2 h3 h4 h5 => exact Or.inr (Or.inl ⟨_, _, _, h1⟩)
          | shrBorrowDeadRight h1 h2 h3 h4 => exact Or.inr (Or.inr ⟨_, _, h1⟩)
          | _ => simp only [SubtypeVT.asForgetGate?] at h; exact absurd h (by simp)
      | contravariant h₀ => simp only [SubtypeVT.asForgetGate?] at h; exact absurd h (by simp)
      | invariant h₀ h₁ => simp only [SubtypeVT.asForgetGate?] at h; exact absurd h (by simp)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [Gen.asForgetGate?] at h; exact absurd h (by simp)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [Gen.asForgetGate?] at h; exact absurd h (by simp)
  | flip _ => simp only [Gen.asForgetGate?] at h; exact absurd h (by simp)
  | both _ _ => simp only [Gen.asForgetGate?] at h; exact absurd h (by simp)

/-- `asForgetGateFirst?` is contravariant-only; when it fires, the FIRST endpoint is
    `bot`/`mutBorrow`/`shrBorrow`.  (On a covariant element it is `none`, so the hypothesis is
    vacuous there — which is exactly how the dispatcher discharges it.) -/
theorem head_of_asForgetGateFirst {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asForgetGateFirst?.isSome = true) :
    (∃ τ, a = .bot τ) ∨ (∃ α τp τc, a = .mutBorrow α τp τc) ∨ (∃ α τ, a = .shrBorrow α τ) := by
  cases g with
  | base h' =>
      simp only [Gen.asForgetGateFirst?] at h
      cases h' with
      | contravariant h₀ =>
          cases h₀ with
          | bot h1 h2 h3 h4 => exact Or.inl ⟨_, h2⟩
          | mutBorrowDeadRight h1 h2 h3 h4 h5 => exact Or.inr (Or.inl ⟨_, _, _, h1⟩)
          | shrBorrowDeadRight h1 h2 h3 h4 => exact Or.inr (Or.inr ⟨_, _, h1⟩)
          | _ => simp only [SubtypeVT.asForgetGateFirst?] at h; exact absurd h (by simp)
      | covariant h₀ => simp only [SubtypeVT.asForgetGateFirst?] at h; exact absurd h (by simp)
      | invariant h₀ h₁ => simp only [SubtypeVT.asForgetGateFirst?] at h; exact absurd h (by simp)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [Gen.asForgetGateFirst?] at h; exact absurd h (by simp)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [Gen.asForgetGateFirst?] at h; exact absurd h (by simp)
  | flip _ => simp only [Gen.asForgetGateFirst?] at h; exact absurd h (by simp)
  | both _ _ => simp only [Gen.asForgetGateFirst?] at h; exact absurd h (by simp)

/-- `asAdtHeader?` fires ⟹ first endpoint is an `adt` or a `cons` (`HasAdtArgs`), never box/…. -/
theorem head_of_asAdtHeader {p : Variance} (g : Gen D Δ Γ p a b)
    (h : g.asAdtHeader?.isSome = true) :
    (∃ T αs τs, a = .adt T αs τs) ∨ (∃ T n αs τs υs, a = .cons T n αs τs υs) := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
  rcases w.ha with h1 | ⟨n, υs, h1⟩
  · exact Or.inl ⟨_, _, _, h1⟩
  · exact Or.inr ⟨_, _, _, _, _, h1⟩

/-! ## §3 — ⭐⭐ THE BOX DISPATCH (proof of concept): `g` box + `g'` read ⟹ `both` served

Collapses the 15-way `g'.HasElemView` to the box match by the head-extraction family: every
non-box view pins an endpoint of `g'` (which are `b = box`, `a = box`) to a non-box shape. -/

/-- On a **covariant** element (never `both`), `asBoxB?` *is* `asBoxF?`. -/
theorem asBoxF?_isSome_of_asBoxB?_cov (g : Gen D Δ Γ .covariant a b) (hnr : g.isRefl? = none)
    (h : (g.asBoxB? hnr).isSome = true) : (g.asBoxF? hnr).isSome = true := by
  suffices H : ∀ {p} (g : Gen D Δ Γ p a b), p = .covariant → ∀ (hnr : g.isRefl? = none),
      (g.asBoxB? hnr).isSome = true → (g.asBoxF? hnr).isSome = true from H g rfl hnr h
  intro p g hp hnr h
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | flip _ => exact h
  | both _ _ => exact absurd hp (by simp)

theorem both_box_dispatch (g : Gen D Δ Γ .covariant a b) (g' : Gen D Δ Γ .covariant b a)
    (hnr : (Gen.both g g').isRefl? = none)
    (hb : (g.asBoxF? (Gen.isRefl?_of_both_eq_none hnr)).isSome = true)
    (hv1 : g'.HasElemView (Gen.isRefl?_of_both_eq_none_right hnr)) :
    (Gen.both g g').HasElemViewQ hnr := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hb
  have ha : a = .box w.1 := w.2.2.1.down
  have hbb : b = .box w.2.1 := w.2.2.2.1.down
  simp only [Gen.HasElemView] at hv1
  rcases hv1 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact Block1Both.both_box_hasElemViewQ g g' hnr hb
      (asBoxLeF?_isSome_of_asBoxF? g' _ (asBoxF?_isSome_of_asBoxB?_cov g' _ h))
  · obtain ⟨_, hc⟩ := head_of_asTupleB g' _ h; exact absurd (hbb.symm.trans hc) (by simp)
  · rcases head_of_asAdtHeader g' h with ⟨_, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;>
      exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asShrLoanB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, _, hc⟩ := head_of_asMutBorrowB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asShrBorrowB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanSameLast g' h; exact absurd (ha.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asShrLoanRightLast g' h; exact absurd (ha.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanDeadLeftFirst g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asShrLoanDeadLeftFirst g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanRightLast g' h; exact absurd (ha.symm.trans hc) (by simp)
  · rcases head_of_asForgetGate g' h with ⟨_, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, hc⟩ <;>
      exact absurd (ha.symm.trans hc) (by simp)
  · rcases head_of_asForgetGateFirst g' h with ⟨_, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, hc⟩ <;>
      exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanRightFirst g' h; exact absurd (hbb.symm.trans hc) (by simp)

/-- On a **covariant** element, `asTupleB?` *is* `asTupleF?`. -/
theorem asTupleF?_isSome_of_asTupleB?_cov (g : Gen D Δ Γ .covariant a b) (hnr : g.isRefl? = none)
    (h : (g.asTupleB? hnr).isSome = true) : (g.asTupleF? hnr).isSome = true := by
  suffices H : ∀ {p} (g : Gen D Δ Γ p a b), p = .covariant → ∀ (hnr : g.isRefl? = none),
      (g.asTupleB? hnr).isSome = true → (g.asTupleF? hnr).isSome = true from H g rfl hnr h
  intro p g hp hnr h
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | flip _ => exact h
  | both _ _ => exact absurd hp (by simp)

/-- ⭐ The **tuple** dispatch — mechanically identical to `both_box_dispatch`, confirming the
    pattern for a second gate-excluded shape (tuple endpoints ∉ {bot, mutBorrow, shrBorrow}). -/
theorem both_tuple_dispatch (g : Gen D Δ Γ .covariant a b) (g' : Gen D Δ Γ .covariant b a)
    (hnr : (Gen.both g g').isRefl? = none)
    (hb : (g.asTupleF? (Gen.isRefl?_of_both_eq_none hnr)).isSome = true)
    (hv1 : g'.HasElemView (Gen.isRefl?_of_both_eq_none_right hnr)) :
    (Gen.both g g').HasElemViewQ hnr := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hb
  have ha : a = .tuple w.1 := w.2.2.1.down
  have hbb : b = .tuple w.2.1 := w.2.2.2.1.down
  simp only [Gen.HasElemView] at hv1
  rcases hv1 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨_, hc⟩ := head_of_asBoxB g' _ h; exact absurd (hbb.symm.trans hc) (by simp)
  · exact Block1Both.both_tuple_hasElemViewQ g g' hnr hb
      (asTupleLeF?_isSome_of_asTupleF? g' _ (asTupleF?_isSome_of_asTupleB?_cov g' _ h))
  · rcases head_of_asAdtHeader g' h with ⟨_, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;>
      exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asShrLoanB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, _, hc⟩ := head_of_asMutBorrowB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asShrBorrowB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanSameLast g' h; exact absurd (ha.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asShrLoanRightLast g' h; exact absurd (ha.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanDeadLeftFirst g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asShrLoanDeadLeftFirst g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanRightLast g' h; exact absurd (ha.symm.trans hc) (by simp)
  · rcases head_of_asForgetGate g' h with ⟨_, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, hc⟩ <;>
      exact absurd (ha.symm.trans hc) (by simp)
  · rcases head_of_asForgetGateFirst g' h with ⟨_, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, hc⟩ <;>
      exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanRightFirst g' h; exact absurd (hbb.symm.trans hc) (by simp)

end Block1Dispatch
end BorrowCheck.BC
