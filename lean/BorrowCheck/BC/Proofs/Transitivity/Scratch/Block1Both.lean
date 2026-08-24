import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Coverage

/-!
# §BOTH — the `both` constructor of block-1 emptiness (`normal_noRefl_hasElemViewQ`)

⭐ **Owner: `laneWire`.**  Standalone progress on the `both` case of
`QuantRemeasure.normal_noRefl_hasElemViewQ` (`QuantRemeasure.lean:109`, `sorry`'d),
to be wired into that induction by `laneBlock1`.  ⛔ Nothing here touches
`Step/Loans.lean`.

## Verdict (see `reports/report-laneWire-consumer.md`): **DISCHARGEABLE — OPEN pending a dispatcher.**

The `both` element is invariant, so
`HasElemViewQ (both g g') = HasElemView (both g g') ∨ IsInvGated (both g g')`.
`halvesS (both g g') = (g, g')` (`InvSplit.lean:83`), and the induction hands back
that both covariant halves are read (`HasElemViewQ`, which at `covariant` collapses to
`HasElemView`, `QuantHev.hasElemViewQ_iff_of_ne_invariant`).

⭐ **The "serve" direction is COMPLETE** — this module: eight combiners turning
"both halves read the same shape / are both gates" into `HasElemViewQ (both g g')`.
Six wrap `Coverage.both_{box,tuple,mutLoan,shrLoan,shrBorrow,mutBorrow}_covered`; two
are the invariant-gate cases via `IsInvGated` (whose halves reader is exactly `halvesS`).

⛔ **The remaining GAP is the DISPATCHER**: from `g.HasElemView ∧ g'.HasElemView`
(mismatched shapes a priori) to a *common* shape.  It is decidable by the value heads
`a`, `b` (each view's payload carries `PLift (a = box τ)` etc.), so no two views agree
on the head — but assembling that collapse across 15×15 is a proof-engineering task,
not a missing theorem, and it is what `laneBlock1` should finish on top of these
combiners.  ⛔ Not a `sorry` here — deliberately left unbuilt rather than faked.
-/

namespace BorrowCheck.BC
namespace Block1Both

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}

/-! ## §1 — the six SHAPE combiners: matched half-readers ⟹ `HasElemViewQ (both …)` -/

/-- Box: both halves read box ⟹ `both` is read. -/
theorem both_box_hasElemViewQ (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (h : (g.asBoxF? (Gen.isRefl?_of_both_eq_none hnr)).isSome = true)
    (h' : g'.asBoxLeF?.isSome = true) :
    (Gen.both g g').HasElemViewQ hnr := by
  refine Or.inl ?_
  have hb := Coverage.both_box_covered g g' hnr h h'
  unfold Gen.HasElemView
  tauto

/-- Tuple. -/
theorem both_tuple_hasElemViewQ (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (h : (g.asTupleF? (Gen.isRefl?_of_both_eq_none hnr)).isSome = true)
    (h' : g'.asTupleLeF?.isSome = true) :
    (Gen.both g g').HasElemViewQ hnr := by
  refine Or.inl ?_
  have hb := Coverage.both_tuple_covered g g' hnr h h'
  unfold Gen.HasElemView
  tauto

/-- Mutable loan. -/
theorem both_mutLoan_hasElemViewQ (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (h : g.asMutLoanF?.isSome = true) (h' : g'.asMutLoanF?.isSome = true) :
    (Gen.both g g').HasElemViewQ hnr := by
  refine Or.inl ?_
  have hb := Coverage.both_mutLoan_covered g g' h h'
  unfold Gen.HasElemView
  tauto

/-- Shared loan. -/
theorem both_shrLoan_hasElemViewQ (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (h : g.asShrLoanF?.isSome = true) (h' : g'.asShrLoanF?.isSome = true) :
    (Gen.both g g').HasElemViewQ hnr := by
  refine Or.inl ?_
  have hb := Coverage.both_shrLoan_covered g g' h h'
  unfold Gen.HasElemView
  tauto

/-- Shared borrow. -/
theorem both_shrBorrow_hasElemViewQ (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (h : g.asShrBorrowF?.isSome = true) (h' : g'.asShrBorrowF?.isSome = true) :
    (Gen.both g g').HasElemViewQ hnr := by
  refine Or.inl ?_
  have hb := Coverage.both_shrBorrow_covered g g' h h'
  unfold Gen.HasElemView
  tauto

/-- Mutable borrow. -/
theorem both_mutBorrow_hasElemViewQ (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (h : g.asMutBorrow?.isSome = true) (h' : g'.asMutBorrow?.isSome = true) :
    (Gen.both g g').HasElemViewQ hnr := by
  refine Or.inl ?_
  have hb := Coverage.both_mutBorrow_covered g g' h h'
  unfold Gen.HasElemView
  tauto

/-! ## §2 — the GATE combiners: `IsInvGated (both …)`

⭐ These are the genuinely-invariant readers — the cases the shape combiners cannot
reach.  `halvesS (both g g') _ = (g, g')` definitionally, so the gate-readers are just
the halves'. -/

/-- Both halves are forget-gates (first `IsInvGated` disjunct). -/
theorem both_gate_hasElemViewQ (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (h : g.asForgetGate?.isSome = true) (h' : g'.asForgetGate?.isSome = true) :
    (Gen.both g g').HasElemViewQ hnr :=
  Or.inr (Or.inl ⟨rfl, h, h'⟩)

/-- Left half read by `asMutLoanRightLast?`, right half a forget-gate (second
    `IsInvGated` disjunct). -/
theorem both_mutLoanRightGate_hasElemViewQ (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (h : g.asMutLoanRightLast?.isSome = true) (h' : g'.asForgetGate?.isSome = true) :
    (Gen.both g g').HasElemViewQ hnr :=
  Or.inr (Or.inr (Or.inl ⟨rfl, h, h'⟩))

/-! ## §3 — ⭐⭐ `base`@invariant is the TWIN of `both` (shared `halvesS` dispatcher)

`base (.invariant h₀ h₁)` is split by the SAME `InvSplit.halvesS` machinery as `both`
(`InvSplit.lean:65`, the `.base … invariant` arm), so the invariant-gate case is served by the
IDENTICAL `IsInvGated` shape — `halvesS (base (.invariant h₀ h₁)) rfl` are the two covariant
halves, and the two gate readers are theirs.  ⭐ These combiners are the reusable serve side for
`base`@invariant, phrased as standalone lemmas about a `base` invariant element (not tied to the
`normal_noRefl_hasElemViewQ` induction). ⚠ Unlike `both`, `base`@invariant's SHAPE views read the
**first half alone** (`SubtypeVT.asBox? (.invariant h _) = h.asBox?`), so only the gate case needs
`halvesS`; box/tuple/… are read by `h₀` directly (the remaining dispatcher work). -/

/-- ⭐ `base`@invariant, both halves forget-gates ⟹ `HasElemViewQ` (first `IsInvGated` disjunct).
    Reusable: the invariant-gate serve for a `base` element, twin of `both_gate_hasElemViewQ`. -/
theorem base_invariant_gate_hasElemViewQ {a b : Value}
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    (hnr : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.invariant h₀ h₁)).isRefl? = none)
    (hg : (InvSplit.Gen.halvesS (Gen.base (SubtypeVT.invariant h₀ h₁)) rfl).1.asForgetGate?.isSome
        = true)
    (hg' : (InvSplit.Gen.halvesS (Gen.base (SubtypeVT.invariant h₀ h₁)) rfl).2.asForgetGate?.isSome
        = true) :
    (Gen.base (SubtypeVT.invariant h₀ h₁)).HasElemViewQ hnr :=
  Or.inr (Or.inl ⟨rfl, hg, hg'⟩)

/-- ⭐ `base`@invariant, left half `asMutLoanRightLast?` + right half forget-gate (second
    `IsInvGated` disjunct).  Twin of `both_mutLoanRightGate_hasElemViewQ`. -/
theorem base_invariant_mutLoanRightGate_hasElemViewQ {a b : Value}
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    (hnr : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.invariant h₀ h₁)).isRefl? = none)
    (hg : (InvSplit.Gen.halvesS (Gen.base (SubtypeVT.invariant h₀ h₁)) rfl).1.asMutLoanRightLast?.isSome
        = true)
    (hg' : (InvSplit.Gen.halvesS (Gen.base (SubtypeVT.invariant h₀ h₁)) rfl).2.asForgetGate?.isSome
        = true) :
    (Gen.base (SubtypeVT.invariant h₀ h₁)).HasElemViewQ hnr :=
  Or.inr (Or.inr (Or.inl ⟨rfl, hg, hg'⟩))

/-! ## §4 — ⭐⭐ The MIXED-loan combiners (third/fourth `IsInvGated` disjuncts)

These are the reusable serve side for the widened gate: a `both` whose two halves each read
**some** `mutLoan`-family view (congruence `asMutLoanF?` OR a specialized positional view
`asMutLoanSameLast?`/`asMutLoanRightLast?`/`asMutLoanDeadLeftFirst?`) is `HasElemViewQ`.  This is
exactly the mixed sliver `both(base(specialized-loan), subst-loan)`: `base(mutLoanSame)` supplies
the left `asMutLoanSameLast?`, `subst-mutLoan` supplies the right `asMutLoanF?`. -/

/-- ⭐ `both` with both halves reading some `mutLoan`-family view ⟹ `HasElemViewQ`
    (third `IsInvGated` disjunct).  Closes the mutLoan mixed sliver. -/
theorem both_mutLoanMixed_hasElemViewQ (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (h : g.asMutLoanF?.isSome = true ∨ g.asMutLoanSameLast?.isSome = true ∨
        g.asMutLoanRightLast?.isSome = true ∨ g.asMutLoanDeadLeftFirst?.isSome = true)
    (h' : g'.asMutLoanF?.isSome = true ∨ g'.asMutLoanSameLast?.isSome = true ∨
        g'.asMutLoanRightLast?.isSome = true ∨ g'.asMutLoanDeadLeftFirst?.isSome = true) :
    (Gen.both g g').HasElemViewQ hnr :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h, h'⟩)))

/-- ⭐ `both` with both halves reading some `shrLoan`-family view ⟹ `HasElemViewQ`
    (fourth `IsInvGated` disjunct).  Closes the shrLoan mixed sliver. -/
theorem both_shrLoanMixed_hasElemViewQ (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (h : g.asShrLoanF?.isSome = true ∨ g.asShrLoanRightLast?.isSome = true ∨
        g.asShrLoanDeadLeftFirst?.isSome = true)
    (h' : g'.asShrLoanF?.isSome = true ∨ g'.asShrLoanRightLast?.isSome = true ∨
        g'.asShrLoanDeadLeftFirst?.isSome = true) :
    (Gen.both g g').HasElemViewQ hnr :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h, h'⟩)))

end Block1Both
end BorrowCheck.BC
