/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantHev —
  ⭐ **laneQuant's WORKING module (UNREGISTERED — do not add to `Scratch.lean`).**

  Subject: the FIRST of the three "at arbitrary states" obligations,
  `hev : w.1.AllElemViewQ w.2.2.2.1` of `Assembly.globalCoverageA`, in the form
  actually needed by `FallThrough.CoverageProvider`:

      ∀ Γ p a b (c : GenChain D Δ Γ p a b), c.Reachable → c.Fresh →
        ∀ (w : Normalised c), w.1.AllElemViewQ w.2.2.2.1

  ⚠ This file is a MEASUREMENT + REFUTATION lane.  See
  `reports/report-laneQuant-arbitrary-states.md` for the running verdict.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.PolarityPreserveCensus

namespace BorrowCheck.BC
namespace QuantHev

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — the `Q` widening is INERT off `invariant`

⭐ `Gen.HasElemViewQ` widens `Gen.HasElemView` by `Gen.IsInvGated`, and
`Gen.IsInvGated` is guarded by `∃ hp : p = .invariant`.  So at **every**
non-invariant polarity the widening adds nothing at all.

⚠ **Why this matters.**  The `hev` refutation this lane needs to check
(`ReachableBlockScalar`, `PolarityPreserveCensus`) lives at `.covariant`.  The
question "does the `AllElemViewQ` weakening rescue `hev`?" therefore has a
one-line answer at covariant polarity: **no, it cannot**. -/

/-- **Every clause of `Gen.IsInvGated` begins by asserting the polarity.**
    ⭐ REPAIR (2026-08-26, laneFR): `Gen.IsInvGated` grew from two clauses to
    **four** (`GlobalCoverage.lean:1228`; the mutable-loan and shared-loan
    families were added), and this file's `rintro` still destructured two — the
    committed rot that made `QuantHev` red in live, `-w4` and `-w5` alike.
    Factoring the polarity extraction out makes the repair local and the
    downstream proofs clause-count-independent. -/
theorem isInvGated_polarity {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : Gen.IsInvGated g) : p = .invariant := by
  obtain ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ := h
  case inl h => exact hp
  case inr.inl h => exact hp
  case inr.inr.inl h => exact hp
  case inr.inr.inr h => exact hp

/-- ✅ `Gen.IsInvGated` is FALSE at any non-invariant polarity. -/
theorem not_isInvGated_of_ne_invariant {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hne : p ≠ .invariant) : ¬ Gen.IsInvGated g :=
  fun h => hne (isInvGated_polarity g h)

/-- ✅ **THE INERTNESS LEMMA.**  Off `invariant`, `HasElemViewQ` *is*
    `HasElemView`. -/
theorem hasElemViewQ_iff_of_ne_invariant {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) (hne : p ≠ .invariant) :
    Gen.HasElemViewQ g hnr ↔ Gen.HasElemView g hnr :=
  ⟨fun h => h.elim id (fun hg => absurd hg (not_isInvGated_of_ne_invariant g hne)),
   Or.inl⟩

/-- ✅ **The chain-level inertness lemma.** -/
theorem allElemViewQ_iff_of_ne_invariant {p : Variance} (hne : p ≠ .invariant) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
      (c.AllElemViewQ hnr ↔ c.AllElemView hnr)
  | _, _, .single g, hnr => hasElemViewQ_iff_of_ne_invariant g hnr hne
  | _, _, .cons g t, hnr =>
      and_congr (hasElemViewQ_iff_of_ne_invariant g hnr.1 hne)
        (allElemViewQ_iff_of_ne_invariant hne t hnr.2)

/-! # §2 — the workhorse negative survives the widening at EVERY polarity

`PolarityPreserveCensus.calib_substLit_not_hasElemView` says a `subst` block whose
unfolding is a scalar `.lit l` is read by none of the fifteen element views.  §2
adds: it is not invariant-gated either — *at any polarity, including
`invariant`* — so it is not `HasElemViewQ` either. -/

/-- ✅ A `subst` block over a scalar is NOT invariant-gated, at any polarity. -/
theorem substLit_not_isInvGated {p : Variance}
    (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    ¬ Gen.IsInvGated (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
        αs αs' τs τs' hv hwf har hα hτsh hok ps) := by
  intro h
  obtain ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ := h
  case inl =>
    simp [InvSplit.Gen.halvesS, Gen.asForgetGate?, Gen.asMutLoanRightLast?]
      at h1 h2
  case inr.inl =>
    simp [InvSplit.Gen.halvesS, Gen.asForgetGate?, Gen.asMutLoanRightLast?]
      at h1 h2
  case inr.inr.inl =>
    simp [InvSplit.Gen.halvesS, Gen.asMutLoanF?, Gen.asMutLoanSameLast?,
      Gen.asMutLoanRightLast?, Gen.asMutLoanDeadLeftFirst?,
      Gen.asMutLoanBlk?] at h1 h2
  case inr.inr.inr =>
    simp [InvSplit.Gen.halvesS, Gen.asShrLoanF?, Gen.asShrLoanRightLast?,
      Gen.asShrLoanDeadLeftFirst?, Gen.asShrLoanBlk?] at h1 h2

/-- ⛔ **The workhorse negative, widened.**  No `HasElemViewQ` either. -/
theorem substLit_not_hasElemViewQ {p : Variance}
    (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
        αs αs' τs τs' hv hwf har hα hτsh hok ps).isRefl? = none) :
    ¬ Gen.HasElemViewQ (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
        αs αs' τs τs' hv hwf har hα hτsh hok ps) hnr := by
  rintro (h | h)
  · exact PolarityPreserveCensus.calib_substLit_not_hasElemView
      T_d l αs αs' τs τs' hv hwf har hα hτsh hok ps hnr h
  · exact substLit_not_isInvGated T_d l αs αs' τs τs' hv hwf har hα hτsh hok ps h


/-! # §3 — ⚠ WANTED, NOT PROVED (described by statement, never by name)

To turn the inherited `ReachableBlockScalar` refutation into an end-to-end
machine-checked refutation of `QuantProvider.HevQuant`, one lemma is missing and
it is stated here in prose deliberately, so that nothing downstream can cite a
declaration that does not exist:

> *for every `g : Gen D Δ Γ p a b` such that `a` is a `Value.lit` or `b` is a
> `Value.lit`, and every proof `hnr : g.isRefl? = none`, `Gen.HasElemView g hnr`
> is false.*

Measured status (laneQuant, this session): the `subst` case of that induction
closes by `cases σ <;> simp_all [<the twenty-nine view unfoldings>]`; the `base`
case needs a case split on the `SubtypeT` derivation and did **not** close with
the same simp set; `flip`/`both` need the symmetric induction hypothesis, which
is why the statement above is stated with the endpoint disjunction rather than
on the left endpoint alone.  ⛔ Not landed; do not cite it as existing. -/

/-! # §4 — ⛔⛔ **RETRACTION OF THIS LANE'S OWN PART I `hev` VERDICT**

Part I of `reports/report-laneQuant-arbitrary-states.md` reported `hev` as
REFUTED, on the strength of `ReachableBlockScalar` (a `Reachable` chain carrying a
`subst` block over a scalar) plus §2 above (the `Q` widening cannot rescue that
element).  §2 stands.  ⛔ **The verdict does not.**

`hev` is required of `w.1`, and `Normalised` carries `w.1.Normal`
(`SubtypeTReachable.lean`, `abbrev Normalised`, second field).  `GenChain.Normal`
is *"every element has `handOut? = none`"* (`Step/Normalise.lean`,
`def GenChain.Normal`).  And `Gen.handOut?` has an arm

```lean
  | .subst T_d (.lit l) αs αs' τs τs' _ _ _ _ _ _ _ => some ⟨.base (Gen.litRefl …).1, …⟩
```

⇒ **a `subst` block over a scalar is NOT `Normal`**, so it can never appear in
`w.1` at all.  The refutation was of `Reachable → AllElemView`, a statement
strictly stronger than `hev`, which additionally has `Normal`.

⭐ And the block does not merely fail `Normal` — `handOut?` **replaces it with a
`base` reflexivity**, which `Gen.isRefl?` *does* recognise, so `GenChain.dropRefls`
then removes it.  ⇒ `BlockCtorScope.lean` Part L's *"nothing recognises a block
that is one, so the chain never collapses"* is **STALE**: the `handOut?` pass and
the `dropRefls` pass compose to eliminate exactly this element.  ⛔ Not my file;
flagged, not fixed. -/

/-- ⛔ **THE RETRACTING FACT.**  A `subst` block over a scalar hands out. -/
theorem substLit_handOut_isSome {p : Variance}
    (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).handOut?.isSome = true := rfl

/-- ⛔ **Hence it is not `Normal`** — the single-element chain fails `GenChain.Normal`. -/
theorem substLit_not_normal {p : Variance}
    (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    ¬ (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
      αs αs' τs τs' hv hwf har hα hτsh hok ps)).Normal := by
  intro h
  have := substLit_handOut_isSome (D := D) (Δ := Δ) (Γ := Γ) (p := p)
    T_d l αs αs' τs τs' hv hwf har hα hτsh hok ps
  rw [show (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
    αs αs' τs τs' hv hwf har hα hτsh hok ps)).Normal =
      ((Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
        αs αs' τs τs' hv hwf har hα hτsh hok ps).handOut? = none) from rfl] at h
  rw [h] at this
  exact Bool.noConfusion this

/-- ⛔ **The head of a `Normal` `cons` hands out nothing** — so with
    `substLit_handOut_isSome` the gap-E element cannot sit at any position of a
    `Normal` chain either. -/
theorem head_handOut_none_of_normal {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (h : (GenChain.cons g t).Normal) : g.handOut? = none := h.1

/-- ⛔ **…and the tail of a `Normal` chain is `Normal`**, so the exclusion
    propagates to every position by induction on the chain. -/
theorem tail_normal_of_normal {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (h : (GenChain.cons g t).Normal) : t.Normal := h.2

end QuantHev
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.QuantHev.not_isInvGated_of_ne_invariant
#print axioms BorrowCheck.BC.QuantHev.hasElemViewQ_iff_of_ne_invariant
#print axioms BorrowCheck.BC.QuantHev.allElemViewQ_iff_of_ne_invariant
#print axioms BorrowCheck.BC.QuantHev.substLit_not_isInvGated
#print axioms BorrowCheck.BC.QuantHev.substLit_not_hasElemViewQ
#print axioms BorrowCheck.BC.QuantHev.substLit_handOut_isSome
#print axioms BorrowCheck.BC.QuantHev.substLit_not_normal
#print axioms BorrowCheck.BC.QuantHev.head_handOut_none_of_normal
#print axioms BorrowCheck.BC.QuantHev.tail_normal_of_normal
end Audit
