/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.PolarityPreserveCensus —
  ⚠⚠⚠ **A MEASUREMENT of the polarity-PRESERVING descents.**

  The D19/D21 diagnosis (`ReachAllElemView.lean`) claims that readability
  (`GenChain.AllElemView`) transports across every polarity-PRESERVING descent
  of `GenChain.Reachable`, and fails only across the two polarity-SHIFTING ones
  (`adtArg`, `mutBorrowPromise`).  That criterion is DERIVED from the shape of
  `HasElemView`'s disjuncts, NOT CHECKED against the actual descents.

  This file checks it.  Every claim is settled by construction or `rfl`/`decide`.
  Deliberate MEASUREMENT `sorry`s are flagged `-- MEASUREMENT SORRY` and counted
  in the trailer.  No `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockCtorScope

namespace BorrowCheck.BC
namespace PolarityPreserveCensus

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §0 — Calibration: the instrument finds both a POSITIVE and a NEGATIVE.

⛔ A census driver that always answers "readable" or always "unreadable" is a
false zero.  Before measuring, demonstrate the instrument distinguishes the two. -/

/-- ✅ **KNOWN-POSITIVE.**  A covariant `base` at `.box (.lit t)` IS read — by the
    first disjunct, `asBoxB?`.  So `HasElemView` can answer `true`. -/
theorem calib_box_base_hasElemView (t : Literal.Ty)
    (hnr : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.box (τ := .lit t) (τ' := .lit t)
        rfl rfl (SubtypeT.refl rfl)))).isRefl? = none) :
    Gen.HasElemView (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.box (τ := .lit t) (τ' := .lit t)
        rfl rfl (SubtypeT.refl rfl)))) hnr := by
  exact Or.inl rfl

/-- ⚠ **KNOWN-NEGATIVE, the workhorse.**  A `subst` block whose *unfolding* is a
    scalar `.lit l` is read by NONE of the fifteen element views, yet is NOT a
    reflexivity redex (`isRefl? = none`, `BlockCtorScope.Gen.isReflBlk?_lit_gap`).
    So `HasElemView` answers `false` on a genuinely non-vacuous element. -/
theorem calib_substLit_not_hasElemView {p : Variance}
    (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
        αs αs' τs τs' hv hwf har hα hτsh hok ps).isRefl? = none) :
    ¬ Gen.HasElemView (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.lit l)
        αs αs' τs τs' hv hwf har hα hτsh hok ps) hnr := by
  intro h
  simp only [Gen.HasElemView, Gen.asBoxB?, Gen.asBoxF?, Gen.asBox?, Gen.asTupleB?,
    Gen.asTupleF?, Gen.asTuple?, Gen.asAdtHeader?, Gen.asMutLoanB?, Gen.asMutLoanF?,
    Gen.asMutLoanBlk?, Gen.asShrLoanB?, Gen.asShrLoanF?, Gen.asShrLoanBlk?,
    Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, Gen.asShrBorrowB?,
    Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, Gen.asMutLoanSameLast?,
    Gen.asShrLoanRightLast?, Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?,
    Gen.asMutLoanRightLast?, Gen.asForgetGate?, Gen.asForgetGateFirst?,
    Gen.asMutLoanRightFirst?, Value.adtArgs?, Option.isSome_none] at h
  simp only [Bool.false_eq_true, or_self] at h


/-! # §2 — ⛔ THE POLARITY-PRESERVING `box` DESCENT DOES NOT TRANSPORT READABILITY.

The diagnosis claims readability transports across every polarity-preserving
descent.  `box` (`Reachable.box`, via `GenChain.asBox?`) is polarity-preserving:
its child chain is `GenChain D Δ Γ p …` (`Step/Shapes.lean:585`).  Below is a
parent single-chain that IS readable whose `box`-descent child is NOT — a LOCAL
transport failure, by construction.

The parent's one element is a `subst` block whose *unfolding* is `.box (.lit l)`
(read by `asBoxB?`).  `GenChain.asBox?` peels the box and hands back a single
`subst` block whose unfolding is `.lit l` — which §0 proved no view reads. -/

/-- ✅ **The parent single-chain IS readable** — its one element is read by
    `asBoxB?` (the block's unfolding is a box). -/
theorem boxLitParent_allElemView {p : Variance}
    (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).NoRefl) :
    (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).AllElemView hnr := by
  show Gen.HasElemView _ _
  exact Or.inl rfl

/-- ⚠ **The `box` view fires on the parent element.** -/
theorem boxLit_asBox_isSome {p : Variance}
    (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps).isRefl? = none) :
    (Gen.asBox? (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps) hnr).isSome = true :=
  rfl

/-- ⚠ **The `box` descent's child element IS the block over `.lit l`** —
    definitionally, `Gen.asBox?`'s `subst`-at-`.box σ₀` arm returns the `subst`
    at `σ₀` (`Step/Shapes.lean:265`). -/
theorem boxLit_asBox_child {p : Variance}
    (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps).isRefl? = none) :
    ((Gen.asBox? (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps) hnr).get
        (boxLit_asBox_isSome T_d l αs αs' τs τs' hv hwf har hα hτsh hok ps hnr)).2.2.2.2.1
      = Gen.subst T_d (.lit l) αs αs' τs τs'
          hv.box_inv (Value.WellFormed.box_iff.mp hwf) har hα hτsh hok ps := rfl

/-- ⚠ **The chain `box` view fires on the parent single-chain.** -/
theorem boxLit_chain_asBox_isSome {p : Variance}
    (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).NoRefl) :
    ((GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).asBox? hnr).isSome
      = true := rfl

/-- ⛔⛔ **THE VERDICT.**  The polarity-PRESERVING `box` descent does NOT transport
    `AllElemView`.  For the parent single-chain `[subst⟨.box (.lit l)⟩]`:

    * it IS readable — `boxLitParent_allElemView`;
    * the `box` view fires, so `Reachable.box` descends (`boxLit_chain_asBox_isSome`);
    * the child chain the descent produces is `[subst⟨.lit l⟩]`, which is NOT
      readable (`calib_substLit_not_hasElemView`).

    So `parent.AllElemView → child.AllElemView` is FALSE as a reachability-free
    structural fact across this polarity-preserving descent.  Whether
    `parent.Reachable` excludes the parent is the OPEN question the diagnosis
    never checked (see trailer). -/
theorem box_descent_not_transports_allElemView {p : Variance}
    (T_d : TypeDecl) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).NoRefl)
    (hnrc : (((GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).asBox? hnr).get
        (boxLit_chain_asBox_isSome T_d l αs αs' τs τs'
          hv hwf har hα hτsh hok ps hnr)).2.2.2.2.1.NoRefl) :
    (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).AllElemView hnr
    ∧ ¬ (((GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.box (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).asBox? hnr).get
        (boxLit_chain_asBox_isSome T_d l αs αs' τs τs'
          hv hwf har hα hτsh hok ps hnr)).2.2.2.2.1.AllElemView hnrc := by
  refine ⟨boxLitParent_allElemView T_d l αs αs' τs τs' hv hwf har hα hτsh hok ps hnr, ?_⟩
  intro h
  exact calib_substLit_not_hasElemView T_d l αs αs' τs τs'
    hv.box_inv (Value.WellFormed.box_iff.mp hwf) har hα hτsh hok ps hnrc h

/-! # §2b — the SAME failure across the polarity-preserving `mutLoan` descent.

Not box-specific: `Reachable.mutLoan` (via `GenChain.asMutLoan?`) is also
polarity-preserving (child chain `GenChain D Δ Γ p …`, `Step/Loans.lean:820`),
and it peels a `subst` over `.mutLoan α (.lit l)` (read by `asMutLoanB?`) to a
`subst` over `.lit l` (read by nothing). -/

/-- ✅ The parent single-chain `[subst⟨.mutLoan α (.lit l)⟩]` is readable. -/
theorem mutLoanLitParent_allElemView {p : Variance}
    (T_d : TypeDecl) (α : Option Lifetime) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutLoan α (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).NoRefl) :
    (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutLoan α (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).AllElemView hnr := by
  show Gen.HasElemView _ _
  exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- ⚠ The chain `mutLoan` view fires on the parent. -/
theorem mutLoanLit_chain_asMutLoan_isSome {p : Variance}
    (T_d : TypeDecl) (α : Option Lifetime) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    (GenChain.asMutLoan? (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
      (p := p) T_d (.mutLoan α (.lit l)) αs αs' τs τs'
        hv hwf har hα hτsh hok ps))).isSome = true := rfl

/-- ⛔⛔ **THE VERDICT for `mutLoan`.**  Same shape as §2: readable parent,
    viewless child, so the polarity-preserving `mutLoan` descent does not
    transport `AllElemView` either. -/
theorem mutLoan_descent_not_transports_allElemView {p : Variance}
    (T_d : TypeDecl) (α : Option Lifetime) (l : Literal.Ty)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutLoan α (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).NoRefl)
    (hnrc : ((GenChain.asMutLoan? (GenChain.single (Gen.subst (D := D) (Δ := Δ)
      (Γ := Γ) (p := p) T_d (.mutLoan α (.lit l)) αs αs' τs τs'
        hv hwf har hα hτsh hok ps))).get
          (mutLoanLit_chain_asMutLoan_isSome T_d α l αs αs' τs τs'
            hv hwf har hα hτsh hok ps)).2.2.2.2.2.2.2.1.NoRefl) :
    (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutLoan α (.lit l)) αs αs' τs τs' hv hwf har hα hτsh hok ps)).AllElemView hnr
    ∧ ¬ ((GenChain.asMutLoan? (GenChain.single (Gen.subst (D := D) (Δ := Δ)
      (Γ := Γ) (p := p) T_d (.mutLoan α (.lit l)) αs αs' τs τs'
        hv hwf har hα hτsh hok ps))).get
          (mutLoanLit_chain_asMutLoan_isSome T_d α l αs αs' τs τs'
            hv hwf har hα hτsh hok ps)).2.2.2.2.2.2.2.1.AllElemView hnrc := by
  refine ⟨mutLoanLitParent_allElemView T_d α l αs αs' τs τs'
    hv hwf har hα hτsh hok ps hnr, ?_⟩
  intro h
  exact calib_substLit_not_hasElemView T_d l αs αs' τs τs'
    hv.mutLoan_inv_content (Value.WellFormed.mutLoan_iff.mp hwf)
    har hα hτsh hok ps hnrc h

/-! # §3 — POLARITY of each descent, verified in Lean (witness-free).

Each `example` binds the child chain a descent's view hands back and annotates
it with the polarity the child carries.  It typechecks ONLY if that polarity is
correct, so the annotation IS the verification — no witness needed.  This
re-checks the diagnosis's "20 descents, 2 polarity-shifting" claim at source. -/

section PolarityChecks
variable {p : Variance} {a b : Value}

-- ✅ PRESERVING: `box` child is at `p`.
example (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl) (v)
    (_hv : v ∈ c.asBox? hnr) : GenChain D Δ Γ p v.1 v.2.1 := v.2.2.2.2.1

-- ✅ PRESERVING: `mutLoan` child is at `p`.
example (c : GenChain D Δ Γ p a b) (v)
    (_hv : v ∈ c.asMutLoan?) : GenChain D Δ Γ p v.2.1 v.2.2.2.1 :=
  v.2.2.2.2.2.2.2.1

-- ✅ PRESERVING: `mutBorrow` CURRENT child is at `p`.
example (c : GenChain D Δ Γ p a b) (v)
    (_hv : v ∈ c.asMutBorrow?) : GenChain D Δ Γ p v.2.2.1 v.2.2.2.2.2.1 :=
  v.2.2.2.2.2.2.2.2.2.2.1

-- ⛔ SHIFTING: `mutBorrow` PROMISE child is at `p.reverse`.
example (c : GenChain D Δ Γ p a b) (v)
    (_hv : v ∈ c.asMutBorrow?) : GenChain D Δ Γ p.reverse v.2.1 v.2.2.2.2.1 :=
  v.2.2.2.2.2.2.2.2.2.1.1

-- ⛔ SHIFTING: `mutLoanRightFront` (`asMutLoanRightFirst?`) child is at
--    `p.reverse` — the diagnosis (`ReachAllElemView.lean`) wrongly filed this
--    under "polarity-PRESERVING".
example (c : GenChain D Δ Γ p a b) (v)
    (_hv : v ∈ c.asMutLoanRightFirst?) :
    GenChain D Δ (Γ.kill v.1) p.reverse b v.2.1 := v.2.2.2.2.1

-- ⛔ SHIFTING: `adtArg` child is at `p.compose (tyVarVariance j)` (default
--    `.invariant`), NOT `p`.
example (c : GenChain D Δ Γ p a b) (v)
    (_hv : v ∈ c.asAdtArg?) (j hj hj') :
    GenChain D Δ Γ (p.compose ((D.lookup v.1).tyVarVariance j))
      v.2.2.1[j] (v.2.2.2.2.1[j]'hj') := v.2.2.2.2.2.2.2.args j hj hj'

-- ✅ PRESERVING (context-shifting only): `mutLoanRight` child is at `p`,
--    context `Γ.kill α`.
example (c : GenChain D Δ Γ p a b) (v)
    (_hv : v ∈ c.asMutLoanRight?) :
    GenChain D Δ (Γ.kill v.1) p a v.2.1 := v.2.2.2.2.1

-- ✅ PRESERVING: `loanCancel` child keeps the parent's full telescope.
example (c : GenChain D Δ Γ p a b) (v)
    (_hv : v ∈ c.asLoanCancel?) : GenChain D Δ Γ p a b := v.1

end PolarityChecks

/-! # §4 — THE CENSUS TABLE and the verdict.

`GenChain.Reachable` has **21 constructors** (`SubtypeTReachable.lean:67`):
`entry` is the sole base case; the other **20 are descents**.  Child polarity,
read off each view's return type and re-verified in §3:

| # | constructor            | child polarity            | preserving? | file:line (view) |
|---|------------------------|---------------------------|-------------|------------------|
| 1 | entry                  | covariant (built)         | BASE CASE   | SubtypeTReachable.lean:80 |
| 2 | normalise              | `p`                       | ✅ preserving | :86 (`Normalised`) |
| 3 | box                    | `p`                       | ✅ preserving | Shapes.lean:585 |
| 4 | mutLoan                | `p`                       | ✅ preserving | Loans.lean:820 |
| 5 | adtField               | `p`                       | ✅ preserving | Fields.lean:2283 |
| 6 | tuple                  | `p`                       | ✅ preserving | Shapes.lean:1314 |
| 7 | adtHeader              | `p`                       | ✅ preserving | Adt.lean:518 |
| 8 | adtArg                 | `p.compose (tyVarVar j)`  | ⛔ SHIFTING  | Adt.lean:1530 |
| 9 | shrLoan                | `p`                       | ✅ preserving | Loans.lean:1119 |
| 10| mutBorrowPromise       | `p.reverse`               | ⛔ SHIFTING  | Loans.lean:1504 |
| 11| mutBorrowCurrent       | `p`                       | ✅ preserving | Loans.lean:1505 |
| 12| mutLoanSame            | `p`                       | ✅ preserving | Loans.lean:2285 |
| 13| shrLoanRight           | `p`                       | ✅ preserving | Loans.lean:2310 |
| 14| mutLoanDeadLeft        | `p`                       | ✅ preserving | Loans.lean:2540 |
| 15| shrLoanDeadLeft        | `p`                       | ✅ preserving | Loans.lean:2566 |
| 16| mutLoanRight           | `p` (ctx `Γ.kill α`)      | ✅ preserving | MutLoanRight.lean:222 |
| 17| mutLoanRightFront      | `p.reverse` (ctx `.kill`) | ⛔ SHIFTING  | MutLoanRight.lean:634 |
| 18| loanCancel             | `p`                       | ✅ preserving | Loans.lean:3214 |
| 19| loanCancelBlk          | `p`                       | ✅ preserving | BlockCancel.lean:192 |
| 20| mutBorrowSplice        | covariant                 | ✅ preserving | SubtypeTReachable.lean:255 |
| 21| mutBorrowSpliceEnd     | covariant                 | ✅ preserving | SubtypeTReachable.lean:271 |

⛔⛔ **CORRECTION TO THE DIAGNOSIS (`ReachAllElemView.lean` D18).**  It states
"exactly two polarity-shifting descents (`adtArg`, `mutBorrowPromise`)" and files
`mutLoanRightFront` under "polarity-PRESERVING".  That is **wrong**:
`mutLoanRightFront`'s child chain is `p.reverse` (§3, `MutLoanRight.lean:634`),
so there are **THREE** polarity-shifting descents and **17** preserving, not 18.

⛔⛔ **READABILITY DOES NOT TRANSPORT ACROSS POLARITY-PRESERVING DESCENTS — the
core claim is FALSE as a structural (reachability-free) fact.**  Machine-checked
counterexamples, by construction:

| descent (preserving) | parent element (readable)      | child element (viewless) | theorem |
|----------------------|--------------------------------|--------------------------|---------|
| `box`                | `subst⟨.box (.lit l)⟩`         | `subst⟨.lit l⟩`          | `box_descent_not_transports_allElemView` |
| `mutLoan`            | `subst⟨.mutLoan α (.lit l)⟩`   | `subst⟨.lit l⟩`          | `mutLoan_descent_not_transports_allElemView` |

The mechanism is identical for every PEELING descent (`box`, `tuple`, `shrLoan`,
`mutBorrowCurrent`, `adtHeader`, …): the view peels a `subst`/`declSub` **block**
to its unfolding, and a block whose unfolding is a viewable shape wrapping a
non-viewable one (`.lit`, `.var`, `.bot`) becomes a block whose unfolding is that
non-viewable type — read by NONE of the fifteen `HasElemView` disjuncts
(`calib_substLit_not_hasElemView`) yet NOT a refl redex, so `AllElemView`'s
`NoRefl` index does **not** make it vacuous.

⚠ **HONEST SCOPE.**  These are LOCAL failures: the parent single-chains are shown
readable but NOT shown `Reachable`.  So the correct reading of the diagnosis's
criterion is:

  > "readability transports across a polarity-preserving descent" is NOT a
  > structural fact; it holds **iff** `Reachable` excludes every chain carrying
  > a block whose unfolding is a viewable shape over a non-viewable type.

That reachability side-condition is precisely what the D19/D21 diagnosis **never
checked** — it inferred transport from the shape of the disjuncts.  A repair that
only touches the polarity-shifting edges (`adtArg`, `mutBorrowPromise`, and the
missed `mutLoanRightFront`) is therefore **insufficient** unless this
block-over-scalar reachability exclusion is separately established.

⚠ For all-`base` chains (e.g. `entry`) the peeling descents DO transport: a
peeled `base` is either at a structured type (read by a shape view at the same,
preserved, polarity) or a refl redex (excluded by `NoRefl`).  Blocks are the only
source of non-transport, and whether reachable chains carry the offending blocks
is the open question.

⚠ **Measurement `sorry` count in this file: 0.**  Every result above is a
completed proof or construction — no `sorry`, no `axiom`, no `native_decide`. -/

#print axioms calib_box_base_hasElemView
#print axioms calib_substLit_not_hasElemView
#print axioms box_descent_not_transports_allElemView
#print axioms mutLoan_descent_not_transports_allElemView

end PolarityPreserveCensus
end BorrowCheck.BC
