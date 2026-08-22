/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage —
  **the global coverage theorem: statement and skeleton.**

  `composeFuel` (`SubtypeTCompose.lean:1863`) ends in an eighteen-way dispatch
  cascade whose fall-through is the last `sorry` in the `BC` build.  That
  `sorry` is a **totality obligation on a `match`**: only a theorem saying "on
  every chain in `composeFuel`'s domain, at least one of the eighteen views
  answers `some`" can discharge it.  Per-view lemmas cannot.

  This module writes that theorem down — statement first, every unknown an
  explicit named hypothesis, every remaining gap an explicit `sorry` with a
  docstring saying precisely what it asks for, how hard it looks and what
  merged work already bears on it.  It is deliberately a *decomposition*, not
  a proof.

  ⚠ **Scratch module.**  Outside `BorrowCheck.BC`'s import closure, so none of
  its `sorry`s reaches `Subtype.trans` or `Forgettable.of_subtype`.  What
  promotion would require is recorded in §9.

  Namespace `BorrowCheck.BC.GlobalCoverage`, disjoint from
  `BorrowCheck.BC.Coverage` and `BorrowCheck.BC.NoDeclSub`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {p : Variance} {a b m : Value}

/-! # §1 — What the dispatch actually reads

Read off the definitions, not off the residue tables.  `composeFuel`'s eighteen
guards answer `none` for exactly one reason each: a **view of `w.1`** answered
`none` (§63.10.1 of `reports/report-nodes-gate-agent.md`; no guard depends on
the result of the recursive call, `rec` being total).

The chain views come in **four shapes**, and this — not a shape partition of
`Value` — is the real spine of a coverage argument.

| shape | views | what it needs |
|---|---|---|
| **uniform walk** | `asBox?`, `asTuple?`, `asMutLoan?`, `asShrLoan?`, `asMutBorrow?`, `asShrBorrow?`, `asAdtHeader?` | **every** element carries the matching element view |
| **end read** | `asMutLoanSame?`, `asShrLoanRight?` | only the **last** element is read |
| **first read** | `asMutLoanDeadLeft?`, `asShrLoanDeadLeft?`, `asMutLoanRight?` | only the **first** element is read |
| **segment scan** | `asLoanCancel?` | some **adjacent pair** admits a local rewrite or contraction |

`GenChain.asMutLoanSame?` (`Step/Loans.lean:2182`) is the model of the second
row: its `cons` arm is `match t.asMutLoanSame? with | none => none | some w =>
some ⟨…, .cons g w…⟩` — the head `g` is never inspected.  `GenChain.asMutLoan?`
(`:815`) is the model of the first: `match g.asMutLoanB?, c.asMutLoan? with`.

So a chain fires iff

* it is **uniform** in one comparison family, **or**
* its **last** element is an introduction, **or**
* its **first** element is an elimination, **or**
* some **adjacent pair** admits a local step moving it towards one of those.

That is exactly the disjunction `GenChain.mutLoanFragment_covered`
(`Step/Loans.lean:3947`) proves on the mutable-loan fragment, and exactly the
shape generalised below. -/

/-- **The element is read by at least one of the fourteen element views.**

    The `B?` variants are the ones the chain views call, and they see through
    one `Gen.flip` (`…F?`, §70) and one `Gen.both` (`…B?`, §71).  `asAdtHeader?`,
    the introduction/elimination readers and the two forget-gate readers have no
    wrapper level and are called directly. -/
def _root_.BorrowCheck.BC.Gen.HasElemView (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) : Prop :=
  (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
  g.asAdtHeader?.isSome = true ∨
  g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
  g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true ∨
  g.asMutLoanSameLast?.isSome = true ∨ g.asShrLoanRightLast?.isSome = true ∨
  g.asMutLoanDeadLeftFirst?.isSome = true ∨
  g.asShrLoanDeadLeftFirst?.isSome = true ∨
  g.asMutLoanRightLast?.isSome = true ∨ g.asForgetGate?.isSome = true ∨
  g.asForgetGateFirst?.isSome = true

/-- **Every element of the chain is read by some element view.** -/
def _root_.BorrowCheck.BC.GenChain.AllElemView : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.NoRefl → Prop
  | _, _, .single g, hnr => Gen.HasElemView g hnr
  | _, _, .cons g t, hnr => Gen.HasElemView g hnr.1 ∧ BorrowCheck.BC.GenChain.AllElemView t hnr.2

/-! # §2 — ⚠⚠ A CORRECTION TO THE RESIDUE TABLES, machine-checked

The residue tables in `reports/report-nodes-gate-agent.md` and the two lemmas
`Coverage.elevenViews_none_of_notBase` / `Coverage.loanOrBorrowBlock_uncovered`
(`Scratch/Coverage.lean:276`, `:306`) record

> a `subst` or `declSub` block over `.mutBorrow`, `.shrBorrow`, `.mutLoan` or
> `.shrLoan` is read by **nothing**

and the fall-through witness `Coverage.fallthrough_reachable_fresh_stamped` is
built on exactly that shape.  **That reading is out of date.**  Those lemmas
speak about the *narrow* views `Gen.asMutLoan?`, `Gen.asShrLoan?`, …; the chain
views call the *wide* ones `Gen.asMutLoanB?`, `Gen.asShrLoanB?`, …, and
`Gen.asMutLoanBlk?` (`Step/Loans.lean:610`) **does** read a `subst` at a
`.mutLoan` declared type — it peels the loan and hands back the block over the
content, with its own `Descends` and `Sublist` certificates.  §70/§71 lift that
through `…F?` and `…B?`, both of which reduce to `asMutLoanBlk?` on a `subst`
(`Gen.asMutLoanB?_isSome_of_F`, `Gen.asMutLoanF?_isSome_of_Blk`, both of whose
`subst` arms are `exact h`).

The consequence matters: **`AllElemView` does not exclude the witness**, so it
is *not* the extra hypothesis a global coverage theorem needs.  §3 finds the
one that is. -/

/-- A `Gen.subst` block whose declared type is a mutable loan. -/
def _root_.BorrowCheck.BC.Gen.IsMutLoanSubst : Gen D Δ Γ p a b → Prop
  | .subst _ (.mutLoan _ _) _ _ _ _ _ _ _ _ _ _ _ => True
  | _ => False

/-- ✅ **The correction, machine-checked.**  A `subst` block at a `.mutLoan`
    declared type *is* read — by `Gen.asMutLoanB?`.  Contrast
    `Coverage.loanOrBorrowBlock_uncovered`, which concludes `none` only for the
    three *narrow* shape views, and `Coverage.elevenViews_none_of_notBase`,
    which concludes `none` only for the eleven *narrow* rule views. -/
theorem asMutLoanB?_isSome_of_mutLoanSubst (g : Gen D Δ Γ p a b)
    (hg : Gen.IsMutLoanSubst g) : g.asMutLoanB?.isSome = true := by
  cases g with
  | base _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ with
      | mutLoan _ _ => rfl
      | lit _ => exact absurd hg id
      | var _ => exact absurd hg id
      | tuple _ => exact absurd hg id
      | box _ => exact absurd hg id
      | adt _ _ _ => exact absurd hg id
      | cons _ _ _ _ _ => exact absurd hg id
      | bot _ => exact absurd hg id
      | shrLoan _ _ => exact absurd hg id
      | mutBorrow _ _ _ => exact absurd hg id
      | shrBorrow _ _ => exact absurd hg id

/-! # §3 — The real diagnosis of the fall-through witness

`Coverage.introBlockShape_reaches_fallthrough`
(`Scratch/BlockAdjacency.lean:748`) proves all eighteen guards decline on

```
c = cons (base (covariant (Subtype-MutableLoan-Same : τ → mutLoan α τ')))
         (single blk)          -- blk : Gen … (mutLoan α τ') b, a Gen.subst
```

§2 shows the block is *not* the unreadable half.  Reading that proof's own case
list against the table in §1 gives the actual reason, one row per view shape:

* **uniform walk** — declines on the **head**: the head applies
  `Subtype-MutableLoan-Same`, an *introduction*, and `Gen.asMutLoanB?` on a
  `base` at that rule is `none`.  (This is the proof's own remark that "thirteen
  guards are `rfl` with only the HEAD concrete".)
* **end read** — declines on the **tail**: `asMutLoanSame?` reads the *last*
  element, which is `blk`, and `blk.asMutLoanSameLast? = none` because a `subst`
  is not an introduction.
* **first read** — declines on the head: an introduction is not an elimination.
* **segment scan** — `Gen.pairStep?` and `Gen.pairContract?` answer `none`
  unless **both** elements are `base` (`Coverage.pairStep_none_of_blockR`,
  `Coverage.pairContract_none_of_blockR`).

So the witness is a **stranded introduction**: an element only an *end read* can
serve, which is not last, and which no local step can commute to the end because
its right neighbour is a block.

⚠⚠ **This changes the answer to the brief's dichotomy (a) vs (b).**  The
witness is *not* evidence that coverage needs a domain restriction; it is
evidence that `Gen.pairRewriteStep?` is **missing an arm**.  The commutation is
available: the head gives `x → mutLoan α τ'`, and `blk` read through
`Gen.asMutLoanBlk?` gives both `PLift (b = .mutLoan β τ'')` and a *content*
block `τ' → τ''`; composing content-first and introducing at `β` gives
`x → τ' → τ'' → mutLoan β τ''`, an introduction **at the end**.
`Gen.pairRewriteStep?` declines only because it matches `base`/`base`.  §6's
`pairStep_isSome_of_introBlock` is exactly that arm.

The extra hypothesis below is therefore **pair-local and dischargeable by a view
repair**, not a restriction of `composeFuel`'s domain. -/

/-- **The element is an introduction** — readable only by an *end-read* view,
    hence only if it is the chain's last element. -/
def _root_.BorrowCheck.BC.Gen.IsIntro (g : Gen D Δ Γ p a b) : Prop :=
  g.asMutLoanSameLast?.isSome = true ∨ g.asShrLoanRightLast?.isSome = true

/-- **The element is an elimination** — readable only by a *first-read* view. -/
def _root_.BorrowCheck.BC.Gen.IsElim (g : Gen D Δ Γ p a b) : Prop :=
  g.asMutLoanDeadLeftFirst?.isSome = true ∨
  g.asShrLoanDeadLeftFirst?.isSome = true

/-- **The pair admits a local step**: a rewrite or a contraction. -/
def _root_.BorrowCheck.BC.Gen.PairMoves (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) : Prop :=
  (g.pairStep? h).isSome = true ∨ (g.pairContract? h).isSome = true

/-- The chain's **first** element is an introduction. -/
def _root_.BorrowCheck.BC.GenChain.headIsIntro : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single h => Gen.IsIntro h
  | _, _, .cons h _ => Gen.IsIntro h

/-- The chain's **first** element is an elimination. -/
def _root_.BorrowCheck.BC.GenChain.headIsElim : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single h => Gen.IsElim h
  | _, _, .cons h _ => Gen.IsElim h

/-- `g` and the chain's first element admit a local step. -/
def _root_.BorrowCheck.BC.GenChain.headMoves {a m : Value} (g : Gen D Δ Γ p a m) :
    {b : Value} → GenChain D Δ Γ p m b → Prop
  | _, .single h => Gen.PairMoves g h
  | _, .cons h _ => Gen.PairMoves g h

/-- ⚠⚠ **THE EXTRA HYPOTHESIS.**  *No introduction is stranded.*

    For every adjacent pair `(g, h)` of the chain: if `g` is an introduction then
    either `h` is an introduction too — in which case the end-read view walks
    past `g` and meets `h` closer to the end — or the pair admits a local step
    that moves the introduction rightwards.

    This is **exactly** what `Coverage.fallthrough_reachable_fresh_stamped`'s
    chain violates (§7), and — unlike a restriction on `Reachable` or on `Fresh`
    — it is dischargeable by adding one arm to `Gen.pairRewriteStep?`
    (`pairStep_isSome_of_introBlock`, §6) rather than by shrinking
    `composeFuel`'s domain. -/
def _root_.BorrowCheck.BC.GenChain.NoStrandedIntro : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single _ => True
  | _, _, .cons g t =>
      (Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t) ∧
        BorrowCheck.BC.GenChain.NoStrandedIntro t

/-- The mirror for eliminations: no elimination has a non-elimination to its
    left that cannot be commuted past it. -/
def _root_.BorrowCheck.BC.GenChain.NoStrandedElim : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single _ => True
  | _, _, .cons g t =>
      (t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t) ∧
        BorrowCheck.BC.GenChain.NoStrandedElim t

/-! # §4 — the conclusion: the fourteen `rec`-free chain views

`composeFuel`'s eighteen guards reduce to fourteen distinct chain views plus
some extra side conditions (§8): `composeAdt` and `composeField` add
`composeHeader`'s success and a classical `dite`; the three `composeForgetGate*`
add `hD` and a `rec`-carrying walk; `composeMutLoanRight` tries
`mutLoanRightForget?` before `asMutLoanRight?`.

Stating the conclusion at the **view** level keeps the induction free of `rec`,
`hwa` and `hwb`, exactly as `GenChain.mutLoanFragment_covered` does. -/

/-- **Some chain view fires.**  The `rec`-free, `hwa`/`hwb`-free core of dispatch
    completeness. -/
def _root_.BorrowCheck.BC.GenChain.ViewFires (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl)
    (hD : D.WellFormed) (ctor : Nat) : Prop :=
  (c.asBox? hnr).isSome = true ∨ (c.asTuple? hnr).isSome = true ∨
  c.asAdtHeader?.isSome = true ∨ (c.asAdtField? hD ctor).isSome = true ∨
  c.asMutLoan?.isSome = true ∨ c.asShrLoan?.isSome = true ∨
  c.asMutBorrow?.isSome = true ∨ c.asShrBorrow?.isSome = true ∨
  c.asMutLoanSame?.isSome = true ∨ c.asShrLoanRight?.isSome = true ∨
  c.asMutLoanDeadLeft?.isSome = true ∨ c.asShrLoanDeadLeft?.isSome = true ∨
  c.asMutLoanRight?.isSome = true ∨ c.asLoanCancel?.isSome = true

/-! # §5 — the element quadrichotomy

`Gen.mutLoanRule_view` (`Step/Loans.lean:3921`) is the three-way instance of
this: on the mutable-loan fragment an element is a comparison, an introduction
**or** an elimination, and each excludes the other two.  That exclusivity is
what lets the pair classification be applied — it needs to know not only what
the right element *is* but what the left element is **not**. -/

/-- **The element is a comparison** — readable by a *uniform-walk* view. -/
def _root_.BorrowCheck.BC.Gen.IsCmp (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) : Prop :=
  (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
  g.asAdtHeader?.isSome = true ∨
  g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
  g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true

/-- **The element is gated** — `Subtype-MutableLoan-Right` or a forget gate. -/
def _root_.BorrowCheck.BC.Gen.IsGated (g : Gen D Δ Γ p a b) : Prop :=
  g.asMutLoanRightLast?.isSome = true ∨ g.asForgetGate?.isSome = true ∨
  g.asForgetGateFirst?.isSome = true

/-- The chain's **first** element is gated. -/
def _root_.BorrowCheck.BC.GenChain.headIsGated : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single h => Gen.IsGated h
  | _, _, .cons h _ => Gen.IsGated h

/-- ✅ **HOLE 1 is not a hole.**  Every element read by *some* view is read by a
    view of exactly one of the four shapes of §1.  The four classes are a
    re-association of `Gen.HasElemView`'s fourteen disjuncts, so totality is
    `tauto`.  Exclusivity is `HOLE 1`/`HOLE 2` below. -/
theorem elem_quadrichotomy (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (hv : Gen.HasElemView g hnr) :
    Gen.IsCmp g hnr ∨ Gen.IsIntro g ∨ Gen.IsElim g ∨ Gen.IsGated g := by
  unfold Gen.HasElemView at hv
  unfold Gen.IsCmp Gen.IsIntro Gen.IsElim Gen.IsGated
  tauto

/-- **HOLE 1 — the introduction's negative facts.**

    An introduction is not a comparison, not an elimination and not gated.
    Stated in the only form the induction consumes.

    **Difficulty: low-to-medium, but wide.**  Fourteen views × five `Gen`
    constructors, and inside `base` twenty `SubtypeT` rules × three variances.
    Every case is `rfl` or `subst; subst; rfl`.

    **Existing work: `Gen.mutLoanRule_view` (`Step/Loans.lean:3921`) covers the
    mutable-loan third**, via the six `…_none_…` facts §63.8 lists.
    ⚠ §63.10.3(1) records that the *shared*-loan mirrors —
    `Gen.asShrLoanRightLast?`, `Gen.asShrLoanDeadLeftFirst?` — have **no**
    positive or negative element facts in the tree at all.  Writing them is a
    copy, and it is the single cheapest item on this list. -/
theorem isIntro_excl (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (hg : Gen.IsIntro g) :
    ¬ Gen.IsCmp g hnr ∧ ¬ Gen.IsElim g ∧ ¬ Gen.IsGated g :=
  sorry

/-- **HOLE 2 — the elimination's negative facts**, the mirror of `HOLE 1`.

    **Difficulty: low-to-medium**, same shape and cost as `HOLE 1`.
    **Existing work: the mutable-loan third, again from `Gen.mutLoanRule_view`.** -/
theorem isElim_excl (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (hg : Gen.IsElim g) :
    ¬ Gen.IsCmp g hnr ∧ ¬ Gen.IsIntro g ∧ ¬ Gen.IsGated g :=
  sorry

/-! # §6 — the combination lemmas

These are the `cons` step of the induction, one per view shape.  Each says how
the head's *element* view and the tail's *chain* view combine.  They generalise
the four `GenChain.as…?_isSome_…` families §63.5–§63.8 built for the
mutable-loan fragment. -/

/-- **HOLE 3 — a one-element chain fires whenever its element does.**

    **Difficulty: low.**  Fourteen `rfl`-shaped facts: `GenChain.as…?` on
    `.single g` is a `match` on the corresponding element view, so `isSome`
    transfers directly.

    **Existing work: nearly closed.**  `GenChain.asMutLoan?_isSome_single`,
    `asMutLoanSame?_isSome_single`, `asMutLoanDeadLeft?_isSome_single` exist in
    `Step/Loans.lean`.  Missing: box, tuple, ADT-header, the shared-loan trio,
    both borrows, and the forget gates. -/
theorem viewFires_single (g : Gen D Δ Γ p a b) (hD : D.WellFormed) (ctor : Nat)
    (hnr : (GenChain.single g).NoRefl) (hv : Gen.HasElemView g hnr) :
    (GenChain.single g).ViewFires hnr hD ctor :=
  sorry

/-- **HOLE 4 — an end-read view ignores the head.**

    If the *tail* already fires an end-read view then so does `cons g t`, for
    **any** head `g`.  This row kills a whole column of the pair matrix and is
    `rfl`-shaped: `GenChain.asMutLoanSame?`'s `cons` arm never inspects `g`.

    ⚠ **Difficulty: very low — CLOSED below.**
    **Existing work: `GenChain.asMutLoanSame?_isSome_cons` (`Step/Loans.lean:3614`)
    and `GenChain.asShrLoanRight?_isSome_cons` (`:4271`).**  ⚠ §63.10.3(1)'s
    claim that the shared-loan mirrors do not exist is **out of date**: both
    halves are present and this hole closes outright. -/
theorem endRead_cons (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (ht : t.asMutLoanSame?.isSome = true ∨ t.asShrLoanRight?.isSome = true) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  rcases ht with ht | ht
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl <| GenChain.asMutLoanSame?_isSome_cons g t ht
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl <| GenChain.asShrLoanRight?_isSome_cons g t ht

/-- **HOLE 5 — a first-read view ignores the tail.**

    If the *head* is an elimination then `cons g t` fires a first-read view for
    any tail.  The mirror of `HOLE 4`.

    ⚠ **Difficulty: very low — CLOSED below.**
    **Existing work: `GenChain.asMutLoanDeadLeft?_isSome_cons`
    (`Step/Loans.lean:3634`) and `GenChain.asShrLoanDeadLeft?_isSome_cons`
    (`:4290`)**, both present, so this hole closes outright. -/
theorem firstRead_cons (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hg : Gen.IsElim g) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  rcases hg with hg | hg
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inl <|
        GenChain.asMutLoanDeadLeft?_isSome_cons g t hg
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
        GenChain.asShrLoanDeadLeft?_isSome_cons g t hg

/-- **HOLE 6 — adjacent comparisons agree on their view.**

    Two adjacent comparison elements meet at the value `m`.  A uniform-walk view
    fires on an element only when that element's endpoints have the view's
    *head constructor*, so `g`'s right constructor and `t`'s left constructor are
    both `m`'s, and the two views are the **same** view.

    ⚠ This is the lemma that collapses the 7 × 7 comparison sub-matrix to its
    diagonal.  Without it the induction has 49 mixed cases.

    ⚠⚠ **Do not try to prove it with `Value.shape`.**  `shape` is transparent to
    loans and to `⊥` — `.mutLoan _ τ ↦ τ.shape`, `.bot τ ↦ τ.shape` — and it
    identifies a constructor value with its folded ADT (§63.10.2;
    `Gen.shape_eq`/`GenChain.shape_eq` are *pre-existing*, `Step/Loans.lean`
    lines 32 and 38).  So `shape` cannot separate `asMutLoan?` from `asBox?`
    when the loan wraps a box.  What is needed is the **head constructor** of
    `m`, read off each view's endpoint `PLift` equation (`PLift (a = .mutLoan α
    τ)` and friends), which is strictly finer than `shape` and needs no new
    machinery.  The obstruction §63.10.2 records is an obstruction to using
    `shape`, not to this.

    Stated here for the `asMutLoan?` member; the other six are identical.

    **Difficulty: medium.**
    **Existing work: `GenChain.wellFormed_iff` (§63.1) supplies well-formedness
    of every intermediate value from one endpoint, which is what the constructor
    inversions consume.** -/
theorem cmp_view_agree (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none)
    (hg : Gen.IsCmp g hnr) (ht : t.asMutLoan?.isSome = true) :
    g.asMutLoanB?.isSome = true :=
  sorry

/-- **HOLE 7 — a uniform walk extends.**

    Head a comparison whose element view matches, tail a chain already firing
    the matching uniform-walk view ⇒ `cons g t` fires it.  Stated for the
    `asMutLoan?` member; the other six are identical.

    **Difficulty: low.**  Seven `…_isSome_cons` facts, each a `simp only` on the
    view's `cons` arm.
    **Existing work: `GenChain.asMutLoan?_isSome_cons` exists**; box, tuple,
    both borrows and the shared loan do not. -/
theorem uniform_cons (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutLoanB?.isSome = true) (ht : t.asMutLoan?.isSome = true) :
    (GenChain.cons g t).asMutLoan?.isSome = true :=
  sorry

/-- **HOLE 8 — ⚠⚠ THE ONE THAT MATTERS: an introduction next to a block commutes.**

    This is the arm `Gen.pairRewriteStep?` is missing, and closing it is what
    stops `Coverage.fallthrough_reachable_fresh_stamped` from being a
    counterexample (§3).

    Statement: if `g` introduces a loan on the right (so
    `g.asMutLoanSameLast?`/`asShrLoanRightLast?` is `some`, and `m` is a loan)
    and `h` is a `Gen.subst` block, then the pair admits a local step.

    The construction is written out in §3: `h` read through `Gen.asMutLoanBlk?`
    (`Step/Loans.lean:610`) yields both `PLift (b = .mutLoan β τ'')` and a
    *content* block `τ' → τ''`; the rewritten pair is (content-block,
    introduction-at-`β`) — the introduction has moved one place right.

    ⚠⚠ **THE MEASURE OBLIGATION — corrected, and it redirects the route.**

    An earlier draft of this docstring quoted a project slogan: *"no wrapper,
    rewrite, contraction, transport or normalisation step may charge `comp₃`
    anything."*  **That slogan is wrong** and it is retracted here.  Read at
    source (`SubtypeTMeasure.lean:1063/1101/1124`) the truth is a *pair* of
    rules, and which one binds depends on which obligation the step exhibits:

    * `MLt` — the **recursion** obligation — is *lexicographic with `comp₁`
      first*: `m.1 < m'.1 ∨ (m.1 = m'.1 ∧ …)`.  A strict `comp₁` drop
      discharges it outright and leaves `comp₂` **and** `comp₃` entirely free.
    * `MLe` — what **normalisation** gives — permits a `comp₃` rise against a
      strict `comp₂` drop.  The docstring at `:1113` says so explicitly:
      `GenChain.handOut` "can **raise `comp₃`**: materialising a premise over a
      type variable, a literal or `⊥` creates a real derivation of size 2 or 3
      where the block charged the mass of a `declOccW` of `0`."
    * `Descends` — what **one descent** gives — is the only one that forbids a
      `comp₃` rise: `m.1 ≤ m'.1 ∧ m.2.1 ≤ m'.2.1 ∧ m.2.2 ≤ m'.2.2 ∧ (m.2.1 <
      m'.2.1 ∨ m.2.2 < m'.2.2)`.

    ✅ **Which one binds here — checked, not assumed.**  `PairStep`
    (`Step/Loans.lean:3039`) carries a field `hdesc : Descends … …`, and
    `PairContract` (`:2997`) likewise.  **So the strict rule does bind for this
    hole**, and a `comp₃` rise really is fatal *to a `pairStep?`-shaped repair*.

    ⚠ **But that is an argument against the ROUTE, not against the repair** —
    and following it properly turns up a better one.

    **Why the `pairRewriteStep?` route is dead.**  `PairStep`'s two replacement
    slots are `Gen`s.  `Gen` has five constructors and none applies an inference
    rule to a `Gen` premise — but `Gen.denote` (`SubtypeTGen.lean:198`) *does*
    turn a block into a `SubtypeVT`, so the pair *is* expressible.  The cost is
    exactly the §1113 mechanism: denoting a `subst` materialises
    `Value.substDeclT …`, a real derivation, where the block charged a
    `declOccW`.  That is a `comp₃` **rise**, and `Descends` refuses it.

    ✅ **The route that works: extend the END-READ view, not the pair rewrite.**
    Keep the block *in the chain* instead of denoting it into a rule premise.
    `GenChain.asMutLoanSame?` should read past a trailing block:

    ```
    c  = cons g (single blk)      -- g : a → mutLoan α τ',  blk : … → mutLoan β τ''
    c' = cons (base g_prem) (single content_blk)     -- a → τ' → τ''
    fn = fun h => SubtypeT.mutLoanSame … h           -- introduce at β
    ```

    where `content_blk` is what `Gen.asMutLoanBlk?` already hands back.  The
    obligation is `Descends c'.measure c.measure`, and it is **met**:

    | component | `base g_prem` vs `g` | `content_blk` vs `blk` | sum |
    |---|---|---|---|
    | `comp₁` | `≤` (peeling a rule adds no node) | `Nat.le_refl` | `≤` |
    | `comp₂` | `≤` | **strict drop** (`asMutLoanBlk?`, `Or.inl`) | **strict** |
    | `comp₃` | **strict drop** (the rule application is peeled off) | `Nat.le_refl` | **strict** |

    Nothing is denoted, nothing is composed, and no transitivity is invoked —
    which matters, because every route that *composes two derivations* is
    circular in the theorem being proved.  That circularity, not the measure, is
    the real reason the pair rewrite cannot work.

    ⚠ **Status: inferred, NOT machine-checked.**  The table above is read off
    `Gen.asMutLoanBlk?`'s certificates (`Step/Loans.lean:628–635`: `Nat.le_refl`
    on `comp₁`, `Or.inl` + `omega` on `comp₂`, `List.Sublist.refl` on nodes) and
    off the shape of `Gen.measure` on a `base`; I have not elaborated it.
    **Verifying it is the first thing to do on this hole.**

    **Difficulty: medium, revised down from high** — the construction is now a
    view extension with a measure argument that looks like it closes, rather
    than a `PairStep` that provably cannot.

    ⚠ The statement below is left in its `Gen.PairMoves` form because that is
    what `GenChain.NoStrandedIntro` currently asks for.  **If the end-read route
    is taken, `NoStrandedIntro` should be restated against the extended view
    instead**, and this hole disappears rather than closing. -/
theorem pairStep_isSome_of_introBlock (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : Gen.IsIntro g) (hb : Gen.IsBlock h) :
    Gen.PairMoves g h :=
  sorry

/-- **HOLE 9 — a moving pair puts the chain in `asLoanCancel?`.**

    `GenChain.asLoanCancel?` is a *segment scan*: it fires on the first adjacent
    pair admitting a local rewrite or contraction, so `GenChain.headMoves g t`
    gives `(cons g t).asLoanCancel?.isSome`.

    ⚠ **Difficulty: low — CLOSED below.  Existing work: fully closed already.**
    `GenChain.asLoanCancel?_isSome_of_pairStep_single` (`Step/Loans.lean:3266`),
    `…_of_pairStep_cons` (`:3278`),
    `…_of_pairContract_single` (`:3349`) and `…_of_pairContract_cons` (`:3364`)
    are exactly the four cases. -/
theorem loanCancel_of_headMoves (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hm : GenChain.headMoves g t) :
    (GenChain.cons g t).asLoanCancel?.isSome = true := by
  cases t with
  | single h =>
      rcases (hm : Gen.PairMoves g h) with hs | hc
      · exact GenChain.asLoanCancel?_isSome_of_pairStep_single g h hs
      · exact GenChain.asLoanCancel?_isSome_of_pairContract_single g h hc
  | cons h t' =>
      rcases (hm : Gen.PairMoves g h) with hs | hc
      · exact GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t' hs
      · exact GenChain.asLoanCancel?_isSome_of_pairContract_cons g h t' hc

/-- **HOLE 10 — the comparison-then-elimination pair.**

    A comparison immediately followed by an elimination admits a local rewrite:
    the elimination commutes leftwards to the front of the chain, where a
    first-read view meets it.  This is the third sub-case of `HOLE 12`.

    **Difficulty: low-to-medium.  Existing work: nearly closed.**
    `Gen.pairStep?_isSome_of_elimRight` (`Step/Loans.lean`) is exactly this for
    the mutable-loan fragment, where "comparison" means `Subtype-MutableLoan`.
    Generalising it to the other six comparison families is the work; the
    shared-loan member is again a copy (§63.10.3(1)). -/
theorem pairStep_isSome_of_cmpElim (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hnr : g.isRefl? = none) (hg : Gen.IsCmp g hnr) (hh : Gen.IsElim h) :
    Gen.PairMoves g h :=
  sorry

/-- **HOLE 11 — the gated elements.**

    A `Subtype-MutableLoan-Right` element, or a forget gate, at the head of a
    chain: `composeMutLoanRight` / `composeForgetGate*` fire.

    ⚠ This is §63.10.3(3) and (4), the two rows the report calls open with no
    route.  (3) is a **context** obligation, not a view one: the rule states its
    premise at `Γ.kill α` and only `LftDead Γ α` brings it back
    (`Ctx.Le.kill_dead`), which a comparison does not supply — the only two
    routes are `forgetBack` carrying the gate across the element, or a `Ctx.Le`
    strengthening that does not exist.  (4) is `forgetBack` declining to cross a
    mutable borrow, a constructor value, a type variable, a dead-left loan peel,
    or a folded ADT that `forgetAdt` declines.

    **Difficulty: high, and genuinely open.**  Stated as a single obligation
    deliberately: it is the one place where this decomposition *cannot* claim a
    route.  Splitting it further would be enumeration, and §63.10.4 records that
    four residue lists built by enumeration have been wrong.

    **Existing work: the ForgetBlock F1 arms and FrontWalk are partial credit;
    neither closes it.** -/
theorem gated_cons (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hg : Gen.IsGated g) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  sorry

/-- **HOLE 18 — ⚠⚠ `Subtype-Bot`, the class this skeleton originally MISSED.**

    Found by the Rust model, not by reading Lean: with the other hypotheses in
    place, `Subtype-Bot` is one of exactly three classes that still fall through
    (`reports/genchain-rs`, `consume 400 4 1,2,3,5,7,11,13,17`: 3 of 30
    surviving chains, shapes `bot+mutBorrow`, `bot+tuple`).  §63.10.3(2) of
    `report-nodes-gate-agent.md` already flagged it — "a `.bot` endpoint; no
    view reads it and none of §62.2's rows mentions it.  **Unanalysed.**" — and
    the first draft of this file inherited that omission.

    `Subtype-Bot` is invisible to `Value.shape` (`.bot τ ↦ τ.shape`), which is a
    further reason the shape split of §63.11 is the wrong spine: a `bot` element
    is *shape-identical* to its content and so a shape partition cannot even see
    it.  In the four-view-shape spine of §1 it is simply a fifth element class,
    read by no view at all.

    Statement: a `base` at `Subtype-Bot` is not read by any of the fourteen
    element views, so `Gen.HasElemView` **fails** on it — which means
    `AllElemView` already excludes it, and this hole is the *proof of that*
    rather than a new hypothesis.

    ⚠ If this is provable, `Subtype-Bot` costs nothing: it is absorbed by a
    hypothesis the statement already carries.  If it is **not** — i.e. if some
    view does read a `bot` — then `AllElemView` admits it and a genuinely new
    arm or hypothesis is needed.  Deciding which is the whole of this hole, and
    it is cheap: fourteen `rfl`s.

    ✅ **RESOLVED below, and the resolution is a surprise.**  Thirteen of the
    fourteen views do answer `none` by `rfl` — but `Gen.asForgetGate?` does
    **not**.  `Subtype-Bot` *is* a forget-right rule (the Rust model agrees:
    `Rule::is_forget_right() = Bot | MutBorrowDeadRight | ShrBorrowDeadRight`,
    `deriv.rs:125`), so a `bot` element is **gated**, not viewless.

    Consequences, both of which matter:

    * `AllElemView` does **not** exclude `Subtype-Bot` — the first draft's guess
      was wrong;
    * but `Gen.IsGated` **does** cover it, so `Subtype-Bot` needs no new class:
      it is absorbed by `HOLE 11`/`HOLE 16`.  §63.10.3(2)'s "no view reads it"
      is therefore **incorrect** — `asForgetGate?` reads it — and what is true is
      the weaker statement that the *forget-gate arms read only the chain's last
      element*, so a `bot` anywhere else falls through.  That is precisely what
      the model's surviving `bot+mutBorrow` / `bot+tuple` shapes are.

    **Difficulty: closed.** -/
theorem bot_isGated {v₀ v₁ τ τ_b : Value}
    (hv : v₀ = τ) (hv' : v₁ = .bot τ_b)
    (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    Gen.IsGated (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.bot hv hv' hfg hc))) := by
  subst hv; subst hv'
  exact Or.inr (Or.inl rfl)

/-! # §7 — the induction

With §5 and §6 in hand the induction is the *same* proof as
`GenChain.mutLoanFragment_covered`, with its three-way `rcases` replaced by the
four-way one and its ad-hoc pair analysis replaced by `NoStrandedIntro`. -/

/-- **THE GLOBAL COVERAGE THEOREM, view level.**

    On a chain that is `Normal`, `NoRefl`, `FlipFree` and `Reachable`, every one
    of whose elements is read by some element view, and in which no introduction
    and no elimination is stranded, **some chain view fires**.

    Compare `GenChain.mutLoanFragment_covered` (`Step/Loans.lean:3947`): same
    conclusion shape (a disjunction of `…isSome = true`), same induction on the
    chain, same "head class × tail answer" case analysis.  The fragment theorem
    is this one restricted to `AllMutLoanRule`, where `AllElemView`,
    `NoStrandedIntro` and `NoStrandedElim` are all automatic because every
    element is a covariant `base` at one of three rules. -/
theorem GenChain.viewFires (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
    c.Normal → c.FlipFree → c.Reachable →
    c.AllElemView hnr → c.NoStrandedIntro → c.NoStrandedElim →
    c.ViewFires hnr hD ctor
  | _, _, .single g, hnr, _, _, _, hev, _, _ =>
      viewFires_single g hD ctor hnr hev
  | _, _, .cons g t, hnr, hn, hff, hr, hev, hsi, hse => by
      have hev' : Gen.HasElemView g hnr.1 ∧ t.AllElemView hnr.2 := hev
      have hsi' : (Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t) ∧
          t.NoStrandedIntro := hsi
      have hse' : (t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t) ∧
          t.NoStrandedElim := hse
      have hn' : g.handOut? = none ∧ t.Normal := hn
      have hff' : g.pushFlip? = none ∧ t.FlipFree := hff
      rcases elem_quadrichotomy g hnr.1 hev'.1 with hc | hi | he | hgt
      · -- ⚠ **HOLE 12 — the head is a COMPARISON.**
        --
        -- The tail's answer comes from the induction hypothesis
        --   `GenChain.viewFires hD ctor t hnr.2 hn'.2 hff'.2 ?hrt hev'.2
        --      hsi'.2 hse'.2`
        -- and the head must be shown to extend it.  Three sub-cases:
        --   * the tail fires a uniform walk ⇒ `cmp_view_agree` then
        --     `uniform_cons`;
        --   * the tail fires an end read ⇒ `endRead_cons`, head irrelevant;
        --   * the tail fires a first read or `asLoanCancel?` ⇒ the tail's
        --     *first* element is an elimination, so `(g, that element)` is a
        --     comparison-then-elimination pair, `pairStep_isSome_of_cmpElim`
        --     fires, and `loanCancel_of_headMoves` concludes.
        --
        -- ⚠ It also needs `t.Reachable` from `(cons g t).Reachable`, which is
        -- **not** a constructor of `GenChain.Reachable` — the family is
        -- generated by the compose entry and the descents, not by `cons`.  The
        -- honest fix is to weaken this theorem's `Reachable` hypothesis to the
        -- three facts actually used (`Normal`, `FlipFree`, `AllUses NDS` via
        -- `NoDeclSub.reachable_allUses_noDeclSub_uncond`), all three of which
        -- *are* elementwise and so restrict to the tail.  See `HOLE 13`.
        --
        -- **Difficulty: medium**, almost entirely assembly.
        -- **Existing work: `Gen.pairStep?_isSome_of_elimRight` and the four
        -- `GenChain.asLoanCancel?_isSome_*` lemmas already do the third
        -- sub-case for the mutable-loan fragment.**
        exact sorry
      · -- The head is an INTRODUCTION.  `NoStrandedIntro` applies to the head
        -- pair: either the next element is an introduction too — and then the
        -- end-read view walks past `g` and the induction hypothesis on `t`
        -- delivers it via `endRead_cons` — or the pair moves and
        -- `loanCancel_of_headMoves` fires.
        --
        -- ⚠ **HOLE 13 — the bookkeeping.**  Turning "the tail's first element
        -- is an introduction" into "the tail fires an end read" needs the
        -- tail's own induction hypothesis, hence the same `t.Reachable`
        -- problem as `HOLE 12`.
        -- **Difficulty: low**, given the `Reachable` weakening.
        exact sorry
      · exact firstRead_cons g t hD ctor hnr he
      · exact gated_cons g t hD ctor hnr hgt

/-! # §8 — the bridge to the eighteen guards

The view-level theorem is not yet the `sorry`'s goal: five of the eighteen
guards ask for more than their view. -/

/-- **HOLE 14 — view ⇒ guard, for the twelve guards that are pure views.**

    `composeBox`, `composeTuple`, `composeMutLoan`, `composeShrLoan`,
    `composeMutBorrow`, `composeShrBorrow`, `composeMutLoanSame`,
    `composeShrLoanRight`, `composeMutLoanDeadLeft`, `composeShrLoanDeadLeft`,
    `composeMutLoanRightContra` and `composeLoanCancel` are each literally
    `match view with | none => none | some v => some …`, so `isSome` transfers
    by `split`.  Stated for `composeBox`; the other eleven are identical.

    **Difficulty: very low, purely mechanical.  Existing work: none needed.**
    The *negative* direction of exactly this is already done twelve times over
    in `Coverage.introBlockShape_reaches_fallthrough`. -/
theorem guard_isSome_of_view (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asBox? w.1 w.2.2.2.1).isSome = true) :
    (composeBox hwa hwb c hr hf w rec).isSome = true :=
  sorry

/-- **HOLE 15 — `composeAdt`'s and `composeField`'s extra side conditions.**

    Beyond `asAdtHeader?` / `asAdtField?` these two add `composeHeader`'s success
    and a classical `dite`: `composeAdt` asks that **both endpoints be folded
    ADTs at the composed header**, `composeField` asks its `hsp` disjunction.

    ⚠ §63.10.1's "step 0" is exactly this: factor `composeHeader`'s guard into a
    `rec`-free predicate (`asAdtHeader?.isSome ∧ asAdtArg?.isSome` after
    normalisation) so the side condition can be *mentioned* without mentioning
    `rec`.  The report estimates ~20 mechanical lines and calls it
    non-conceptual.

    ⚠ A second, sharper obligation hides here — **§78's wall**.  A field chain
    that consumes nothing and holds a *promotion* block belongs to `composeAdt`,
    which is tried first, **provided its endpoints are folded**.
    `GenChain.shape_eq` gives shape agreement, but `Value.shape` identifies a
    constructor value with its folded ADT, so it does **not** say "folded".
    §63.10.3 records this as unblocked-but-not-attempted; finding what does say
    it is part of this hole.

    **Difficulty: medium.**
    **Existing work: `Gen.asAdtField?_isSome_of_adt_wf` and
    `GenChain.wellFormed_iff` (both `sorryAx`-free, §63.1/§63.2) close the
    `AdtBlockOk` half — `AdtBlockOk` *is* endpoint well-formedness plus an
    in-range constructor index.** -/
theorem composeAdt_isSome_of_view (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asAdtHeader? w.1).isSome = true) :
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
      (composeField hD hwa hwb c hr hf w rec).isSome = true :=
  sorry

/-- **HOLE 16 — the gated guards.**

    `composeMutLoanRight` matches `GenChain.mutLoanRightForget?` **before**
    `asMutLoanRight?`, and the three `composeForgetGate*` fail exactly when
    `GenChain.forgetGateBack?` / `forgetGateFront?` decline — which they do when
    `forgetBack` meets a mutable borrow, a constructor value, a type variable, a
    dead-left loan peel, or a folded ADT that `forgetAdt` declines.

    ⚠ This is §63.10.3(4), "still the largest chunk, and still the one with no
    route".  It is stated separately from `HOLE 11` because `HOLE 11` is about
    the *element* being gated and this is about the *transport* crossing the
    rest of the chain.

    **Difficulty: high, genuinely open.**
    **Existing work: the ForgetBlock F1 arms and FrontWalk are partial credit;
    neither closes it.** -/
theorem gatedGuard_isSome (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : w.1.headIsGated) :
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true :=
  sorry

/-! # §9 — the top-level statement, and what promotion needs

⚠ **Promotion.**  This module lives in `Scratch/`, outside `BorrowCheck.BC`'s
import closure, so nothing here can reach `Subtype.trans`.  Promoting it needs,
in order:

1. every hole closed;
2. the `Coverage` pieces this module cites either promoted or dropped.  ⚠ Only
   §2's correction and §10's witness lemma depend on `Scratch/BlockAdjacency`;
   the coverage proof itself does not, so the cheap route is to delete those two
   citations and import nothing from `Scratch/`;
3. placement.  The statement mentions `composeBox` and friends, so it cannot go
   upstream of `SubtypeTCompose.lean`.  It must sit *inside* that file, below
   the eighteen guards and above `composeFuel`, or in a new module between them.
   ⚠ `composeFuel` must then **consume** it in the fall-through arm, which means
   the `match` cascade has to be restructured so the coverage fact is in scope
   at the final `none` — most cheaply by replacing the cascade with a single
   `Option.orElse` fold plus one `Option.get`.  That is a real edit to
   `composeFuel` and would have to preserve all seventeen `decreasing_by`
   goals. -/

/-- **THE GLOBAL COVERAGE THEOREM, dispatch level.**  This is the exact negation
    of `Coverage.introBlockShape_reaches_fallthrough`'s conclusion, and it is
    what `composeFuel`'s fall-through needs.

    ⚠ Stated with the two extra hypotheses of §3.
    `Coverage.fallthrough_reachable_fresh_stamped` shows that **without** them
    the statement is false; §10's `witnessShape_not_noStrandedIntro` shows they
    are *exactly* what that witness lacks.

    **HOLE 17 — the assembly.**  `GenChain.viewFires` on `w.1` (its `Reachable`
    from `GenChain.Reachable.normalise c hr w`, its `Normal`/`NoRefl`/`FlipFree`
    from `w.2`), then `HOLE 14`/`15`/`16` to cross to the guards.
    **Difficulty: low**, given the holes above; it is fourteen `rcases` arms. -/
theorem GenChain.globalCoverage (hD : D.WellFormed) (ctor : Nat)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hev : w.1.AllElemView w.2.2.2.1)
    (hsi : w.1.NoStrandedIntro) (hse : w.1.NoStrandedElim) :
    (composeBox hwa hwb c hr hf w rec).isSome = true ∨
    (composeTuple hwa hwb c hr hf w rec).isSome = true ∨
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
    (composeField hD hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoan hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutBorrow hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrBorrow hD hwa c w).isSome = true ∨
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ∨
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true :=
  sorry

/-! # §10 — the extra hypothesis is exactly what the witness lacks

A hypothesis that excludes a counterexample is only convincing if the exclusion
is *checked*.  The two facts below do that, and both are `sorry`-free. -/

/-- ✅ **The witness's head is an introduction** — machine-checked, `rfl`. -/
theorem witnessHead_isIntro {τ τ' : Value} {α : Option Lifetime}
    (hin : SubtypeT D Δ Γ τ τ') (hv' : m = .mutLoan α τ') :
    Gen.IsIntro (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin))) :=
  Or.inl rfl

/-- ✅ **The witness's second element is neither an introduction nor a partner
    in any local step** — so `NoStrandedIntro` fails on it.

    Both halves come from merged work: the block is not a `base`, so
    `Coverage.elevenViews_none_of_notBase` gives
    `asMutLoanSameLast? = asShrLoanRightLast? = none`, and
    `Coverage.pairStep_none_of_blockR` / `Coverage.pairContract_none_of_blockR`
    give the pair facts.

    ⚠ Together with `witnessHead_isIntro` this says the extra hypothesis of §3
    is *precisely* the one `Coverage.fallthrough_reachable_fresh_stamped`
    violates — the coverage theorem is not being rescued by an accidental
    over-restriction. -/
theorem witnessShape_not_noStrandedIntro {τ τ' : Value} {α : Option Lifetime}
    (hin : SubtypeT D Δ Γ τ τ') (hv' : m = .mutLoan α τ')
    (blk : Gen D Δ Γ .covariant m b) (hbk : Gen.IsBlock blk)
    (hnr : blk.isRefl? = none) :
    ¬ GenChain.NoStrandedIntro
        (GenChain.cons (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin)))
          (GenChain.single blk)) := by
  intro h
  obtain ⟨_, _, _, _, q5, q6, _, _, _, _, _⟩ :=
    Coverage.elevenViews_none_of_notBase blk (Coverage.isBlock_notBase blk hbk)
      hnr
  rcases h.1 (witnessHead_isIntro hin hv') with hi | hm
  · rcases hi with hi | hi
    · rw [q5] at hi; exact absurd hi (by simp)
    · rw [q6] at hi; exact absurd hi (by simp)
  · rcases hm with hm | hm
    · rw [Coverage.pairStep_none_of_blockR _ blk hbk] at hm
      exact absurd hm (by simp)
    · rw [Coverage.pairContract_none_of_blockR _ blk hbk] at hm
      exact absurd hm (by simp)


/-! # §11 — ⚠⚠ DOES THE WITNESS SURVIVE `normaliseFullFlip`?

This is the question the whole statement turns on, and it was raised because
`Coverage.introBlockShape_reaches_fallthrough` and
`Coverage.fallthrough_reachable_fresh_stamped` quantify over an **arbitrary**
self-normalisation `⟨c, hn⟩`: they *assume* normalisation-stability rather than
concluding it.  `composeFuel` does not dispatch on `c`; it dispatches on `w.1`,
the output of `GenChain.normaliseFullFlip (c.decl + 1) c`.  So if normalisation
rewrote the witness into something a view accepts, the witness would never reach
the fall-through and **coverage over `composeFuel`'s existing hypotheses would
not be refuted at all** — no extra hypothesis needed.

**Answer: the witness DOES survive, and the refutation stands.**  Two halves.

**Half 1 — read from source, and unambiguous.**  Each of the three passes
returns its input *verbatim* when it certifies rather than fires:

* `GenChain.dropRefls` (`Step/Normalise.lean:658`), `cons` case:
  `| .inr hnr => .inr ⟨.cons g c', MLe.rfl _, hnorm, hnr.down, …⟩` — the payload
  is literally `.cons g c'`, the input, with `MLe.rfl`.
* `GenChain.pushFlips` (`PushFlip.lean:318`):
  `| .inr hf => ⟨c, MLe.rfl _, hn, hr, hf.down, …⟩` — literally `c`.
* `GenChain.normaliseFull` (`Step/Normalise.lean:735`) reaches `dropRefls` via
  `| .inr hnorm => GenChain.dropRefls …`, and `GenChain.handOut` answers `.inr`
  exactly on a `Normal` chain (its `.inr` payload is `PLift c.Normal`).

So on a chain that is `Normal`, `NoRefl` and `FlipFree`, `normaliseFullFlip`
returns `.inr ⟨c, _⟩` with `c` the *same term*.  ⚠ That step is **read from
source, not machine-checked** — `normaliseFullFlip_eq_self` below states it as
the one remaining hole of this section.

**Half 2 — machine-checked below.**  The witness really is `Normal`, `NoRefl`
and `FlipFree`.  The only non-trivial obligation is the block: `Gen.handOut?`
fires on a `subst` whose declared type is a **type variable, a literal or `⊥`**,
and the witness's block is a `subst` at a `.mutLoan` declared type — the §23
`loanDecl` shape, whose one constructor field is
`.mutLoan (some ⟨"a"⟩) (.tuple [])`.  So `handOut?` declines, and with it the
whole normalisation.

⚠ **This also locates the one way the refutation could have failed**, which is
worth recording because it is a genuine near-miss: had the block's declared type
been a type *variable* — the commonest block shape in the tree, and what
`Gen.fieldBlock` produces over a type argument — `handOut?` **would** have fired,
normalisation would have replaced the block by a `base`, and the chain would have
gone to `composeMutLoanSame`.  The witness is only a witness because §23 went to
the trouble of building a declaration with a **loan-shaped constructor field**. -/

/-- ✅ A `subst` block at a `.mutLoan` declared type is invisible to all three
    normalisation passes.  `handOut?` fires only at `.var`, `.lit` and `.bot`
    (`Step/Normalise.lean:200`); `isRefl?` and `pushFlip?` decline every
    `subst` outright. -/
theorem mutLoanSubst_normalisation_stable (g : Gen D Δ Γ p a b)
    (hg : Gen.IsMutLoanSubst g) :
    g.handOut? = none ∧ g.isRefl? = none ∧ g.pushFlip? = none := by
  cases g with
  | base _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ =>
      cases σ with
      | mutLoan _ _ => exact ⟨rfl, rfl, rfl⟩
      | lit _ => exact absurd hg id
      | var _ => exact absurd hg id
      | tuple _ => exact absurd hg id
      | box _ => exact absurd hg id
      | adt _ _ _ => exact absurd hg id
      | cons _ _ _ _ _ => exact absurd hg id
      | bot _ => exact absurd hg id
      | shrLoan _ _ => exact absurd hg id
      | mutBorrow _ _ _ => exact absurd hg id
      | shrBorrow _ _ => exact absurd hg id

/-- ✅✅ **THE WITNESS IS GENUINELY NORMALISATION-STABLE.**

    `Normal`, `NoRefl` and `FlipFree` all hold of
    `cons (base (covariant (Subtype-MutableLoan-Same …))) (single blk)` whenever
    `blk` is a `subst` at a `.mutLoan` declared type — which the §23 `loanDecl`
    witness is.  Every component is `rfl`.

    Together with half 1 of §11 this says the assumption
    `Coverage.introBlockShape_reaches_fallthrough` makes is **satisfied**, not
    merely assumed: `normaliseFullFlip` hands `composeFuel` this very chain, all
    eighteen guards then decline, and the fall-through is reached.

    ⚠ **So the refutation stands and the extra hypothesis of §3 is necessary.** -/
theorem witnessShape_normalisationStable {τ τ' : Value} {α : Option Lifetime}
    (hin : SubtypeT D Δ Γ τ τ') (hv' : m = .mutLoan α τ')
    (blk : Gen D Δ Γ .covariant m b) (hbk : Gen.IsMutLoanSubst blk) :
    letI c : GenChain D Δ Γ .covariant τ b :=
      GenChain.cons (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin)))
        (GenChain.single blk)
    c.Normal ∧ c.NoRefl ∧ c.FlipFree := by
  obtain ⟨h1, h2, h3⟩ := mutLoanSubst_normalisation_stable blk hbk
  exact ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩, ⟨rfl, h3⟩⟩


/-- `PSum`'s two constructors are disjoint.  ⚠ Factored out because
    `PSum.noConfusion` applied *in situ* leaves its two implicit `Sort`
    arguments as metavariables ("expected `?m = ?m`"); stating it standalone
    fixes them from the binders. -/
theorem psum_inr_ne_inl {α : Sort u} {β : Sort v} (a : β) (b : α) :
    (PSum.inr a : PSum α β) = PSum.inl b → False := by
  intro h; cases h

/-- **HOLE 19a — `GenChain.handOut` certifies rather than fires on a `Normal`
    chain.**  Sub-fact 1 of `HOLE 19`, isolated because I got it to within one
    step and the residue is worth handing over precisely.

    The proof is:
    ```
    | _, _, .single g, hn => by
        simp only [GenChain.handOut]
        split
        · exact ⟨_, rfl⟩
        · next h => exact absurd (hn.symm.trans h) (by simp)
    | _, _, .cons g t, hn => by
        have hn' : g.handOut? = none ∧ t.Normal := hn
        obtain ⟨w, hw⟩ := handOut_inr_of_normal t hn'.2
        simp only [GenChain.handOut, hw]
        split
        · exact ⟨_, rfl⟩
        · all_goals next h1 h2 => …
    ```
    The `single` case **closes**.  In the `cons` case `split` yields four
    branches; three close from `hn'.1 : g.handOut? = none` contradicting
    `h1 : g.handOut? = some _`.  The **one** residual goal is

    ```
    hw : t.handOut = PSum.inr w
    h2 : PSum.inr w = PSum.inl v✝
    ⊢ False
    ```

    — pure `PSum` constructor disjointness, in `{c' // …} ⊕' PLift t.Normal`.
    `simp`, `cases h2`, and `PSum.noConfusion h2` all failed to discharge it in
    the time I had; the likely fix is an explicit `noConfusionType` motive or
    `injection`/`nomatch` at the right universe, or restructuring the `split`
    as a `match hg : g.handOut?` so the second component is never destructured.

    **Difficulty: very low, but fiddly.**  It is the only thing between this
    module and a machine-checked `HOLE 19`. -/
theorem handOut_inr_of_normal : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    c.Normal → ∃ w, GenChain.handOut c = .inr w
  | _, _, .single g, hn => by
      simp only [GenChain.handOut]
      split
      · exact ⟨_, rfl⟩
      · next h => exact absurd (hn.symm.trans h) (by simp)
  | _, _, .cons g t, hn => by
      have hn' : g.handOut? = none ∧ t.Normal := hn
      obtain ⟨w, hw⟩ := handOut_inr_of_normal t hn'.2
      simp only [GenChain.handOut, hw]
      split
      · exact ⟨_, rfl⟩
      · next h1 h2 => exact (psum_inr_ne_inl _ _ h2).elim
      · next h1 h2 => exact absurd (hn'.1.symm.trans h1) (by simp)
      · next h1 h2 => exact (psum_inr_ne_inl _ _ h2).elim

/-- ✅ **HOLE 19, sub-fact 3.**  `GenChain.pushFlipStep` certifies rather than
    fires on a `FlipFree` chain.  Same shape as `handOut_inr_of_normal`. -/
theorem pushFlipStep_inr_of_flipFree : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    (hn : c.Normal) → (hr : c.NoRefl) → c.FlipFree →
    ∃ w, GenChain.pushFlipStep c hn hr = .inr w
  | _, _, .single g, hn, hr, hf => by
      simp only [GenChain.pushFlipStep]
      split
      · exact ⟨_, rfl⟩
      · next h => exact absurd (hf.symm.trans h) (by simp)
  | _, _, .cons g t, hn, hr, hf => by
      have hf' : g.pushFlip? = none ∧ t.FlipFree := hf
      obtain ⟨w, hw⟩ := pushFlipStep_inr_of_flipFree t hn.2 hr.2 hf'.2
      simp only [GenChain.pushFlipStep, hw]
      split
      · exact ⟨_, rfl⟩
      · next h1 h2 => exact (psum_inr_ne_inl _ _ h2).elim
      · next h1 h2 => exact absurd (hf'.1.symm.trans h1) (by simp)
      · next h1 h2 => exact (psum_inr_ne_inl _ _ h2).elim

/-- **HOLE 19 — normalisation is the identity on an already-normal chain.**

    `(hn : c.Normal) → (hr : c.NoRefl) → (hf : c.FlipFree) →
     ∃ w : Normalised c, normaliseFullFlip n c h = .inr w ∧ w.1 = c`

    This is half 1 of §11, currently **read from source rather than
    machine-checked**.  It is what turns
    `witnessShape_normalisationStable` into a statement about what `composeFuel`
    actually dispatches on, and it is equally what every *positive* coverage
    result needs — without it, a theorem about `w.1` cannot be connected to a
    theorem about `c`.

    Three sub-facts, each an induction on the chain:

    1. `GenChain.handOut c = .inr ⟨hn⟩` when `c.Normal`;
    2. `GenChain.dropReflCons g c' hnorm = .inr ⟨hnr⟩` when `(cons g c').NoRefl`;
    3. `GenChain.pushFlipStep c hn hr = .inr ⟨hf⟩` when `c.FlipFree`.

    Each pass is defined by `match h : <view> with | none => .inr … | some …`,
    so each is a `split` plus the hypothesis.  ⚠ The awkward part is the fuel:
    `dropRefls` and `pushFlips` are fuel-recursive, so the statement has to be
    proved for **all** `n` above the respective bound, not just the one
    `composeFuel` passes.

    **Difficulty: low-to-medium and entirely mechanical.  Existing work: none
    found.**  ⚠ It is a surprising gap — it is the lemma that makes every
    `Normalised`-quantified theorem in `Scratch/` non-vacuous, and this is the
    reason the fall-through witness could be stated in an assumed rather than a
    concluded form in the first place. -/
theorem normaliseFullFlip_eq_self (n : Nat) (c : GenChain D Δ Γ p a b)
    (h : c.decl < n) (hn : c.Normal) (hr : c.NoRefl) (hf : c.FlipFree) :
    ∃ w : Normalised c, GenChain.normaliseFullFlip n c h = .inr w ∧ w.1 = c :=
  sorry

/-! # §12 — ⚠⚠ HOLE 8's SURVIVING ROUTE, MACHINE-CHECKED

§7.3 of `reports/report-global-coverage.md` argued that the `pairRewriteStep?`
repair is dead — `PairStep` carries a `Descends` field, denoting a block charges
`comp₃`, and `Descends` forbids that — but that a different route survives: keep
the block **in the chain** and let the *end-read* view `GenChain.asMutLoanSame?`
read past a trailing block.  That argument was marked **inferred**.  It is now
**machine-checked**, and it is better than claimed: *both* `comp₂` and `comp₃`
strictly drop, where `Descends` needs only one of them.

The arithmetic, from the definitions:

* `Gen.declSize (.base _) = 0` (`SubtypeTMeasure.lean:779`) — a `base` costs
  `comp₂` nothing, so the whole `comp₂` movement is the block's.
* `Gen.mass (.base h) = h.size`, `SubtypeVT.size (.covariant h) = 1 + h.size`,
  `SubtypeT.size (.mutLoanSame _ _ h) = 1 + h.size` (`:966`, `:100`, `:87`) —
  so peeling the rule application drops `comp₃` by exactly **1**.
* `Gen.npromoAt (.base h) = h.npromo` and
  `SubtypeT.npromo (.mutLoanSame _ _ h) = h.npromo` (`:729`, `:168`) — the rule
  promotes nothing, so `comp₁` is **exactly equal**, not merely `≤`.  ⚠ This is
  why no side hypothesis about `npromoAt` is needed.

The block half is supplied by `Gen.asMutLoanBlk?` itself, which already returns
a `Descends` for the content block (`Step/Loans.lean:628–635`). -/

/-- ✅✅ **HOLE 8's measure obligation, discharged.**

    Replacing `[intro, block]` by `[intro's premise, content block]` — the
    end-read route — satisfies `Descends`.  The only hypothesis is the block's
    own `Descends`, which `Gen.asMutLoanBlk?` hands back.

    ⚠ This does **not** by itself close `HOLE 8`: what remains is to *write* the
    extended `GenChain.asMutLoanSame?` arm and check its other components (the
    `Sublist` on nodes, and the `{x} → SubtypeVT x τ' → SubtypeVT x b` function).
    But the measure was the part everyone believed was fatal, and it is not.

    ✅ **Non-vacuity checked**, because this project has been burned by vacuous
    measurements: deleting `hd` makes `omega` fail with
    `c - d ≥ 1 where c := content.npromoAt, d := blk.npromoAt` — the block's own
    `Descends` is genuinely load-bearing, not decoration. -/
theorem introBlock_endRead_descends {τ τ' τ'' : Value} {α : Option Lifetime}
    (hin : SubtypeT D Δ Γ τ τ') (hv' : m = .mutLoan α τ')
    (blk : Gen D Δ Γ .covariant m b) (content : Gen D Δ Γ .covariant τ' τ'')
    (hd : Descends content.measure blk.measure) :
    Descends
      (GenChain.cons (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant hin)) (GenChain.single content)).measure
      (GenChain.cons (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutLoanSame (v₀ := τ) rfl hv' hin)))
        (GenChain.single blk)).measure := by
  simp only [Descends, Gen.measure, GenChain.measure, GenChain.npromoAt,
    GenChain.decl, GenChain.mass, Gen.npromoAt, Gen.declSize, Gen.mass,
    SubtypeVT.size, SubtypeVT.npromo, SubtypeT.size, SubtypeT.npromo] at hd ⊢
  omega

/-! # §13 — ⚠⚠ THE 30 SURVIVORS ARE **ONE** MISSING CASE, not thirty problems

`reports/genchain-rs`, `consume 400 4 1,2,3,5,7,11,13,17` (85017 chains, 3.3 s,
129 MB): after the three hypotheses of §3–§4, **30** dispatch fall-throughs
survive.  Their shape breakdown is:

```
mutLoanRight       + {box, mutBorrow, mutLoan, shrLoan, tuple} : 21
mutBorrowDeadRight + {adt, shrLoan}                            :  3
shrBorrowDeadRight + {cons, mutLoan}                           :  3
bot                + {mutBorrow, tuple}                        :  3
```

and the decisive counter is:

```
H. survivor: GATED AT HEAD ONLY (front-read gap) : 30      ← 30 of 30
H. survivor: gated at tail only                  :  0
H. survivor: gated at both ends                  :  0
H. survivor: NOT gated at either end             :  0
```

**Every survivor is a gated rule at the chain's FIRST position followed by a
comparison.**  (`Subtype-Bot`, `-MutableBorrow-Dead-Right` and
`-SharedBorrow-Dead-Right` are the forget-right rules — `bot_isGated` above, and
`Rule::is_forget_right` in the model — so all four families are `Gen.IsGated`.)

**Why they fall through, and why it is one case.**  The gated arms are
*end-read*: `composeMutLoanRight` guards on `GenChain.asMutLoanRight?`, which
reads `asMutLoanRightLast?`, and `composeForgetGate` walks back from the last
element.  A gated element at the **front** is therefore read by nothing, while
the comparison at the back stops any uniform walk (the head is not a
comparison).  Lean *does* have the front-reading views —
`Gen.asForgetGateFirst?` and `GenChain.asMutLoanRightFirst?` — but they are
wired only to the `contravariant`/`invariant` arms.

⚠ **So `HOLE 11` and `HOLE 16` are not two open-ended residues: they are the
single obligation "a gated rule at the FRONT of a covariant chain fires".**  One
arm, using views that already exist.  That is worth more than the rest of this
hole list combined.

⚠⚠ **Honest caveat on the contravariant half.**  Of the 30, **13** are covariant
and **17** contravariant.  The covariant 13 are a genuine Lean gap as described.
The contravariant 17 are **partly a fourth model divergence (M4)**: the model's
`lean_arm` tests `composeMutLoanRightContra` against the chain's *last* element
(the whole branch sits inside `if let Elem::B(_) = last`), whereas Lean's
contravariant arm reads `asMutLoanRightFirst?` — the *first*.  So some of the 17
would be claimed by Lean and are model artefacts.  **The `30/30` head-position
signature is robust; the covariant/contravariant split is not.**  I did not fix
M4 — doing so is the first step for whoever takes this hole. -/

end GlobalCoverage

/-! # §11 — axiom audit

Everything in this module that is **not** one of the enumerated holes is
`sorryAx`-free.  In particular the §2 correction and the §10 validation of the
extra hypothesis are proofs, not assertions. -/

#print axioms BorrowCheck.BC.GlobalCoverage.asMutLoanB?_isSome_of_mutLoanSubst
#print axioms BorrowCheck.BC.GlobalCoverage.elem_quadrichotomy
#print axioms BorrowCheck.BC.GlobalCoverage.endRead_cons
#print axioms BorrowCheck.BC.GlobalCoverage.firstRead_cons
#print axioms BorrowCheck.BC.GlobalCoverage.loanCancel_of_headMoves
#print axioms BorrowCheck.BC.GlobalCoverage.bot_isGated
#print axioms BorrowCheck.BC.GlobalCoverage.mutLoanSubst_normalisation_stable
#print axioms BorrowCheck.BC.GlobalCoverage.witnessShape_normalisationStable
#print axioms BorrowCheck.BC.GlobalCoverage.handOut_inr_of_normal
#print axioms BorrowCheck.BC.GlobalCoverage.pushFlipStep_inr_of_flipFree
#print axioms BorrowCheck.BC.GlobalCoverage.introBlock_endRead_descends
#print axioms BorrowCheck.BC.GlobalCoverage.witnessHead_isIntro
#print axioms BorrowCheck.BC.GlobalCoverage.witnessShape_not_noStrandedIntro

end BorrowCheck.BC
