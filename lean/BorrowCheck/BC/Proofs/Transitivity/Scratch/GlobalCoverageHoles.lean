/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverageHoles —
  **the ten `sorry`-carrying declarations lifted out of
  `Scratch/GlobalCoverage.lean`, so that its other 83 declarations can be
  promoted into the shipped `BC` closure without carrying a hole with them.**

  ⛔⛔ **THIS MODULE MUST STAY OUTSIDE `lake build BC`.**  It exists precisely so
  that the promotion moves *proved* material and leaves the holes behind; putting
  it back into `BC`'s closure would move the hole rather than close it.

  ⭐ **Why this is safe, machine-verified, not argued.**  A full `#print
  axioms`-equivalent audit of every declaration in all 27 `Scratch/` modules of
  `Scratch/Assembly.lean`'s import closure (1690 declarations, enumerated from
  the *environment*, not from source text) found exactly **10** `sorryAx`-tainted
  declarations — the ten below — and **no other declaration in any of the 27
  depends on any of them**.  A comment-stripped scan of every `.lean` file in
  `lean/BorrowCheck` finds **zero** code consumers: every apparent hit is a
  different declaration with the same short name in another namespace
  (`HoleExcl.isElim_excl`, `HoleWalk.cmp_view_agree_*`, `Hole6And10.cmp_view_agree`,
  `HoleUniform.cmp_view_agree`, `Hole11Fuse.gated_cons_ext`) — i.e. the *proved*
  replacements.  `Assembly.globalCoverageA` is axiom-clean
  (`propext, Classical.choice, Quot.sound`) and cites none of them.

  ⚠⚠ **THESE ARE NOT ALL OPEN OBLIGATIONS.**  Several are known **FALSE as
  stated**, and the file they came from says so:
  `pairStep_isSome_of_introBlock` (HOLE 8) is refuted by
  `Hole8.pairStep_isSome_of_introBlock_refuted`; `pairStep_isSome_of_cmpElim`
  (HOLE 10) is headed "⚠⚠ FALSE AS STATED" in `Hole6And10.lean`; `gated_cons`
  (HOLE 11) is refuted by `Hole11.not_viewFires` and superseded by
  `Hole11Fuse.gated_cons_ext`.  ⛔ **Do not "discharge" one of these without
  first reading its refutation** — the statement is the thing that is wrong.

  ⭐ **This module is a STANDING TEST and must be registered** in
  `Scratch.lean`, or it becomes a test that cannot fail — the exact incident the
  `lakefile.lean` docstring memorialises.

  The text below is byte-identical to what was removed, docstrings included.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
-- laneBlock4: HOLE 15 closes by composing two already-proved WallDispatch lemmas
-- (`hole15b_holds` : header ⇒ composeHeader; `composeAdt_isSome_of_folded` : folded
-- endpoints + composeHeader ⇒ composeAdt).  Only `Scratch.lean` imports this module,
-- so importing `WallDispatch` (whose closure does not reach here) introduces no cycle.
import BorrowCheck.BC.Proofs.Transitivity.Scratch.WallDispatch

namespace BorrowCheck.BC
namespace GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {p : Variance} {a b m : Value}


/-! ## `isIntro_excl` — HOLE 1  (was `Scratch/GlobalCoverage.lean:1043-1062`) -/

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


/-! ## `isElim_excl` — HOLE 2  (was `Scratch/GlobalCoverage.lean:1063-1071`) -/

/-- **HOLE 2 — the elimination's negative facts**, the mirror of `HOLE 1`.

    **Difficulty: low-to-medium**, same shape and cost as `HOLE 1`.
    **Existing work: the mutable-loan third, again from `Gen.mutLoanRule_view`.** -/
theorem isElim_excl (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (hg : Gen.IsElim g) :
    ¬ Gen.IsCmp g hnr ∧ ¬ Gen.IsIntro g ∧ ¬ Gen.IsGated g :=
  sorry


/-! ## `cmp_view_agree` — HOLE 6  (was `Scratch/GlobalCoverage.lean:1340-1372`) -/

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


/-! ## `pairStep_isSome_of_introBlock` — HOLE 8  (was `Scratch/GlobalCoverage.lean:1403-1496`) -/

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


/-! ## `pairStep_isSome_of_cmpElim` — HOLE 10  (was `Scratch/GlobalCoverage.lean:1521-1569`) -/

/-- **HOLE 10 — the comparison-then-elimination pair.**

    A comparison immediately followed by an elimination admits a local rewrite:
    the elimination commutes leftwards to the front of the chain, where a
    first-read view meets it.  This is the third sub-case of `HOLE 12`.

    **Difficulty: low-to-medium.  Existing work: nearly closed.**
    `Gen.pairStep?_isSome_of_elimRight` (`Step/Loans.lean`) is exactly this for
    the mutable-loan fragment, where "comparison" means `Subtype-MutableLoan`.
    ⚠⚠ **THE GAP IS NOW LOCATED EXACTLY — it is ONE bridge, not the hole.**
    `HoleGuards.cmpElim_collapse` collapses the 7 × 2 = **14** combinations to
    **2**:

    ```
    (g.asMutLoanB?.isSome ∧ h.asMutLoanDeadLeftFirst?.isSome) ∨
    (g.asShrLoanB?.isSome ∧ h.asShrLoanDeadLeftFirst?.isSome)
    ```

    ✅ ⚠ **and it is stated at arbitrary `p`, proved using ONLY endpoint `PLift`
    extraction — no `cases p` anywhere** (I read the proof).  **So the collapse
    holds at all three variances.**  The twelve impossible combinations die on
    head-constructor mismatch alone.

    ⚠⚠ **What remains is exactly this bridge**, and only it:

    > `g.asMutLoanB?.isSome = true → SubtypeVT.IsMutLoanRule …`  (and the `shr`
    > analogue)

    because the shipped `pairStep?_isSome_of_elimRight` (`:3782`) and
    `…_of_shrElimRight` (`:4390`) consume `IsMutLoanRule`, which is
    `| .covariant h => … | _ => False` (`:3399`), while `asMutLoanB?` fires at
    **all three** variances.  **That one implication is the whole covariance
    gap.**

    ⚠ **STATUS (see D5): CLOSED at covariant, OPEN at contravariant and
    invariant, and NOT vacuous there** —
    `SubtypeVT.descMutLoan?` has all three variance arms, so `IsCmp` is not
    definitionally empty off-covariant.  The shipped bridges
    (`pairStep?_isSome_of_elimRight` `:3782`, `…_of_shrElimRight` `:4390`, with
    `mutLoanRule_view` `:3901` / `shrLoanRule_view` `:4503` supplying the middle
    hypothesis and `asMutLoan?_isSome_of_blk` `:3412` the wide→narrow step) are
    **covariant-only**, because `IsMutLoanRule` is `| _ => False` off-covariant.
    Generalising it to the other six comparison families is the work; the
    shared-loan member is again a copy (§63.10.3(1)). -/
theorem pairStep_isSome_of_cmpElim (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hnr : g.isRefl? = none) (hg : Gen.IsCmp g hnr) (hh : Gen.IsElim h) :
    Gen.PairMoves g h :=
  sorry


/-! ## `gated_cons` — HOLE 11  (was `Scratch/GlobalCoverage.lean:1570-1619`) -/

/-- **HOLE 11 — the gated elements.**

    A `Subtype-MutableLoan-Right` element, or a forget gate, at the head of a
    chain: `composeMutLoanRight` / `composeForgetGate*` fire.

    ⚠⚠ **SUPERSEDED IN ITS COVARIANT HALF — see §15.**  This docstring used to
    say that `Subtype-MutableLoan-Right` is a **context** obligation: that the
    premise sits at `Γ.kill α`, that only `LftDead Γ α` brings it back, and that
    the only routes are `forgetBack` or "a `Ctx.Le` strengthening that does not
    exist".  **That is false.**  `Gen.mutLoanRightShift?` (`MutLoanRight.lean:183`)
    performs the `Γ.kill α → Γ.kill β` move *inside the view* by
    `Ctx.Le.kill_le`, and it is **unconditionally `some` at covariant**
    (`| covariant => exact some ⟨⟨Ctx.Le.kill_le hlc⟩, …⟩`), `none` at the other
    two.  So **covariant is the polarity already wired for a head-positioned
    gate**, and the covariant half of this hole is discharged by the dispatch
    itself.

    ⚠ `Scratch/Row3.lean` proves both guards of `composeMutLoanRight` **fire** on
    `[base_cov(mutLoanRight), base_cov(mutLoan)]`, universally quantified over
    every premise of both rules.  **Whoever takes this hole should try
    discharging the covariant case from `Row3.lean` before proving anything.**

    What genuinely remains: the **contravariant and invariant** gate positions,
    where `mutLoanRightShift?` really is `none`, plus (4), `forgetBack` declining
    to cross a mutable borrow, a constructor value, a type variable, a dead-left
    loan peel, or a folded ADT that `forgetAdt` declines.

    **Difficulty: medium for the covariant half (likely a citation), high and
    open for the rest.**
    **Existing work: `Scratch/Row3.lean`; the ForgetBlock F1 arms and FrontWalk
    are partial credit for (4).** -/
theorem gated_cons (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hg : Gen.IsGated g) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  -- ⚠⚠⚠ **RE-OPENED by D7, and this is a CORRECTION, not a regression.**
  --
  -- It closed in one line against the polarity-**blind** marker, because
  -- `headIsGated (cons g t)` is `Gen.IsGated g` definitionally.  That
  -- permissiveness is exactly what made `HOLE 16` false — **the difficulty was
  -- moved here, not removed.**
  --
  -- Against the polarity-**aware** marker it is **FALSE at `covariant` and
  -- `invariant`**: there `gatedAtClaimedEnd` is `lastIsGated`, and a gated
  -- *head* says nothing about the last element.  Those are precisely the
  -- covariant head-gated residue rows of §13.
  --
  -- ✅ The contravariant half is `gated_cons_contra` below, and is proved.
  sorry


/-! ## `GenChain.viewFires` — the view-level coverage theorem  (was `Scratch/GlobalCoverage.lean:1701-1788`) -/

/-- **THE GLOBAL COVERAGE THEOREM, view level.**

    On a chain that is `Normal`, `NoRefl`, `FlipFree` and `declSub`-free, every
    one of whose elements is read by some element view, and in which no
    introduction and no elimination is stranded, **some chain view fires**.

    ⚠⚠ **`Reachable` WEAKENED to `AllUses NDS` — the structural unblock for
    `HOLE 12`/`HOLE 13`.**  `GenChain.Reachable` is generated by the compose
    entry and the descents, **not** by `cons`, so it does *not* restrict to a
    tail — which meant the induction could not invoke itself and both `cons`
    sub-cases were stuck for a reason that had nothing to do with coverage.

    All the hypothesis is ever used for is to exclude `declSub`, and
    `NoDeclSub.reachable_allUses_noDeclSub_uncond` delivers exactly that from
    `Reachable` — **unconditionally**.  `AllUses` *is* elementwise
    (`SubtypeTGen.lean:412`), so it restricts to the tail
    (`HoleCompare.allUses_tail`), and so do `Normal`, `NoRefl` and `FlipFree`.

    The result is **strictly more general** — any caller holding `Reachable`
    converts with `HoleCompare.reachable_gives_allUses` — and the induction
    hypothesis is now available.

    Compare `GenChain.mutLoanFragment_covered` (`Step/Loans.lean:3947`): same
    conclusion shape (a disjunction of `…isSome = true`), same induction on the
    chain, same "head class × tail answer" case analysis.  The fragment theorem
    is this one restricted to `AllMutLoanRule`, where `AllElemView`,
    `NoStrandedIntro` and `NoStrandedElim` are all automatic because every
    element is a covariant `base` at one of three rules. -/
theorem GenChain.viewFires (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
    c.Normal → c.FlipFree → c.AllUses NoDeclSub.NDS →
    c.AllElemView hnr → c.NoStrandedIntro → c.NoStrandedElim →
    c.ViewFires hnr hD ctor
  | _, _, .single g, hnr, _, _, _, hev, _, _ =>
      viewFires_single g hD ctor hnr hev
  | _, _, .cons g t, hnr, hn, hff, hr, hev, hsi, hse => by
      have hev' : Gen.HasElemView g hnr.1 ∧ t.AllElemView hnr.2 := hev
      have hsi' : (Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t ∨
          (GenChain.cons g t).endReadFires) ∧
          t.NoStrandedIntro := hsi
      have hse' : (t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t ∨
          (GenChain.cons g t).endElimFires) ∧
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


/-! ## `composeAdt_isSome_of_view` — HOLE 15  (was `Scratch/GlobalCoverage.lean:1838-1919`) -/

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

    ⚠⚠⚠ **RESTATED — the original was FALSE.**
    ⛔ **RULE 71 — CITATION CORRECTED.**  The refutation cited here was
    `hole15_false_on_wall`; ⛔ it is **RETIRED** (`HoleGuards.lean:410-419`),
    together with `composeHeader_eq_none_of_asAdtArg` used in point 2 below.
    Reason: `composeHeader` no longer reads `asAdtArg?` off the *un-normalised*
    `hd.hdr` — it reads the normalised `wn.1` (`normaliseFullFlip`), on which the
    refl-induced `cons → adt` wall does not arise, so `asAdtArg? hd.hdr = none`
    no longer forces `composeHeader = none`.  ⚠ **The original statement is still
    false** — points 1 and 3 below stand on their own and neither mentions the
    wall — but the *evidence named here no longer exists*, and points 2's
    mechanism is superseded by `HoleGuards.composeHeader_isSome_of_asAdtArg_some`
    (the `some` direction, on `wn.1`) and
    `HoleGuards.hole15_conclusion_imp_composeHeader` (`:473`), both live.
    Three facts, each read at source:

    1. **The disjunction was decoration.**  `composeAdt` (`:399`) and
       `composeField` (`:1284`) *both* open with the same
       `match composeHeader … | none => none` line, so when the header gate
       declines **both** disjuncts are `none` simultaneously.  The original
       statement was therefore equivalent to "`composeHeader` succeeds", which
       `asAdtHeader?.isSome` does **not** imply.
    2. **The gate declines via `asAdtArg?`**
       (`composeHeader_eq_none_of_asAdtArg`).
    3. ⚠ **`asAdtHeader?` admits what `asAdtArg?` refuses.**
       `Value.HasAdtArgs v T αs τs := v = .adt … ∨ ∃ n υs, v = .cons …`
       (`Step/Adt.lean:27–29`, docstring *"folded or not"*), whereas
       `asAdtArg?` carries `PLift (a = .adt T αs τs)`.  So a **`cons → adt`**
       chain passes the header view and fails the argument view.

    ⚠⚠ **That counterexample class IS §36.2's wall** — length ≥ 2, `cons → adt`,
    the `BUILT 65 · refused 65 · UNCLAIMED 65` population.  This skeleton and the
    F1 workstream have been describing the **same obstruction from two
    directions**, which is why neither could close it alone.

    **The repair chosen here** is to add `harg` — the argument view's success —
    as an explicit hypothesis, so the statement is **true** and the difficulty is
    where it belongs.  ⚠ Discharging `harg` is then a *separate, named*
    obligation and is **exactly** what F1's merged additive entry point
    `GenChain.forgetGateFrontBlockOr?` was built for: reaching the shape
    **without** `composeHeader`'s permission.  When F1's restatement lands, this
    hypothesis should be replaced by a call to it.

    ⚠ I deliberately did **not** weaken the conclusion to `composeField` alone:
    fact 1 says the `∨` is harmless, and keeping it costs nothing while leaving
    room for whichever arm the eventual proof uses.

    **Difficulty: medium, and now correctly located** — `harg`, not the guards.
    **Existing work: `Gen.asAdtField?_isSome_of_adt_wf` and
    `GenChain.wellFormed_iff` (both `sorryAx`-free) close the `AdtBlockOk` half;
    F1's entry point is the route for `harg`.** -/
theorem composeAdt_isSome_of_view (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asAdtHeader? w.1).isSome = true)
    -- ⚠⚠ **THE HYPOTHESIS THE REFUTATION SHOWS IS NECESSARY.**  Without it the
    -- statement is **FALSE**; see the docstring.
    (harg : (GenChain.asAdtArg? w.1).isSome = true) :
    (composeAdt hwa hwb c hr hf w rec).isSome = true ∨
      (composeField hD hwa hwb c hr hf w rec).isSome = true := by
  -- `composeHeader` succeeds from the header view alone (`hole15b_holds`, proved).
  have hcH : (composeHeader hwa hwb c hr hf w rec).isSome = true :=
    WallDispatch.hole15b_holds hwa hwb c hr hf w rec hv
  -- `harg` pins BOTH endpoints as *folded* ADTs, which is exactly `composeAdt`'s
  -- endpoint `dite`.  Then `composeAdt_isSome_of_folded` (proved) fires.
  obtain ⟨ar, har⟩ := Option.isSome_iff_exists.mp harg
  obtain ⟨T, αs, τs, αs', τs', hLp, hRp, ac⟩ := ar
  exact Or.inl (WallDispatch.composeAdt_isSome_of_folded hwa hwb c hr hf w rec
    hLp.down hRp.down hcH)


/-! ## `gatedGuard_isSome` — HOLE 16  (was `Scratch/GlobalCoverage.lean:1920-1978`) -/

/-- **HOLE 16 — the gated guards.**

    `composeMutLoanRight` matches `GenChain.mutLoanRightForget?` **before**
    `asMutLoanRight?`, and the three `composeForgetGate*` fail exactly when
    `GenChain.forgetGateBack?` / `forgetGateFront?` decline — which they do when
    `forgetBack` meets a mutable borrow, a constructor value, a type variable, a
    dead-left loan peel, or a folded ADT that `forgetAdt` declines.

    ⚠ It is stated separately from `HOLE 11` because `HOLE 11` is about the
    *element* being gated and this is about the *transport* crossing the rest of
    the chain.  `HOLE 11` is now **closed** (the fifteenth disjunct), so this is
    the whole of the gated obligation.

    ⚠⚠ **The "no route" label of §63.10.3(4) is STALE — retracted.**
    `GenChain.mutLoanRightForgetWalk?_isSome` (`FrontWalk.lean:237–259`) already
    reduces the first disjunct to `Coverage.ForgetBackTotalOn`, which is a named,
    separately-attackable obligation rather than an absence of route.  And §15's
    M5 correction removes the covariant `Γ.kill α` framing entirely.

    ⚠ **Five members, not four.**  `composeMutLoanRightContra` belongs here —
    the obligation moved from `HOLE 14`, where it is **false** at that
    statement's `p`-polymorphic generality (it `cases p` and is hard-`none` off
    polarity).  The statement below already carries all five; the repaired
    member is shipped as `composeMutLoanRightContra_isSome_of_view_of_walk`.

    ⚠⚠⚠ **STATUS: FALSE AS STATED — see D7.**  The hypothesis is polarity-blind
    while the arms are polarity- and end-specific: at `covariant` the gate arms
    read the chain's **LAST** element (`GenChain.EndsInGate`), so a covariant
    **head** gate satisfies `headIsGated` and no arm fires; symmetrically a
    contravariant **last** gate.  Both directions are real residue rows.
    **Fix the fifteenth disjunct first (D7), then this becomes provable modulo
    `Coverage.ForgetBackTotalOn`.**

    **Difficulty: high for the `forgetBack` transport; the rest is assembly.**
    **Existing work: `mutLoanRightForgetWalk?_isSome`, `Row3.lean` (covariant),
    the ForgetBlock F1 arms and FrontWalk.** -/
theorem gatedGuard_isSome (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    -- ⚠⚠ **BOTH halves of the marker.**  `ViewFires`' fifteenth disjunct is
    -- `headIsGated ∨ lastIsGated`, and this hole is its only discharger — so
    -- taking `headIsGated` alone left the `lastIsGated` half with **no route at
    -- all**, and `HOLE 17`'s assembly would have been stuck on it.  Found by
    -- attempting the assembly, which is how nine of this file's statement bugs
    -- have been found.
    --
    -- ⚠ The two halves are not redundant: they are the two ends of §13's
    -- front/end map.  `composeMutLoanRight` and `composeForgetGate` are
    -- **END**-read at covariant, so a gated *last* element is exactly what they
    -- claim; the `…Contra` arms are **FRONT**-read.  Each half has its own arm.
    (hv : w.1.headIsGated ∨ w.1.lastIsGated) :
    (composeMutLoanRight hwa hwb c hr hf w rec).isSome = true ∨
    (composeMutLoanRightContra hwa hwb c hr hf w rec).isSome = true ∨
    (composeForgetGate hD hwa c w rec).isSome = true ∨
    (composeForgetGateContra hD hwb c w rec).isSome = true ∨
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true :=
  sorry


/-! ## `GenChain.globalCoverage` — the dispatch-level coverage theorem  (was `Scratch/GlobalCoverage.lean:2000-2046`) -/

/-- **THE GLOBAL COVERAGE THEOREM, dispatch level.**  This is the exact negation
    of `Coverage.introBlockShape_reaches_fallthrough`'s conclusion, and it is
    what `composeFuel`'s fall-through needs.

    ⚠ Stated with the two extra hypotheses of §3.
    `Coverage.fallthrough_reachable_fresh_stamped` shows that **without** them
    the statement is false.
    ⛔ **RULE 71 — CITATION CORRECTED, AND ITS SIGN HAD FLIPPED.**  This used to
    add "§10's `witnessShape_not_noStrandedIntro` shows they are *exactly* what
    that witness lacks".  ⛔ That theorem no longer exists, and its replacement
    proves the **opposite**: `witnessShape_noStrandedIntro` (`:2010`) shows the
    witness now **SATISFIES** `NoStrandedIntro`, via the third disjunct
    `endReadFires` added by Lane A's admit-and-serve.  §10's own docstring
    already records the flip, so this sentence had been contradicting its own
    file.  ⇒ the witness is no longer excluded by `hsi`; it is **admitted and
    served**, which is the whole point of the repair.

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


end GlobalCoverage
end BorrowCheck.BC
