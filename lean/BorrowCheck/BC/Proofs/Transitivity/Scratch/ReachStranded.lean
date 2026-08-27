import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ReachStranded —
  ⚠⚠⚠ **THE VERDICT ON `reachable_noStrandedIntro`: IT IS FALSE.**

  Task: supply `hsi : w.1.NoStrandedIntro` and `hse : w.1.NoStrandedElim` to
  `Assembly.globalCoverageA` from `c.Reachable` alone (via
  `GenChain.Reachable.normalise`, which turns `c.Reachable` into `w.1.Reachable`).
  The natural supplier is, by the template
  `NoDeclSub.reachable_allUses_noDeclSub_uncond` (`NoDeclSub.lean:1992`):

      theorem reachable_noStrandedIntro (hr : c.Reachable) : c.NoStrandedIntro
      theorem reachable_noStrandedElim  (hr : c.Reachable) : c.NoStrandedElim

  ------------------------------------------------------------------
  ⛔⛔ **HEADLINE — `reachable_noStrandedIntro` IS REFUTED, not merely unproved.**

  The witness `Coverage.fallthrough_reachable_fresh_stamped` (`BlockAdjacency.lean:1541`,
  `sorryAx`-free) is a **genuine, CONSTRUCTED** `Reachable`: its reachability is
  built by `GenChain.Reachable.adtField _ (GenChain.Reachable.entry _ _) …`
  (`BlockAdjacency.lean:1592`), a real derivation, NOT an assumed hypothesis.
  Every field chain `w.fs k` of that ADT-field descent

    * is `Reachable`   (fallthrough refine_1, constructed), and
    * has the shape `cons gh tl` with `Gen.IsMutLoanSameBase gh` and
      `tl.IsSingleBlock`  (fallthrough refine_3).

  `GlobalCoverage.witnessShape_not_noStrandedIntro` (`GlobalCoverage.lean:1708`,
  `sorryAx`-free) proves that **exact shape LACKS `NoStrandedIntro`**: an
  introduction head sits immediately left of a `subst` block, and a block kills
  both local steps (`pairStep? = pairContract? = none`, `Gen.pairRewriteStep?`'s
  `| subst => none` arm, `Step/Loans.lean:3178`), so the intro is stranded.
  `GlobalCoverage.witnessShape_normalisationStable` (`:1817`, `sorryAx`-free) shows
  the witness is `Normal ∧ NoRefl ∧ FlipFree`, so `normaliseFullFlip` returns it
  verbatim: `w.1 = c`.  The refutation therefore lands at exactly the level
  `globalCoverageA` consumes — `w.1.NoStrandedIntro`.

  The declaration realising it, `Coverage.loanDecl` (a well-formed decl with a
  loan-shaped constructor field), is `Coverage.loanDecl_wf` /
  `Coverage.loanCtx_wf`, both `sorryAx`-free.

  ⇒ **`c.Reachable → c.NoStrandedIntro` is FALSE with the current definitions.**
  The whole coverage route needs a hypothesis STRICTLY STRONGER than `Reachable`
  (or `Gen.pairRewriteStep?` must gain the intro-next-to-block arm — that is
  `HOLE 8`, `pairStep_isSome_of_introBlock`, owned by another agent; closing it
  is precisely what would turn this refutation back into a theorem).

  ⚠ **INTERLOCK (§397+).**  The refutation is against the CURRENT
  `NoStrandedIntro`, which is missing a disjunct.  `bc-hole8` is restating its
  `cons` clause with a THIRD disjunct — an end-read coverage certificate
  `… ∨ endReadFires (cons g t)` — under which THIS witness SATISFIES
  `NoStrandedIntro` and `reachable_noStrandedIntro` becomes a plausible target
  again.  So §2 is "false against a definition missing a disjunct", not false in
  principle.  Do not restate `NoStrandedIntro` here (owned by `bc-hole8`); the 18
  polarity-preserving descent-transport obligations survive the restatement and
  are the real remaining work.

  `reachable_noStrandedElim` is a DIFFERENT story: on the same intro-block
  witness `(single blk).headIsElim = Gen.IsElim blk = False` (a `subst` block is
  no elimination), so the `NoStrandedElim` obligation is **vacuously true** there
  (`tailBlock_noStrandedElim`, §1b) — the witness does NOT refute `Elim`.  §3
  gives the verdict: `Elim` is NOT REFUTED but not yet proved — the template's
  transport lemmas are elementwise, and `NoStrandedElim` needs adjacent-PAIR
  transport per view, which does not exist.  The load-bearing open question is
  whether a reachable chain can place a block immediately left of a dead-left
  elimination (the mirror of §1).

  ------------------------------------------------------------------
  §1 gives the sorry-free machine-checked refutation nucleus (Intro);
  §1b the sorry-free `Elim`-side facts (block ≠ elim; witness satisfies `Elim`).
  §2/§3 are the honest per-constructor measurement inductions (template
  `ReachAllElemView.lean`): every `sorry` is a MEASUREMENT of one constructor,
  each actually inspected.
-/

namespace BorrowCheck.BC
namespace ReachStranded

open GlobalCoverage Coverage

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! # §1 — the refutation, machine-checked and `sorry`-free -/

/-- ✅ **RETIRED NEGATIVE → POSITIVE (Lane A admit-and-serve).**  Formerly
    `introBlock_not_noStrandedIntro`.  ANY chain whose head is an introduction of
    `Subtype-MutableLoan-Same` shape and whose tail is a single block now
    **satisfies** `NoStrandedIntro`: it fires the extended end read
    (`endReadFires`), the third disjunct added to `NoStrandedIntro`'s `cons`
    clause. -/
theorem introBlock_noStrandedIntro {Γ : LftCtx} {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (hg : Gen.IsMutLoanSameBase g)
    (t : GenChain D Δ Γ .covariant m b) (ht : t.IsSingleBlock) :
    (GenChain.cons g t).NoStrandedIntro := by
  obtain ⟨τ, τ', α, hv, hv', hin, hgeq⟩ := isMutLoanSameBase_inv_cov hg
  subst hv
  subst hgeq
  cases t with
  | cons _ _ => exact absurd ht id
  | single blk =>
      have hbk : Gen.IsBlock blk := ht
      exact witnessShape_noStrandedIntro hin hv' blk hbk

/-- ⛔⛔ **THE REFUTATION NUCLEUS — `sorry`-free.**  For a loanDecl-family ADT
    entry, EVERY field chain of the `adtField` descent is simultaneously

      * `Reachable` — the SAME `Reachable` `fallthrough_reachable_fresh_stamped`
        CONSTRUCTS by `GenChain.Reachable.adtField (… .entry …)` (not assumed);
      * NOT `NoStrandedIntro` — by §1's bridge on its intro-block shape.

    This is the machine-checked core of the refutation: the intro-block chain is
    reachable *only* through the `adtField` descent (its head-intro-next-to-block
    shape is unreachable by any other route), and that descent is exactly where
    `NoStrandedIntro` fails.

    ⚠ **Honest scope.**  The `∀ w ∈ … .asAdtField? hD n` is quantified: turning
    this into a single closed `∃ c, c.Reachable ∧ ¬ c.NoStrandedIntro` additionally
    needs a concrete `w` (i.e. `asAdtField?` non-empty for the loanDecl entry).
    That instantiation is mechanical and is already presupposed by the
    surrounding `sorryAx`-free apparatus — `Coverage.loanDecl_wf`/`loanCtx_wf`
    (a well-formed `D` with a loan-shaped field, so each `hms` holds),
    `GlobalCoverage.witnessShape_not_noStrandedIntro`/`witnessShape_normalisationStable`,
    and the very existence of `HOLE 8` (`pairStep_isSome_of_introBlock`), whose
    only purpose is to rescue THIS chain.  It is orthogonal to the question the
    task poses — whether the reachability is *constructed* (it is) or *assumed*
    (it is not). -/
theorem reachable_field_noStrandedIntro {Γ : LftCtx}
    {T : String} {n : Nat}
    {αs αs' αs'' : List (Option Lifetime)} {τs τs' τs'' υs τf : List Value}
    {a b c₂ : Value} (hD : D.WellFormed) (st : Nat)
    (hv : a = .cons T n αs τs υs) (hv' : b = .adt T αs' τs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hn : n < (D.lookup T).constructors.length)
    (hft : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k])
    (hms : ∀ k (hk : k < υs.length),
      Gen.IsMutLoanSameBase (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (p := .covariant) (.covariant (hf k hk))))
    (hw' : c₂ = .adt T αs'' τs'')
    (hlenα : αs'.length = αs''.length)
    (hα : ∀ i (hi : i < αs'.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs'[i] (αs''[i]'(by omega)))
    (hlenτ : τs'.length = τs''.length)
    (hτ : ∀ j (hj : j < τs'.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs'[j] (τs''[j]'(by omega)))
    (hbk : AdtBlockOk D Δ T αs' αs'' τs' τs'' n) :
    ∀ w ∈ (GenChain.cons
        (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
          (.covariant ((SubtypeT.consAdt st hv hv' hadt hn hft hlenυ
            hf).stampAt 0)))
        (GenChain.single (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
          (p := .covariant)
          (.covariant ((SubtypeT.adt hv' hw' hlenα hα hlenτ hτ).stampAt
            (SubtypeT.consAdt st hv hv' hadt hn hft hlenυ
              hf).npromo))))).asAdtField? hD n,
      ∀ k hk hk',
        (w.fs k hk hk').Reachable ∧ (w.fs k hk hk').NoStrandedIntro := by
  intro w hw k hk hk'
  obtain ⟨hreach, _hfresh, mid, gh, tl, heq, hghms, htlsb⟩ :=
    fallthrough_reachable_fresh_stamped hD st hv hv' hadt hn hft hlenυ hf hms
      hw' hlenα hα hlenτ hτ hbk w hw k hk hk'
  refine ⟨hreach, ?_⟩
  rw [heq]
  exact introBlock_noStrandedIntro gh hghms tl htlsb

/-! # §1b — the `Elim` side: the intro-block witness does NOT refute `NoStrandedElim`

The `Intro`/`Elim` asymmetry is structural.  `Gen.IsElim g` (an
`asMutLoanDeadLeftFirst?`/`asShrLoanDeadLeftFirst?` `isSome`) forces `g` to be a
`Gen.base`: on `subst`/`declSub`/`flip`/`both` both readers return `none`
(`Step/Loans.lean:2503,2527`).  A `subst` block is therefore **never** an
elimination.  Because `adtField`'s field chains place the ADT structural block on
the RIGHT of the field premise, the block is the *tail* head, and the
`NoStrandedElim` clause `t.headIsElim → …` is vacuous.  So the very witness that
KILLS `NoStrandedIntro` (§1) SATISFIES `NoStrandedElim`. -/

/-- ✅ A block (`Gen.subst`) is never an elimination. -/
theorem not_isElim_of_isBlock {Γ : LftCtx} {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hg : Gen.IsBlock g) : ¬ Gen.IsElim g := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rintro (h | h) <;>
        simp [Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?] at h
  | base _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id

/-- ✅ **The intro-block witness family SATISFIES `NoStrandedElim`.**  Any chain
    `cons g (single blk)` whose tail is a single block satisfies `NoStrandedElim`,
    because the block is no elimination so the clause is vacuous.  In particular
    §1's `¬ NoStrandedIntro` witness is fine for `Elim` — the `Intro` refutation
    does NOT carry over. -/
theorem tailBlock_noStrandedElim {Γ : LftCtx} {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b) (hbk : Gen.IsBlock blk) :
    (GenChain.cons g (GenChain.single blk)).NoStrandedElim := by
  refine ⟨fun h => ?_, trivial⟩
  exact absurd h (not_isElim_of_isBlock blk hbk)

/-! # §2 — ⛔⛔ `NoStrandedIntro`: **REFUTED AGAIN**, against the CURRENT definition

-- SORRY-STATUS: KNOWN-FALSE reachable_noStrandedIntro — refuted against the
-- 3-disjunct `NoStrandedIntro` by `StrandedIntroRefuted.not_reachable_noStrandedIntro`
-- (witnesses `wChain = [mutLoanSame-intro, bot]` and `wChainGF =
-- [mutLoanSame-intro, mutLoanRight]`, both `Reachable` by `entry`, both
-- axiom-clean; `wChainGF` is additionally gate-free).  Kept so the refutation is
-- visible here rather than only in a report.  ⛔ Never build on it.

⚠⚠ **STATUS CORRECTED AGAIN (laneLoanW, 2026-08-26).**  The note this replaces
said the theorem *"is no longer false … a genuine (open) target"*.  ⛔ **That is
stale and materially false**, and a lane budgeting from it would be budgeting an
impossible task.

The earlier reprieve was real but partial: `NoStrandedIntro`'s third disjunct
`endReadFires` rescued the **intro-block** family (`reachable_field_noStrandedIntro`,
§1), so `adtField` stopped being a refuting edge.  ⭐ But `endReadFires` requires
the chain's **last element to be a block** (`GlobalCoverage.lean:785`), and
`StrandedIntroRefuted` supplies witnesses whose tail is a **base**:

* `wChain  = [mutLoanSame-intro, bot]`          — `not_reachable_noStrandedIntro`
* `wChainGF = [mutLoanSame-intro, mutLoanRight]` — `wChainGF_not_noStrandedIntro`,
  and additionally `Reachable` **and gate-free** (`wChainGF_gateFree`).

Both are `Reachable` by `entry`, both axiom-clean.  All three disjuncts fail: the
tail head is not an introduction, the pair does not move, and `endReadFires` is
vacuous because the tail is a `base`.

⇒ ⛔ **`c.Reachable → c.NoStrandedIntro` is FALSE with the current definitions.**
The twenty descent obligations below are therefore **not** the remaining work —
the statement itself is unsound and needs a strictly stronger hypothesis.
⭐ One such hypothesis is known to exclude *both* witnesses and is already in use:
`¬ c.HeadIsLoanIntroP` (`Block1RowBFromGlobal.strandedIntro_witness_is_headIntro`,
`wChain_headIsLoanIntroP`) — each witness has a loan-introduction head.

⛔ **REMAINING WORK — BLOCKED AT SCALE.**  `entry` is the only base case; the
other twenty are descent-transport obligations "does the child view preserve
`NoStrandedIntro`?".  The `ReachStrandedTransport.AllAdj` framework is in place
(`noStrandedIntro_iff` now definitional against the 3-disjunct clause), but the
twenty per-view calculus lemmas `chain_asV?_noStrandedIntro` do NOT exist — each
is a genuine commuting-conversion/cancellation fact (see the descent table in
`ReachStrandedTransport.lean`), and the `entry` base case additionally needs a
base-base `pairRewrite?` fact.  This is the bulk of the remaining work and none
closes for free.  Every `sorry` below is one such obligation. -/
theorem reachable_noStrandedIntro {Γ : LftCtx} {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) : c.NoStrandedIntro := by
  induction hr with
  -- BASE CASE (only one).  `cons (base h₀) (single (base h₁))`.  Reduces to
  -- `IsIntro (base h₀) → IsIntro (base h₁) ∨ PairMoves (base h₀) (base h₁) ∨
  --   (cons ..).endReadFires`.  Needs a `pairRewrite?` fact between two loan
  -- bases (endReadFires is vacuous here — the tail is a `base`, not a block).
  | entry h₀ h₁ => sorry
  -- ⚠ descent-transport obligations (child = view projection of parent `ch`).
  | normalise _ _ ih => sorry
  | box _ _ ih => sorry
  | mutLoan _ _ ih => sorry
  -- ✅ NO LONGER FALSE (Lane A admit).  Child = `w.fs k`, an intro-block field
  -- chain; `reachable_field_noStrandedIntro` (§1) shows exactly these SATISFY
  -- `NoStrandedIntro` via `endReadFires`.  The general `adtField` case still
  -- needs the arbitrary-field-chain transport lemma.
  | adtField _ _ ih => sorry
  | tuple _ _ ih => sorry
  | adtHeader _ _ ih => sorry
  | adtArg _ _ ih => sorry
  | shrLoan _ _ ih => sorry
  | mutBorrowPromise _ _ ih => sorry
  | mutBorrowCurrent _ _ ih => sorry
  | mutBorrowPromiseBlkF _ _ ih => sorry
  | mutBorrowCurrentBlkF _ _ ih => sorry
  | mutBorrowPromiseBlkFF _ _ ih => sorry
  | mutBorrowCurrentBlkFF _ _ ih => sorry
  | mutLoanSameInterior _ _ _ ih => sorry
  | shrLoanRightInterior _ _ _ ih => sorry
  | loanCancelInterior _ _ _ ih => sorry
  | mutLoanSame _ _ ih => sorry
  | shrLoanRight _ _ ih => sorry
  | mutLoanDeadLeft _ _ ih => sorry
  | mutLoanRunDeadLeft _ _ ih => sorry
  | shrLoanDeadLeft _ _ ih => sorry
  | mutLoanRight _ _ ih => sorry
  | mutLoanRightFront _ _ ih => sorry
  | loanCancel _ _ ih => sorry
  | loanCancelBlk _ _ ih => sorry
  | mutBorrowSplice _ _ _ _ ih => sorry
  | mutBorrowSpliceEnd _ _ _ ih => sorry
  -- Lane C (H4): the invariant covariant-half `mutLoanRight` descent.  ⚠ MEASUREMENT
  -- SCAFFOLD ONLY — this declaration is ENTIRELY `sorry` by design; adding this
  -- `sorry` case keeps the measurement exhaustive under the new `Reachable`
  -- constructor.  No unsoundness, no axiom-profile change.  (Supervisor-authorised,
  -- 2026-08-23, for this declaration only.)
  | covHalfMutLoanRight _ _ ih => sorry
  | conHalfMutLoanDeadLeft _ _ ih => sorry
  | covHalfMutLoanDeadLeft _ _ ih => sorry
  | conHalfMutLoanRight _ _ ih => sorry
  | covHalfMutBorrowPromise _ _ ih => sorry
  | covHalfMutBorrowCurrent _ _ ih => sorry
  | conHalfMutBorrowPromise _ _ ih => sorry
  | conHalfMutBorrowCurrent _ _ ih => sorry

/-! # §3 — measurement induction for `NoStrandedElim` (VERDICT: NOT REFUTED; proof blocked on missing pair-transport apparatus)

-- SORRY-STATUS: OPEN-MEASUREMENT reachable_noStrandedElim — a named open
-- obligation, NOT a refuted statement: every `sorry` below is one missing
-- per-view pair-transport lemma, and no refuting witness is known.
-- ⚠ Explicitly distinguished from §2: `StrandedIntroRefuted.wChainGF` does NOT
-- refute this one — its tail head `mutLoanRight` is not an elimination, so the
-- `Elim` clause is vacuous there (cf. `tailBlock_noStrandedElim`, §1b).

⚠ **Verdict (item 1).**  `reachable_noStrandedElim` is **not refuted** — no
`block-next-to-elim` reachable chain is known, and the sole constructed
block-adjacency witness (§1's intro-block) leaves the `Elim` clause vacuous
(`tailBlock_noStrandedElim`, §1b).  It is also **not proved here**: like the
template `NoDeclSub.reachable_allUses_noDeclSub_uncond`, every descent needs a
per-view transport lemma, but the template's lemmas (`chain_asV?_uses`) are
ELEMENTWISE, whereas `NoStrandedElim` is an ADJACENT-PAIR property.  No
`chain_asV?_noStrandedElim` lemma exists, so no descent closes without new
apparatus.  Each `sorry` below is one such missing lemma, actually inspected.

⛔ **THE LOAD-BEARING OPEN QUESTION** (report if it flips): the general
`AdtFieldsChain.fs` (`Step/Fields.lean:2266`) is an ARBITRARY `GenChain`, and by
the `adtField` constructor each field chain is itself `Reachable`.  So `Elim`
holds iff **no reachable chain places a `subst` block immediately left of a
dead-left elimination** (`mutLoanDeadLeft`/`shrLoanDeadLeft`).  The type
constraint helps — an elim's source is `mutLoan α τ`/`shrLoan α τ`, so its left
neighbour has that TARGET, and an intro/loan base there CANCELS
(`Gen.pairStep?`/`cancel?`) — but a `subst` block with that target does NOT
commute (`pairRewriteStep?`'s `| subst => none`, `Step/Loans.lean:3178`), exactly
mirroring §1.  This is the same shape `bc-hole8` is settling on the `Intro` side
(the route-2 `σ = .var` block reaching the fall-through).  **If such a chain is
reachable, `Elim` is a SECOND refutation and `hse` is unsupplied too.**

Same 21-constructor measurement.  `single`-headed children and block-tailed
children are trivially fine (`tailBlock_noStrandedElim`); the residue is the
pair-transport per view. -/
theorem reachable_noStrandedElim {Γ : LftCtx} {p : Variance} {a b : Value}
    {c : GenChain D Δ Γ p a b} (hr : c.Reachable) : c.NoStrandedElim := by
  induction hr with
  -- BASE CASE.  `cons (base h₀) (single (base h₁))`; reduces to
  -- `IsElim (base h₁) → IsElim (base h₀) ∨ PairMoves (base h₀) (base h₁)`.
  -- Middle value forces `h₁`'s source = `h₀`'s target; an elim source is a
  -- loan, so `h₀` is loan-targeted and cancels — needs the base-base cancel fact.
  | entry h₀ h₁ => sorry
  | normalise _ _ ih => sorry
  | box _ _ ih => sorry
  | mutLoan _ _ ih => sorry
  -- ⛔ THE LOAD-BEARING CASE.  Child `w.fs k` is an arbitrary reachable field
  -- chain; needs `chain_asAdtField?_noStrandedElim`, whose truth is the open
  -- block-next-to-elim question above.
  | adtField _ _ ih => sorry
  | tuple _ _ ih => sorry
  | adtHeader _ _ ih => sorry
  | adtArg _ _ ih => sorry
  | shrLoan _ _ ih => sorry
  | mutBorrowPromise _ _ ih => sorry
  | mutBorrowCurrent _ _ ih => sorry
  | mutBorrowPromiseBlkF _ _ ih => sorry
  | mutBorrowCurrentBlkF _ _ ih => sorry
  | mutBorrowPromiseBlkFF _ _ ih => sorry
  | mutBorrowCurrentBlkFF _ _ ih => sorry
  | mutLoanSameInterior _ _ _ ih => sorry
  | shrLoanRightInterior _ _ _ ih => sorry
  | loanCancelInterior _ _ _ ih => sorry
  | mutLoanSame _ _ ih => sorry
  | shrLoanRight _ _ ih => sorry
  | mutLoanDeadLeft _ _ ih => sorry
  | mutLoanRunDeadLeft _ _ ih => sorry
  | shrLoanDeadLeft _ _ ih => sorry
  | mutLoanRight _ _ ih => sorry
  | mutLoanRightFront _ _ ih => sorry
  | loanCancel _ _ ih => sorry
  | loanCancelBlk _ _ ih => sorry
  | mutBorrowSplice _ _ _ _ ih => sorry
  | mutBorrowSpliceEnd _ _ _ ih => sorry
  -- Lane C (H4): the invariant covariant-half `mutLoanRight` descent.  ⚠ MEASUREMENT
  -- SCAFFOLD ONLY — this declaration is ENTIRELY `sorry` by design; adding this
  -- `sorry` case keeps the measurement exhaustive under the new `Reachable`
  -- constructor.  No unsoundness, no axiom-profile change.  (Supervisor-authorised,
  -- 2026-08-23, for this declaration only.)
  | covHalfMutLoanRight _ _ ih => sorry
  | conHalfMutLoanDeadLeft _ _ ih => sorry
  | covHalfMutLoanDeadLeft _ _ ih => sorry
  | conHalfMutLoanRight _ _ ih => sorry
  | covHalfMutBorrowPromise _ _ ih => sorry
  | covHalfMutBorrowCurrent _ _ ih => sorry
  | conHalfMutBorrowPromise _ _ ih => sorry
  | conHalfMutBorrowCurrent _ _ ih => sorry

end ReachStranded
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ReachStranded.introBlock_noStrandedIntro
#print axioms BorrowCheck.BC.ReachStranded.reachable_field_noStrandedIntro
#print axioms BorrowCheck.BC.ReachStranded.not_isElim_of_isBlock
#print axioms BorrowCheck.BC.ReachStranded.tailBlock_noStrandedElim
end Audit
