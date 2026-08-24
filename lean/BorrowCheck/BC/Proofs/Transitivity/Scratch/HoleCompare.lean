-- ⛔⛔ **`import BorrowCheck.BC.Proofs.Transitivity` REMOVED (lanePromote).**
-- That import made `Transitivity.lean` — the home of `Subtype.trans` — an
-- *upstream* module of `Scratch/Assembly.lean`, so `Transitivity.lean` could
-- never cite the coverage theorem without an import cycle.  Nothing declared in
-- `Transitivity.lean` itself was used here (it declares ten things; a
-- full-name *and* dot-notation-suffix scan finds none, and it exports no
-- instance, `simp` lemma or notation, so name search is exhaustive for it).
-- The three `Scratch/` imports below already supply everything it transitively
-- provided.  Verified: this file elaborates error-free without it.
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleWalk
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGuards

namespace BorrowCheck.BC
namespace HoleCompare

open BorrowCheck.BC.GlobalCoverage
open BorrowCheck.BC.HoleWalk

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {p : Variance} {a b m : Value}

/-! # §1 — `Reachable` does not restrict to the tail; the replacement does

**Read from source.**  `GenChain.Reachable` (`SubtypeTReachable.lean:84-246`) has
**20 constructors**: the compose entry, one per descent, and the two splice arms.
**None concludes at a `GenChain.cons` of an arbitrary reachable tail.**  So
`(cons g t).Reachable → t.Reachable` has no constructor proof.  (I claim only
that; that it is *underivable* would need a model.)

The hypotheses that **do** restrict are these. -/

theorem noRefl_tail {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : (GenChain.cons g t).NoRefl) : t.NoRefl := h.2

theorem normal_tail {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : (GenChain.cons g t).Normal) : t.Normal := h.2

theorem flipFree_tail {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : (GenChain.cons g t).FlipFree) : t.FlipFree := h.2

theorem allUses_tail {S : GenKinds} {g : Gen D Δ Γ p a m}
    {t : GenChain D Δ Γ p m b} (h : (GenChain.cons g t).AllUses S) :
    t.AllUses S := h.2

/-- ✅✅ **THE BRIDGE.**  `Reachable` *implies* the replacement, so a `viewFires`
    stated with `AllUses NDS` in place of `Reachable` is **strictly more
    general** and every existing caller discharges it unchanged.

    This is `NoDeclSub.reachable_allUses_noDeclSub_uncond`, promoted into the
    shipped import closure precisely so a downstream module could use it — this
    is that use. -/
theorem reachable_gives_allUses {c : GenChain D Δ Γ p a b} (hr : c.Reachable) :
    c.AllUses NoDeclSub.NDS :=
  NoDeclSub.reachable_allUses_noDeclSub_uncond hr

/-- ✅✅ **…and, unlike `Reachable`, it reaches the tail.**  These two lemmas are
    the whole of the fix HOLE 12 and HOLE 13 ask for. -/
theorem reachable_gives_tail_allUses {g : Gen D Δ Γ p a m}
    {t : GenChain D Δ Γ p m b} (hr : (GenChain.cons g t).Reachable) :
    t.AllUses NoDeclSub.NDS :=
  allUses_tail (reachable_gives_allUses hr)

/-- **The replacement hypothesis bundle**, as the induction consumes it. -/
structure TailOk (c : GenChain D Δ Γ p a b) : Prop where
  normal : c.Normal
  flipFree : c.FlipFree
  uses : c.AllUses NoDeclSub.NDS

/-- ✅ **The bundle restricts to the tail** — the property `Reachable` lacks. -/
theorem TailOk.tail {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : TailOk (GenChain.cons g t)) : TailOk t :=
  ⟨normal_tail h.normal, flipFree_tail h.flipFree, allUses_tail h.uses⟩

/-- ✅ **…and `Reachable` supplies it**, so the weakening is free at the call
    site. -/
theorem TailOk.of_reachable {c : GenChain D Δ Γ p a b}
    (hn : c.Normal) (hff : c.FlipFree) (hr : c.Reachable) : TailOk c :=
  ⟨hn, hff, reachable_gives_allUses hr⟩

/-! # §2 — the sub-cases of HOLE 12 / HOLE 13 that need nothing open

Stated in **shipped** vocabulary so they do not depend on `GlobalCoverage`;
`GlobalCoverage.Gen.PairMoves` and `GenChain.headMoves` are definitionally these.

⚠ These say the head is *irrelevant* in these sub-cases — which is why HOLE 12
is much less than it looks. -/

/-- The shipped-vocabulary form of `GenChain.headMoves`.
    ⭐ laneShr: widened in step with it — `pairContract?` → `pairContractBlk?`. -/
def HeadMoves (g : Gen D Δ Γ p a m) : {b : Value} → GenChain D Δ Γ p m b → Prop
  | _, .single h =>
      (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true
  | _, .cons h _ =>
      (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true

/-- ✅ **A moving head pair puts the whole chain in `asLoanCancel?`.**  The
    shipped-vocabulary restatement of `GlobalCoverage.loanCancel_of_headMoves`
    (HOLE 9, closed), available here without that import. -/
theorem loanCancel_of_headMoves (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hm : HeadMoves g t) :
    (GenChain.cons g t).asLoanCancelBlk?.isSome = true := by
  cases t with
  | single h =>
      cases hps : g.pairStep? h with
      | some r => simp only [GenChain.asLoanCancelBlk?, hps, Option.isSome_some]
      | none =>
          rcases (hm : (g.pairStep? h).isSome = true ∨
              (g.pairContractBlk? h).isSome = true) with hs | hc
          · rw [hps] at hs; exact absurd hs (by simp)
          · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hc
            simp only [GenChain.asLoanCancelBlk?, hps, hr, Option.isSome_some]
  | cons h t' =>
      cases hps : g.pairStep? h with
      | some r => simp only [GenChain.asLoanCancelBlk?, hps, Option.isSome_some]
      | none =>
          rcases (hm : (g.pairStep? h).isSome = true ∨
              (g.pairContractBlk? h).isSome = true) with hs | hc
          · rw [hps] at hs; exact absurd hs (by simp)
          · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hc
            simp only [GenChain.asLoanCancelBlk?, hps, hr, Option.isSome_some]

/-- ✅ **HOLE 12 sub-case 3a — the tail already fires `asLoanCancel?`.**  A
    *segment scan* that fires on the tail fires on the whole chain, head
    irrelevant.  ⚠ The hole's own sketch routes this through
    `pairStep_isSome_of_cmpElim` (HOLE 10, open); **it does not need to.** -/
theorem loanCancel_of_tail (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (ht : t.asLoanCancel?.isSome = true) :
    (GenChain.cons g t).asLoanCancel?.isSome = true :=
  GenChain.asLoanCancel?_isSome_cons g t ht

/-! # §3 — ⚠⚠ THE STATEMENT GAP, and the generalisation that closes it

`cmp_view_agree` (HOLE 6) and `uniform_cons` (HOLE 7) are each stated **only for
the `asMutLoan?` member**, with "the other six are identical".  HOLE 12's
uniform-walk sub-case needs **all seven of each**.

**Judgement: generalise, do not write twelve statements.**  And the
generalisation is the one HOLE 6's own docstring prescribes:

> What is needed is the **head constructor** of `m`, read off each view's
> endpoint `PLift` equation … which is strictly finer than `shape` and needs no
> new machinery.

Each of the seven uniform-walk views exposes `PLift (a = C …)` **and**
`PLift (b = C …)` for its own `Value` constructor `C`.  So one tag function plus
**7 + 7 = 14 one-line projections** yields **all 49** head/tail agreements —
where writing `cmp_view_agree` seven times yields only 7.  Same number of
declarations, each far simpler, and reusable. -/

/-- The head constructor of a value, restricted to the seven uniform-walk
    families. -/
inductive HeadTag where
  | box | tuple | adt | mutLoan | shrLoan | mutBorrow | shrBorrow
  deriving DecidableEq

def headTag : Value → Option HeadTag
  | .box _ => some .box
  | .tuple _ => some .tuple
  | .adt _ _ _ => some .adt
  | .mutLoan _ _ => some .mutLoan
  | .shrLoan _ _ => some .shrLoan
  | .mutBorrow _ _ _ => some .mutBorrow
  | .shrBorrow _ _ => some .shrBorrow
  | .cons _ _ _ _ _ => some .adt
  | _ => none

/-! ## §3.1 — the seven ELEMENT projections (the head's right endpoint) -/

theorem tag_of_asMutLoanB {g : Gen D Δ Γ p a m}
    (h : g.asMutLoanB?.isSome = true) : headTag m = some .mutLoan := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.2.1.down]; rfl

theorem tag_of_asShrLoanB {g : Gen D Δ Γ p a m}
    (h : g.asShrLoanB?.isSome = true) : headTag m = some .shrLoan := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.2.1.down]; rfl

theorem tag_of_asMutBorrowB {g : Gen D Δ Γ p a m}
    (h : g.asMutBorrowB?.isSome = true) : headTag m = some .mutBorrow := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.2.2.2.1.down]; rfl

theorem tag_of_asShrBorrowB {g : Gen D Δ Γ p a m}
    (h : g.asShrBorrowB?.isSome = true) : headTag m = some .shrBorrow := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.2.1.down]; rfl

theorem tag_of_asBoxB {g : Gen D Δ Γ p a m} {hnr : g.isRefl? = none}
    (h : (g.asBoxB? hnr).isSome = true) : headTag m = some .box := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.1.down]; rfl

theorem tag_of_asTupleB {g : Gen D Δ Γ p a m} {hnr : g.isRefl? = none}
    (h : (g.asTupleB? hnr).isSome = true) : headTag m = some .tuple := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.1.down]; rfl

/-! ## §3.2 — the CHAIN projections (the tail's left endpoint) -/

theorem tag_of_chain_asMutLoan {t : GenChain D Δ Γ p m b}
    (h : t.asMutLoan?.isSome = true) : headTag m = some .mutLoan := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.1.down]; rfl

theorem tag_of_chain_asShrLoan {t : GenChain D Δ Γ p m b}
    (h : t.asShrLoan?.isSome = true) : headTag m = some .shrLoan := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.1.down]; rfl

/-! ## §3.3 — the seventh projection, and HOLE 6 / HOLE 7 discharged

⚠ **A correction to HOLE 7's "existing work" note.**  It cites
`GenChain.asMutLoan?_isSome_cons` (`Step/Loans.lean:3556`), but that lemma's
hypothesis is the **narrow** `g.asMutLoan?.isSome`, while `uniform_cons` asks for
the **wide** `g.asMutLoanB?.isSome`.  The two are bridged only by
`Gen.asMutLoan?_isSome_of_blk`, which needs `g.IsMutLoanRule` — a *fragment*
hypothesis not available here.  **So it is not a direct consequence; it is
proved from the view's `cons` arm instead, which is just as short.** -/

/-- ⚠⚠ **The ADT member is NOT "identical" to the other six.**  Its endpoint
    fact is `Value.HasAdtArgs` (`Step/Adt.lean:27`) —
    `v = .adt T αs τs ∨ ∃ n υs, v = .cons T n αs τs υs` — a **disjunction**, not
    an equation: the header view identifies a *constructor value* with its folded
    ADT.  So `headTag` must send **both** `.adt` and `.cons` to `HeadTag.adt`,
    and the projection needs a case split.  Found by attempting the proof; the
    "the other six are identical" note does not cover it. -/
theorem tag_of_hasAdtArgs {v : Value} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} (h : v.HasAdtArgs T αs τs) : headTag v = some .adt := by
  rcases h with h | ⟨n, υs, h⟩ <;> rw [h] <;> rfl

theorem tag_of_asAdtHeader {g : Gen D Δ Γ p a m}
    (h : g.asAdtHeader?.isSome = true) : headTag m = some .adt := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  exact tag_of_hasAdtArgs w.hb

/-! ⚠ **Four members written here (`cmp_view_agree'`, `cmp_view_agree_shrLoan`,
`uniform_cons'`, `uniform_cons_shrLoan`) were DELETED as duplicates of
`HoleWalk`'s family, which covers all seven — and they also collided with
`open HoleWalk`.**  See §3.5 for the substrate comparison. -/

/-! # §4 — ⚠⚠⚠ STATEMENT BUG #11: `ViewFires`' 4th disjunct has NO DISCHARGER

Found by attempting HOLE 12's case analysis, not by reading.

`GenChain.ViewFires` (`GlobalCoverage.lean:255`) has **14** disjuncts, its
**fourth** being `(c.asAdtField? hD ctor).isSome = true`.

`Gen.HasElemView` (`:128`) also has 14 disjuncts — **and `asAdtField?` is not
among them.**  The four classes of `elem_quadrichotomy` are a *re-association* of
exactly those 14 (its proof is `tauto` after `unfold`), so **no head class can
ever supply `g.asAdtField?`.**

⚠ And `GenChain.asAdtField?`'s `cons` arm (`Step/Fields.lean:2316`) is a
**uniform walk** — `match g.asAdtField? …, c.asAdtField? … with | some w, some v
=> … | _, _ => none` — so extending it across a `cons` **requires** the head to
fire it.

**Therefore HOLE 12 cannot be closed as stated**: when the induction hypothesis
returns disjunct 4, the head class carries no information that can extend it, and
no other disjunct is available either.

**This is the same defect class as the `lastIsGated` bug** — a `ViewFires`
disjunct with no discharger anywhere.

**Two fixes, and the second is free:**
1. add `(g.asAdtField? hD ctor).isSome = true` to `Gen.HasElemView` and to
   `Gen.IsCmp`, then supply `cmp_view_agree_adtField` and
   `uniform_cons_adtField` (the latter is immediate from the `cons` arm); **or**
2. ⚠ **drop the 4th disjunct from the conclusion.**  `HoleWalk`'s
   `viewFires_single_corrected` never *selects* it — its own hypothesis is
   `HasElemView`'s 14, none of which is `asAdtField?` — so the base case already
   proves the stronger 13-disjunct conclusion, and every `cons` case below does
   too.  **The 14-disjunct conclusion is weaker than what is provable, and the
   extra disjunct is precisely the unprovable one.**

The converse below is the machine-checked half: the four classes say *exactly*
`HasElemView`, hence nothing about `asAdtField?`. -/

/-- ✅ **`elem_quadrichotomy`'s converse.**  The four classes are equivalent to
    `Gen.HasElemView`, so the head class is **silent** about `asAdtField?`. -/
theorem quadrichotomy_converse (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (h : Gen.IsCmp g hnr ∨ Gen.IsIntro g ∨ Gen.IsElim g ∨ Gen.IsGated g) :
    Gen.HasElemView g hnr := by
  unfold Gen.HasElemView
  -- ⚠⚠ **Do not unfold all four classes at once.**  `tauto` then searches a
  -- 4 × 15 space and blows past 1 000 000 heartbeats at `whnf` — the failure
  -- this file's own §5.0 note describes.  Splitting first leaves `tauto` one
  -- small hypothesis per branch (7-, 2-, 2- and 4-way), which is cheap.
  -- ⚠ It also degrades gracefully: ADDING a disjunct to any class leaves this
  -- valid; only REPLACING one breaks it.
  rcases h with h | h | h | h
  · unfold Gen.IsCmp at h; tauto
  · unfold Gen.IsIntro at h; tauto
  · unfold Gen.IsElim at h; tauto
  · -- ⚠⚠ `tauto` times out at `isDefEq` on THIS branch alone: `IsGated`'s four
    -- disjuncts are `HasElemView`'s **last four** (12-15), so `tauto` must drive
    -- `isDefEq` against a right-nested `Or` fifteen deep, on large terms.  The
    -- other three classes land on early disjuncts and close cheaply.
    -- ✅ Replaced by a **linear** walk: at most fifteen cheap `exact` attempts,
    -- no combinatorial search.
    -- ✅ ⚠ And deliberately **position-independent** — it tries to land at every
    -- depth rather than counting to a fixed one, so it survives disjuncts being
    -- ADDED or REORDERED, and only a REPLACEMENT breaks it.  That keeps this
    -- branch as robust as the other three; the file's one genuinely positional
    -- statement remains the `Iff.rfl` tripwire at `hasElemView_iff`.
    unfold Gen.IsGated at h
    rcases h with h | h | h | h <;>
      repeat (first | exact h | exact Or.inl h | apply Or.inr)

/-- ✅ **…and `HasElemView` never mentions `asAdtField?`.**  Stated as the
    implication it is: `HasElemView` is *equivalent* to the **fifteen**-fold
    disjunction that omits it, so no amount of head information yields
    disjunct 4.

    ⚠⚠ **MAINTENANCE: this statement genuinely needs the FULL list and cannot be
    made arity-robust.**  It is an `Iff.rfl` against `Gen.HasElemView`'s literal
    body, so **every widening of `HasElemView` must add its new disjunct here,
    in the same order.**  ⚠ The fifteenth (`asMutLoanRightFirst?`) was added for
    the contravariant front reader; a sixteenth will break this line and that is
    intended — it is the file's tripwire for an unmirrored widening. -/
theorem hasElemView_iff (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) :
    Gen.HasElemView g hnr ↔
      ((g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
        g.asAdtHeader?.isSome = true ∨
        g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
        g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true ∨
        g.asMutLoanSameLast?.isSome = true ∨
        g.asShrLoanRightLast?.isSome = true ∨
        g.asMutLoanDeadLeftFirst?.isSome = true ∨
        g.asShrLoanDeadLeftFirst?.isSome = true ∨
        g.asMutLoanRightLast?.isSome = true ∨ g.asForgetGate?.isSome = true ∨
        g.asForgetGateFirst?.isSome = true ∨
        g.asMutLoanRightFirst?.isSome = true) := Iff.rfl

/-! # §5 — HOLE 12 / HOLE 13, assembled; and the audit that priced them

`ViewFires` has **15** disjuncts (14 views + `headIsGated ∨ lastIsGated`).  The
`cons` step must discharge every one from the induction hypothesis on `t`.
Twelve do.  **Three do not, and each is a distinct defect.** -/

/-! ## §5.0 — position helpers, so the assembly is collision-localised

⚠⚠ `tauto` over `ViewFires`' fifteen dependent disjuncts blows past 1 000 000
heartbeats **when run in `hole12`'s full context** (a 15-way `rcases` with the
head class unfolded).  In a helper the context is one hypothesis, so `tauto` is
cheap — each of these elaborates in milliseconds.

**So the helpers are `presence-not-position`** (`unfold …; tauto`), and
`hole12`/`hole13` never mention the disjunction's shape at all: they are immune
to the polarity-aware marker now being added to `ViewFires`. -/

section VF
variable {c : GenChain D Δ Γ p a b} {hnr : c.NoRefl} {hD : D.WellFormed}
variable {ctor : Nat}

theorem vf_box (h : (c.asBox? hnr).isSome = true) : c.ViewFires hnr hD ctor := by
  unfold GenChain.ViewFires; tauto
theorem vf_tuple (h : (c.asTuple? hnr).isSome = true) :
    c.ViewFires hnr hD ctor := by unfold GenChain.ViewFires; tauto
theorem vf_adtHeader (h : c.asAdtHeader?.isSome = true) :
    c.ViewFires hnr hD ctor := by unfold GenChain.ViewFires; tauto
theorem vf_mutLoan (h : c.asMutLoan?.isSome = true) :
    c.ViewFires hnr hD ctor := by unfold GenChain.ViewFires; tauto
theorem vf_shrLoan (h : c.asShrLoan?.isSome = true) :
    c.ViewFires hnr hD ctor := by unfold GenChain.ViewFires; tauto
theorem vf_mutBorrow (h : c.asMutBorrow?.isSome = true) :
    c.ViewFires hnr hD ctor := by unfold GenChain.ViewFires; tauto
theorem vf_shrBorrow (h : c.asShrBorrow?.isSome = true) :
    c.ViewFires hnr hD ctor := by unfold GenChain.ViewFires; tauto
theorem vf_mutLoanRight (h : c.asMutLoanRight?.isSome = true) :
    c.ViewFires hnr hD ctor := by unfold GenChain.ViewFires; tauto
theorem vf_loanCancel (h : c.asLoanCancel?.isSome = true) :
    c.ViewFires hnr hD ctor := by
  have h' : c.asLoanCancelBlk?.isSome = true :=
    GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? c h
  unfold GenChain.ViewFires; tauto
theorem vf_loanCancelBlk (h : c.asLoanCancelBlk?.isSome = true) :
    c.ViewFires hnr hD ctor := by unfold GenChain.ViewFires; tauto
theorem vf_gatedEnd (h : c.gatedAtClaimedEnd) :
    c.ViewFires hnr hD ctor := by unfold GenChain.ViewFires; tauto
end VF

/-! ## §5.1 — the propagation facts that DO hold -/

/-- ✅ `lastIsGated` propagates across `cons` — by `rfl`, since its `cons` arm
    recurses into the tail. -/
theorem lastIsGated_cons (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (h : t.lastIsGated) : (GenChain.cons g t).lastIsGated := h

/-- ⚠⚠ **…and `headIsGated` does NOT.**  `(cons g t).headIsGated` is
    definitionally `Gen.IsGated g` — a fact about the **head**, which
    `t.headIsGated` says nothing about.  Stated as the implication it is. -/
theorem headIsGated_cons_iff (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b) :
    (GenChain.cons g t).headIsGated ↔ Gen.IsGated g := Iff.rfl

/-! ### ⚠⚠ The polarity-aware marker: BUG #12 refined, not removed

`GenChain.gatedAtClaimedEnd` (`GlobalCoverage.lean:450`) is
`contravariant ↦ headIsGated`, otherwise `lastIsGated`.  So the head/last
asymmetry I reported as **BUG #12** has not gone away — **it has become
polarity-indexed**:

* at `covariant` and `invariant` the marker reads the **last** element, and
  `lastIsGated`'s `cons` arm recurses into the tail, so the marker **propagates
  across `cons`**;
* at `contravariant` it reads the **first**, and `(cons g t)`'s first element is
  `g`, so the tail's marker says **nothing** about the chain's.

⚠ **Conservation of difficulty**: the marker made the asymmetry explicit and
confined it to one polarity — it did not discharge it.  `hole12` below therefore
carries its gate residual **only at `contravariant`**, which is strictly narrower
than before. -/

/-- ✅ **The marker propagates across `cons` — at `covariant` ONLY.**

    ⛔⛔ **D21 RESTRICTION.**  This theorem previously read `hp : p ≠
    .contravariant` and closed `| invariant => exact h`.  That was **producing
    the marker from the TAIL ALONE**, and it only type-checked because
    `gatedAtClaimedEnd`'s invariant arm was `lastIsGated`.  Since the arm
    `composeForgetGateInv` (`SubtypeTCompose.lean:1728`) demands **both** ends,
    the marker's invariant arm is now `headIsGated ∧ lastIsGated`, and the tail
    supplies neither conjunct at the `cons` position: `(cons g t).headIsGated`
    is `Gen.IsGated g`, a fact about the **head**.

    ✅ **The repair is a RESTRICTION, not a patch** — see
    `gatedAtClaimedEnd_cons_inv` for the invariant form, which takes the missing
    head fact as an explicit hypothesis. -/
theorem gatedAtClaimedEnd_cons (hp : p = .covariant)
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (h : t.gatedAtClaimedEnd) : (GenChain.cons g t).gatedAtClaimedEnd := by
  subst hp; exact h

/-- ⚠⚠ **The invariant form: the head fact is an EXTRA HYPOTHESIS, and that is
    the point.**  At `invariant` the marker is `headIsGated ∧ lastIsGated`;
    `(cons g t).headIsGated` is `Gen.IsGated g` and `(cons g t).lastIsGated`
    recurses into `t`, so exactly `h.2` transports and `hg` must be supplied.

    ⛔ An invariant `cons` chain gated at only ONE end is precisely what
    `composeForgetGateInv` cannot serve — so there is no hypothesis-free
    version of this and there must not be one. -/
theorem gatedAtClaimedEnd_cons_inv
    (g : Gen D Δ Γ .invariant a m) (t : GenChain D Δ Γ .invariant m b)
    (hg : Gen.IsGated g) (h : t.gatedAtClaimedEnd) :
    (GenChain.cons g t).gatedAtClaimedEnd := ⟨hg, h.2⟩

/-- ⚠⚠ **…and at `contravariant` it provably does not**: the chain's marker is a
    fact about the **head** `g` alone, so no hypothesis about `t` can supply it. -/
theorem gatedAtClaimedEnd_contra_cons_of_headGated (g : Gen D Δ Γ .contravariant a m)
    (t : GenChain D Δ Γ .contravariant m b) (hg : Gen.IsGated g) :
    (GenChain.cons g t).gatedAtClaimedEnd := Or.inl hg

/-- ✅ **First-read inversion**: `GenChain.asMutLoanDeadLeft?` reads only the
    chain's *first* element (`Step/Loans.lean:2445, 2451`), so firing it makes
    that element an elimination. -/
theorem headIsElim_of_asMutLoanDeadLeft :
    {m b : Value} → (t : GenChain D Δ Γ p m b) →
    t.asMutLoanDeadLeft?.isSome = true → t.headIsElim
  | _, _, .single g, h => by
      refine Or.inl ?_
      cases hg : g.asMutLoanDeadLeftFirst? with
      | none => rw [GenChain.asMutLoanDeadLeft?, hg] at h; exact absurd h (by simp)
      | some _ => rfl
  | _, _, .cons g _, h => by
      refine Or.inl ?_
      cases hg : g.asMutLoanDeadLeftFirst? with
      | none => rw [GenChain.asMutLoanDeadLeft?, hg] at h; exact absurd h (by simp)
      | some _ => rfl

/-- ✅ …and the shared mirror. -/
theorem headIsElim_of_asShrLoanDeadLeft :
    {m b : Value} → (t : GenChain D Δ Γ p m b) →
    t.asShrLoanDeadLeft?.isSome = true → t.headIsElim
  | _, _, .single g, h => by
      refine Or.inr ?_
      cases hg : g.asShrLoanDeadLeftFirst? with
      | none => rw [GenChain.asShrLoanDeadLeft?, hg] at h; exact absurd h (by simp)
      | some _ => rfl
  | _, _, .cons g _, h => by
      refine Or.inr ?_
      cases hg : g.asShrLoanDeadLeftFirst? with
      | none => rw [GenChain.asShrLoanDeadLeft?, hg] at h; exact absurd h (by simp)
      | some _ => rfl

/-! ## §5.2 — HOLE 12, assembled

Twelve of the fifteen disjuncts are discharged outright.  The three residual
hypotheses are **exactly** the three defects §5.3 names — none of them is
"assembly". -/

theorem hole12 (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hc : Gen.IsCmp g hnr.1)
    (hIH : t.ViewFires hnr.2 hD ctor)
    -- ⚠ defect 1: `ViewFires`' 4th disjunct has no discharger (§5.3.1)
    (Hfield : (t.asAdtField? hD ctor).isSome = true →
      (GenChain.cons g t).ViewFires hnr hD ctor)
    -- ⚠ defect 2, NARROWED by the polarity-aware marker: the gate residual
    -- survives at `contravariant` (marker reads the head) and, since D21, at
    -- `invariant` (marker reads BOTH ends, so the tail alone cannot supply it).
    (Hgated : p ≠ .covariant → t.gatedAtClaimedEnd →
      (GenChain.cons g t).ViewFires hnr hD ctor)
    -- ⚠ defect 3: the only `pairStep` producer is covariant-only (§5.3.3)
    (Hpair : t.headIsElim → GenChain.headMoves g t) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  unfold Gen.IsCmp at hc
  unfold GenChain.ViewFires at hIH
  rcases hIH with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have := uniform_cons_box g t hnr (cmp_view_agree_box g t hnr.1 hnr.2 hc h) h
    exact vf_box this
  · have := uniform_cons_tuple g t hnr (cmp_view_agree_tuple g t hnr.1 hnr.2 hc h) h
    exact vf_tuple this
  · have := uniform_cons_adtHeader g t (cmp_view_agree_adtHeader g t hnr.1 hc h) h
    exact vf_adtHeader this
  · exact Hfield h
  · have := uniform_cons_mutLoan g t (cmp_view_agree_mutLoan g t hnr.1 hc h) h
    exact vf_mutLoan this
  · have := uniform_cons_shrLoan g t (cmp_view_agree_shrLoan g t hnr.1 hc h) h
    exact vf_shrLoan this
  · have := uniform_cons_mutBorrow g t (cmp_view_agree_mutBorrow g t hnr.1 hc h) h
    exact vf_mutBorrow this
  · have := uniform_cons_shrBorrow g t (cmp_view_agree_shrBorrow g t hnr.1 hc h) h
    exact vf_shrBorrow this
  · exact endRead_cons g t hD ctor hnr (Or.inl h)
  · exact endRead_cons g t hD ctor hnr (Or.inr h)
  · have := loanCancel_of_headMoves g t (Hpair (headIsElim_of_asMutLoanDeadLeft t h))
    exact vf_loanCancelBlk this
  · have := loanCancel_of_headMoves g t (Hpair (headIsElim_of_asShrLoanDeadLeft t h))
    exact vf_loanCancelBlk this
  · have := GenChain.asMutLoanRight?_isSome_cons g t h
    exact vf_mutLoanRight this
  · have := GenChain.asLoanCancelBlk?_isSome_cons g t h
    exact vf_loanCancelBlk this
  · -- the fifteenth disjunct: the polarity-aware gate marker
    by_cases hp : p = .covariant
    · exact vf_gatedEnd (gatedAtClaimedEnd_cons hp g t h)
    · exact Hgated hp h

/-! ## §5.3 — HOLE 13, assembled -/

theorem hole13 (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hi : Gen.IsIntro g)
    (hsi : Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t)
    -- the tail's own answer, restricted to the end-read shape an intro walks past
    (hIntro : t.headIsIntro →
      t.asMutLoanSame?.isSome = true ∨ t.asShrLoanRight?.isSome = true) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  rcases hsi hi with hh | hm
  · exact endRead_cons g t hD ctor hnr (hIntro hh)
  · exact vf_loanCancelBlk (loanCancel_of_headMoves g t hm)

section Audit
#print axioms BorrowCheck.BC.HoleCompare.noRefl_tail
#print axioms BorrowCheck.BC.HoleCompare.normal_tail
#print axioms BorrowCheck.BC.HoleCompare.flipFree_tail
#print axioms BorrowCheck.BC.HoleCompare.allUses_tail
#print axioms BorrowCheck.BC.HoleCompare.reachable_gives_allUses
#print axioms BorrowCheck.BC.HoleCompare.reachable_gives_tail_allUses
#print axioms BorrowCheck.BC.HoleCompare.TailOk.tail
#print axioms BorrowCheck.BC.HoleCompare.TailOk.of_reachable
#print axioms BorrowCheck.BC.HoleCompare.loanCancel_of_headMoves
#print axioms BorrowCheck.BC.HoleCompare.loanCancel_of_tail
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asMutLoanB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asShrLoanB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asMutBorrowB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asShrBorrowB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asBoxB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asTupleB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_chain_asMutLoan
#print axioms BorrowCheck.BC.HoleCompare.tag_of_chain_asShrLoan
#print axioms BorrowCheck.BC.HoleCompare.tag_of_hasAdtArgs
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asAdtHeader
end Audit

end HoleCompare
end BorrowCheck.BC
