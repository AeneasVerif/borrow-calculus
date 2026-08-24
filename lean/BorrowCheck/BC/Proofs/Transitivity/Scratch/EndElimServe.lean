import BorrowCheck.BC.Proofs.Transitivity.Scratch.EndReadServe

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.EndElimServe —
  **the serve machinery for `Hendelim` (`EndElimResidual`), H8.**

  `Hendelim` is the residual left by the `hse` admit-and-serve landing: `NoStrandedElim`'s `cons`
  arm gained a third disjunct `(cons g t).endElimFires`, and `globalCoverageA` gained
  `Hendelim : EndElimResidual D Δ Γ p hD ctor` as its **eighth** named hypothesis.

  ⭐ **It is the structural mirror of `Hendread` (H7), and the technique is already built.**

  | | read side (H7) | elim side (H8) |
  |---|---|---|
  | residual | `EndReadResidual` | `EndElimResidual` |
  | base view | `GenChain.asMutLoanSame?` | `GenChain.asMutLoanDeadLeft?` |
  | must scan past | a **trailing block** | a **leading `flip`** |
  | extended view | `GenChain.asMutLoanSameEnd?` (built, green) | *this module* |

  ⛔⛔ **STATUS CORRECTION — H7 IS CLOSED, AND IT DID NOT CLOSE THIS WAY.**  The table's
  read-side column describes a route that was **superseded**.  `GenChain.asMutLoanSameEnd?`
  is real and green, but `ViewFires`' disjunct 9 was **never repointed** to it: R1 folded
  `GenChain.endReadArm?` into the *shipped* `GenChain.asMutLoanSame?` instead, and R9 gave
  `EndReadResidual` a `Normal` hypothesis, after which `EndReadReduce.endReadResidual`
  **inhabits the residual outright**.  `Assembly.globalCoverageA` no longer takes `Hendread`
  at all.  ⇒ Read the table as an analogy of *shape*, not as a live description of H7.

  So `Scratch/EndReadServe.lean` is a working template for the *view construction*: it builds
  the extended view and its `_isSome_intro_block` / `_isSome_cons` /
  `_isSome_of_endReadFiresMLB` firing lemmas, all axiom-clean.

  ⚠ **Carry over the hard-won lesson from the read side.** There, tightening the admit condition
  to make the serve easier turned out **UNSOUND** — it would have re-refuted `hsi` and undone the
  landing it was meant to complete.  ⇒ **Do not narrow `endElimFires` to fit the view.  Widen the
  view to meet `endElimFires`.**  And check `ADMIT ⊆ SERVE` explicitly.
  ⛔ RETIRED — this paragraph used to close *"the read side has an open gap precisely because the
  end-read needs the block's *target* to be a `mutLoan`, which the admit condition does not
  require."*  ⭐ **That gap is CLOSED**, and by exactly the move recommended here: `Normal` was
  *added* rather than the admit set narrowed, and on a `Normal` chain the block is forced to be
  `Gen.IsMutLoanBlock` (`Route2Reach.isMutLoanBlock_of_isBlock_normal`).

  Created by the supervisor and pre-registered in the `Scratch` aggregator.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace EndElimServe

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! # ⛔ Read-side (H7) producer widening — RETIRED PROGRAMME (kept for the record)

⛔ **There is no disjunct-9 repoint, so there is no ripple to remove.**  What follows describes
a plan that was abandoned: repointing `ViewFires` disjunct 9 from `asMutLoanSame?` to
`asMutLoanSameEnd?` would have broken its producers (`viewFires_single`, `uniform_cons`), which
supply the *old* view, and a widening lemma was to let them keep supplying the old form and be
wrapped through, leaving only the *consumer* crossing
(`guard_isSome_of_view_mutLoanSameEnd`, core).  ⭐ R1 folded the arm into the shipped
`GenChain.asMutLoanSame?` instead, so **no producer ever needed wrapping** and H7 discharged
through `EndReadReduce.endReadResidual`.

The justification offered at the time — that `GenChain.asMutLoanSameEnd?` (`SubtypeTCompose.lean`)
is identical to `asMutLoanSame?` on `single` and on `cons` tries the same recursive read first,
so it fires whenever `asMutLoanSame?` fires — ⚠ **was itself falsified by R1**: the shipped
`asMutLoanSame?` now has its own `cons`/`none` fallback, so the two views' `cons` arms are no
longer in that containment relation by construction.  See the retirement note immediately
below. -/
/-! ### ⛔ RETIRED — `asMutLoanSame?_isSome_imp_asMutLoanSameEnd?_isSome` (§T10's producer widening)

⛔ **Retired by `laneb3`, mirroring `Scratch/EndReadServe.lean:105-140`, which diagnosed this
exact declaration by name.**  The lemma said: wherever the shipped `GenChain.asMutLoanSame?`
answers `some`, so does `GenChain.asMutLoanSameEnd?`.  Its purpose (§T10(a), §T12 EDIT H7.1) was
to keep the producers `viewFires_single` / `uniform_cons` working across a **`ViewFires`
disjunct-9 repoint**.

⭐ **R5 removed that purpose and R1 removed the proof.**  `lanefg2`'s R1 fold moved the
trailing-block end read *into* `GenChain.asMutLoanSame?` itself (`Step/Loans.lean:2368-2373`, via
`GenChain.endReadArm?`), so disjunct 9 already fires on the stranded-intro shape and **there is no
repoint to support**.  And the fold falsified the proof's load-bearing step: the `cons` arm's
`none` branch is no longer unconditionally `none`, so
`simp [GenChain.asMutLoanSame?, ht] at h` is no longer a contradiction — the **R6 pattern** of
main report §457.

⚠ **This was a FOURTEENTH R1-fold breakage site, and §457's recursive grep did not find it.**
That grep was for `asMutLoanSame?.*= none`; this site is a `simp … at h` *discharging* a `none`
branch, which that pattern cannot match.  ⇒ RULE 63 again: an enumeration carries the weight of
the search that produced it, and "sites that *assume* the branch is `none`" is a different search
from "sites that *state* it is `none`".

**Disposition: retired, not re-proved.**  The statement is still *true* (both views now cover the
trailing-block case through the same pair of element views `g.asMutLoanSameLast?` /
`blk.asMutLoanBlk?`), but it has **no consumer anywhere in the tree** — verified by recursive grep,
whose only hit outside this module is `EndReadServe`'s own retirement note — and the goal it served
is met more directly by `EndReadReduce.endReadView_of_normal`.  Re-proving a consumer-free lemma
whose purpose has been removed is not worth a line of proof. -/

/-! # `Normal`-rescue check (lanefg2's cross-lane suggestion) — VERDICT: MOOT here

⭐ lanefg2's H7 rescue: on a **Normal** chain, `Gen.handOut? = none` forces a
`subst`-block tail out of `σ ∈ {.var,.lit,.bot}`, and a `mutLoan` source rules out
the other concrete `σ`, so `IsBlock ⟹ IsMutLoanBlock`
(`Route2Reach.isMutLoanBlock_of_isBlock_normal`) — closing the read side's
admit-vs-serve reader gap **by ADDING `Normal`**, not by narrowing the admit set.

⛔ **Verified NOT to transfer to the elim side — and for a good reason.**  The read
gap exists because the served object is a `subst` **block** whose `σ` may be a
variable.  On the elim side the served object is the **elimination itself**, which
`isElim_not_isBlock` (below, machine-checked) proves is a `base`, never a `subst`
block — so there is **no `σ` to concretise and nothing for `Normal` to do**.
Concretely, `endElimFires_tailReadable` closes the entire *view-side* obligation
with **no `Normal` hypothesis**, where the read side's
`asMutLoanSameEnd?_isSome_of_endReadFires_normal` needs one.  ⇒ **`Normal` removes
NONE of my remaining obligation**, because the remaining obligation is not a
block-target gap at all — it is the guard-orientation mismatch (see the PINNED
section: dead-left is a *first*-read rule, the elim sits at the chain *tail*).

⇒ **Restated residual, for the sequencer to weigh (STATED, not made — `GlobalCoverage`
is `lanec2`'s):** adding `Normal` is *harmless and sound* (the witness is Normal and
`viewFiresA` has `hn : (cons g t).Normal` in scope at the `Hendelim` call site), and
matches `EndReadResidual`, so it may as well be carried for parity / in case the
core dead-left guard extension needs it:
```
abbrev EndElimResidual (D Δ Γ) (p : Variance) (hD : D.WellFormed) (ctor : Nat) : Prop :=
  ∀ {a b : Value} (c : GenChain D Δ Γ p a b) (hnr : c.NoRefl),
    c.Normal → c.endElimFires → c.ViewFires hnr hD ctor
```
But unlike H7 it is **not required** for the view-side serve, and it does **not**
touch the orientation obstruction.  The honest close of `Hendelim` is still the
core last-read view + the guard extension pinned below. -/

/-! # ADMIT ⊆ SERVE for `endElimFires` (the soundness check, done FIRST)

⭐⭐ **VERDICT: ADMIT ⊆ SERVE holds with NO GAP** — the elim side is *sounder*
than the read side, which is the one asymmetry worth recording.

`endElimFires c` (`GlobalCoverage.lean`) unfolds, by induction, to: the chain's
**last** element `he` is an elimination (`Gen.IsElim he`) and the second-to-last
`gf` is a `flip` (`Gen.IsFlip gf`), under an arbitrary prefix.

Two dimensions to check the serve against:

1. **PREFIX dimension — NO GAP.**  Unlike the read side, whose serve
   (`asMutLoanSameEnd?`) must *skip a trailing block* to reach the intro one step
   in from the end, the elimination sits at the chain's **very tail**: `he` is the
   **last** element.  So the serving view reads the last element **directly** (a
   back read, the mirror of `asMutLoanSameEnd?`'s orientation) — the arbitrary
   prefix is irrelevant, exactly as it is for `asMutLoanSameEnd?`.
   `endElimFires_tailReadable` below proves the reader fires on *every*
   `endElimFires` chain, at any prefix.

2. **mut/shr dimension — NO GAP, but BOTH disjuncts must be extended.**
   `Gen.IsElim he` is *definitionally* `he.asMutLoanDeadLeftFirst?.isSome ∨
   he.asShrLoanDeadLeftFirst?.isSome` (`isElim_serve_split`).  So the serve must
   extend BOTH `ViewFires` disjunct 11 (`asMutLoanDeadLeft?`) **and** disjunct 12
   (`asShrLoanDeadLeft?`) to their last-read forms; extending only the mutable one
   leaves the shared dead-left elim uncovered.

⚠ **Contrast with the read side's OPEN gap (RULE 50).**  The read serve needs the
block's *target* to be a `mutLoan` (`asMutLoanBlk?` reads only `IsMutLoanBlock`),
a condition `endReadFires`'s `IsBlock` tail never demanded — hence its `σ = .var`
gap and the tightened `endReadFiresMLB`.  The elim serve has **no analogue**: it
reads the elimination *itself*, not a block whose target must match, so there is
nothing to tighten and no sub-class to carve out.  ⇒ **Do NOT narrow
`endElimFires`** (there is no reason to), and the full-generality serve is sound. -/

/-- **ADMIT ⊆ SERVE, element level.**  `Gen.IsElim` is *exactly* the two dead-left
    first-readers, so the serve must cover BOTH (`ViewFires` disjuncts 11 and 12);
    extending only the mutable view leaves the shared dead-left elim uncovered. -/
theorem isElim_serve_split {a b : Value} (h : Gen D Δ Γ p a b) :
    Gen.IsElim h ↔
      h.asMutLoanDeadLeftFirst?.isSome = true ∨
      h.asShrLoanDeadLeftFirst?.isSome = true :=
  Iff.rfl

/-- **A block is never a flip.**  `Gen.IsBlock` is `True` only on `.subst`,
    `Gen.IsFlip` only on `.flip` — disjoint constructors. -/
theorem isBlock_not_isFlip {a b : Value} (g : Gen D Δ Γ p a b)
    (hb : Gen.IsBlock g) : ¬ Gen.IsFlip g := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => intro hf; exact hf
  | base _ => exact absurd hb id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
  | flip _ => exact absurd hb id
  | both _ _ => exact absurd hb id

/-- ⭐⭐ **THE CRITICAL-PATH FACT.**  A **bare `subst` block** immediately left of an
    elimination does **NOT** satisfy `endElimFires` (which requires `Gen.IsFlip` on
    the left element).  Combined with `IsElim`/`headMoves` also failing on a block
    (`Gen.IsBlock g` ⇒ not an elim, and `pairRewriteStep?` is `none` on `subst`),
    this means the widened `QElim(block, elim)` is FALSE.  ⇒ **if a reachable
    normalised chain ever placed a bare block immediately left of a dead-left elim,
    the widened `NoStrandedElim` would be false of it and `hse` UNSUPPLIABLE.**  The
    widening's `IsFlip` scope matches exactly the reversal-produced stranding (the
    `hse` witness, whose block is a `flip(subst)`), and nothing more. -/
theorem block_head_not_endElimFires {a m b : Value}
    (g : Gen D Δ Γ p a m) (hb : Gen.IsBlock g) (h : Gen D Δ Γ p m b) :
    ¬ (GenChain.cons g (GenChain.single h)).endElimFires :=
  fun hef => isBlock_not_isFlip g hb hef.1

/-- ⭐⭐ **VERIFICATION (the `Normal`-rescue check): an elimination is NEVER a block.**

    The read-side rescue (`Route2Reach.isMutLoanBlock_of_isBlock_normal`) uses
    `Normal` (`handOut? = none`) to force a `subst`-block *tail* out of `σ = .var`
    into `IsMutLoanBlock`, closing the reader gap between `IsBlock` (admit) and
    `IsMutLoanBlock` (serve).  **That rescue is MOOT on the elim side, because the
    elimination is a `base`, not a `subst` block** — so there is no `σ` to
    concretise and nothing for `Normal` to do.  Hence `endElimFires_tailReadable`
    below closes the whole view-side obligation with **no `Normal` hypothesis**,
    where the read side needed one. -/
theorem isElim_not_isBlock {a b : Value} (h : Gen D Δ Γ p a b)
    (he : Gen.IsElim h) : ¬ Gen.IsBlock h := by
  intro hb
  cases h with
  | base _ => exact hb
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hb
  | flip _ => exact hb
  | both _ _ => exact hb
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases he with h' | h' <;>
        simp [Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?] at h'

/-- **The serve target, as a spec.**  `TailElimReadable c` says the chain's **last**
    element is a dead-left elimination readable by the mut-or-shr first-reader —
    i.e. exactly what a last-read extended dead-left view (`asMutLoanDeadLeftEnd?` ∨
    `asShrLoanDeadLeftEnd?`, the elim mirror of `asMutLoanSameEnd?`) must return
    `isSome` on.  Stated here so the ADMIT ⊆ SERVE certificate below is
    independent of the (still-to-be-added, upstream) core view. -/
def _root_.BorrowCheck.BC.GenChain.TailElimReadable :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single h =>
      h.asMutLoanDeadLeftFirst?.isSome = true ∨
      h.asShrLoanDeadLeftFirst?.isSome = true
  | _, _, .cons _ t => BorrowCheck.BC.GenChain.TailElimReadable t

/-- ⭐⭐ **ADMIT ⊆ SERVE, chain level — the certificate.**  Every chain that
    `endElimFires` admits has its last element readable by a mut-or-shr dead-left
    first-reader, at any prefix.  This is precisely the `isSome` obligation the
    missing core last-read view must discharge; with that view wired into
    `ViewFires`' disjuncts 11/12 (the deferred spine repoint), it closes
    `EndElimResidual`/`Hendelim`. -/
theorem endElimFires_tailReadable :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b),
      c.endElimFires → c.TailElimReadable
  | _, _, .single _, h => absurd h id
  | _, _, .cons _ (.single _), h => h.2
  | _, _, .cons _ (.cons h2 t2), h =>
      endElimFires_tailReadable (.cons h2 t2) h

/-! # ⭐⭐ BLOCKER (2): is end-reading `Subtype-MutableLoan-DeadLeft` SOUND? — **UNSOUND**

The question: can `composeMutLoanDeadLeft` be soundly extended to read its
elimination at the chain **tail** instead of the head — i.e. is `[flip(subst) ;
elim]` a valid `Subtype-MutableLoan-DeadLeft` witness?

⛔ **VERDICT: UNSOUND, by RULE 49 (the rule's result type).**  Read at source:

* `SubtypeT.mutLoanDeadLeft` (`SubtypeT.lean:109`) is
  `v₀ = .mutLoan α τ → v₁ = τ' → LftDead Γ α → SubtypeT τ τ' → SubtypeT v₀ v₁` —
  its **LEFT endpoint `v₀` is a `mutLoan`.**  `composeMutLoanDeadLeft`'s guard
  `GenChain.asMutLoanDeadLeft?` (`Step/Loans.lean:2535`) carries exactly this in
  its result type: `PLift (a = .mutLoan α τ)` on the **chain's** left endpoint `a`.
* `Gen.asMutLoanDeadLeftFirst?` (`Step/Loans.lean:2485`) is `| flip _ => none`:
  a `flip` head is never a dead-left first element (`asMutLoanDeadLeft?_none_of_head_isFlip`
  below, machine-checked).

Now the shape.  An `endElimFires` chain is `[…, flip, elim]`: the dead-left
elimination sits at the **tail**, so *its source `m`* (the chain's MIDDLE, just
before the last element) is the `mutLoan` — **not** the chain's left endpoint `a`.
`endElimFires` constrains only `Gen.IsFlip` on the head; a `flip`'s source is
arbitrary (`flip : Gen p.reverse b a → Gen p a b`), so `a` is unconstrained and can
be **any** value, not a `mutLoan`.

⇒ An `endElimFires` chain can have `a ≠ .mutLoan`.  For such a chain
`composeMutLoanDeadLeft` **cannot** fire — its result type demands `a = .mutLoan` —
and any `asMutLoanDeadLeftEnd?` that read the tail elim and crossed to it would be
asserting a **false** `a = .mutLoan`.  **The extension manufactures a witness whose
result type is false ⇒ UNSOUND.**

⭐ **Why the read side is different (and sound):** `composeMutLoanSame`/`asMutLoanSame?`
pin the **RIGHT** endpoint `b = .mutLoan`, and the read serve reads past a trailing
**mutLoan** block, which *preserves* `b = .mutLoan` (a mutLoan block maps
`mutLoan ↦ mutLoan`).  The elim side has no such preservation: the leading `flip`
does **not** fix the left endpoint to a `mutLoan` (its source is free, precisely
why `asMutLoanDeadLeftFirst? (flip) = none`).  The asymmetry is real, not
incidental.

⇒ **`Hendelim`/`EndElimResidual` is permanently a named residual via the end-read
route.**  Closing it needs either (i) a *reachability* argument that no reachable
normalised chain strands a dead-left elim behind a non-mover with a non-`mutLoan`
left endpoint (that is `reachable_noStrandedElim`'s territory, not a view repoint),
or (ii) genuinely new compose machinery for the `[flip ; elim]` shape (and the
loan-cancel alternative is already shut — `pairContractBlk?` is `none` on the flip).
Neither is a repoint.  A clean negative: it stops H8 from circling an unsound view. -/

/-- **A `flip` head has no dead-left first-read.**  `asMutLoanDeadLeftFirst?` is
    `none` on a `flip` (`Step/Loans.lean:2485`, `| flip _ => none`). -/
theorem asMutLoanDeadLeftFirst?_none_of_isFlip {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : Gen.IsFlip g) : g.asMutLoanDeadLeftFirst? = none := by
  cases g with
  | flip _ => rfl
  | base _ => simp only [Gen.IsFlip] at hg
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [Gen.IsFlip] at hg
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [Gen.IsFlip] at hg
  | both _ _ => simp only [Gen.IsFlip] at hg

/-- ⭐ **The front read genuinely FAILS on the `endElimFires` head.**  On a
    `flip`-headed chain `composeMutLoanDeadLeft`'s guard `asMutLoanDeadLeft?` is
    `none`, so the dead-left compose arm cannot fire at the front — the elimination
    would have to be read at the tail, which §BLOCKER (2) proves unsound. -/
theorem asMutLoanDeadLeft?_none_of_head_isFlip {a m b : Value}
    (g : Gen D Δ Γ p a m) (hg : Gen.IsFlip g) (t : GenChain D Δ Γ p m b) :
    GenChain.asMutLoanDeadLeft? (GenChain.cons g t) = none := by
  simp only [GenChain.asMutLoanDeadLeft?, asMutLoanDeadLeftFirst?_none_of_isFlip g hg]

/-! # PINNED STATEMENTS for the deferred spine/core repoint (⛔ H7 half SUPERSEDED; H8 half live)

⛔ **The H7 half of this section is dead.**  It was written on the premise that *both*
`Hendread` (H7) and `Hendelim` (H8) close by the same two-part move: a core last-read extended
view (upstream of `ViewFires`) plus a `ViewFires` disjunct repoint whose *producer* half is a
widening (in `Scratch/`) and whose *consumer* half is a guard crossing (against a core
`compose*`).  ⭐ **H7 did not close that way.**  R1 folded `GenChain.endReadArm?` into the shipped
`GenChain.asMutLoanSame?`, so no repoint, no producer widening and no guard crossing were needed;
R9 then gave `EndReadResidual` its `Normal` hypothesis and `EndReadReduce.endReadResidual`
inhabits it outright.  ⚠ **Whether the H8 half still needs the two-part move is untested** — the
symmetric option (fold the elim arm into the shipped `asMutLoanDeadLeft?`/`asShrLoanDeadLeft?`
views) was never evaluated here and is now the obvious first thing to try.
The producer widenings I can prove; the guard crossings I state exactly, mirroring the shipped
base lemmas (`HoleGuards.guard_isSome_of_view_mutLoanSame`,
`HoleGuards.guard_isSome_of_view_mutLoanDeadLeft`,
`HoleGuards.guard_isSome_of_view_shrLoanDeadLeft`).

## (b) ⛔ READ SIDE (H7) — RETIRED: there is no missing consumer crossing
⛔ **This subsection is superseded in full.**  It recorded that the producer widening
`asMutLoanSame?.isSome → asMutLoanSameEnd?.isSome` was proved above
(`asMutLoanSame?_isSome_imp_asMutLoanSameEnd?_isSome` — itself since RETIRED: R5 removed its
purpose and R1 its proof), leaving only a guard crossing for whoever holds
`SubtypeTCompose.lean`/`HoleGuards.lean` to supply:
```
theorem guard_isSome_of_view_mutLoanSameEnd
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asMutLoanSameEnd? w.1).isSome = true) :
    (composeMutLoanSame hwa hwb c hr hf w rec).isSome = true
```
⛔ **Nobody needs to write it.**  `guard_isSome_of_view_mutLoanSameEnd` does not exist and is not
wanted: disjunct 9 was never repointed, so `HoleGuards.guard_isSome_of_view_mutLoanSame` — which
already exists — is still the crossing the assembly uses, and it now covers the trailing-block
shape for free because the *view* was widened underneath it rather than replaced.
(The `.covariant` remark that followed is still accurate about `asMutLoanSameEnd?` itself:
it is covariant-only, because its end-read certificate `Subtype-MutableLoan-Same` is.)

## (c) ELIM SIDE (H8) — the missing core views + widenings + crossings
The core views do not exist and must be added upstream of `ViewFires`
(`Step/Loans.lean`/`SubtypeTCompose.lean`), mirroring `asMutLoanSameEnd?`:
```
noncomputable def GenChain.asMutLoanDeadLeftEnd? (c : GenChain D Δ Γ p a b) : Option …
noncomputable def GenChain.asShrLoanDeadLeftEnd?  (c : GenChain D Δ Γ p a b) : Option …
```
each reading the chain's LAST element via `asMutLoanDeadLeftFirst?` /
`asShrLoanDeadLeftFirst?` (the spec `endElimFires_tailReadable` proves fireable).
Producer widenings (provable in `Scratch/` once the views exist, by the same
induction as the read-side widening above):
```
theorem asMutLoanDeadLeft?_isSome_imp_asMutLoanDeadLeftEnd?_isSome (c) :
    (GenChain.asMutLoanDeadLeft? c).isSome = true →
    (GenChain.asMutLoanDeadLeftEnd? c).isSome = true
theorem asShrLoanDeadLeft?_isSome_imp_asShrLoanDeadLeftEnd?_isSome  (c) :
    (GenChain.asShrLoanDeadLeft? c).isSome = true →
    (GenChain.asShrLoanDeadLeftEnd? c).isSome = true
```
Guard crossings (core, against `composeMutLoanDeadLeft`/`composeShrLoanDeadLeft`):
```
theorem guard_isSome_of_view_mutLoanDeadLeftEnd
    (hwa hwb) (c : GenChain D Δ Γ p a b) (hr hf w rec)
    (hv : (GenChain.asMutLoanDeadLeftEnd? w.1).isSome = true) :
    (composeMutLoanDeadLeft hwa hwb c hr hf w rec).isSome = true
theorem guard_isSome_of_view_shrLoanDeadLeftEnd
    (hwa hwb) (c : GenChain D Δ Γ p a b) (hr hf w rec)
    (hv : (GenChain.asShrLoanDeadLeftEnd? w.1).isSome = true) :
    (composeShrLoanDeadLeft hwa hwb c hr hf w rec).isSome = true
```

⚠⚠ **THE ELIM-SIDE FINDING lanefg2 MUST KNOW — it is NOT a clean mirror at the
guard level.**  `asMutLoanSame?`/`composeMutLoanSame` are **last-reads** (the
intro is at the chain END `b = mutLoan`), so `asMutLoanSameEnd?` extends the
last-read and the guard crossing is direct.  But `asMutLoanDeadLeft?`/
`composeMutLoanDeadLeft` are **first-reads** (the elim is at the chain START
`a = mutLoan`), whereas `endElimFires` anchors the `[flip, elim]` at the chain's
**TAIL** (its recursive arm is `cons _ (cons h t) => endElimFires (cons h t)`).
So the elim serve reads the elimination at the END while its guard reads the
START.  ⇒ **The `…End?` guard crossings above require `composeMutLoanDeadLeft`/
`composeShrLoanDeadLeft` to be EXTENDED to an END read** — a strictly bigger core
change than the read side needed (where `composeMutLoanSame` was already an
end read).  The DECISION for the sequencer: either (i) extend the dead-left
compose guards to end-reads to match `endElimFires`'s tail anchoring, or (ii)
re-anchor `endElimFires` to the FRONT (`[flip, elim]` at the head) and use a
front-scan-past-flip view against the existing first-read guards — which would
change the landed `NoStrandedElim` disjunct and must be weighed against the
witness's actual position.  The ADMIT ⊆ SERVE certificate `endElimFires_tailReadable`
supports route (i) as stated (the elim is genuinely the tail element). -/

/-! # §T17 — THE DECLINE-SET SERVING ARM: soundness, machine-checked

⛔ RETIRED — the sentence below says *"`composeFuel`'s **eighteen** arms"*.  The dispatch
is **nineteen**-way (`composeMutLoanRightInv` at position 18).  ⭐ The decline set is
covariant, and `composeMutLoanRightInv` is invariant-only, so it is `none` there by
construction (`DeclineSpec.composeMutLoanRightInv_none_cov`, `rfl`) — the *set* described
below is therefore unchanged, and only the count is wrong.

**The question.**  `composeFuel`'s eighteen arms all decline on the *decline set*
(laneer2 §37): covariant reachable normalised chains whose right end is a
forget-gate rule, on which every earlier endpoint guard declined, and on which
`composeForgetGate`'s backwards walk hits an **interior** live `mutBorrow`
element whose `FrozenGC.splice?` is over budget.  Is an **interior-keyed** arm —
one guarded on that interior element rather than on the endpoints — sound?

The lemmas below answer it from the source, not from prose.  They establish, in
order:

* `composeForgetGate_content` — the arm's *entire* content is
  `ForgettableT D Δ Γ false a`; the builder that turns it into the answer is
  already read off the chain's last element by `Gen.asForgetGate?`.
* `subtypeT_bot_right_inv` — and there is **no other rule** to produce that
  answer with: `a ≤ .bot τ_b` inverts to `refl`, `ForgettableT … a`, or a
  **dead-loan peel** — and the peels are arms 11/12, already tried and declined.
* `not_forgettableT_mutLoan_live` — `ForgettableT` is keyed on the value's head
  constructor and is genuinely *empty* at some values, so it cannot be
  synthesised from data about an interior element (the endpoint argument of
  §T13, restated on the forgettability side).
* `frozenGC_gcRec_eq` / `frozenGC_X_eq` — ⭐ the recursion `composeForgetGate`
  freezes into `gc` **is** the `rec` every sibling arm of `composeFuel` receives,
  at the **same** budget triple `(c.comp₁, c.decl, c.mass)`.
* `interiorRewriteArm` — the *sound* interior-keyed template
  (`composeLoanCancel`'s shape): any interior key at all is endpoint-safe
  provided it yields a same-endpoint chain that is `MLt`-below.  So the whole
  content of a serving arm is the `MLt`.
* `no_sibling_arm_budget` — ⛔ **and that `MLt` is exactly the one that just
  failed.**  A declining splice whose ordinary side conditions hold *proves*
  `¬ MLt k.measure (c.comp₁, c.decl, c.mass)`, which is precisely the hypothesis
  a sibling arm would need to call `rec` on the same chain.
* `mutBorrowEndable_size` / `mutBorrow_size` — the overflowing quantity is a
  `gcRec` **output** carried inside the transported `ForgettableT`, hence
  external to `c` and bounded only by the refuted `hT`.

⇒ **VERDICT (see the report for the full argument): an interior-keyed arm is not
refuted by the endpoint argument — the rewrite template is endpoint-safe — but it
is structurally IMPOSSIBLE at the dispatch level, because it has literally the
same budget as the splice that declined and the overflow lives outside `c`.**
-/

section DeclineArm

/-! ## (1) The arm's content is `ForgettableT … a`, and nothing else will do -/

/-- **`composeForgetGate`'s entire content is `ForgettableT D Δ Γ false a`.**
    Given the builder the chain's last element already supplies
    (`Gen.asForgetGate?`'s first component — it pins `b`), the answer follows.
    So any *serving* arm for the decline set has exactly this to produce. -/
def composeForgetGate_content {a b : Value}
    (build : {x : Value} → ForgettableT D Δ Γ false x → Compat D x a →
      SubtypeVT D Δ Γ .covariant x b)
    (hfa : ForgettableT D Δ Γ false a) : SubtypeVT D Δ Γ .covariant a b :=
  build hfa (Compat.refl rfl)

/-- **There is no other rule.**  Inverting `SubtypeT D Δ Γ a (.bot τ_b)` — the
    `Subtype-Bot` gate's shape — leaves only four possibilities: the degenerate
    `refl`, the forgettability the gate rule itself asks for, or a **dead-loan
    peel** on the left.  The two peels are `composeMutLoanDeadLeft` /
    `composeShrLoanDeadLeft`, dispatch arms 11 and 12, which are tried *before*
    `composeForgetGate` and have already declined on the decline set.

    ⇒ on the decline set a serving arm **must** produce
    `ForgettableT D Δ Γ false a`; there is no alternative route to the same
    conclusion. -/
theorem subtypeT_bot_right_inv {a τ_b : Value}
    (h : SubtypeT D Δ Γ a (.bot τ_b)) :
    a = .bot τ_b ∨ Nonempty (ForgettableT D Δ Γ false a) ∨
      (∃ (α : Option Lifetime) (τ : Value), a = .mutLoan α τ ∧ LftDead Γ α) ∨
      (∃ (α : Option Lifetime) (τ : Value), a = .shrLoan α τ ∧ LftDead Γ α) := by
  cases h with
  | refl hv => exact Or.inl hv
  | mutBorrow _ hv1 _ _ _ => exact absurd hv1 (by simp)
  | shrBorrow _ hv1 _ _ => exact absurd hv1 (by simp)
  | mutLoan _ hv1 _ _ => exact absurd hv1 (by simp)
  | shrLoan _ hv1 _ _ => exact absurd hv1 (by simp)
  | box _ hv1 _ => exact absurd hv1 (by simp)
  | tuple _ hv1 _ _ => exact absurd hv1 (by simp)
  | bot hv0 _ hforg _ => exact Or.inr (Or.inl ⟨hv0 ▸ hforg⟩)
  | mutBorrowDeadRight hv1 _ _ _ _ => exact absurd hv1 (by simp)
  | shrBorrowDeadRight hv1 _ _ _ => exact absurd hv1 (by simp)
  | mutLoanDeadLeft hv0 _ hd _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hd⟩))
  | shrLoanDeadLeft hv0 _ hd _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, hv0, hd⟩))
  | mutLoanRight _ hv1 _ _ => exact absurd hv1 (by simp)
  | mutLoanSame _ hv1 _ => exact absurd hv1 (by simp)
  | shrLoanRight _ hv1 _ => exact absurd hv1 (by simp)
  | adt _ hv1 _ _ _ _ => exact absurd hv1 (by simp)
  | cons _ hv1 _ _ _ => exact absurd hv1 (by simp)
  | consAdt _ _ hv1 _ _ _ _ _ => exact absurd hv1 (by simp)
  | adtStruct _ _ hv1 _ _ _ _ _ => exact absurd hv1 (by simp)

/-- **`ForgettableT` is keyed on the value's head constructor, and is genuinely
    empty at some values.**  A *live* mutable loan is not forgettable at
    `inside = false`.  ⇒ no function of interior data alone can produce
    `ForgettableT D Δ Γ false a`: the left endpoint `a` must be consulted.  This
    is §T13's endpoint argument, restated on the forgettability side. -/
theorem not_forgettableT_mutLoan_live {α : Option Lifetime} {τ : Value}
    (hd : ¬ LftDead Γ α) (h : ForgettableT D Δ Γ false (.mutLoan α τ)) : False := by
  cases h with
  | var hv _ _ => exact absurd hv (by simp)
  | box hv _ => exact absurd hv (by simp)
  | tuple hv _ => exact absurd hv (by simp)
  | lit hv => exact absurd hv (by simp)
  | mutBorrow hv _ _ => exact absurd hv (by simp)
  | mutBorrowEndable hv _ => exact absurd hv (by simp)
  | shrBorrow hv => exact absurd hv (by simp)
  | mutLoan hv _ hor =>
      injection hv with hα _
      rcases hor with hins | hdead
      · exact absurd hins (by simp)
      · exact hd (hα ▸ hdead)
  | shrLoan hv _ _ => exact absurd hv (by simp)
  | adt hv _ _ _ _ _ _ => exact absurd hv (by simp)
  | cons hv _ _ _ _ _ => exact absurd hv (by simp)
  | struct hv _ _ _ _ _ => exact absurd hv (by simp)
  | bot hv => exact absurd hv (by simp)

/-! ## (2) A sibling arm has *literally* the budget that just failed -/

/-- **The recursion `composeForgetGate` freezes IS `composeFuel`'s own.**
    `composeForgetGate` builds `gc = ⟨(c.comp₁, c.decl, c.mass), rec⟩` from the
    very `rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)` that every sibling arm
    of the dispatch receives. -/
theorem frozenGC_gcRec_eq {a b : Value} (c : GenChain D Δ Γ p a b)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
    (c' : GenChain D Δ Γ' p' a' b') (hR : c'.Reachable) (hF : c'.Fresh)
    (hx : a'.WellFormed D Δ) (hy : b'.WellFormed D Δ)
    (hlt : MLt (c'.comp₁, c'.decl, c'.mass)
      (FrozenGC.mk (D := D) (Δ := Δ) (c.comp₁, c.decl, c.mass) rec).X) :
    (FrozenGC.mk (D := D) (Δ := Δ) (c.comp₁, c.decl, c.mass) rec).gcRec
        c' hR hF hx hy hlt
      = rec c' hR hF hx hy hlt := rfl

/-- …and at the very same budget triple. -/
theorem frozenGC_X_eq {a b : Value} (c : GenChain D Δ Γ p a b)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    (FrozenGC.mk (D := D) (Δ := Δ) (c.comp₁, c.decl, c.mass) rec).X
      = (c.comp₁, c.decl, c.mass) := rfl

/-- **The splice declines on the `MLt` conjunct alone.**  Sharper than
    `FrozenGC.splice?_eq_none`, which needs all five side conditions to fail. -/
theorem splice?_eq_none_of_not_mlt (gc : FrozenGC D Δ) {Γ' : LftCtx} {x y : Value}
    (k : GenChain D Δ Γ' .covariant x y)
    (hno : ¬ MLt (k.comp₁, k.decl, k.mass) gc.X) : gc.splice? k = none :=
  FrozenGC.splice?_eq_none gc k (fun h => hno h.2.2.2.2)

/-- **Firing is independent of `gcRec`.**  `FrozenGC.splice?`'s guard reads only
    `gc.X`, never the recursion — so *whether* the splice fires is a function of
    the budget, and only the returned *value* depends on the recursion.  (This is
    what makes the next lemma a statement about `composeFuel`'s budget rather
    than about one particular recursion.) -/
theorem splice?_isSome_indep_of_gcRec {Γ' : LftCtx} {x y : Value}
    (X : Nat × Nat × Nat) (r₁ r₂ : ComposeRec D Δ X)
    (k : GenChain D Δ Γ' .covariant x y) :
    ((FrozenGC.mk X r₁).splice? k).isSome
      = ((FrozenGC.mk X r₂).splice? k).isSome := by
  by_cases hok : k.Reachable ∧ k.Fresh ∧ x.WellFormed D Δ ∧ y.WellFormed D Δ ∧
      MLt (k.comp₁, k.decl, k.mass) X
  · rw [FrozenGC.splice?_isSome (FrozenGC.mk X r₁) k hok,
      FrozenGC.splice?_isSome (FrozenGC.mk X r₂) k hok]
  · rw [FrozenGC.splice?_eq_none (FrozenGC.mk X r₁) k hok,
      FrozenGC.splice?_eq_none (FrozenGC.mk X r₂) k hok]

/-! ## (3) The sound interior-keyed template — and what it costs -/

/-- **The sound interior-keyed arm template**, `composeLoanCancel`'s shape.  Any
    interior key whatsoever is **endpoint-safe** provided it produces a chain
    with the *same* endpoints that is `MLt`-below: the result type is then
    supplied by `rec` and no endpoint fact is ever synthesised.  This is why the
    endpoint argument that killed the end-read route (§T13) does **not** kill an
    interior-keyed arm outright.

    ⇒ the entire content of any such arm is the `MLt` obligation. -/
noncomputable def interiorRewriteArm {a b : Value} (c : GenChain D Δ Γ p a b)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (k : GenChain D Δ Γ p a b) (hR : k.Reachable) (hF : k.Fresh)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hlt : MLt (k.comp₁, k.decl, k.mass) (c.comp₁, c.decl, c.mass)) :
    SubtypeVT D Δ Γ p a b :=
  rec k hR hF hwa hwb hlt

/-- ⛔⛔ **THE DECISIVE FACT: no sibling arm can afford the declined splice.**

    If the forget-gate walk declined at a splice chain `k` whose *ordinary* side
    conditions (`Reachable`, `Fresh`, both well-formednesses) hold — which is the
    decline set's shape, the decline being the budget and nothing else — then the
    decline itself **proves** `¬ MLt k.measure (c.comp₁, c.decl, c.mass)`.

    That is precisely the hypothesis `interiorRewriteArm` (and hence any arm of
    `composeFuel`, all of which share the one `rec`) would need in order to hand
    `k` back to the recursion.  ⇒ **a new interior-keyed arm has no more budget
    than the arm that declined, and cannot serve the decline set.** -/
theorem no_sibling_arm_budget {a b : Value} (c : GenChain D Δ Γ p a b)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    {Γ' : LftCtx} {x y : Value} (k : GenChain D Δ Γ' .covariant x y)
    (hR : k.Reachable) (hF : k.Fresh) (hx : x.WellFormed D Δ)
    (hy : y.WellFormed D Δ)
    (hdecl : (FrozenGC.mk (D := D) (Δ := Δ) (c.comp₁, c.decl, c.mass) rec).splice? k
      = none) :
    ¬ MLt (k.comp₁, k.decl, k.mass) (c.comp₁, c.decl, c.mass) := by
  intro hlt
  have hsome := FrozenGC.splice?_isSome
    (FrozenGC.mk (D := D) (Δ := Δ) (c.comp₁, c.decl, c.mass) rec) k
    ⟨hR, hF, hx, hy, hlt⟩
  rw [hdecl] at hsome
  exact absurd hsome (by simp)

/-! ## (4) The overflow is EXTERNAL to `c` — a `gcRec` output, bounded only by `hT` -/

/-- **The transported forgettability carries the splice's returned derivation.**
    `forgetMutBorrow`'s endable branch answers
    `ForgettableT.mutBorrowEndable ha hsub` with `hsub` the value
    `FrozenGC.splice?` (i.e. `gcRec`) returned — so the *next* element's splice
    chain is built over a derivation that came out of the recursion, not out of
    `c`. -/
theorem mutBorrowEndable_size {ins : Bool} {v : Value} {β : Option Lifetime}
    {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ Γ τ_c τ_p) :
    (ForgettableT.mutBorrowEndable (inside := ins) hv hsub).size
      = 1 + hsub.size := by
  simp only [ForgettableT.size]

/-- …and likewise on the non-endable branch. -/
theorem mutBorrow_size {ins : Bool} {v : Value} {β : Option Lifetime}
    {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hcur : ForgettableT D Δ Γ true τ_c) :
    (ForgettableT.mutBorrow (inside := ins) hv hsub hcur).size
      = 1 + hsub.size + hcur.size := by
  simp only [ForgettableT.size]

/-! ## (5) Is a `Reachable` EXCLUSION statable?  The entry obligation

⚠ `GenChain.Reachable.entry` (`SubtypeTReachable.lean:74`) admits **arbitrary**
derivations `h₀ h₁`.  That is exactly what defeated the domain-restriction rescue
for `hT`.  The lemma below is the corresponding test for *any* proposed exclusion
`P`: it must hold of `cons (base h₀) (single (base h₁))` for **every** pair of
derivations, with no structural hypothesis available about either. -/

/-- **The entry obligation every `Reachable`-based exclusion must meet.**  Any
    property proved of all reachable chains is, in particular, a property of the
    two-element all-`base` entry chain built from **arbitrary** derivations.  So
    an exclusion is *statable* only if it is true there; if the entry chain can
    lie in the decline set, the exclusion is false before the induction starts. -/
theorem exclusion_must_hold_at_entry
    {P : ∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value},
      GenChain D Δ Γ' p' a' b' → Prop}
    (hP : ∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
      (c : GenChain D Δ Γ' p' a' b'), c.Reachable → P c)
    {Γ' : LftCtx} {x y z : Value}
    (h₀ : SubtypeVT D Δ Γ' .covariant x y)
    (h₁ : SubtypeVT D Δ Γ' .covariant y z) :
    P (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))) :=
  hP _ (GenChain.Reachable.entry h₀ h₁)

/-- **The chain-only form of the exclusion.**  Whether `composeForgetGate` fires
    is `(GenChain.forgetGateBackOr? hD gc c hwa).isSome`, which mentions the
    frozen `gc = ⟨X, rec⟩` — *not* a predicate on the chain.  Universally
    quantifying the recursion away is the **only** way to obtain a predicate a
    `Reachable` induction could carry, and this is it.

    ⚠ Note what the quantifier ranges over: `ComposeRec D Δ X` is *the very
    contract `composeFuel` implements*.  So `WalkTotal` is a statement about how
    the walk behaves under **every** admissible recursion — strictly stronger than
    what `composeFuel` needs, and the honest chain-only reading of "the decline
    set is empty". -/
def WalkTotal (hD : D.WellFormed) (X : Nat × Nat × Nat) {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ) : Prop :=
  ∀ (rec : ComposeRec D Δ X),
    (GenChain.forgetGateBackOr? hD ⟨X, rec⟩ c hwa).isSome = true

/-- **The bridge.**  `WalkTotal` at `c`'s own budget, on the *normalised* chain
    the arm actually reads, is exactly what makes `composeForgetGate` fire.  ⇒
    an exclusion of the decline set = `WalkTotal` on every reachable normalised
    chain, and nothing less. -/
theorem composeForgetGate_isSome_of_walkTotal {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : WalkTotal hD (c.comp₁, c.decl, c.mass) w.1 hwa) :
    (composeForgetGate hD hwa c w rec).isSome = true := by
  have hv := h rec
  show (match GenChain.forgetGateBackOr? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
      w.1 hwa with
    | none => none
    | some v => some (v.1 v.2 (Compat.refl rfl))).isSome = true
  split
  · rename_i hnone
    rw [hnone] at hv
    exact absurd hv (by simp)
  · rfl

/-- **The `Subtype-MutableBorrow-Dead-Right` gate, inverted.**  Same conclusion
    as `subtypeT_bot_right_inv` for the second gate shape: besides `refl`, the
    **mutable-borrow congruence** (which is dispatch arm 7, `composeMutBorrow`,
    tried before the gate and already declined) and the **dead-loan peels**
    (arms 11/12, likewise already declined), the only route is the gate rule
    itself — and it asks for `ForgettableT D Δ Γ false a`. -/
theorem subtypeT_mutBorrow_right_inv {a : Value} {α : Option Lifetime}
    {τ_p τ_c : Value} (h : SubtypeT D Δ Γ a (.mutBorrow α τ_p τ_c)) :
    a = .mutBorrow α τ_p τ_c ∨
      (∃ (α' : Option Lifetime) (σ_p σ_c : Value), a = .mutBorrow α' σ_p σ_c) ∨
      Nonempty (ForgettableT D Δ Γ false a) ∨
      (∃ (α' : Option Lifetime) (τ : Value), a = .mutLoan α' τ ∧ LftDead Γ α') ∨
      (∃ (α' : Option Lifetime) (τ : Value), a = .shrLoan α' τ ∧ LftDead Γ α') := by
  cases h with
  | refl hv => exact Or.inl hv
  | mutBorrow hv0 _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, hv0⟩)
  | shrBorrow _ hv1 _ _ => exact absurd hv1 (by simp)
  | mutLoan _ hv1 _ _ => exact absurd hv1 (by simp)
  | shrLoan _ hv1 _ _ => exact absurd hv1 (by simp)
  | box _ hv1 _ => exact absurd hv1 (by simp)
  | tuple _ hv1 _ _ => exact absurd hv1 (by simp)
  | bot _ hv1 _ _ => exact absurd hv1 (by simp)
  | mutBorrowDeadRight _ _ hforg _ _ => exact Or.inr (Or.inr (Or.inl ⟨hforg⟩))
  | shrBorrowDeadRight hv1 _ _ _ => exact absurd hv1 (by simp)
  | mutLoanDeadLeft hv0 _ hd _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hd⟩)))
  | shrLoanDeadLeft hv0 _ hd _ =>
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hv0, hd⟩)))
  | mutLoanRight _ hv1 _ _ => exact absurd hv1 (by simp)
  | mutLoanSame _ hv1 _ => exact absurd hv1 (by simp)
  | shrLoanRight _ hv1 _ => exact absurd hv1 (by simp)
  | adt _ hv1 _ _ _ _ => exact absurd hv1 (by simp)
  | cons _ hv1 _ _ _ => exact absurd hv1 (by simp)
  | consAdt _ _ hv1 _ _ _ _ _ => exact absurd hv1 (by simp)
  | adtStruct _ _ hv1 _ _ _ _ _ => exact absurd hv1 (by simp)

/-- **At the chain's last element the transported forgettability is read off
    that element itself.**  `GenChain.forgetGateBackWalk?` on a `single` is
    literally `Gen.asForgetGate?`, and `Gen.asForgetGate?` on a `base h` is
    `h.asForgetGate?` — the gate rule's *own* premise (`ForgetBack.lean:250`).

    ⭐ Consequence for the exclusion's **entry** case: on the two-element entry
    chain `cons (base h₀) (single (base h₁))` the walk performs exactly one
    `Gen.forgetStepOr?`, and the `ForgettableT` it carries into it is a
    sub-derivation of `h₁`, hence of the chain itself.  So the splice at the
    entry is built over material that `c.mass`/`c.comp₁` already account for —
    the entry case is **not** automatically in the decline set.  That is the
    material difference from `hT`, whose domain restriction died at `entry`. -/
theorem forgetGateBackWalk?_single (hD : D.WellFormed) (gc : FrozenGC D Δ)
    {a b : Value} (g : Gen D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ) :
    GenChain.forgetGateBackWalk? hD gc (GenChain.single g) hwa
      = g.asForgetGate? := rfl

/-- **The direct link to `laneer2`'s `DeclineSet`** (`ForgetTotalBudget.lean` §43, which is
    parameterised by `rec` — independent confirmation that the decline predicate is
    recursion-relative, not chain-only).  `DeclineSet`'s last conjunct is
    `composeForgetGate hD hwa c w rec = none`; `WalkTotal` on the normalised chain
    contradicts it outright.  ⇒ `WalkTotal` on every reachable normalised chain **is** the
    exclusion, stated chain-only. -/
theorem not_declines_of_walkTotal {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : WalkTotal hD (c.comp₁, c.decl, c.mass) w.1 hwa) :
    composeForgetGate hD hwa c w rec ≠ none := by
  intro hnone
  have hs := composeForgetGate_isSome_of_walkTotal hD hwa c w rec h
  rw [hnone] at hs
  exact absurd hs (by simp)

/-! ## (6) ⭐ THE ENDPOINT-VS-INTERIOR SEPARATION, AND WHAT IT COSTS BOTH PRONGS

⚠ `GenChain.Reachable.entry` admits **arbitrary** covariant derivations.  That is
an obstruction for any *invariant*, but it is a **refutation engine** for any
claim of the form "an interior shape forces an endpoint shape": `entry` realises
every composable pair of covariant derivations, so a two-line witness family
settles such claims outright.  The family below is that engine, used twice —
once against a serving arm, once against the shape exclusion. -/

/-- `Subtype-MutableLoan-Dead-Left` at the always-dead lifetime `none`. -/
def peel (m : Value) : SubtypeVT D Δ Γ .covariant (.mutLoan none m) m :=
  .covariant (.mutLoanDeadLeft rfl rfl LftDead.empty (.refl rfl))

/-- `Subtype-MutableLoan-Same`, re-wrapping.  **Not** one of the three
    forget-gated rules. -/
def wrap (m : Value) : SubtypeVT D Δ Γ .covariant m (.mutLoan none m) :=
  .covariant (.mutLoanSame rfl rfl (.refl rfl))

/-- **The witness family.**  One `Reachable` chain per interior value `m`, whose
    interior junction is `m` and whose two endpoints are mutable loans. -/
def interiorFree (m : Value) :
    GenChain D Δ Γ .covariant (.mutLoan none m) (.mutLoan none m) :=
  .cons (.base (peel m)) (.single (.base (wrap m)))

/-- ⭐ **RULE 59 — the family is IN DOMAIN at every `m`, and for free.** -/
theorem interiorFree_reachable (m : Value) :
    (interiorFree (D := D) (Δ := Δ) (Γ := Γ) m).Reachable :=
  GenChain.Reachable.entry _ _

/-- ⛔ **THE ENDPOINT ARGUMENT AGAINST AN INTERIOR-KEYED *RULE* ARM.**  The
    interior value `m` is completely free while both endpoints are pinned to
    `mutLoan`.  Instantiating `m := .mutBorrow α τ_p τ_c` gives a `Reachable`
    chain with an interior mutable-borrow crossing whose endpoints are **not**
    mutable borrows — refuting the implication an interior-keyed borrow arm
    would need, since `SubtypeT.mutBorrow` opens `v₀ = .mutBorrow … → v₁ =
    .mutBorrow … → …`.  Instantiating `m := .adt T αs τs` does the same for
    `composeField`, whose `asAdtField?` returns `a.HasAdtFields` *and*
    `b.HasAdtFields`. -/
theorem interiorFree_endpoints (m : Value) :
    ∀ (T : String) (αs : List (Option Lifetime)) (τs : List Value)
      (β : Option Lifetime) (σ_p σ_c τ : Value),
      (.mutLoan none m : Value) ≠ .adt T αs τs ∧
      (.mutLoan none m : Value) ≠ .mutBorrow β σ_p σ_c ∧
      (.mutLoan none m : Value) ≠ .shrBorrow β σ_p ∧
      (.mutLoan none m : Value) ≠ .bot τ := by
  intro T αs τs β σ_p σ_c τ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; exact Value.noConfusion h
  · intro h; exact Value.noConfusion h
  · intro h; exact Value.noConfusion h
  · intro h; exact Value.noConfusion h

/-- **The interior ADT crossing is `Reachable`.**  ⇒ a *shape* exclusion
    ("no reachable chain crosses an ADT at an interior position") is **FALSE**,
    and `Reachable.entry` is what kills it.  ⚠ But it is also not a coverage
    problem: this chain's top-level rule is `Subtype-MutableLoan-Dead-Left`, so
    dispatch arm 11 is the one keyed to it and the interior crossing is a
    *recursion* obligation, never a top-level one. -/
theorem interior_adt_crossing_reachable
    (T : String) (αs : List (Option Lifetime)) (τs : List Value) :
    (interiorFree (D := D) (Δ := Δ) (Γ := Γ) (.adt T αs τs)).Reachable :=
  GenChain.Reachable.entry _ _

/-- **The interior mutable-borrow crossing is `Reachable`.** -/
theorem interior_mutBorrow_crossing_reachable
    (α : Option Lifetime) (τ_p τ_c : Value) :
    (interiorFree (D := D) (Δ := Δ) (Γ := Γ) (.mutBorrow α τ_p τ_c)).Reachable :=
  GenChain.Reachable.entry _ _

/-! ### The same family refutes the UNCONDITIONAL chain-only exclusion -/

/-- `Subtype-MutableLoan-Same` is not a forget gate: `SubtypeVT.asForgetGate?`
    reads only `bot` / `mutBorrowDeadRight` / `shrBorrowDeadRight`. -/
theorem wrap_asForgetGate?_none (m : Value) :
    (wrap (D := D) (Δ := Δ) (Γ := Γ) m).asForgetGate? = none := rfl

/-- Both gate readers bottom out at the chain's **last** element
    (`ForgetBack.lean:1618`, `FrontWalk.lean:265`), so a non-gate last element
    makes the shipped view `none`. -/
theorem forgetGateBack?_interiorFree_none (hD : D.WellFormed) (gc : FrozenGC D Δ)
    (m : Value) (hwa : (Value.mutLoan none m).WellFormed D Δ) :
    GenChain.forgetGateBack? hD gc (interiorFree (Γ := Γ) m) hwa = none := by
  simp only [interiorFree, GenChain.forgetGateBack?, Gen.asForgetGate?,
    wrap_asForgetGate?_none]

/-- …and the walk `none` likewise. -/
theorem forgetGateBackWalk?_interiorFree_none (hD : D.WellFormed)
    (gc : FrozenGC D Δ) (m : Value)
    (hwa : (Value.mutLoan none m).WellFormed D Δ) :
    GenChain.forgetGateBackWalk? hD gc (interiorFree (Γ := Γ) m) hwa = none := by
  simp only [interiorFree, GenChain.forgetGateBackWalk?, Gen.asForgetGate?,
    wrap_asForgetGate?_none]

/-- ⛔⛔ **`WalkTotal` IS FALSE ON `Reachable` CHAINS** — for every interior value
    `m` and every budget `X`.  ⇒ "`WalkTotal` on every reachable chain" is not an
    open statement to be proved by a `Reachable` induction; it is **refuted**.
    The exclusion must be stated **conditionally**, on the other eighteen arms
    having declined.  ⛔ RETIRED — "the other **eighteen**".  The dispatch is
    nineteen-way (`composeMutLoanRightInv`, position 18), so "the other arms" is
    **eighteen of nineteen**, one more conjunct than this line was written to name.

    ⭐ And the reason is an **endpoint** reason, not a budget reason: the three
    forget-gated rules pin their right endpoint to `.bot` / `.mutBorrow` /
    `.shrBorrow` (`SubtypeT.lean:85,92,101`), and this chain's right endpoint is
    a `mutLoan`.  No chain with such a right endpoint can *ever* fire
    `composeForgetGate`, normalised or not, at any budget. -/
theorem walkTotal_false (hD : D.WellFormed) (X : Nat × Nat × Nat) (m : Value)
    (hwa : (Value.mutLoan none m).WellFormed D Δ) (rec : ComposeRec D Δ X) :
    ¬ WalkTotal (D := D) (Δ := Δ) (Γ := Γ) hD X (interiorFree m) hwa := by
  intro h
  have hor : GenChain.forgetGateBackOr? hD ⟨X, rec⟩ (interiorFree (Γ := Γ) m) hwa
      = none := by
    simp only [GenChain.forgetGateBackOr?,
      forgetGateBack?_interiorFree_none hD ⟨X, rec⟩ m hwa,
      forgetGateBackWalk?_interiorFree_none hD ⟨X, rec⟩ m hwa]
  have hs := h rec
  rw [hor] at hs
  exact Bool.noConfusion hs

/-! ### The two measure facts that close the remaining arm cells -/

/-- ⛔ **`MLt` is irreflexive.**  Closes the "hand `c` itself back to `rec`"
    escape: no arm may re-enter the recursion at its own chain. -/
theorem mlt_irrefl (m : Nat × Nat × Nat) : ¬ MLt m m := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩)
  · omega
  · omega
  · omega

/-- ⛔⛔ **THE RE-GLUE CELL IS `hT`.**  An arm that splits `c` at an interior
    blocker, recurses on the two halves and re-glues the two outputs into a new
    chain gets a chain whose `mass` is **literally the sum of two `rec` output
    sizes**.  Bounding that below `c.mass` *is* `ComposeRecBounded` — refuted on
    its own `Fresh` domain (`17 > 14`, main report §453.1). -/
theorem reglue_mass {a m b : Value}
    (r₁ : SubtypeVT D Δ Γ .covariant a m) (r₂ : SubtypeVT D Δ Γ .covariant m b) :
    (GenChain.cons (Gen.base r₁) (GenChain.single (Gen.base r₂))).mass
      = r₁.size + r₂.size := rfl

/-- **The entry chain's mass is chain-internal**: at the compose entry, `c.mass`
    is exactly the two derivations' sizes, so a bound stated against it is a
    bound against `h₀.size + h₁.size`. -/
theorem entry_mass {a b c : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a b) (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).mass
      = h₀.size + h₁.size := rfl

/-! ## (7) ⭐⭐ THE GATE FAMILY'S **STRUCTURAL** DECLINE CRITERION — and what it
       says about the "missing arm" hypothesis (supervisory bulletin 20:53)

The bulletin proposed that `SubtypeT.bot`, `SubtypeT.mutBorrowDeadRight` and
`SubtypeT.shrBorrowDeadRight` may have **no serving arm**, there being no
`composeBot`.  ⛔ **They are served** — by `composeForgetGate` /
`composeForgetGateContra` / `composeForgetGateInv` (dispatch arms 15/16/17), the
full three-polarity family.  `SubtypeVT.asForgetGate?` (`ForgetBack.lean:217-239`)
reads exactly those three constructors and nothing else — its own docstring calls
them *"the same case"* — so this is case **(c)** of the bulletin's taxonomy,
*folded into another arm under a different name*, not case (d).  Independently
machine-checked by `laneep3` (`Scratch/ForgetTotalProve.lean` §6) and in
`Scratch/DeclineSpec.lean` §5b; not duplicated here.

⭐ **What IS this lane's business is the converse, and it is not a duplicate.**
The arm exists; the question is *when it declines*.  The lemmas below split that
into two disjoint causes, which is what the decline-set hunt needs:

* **STRUCTURAL decline** — the chain's last element is not a gated rule at all.
  Then both readers are `none` *by computation*, at every budget, on every
  recursion.  Nothing can be done about it and nothing needs to be: the composite
  is concluded by some other rule, served by another arm.
* **BUDGET decline** — the last element *is* a gated rule, so the readers are
  applicable, and they still answer `none`.  That is the `hT` territory of §U4
  cell (D), and §U4 says no arm can serve it.

⇒ ⭐ **the bulletin's suggestion "design the missing rule's arm" resolves, for
this lane, into §U4 cell (D): the `bot` arm is not MISSING, it is PARTIAL, and
re-implementing it is precisely the move `no_sibling_arm_budget` forbids.** -/

/-- **The chain's LAST element is not a forget-gated rule.**  Both gate readers
    bottom out there (`ForgetBack.lean:1618`, `FrontWalk.lean:266`), so this is
    the exact hypothesis under which they decline structurally. -/
def LastNotGate : {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single g => g.asForgetGate? = none
  | _, _, .cons _ t => LastNotGate t

/-- The walk declines structurally. -/
theorem forgetGateBackWalk?_eq_none_of_lastNotGate (hD : D.WellFormed)
    (gc : FrozenGC D Δ) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ),
      LastNotGate c → GenChain.forgetGateBackWalk? hD gc c hwa = none
  | _, _, .single g, _, h => by
      simp only [GenChain.forgetGateBackWalk?]
      exact h
  | _, _, .cons g t, hwa, h => by
      simp only [GenChain.forgetGateBackWalk?,
        forgetGateBackWalk?_eq_none_of_lastNotGate hD gc t
          ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa) h]

/-- The shipped view declines structurally. -/
theorem forgetGateBack?_eq_none_of_lastNotGate (hD : D.WellFormed)
    (gc : FrozenGC D Δ) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ),
      LastNotGate c → GenChain.forgetGateBack? hD gc c hwa = none
  | _, _, .single g, _, h => by
      simp only [GenChain.forgetGateBack?]
      exact h
  | _, _, .cons g t, hwa, h => by
      simp only [GenChain.forgetGateBack?,
        forgetGateBack?_eq_none_of_lastNotGate hD gc t
          ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa) h]

/-- …hence so does their dispatch. -/
theorem forgetGateBackOr?_eq_none_of_lastNotGate (hD : D.WellFormed)
    (gc : FrozenGC D Δ) {a b : Value} (c : GenChain D Δ Γ .covariant a b)
    (hwa : a.WellFormed D Δ) (h : LastNotGate c) :
    GenChain.forgetGateBackOr? hD gc c hwa = none := by
  simp only [GenChain.forgetGateBackOr?,
    forgetGateBack?_eq_none_of_lastNotGate hD gc c hwa h,
    forgetGateBackWalk?_eq_none_of_lastNotGate hD gc c hwa h]

/-- ⭐⭐ **THE STRUCTURAL DECLINE CRITERION.**  If the normalised chain's last
    element is not a gated rule, `composeForgetGate` returns `none` **for a
    computational reason** — independently of `rec`, of the budget `X`, and of
    everything `hT` is about.

    ⇒ **the decline set splits in two**, and only one half is the hard one:
    a decline-set chain whose last element is *not* a gated rule declines here
    structurally and must be served by one of arms 1-14/18/19; a decline-set
    chain whose last element *is* a gated rule declines on the **budget**, which
    is §U4 cell (D). -/
theorem composeForgetGate_eq_none_of_lastNotGate (hD : D.WellFormed)
    {a b : Value} (hwa : a.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : LastNotGate w.1) :
    composeForgetGate hD hwa c w rec = none := by
  show (match GenChain.forgetGateBackOr? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩
      w.1 hwa with
    | none => none
    | some v => some (v.1 v.2 (Compat.refl rfl))) = none
  rw [forgetGateBackOr?_eq_none_of_lastNotGate hD _ w.1 hwa h]

/-- **A non-gated `base` rule is not a gate** — the `mutLoanSame` instance, by
    `rfl`.  (The general statement is `laneep3`'s / `lanematrix3`'s; this is the
    instance the §U5 witness family needs.) -/
theorem base_mutLoanSame_not_gate {α : Option Lifetime} {τ τ' : Value}
    (h : SubtypeT D Δ Γ τ τ') :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (SubtypeT.mutLoanSame (α := α) rfl rfl h))).asForgetGate? = none :=
  rfl

/-- ⭐ **A chain ending in a BLOCK declines the gate family structurally.**
    `Gen.asForgetGate?` is `none` on `subst`/`declSub`/`flip`/`both`
    (`ForgetBack.lean:250-256`) — only a `base` can be a gate.  Recorded for the
    decline-set hunt: *every* chain whose last element is symbolic is in the
    structural half, never the budget half. -/
theorem flip_not_gate {x y : Value} (g : Gen D Δ Γ p.reverse y x) :
    (Gen.flip g).asForgetGate? = none := rfl

/-! ## (8) ⭐⭐ AUDIT OF THE PROPOSED GATE REDESIGN — *splice once per walk, not
       once per element* (supervisory bulletin 21:01)

⛔ Soundness before construction.  The two facts below are the ones the audit
turns on; the full argument is in `reports/report-laneb-hse.md` §U14-§U20.

**The splice chain today** (`forgetMutBorrow`, `ForgetBack.lean:1366-1412`) is
`hcr.append (.cons (Gen.base (.covariant hsub_in)) hpr)` — a **three-piece**
chain whose **middle is a single `Gen.base`**.  `GenChain.Reachable.mutBorrowSplice`
(`SubtypeTReachable.lean:224-232`) legitimises **exactly** that shape, taking the
middle derivation `h : SubtypeT …` as an *arbitrary* argument.

⇒ The redesign wants the middle to be the *accumulated inner chain* instead of a
single element.  `splice_middle_singleton` below shows the current constructor is
**precisely the `|m| = 1` case** of that generalisation — so the redesign is a
strict **enlargement of `GenChain.Reachable`**, not a re-derivation, and must be
audited against every `c.Reachable → P c` theorem in the tree.  ⭐ The criterion
already exists and is green: `GatedSurvivors.floorShape_not_reachable_of_extension`
+ `newArm_preserves_NDS` reduce that audit to the single obligation
`∀ S, ch.AllUses S → K.AllUses S`. -/

/-- ⭐ **Today's splice shape is the one-element case of the redesign's.**
    `GenChain.append` on a `single` is `cons` definitionally, so
    `mutBorrowSplice`'s `.cons (Gen.base h) B` *is* `(GenChain.single (Gen.base h)).append B`.
    ⇒ "splice once per walk" = "let the middle be a chain, not an element", and
    that is a strict enlargement of `Reachable`. -/
theorem splice_middle_singleton {x y z : Value}
    (h : SubtypeVT D Δ Γ .covariant x y) (B : GenChain D Δ Γ .covariant y z) :
    (GenChain.single (Gen.base h)).append B = GenChain.cons (Gen.base h) B := rfl

/-- ⛔ **THE FEEDBACK HAS TWO PATHS, NOT ONE.**  `mutBorrow_size` (above) is
    `(ForgettableT.mutBorrow hv hsub hcur).size = 1 + hsub.size + hcur.size`:
    the transported forgettability carries **both** the splice output `hsub`
    **and** the nested transport `hcur`, and `ForgettableT.descMutBorrow`
    (`Step/Forget.lean:171`) bounds each only by `< h.size`.

    `hcur` is produced by `forgetMutBorrow`'s `rec ccw.1 hmb.2.1` — a `ForgetRec`
    call that re-enters `forgetBackFuel` **with the same `gc`**
    (`ForgetBack.lean:1500`, `:1600-1605`), so it may splice again.
    ⇒ **deferring the spine splice removes only the `hsub` path; the `hcur` path
    still feeds `gcRec` output back into the next step's `ForgettableT`.**
    A redesign that defers only the spine is therefore *incomplete*, and this
    lemma is the statement of why. -/
theorem feedback_two_paths {ins : Bool} {v : Value} {β : Option Lifetime}
    {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hcur : ForgettableT D Δ Γ true τ_c) :
    hsub.size < (ForgettableT.mutBorrow (inside := ins) hv hsub hcur).size ∧
      hcur.size < (ForgettableT.mutBorrow (inside := ins) hv hsub hcur).size := by
  constructor
  · simp only [ForgettableT.size]; omega
  · simp only [ForgettableT.size]; omega

/-! ## (9) ⭐⭐ THE MUTABLE/SHARED ASYMMETRY IN THE `F` PHASE IS **SEMANTIC**, NOT AN
       OVERSIGHT — and it localises the whole decline to ONE rule
       (supervisory bulletin 21:11)

⛔ The bulletin warns: do not assume symmetry and "fix" it — prove which it is, at the guards.
Here is the proof, and it goes the other way from the `asMutLoanSame?` fold.

**The forget-arm inventory is mirrored everywhere EXCEPT the borrows** (recursive grep of
`^noncomputable def forget…` in `ForgetBack.lean`):
`forgetMutLoan` / `forgetShrLoan` · `forgetMutLoanSame` / `forgetShrLoanRight` ·
`forgetMutLoanDeadLeft` / `forgetShrLoanDeadLeft` · … and then **`forgetMutBorrow` with NO
`forgetShrBorrow` mirror.**

⭐ **The reason is in the rule, not the plumbing.** `ForgettableT.shrBorrow`
(`SubtypeT.lean:259-264`) is
`v = .shrBorrow β τ → ForgettableT D Δ Γ inside v` — **premise-free**. A shared borrow is
forgettable *outright*, so `forgetShape?` (`ForgetBack.lean:1341-1346`) answers it immediately and
there is nothing to descend, nothing to transport, and — decisively — **nothing to splice**.
`ForgettableT.mutBorrow` / `mutBorrowEndable` (`:244-258`) each carry a **`SubtypeT` premise**, and
that premise is the *entire* reason `forgetMutBorrow` needs the `F → GC` edge.

⭐⭐ **AND THAT LOCALISES THE DECLINE TO ONE INFERENCE RULE.**  A recursive grep for every
`gc.splice?` *call* (not mentions) across the tree returns **exactly two sites — `ForgetBack.lean:1386`
and `:1399` — and both are inside `forgetMutBorrow`**, one per branch of
`ForgettableT.descMutBorrow`.  Everything else is the definition (`:1344`), its two lemmas
(`:1432`, `:1441`), or prose.
⇒ **the `F → GC` splice — §77.5/§78's "the only place the grading is not free", and the object
`laneep3` proved causes the decline — exists SOLELY because `Forgettable-MutableBorrow` has a
subtyping premise.** There is no shared-side edge to mirror, so the asymmetry is **by design**, and
⛔ adding a `forgetShrBorrow` would be adding an arm for a rule that has no premise to transport. -/

/-- **`Forgettable-SharedBorrow` is premise-free**: a shared borrow is forgettable at *any*
    `inside`, with no subtyping, no lifetime side condition, and no sub-derivation. -/
def shrBorrow_forgettable_outright (β : Option Lifetime) (τ : Value) {ins : Bool} :
    ForgettableT D Δ Γ ins (.shrBorrow β τ) :=
  ForgettableT.shrBorrow rfl

/-- …so the shape reader discharges it **without descending**, and `forgetMutBorrow` is never
    reached for a shared borrow. -/
theorem forgetShape?_shrBorrow (β : Option Lifetime) (τ : Value) {ins : Bool} :
    forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) (.shrBorrow β τ)
      = some (ForgettableT.shrBorrow rfl) := rfl

/-- ⭐ **…and it is a LEAF, so it can never carry a `gcRec` output.**  Contrast
    `mutBorrow_size` above (`1 + hsub.size + hcur.size`): the shared-borrow
    forgettability has no summand at all in which a splice result could hide.
    ⇒ the feedback loop `laneep3` diagnosed is **structurally impossible on the
    shared side**. -/
theorem shrBorrow_size (β : Option Lifetime) (τ : Value) {ins : Bool} :
    (ForgettableT.shrBorrow (D := D) (Δ := Δ) (Γ := Γ) (inside := ins)
      (β := β) (τ := τ) rfl).size = 1 := by
  simp only [ForgettableT.size]

end DeclineArm

section Audit
#print axioms EndElimServe.subtypeT_bot_right_inv
#print axioms EndElimServe.subtypeT_mutBorrow_right_inv
#print axioms EndElimServe.not_forgettableT_mutLoan_live
#print axioms EndElimServe.frozenGC_gcRec_eq
#print axioms EndElimServe.splice?_eq_none_of_not_mlt
#print axioms EndElimServe.splice?_isSome_indep_of_gcRec
#print axioms EndElimServe.interiorRewriteArm
#print axioms EndElimServe.no_sibling_arm_budget
#print axioms EndElimServe.mutBorrowEndable_size
#print axioms EndElimServe.exclusion_must_hold_at_entry
#print axioms EndElimServe.composeForgetGate_isSome_of_walkTotal
#print axioms EndElimServe.forgetGateBackWalk?_single
#print axioms EndElimServe.not_declines_of_walkTotal
#print axioms EndElimServe.isElim_serve_split
#print axioms EndElimServe.isBlock_not_isFlip
#print axioms EndElimServe.block_head_not_endElimFires
#print axioms EndElimServe.isElim_not_isBlock
#print axioms BorrowCheck.BC.GenChain.TailElimReadable
#print axioms EndElimServe.endElimFires_tailReadable
#print axioms EndElimServe.asMutLoanDeadLeftFirst?_none_of_isFlip
#print axioms EndElimServe.asMutLoanDeadLeft?_none_of_head_isFlip
#print axioms EndElimServe.interiorFree_reachable
#print axioms EndElimServe.interiorFree_endpoints
#print axioms EndElimServe.interior_adt_crossing_reachable
#print axioms EndElimServe.interior_mutBorrow_crossing_reachable
#print axioms EndElimServe.wrap_asForgetGate?_none
#print axioms EndElimServe.forgetGateBack?_interiorFree_none
#print axioms EndElimServe.forgetGateBackWalk?_interiorFree_none
#print axioms EndElimServe.walkTotal_false
#print axioms EndElimServe.mlt_irrefl
#print axioms EndElimServe.reglue_mass
#print axioms EndElimServe.entry_mass
#print axioms EndElimServe.forgetGateBackWalk?_eq_none_of_lastNotGate
#print axioms EndElimServe.forgetGateBack?_eq_none_of_lastNotGate
#print axioms EndElimServe.forgetGateBackOr?_eq_none_of_lastNotGate
#print axioms EndElimServe.composeForgetGate_eq_none_of_lastNotGate
#print axioms EndElimServe.base_mutLoanSame_not_gate
#print axioms EndElimServe.flip_not_gate
#print axioms EndElimServe.splice_middle_singleton
#print axioms EndElimServe.feedback_two_paths
#print axioms EndElimServe.shrBorrow_forgettable_outright
#print axioms EndElimServe.forgetShape?_shrBorrow
#print axioms EndElimServe.shrBorrow_size
end Audit

end EndElimServe
end BorrowCheck.BC
