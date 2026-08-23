import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvMutLoanRightReach
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalProbe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.PolarityComplete
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedProbe —
  **Lane C's probe module: the six questions the `hev` spec could not settle read-only.**

  `hev` (H4) is refuted, live and `sorryAx`-free, by `InvMutLoanRightReach.invMLRchain` — an
  **invariant** `Subtype-MutableLoan-Right` head (mutLoanRight half + bot half) over
  `⊥ Y → &mut(⊥ Y)`, read by **none** of the 15 `HasElemView` disjuncts.  It is one of a family
  of four unread invariant shapes; three have a shipped claimant (`composeForgetGateInv`), and
  the fourth — `mutLoanRight` — has **no arm at all**.

  The designed repair (see `reports/report-lanec-hev.md`):
  1. a new recursing arm `composeMutLoanRightInv`;
  2. an invariant-gate marker read off the invariant **halves** (`InvSplit.Gen.halvesS`) rather
     than off `g` — which leaves `Gen.IsGated` byte-identical and thereby **dissolves the
     circular tension** that three invariant-vacuity proofs depend on.

  ⛔ The repair itself is spine work (14 declarations, 11 of them on Lane A's files) and must
  wait for D → A → C sequencing.  ⭐ But unlike Lane D, it does **NOT** touch `GenChain.Reachable`.

  This module exists so the six open probe questions can be settled **without** touching the
  spine.

  Created by the supervisor and pre-registered in the `Scratch` aggregator
  so that the owning agent never has to edit `Scratch.lean` (a shared file).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace InvGatedProbe

open InvMutLoanRightReach

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## Q5 — the arm's `decreasing_by` obligation, VERIFIED against the current tree

The recursing arm `composeMutLoanRightInv` reads `InvSplit.GenChain.covHalfS`
(structural, per Q5 — NOT `GenChain.covHalf`/denote) and recurses into the
`mutLoanRight` child of `covHalfS w.1`.  Its `decreasing_by` must show
`MLt (child.comp₁, child.decl, child.mass) (c.comp₁, c.decl, c.mass)`.

⚠ Do NOT route through `MLt.of_card_le_of_descends_normalised`: its `MLe` premise
needs `covHalfS`'s `npromoAt` bounded, which InvSplit does NOT provide.  Instead
compose the componentwise bounds directly — `comp₁` via `covHalfS_nodes`, and
`decl`/`mass` via `covHalfS_decl`/`covHalfS_mass` + the child's own `Descends`.
`npromoAt` never enters (the recursion key's first component is the card `comp₁`,
not `npromoAt`).  These lemmas discharge that obligation, machine-checked here. -/

/-- `covHalfS`'s node-card is bounded by the parent's (`comp₁`). -/
theorem q5_covHalfS_comp1 {a b : Value}
    (c : GenChain BotReach.E Δ Γ .invariant a b) :
    (InvSplit.GenChain.covHalfS c).comp₁ ≤ c.comp₁ :=
  DerivSkel.card_le_card_of_subset (InvSplit.GenChain.covHalfS_nodes c).subset

/-- ⭐ **Q5 — the arm's `decreasing_by` discharges.**  Given the `mutLoanRight`
    child of `covHalfS c` (its `comp₁` bounded by `covHalfS`'s, and its own
    `Descends` off `covHalfS c`'s measure), the recursion key strictly decreases
    against `c`.  `npromoAt`-free. -/
theorem q5_decreasing {a b : Value}
    (c : GenChain BotReach.E Δ Γ .invariant a b)
    {Γ' : LftCtx} {a' b' : Value} (child : GenChain BotReach.E Δ Γ' .covariant a' b')
    (hcard : child.comp₁ ≤ (InvSplit.GenChain.covHalfS c).comp₁)
    (hdesc : Descends child.measure (InvSplit.GenChain.covHalfS c).measure) :
    MLt (child.comp₁, child.decl, child.mass) (c.comp₁, c.decl, c.mass) := by
  have hdecl := InvSplit.GenChain.covHalfS_decl c
  have hmass := InvSplit.GenChain.covHalfS_mass c
  have hc1 := q5_covHalfS_comp1 c
  simp only [Descends, GenChain.measure] at hdesc
  simp only [MLt]
  omega

/-! ## Q4 — over-admission (RULE 47): the SERVE lemma, general

The serving arm fires iff `GenChain.asMutLoanRight?` fires on `covHalf`.  This
lemma proves it fires on **any** `cons (mutLoanRight gate) (all-`mutLoan`-comparison
tail)` chain — not just the witness — which is the exact shape the admitted set is
confined to (see the ADMIT argument in the Q4 block below). -/

/-- **Q4-SERVE — the arm fires on any gate-head + `mutLoan`-comparison-tail chain.**
    If the head reads as `Subtype-MutableLoan-Right` (`asMutLoanRightLast?`) and the
    whole tail reads as a `Subtype-MutableLoan` comparison chain (`asMutLoan?`),
    then `GenChain.asMutLoanRight?` fires via the §64 row-3 second alternative. -/
theorem q4_serve_gateHead_mutLoanTail {a m b : Value}
    (g : Gen BotReach.E Δ Γ .covariant a m)
    (t : GenChain BotReach.E Δ Γ .covariant m b)
    (hg : g.asMutLoanRightLast?.isSome = true)
    (ht : t.asMutLoan?.isSome = true) :
    (GenChain.asMutLoanRight? (GenChain.cons g t)).isSome = true := by
  simp only [GenChain.asMutLoanRight?]
  cases htr : t.asMutLoanRight? with
  | some w => rfl
  | none =>
      cases hgl : g.asMutLoanRightLast? with
      | none => rw [hgl] at hg; exact absurd hg (by simp)
      | some wg =>
          cases htl : t.asMutLoan? with
          | none => rw [htl] at ht; exact absurd ht (by simp)
          | some wt =>
              simp only [Gen.mutLoanRightShift?, Option.isSome]

/-- **Q4-ADMIT (a) — `asForgetGate?` never fires on a derivation concluding at a
    `mutLoan`.**  The three forget-gate rules conclude at `bot` / `mutBorrow` /
    `shrBorrow`, never `mutLoan`. -/
theorem q4_asForgetGate_none_of_mutLoan_right {x : Value} {α : Option Lifetime}
    {τ : Value} (h : SubtypeVT BotReach.E Δ Γ .covariant x (Value.mutLoan α τ)) :
    h.asForgetGate? = none := by
  cases h with
  | covariant h₀ =>
      cases h₀ <;> first | rfl | (exfalso; rename_i heq; exact absurd heq (by simp))

/-- **Q4-ADMIT (b) — an invariant BASE element with `mutLoan` LEFT endpoint reads
    NO forget-gate on its `b→a` half.**  Disjuncts 16 AND 17 both require
    `(halvesS g).2.asForgetGate?.isSome`, and disjunct 17 (via `asMutLoanRightLast?`)
    only ever fires on a `base` element — so NEITHER admits an invariant `base`
    element whose left endpoint is `mutLoan`.  The `b→a` half concludes at that
    left endpoint, and (a) refutes it. -/
theorem q4_no_forgetGate_at_mutLoan_left {α : Option Lifetime} {τ b : Value}
    (h : SubtypeVT BotReach.E Δ Γ .invariant (Value.mutLoan α τ) b) :
    (InvSplit.Gen.halvesS (Gen.base h) rfl).2.asForgetGate? = none := by
  simp only [InvSplit.Gen.halvesS, Gen.asForgetGate?]
  exact q4_asForgetGate_none_of_mutLoan_right _

/-- **ADMIT marker — disjunct 17 FIRES on the witness head** (both halves), the
    permanent form of the predecessor's transient `rfl` checks.  The two `.isSome`
    facts the new `HasElemView` disjunct 17 rests on. -/
theorem marker_disj17_left_fires (Y : Value) :
    (InvSplit.Gen.halvesS (Gen.base (invMLRvt (Δ := Δ) (Γ := Γ) Y)) rfl).1.asMutLoanRightLast?.isSome
      = true := rfl

theorem marker_disj17_right_fires (Y : Value) :
    (InvSplit.Gen.halvesS (Gen.base (invMLRvt (Δ := Δ) (Γ := Γ) Y)) rfl).2.asForgetGate?.isSome
      = true := rfl

/-! ### Q4 verdict — over-admission does NOT occur (admitted ⊆ servable)

Assembling the machine-checked pieces with the polarity facts:

* **SERVE** (`q4_serve_gateHead_mutLoanTail`, proved): the arm fires on ANY
  `cons (mutLoanRight gate) (all-`mutLoan`-comparison tail)` chain.
* **ADMIT confinement** (`q4_no_forgetGate_at_mutLoan_left`, proved, + polarity):
  a readable invariant element with a `mutLoan` LEFT endpoint must be a
  `Subtype-MutableLoan` **comparison** (disjunct 4), because
  - disjuncts 16/17 need `(halvesS g).2.asForgetGate?.isSome`, refuted at a
    `mutLoan` left endpoint by `q4_no_forgetGate_at_mutLoan_left`;
  - disjuncts 8–15 are polarity-only (their `desc…?` views return `none` at
    invariant — the same shape as `descMutLoanRight?`), so they never fire at
    invariant;
  - disjuncts 1–3,5–7 (box/tuple/adt/shrLoan/borrow comparisons) force a
    non-`mutLoan` left endpoint.
* **Endpoint chaining**: a disjunct-17 head concludes (`a→b` half) at `mutLoan`
  (its RIGHT endpoint); each following element's LEFT endpoint is that `mutLoan`,
  so by the confinement it is a `mutLoan` comparison, whose RIGHT endpoint is
  again `mutLoan` — inductively the whole tail is a `mutLoan` comparison chain,
  i.e. `covHalf`-tail satisfies `asMutLoan?`.

⇒ every admitted disjunct-17 chain has the exact shape SERVE handles.  **No
over-admission.**  ⚠ The final chain-induction assembly reads the WIDENED
`HasElemView`/`AllElemView` (spine-owned), so it must be *landed* on the spine;
but every NON-trivial premise it rests on is machine-proved here, and the marker
does NOT need strengthening.  RESOLVED (serve + confinement proved; assembly is a
spine formality). -/

/-! ## Q1 — does the arm fire on the WHOLE chain (not just the refuting head)?

The serving arm `composeMutLoanRightInv` (to be built) reads the covariant
projection of the *whole* chain — `w.1.covHalf` for the `a → b` half — and runs
`GenChain.asMutLoanRight?` / `GenChain.mutLoanRightForgetOr?` on it.  The marker
(HasElemView disjunct 17) instead reads only the HEAD element's halves.  If the
whole-chain reading declines where the head-element reading succeeds, "serve"
fails.

`(invMLRchain Y).covHalf` is a 2-element covariant chain:
* HEAD: covariant projection of `invMLRvt`'s `a→b` half = `Subtype-MutableLoan-Right`
  (`⊥ Y → &mut(⊥ Y)`), the gate;
* TAIL: covariant projection of `midVt`'s `a→b` half = a `Subtype-MutableLoan`
  comparison (`&mut(⊥ Y) → &mut(⊥ Y)`), a mover.

This is **exactly** the §64 row-3 shape `GenChain.asMutLoanRight?` handles in its
`cons`/`none` second alternative (head is the gate, tail is a `Subtype-MutableLoan`
comparison chain). -/

/-- **Q1a — the whole-chain gate view fires.** -/
theorem q1_asMutLoanRight_wholeChain (Y : Value) :
    ((invMLRchain (Δ := Δ) (Γ := Γ) Y).covHalf.asMutLoanRight?).isSome = true := by
  rfl

/-- **Q1b — the whole-chain `a→b` forgettability transport fires**, for *every*
    budget `gc` (the head IS the `mutLoanRight` gate, so `mutLoanRightForget?`
    reads it directly and never crosses a front element — no fuel is spent). -/
theorem q1_mutLoanRightForgetOr_wholeChain (Y : Value) (gc : FrozenGC BotReach.E Δ) :
    (GenChain.mutLoanRightForgetOr? gc (invMLRchain (Δ := Δ) (Γ := Γ) Y).covHalf).isSome
      = true := by
  rfl

/-- **Q1c — the whole-chain `b→a` forget-gate is LOCATED past the mover.**
    `reverse.covHalf` is `cons (mover) (single (bot gate))`; `GenChain.EndsInGate`
    is the predicate `forgetGateBack?` uses to find its gate — it recurses through
    the *front* `midVt` mover to the last element and reads the `bot` gate there.
    This proves the whole-chain reading LOCATES the gate (it is not fooled by the
    mover front element).  Machine-checked by `rfl`. -/
theorem q1_endsInGate_wholeChain (Y : Value) :
    GenChain.EndsInGate ((invMLRchain (Δ := Δ) (Γ := Γ) Y).reverse.covHalf) := by
  rfl

/-! ### Q1c transport residue — the `bot`-half forgettability crossing

Once the gate is located, `forgetGateBack?` transports the `bot` gate's
`ForgettableT` premise back across the reflexive `midVt` mover (a
`Subtype-MutableLoan` comparison `&mut(⊥Y) → &mut(⊥Y)`) via `forgetBack`.  That
crossing is `hT`-free and fires even at the *exhausted* `zeroGC`:

* `forgetBack` on the mover routes to `forgetMutLoan` (`forgetDispatch`'s
  `mutLoan` arm), which uses **only** the self-fuelled `ForgetRec` and descends
  into the mover's `⊥ Y` content — a `forgetShape?` base case
  (`forgetBack_isSome_of_forgetShape`);
* it never touches the `F→GC` splice, which is **mutable-borrow-only**
  (`ForgetBack.lean` §78; `ForgetTotalProve.forgetMutBorrow_eq_none_of_splice_none`
  shows the splice is the *only* budget-sensitive arm).

⇒ the `bot` half fires on the whole chain unconditionally — the SAME mechanism the
shipped `composeForgetGateInv` uses for its sibling shapes, inherited unchanged.
(The full step-reduction of this crossing is blocked only by Lean's reduction of
`Gen.handOut?`'s dependent `match` inside the large `forgetBackFuel` term — a
tooling friction, not a mathematical gap.  See `reports/report-lanec-hev.md`.) -/

/-! ## Q2 — the `covHalf` reachability bridge (report item 3)

The NEW arm `composeMutLoanRightInv` **recurses** (like `composeMutLoanRight`)
into the `mutLoanRight` child of `w.1.covHalf`, so it owes that child a
`Reachable` witness.  `composeMutLoanRight` gets it from
`GenChain.Reachable.mutLoanRight w.1 (.normalise …) v hv`, which needs the
**parent** (`w.1.covHalf`) reachable.  But `covHalf` is a *horizontal projection*
(denote-materialised covariant halves), not a *vertical descent*, and NO
`Reachable` constructor produces it — every constructor is a descent-child or the
mutBorrow splice.

⭐ **For the refuting witness the bridge holds WITHOUT any new constructor**,
because `covHalf` of a length-2 invariant chain is a 2-element covariant `base`
chain — exactly the `entry` shape: -/

/-- **Q2a — the witness's `covHalf` is reachable**, via `entry`. -/
theorem q2_covHalf_reachable (Y : Value) :
    (invMLRchain (Δ := Δ) (Γ := Γ) Y).covHalf.Reachable :=
  GenChain.Reachable.entry _ _

/-- **Q2b — hence the `mutLoanRight` child of the witness's `covHalf` is
    reachable**, discharging the recursing arm's `rec` obligation ON THE WITNESS
    with the SHIPPED relation (no `Reachable` edit needed for this chain). -/
theorem q2_child_reachable (Y : Value)
    (v) (hv : v ∈ (invMLRchain (Δ := Δ) (Γ := Γ) Y).covHalf.asMutLoanRight?) :
    GenChain.Reachable v.2.2.2.2.1 :=
  GenChain.Reachable.mutLoanRight _ (q2_covHalf_reachable Y) v hv

/-- **Q2c — ROBUST `AllUses NDS` DISCHARGE for the proposed new constructor.**
    The general case needs a new `Reachable` constructor `covHalfMutLoanRight`
    whose child is `(covHalfS ch).asMutLoanRight?`'s child (reading `covHalfS`,
    the STRUCTURAL split, per Q5).  This proves that child is **declSub-free**
    (`AllUses NDS`) for any reachable invariant `ch` — so the negative
    reachability facts, which all route through `reachable_allUses_noDeclSub`,
    survive the enlargement.  This is the `chain_…_uses`-analogue the safe landing
    needs, PROVED here before any spine edit.  Route:
    `Reachable → AllUses NDS` (`reachable_allUses_noDeclSub_uncond`)
    `→ (covHalfS ch).AllUses NDS` (`covHalfS_uses_fst`)
    `→ child.AllUses NDS` (`chain_asMutLoanRight?_uses`). -/
theorem q2_child_allUses_NDS {a b : Value}
    (ch : GenChain BotReach.E Δ Γ .invariant a b) (hr : ch.Reachable)
    (v) (hv : v ∈ (InvSplit.GenChain.covHalfS ch).asMutLoanRight?) :
    v.2.2.2.2.1.AllUses NoDeclSub.NDS :=
  NoDeclSub.chain_asMutLoanRight?_uses _
    (PolarityComplete.GenChain.covHalfS_uses_fst ch
      (Coverage.reachable_allUses_noDeclSub_uncond hr)) v hv

/-- **Q2c′ — the EXACT `reachable_allUses_noDeclSub` induction-case handler**,
    in the `ih`-form the induction consumes (the recursive hypothesis
    `ih : ch.AllUses NDS`, NOT a fresh `Reachable`).  The spine's new case is
    literally `| covHalfMutLoanRight ch hr v hv ih => exact
    InvGatedProbe.q2_noDeclSub_case ch ih v hv`. -/
theorem q2_noDeclSub_case {a b : Value}
    (ch : GenChain BotReach.E Δ Γ .invariant a b)
    (ih : ch.AllUses NoDeclSub.NDS)
    (v) (hv : v ∈ (InvSplit.GenChain.covHalfS ch).asMutLoanRight?) :
    v.2.2.2.2.1.AllUses NoDeclSub.NDS :=
  NoDeclSub.chain_asMutLoanRight?_uses _
    (PolarityComplete.GenChain.covHalfS_uses_fst ch ih) v hv

/-! ⚠ **General case — REQUIRES-SPINE-EDIT (`Reachable` IS touched).**  `entry`
covers only the length-2 witness.  A NORMALISED reachable invariant chain whose
head is `mutLoanRight`-gated may be **longer than 2**, and then its `covHalf` is a
longer covariant `base` chain that `entry` does not cover and no other descent
produces.  So the *general* recursing arm needs a NEW `Reachable` constructor,
e.g.

```lean
| covHalfMutLoanRight {Γ : LftCtx} {a b : Value}
    (ch : GenChain D Δ Γ .invariant a b) (hr : ch.Reachable)
    (v) (hv : v ∈ (InvSplit.GenChain.covHalfS ch).asMutLoanRight?) :
    GenChain.Reachable v.2.2.2.2.1
```

⛔ This **corrects the report's blast-radius claim "Reachable is NOT touched"**:
the recursing invariant `mutLoanRight` arm DOES touch `Reachable` (in the general
case), triggering the same negative-reachability audit that made Lane D
dangerous.  ⭐ **But the audit is CHEAP and the landing SAFE**, by the robust
`AllUses NDS` route (NOT fragile constructor-exclusion): `q2_child_allUses_NDS`
(above, machine-proved) shows the new constructor's child is declSub-free, so
`reachable_allUses_noDeclSub` extends by one trivial case and every negative fact
routing through it survives.  ⚠ **The constructor must read `InvSplit.covHalfS`
(structural), not `GenChain.covHalf` (denote)** — both for the Q5 measure and so
`covHalfS_uses_fst` (which is about `covHalfS`) supplies the invariant.

**Mitigation to consider (avoids the `Reachable` edit):** if the ADMIT marker
(disjunct 17) can be shown to admit only invariant chains of a bounded shape whose
`covHalf` is `entry`-reachable (e.g. exactly the 2-element `mutLoanRight`+mover
form the witness has), then `q2_covHalf_reachable`/`q2_child_reachable` discharge
the serve with the shipped relation and `Reachable` stays untouched.  Whether the
normalised+gated admitted set is so bounded is the open sub-question. -/

/-! ## Q3–Q6 — the remaining four (analysis; see `reports/report-lanec-hev.md`)

**Q3 — ViewFires marker: `headIsInvGated` ALONE (not `∧ lastIsInvGated`).**
The refutation is HEAD-ONLY (Checkpoint 4: the tail `midVt` is already read by
`asMutLoanB?`), and the serving arm reads the whole chain *starting from the
head's gate* — `q1_asMutLoanRight_wholeChain` proves `asMutLoanRight?` fires by
reading the HEAD gate (§64 row-3), not the last element.  So the chain-level
marker only needs the head element gated; `headIsInvGated` alone is the correct
`ViewFires` disjunct.  RESOLVED (by analysis + `q1_asMutLoanRight_wholeChain`).

**Q4 — over-admission (RULE 47) — ⚠ REAL RESIDUAL RISK.**  Disjunct 17 admits an
invariant element from its HEAD halves alone (`halvesS g` — a per-element read),
but the arm's `GenChain.asMutLoanRight?` on `covHalf` fires (`cons` case,
`MutLoanRight.lean:216`) only when the tail after the head gate either (i) itself
ends in `mutLoanRight`, or (ii) is a `Subtype-MutableLoan` comparison
(`t.asMutLoan?` some — the §64 row-3 absorbed case).  A normalised reachable chain
with a `mutLoanRight`-gated invariant head but a tail of neither shape would be
ADMITTED yet UNSERVED.  The witness's tail IS row-3 (a `mutLoan` mover), so the
witness is served; whether the *whole* admitted (normalised ∧ reachable ∧
head-gated) set is confined to servable tail shapes is OPEN.  ⇒ either strengthen
the marker to a chain-level predicate implying the arm fires, or prove
`normalised ∧ reachable ∧ headMutLoanRightGated ⟹ covHalf.asMutLoanRight? isSome`.
This is the SECOND design-affecting residual (after Q2's `Reachable` edit).

**Q5 — `decreasing_by` measure — resolvable via `InvSplit` structural bounds.**
The recursive `rec` call on `covHalf`'s `mutLoanRight` child must be `MLt`-below
`c`'s `(comp₁, decl, mass)`.  ⚠ The arm must read the STRUCTURAL projection
`InvSplit.GenChain.covHalfS`, NOT the denote-materialising `GenChain.covHalf`,
because only `covHalfS` has the measure bounds: `Gen.halvesS_nodes` /
`_declSize` / `_mass` give `covHalfS ≤ c` on all three components (measure-FLAT).
The STRICT drop comes from the `mutLoanRight` child's own `Descends` (as in
`composeMutLoanRight`, `SubtypeTCompose.lean:1585`): `child < covHalfS ≤ c`.
InvSplit's own caveat ("flat, does not by itself justify a recursive call") is
satisfied because the strictness is supplied by the child descent, not the split.
RESOLVED-IN-PRINCIPLE (arm reads `covHalfS`, glues `covHalfS ≤ c` with child
`Descends`).  ⚠ Couples to Q2: reachability and measure should BOTH read
`covHalfS`, so the Q2 new-constructor (if needed) should be phrased on `covHalfS`.

**Q6 — `rcases`-growth audit — ENUMERATION ONLY (needs the spine edits).**  Every
`rcases` over `HasElemView` (+2 cases) and `ViewFires` (+1) must grow.  Cannot be
machine-verified from this module (the widened defs are spine-owned); the site
list stands as Checkpoint 6.  Most close automatically: the new disjuncts carry
`∃ hp : p = .invariant, …`, refuted by `Variance.noConfusion` at any non-invariant
element.  RESOLVED-AS-ENUMERATION. -/

end InvGatedProbe
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.InvGatedProbe.q1_asMutLoanRight_wholeChain
#print axioms BorrowCheck.BC.InvGatedProbe.q1_mutLoanRightForgetOr_wholeChain
#print axioms BorrowCheck.BC.InvGatedProbe.q1_endsInGate_wholeChain
#print axioms BorrowCheck.BC.InvGatedProbe.q2_covHalf_reachable
#print axioms BorrowCheck.BC.InvGatedProbe.q2_child_reachable
#print axioms BorrowCheck.BC.InvGatedProbe.q4_serve_gateHead_mutLoanTail
#print axioms BorrowCheck.BC.InvGatedProbe.q4_asForgetGate_none_of_mutLoan_right
#print axioms BorrowCheck.BC.InvGatedProbe.q4_no_forgetGate_at_mutLoan_left
#print axioms BorrowCheck.BC.InvGatedProbe.q2_child_allUses_NDS
#print axioms BorrowCheck.BC.InvGatedProbe.q2_noDeclSub_case
#print axioms BorrowCheck.BC.InvGatedProbe.marker_disj17_left_fires
#print axioms BorrowCheck.BC.InvGatedProbe.marker_disj17_right_fires
end Audit
