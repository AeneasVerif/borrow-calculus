/-
  Scratch.TwentiethView — ⭐⭐⭐ THE TWENTIETH VIEW: the arm with its **real**
  residue, and the first genuine elimination inside it.

  ## Why this module exists

  `Scratch/TheArm.lean` states the fall-through obligation with the residue left
  **abstract**:

  ```lean
  def MissingArm (hResidue : ∀ {D Δ Γ p a b}, GenChain D Δ Γ p a b → Prop) : Type
  ```

  ⛔ **That parameter cannot be instantiated with the real residue.**  The actual
  decline condition is `DeclineSpec.AllArmsDecline`, whose conjuncts are

  ```lean
  composeBox hwa hwb c hr hf w rec = none ∧ …
  ```

  — a predicate of **`hD`, `hwa`, `hwb`, `c`, `hr`, `hf`, `w` and `rec`**, not of
  the normalised chain alone.  A `GenChain D Δ Γ p a b → Prop` has nowhere to put
  seven of those eight arguments.  ⇒ ⭐ **`MissingArm` is under-specified at the
  one place where the specification is load-bearing**, and `hResidue := fun _ =>
  True` (the unconditional arm) is the only instantiation its shape admits.

  `TwentiethView.Arm` below is the corrected statement: the fall-through's type with
  the residue taken **verbatim from the dispatch**.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec
import BorrowCheck.BC.Proofs.Transitivity.Scratch.UnfGate5
import BorrowCheck.BC.Proofs.Transitivity.Scratch.CovBaseResidue
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FlipFrontGap

namespace BorrowCheck.BC
namespace TwentiethView

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-! ## §1 — THE ARM, WITH ITS REAL RESIDUE -/

/-- ⭐⭐⭐ **`composeFuel`'s cascade fall-through, with the residue taken from the
    dispatch itself.**

    Compare `TheArm.MissingArm`: this differs in exactly one place, and it is the
    place that matters.  Where `MissingArm` writes `hResidue c'` for an abstract
    `hResidue`, this writes `DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec`
    — the nineteen `= none` conjuncts, each at the arm's own argument list.

    ⭐ Note also that `w : Normalised c` is carried as **one** binder rather than
    unpacked into seven: `composeBox` and its eighteen siblings take `w` itself,
    so an unpacked form is not applicable to them. -/
def Arm : Type :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec →
    SubtypeVT D Δ Γ p a b

/-! ## §2 — READING THE FOURTH CONJUNCT

`composeField` is dispatch position **4**, so its decline is `.2.2.2.1` of
`AllArmsDecline`.  Named, because a positional projection into a nineteen-fold
conjunction is exactly the kind of citation that goes stale silently. -/

/-- The `composeField` conjunct of a decline. -/
theorem composeField_eq_none_of_decline {hD : D.WellFormed}
    {hwa : a.WellFormed D Δ} {hwb : b.WellFormed D Δ}
    {c : GenChain D Δ Γ p a b} {hr : c.Reachable} {hf : c.Fresh}
    {w : Normalised c} {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (h : DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec) :
    composeField hD hwa hwb c hr hf w rec = none :=
  h.2.2.2.1

/-! ## §3 — THE HEADER GUARD IS SUBSUMED

`composeHeader`'s first `match` is on `GenChain.asAdtHeader? w.1`, so a firing
`composeHeader` already witnesses a firing header view.  ⇒ the `hhdr` hypothesis
of `UnfGate4.composeField_isSome_of_entry_allBase` is **not** an independent
obligation. -/

/-- **A firing `composeHeader` witnesses a firing header view.** -/
theorem asAdtHeader?_isSome_of_composeHeader {hwa : a.WellFormed D Δ}
    {hwb : b.WellFormed D Δ} {c : GenChain D Δ Γ p a b} {hr : c.Reachable}
    {hf : c.Fresh} {w : Normalised c}
    {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (h : (composeHeader hwa hwb c hr hf w rec).isSome = true) :
    (GenChain.asAdtHeader? w.1).isSome = true := by
  simp only [composeHeader] at h
  split at h
  · exact absurd h (by simp)
  · next hd heq => rw [heq]; rfl

/-! ## §4 — ⭐⭐⭐ THE FIRST ELIMINATION INSIDE THE ARM

`UnfGate4.composeField_isSome_of_entry_allBase` says: at `covariant`, on an
all-`base` **entry** chain whose header view fires, whose `composeHeader` fires,
and whose endpoints are not **both** folded ADTs, `composeField` **fires**.

⇒ ⭐ a decline witness cannot have all four.  The fourth conjunct of
`AllArmsDecline` says `composeField … = none`, and the header guard is subsumed
by §3.  ⇒ **the slice is empty**, and what survives is exactly two named
conditions. -/

/-- ⭐⭐ **The covariant all-`base` slice of the residue, eliminated.**

    ⛔ Read what this is: *not* a claim that the residue is empty, and *not* a
    measure fact.  It is the statement that a decline witness at `covariant` on
    an all-`base` entry chain must satisfy **one of two named conditions** — its
    header view must fail to compose, or **both** its endpoints must already be
    folded ADTs.  Every other covariant all-`base` state is impossible. -/
theorem residue_covariant_allBase {a b : Value} {hD : D.WellFormed}
    {hwa : a.WellFormed D Δ} {hwb : b.WellFormed D Δ}
    {c : GenChain D Δ Γ Variance.covariant a b} {hr : c.Reachable} {hf : c.Fresh}
    {w : Normalised c} {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (hdec : DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec)
    (hallBase : c.AllUses GenKinds.allBase) :
    composeHeader hwa hwb c hr hf w rec = none ∨
      ((∃ T αs τs, a = Value.adt T αs τs) ∧
       (∃ T αs τs, b = Value.adt T αs τs)) := by
  by_cases hnf : ((∃ T αs τs, a = Value.adt T αs τs) ∧
      (∃ T αs τs, b = Value.adt T αs τs))
  · exact Or.inr hnf
  refine Or.inl ?_
  by_contra hch
  have hchs : (composeHeader hwa hwb c hr hf w rec).isSome = true := by
    cases hh : composeHeader hwa hwb c hr hf w rec with
    | none => exact absurd hh hch
    | some _ => rfl
  have hfire := UnfGate4.composeField_isSome_of_entry_allBase hD hwa hwb c hr hf
    w rec hallBase (asAdtHeader?_isSome_of_composeHeader hchs) hchs hnf
  rw [composeField_eq_none_of_decline hdec] at hfire
  simp at hfire

/-- ⭐⭐ **The contravariant all-`base` slice of the residue, eliminated.**  The
    exact mirror, over `UnfGate4.composeField_isSome_of_entry_allBase_contra`. -/
theorem residue_contravariant_allBase {a b : Value} {hD : D.WellFormed}
    {hwa : a.WellFormed D Δ} {hwb : b.WellFormed D Δ}
    {c : GenChain D Δ Γ Variance.contravariant a b} {hr : c.Reachable}
    {hf : c.Fresh} {w : Normalised c}
    {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (hdec : DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec)
    (hallBase : c.AllUses GenKinds.allBase) :
    composeHeader hwa hwb c hr hf w rec = none ∨
      ((∃ T αs τs, a = Value.adt T αs τs) ∧
       (∃ T αs τs, b = Value.adt T αs τs)) := by
  by_cases hnf : ((∃ T αs τs, a = Value.adt T αs τs) ∧
      (∃ T αs τs, b = Value.adt T αs τs))
  · exact Or.inr hnf
  refine Or.inl ?_
  by_contra hch
  have hchs : (composeHeader hwa hwb c hr hf w rec).isSome = true := by
    cases hh : composeHeader hwa hwb c hr hf w rec with
    | none => exact absurd hh hch
    | some _ => rfl
  have hfire := UnfGate4.composeField_isSome_of_entry_allBase_contra hD hwa hwb
    c hr hf w rec hallBase (asAdtHeader?_isSome_of_composeHeader hchs) hchs hnf
  rw [composeField_eq_none_of_decline hdec] at hfire
  simp at hfire

/-! ## §5 — ⭐⭐⭐ THE SECOND ELIMINATION: THE FOLDED-ENDPOINT DISJUNCT DIES TOO

`composeAdt` is, since §61.1 of the host, **`composeHeader` plus the endpoint
test** and nothing else (`SubtypeTCompose.lean`, verbatim):

```lean
  match composeHeader hwa hwb c hr hf w rec with
  | none => none
  | some hdo =>
      @dite _ (a = Value.adt hdo.T hdo.αs hdo.τs ∧
          b = Value.adt hdo.T hdo.αs' hdo.τs') …
```

⭐ And that test is **implied** by "both endpoints are folded ADTs": `hdo.ha`
is `a.HasAdtArgs hdo.T hdo.αs hdo.τs`, i.e. `a = .adt … ∨ ∃ n υs, a = .cons …`,
and a folded `a` kills the second disjunct.  ⇒ a decline cannot have a firing
`composeHeader` and two folded endpoints. -/

/-- A folded endpoint pins its `HasAdtArgs` view to the `adt` disjunct. -/
theorem eq_adt_of_hasAdtArgs {v : Value} {T T₀ : String}
    {αs βs : List (Option Lifetime)} {τs σs : List Value}
    (h : v.HasAdtArgs T αs τs) (hv : v = Value.adt T₀ βs σs) :
    v = Value.adt T αs τs := by
  rcases h with h | ⟨n, υs, h⟩
  · exact h
  · rw [hv] at h; simp at h

/-- ⭐ **`composeAdt` fires whenever `composeHeader` does and both endpoints are
    folded.**  No measure, no polarity, no `AllBase`: this is the endpoint test
    and nothing else. -/
theorem composeAdt_isSome_of_folded {a b : Value} {hwa : a.WellFormed D Δ}
    {hwb : b.WellFormed D Δ} {c : GenChain D Δ Γ p a b} {hr : c.Reachable}
    {hf : c.Fresh} {w : Normalised c}
    {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    {hdo : AdtHeaderOut D Δ Γ p a b}
    (hch : composeHeader hwa hwb c hr hf w rec = some hdo)
    (ha : ∃ T βs σs, a = Value.adt T βs σs)
    (hb : ∃ T βs σs, b = Value.adt T βs σs) :
    (composeAdt hwa hwb c hr hf w rec).isSome = true := by
  obtain ⟨_, _, _, ha'⟩ := ha
  obtain ⟨_, _, _, hb'⟩ := hb
  simp only [composeAdt, hch]
  rw [dif_pos ⟨eq_adt_of_hasAdtArgs hdo.ha ha',
    eq_adt_of_hasAdtArgs hdo.hb hb'⟩]
  rfl

/-- The `composeAdt` conjunct of a decline. -/
theorem composeAdt_eq_none_of_decline {hD : D.WellFormed}
    {hwa : a.WellFormed D Δ} {hwb : b.WellFormed D Δ}
    {c : GenChain D Δ Γ p a b} {hr : c.Reachable} {hf : c.Fresh}
    {w : Normalised c} {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (h : DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec) :
    composeAdt hwa hwb c hr hf w rec = none :=
  h.2.2.1

/-- ⭐⭐⭐ **THE EXCLUSION IS SUPPLIED BY DISPATCH POSITION 3.**

    `composeField`'s guard `dite` is consulted **only** when its own first
    `match` passes, i.e. when `composeHeader … = some hdo`
    (`SubtypeTCompose.lean`, `composeField`, verbatim:
    `match composeHeader hwa hwb c hr hf w rec with | none => none | some hdo =>`).
    `composeAdt` is tried **before** `composeField` in `composeFuel`'s cascade
    (positions 3 and 4) and calls `composeHeader` on **the same arguments**, so
    its `none` is a live fact at the guard.

    ⇒ ⭐ the hypothesis `hnf : ¬ both-endpoints-folded` — the one
    `UnfGate3.gate3_guard_of_allBase` discharges by `exact absurd hend hnf` — is
    **derived at the guard site, not assumed there.**  ⛔ This is *not* a claim
    about `gate3_of_allBase` as a standalone theorem about chains; see §9. -/
theorem not_both_folded_at_field_guard {a b : Value} {hwa : a.WellFormed D Δ}
    {hwb : b.WellFormed D Δ} {c : GenChain D Δ Γ p a b} {hr : c.Reachable}
    {hf : c.Fresh} {w : Normalised c}
    {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    {hdo : AdtHeaderOut D Δ Γ p a b}
    (hadt : composeAdt hwa hwb c hr hf w rec = none)
    (hch : composeHeader hwa hwb c hr hf w rec = some hdo) :
    ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
       (∃ T αs τs, b = Value.adt T αs τs)) := by
  intro hfold
  have hfire := composeAdt_isSome_of_folded hch hfold.1 hfold.2
  rw [hadt] at hfire
  simp at hfire

/-- ⭐⭐ **A decline with a firing `composeHeader` has an unfolded endpoint.**

    ⭐ Note which conjunct is used: **only** `composeAdt … = none`.  The other
    eighteen are irrelevant, and that is the content — see §9. -/
theorem not_both_folded_of_decline {a b : Value} {hD : D.WellFormed}
    {hwa : a.WellFormed D Δ} {hwb : b.WellFormed D Δ}
    {c : GenChain D Δ Γ p a b} {hr : c.Reachable} {hf : c.Fresh}
    {w : Normalised c} {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (hdec : DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec)
    (hch : composeHeader hwa hwb c hr hf w rec ≠ none) :
    ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
       (∃ T αs τs, b = Value.adt T αs τs)) := by
  intro hfold
  cases hh : composeHeader hwa hwb c hr hf w rec with
  | none => exact hch hh
  | some hdo =>
      exact not_both_folded_at_field_guard
        (composeAdt_eq_none_of_decline hdec) hh hfold

/-! ## §6 — ⭐⭐⭐ THE TWO ELIMINATIONS COMPOSE: **ONE** CONDITION SURVIVES -/

/-- ⭐⭐⭐ **The covariant all-`base` residue, in one condition.**

    Combining §4 and §5: at `covariant`, on an all-`base` entry chain, a decline
    witness must have `composeHeader hwa hwb c hr hf w rec = none`.  There is no
    second disjunct left. -/
theorem composeHeader_eq_none_of_decline_covariant {a b : Value}
    {hD : D.WellFormed} {hwa : a.WellFormed D Δ} {hwb : b.WellFormed D Δ}
    {c : GenChain D Δ Γ Variance.covariant a b} {hr : c.Reachable}
    {hf : c.Fresh} {w : Normalised c}
    {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (hdec : DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec)
    (hallBase : c.AllUses GenKinds.allBase) :
    composeHeader hwa hwb c hr hf w rec = none := by
  rcases residue_covariant_allBase hdec hallBase with h | hfold
  · exact h
  by_contra hch
  exact not_both_folded_of_decline hdec hch hfold

/-- ⭐⭐⭐ The contravariant mirror. -/
theorem composeHeader_eq_none_of_decline_contravariant {a b : Value}
    {hD : D.WellFormed} {hwa : a.WellFormed D Δ} {hwb : b.WellFormed D Δ}
    {c : GenChain D Δ Γ Variance.contravariant a b} {hr : c.Reachable}
    {hf : c.Fresh} {w : Normalised c}
    {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (hdec : DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec)
    (hallBase : c.AllUses GenKinds.allBase) :
    composeHeader hwa hwb c hr hf w rec = none := by
  rcases residue_contravariant_allBase hdec hallBase with h | hfold
  · exact h
  by_contra hch
  exact not_both_folded_of_decline hdec hch hfold

/-! ## §7 — ⭐ NAMING WHAT SURVIVES: THE HEADER DICHOTOMY

`composeHeader`'s `.inl` branch — the one taken when the header chain normalises
to a **single** element — returns `some` unconditionally (`hdr := g.1.denote`, no
recursive call, no guard).  ⇒ a `none` can only come from the header view itself
failing, or from the header chain **not** collapsing. -/

/-- ⭐⭐ **The two ways `composeHeader` can decline.**  Either the ADT header view
    does not fire on the normalised chain at all, or it fires and the header
    chain still has more than one element after its own normalisation — the
    `.inl` branch is unconditional, so nothing else can produce `none`. -/
theorem header_dichotomy_of_composeHeader_none {a b : Value}
    {hwa : a.WellFormed D Δ} {hwb : b.WellFormed D Δ}
    {c : GenChain D Δ Γ p a b} {hr : c.Reachable} {hf : c.Fresh}
    {w : Normalised c} {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (hch : composeHeader hwa hwb c hr hf w rec = none) :
    GenChain.asAdtHeader? w.1 = none ∨
      ∃ hd, GenChain.asAdtHeader? w.1 = some hd ∧
        ∃ wn, GenChain.normaliseFullFlip (hd.hdr.decl + 1) hd.hdr
          (Nat.lt_succ_self _) = PSum.inr wn := by
  simp only [composeHeader] at hch
  split at hch
  · next heq => exact Or.inl heq
  · next hd heq =>
      split at hch
      · exact absurd hch (by simp)
      · next wn heq2 => exact Or.inr ⟨hd, heq, wn, heq2⟩

/-! ## §8 — ⭐⭐⭐ THE RESIDUE AS A TYPE: THE VIEW SPLITS IN TWO, AND THE
    EXCLUSION IS **DISCHARGED, NOT ASSUMED**

⛔ **The shape this project has been burned by** is an arm that elaborates
because it carries a hypothesis nothing can satisfy.  So the exclusion
`¬ both-endpoints-folded` is **not** written into `Arm`.  Instead `Arm` is split
along `composeHeader`, and the exclusion appears only in the branch where §7's
`not_both_folded_at_field_guard` **proves** it.

⭐ Consequence, and it is the point: supplying `ArmHeaderFires` is **no harder**
than supplying the unrestricted header-firing arm, because its extra hypothesis
is derivable at that site from the preceding cascade arm. -/

/-- ⭐ **Branch A — the header view fires.**  The exclusion is a *given*, and
    `arm_of_parts` supplies it from `composeAdt … = none`; a lane discharging
    this branch never has to assume it. -/
def ArmHeaderFires : Type :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hdo : AdtHeaderOut D Δ Γ p a b),
    DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec →
    composeHeader hwa hwb c hr hf w rec = some hdo →
    ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
       (∃ T αs τs, b = Value.adt T αs τs)) →
    SubtypeVT D Δ Γ p a b

/-- ⛔ **Branch B — the header view does not compose.**  ⚠ **This is where the
    both-endpoints-folded chains actually land**, and it carries **no** exclusion:
    a chain with two folded ADT endpoints and `composeHeader = none` is a real
    residue state, and `composeField`'s guard is never consulted on it (its first
    `match` already answered `none`).  ⇒ the gate-3 trichotomy is not the reason
    such a state declines; §7's dichotomy is. -/
def ArmHeaderless : Type :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec →
    composeHeader hwa hwb c hr hf w rec = none →
    SubtypeVT D Δ Γ p a b

/-- ⭐⭐⭐ **The split is exact: the two branches suffice for the whole arm.**

    ⛔ Read what makes this non-trivial: branch A's exclusion is **supplied here**
    by `not_both_folded_at_field_guard`, from the decline's `composeAdt` conjunct
    alone.  A reader who assumed the exclusion instead would have written the
    same type and proved strictly less. -/
noncomputable def arm_of_parts (h₁ : ArmHeaderFires) (h₂ : ArmHeaderless) :
    Arm := by
  intro D Δ Γ p a b hD hwa hwb c hr hf w rec hdec
  cases hh : composeHeader hwa hwb c hr hf w rec with
  | none => exact h₂ hD hwa hwb c hr hf w rec hdec hh
  | some hdo =>
      exact h₁ hD hwa hwb c hr hf w rec hdo hdec hh
        (not_both_folded_at_field_guard
          (composeAdt_eq_none_of_decline hdec) hh)

/-! ## §9 — ⚠⚠ WHAT THIS DOES **NOT** SAY ABOUT `gate3_of_allBase`

⛔ **Not claimed:** that `gate3_of_allBase`'s third disjunct is discharged.  As a
statement **about chains** it is not, and §7 does not touch it.

⭐ **Claimed, and proved:** that the third disjunct is not reachable **at the one
site where the guard is consulted.**  Precisely — for any state whatever:

* if `composeHeader … = some hdo` and both endpoints are folded, `composeAdt`
  **fires** (`composeAdt_isSome_of_folded`) and `composeFuel` returns at
  **dispatch position 3**, never evaluating `composeField`'s guard;
* if `composeHeader … = none`, `composeField` answers `none` at its **first**
  `match` and the guard is again never evaluated.

⇒ ⭐⭐ **`composeField`'s guard is never evaluated on a both-folded state.**
⛔ So neither of the two costly options is forced at this site: the exclusion is
**not** assumed as a chain hypothesis (which `HunfInvBaseAdt` shows would be
false), and **no** fourth measure component is needed, because no measure
obligation arises on a branch that is never taken.

⚠ ⛔ **The honest residue that both-folded endpoints DO leave** is branch B —
`composeHeader … = none` with two folded ADT endpoints.  That is a real state,
it is **not** excluded, and it is stated as `ArmHeaderless` above with no
hypothesis hiding it.  ⭐ **What would have to hold to close it:** by §7's
dichotomy, either `GenChain.asAdtHeader? w.1 = none` on a chain whose endpoints
are both folded ADTs — which needs the header view's own coverage — or the
header chain fails to collapse **and** `GenChain.asAdtArg? wn.1 = none` on a
normalised chain between two folded ADTs, which is the fact `composeAdt`'s own
docstring asserts informally: *"the only two rules that can conclude
`adt T α⃗ τ⃗ ≤ adt T α⃗' τ⃗'` are `Subtype-Adt` and `Subtype-Refl`"*, with the
reflexive ones dropped by normalisation.  ⛔ **That sentence is a docstring, not
a theorem** — nothing in the tree proves it, and proving it is what closes
branch B's ADT half.

## §10 — ⇒ THE STANDING LIST

A witness of `DeclineSpec.AllArmsDecline` must satisfy one of:

1. **`p = Variance.invariant`** — a transcription; the missing element-level
   lemma now exists (`UnfGate5.consumesUnfold_invariant`) and the chain-level
   induction has to be re-run over it.
2. ⛔ **`¬ c.AllUses GenKinds.allBase`** — the entry chain carries a `subst`,
   `declSub`, `flip` or `both`.  ⛔ **This is the disjunct that defeats the
   view**, and it is self-supplying: `Gen.fieldBlock` (`Step/Adt.lean`) returns a
   `Gen.subst` and has a live call site through `Gen.adtBlockField` →
   `Gen.adtBlockFields?` → `Gen.asAdtField?` → `GenChain.Reachable.adtField`, so
   every firing `composeField` step re-supplies chains outside the only two
   `composeField` coverage theorems the tree has.
3. **`composeHeader … = none`** (branch B) — by §6 this is *forced* at
   `covariant`/`contravariant` on all-`base` chains, and by §7 it splits into
   "no ADT header at all" and "header chain does not collapse".

⭐ **Disjunct 2 of the guard trichotomy (`AllBaseUnfold`) owes nothing**: it is
already discharged **in the shipped tree**, as the second `rcases` branch of
`composeField_mlt` (`SubtypeTCompose.lean`), which routes it through
`GenChain.asAdtField?_descends_of_allBase` to `hd : … .decl = 0` and
`hm : … .mass < (w.1).mass`.  ⇒ ⭐ **`comp₃` (mass) pays and `comp₂` ties at 0** —
and `composeField` already calls that theorem, so there is nothing to consume. -/


/-! ## §11 — ⭐⭐⭐ THE DOCSTRING, PROVED AT THE ELEMENT LEVEL

`composeAdt`'s docstring asserts, verbatim:

> *"the only two rules that can conclude `adt T α⃗ τ⃗ ≤ adt T α⃗' τ⃗'` are
> `Subtype-Adt` and `Subtype-Refl` (every other rule pins one endpoint to a
> different value former), and `SubtypeVT.asAdt?` — hence `GenChain.asAdtArg?` —
> answers `none` on the reflexive one"*

⛔ **That was a docstring, not a theorem.**  Below it is a theorem.

⚠ **The enumeration, checked constructor by constructor** against
`SubtypeT.lean:32`'s eighteen.  Three of them constrain **neither** endpoint to a
former on the side that matters, and those are the ones a careless reading
misses:
* `bot` has `v₀ = τ` — LHS **unconstrained** — but `v₁ = .bot τ_b`;
* `mutBorrowDeadRight` / `shrBorrowDeadRight` carry **no LHS equation at all**,
  but pin `v₁` to a borrow;
* `mutLoanDeadLeft` / `shrLoanDeadLeft` have `v₁ = τ'` free, but pin `v₀` to a
  loan;
* `mutLoanRight` / `mutLoanSame` / `shrLoanRight` have `v₀ = τ` free, and pin
  `v₁` to a loan.
⇒ every one is excluded by **one** endpoint, and the two that survive are
`refl` and `adt`. -/

/-- ⭐⭐⭐ **The docstring's mathematical content, proved.**  A `SubtypeT`
    between two **folded** ADTs is either an application of `Subtype-Adt` — on
    which `SubtypeT.asAdt?` fires — or an application of `Subtype-Refl`.

    ⭐ Note the bonus the enumeration gives for free: the `adt` arm forces the two
    declarations to be **the same `T`**, so a genuine `T ≤ T'` with `T ≠ T'`
    between folded ADTs can only be reflexive (and then `T = T'` anyway). -/
theorem SubtypeT.asAdt?_isSome_or_isRefl {T T' : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeT D Δ Γ (Value.adt T αs τs) (Value.adt T' αs' τs')) :
    h.asAdt?.isSome = true ∨ h.isReflB = true := by
  cases h with
  | refl _ => exact Or.inr rfl
  | adt _ _ _ _ _ _ => exact Or.inl rfl
  | mutBorrow hv₀ _ _ _ _ => exact absurd hv₀ (by simp)
  | shrBorrow hv₀ _ _ _ => exact absurd hv₀ (by simp)
  | mutLoan hv₀ _ _ _ => exact absurd hv₀ (by simp)
  | shrLoan hv₀ _ _ _ => exact absurd hv₀ (by simp)
  | box hv₀ _ _ => exact absurd hv₀ (by simp)
  | tuple hv₀ _ _ _ => exact absurd hv₀ (by simp)
  | bot _ hv₁ _ _ => exact absurd hv₁ (by simp)
  | mutBorrowDeadRight hv₁ _ _ => exact absurd hv₁ (by simp)
  | shrBorrowDeadRight hv₁ _ _ => exact absurd hv₁ (by simp)
  | mutLoanDeadLeft hv₀ _ _ _ => exact absurd hv₀ (by simp)
  | shrLoanDeadLeft hv₀ _ _ _ => exact absurd hv₀ (by simp)
  | mutLoanRight _ hv₁ _ _ => exact absurd hv₁ (by simp)
  | mutLoanSame _ hv₁ _ => exact absurd hv₁ (by simp)
  | shrLoanRight _ hv₁ _ => exact absurd hv₁ (by simp)
  | cons hv₀ _ _ _ _ => exact absurd hv₀ (by simp)
  | consAdt _ hv₀ _ _ _ _ _ _ => exact absurd hv₀ (by simp)
  | adtStruct _ _ hv₁ _ _ _ _ _ => exact absurd hv₁ (by simp)

/-- The docstring's own phrasing: `SubtypeT.asAdt?` *"answers `none` on the
    reflexive one"* — and **only** on it, between folded ADTs. -/
theorem SubtypeT.isRefl_of_asAdt?_none {T T' : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {h : SubtypeT D Δ Γ (Value.adt T αs τs) (Value.adt T' αs' τs')}
    (hn : h.asAdt? = none) : h.isReflB = true := by
  rcases SubtypeT.asAdt?_isSome_or_isRefl h with hs | hr
  · rw [hn] at hs; simp at hs
  · exact hr

/-- ⭐⭐ **The same at a variance**, which is the form `Gen.asAdtArg?` consumes on
    a `base` element: `SubtypeVT.asAdt?` declines between two folded ADTs only on
    a reflexive node. -/
theorem SubtypeVT.isRefl_of_asAdt?_none {T T' : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {h : SubtypeVT D Δ Γ p (Value.adt T αs τs) (Value.adt T' αs' τs')}
    (hn : h.asAdt? = none) : h.isReflB = true := by
  cases h with
  | covariant h₀ =>
      cases hx : h₀.asAdt? with
      | none => exact SubtypeT.isRefl_of_asAdt?_none hx
      | some w => rw [SubtypeVT.asAdt?, hx] at hn; simp at hn
  | contravariant h₀ =>
      cases hx : h₀.asAdt? with
      | none => exact SubtypeT.isRefl_of_asAdt?_none hx
      | some w => rw [SubtypeVT.asAdt?, hx] at hn; simp at hn
  | invariant h₀ h₁ =>
      cases hx : h₀.asAdt? with
      | none => exact SubtypeT.isRefl_of_asAdt?_none hx
      | some w => rw [SubtypeVT.asAdt?, hx] at hn; simp at hn

/-- ⭐⭐⭐ **The docstring's conclusion, at the element level of a chain.**  On a
    `NoRefl` chain, a `base` element between two **folded** ADTs has a firing
    type-argument view.  ⭐ The `NoRefl → isReflB = false` step is the shipped
    `Gen.isReflB_of_isRefl?_none` (`Step/Shapes.lean:187`), whose docstring is
    *"`Gen.isRefl?` on a real element is exactly `SubtypeVT.isReflB`"*. -/
theorem Gen.asAdtArg?_isSome_of_base_noRefl {T T' : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {h : SubtypeVT D Δ Γ p (Value.adt T αs τs) (Value.adt T' αs' τs')}
    (hnr : (Gen.base h).isRefl? = none) :
    (Gen.asAdtArg? (Gen.base h)).isSome = true := by
  cases hx : SubtypeVT.asAdt? h with
  | none =>
      have hr := SubtypeVT.isRefl_of_asAdt?_none hx
      rw [Gen.isReflB_of_isRefl?_none hnr] at hr
      simp at hr
  | some w => simp [Gen.asAdtArg?, hx]

/-! ## §12 — ⛔ WHAT REMAINS OF THE CHAIN-LEVEL CLAIM, EXACTLY

§11 closes the `base` case, which is what the docstring's sentence is *about*.
The chain-level statement `GenChain.asAdtArg? wn.1 ≠ none` needs three more
element shapes, and each is a **different** obligation — ⛔ none of them is a
corollary of §11:

* **`Gen.subst`** — `Gen.asAdtArg?` matches on the *declared* type `σ₀` and
  answers `none` unless `σ₀` is syntactically `.adt U βs σs`.  A block whose
  `σ₀` is a **type variable** has ADT endpoints whenever the substituted argument
  is an ADT, and then the view declines.  ⭐ **`GenChain.Normal` is exactly the
  hypothesis that removes this**: its docstring reads *"No element of the chain
  is a `subst` block whose declared type is a type variable, a literal or `⊥`"*,
  and `Value.substDecl` is structural, so a non-variable `σ₀` with an `adt`
  image is an `adt`.  ⇒ a **provable** step, not a hole — but not proved here.
* **`Gen.declSub`** — needs `σ_c` and `σ_p` both `.adt` **and** `U₁ = U₂`.  The
  second is free (both images are `adt T …`, and `substDecl` preserves the head),
  the first is the same `Normal` argument.  ⚠ But `Normal` speaks of `subst`
  blocks; whether it constrains `declSub` at all is a **separate reading of
  `Gen.handOut?`** that I have not done.
* **`Gen.flip`** — excluded by `FlipFree`, which the arm carries.
* ⛔⛔ **`Gen.both` — CORRECTED.**  An earlier revision of this section said it was
  *"excluded by `p ≠ invariant`, which the arm already carries."*  ⛔ **That is
  wrong twice, and the second way is backwards:**
  1. the arm does **not** carry `p ≠ invariant` — `p` is universally quantified
     there (§14), and `Variance.compose`'s `| .invariant, _ => .invariant` makes
     `.invariant` reachable from a covariant entry;
  2. ⭐⭐ **even if it did, that hypothesis would be UNSATISFIABLE on a `both`
     element, not restrictive**: `Gen.both` (`SubtypeTGen.lean:191`) reads
     `… .covariant a b → … .covariant b a → Gen D Δ Γ .invariant a b`, so the
     polarity of a `both` **is** `.invariant`.  ⇒ ⛔ **anything discharged by
     `absurd … hp` in that case was discharged VACUOUSLY, and deleting `hp`
     leaves the case UNHANDLED — it was never excluded, it was always the only
     reading.**
  ✅ **And it needs no exclusion**: `Gen.asAdtArg?`'s `both` arm carries no
  polarity hypothesis, and `HeaderReach.both_asAdtArg?_isSome` (live,
  `Scratch/HeaderReach.lean:637`) fires it from the two halves.  ⇒ see §29.

⇒ ⭐ **The docstring's sentence is TRUE where it is about, and the chain-level
lift is three named, finite steps** — not a search.  ⛔ I did not prove the lift;
saying I had would be the over-report this project has been correcting all day.

## §13 — ⛔⛔ TASK (b): THE SELF-REPLENISHING RESIDUE, AND WHAT WOULD CLOSE IT

The defeater is `¬ c.AllUses GenKinds.allBase`.  ⭐ **It is closable, and the
shape of the fix is forced by two facts already in the tree:**

1. ⛔ **`allBase` is not descent-closed.**  `Gen.fieldBlock` (`Step/Adt.lean`)
   returns a `Gen.subst`, and it has a live call site through
   `Gen.adtBlockField` → `Gen.adtBlockFields?` → `Gen.asAdtField?` →
   `GenChain.Reachable.adtField` (`UnfGate4.lean`, §5).  ⇒ the field descent
   **manufactures** the very elements `GenKinds.allBase` forbids.
2. ✅ **A weaker set IS descent-closed, and it is free.**
   `GenKinds.noDeclSub = ⟨True, False, True, True⟩`
   (`SubtypeTGen.lean:363`) allows `subst`, and
   `NoDeclSub.reachable_allUses_noDeclSub_uncond` gives
   `Reachable → AllUses GenKinds.noDeclSub` for **every** reachable chain.

⇒ ⭐⭐⭐ **The third `composeField` coverage theorem is the existing one with
`allBase` weakened to `noDeclSub`**, and *every* hypothesis it would need is
already discharged at the arm:
* `c.AllUses GenKinds.noDeclSub` — free from `hr : c.Reachable`;
* `(composeHeader …).isSome` — the branch-A hypothesis of `ArmHeaderFires`;
* `(GenChain.asAdtHeader? w.1).isSome` — free, by §3;
* `¬ both-endpoints-folded` — free, by §5.

⛔⛔ **`NoDeclSubCoverage` below is a STATEMENT, not a theorem, and nothing here
inhabits it.**  It is stated so the obligation has a type instead of a
paragraph.  ⚠ Whether it is true is open: the two shipped proofs go through
`UnfGate3.gate3_of_allBase`, whose induction case-splits on `Gen.base` and
discharges every other constructor by `absurd hab (by simp [GenChain.AllBase,
Gen.IsBase])` — ⇒ ⭐ **weakening to `noDeclSub` requires giving the `subst` case
a real proof, and that case is exactly `Gen.adtBlockFields?`.**  That is the work,
and it is finite. -/

/-- ⛔ **THE THIRD COVERAGE THEOREM, AS A TYPE.**  Inhabiting this closes the
    disjunct that defeats the twentieth view.  ⛔ **Not proved here.**

    ⭐ Compare `UnfGate4.composeField_isSome_of_entry_allBase`: identical except
    that `c.AllUses GenKinds.allBase` becomes `c.AllUses GenKinds.noDeclSub`,
    which is **free for reachable chains** where the former is not stable under
    the construction's own field descent. -/
def NoDeclSubCoverage : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ Variance.covariant a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
    c.AllUses GenKinds.noDeclSub →
    (GenChain.asAdtHeader? w.1).isSome = true →
    (composeHeader hwa hwb c hr hf w rec).isSome = true →
    ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
       (∃ T αs τs, b = Value.adt T αs τs)) →
    (composeField hD hwa hwb c hr hf w rec).isSome = true

/-- ⭐⭐ **And it would land where it is needed**: `NoDeclSubCoverage` refutes any
    covariant decline outright, because a decline's `composeField` conjunct
    contradicts it and *all four* of its hypotheses are already available —
    `noDeclSub` from `hr`, the header guard from §3, the exclusion from §5.

    ⛔ Vacuous **only** if `NoDeclSubCoverage` is uninhabited; that is precisely
    why it is stated separately rather than assumed inside a proof. -/
theorem no_covariant_decline_of_noDeclSubCoverage (hcov : NoDeclSubCoverage)
    {a b : Value} {hD : D.WellFormed} {hwa : a.WellFormed D Δ}
    {hwb : b.WellFormed D Δ}
    {c : GenChain D Δ Γ Variance.covariant a b} {hr : c.Reachable}
    {hf : c.Fresh} {w : Normalised c}
    {rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)}
    (hnds : c.AllUses GenKinds.noDeclSub)
    (hdec : DeclineSpec.AllArmsDecline hD hwa hwb c hr hf w rec)
    (hdo : AdtHeaderOut D Δ Γ Variance.covariant a b)
    (hch : composeHeader hwa hwb c hr hf w rec = some hdo) : False := by
  have hchs : (composeHeader hwa hwb c hr hf w rec).isSome = true := by
    rw [hch]; rfl
  have hfire := hcov hD hwa hwb c hr hf w rec hnds
    (asAdtHeader?_isSome_of_composeHeader hchs) hchs
    (not_both_folded_at_field_guard (composeAdt_eq_none_of_decline hdec) hch)
  rw [composeField_eq_none_of_decline hdec] at hfire
  simp at hfire

/-! ## §15 — ⭐⭐⭐ THE TRICHOTOMY AT **ALL THREE** POLARITIES

⛔ The gap §14 flags is real, so it is closed here rather than routed around.

⭐ `UnfGate3`'s polarity restriction enters at **exactly one place**:
`consumesUnfold_of_adt_endpointV`'s `| invariant h₀ h₁ => exact absurd rfl hp`.
Everything downstream carries `hp` only to feed that one case.  ⇒ the four
re-proofs below are `UnfGate3`'s, with `hp` deleted and that single arm served by
the shipped `UnfGate5.consumesUnfold_invariant`.

⛔ **Nothing is imported from another worktree**; every step is re-derived here
against constants this tree holds. -/

/-- ⭐ `UnfGate3.consumesUnfold_of_adt_endpointV` **with no polarity
    hypothesis.**  The `invariant` arm — the only place `hp` was used — is
    discharged by `UnfGate5.consumesUnfold_invariant`. -/
theorem consumesUnfold_of_adt_endpointV' {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) (hs : (h.adtFields?).isSome = true)
    (hadt : (∃ T βs σs, a = Value.adt T βs σs) ∨
            (∃ T βs σs, b = Value.adt T βs σs)) :
    h.ConsumesUnfold := by
  cases h with
  | covariant h₀ =>
      refine SubtypeVT.consumesUnfold_covariant h₀
        (UnfGate3.consumesUnfold_of_adt_endpoint h₀ ?_ hadt)
      cases hh : h₀.adtFields? with
      | none => rw [SubtypeVT.adtFields?, hh] at hs; exact absurd hs (by simp)
      | some w => simp
  | contravariant h₀ =>
      refine SubtypeVT.consumesUnfold_contravariant h₀
        (UnfGate3.consumesUnfold_of_adt_endpoint h₀ ?_ hadt.symm)
      cases hh : h₀.adtFields? with
      | none => rw [SubtypeVT.adtFields?, hh] at hs; exact absurd hs (by simp)
      | some w => simp
  | invariant h₀ h₁ =>
      refine UnfGate5.consumesUnfold_invariant h₀ h₁
        (UnfGate3.consumesUnfold_of_adt_endpoint h₀ ?_ hadt)
      cases hh : h₀.adtFields? with
      | none =>
          simp only [SubtypeVT.adtFields?, hh] at hs; exact absurd hs (by simp)
      | some w => simp

/-- ⭐ The element-level form, unrestricted. -/
theorem base_consumesUnfold_of_adt_endpoint' {a b : Value} (hD : D.WellFormed)
    (ctor : Nat) (h : SubtypeVT D Δ Γ p a b) (hs : (h.adtFields?).isSome = true)
    (hadt : (∃ T βs σs, a = Value.adt T βs σs) ∨
            (∃ T βs σs, b = Value.adt T βs σs)) :
    (Gen.base h).ConsumesUnfold hD ctor :=
  Gen.consumesUnfold_base hD ctor h hs
    (consumesUnfold_of_adt_endpointV' h hs hadt)

/-- ⭐ `UnfGate3.consumesUnfold_of_allBaseUnfold_adt`, unrestricted.  ⚠ The four
    block cases are spelled out rather than swept by `all_goals`. -/
theorem consumesUnfold_of_allBaseUnfold_adt' (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllBaseUnfold →
    (∃ T βs σs, a = Value.adt T βs σs) → GenChain.ConsumesUnfold hD ctor c
  | _, _, .single g, hab, ha => by
      cases g with
      | base h =>
          exact base_consumesUnfold_of_adt_endpoint' hD ctor h hab (Or.inl ha)
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab (by simp [GenChain.AllBaseUnfold, Gen.IsBaseUnfold])
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab (by simp [GenChain.AllBaseUnfold, Gen.IsBaseUnfold])
      | flip _ =>
          exact absurd hab (by simp [GenChain.AllBaseUnfold, Gen.IsBaseUnfold])
      | both _ _ =>
          exact absurd hab (by simp [GenChain.AllBaseUnfold, Gen.IsBaseUnfold])
  | _, _, .cons g c, hab, ha => by
      cases g with
      | base h =>
          exact Or.inl
            (base_consumesUnfold_of_adt_endpoint' hD ctor h hab.1 (Or.inl ha))
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab.1 (by simp [Gen.IsBaseUnfold])
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab.1 (by simp [Gen.IsBaseUnfold])
      | flip _ => exact absurd hab.1 (by simp [Gen.IsBaseUnfold])
      | both _ _ => exact absurd hab.1 (by simp [Gen.IsBaseUnfold])

/-- ⭐⭐⭐ **GATE 3 ON AN ALL-`base` CHAIN, AT EVERY POLARITY.**  `UnfGate3`'s
    `gate3_of_allBase` with `hp : p ≠ Variance.invariant` **deleted**. -/
theorem gate3_of_allBase' (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllBase →
    (c.asAdtField? hD ctor).isSome = true →
    GenChain.ConsumesUnfold hD ctor c ∨ c.AllBaseUnfold ∨
      ((∃ T βs σs, a = Value.adt T βs σs) ∧
       (∃ T βs σs, b = Value.adt T βs σs))
  | _, _, .single g, hab, hs => by
      cases g with
      | base h =>
          rcases UnfGate3.base_unfold_or_endpoints_adt hD ctor h
            (UnfGate3.single_fieldable hD ctor _ hs) with hu | hend
          · exact Or.inr (Or.inl hu)
          · exact Or.inr (Or.inr hend)
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab (by simp [GenChain.AllBase, Gen.IsBase])
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab (by simp [GenChain.AllBase, Gen.IsBase])
      | flip _ => exact absurd hab (by simp [GenChain.AllBase, Gen.IsBase])
      | both _ _ => exact absurd hab (by simp [GenChain.AllBase, Gen.IsBase])
  | _, _, .cons g c, hab, hs => by
      cases g with
      | base h =>
          have hgs : (Gen.asAdtField? hD ctor (Gen.base h)).isSome = true :=
            UnfGate3.cons_head_fieldable hD ctor _ _ hs
          rcases UnfGate3.base_unfold_or_endpoints_adt hD ctor h hgs with hu | hend
          · rcases gate3_of_allBase' hD ctor c hab.2
              (UnfGate3.cons_tail_fieldable hD ctor _ _ hs) with hc | hc | hc
            · exact Or.inl (Or.inr hc)
            · exact Or.inr (Or.inl ⟨hu, hc⟩)
            · exact Or.inl (Or.inl
                (base_consumesUnfold_of_adt_endpoint' hD ctor h hu (Or.inr hc.1)))
          · rcases gate3_of_allBase' hD ctor c hab.2
              (UnfGate3.cons_tail_fieldable hD ctor _ _ hs) with hc | hc | hc
            · exact Or.inl (Or.inr hc)
            · exact Or.inl (Or.inr
                (consumesUnfold_of_allBaseUnfold_adt' hD ctor c hc hend.2))
            · exact Or.inr (Or.inr ⟨hend.1, hc.2⟩)
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab.1 (by simp [Gen.IsBase])
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hab.1 (by simp [Gen.IsBase])
      | flip _ => exact absurd hab.1 (by simp [Gen.IsBase])
      | both _ _ => exact absurd hab.1 (by simp [Gen.IsBase])

/-- ⭐⭐⭐ **GATE 3'S GUARD, AT EVERY POLARITY** — literally the proposition
    `composeField`'s `dite` tests, with no polarity hypothesis left. -/
theorem gate3_guard_of_allBase' {a b : Value} (hD : D.WellFormed) (ctor : Nat)
    (c : GenChain D Δ Γ p a b) (hab : c.AllBase)
    (hs : (c.asAdtField? hD ctor).isSome = true)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs)))
    (v) (hv : v ∈ c.asAdtField? hD ctor) :
    (∃ l₁ x l₂, c.nodes = l₁ ++ x :: l₂ ∧
        ∀ k (hk : k < v.left.length) (hk' : k < v.right.length),
          (v.fs k hk hk').nodes.Subperm (l₁ ++ l₂)) ∨ c.AllBaseUnfold ∨
      (c.AllDeclNonRaising ∧ c.HasConsBlock) := by
  rcases gate3_of_allBase' hD ctor c hab hs with hcu | hbu | hend
  · exact Or.inl (GenChain.asAdtField?_split hD ctor c hcu v hv)
  · exact Or.inr (Or.inl hbu)
  · exact absurd hend hnf

/-! ## §16 — ⇒ WHAT §15 CHANGES FOR THE VIEW

⭐ The two families §14 flags — `residue_covariant_allBase` /
`residue_contravariant_allBase` and their `composeHeader_eq_none_of_decline_*`
corollaries — reach `gate3_of_allBase` through
`UnfGate4.composeField_isSome_of_allBase_covariant`, whose polarity discharge is
the literal `(by simp)` in
`UnfGate3.gate3_guard_of_allBase hD _ (by simp) (w.1) hab h2 …`.

⛔ **What §15 does NOT do**: it does not retrofit those two `UnfGate4` theorems.
`gate3_guard_of_allBase'` is now available at every polarity, but
`composeField_isSome_of_allBase_covariant` is a **shipped** theorem in another
lane's module and still calls the unprimed one.  ⇒ ⭐ **the invariant instance of
the residue elimination needs an invariant `composeField_isSome_of_…`, and §15
supplies the ingredient that was missing — not the theorem.**

⭐ Concretely, what a lane writing `composeField_isSome_of_allBase_invariant`
now has that it did not: `gate3_guard_of_allBase'` (no `hp`) for the gate-3 half,
and `UnfGate5.consumesUnfold_of_adt_endpoint_inv` for the element half.  ⛔ Still
missing: the gate-2 half — `UnfGate3.gate2_of_hunf_hypotheses` is covariant-only
and `UnfGate4.gate2_of_hunf_hypotheses_contra` is its contravariant mirror; **no
invariant companion exists**, and §15 does not build one. -/

/-! ## §17 — ⭐⭐⭐ RESIDUE (a), SETTLED: **THE SENTENCE IS TRUE, THE LIFT IS NOT**

§11 proved the docstring's sentence where it is *about*: an element between two
**folded** ADTs is `Subtype-Adt` or `Subtype-Refl`, and `asAdt?` declines only on
the reflexive one.

⛔⛔ **But `composeAdt` needs strictly more than its own sentence**, and the gap
is not a gap in the sentence — it is a gap between an *element* fact and a
*chain* fact.  `GenChain.asAdtArg? (.cons g c)` is

```lean
      exact match g.asAdtArg?, GenChain.asAdtArg? c with
        | some w, some v => …
```

⇒ ⭐ **every element must have folded ADTs at BOTH its ends**, i.e. every
**intermediate** value of the chain must be a folded ADT.

⛔⛔ **And the chain's type does not say that.**  `AdtHeaderChain`
(`Step/Adt.lean:495`) carries, in full: `T`, `αs`, `τs`, `αs'`, `τs'`, `ha`,
`hb`, `hdr : GenChain D Δ Γ p (.adt T αs τs) (.adt T αs' τs')`, `hnpromo`,
`hdecl`, `hmass`, `hroots`.  ⇒ **only the two ENDPOINTS are constrained; there is
no field about intermediates**, and the structure's own docstring even warns
*"The elements need **not** agree on being folded"*.

⛔ **Nor does any rule force it.**  Read off `SubtypeT.lean`'s endpoint
equations — the same enumeration §11 rests on:
* `mutLoanSame` / `mutLoanRight` / `shrLoanRight` have `v₀ = τ` — **LHS free** —
  and pin `v₁` to a **loan**;
* `mutLoanDeadLeft` / `shrLoanDeadLeft` have `v₁ = τ'` — **RHS free** — and pin
  `v₀` to a **loan**.

⇒ ⭐⭐⭐ **a two-element chain `adt T α⃗ τ⃗ ≤ mutLoan α σ ≤ adt T' α⃗' τ⃗'` has
exactly the type `GenChain D Δ Γ p (.adt …) (.adt …)`, is `Normal` (no `subst`
block at all), `NoRefl` and `FlipFree` — and its first element's `asAdtArg?` is
`none`, because its right endpoint is a loan.**

⇒ ⛔ **The chain-level lift is FALSE as a statement about arbitrary normalised
chains between two folded ADTs.**  It can only be true *relative to an invariant
about intermediates that `AdtHeaderChain` does not record* — and which is
believed to hold because of how `asAdtHeader?` **builds** the chain, not because
of what its type says.

⚠ ⛔ **I did not inhabit the two-element chain.**  Its rules' premises
(`ForgettableT`, `Compat`) need a concrete `DeclCtx`, and building one is a
separate job.  ⇒ this is stated as **"the type permits it and no rule forbids
it"**, which is a statement about the rule set, **not** a constructed
counterexample.  ⛔ Do not cite it as one. -/

/-- ⭐ **A type-argument view pins its RIGHT endpoint to a folded ADT.**  Read
    straight off the view's own output type, which carries
    `PLift (b = .adt T αs' τs')`. -/
theorem Gen.asAdtArg?_eq_none_of_right_not_adt {a b : Value}
    (g : Gen D Δ Γ p a b) (hb : ¬ ∃ T αs τs, b = Value.adt T αs τs) :
    Gen.asAdtArg? g = none := by
  cases hx : Gen.asAdtArg? g with
  | none => rfl
  | some w =>
      exact absurd ⟨w.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.2.1.down⟩ hb

/-- ⭐ The mirror on the left endpoint. -/
theorem Gen.asAdtArg?_eq_none_of_left_not_adt {a b : Value}
    (g : Gen D Δ Γ p a b) (ha : ¬ ∃ T αs τs, a = Value.adt T αs τs) :
    Gen.asAdtArg? g = none := by
  cases hx : Gen.asAdtArg? g with
  | none => rfl
  | some w => exact absurd ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.2.2.1.down⟩ ha

/-- ⭐⭐ **The obstruction, mechanised at the element level.**  A chain element
    whose right endpoint is a **mutable loan** declines the type-argument view —
    so a chain through a loan cannot be descended, however folded its two ends
    are. -/
theorem Gen.asAdtArg?_eq_none_of_right_mutLoan {a : Value}
    {α : Option Lifetime} {σ : Value} (g : Gen D Δ Γ p a (Value.mutLoan α σ)) :
    Gen.asAdtArg? g = none :=
  Gen.asAdtArg?_eq_none_of_right_not_adt g (by rintro ⟨_, _, _, h⟩; simp at h)

/-! ## §18 — ⇒ RESIDUE (b): IS IT CLOSABLE?

⭐ **Yes — and §13 states the target.**  `NoDeclSubCoverage` is the existing
`UnfGate4.composeField_isSome_of_entry_allBase` with `c.AllUses GenKinds.allBase`
weakened to `c.AllUses GenKinds.noDeclSub`, which is **free for reachable
chains** (`NoDeclSub.reachable_allUses_noDeclSub_uncond`) where `allBase` is not
stable under the construction's own field descent.  All four of its hypotheses
are discharged at the arm (§13), and `no_covariant_decline_of_noDeclSubCoverage`
turns it into an outright refutation of every covariant decline.

⛔ **What a third `composeField` coverage theorem has to SAY, exactly** — the two
halves, named:
1. **gate 3 at `noDeclSub`.**  `gate3_of_allBase'` (§15) still assumes
   `c.AllBase`; the `subst` case is currently discharged by
   `exact absurd hab (by simp [GenChain.AllBase, Gen.IsBase])` — **by the
   hypothesis itself.**  ⇒ the third theorem must give that case a *real* proof,
   and the case is exactly `Gen.adtBlockFields?`.
2. **gate 2 at `noDeclSub`.**  `UnfGate3.gate2_of_hunf_hypotheses` likewise
   assumes `c.AllBase`.

⚠ ⛔ **And it is polarity-multiplied**: `NoDeclSubCoverage` as stated is
`Variance.covariant` only, mirroring the theorem it weakens.  ⇒ closing residue
(b) at every polarity needs the invariant gate-2 companion as well — which
`UnfGate5` does **not** contain and which §15 does **not** build. -/

/-! ## §19 — ⭐⭐⭐ THE GAP BETWEEN THE TWO VIEWS IS **EXACTLY `Subtype-Adt`**

Read at source, both fall-throughs are `| _ => none`:

| view | accepts |
|---|---|
| `SubtypeT.adtHeader?` (`Step/Adt.lean`) | `.adt` · `.cons` · `.consAdt` · `.adtStruct` |
| `SubtypeT.adtFields?` (`Step/Fields.lean`) | `.cons` · `.consAdt` · `.adtStruct` |

⭐ Their own docstrings agree: `adtHeader?` — *"`Subtype-Refl` answers `none`"*;
`adtFields?` — *"`none` for `Subtype-Adt`, which is folded on both sides and has
none"*.

⇒ ⭐⭐⭐ **the gap is exactly `.adt`, and `.adt` pins BOTH endpoints to folded
ADTs** (`v₀ = .adt T αs τs`, `v₁ = .adt T αs' τs'`) — which is precisely what
`hnf` forbids.  ⇒ the three "rule cases" **evaporate**: this is one gap lemma,
not three transcriptions.

⭐⭐ **And `refl` is in NEITHER view**, so the header hypothesis already excludes
it — no `NoRefl` side condition is needed. -/

/-- ⭐⭐⭐ **THE GAP LEMMA — and it is POLARITY-FREE.**  It is about a single
    `SubtypeT`, so it serves the covariant, contravariant and invariant columns
    alike.

    ⚠ Eighteen explicit cases: fifteen die because `adtHeader?` is `none` on
    them, `.adt` dies on `hnf`, and the three unfolding rules are the
    conclusion. -/
theorem adtFields?_isSome_of_adtHeader?_of_not_both_adt {a b : Value}
    (h : SubtypeT D Δ Γ a b) (hs : (h.adtHeader?).isSome = true)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    (h.adtFields?).isSome = true := by
  cases h with
  | cons _ _ _ _ _ => rfl
  | consAdt _ _ _ _ _ _ _ _ => rfl
  | adtStruct _ _ _ _ _ _ _ _ => rfl
  | adt hv hv' _ _ _ _ =>
      exact absurd ⟨⟨_, _, _, hv⟩, ⟨_, _, _, hv'⟩⟩ hnf
  | refl _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | mutBorrow _ _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | shrBorrow _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | mutLoan _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | shrLoan _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | box _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | tuple _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | bot _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | mutBorrowDeadRight _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | shrBorrowDeadRight _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | mutLoanDeadLeft _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | shrLoanDeadLeft _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | mutLoanRight _ _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | mutLoanSame _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])
  | shrLoanRight _ _ _ => exact absurd hs (by simp [SubtypeT.adtHeader?])

/-- ⭐ **The index lemma.**  A value that is *not* a folded ADT and carries two
    field presentations must be a constructor value in both, so the two views
    agree on the constructor index.

    ⚠ This is the obligation with **no covariant counterpart**: the covariant
    proof pins the index off one endpoint, while at `invariant` there are two
    views of the *same* value to reconcile. -/
theorem ctor_eq_of_hasAdtFields_of_not_adt {v : Value} {T T' : String}
    {αs αs' : List (Option Lifetime)} {τs τs' fs fs' : List Value} {n n' : Nat}
    (h : v.HasAdtFields D T αs τs n fs) (h' : v.HasAdtFields D T' αs' τs' n' fs')
    (hv : ¬ ∃ U βs σs, v = Value.adt U βs σs) : n = n' := by
  rcases h with ⟨he, -⟩ | ⟨υs, he, -⟩
  · exact absurd ⟨_, _, _, he⟩ hv
  rcases h' with ⟨he', -⟩ | ⟨υs', he', -⟩
  · exact absurd ⟨_, _, _, he'⟩ hv
  rw [he] at he'
  simp only [Value.cons.injEq] at he'
  exact he'.2.1

/-- ⭐⭐⭐ **THE INVARIANT FIELD VIEW FIRES.**  The piece of the invariant column
    with no covariant counterpart — and it needs **no** block route, because it
    is the non-block half.

    ⭐ `refl` needs no exclusion: it is in *neither* view, so the two header
    hypotheses already rule it out. -/
theorem subtypeVT_adtFields?_isSome_invariant {a b : Value}
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    (hs₀ : (h₀.adtHeader?).isSome = true) (hs₁ : (h₁.adtHeader?).isSome = true)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs))) :
    ((SubtypeVT.invariant h₀ h₁).adtFields?).isSome = true := by
  have hf₀ := adtFields?_isSome_of_adtHeader?_of_not_both_adt h₀ hs₀ hnf
  have hf₁ := adtFields?_isSome_of_adtHeader?_of_not_both_adt h₁ hs₁
    (fun hh => hnf ⟨hh.2, hh.1⟩)
  cases hh0 : h₀.adtFields? with
  | none => rw [hh0] at hf₀; simp at hf₀
  | some v₀ =>
      cases hh1 : h₁.adtFields? with
      | none => rw [hh1] at hf₁; simp at hf₁
      | some v₁ =>
          have hcc : v₁.ctor = v₀.ctor := by
            rcases not_and_or.mp hnf with hna | hnb
            · exact ctor_eq_of_hasAdtFields_of_not_adt v₁.hb v₀.ha hna
            · exact ctor_eq_of_hasAdtFields_of_not_adt v₁.ha v₀.hb hnb
          simp only [SubtypeVT.adtFields?, hh0, hh1, dif_pos hcc]
          rfl

/-! ## §20 — ⭐⭐⭐ THE ELEMENT→CHAIN LIFT AT `invariant`: THE ELEMENT STEP LANDS,
    ⛔ AND THE CHAIN LIFT IS **BLOCKED** — the prediction fails

⚠ **Which half each `CtorOk` obligation is discharged from, stated here and in
the proof, because this is exactly where an invariant proof can read one half and
appear to work:**
* ⭐ **`hctor` is discharged from the NODE'S OWN ENDPOINT, not from either half.**
  `UnfGate3.adtFieldsV_ctor_left` reads `w.ha : a.HasAdtFields D w.T w.αs w.τs
  w.ctor w.left` and `…_ctor_right` reads `w.hb` — facts about `a` and `b`, which
  `h₀` and `h₁` **share** (they are `SubtypeT … a b` and `SubtypeT … b a`).  ⇒ no
  half is privileged and none is silently ignored.
* ⚠ **`hs` is discharged from BOTH halves**, by §19's
  `subtypeVT_adtFields?_isSome_invariant`, which takes a header hypothesis for
  each and reconciles the two indices.
* ⭐ **`CtorOk T ctor b` is discharged from `h₀`'s own right-endpoint equation**
  (`hv'`), read off the constructor `cases` — again an endpoint fact.

⛔⛔ **`-w4`'s prediction that the remainder is "now entirely covariant-shaped"
is REFUTED, and the refutation is structural, not an inability:**

> The covariant chain lift `UnfGate3.allFieldable_of_allBase_covariant` handles a
> `Subtype-Adt` element through the **block route**
> (`Gen.asAdtField?_isSome_of_adt_wf`).  At `invariant` that route does not exist
> in this tree — `Gen.adtBlockFields?` has **0** `invariant` occurrences — so a
> `Subtype-Adt` element must instead be **excluded**, which is what `hnf` does.
> ⛔ **But `hnf` is a fact about the CHAIN'S ENDPOINTS, and the induction's `cons`
> case needs it at the INTERMEDIATE value `m`, where nothing supplies it.**

⚠ **The evidence, verbatim, because this refutation turns on it.**
`Gen.asAdtField?_isSome_of_adt_wf` (`Step/Fields.lean:2693`) concludes

```lean
    (Gen.asAdtField? hD ctor
      (Gen.base (SubtypeVT.covariant
        (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)))).isSome = true
```

⇒ ⭐ **hard-wired to `SubtypeVT.covariant`**, with a separate contravariant
reading at `:2715` (*"The contravariant reading of
`Gen.asAdtField?_isSome_of_adt_wf`"*) and ⛔ **no invariant one.**

⇒ ⭐⭐ **The element step is provable without the block route; the chain lift is
not.**  The block route is unavoidable *at the chain level* precisely because
`hnf` does not propagate inward.

⭐ **The single missing input, named exactly**: the invariant mirror of
`Gen.asAdtField?_isSome_of_adt_wf` — same statement with `SubtypeVT.covariant h`
replaced by `SubtypeVT.invariant h h₁`.  ⛔ It cannot be written here: it reduces
to `Gen.adtBlockFields?`'s `.invariant` arm, which live does not have.  ⇒ **one
item, gated on a staging action, not on mathematics.** -/

/-- ⭐⭐⭐ **GATE 2'S PER-ELEMENT STEP AT `invariant`** — the covariant
    `UnfGate3.base_step_covariant` with `SubtypeVT.covariant h` replaced by
    `SubtypeVT.invariant h₀ h₁`.

    ⭐ **No block route is used.**  Where the covariant proof discharges the
    `Subtype-Adt` case by `Gen.asAdtField?_isSome_of_adt_wf`, this one *excludes*
    it: `Subtype-Adt` pins both endpoints to folded ADTs, which `hnf` forbids.

    ⚠ `hnf` is therefore a **real** hypothesis here and not a convenience — see
    §20's header for why it does not propagate to a chain. -/
theorem base_step_invariant {T : String} {ctor : Nat} (hD : D.WellFormed)
    (hlt : ctor < (D.lookup T).constructors.length) {a b : Value}
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    (hs₀ : (h₀.adtHeader?).isSome = true) (hs₁ : (h₁.adtHeader?).isSome = true)
    (hnf : ¬ ((∃ T αs τs, a = Value.adt T αs τs) ∧
              (∃ T αs τs, b = Value.adt T αs τs)))
    (hok : UnfGate3.CtorOk T ctor a) :
    (Gen.asAdtField? hD ctor
        (Gen.base (SubtypeVT.invariant h₀ h₁))).isSome = true
      ∧ UnfGate3.CtorOk T ctor b := by
  have hfields := subtypeVT_adtFields?_isSome_invariant h₀ h₁ hs₀ hs₁ hnf
  cases h₀
  case adt T₀ αs αs' τs τs' hlenα hlenτ hα hτ hv hv' =>
      -- ⛔ the one case the covariant proof sends to the block route
      exact absurd ⟨⟨_, _, _, hv⟩, ⟨_, _, _, hv'⟩⟩ hnf
  case cons T₀ n αs αs' τs τs' υs υs' hlenυ hadt hf hv hv' =>
      obtain ⟨hT, hn⟩ := UnfGate3.ctorOk_cons hok hv
      subst hT; subst hn
      exact ⟨UnfGate3.base_fieldable_of_adtFields hD _ _ hfields
        (fun w _ => UnfGate3.adtFieldsV_ctor_left hv w),
        Or.inr ⟨αs', τs', υs', hv'⟩⟩
  case consAdt T₀ n αs αs' τs τs' υs τf st hn' hft hlenυ hadt hf hv hv' =>
      obtain ⟨hT, hn⟩ := UnfGate3.ctorOk_cons hok hv
      subst hT; subst hn
      exact ⟨UnfGate3.base_fieldable_of_adtFields hD _ _ hfields
        (fun w _ => UnfGate3.adtFieldsV_ctor_left hv w),
        Or.inl ⟨αs', τs', hv'⟩⟩
  case adtStruct T₀ αs αs' τs τs' υs τf st hone hft hlenυ hadt hf hv hv' =>
      have hT : T₀ = T := UnfGate3.ctorOk_adt hok hv
      subst hT
      have hc0 : ctor = 0 := by rw [hone] at hlt; omega
      subst hc0
      exact ⟨UnfGate3.base_fieldable_of_adtFields hD _ _ hfields
        (fun w _ => UnfGate3.adtFieldsV_ctor_right hv' w),
        Or.inr ⟨αs', τs', υs, hv'⟩⟩
  case refl he => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case mutBorrow _ _ _ _ _ => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case shrBorrow _ _ _ _ => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case mutLoan _ _ _ _ => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case shrLoan _ _ _ _ => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case box _ _ _ => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case tuple _ _ _ _ => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case bot _ _ _ _ => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case mutBorrowDeadRight _ _ _ =>
      exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case shrBorrowDeadRight _ _ _ =>
      exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case mutLoanDeadLeft _ _ _ _ =>
      exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case shrLoanDeadLeft _ _ _ _ =>
      exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case mutLoanRight _ _ _ _ => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case mutLoanSame _ _ _ => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])
  case shrLoanRight _ _ _ => exact absurd hs₀ (by simp [SubtypeT.adtHeader?])

/-! ## §21 — ⭐⭐⭐ ARE RESIDUE (a) AND THE CHAIN LIFT THE **SAME** PROBLEM?

⛔ **No — and they are not merely different: on the chains in question they are
MUTUALLY EXCLUSIVE.**  Both are written here as predicates on one chain so the
comparison is a theorem rather than a reading.

* **Residue (a)** (§17) needs *"every interior value is a folded ADT"* — that is
  what makes every element `adt ≤ adt`, which is what `GenChain.asAdtArg?`
  demands of **every** element.
* **The chain lift** (§20) needs the opposite at each element: *no element has
  **both** its ends folded* — because an element with both ends folded is a
  `Subtype-Adt`, and at `invariant` there is no block route to serve it.
  ⚠⚠ **CORRECTED IN §22**: this is what live needs **as a substitute for the
  missing block arm**, not what the lift needs *simpliciter*.  ⭐ With the block
  route present the lift needs **nothing** about interiors (`-w4`'s
  `asAdtField?_isSome_inv_of_ctor`, no `hnf`).  ⛔ The exclusivity theorem below
  is unaffected — it compares two predicates — but read its *interpretation*
  through §22.

⭐ And they live on **different chains**, distinguished by exactly one predicate:
| | chain | its endpoints |
|---|---|---|
| residue (a) | the **header** chain `wn.1`, from `asAdtHeader?` | ⭐ **both folded, by construction** |
| the chain lift | the **state** chain `w.1`, at `composeField` | ⛔ **NOT both folded — that is `hnf`** |

⇒ ⭐⭐⭐ **What distinguishes them is `hnf`, i.e. dispatch position 3 versus 4** —
the same fact §5 and §9 rest on.  `composeAdt` takes the both-folded states at
position 3; whatever reaches `composeField` at position 4 has an unfolded end. -/

/-- A value is a **folded** ADT. -/
def IsFoldedAdt (v : Value) : Prop := ∃ T αs τs, v = Value.adt T αs τs

/-- ⭐ **Residue (a)'s invariant**: every value strictly inside the chain is a
    folded ADT.  This is what `AdtHeaderChain` does **not** record. -/
def InteriorFolded : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single _ => True
  | _, _, @GenChain.cons _ _ _ _ _ m _ _ c => IsFoldedAdt m ∧ InteriorFolded c

/-- ⛔ **The chain lift's requirement**: no element has folded ADTs at *both*
    ends — i.e. no element is a `Subtype-Adt`, which at `invariant` has no block
    route. -/
def NoElementBothFolded : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | x, y, .single _ => ¬ (IsFoldedAdt x ∧ IsFoldedAdt y)
  | x, _, @GenChain.cons _ _ _ _ _ m _ _ c =>
      ¬ (IsFoldedAdt x ∧ IsFoldedAdt m) ∧ NoElementBothFolded c

/-- ⭐⭐⭐ **THE ANSWER: NOT THE SAME PROBLEM — THEY ARE INCOMPATIBLE.**

    On any chain whose **left** endpoint is a folded ADT, residue (a)'s invariant
    and the chain lift's requirement cannot both hold: the first forces the first
    element's right end folded (or, on a one-element chain, uses the right
    endpoint), and the second forbids exactly that.

    ⇒ ⛔ **no single invariant can serve both**, and the estate has **two**
    residues, not one. -/
theorem not_noElementBothFolded_of_interiorFolded :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → IsFoldedAdt a → IsFoldedAdt b →
    InteriorFolded c → ¬ NoElementBothFolded c
  | _, _, .single _, ha, hb, _, hno => hno ⟨ha, hb⟩
  | _, _, @GenChain.cons _ _ _ _ _ _ _ _ _, ha, _, hint, hno =>
      hno.1 ⟨ha, hint.1⟩

/-- ⭐ The contrapositive reading, which is the one that matters operationally:
    a chain satisfying the lift's requirement **fails** residue (a)'s invariant,
    so proving one can never discharge the other. -/
theorem not_interiorFolded_of_noElementBothFolded {a b : Value}
    (c : GenChain D Δ Γ p a b) (ha : IsFoldedAdt a) (hb : IsFoldedAdt b)
    (hno : NoElementBothFolded c) : ¬ InteriorFolded c :=
  fun hint => not_noElementBothFolded_of_interiorFolded c ha hb hint hno

/-! ## §22 — ⭐⭐⭐ RECONCILING WITH `-w4`: BOTH THEOREMS TRUE, **DIFFERENT QUESTIONS**

`-w4` proved `asAdtField?_isSome_inv_of_ctor` with **no `hnf`**, by `by_cases` on
the element's own endpoints: not-both-folded ⇒ its non-block route; both-folded
⇒ its **block** route.  ⛔ Live has only the first disjunct.

**1. Does that dissolve my chain lift's `cons`-case gap, given the block route?**
⭐ **Yes — and §20 already said so, in the conditional form.**  §20's verdict is
verbatim *"The element step is provable without the block route; the chain lift
is not.  The block route is unavoidable **at the chain level** precisely because
`hnf` does not propagate inward."*  ⇒ **with** the block route, nothing about
interiors is needed and the `cons` case goes through.  ⛔ **There is no
disagreement on the chain lift at all** — `-w4` proved the "given the block
route" half; I proved the "without it" half.

⚠ ⛔ **AND THAT FORCES A CORRECTION TO MY OWN §21 READING.**  §21 says the chain
lift *needs* `NoElementBothFolded`.  ⭐ **That is true only in the absence of the
block route.**  With the block route the lift needs **nothing** about interiors.
⇒ `NoElementBothFolded` is not "what the lift needs"; it is **what live would
need as a substitute for the missing arm.**  ⛔ The exclusivity theorem is
unaffected — it is a statement about two predicates — but its *interpretation*
is conditional, and §21 overstated it.

**2. Does any of this touch residue (a)?  ⛔ NO — and it cannot, structurally.**

⭐⭐⭐ The asymmetry is in the two views' **return types**, not in their cases:
* `AdtFieldsT.ha : a.HasAdtFields D T αs τs ctor left`, and
  `Value.HasAdtFields` is a **disjunction** —
  `(v = .adt T αs τs ∧ …) ∨ (∃ υs, v = .cons T n αs τs υs ∧ …)`.
  ⇒ ⭐ **a folded endpoint is admissible**, which is exactly the room
  `Gen.adtBlockFields?` occupies.  A block route is *possible* there.
* `Gen.asAdtArg?`'s output carries `PLift (a = .adt T αs τs)` **and**
  `PLift (b = .adt T αs' τs')` — **equations, not disjunctions** — in **all five**
  arms (`base`, `subst`, `declSub`, `flip`, `both`; checked at source).
  ⇒ ⛔⛔ **no arm that succeeds on a non-folded endpoint can be written at all**,
  because its own result type would assert a false equation.

⇒ ⭐⭐ **A block route can exist for `asAdtField?` because its endpoint
obligation is a DISJUNCTION; none can ever exist for `asAdtArg?` because its
endpoint obligation is an EQUATION.**  ⇒ **residue (a) is untouched by the block
route, and is untouchable by any block route.**

**3. ⇒ THE COUNT IS TWO** — and here is one sentence each, so the record cannot
merge them:

> ⭐ **My exclusivity theorem** is about *whether the substitute live would need
> for the missing block arm (`NoElementBothFolded`) could double as residue (a)'s
> invariant (`InteriorFolded`)* — and it cannot, because no chain satisfies both.
> ⭐ **`-w4`'s exhaustiveness theorem** is about *whether the element-level FIELD
> view needs any interior invariant when BOTH routes are present* — and it does
> not.
> ⭐ **Residue (a)** is about *the type-argument view `asAdtArg?` on the HEADER
> chain*, a different view on a different chain, whose endpoints are both folded
> by construction — reached only when `composeHeader` declines, i.e. at a place
> the field view never runs.

**4. ⚠ Do I need `hctor` too?  ⭐ I have it — DERIVED, not assumed.**
`-w4` isolates `hctor` as a hypothesis; `base_step_invariant` (§20) instead
*produces* it, from `UnfGate3.CtorOk T ctor a` plus the rule's own endpoint
equation, via `UnfGate3.adtFieldsV_ctor_left` / `…_ctor_right`.  ⚠ The trade-off
is exactly the one that separates us: deriving `hctor` requires casing on `h₀`'s
rule, and **that case analysis is where the `.adt` arm appears and forces `hnf`**.
⭐ `-w4` avoids the case split by assuming `hctor`; I avoid the assumption by
paying `hnf`.  ⛔ Neither is stronger overall. -/

/-- ⭐⭐⭐ **No block route can ever exist for the type-argument view.**  A
    restatement of §17's theorem in §21's vocabulary, recorded here because it is
    what makes residue (a) immune to the staging item: the obligation is an
    equation in the view's own result type, so there is no case to add. -/
theorem no_block_route_for_asAdtArg {a b : Value} (g : Gen D Δ Γ p a b)
    (hb : ¬ IsFoldedAdt b) : Gen.asAdtArg? g = none :=
  Gen.asAdtArg?_eq_none_of_right_not_adt g hb

/-! ## §23 — ⭐⭐⭐ RESIDUE (a), SECOND HORN: **THE INVARIANT IS TRUE BY
    CONSTRUCTION, AND IT IS THE PACKING THAT LOSES IT**

⭐⭐ Read the two structures, not the docstring:

```lean
structure AdtHeaderG … where            -- Step/Adt.lean:357
  hdr : Gen D Δ Γ p (.adt T αs τs) (.adt T αs' τs')      -- ⭐ BOTH ends folded, IN THE TYPE

structure AdtHeaderChain … where        -- Step/Adt.lean:495
  hdr : GenChain D Δ Γ p (.adt T αs τs) (.adt T αs' τs') -- ⛔ only the two ENDS
```

and the `cons` arm of `GenChain.asAdtHeader?` (`:534`, verbatim):
```lean
            refine some ⟨w.T, w.αs, w.τs, v.αs', v.τs', w.ha,
              (by rw [hargs.1]; exact v.hb), .cons w.hdr r.1, ?_, ?_, ?_, ?_⟩
```
where `w.hdr : Gen … (.adt w.T w.αs w.τs) (.adt w.T w.αs' w.τs')` and
`r.1 : GenChain … (.adt w.T w.αs' w.τs') (.adt w.T v.αs' v.τs')`.

⇒ ⭐⭐⭐ **the intermediate value is syntactically `Value.adt w.T w.αs' w.τs'`.**

⇒ ⛔ **`AdtHeaderChain`'s docstring — *"The elements need NOT agree on being
folded"* — is about the ELEMENTS' OWN endpoints being folded-vs-unfolded in the
ORIGINAL chain (`ha`/`hb` are `HasAdtArgs`, a disjunction), NOT about the header
chain it builds**, every element of which is `adt ≤ adt` by type.  ⭐ Mined, not
trusted: the docstring is true and is about a different thing.

⇒ ⭐⭐ **Residue (a)'s invariant is not missing from the mathematics — it is
destroyed by the PACKING**, when the element-typed chain is stored as
`hdr : GenChain … a b`, which existentially quantifies the interior. -/

/-- `InteriorFolded` survives an endpoint cast — `GenChain.castEnds` is
    `subst`-and-return. -/
theorem interiorFolded_castEnds {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) (h : InteriorFolded c) :
    InteriorFolded (GenChain.castEnds hx hy c).1 := by
  subst hx; subst hy; exact h

/-- ⭐⭐⭐ **RESIDUE (a)'s INVARIANT, RECOVERED FROM THE CONSTRUCTION.**  Every
    header chain `GenChain.asAdtHeader?` builds has all its interior values
    folded ADTs — which is exactly what `AdtHeaderChain`'s type forgets and what
    `GenChain.asAdtArg?` needs of every element.

    ⛔ This does **not** yet prove `asAdtArg?` fires: §12's three element cases
    (`subst`, `declSub`, `flip`/`both`) still stand between the two. -/
theorem interiorFolded_of_asAdtHeader? :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    ∀ hd ∈ GenChain.asAdtHeader? c, InteriorFolded hd.hdr
  | _, _, .single g, hd, hmem => by
      simp only [GenChain.asAdtHeader?] at hmem
      split at hmem
      · exact absurd hmem (by simp)
      · rw [Option.mem_def] at hmem
        injection hmem with h
        subst h
        trivial
  | _, _, .cons g c, hd, hmem => by
      simp only [GenChain.asAdtHeader?] at hmem
      split at hmem
      · rename_i w v hw hv
        rw [Option.mem_def] at hmem
        injection hmem with h
        subst h
        refine ⟨⟨_, _, _, rfl⟩, ?_⟩
        exact interiorFolded_castEnds _ _ _
          (interiorFolded_of_asAdtHeader? c v (Option.mem_def.mpr hv))
      · exact absurd hmem (by simp)

/-! ## §24 — ⛔⛔ `declSub`, CHECKED AT LAST: **`Normal` DOES NOT CONSTRAIN IT** —
    ⭐ AND THE CONSTRUCTION FILTER DOES THE JOB INSTEAD

§12 recorded `declSub` as *"the unchecked one"*.  Checked now, and the guess was
**wrong**:

⛔ `Gen.handOut?` (`Step/Normalise.lean:200`) has arms for exactly
`.subst _ (.var x) …`, `.subst _ (.lit l) …`, `.subst _ (.bot _) …`, plus
`flip`/`both` recursion, and **everything else falls to `| _ => none`**.
⇒ ⛔⛔ **a `declSub` is `handOut? = none` unconditionally, so `GenChain.Normal`
says NOTHING about it** — including a `declSub` whose declared types are type
**variables** whose substituted images are folded ADTs.  ⇒ on a general chain
that element has folded endpoints, is `Normal`, and `Gen.asAdtArg?` declines it.

⭐⭐⭐ **But residue (a) is about the HEADER chain, and there the filter is not
`Normal` — it is `asAdtHeader?` itself.**  Its two block arms read

```lean
  | .subst T_d σ αs αs' τs τs' … => exact match σ.adtArgs? with
        | none => none
  | .declSub T_d σ_c σ_p Γ_d αs τs … => exact match σ_c.adtArgs?, σ_p.adtArgs? with
        | _, _ => none
```

⇒ ⭐ **`asAdtHeader?` emits a block header only when the DECLARED types are
already ADT applications** — which is precisely `Gen.asAdtArg?`'s own
requirement on its `subst` and `declSub` arms.  ⇒ **both block cases close for
the header chain, and `Normal` is not needed for either.**

⚠ ⛔ **`base` is the case that genuinely still needs `NoRefl`**, and it is the one
`composeAdt`'s docstring already named: `Subtype-Cons`'s emitted header is its own
`hadt` premise, which **may be `Subtype-Refl`** — *"a chain element like
`Subtype-Cons ⟨…, hadt := Subtype-Refl, …⟩` makes the argument descent fail even
though the header view succeeded"*.  ⭐ That is why `composeHeader` **normalises**
the header chain before descending it, and `NoRefl` of `wn.1` is
`wn.2.2.1`.

⛔⛔ **⇒ THE PIVOT MOVES, AND IT IS NOW ONE FACT:** §23 proves `InteriorFolded`
of `hd.hdr`, and the filter facts above are about `hd.hdr`; but the descent runs
on **`wn.1`**, the *normalisation* of `hd.hdr`.  ⇒ ⭐ **what residue (a) now needs
is that `GenChain.normaliseFullFlip` PRESERVES both** — the interior-folded
invariant and the adt-shaped declared types.  ⛔ **Not proved, and not
attempted.** -/

/-- ⛔ **`GenChain.Normal` is vacuous on `declSub`.**  `Gen.handOut?` has no
    `declSub` arm, so every `declSub` reaches its `| _ => none`.

    ⭐ Recorded as a theorem because §12 listed the opposite as a *hope*, and a
    hope that a hypothesis covers a case is exactly the shape this project has
    been wrong about all day. -/
theorem handOut?_declSub_eq_none {T_d : TypeDecl} {σ_c σ_p : Value}
    {Γ_d : LftCtx} {αs : List (Option Lifetime)} {τs : List Value}
    {hD : D.WellFormed} {hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p}
    {hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ}
    {har_c : σ_c.ArityOk D} {har_p : σ_p.ArityOk D}
    {hwf_c : σ_c.WellFormed D T_d.tyVarCtx}
    {hwf_p : σ_p.WellFormed D T_d.tyVarCtx} :
    Gen.handOut? (Gen.declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p
      hwf_c hwf_p) = none := rfl

/-! ## §25 — ⭐⭐ THE PRESERVATION QUESTION, **REPORTED AS TWO**

### (i) the interior-folded invariant — ⭐ **the merge risk does NOT materialise**

The supervisor's first handle was: *"dropping an element MERGES two neighbours
and exposes a new interior value."*  ⛔ **It does not**, and the reason is at
source.  `GenChain.dropReflCons` (`Step/Normalise.lean:577`), refl branch:

```lean
      match hg : g.isRefl? with
      | some h => by
          have he := h.down
          subst he
          …  refine .inl ⟨c, ?_, ?_, ?_, ?_, hnorm.2, ?_, ?_, fun _ hS => hS.2⟩
```

⇒ ⭐ it `subst`s the reflexive element's own equation `a = m` and returns **`c`
itself** — the tail, verbatim.  **No cast, no merge, no new element.**  ⇒ the
result's interior values are a *sub-sequence* of the original's, and the
preservation step is literally `.2` (`interiorFolded_tail` below).

⛔ **Still unproved**: the same for `handOut`'s pass and for `pushFlips`, and the
fuel recursion that drives them.  ⭐ But (i)'s *hard* case — the one that would
have refuted it — is closed.

### (ii) adt-shaped declared types — ⭐ **no pass can manufacture a block**

`Gen.handOut?`'s arms, read in full:
* `.subst _ (.var x) …`, `.subst _ (.lit l) …`, `.subst _ (.bot _) …` — each
  `refine some ⟨.base h.1, …⟩`, i.e. ⭐ **a block is replaced by a `base`**;
* `.flip g₀` — `(Gen.handOut? g₀).map fun w => ⟨.flip w.1, …⟩`;
* `.both g₀ g₁` — `⟨.both w.1 g₁, …⟩` or `⟨.both g₀ v.1, …⟩`;
* ⛔ `| _ => none` — which catches `.base`, `.declSub`, and every `subst` whose
  declared type is **not** `.var`/`.lit`/`.bot`.

⇒ ⭐⭐ **`handOut?` never emits a `subst` or `declSub` at the head**: it removes
blocks or rebuilds `flip`/`both` wrappers around a handed-out child.  ⇒ **the
blocks surviving normalisation are a sub-collection of the original's**, so if
the original's declared types were ADT applications — which §38.2's
`asAdtHeader?` filter guarantees — so are the survivors'.

⚠ ⛔ **(i) and (ii) do NOT fall together**, exactly as warned: (i) is about
*endpoints* and is threatened by restructuring; (ii) is about *declared types*
and is threatened only by manufacture.  ⭐ **Neither threat materialises, and for
two different reasons.**

⛔⛔ **WHAT IS STILL NOT PROVED** — and I am not going to call this closed:
`GenChain.normaliseFull`'s fuel recursion and `GenChain.pushFlips` have not been
inducted over.  ⭐ Both parts now have a **mechanism** rather than a plausibility
argument, and the mechanism is `rfl`-checkable at the leaves — but the induction
is not written.  ⚠ Today's score on *"the induction is routine"* is **1 FOR /
7 AGAINST**; I am not adding an eighth. -/

/-- ⭐ **The `dropRefl` preservation step, in one projection.**  Dropping a
    reflexive head returns the tail verbatim, so the interior invariant descends
    to it by a projection — no cast lemma needed. -/
theorem interiorFolded_tail {a m b : Value} (g : Gen D Δ Γ p a m)
    (c : GenChain D Δ Γ p m b) (h : InteriorFolded (GenChain.cons g c)) :
    InteriorFolded c := h.2

/-- ⛔ **`handOut?` does not touch a `base`.**  With `handOut?_declSub_eq_none`
    (§24) this pins the `| _ => none` arm on both non-block forms, which is what
    makes (ii)'s "no pass manufactures a block" argument a reading of the
    definition rather than of its docstring. -/
theorem handOut?_base_eq_none {a b : Value} {h : SubtypeVT D Δ Γ p a b} :
    Gen.handOut? (Gen.base h) = none := rfl

/-! ## §26 — ⭐⭐ THE PRESERVATION INDUCTION, PASS BY PASS

`normaliseFullFlip` is three recursions, and each must be checked **as a
composition**, not just as a step — *"no single step merges" is not "no sequence
of steps merges"*:

```lean
  | n + 1, _, _, c, h =>                       -- GenChain.normaliseFull
      match GenChain.handOut c with
      | .inl w => match GenChain.normaliseFull n w.1 … with …
      | .inr hnorm => GenChain.dropRefls (c.decl + c.mass + 1) c hnorm.down …
```
```lean
  | n + 1, _, _, c, hn, hr, h =>               -- GenChain.pushFlips
      match GenChain.pushFlipStep c hn hr with
      | .inr hf => ⟨c, …⟩                      -- ⭐ identity
      | .inl w => let r := GenChain.pushFlips n w.1 … ; ⟨r.1, …⟩
```
⇒ ⭐ **both are tail-recursions on a single-step result.**  So a *composable*
step lemma — `InteriorFolded c → InteriorFolded (step c).1` — composes through
the fuel by structural induction on the fuel, with the `.inr` bases being the
identity or `dropRefls`.  ⇒ the composition adds nothing beyond the steps, and
that is checked here rather than assumed.

⭐⭐ **And the `handOut` step is preserved for a reason visible in a TYPE:**
`Gen.handOut?`'s payload is
```lean
    Option { g' : Gen D Δ Γ p a b // … }
```
⇒ **`g'` has the SAME endpoints `a b` as `g`.**  So replacing an element in place
cannot move any value in the chain, and `GenChain.handOut` only ever rebuilds
`.single`/`.cons` around such replacements. -/

/-- ⭐⭐ **The `handOut` pass preserves the interior invariant.**  Proved by
    induction on the chain; every `.inl` branch rebuilds the same `.single` /
    `.cons` skeleton around elements whose type pins their endpoints. -/
theorem interiorFolded_handOut :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → InteriorFolded c →
    ∀ w, GenChain.handOut c = PSum.inl w → InteriorFolded w.1
  | _, _, .single g, _, w, hw => by
      simp only [GenChain.handOut] at hw
      split at hw
      · exact absurd hw (by simp)
      · injection hw with h; subst h; trivial
  | _, _, .cons g c, hint, w, hw => by
      simp only [GenChain.handOut] at hw
      split at hw
      · exact absurd hw (by simp)
      · injection hw with h
        subst h
        exact ⟨hint.1, interiorFolded_handOut c hint.2 _ (by assumption)⟩
      · injection hw with h; subst h; exact hint
      · injection hw with h
        subst h
        exact ⟨hint.1, interiorFolded_handOut c hint.2 _ (by assumption)⟩

/-! ### ⛔⛔ `interiorFolded_dropReflCons` — ATTEMPTED AND WITHDRAWN

⚠ **Obituary, kept because the failure is informative.**  The same proof shape
that worked for `GenChain.handOut` (§26) does **not** work for
`GenChain.dropReflCons`:

```
simp only [GenChain.dropReflCons] at hw
  →  maximum recursion depth has been reached
  →  with `set_option maxRecDepth 10000`: (deterministic) timeout at `whnf`
```

⛔ **The definition does not unfold.**  The reason is visible at source: its refl
branch is
```lean
      | some h => by
          have he := h.down
          subst he
          …
```
— a `subst` **inside** the returned term, so the body is a transport whose
`whnf` re-elaborates the whole chain.  ⚠ `GenChain.handOut` has no such `subst`,
which is exactly why §26 went through and this did not.

⛔ **Not a proof that the statement is false** — it is unproved, and the
obstruction is mechanical, not mathematical. -/

/-- ⭐⭐ **The `pushFlip` step preserves the interior invariant.**  ⚠ Inspected
    rather than assumed: `GenChain.pushFlipStep` has **no `subst` in any arm**, so
    unlike `dropReflCons` it unfolds, and `Gen.pushFlip?`'s payload is
    `Option { g' : Gen D Δ Γ p a b // … }` — ⭐ **the same endpoints again**.

    ⇒ the proof is `handOut`'s, verbatim in shape. -/
theorem interiorFolded_pushFlipStep :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hn : c.Normal) →
    (hr : c.NoRefl) → InteriorFolded c →
    ∀ w, GenChain.pushFlipStep c hn hr = PSum.inl w → InteriorFolded w.1
  | _, _, .single g, _, _, _, w, hw => by
      simp only [GenChain.pushFlipStep] at hw
      split at hw
      · exact absurd hw (by simp)
      · injection hw with h; subst h; trivial
  | _, _, .cons g c, hn, hr, hint, w, hw => by
      simp only [GenChain.pushFlipStep] at hw
      split at hw
      · exact absurd hw (by simp)
      · injection hw with h
        subst h
        exact ⟨hint.1,
          interiorFolded_pushFlipStep c hn.2 hr.2 hint.2 _ (by assumption)⟩
      · injection hw with h; subst h; exact hint
      · injection hw with h
        subst h
        exact ⟨hint.1,
          interiorFolded_pushFlipStep c hn.2 hr.2 hint.2 _ (by assumption)⟩

/-! ### ⛔⛔ `interiorFolded_dropReflCons` — REMEDY TESTED, **INSUFFICIENT**

⚠ **Obituary, kept because the failure is now a measured result rather than a
first impression.**

**Attempt 1** — the shape that proved `GenChain.handOut` (§26) and
`GenChain.pushFlipStep`:
```
simp only [GenChain.dropReflCons] at hw
  →  maximum recursion depth has been reached
  →  with `set_option maxRecDepth 10000`: (deterministic) timeout at `whnf`
```

**Attempt 2** — ⭐ **this project's own doctrine's remedy**: case on
`hg : g.isRefl?` FIRST and `subst` the equation in the **proof**, so the term's
transport is over a proof of `a = a`:
```lean
      cases hg : g.isRefl? with
      | some h => have he := h.down; subst he
                  simp only [GenChain.dropReflCons, hg] at hw   -- ⛔ max recursion depth
      | none => simp only [GenChain.dropReflCons, hg] at hw     -- ⛔ max recursion depth
```
⛔⛔ **Both branches fail identically, and the `none` branch fails too** — which
is the diagnostic that matters: the `none` branch contains **no `subst` at all**.

⇒ ⭐⭐⭐ **The remedy is NECESSARY BUT NOT SUFFICIENT here, and the reason is
scope**: the doctrine's remedy makes an *arm* reducible, but `simp only [f]` must
first unfold **`f` itself**, and unfolding `GenChain.dropReflCons` elaborates
**the whole body — including the `subst`-carrying arm — before any branch is
selected.**  ⇒ ⛔ **a `subst` in ONE arm of a `def` poisons `simp only [f]` for
EVERY arm**, not just its own.

⭐ That is a strictly stronger statement of the doctrine than the one this
session recorded, and it is measured, not inferred: the `none` branch is the
control.

⛔ **Not a proof that the statement is false.**  It is unproved; the obstruction
is mechanical.  ⚠ **Next thing to try** (untested): avoid `simp only [f]`
entirely and use the equation lemmas `GenChain.dropReflCons.eq_1` /
`.eq_2` (or `.eq_def` under a `conv`), which select an arm **without**
elaborating the others. -/

/-- ⭐⭐⭐ **The `dropRefl` step preserves the interior invariant.**

    ⚠ **The tactic recipe matters and is recorded here**, because `simp only
    [GenChain.dropReflCons]` **cannot** work on this definition (measured: max
    recursion depth, then `whnf` timeout, in *both* arms — including the arm with
    no `subst`).  What works is:
    1. `rw [GenChain.dropReflCons.eq_def]` — ⭐ substitutes the body **without**
       reducing it, which is exactly what `simp only [f]` cannot do;
    2. `split` **twice** — the generated body opens with a trivial re-naming
       `match` before the real `match hg : g.isRefl?`;
    3. in each reflexive arm, `subst` the element's own equation **in the proof**,
       which makes the term's `Eq.ndrec` transport reduce on its own. -/
theorem interiorFolded_dropReflCons :
    {a m b : Value} → (g : Gen D Δ Γ p a m) → (c : GenChain D Δ Γ p m b) →
    (hnorm : (GenChain.cons g c).Normal) →
    InteriorFolded (GenChain.cons g c) →
    ∀ w, GenChain.dropReflCons g c hnorm = PSum.inl w → InteriorFolded w.1
  | _, _, _, g, c, hnorm, hint, w, hw => by
      rw [GenChain.dropReflCons.eq_def] at hw
      split at hw
      split at hw
      · rename_i h _
        have he := h.down
        subst he
        injection hw with h'
        subst h'
        exact hint.2
      · split at hw
        · split at hw
          · rename_i h _
            have he := h.down
            subst he
            injection hw with h'
            subst h'
            trivial
          · exact absurd hw (by simp)
        · split at hw
          · exact absurd hw (by simp)
          · injection hw with h'
            subst h'
            exact ⟨hint.1,
              interiorFolded_dropReflCons _ _ _ hint.2 _ (by assumption)⟩

/-- ⭐⭐ **Wrapper 1: the `pushFlips` fuel recursion preserves the invariant.**
    Induction on the fuel over `interiorFolded_pushFlipStep`; the `.inr` base is
    the identity. -/
theorem interiorFolded_pushFlips :
    (n : Nat) → {a b : Value} → (c : GenChain D Δ Γ p a b) → (hn : c.Normal) →
    (hr : c.NoRefl) → (hf : c.flipCount < n) → InteriorFolded c →
    InteriorFolded (GenChain.pushFlips n c hn hr hf).1
  | 0, _, _, _, _, _, hf, _ => absurd hf (by omega)
  | n + 1, _, _, c, hn, hr, hf, hint => by
      rw [GenChain.pushFlips.eq_def]
      dsimp only
      split
      · exact hint
      · exact interiorFolded_pushFlips n _ _ _ _
          (interiorFolded_pushFlipStep c hn hr hint _ (by assumption))

/-- ⭐⭐ **Wrapper 2: the `dropRefls` fuel recursion.** -/
theorem interiorFolded_dropRefls :
    (n : Nat) → {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnorm : c.Normal) →
    (h : c.decl + c.mass < n) → InteriorFolded c →
    ∀ w, GenChain.dropRefls n c hnorm h = PSum.inr w → InteriorFolded w.1
  | 0, _, _, _, _, h, _, _, _ => absurd h (by omega)
  | n + 1, _, _, c, hnorm, h, hint, w, hw => by
      rw [GenChain.dropRefls.eq_def] at hw
      dsimp only at hw
      split at hw
      · exact absurd hw (by simp)
      · split at hw
        · injection hw with h'
          subst h'
          exact hint
        · split at hw
          · exact absurd hw (by simp)
          · injection hw with h'
            subst h'
            exact interiorFolded_dropRefls n _ _ _
              (interiorFolded_dropReflCons _ _ _ hint _ (by assumption))
              _ (by assumption)

/-- ⭐⭐ **Wrapper 3: the `normaliseFull` fuel recursion.** -/
theorem interiorFolded_normaliseFull :
    (n : Nat) → {a b : Value} → (c : GenChain D Δ Γ p a b) → (h : c.decl < n) →
    InteriorFolded c →
    ∀ w, GenChain.normaliseFull n c h = PSum.inr w → InteriorFolded w.1
  | 0, _, _, _, h, _, _, _ => absurd h (by omega)
  | n + 1, _, _, c, h, hint, w, hw => by
      rw [GenChain.normaliseFull.eq_def] at hw
      dsimp only at hw
      split at hw
      · split at hw
        · exact absurd hw (by simp)
        · injection hw with h'
          subst h'
          exact interiorFolded_normaliseFull n _ _
            (interiorFolded_handOut c hint _ (by assumption)) _ (by assumption)
      · exact interiorFolded_dropRefls _ _ _ _ hint _ hw

/-- ⭐⭐⭐ **THE PRESERVATION LEMMA, ASSEMBLED.**  `normaliseFullFlip` preserves
    the interior-folded invariant — which is the bridge §23 and §38.2 needed
    between `hd.hdr` and the chain the type-argument descent actually runs on. -/
theorem interiorFolded_normaliseFullFlip :
    (n : Nat) → {a b : Value} → (c : GenChain D Δ Γ p a b) → (h : c.decl < n) →
    InteriorFolded c →
    ∀ w, GenChain.normaliseFullFlip n c h = PSum.inr w → InteriorFolded w.1
  | n, _, _, c, h, hint, w, hw => by
      rw [GenChain.normaliseFullFlip.eq_def] at hw
      dsimp only at hw
      split at hw
      · exact absurd hw (by simp)
      · injection hw with h'
        subst h'
        exact interiorFolded_pushFlips _ _ _ _ _
          (interiorFolded_normaliseFull n c h hint _ (by assumption))

/-! ## §27 — ⭐⭐⭐ (ii): **NO PASS EVER TOUCHES A BLOCK** — every arm pinned by `rfl`

(ii) asks whether normalisation can disturb the *declared types* of `subst` /
`declSub` elements, which §38.2's `asAdtHeader?` filter guarantees are ADT
applications.  ⭐ The answer is that **no pass modifies a block at all**, and
every relevant arm is now a machine-checked `rfl` rather than a reading:

| pass | on `.base` | on `.subst` | on `.declSub` |
|---|---|---|---|
| `Gen.handOut?` | `none` (§25) | replaced by a **`base`** at `.var`/`.lit`/`.bot`; `none` otherwise | ⛔ `none` (§24) |
| `Gen.pushFlip?` | `none` (below) | ⛔ `none` (below) | ⛔ `none` (below) |
| `dropReflCons` | drops elements / rebuilds `.cons g w.1` — ⭐ elements themselves untouched (§42.1) |

⇒ ⭐⭐ **a block is only ever removed or carried, never rewritten** — so if the
chain's blocks had ADT-shaped declared types on entry, so do the survivors.

⛔⛔ **WHAT IS STILL NOT WRITTEN**: the inductive statement itself — a
`BlockAdtShaped` predicate plus three step lemmas and four wrapper inductions,
mirroring (i) exactly.  ⭐ (ii)'s *mechanism* is now fully pinned; its *induction*
is not.  ⚠ **(ii) is therefore no longer a reading of arms — it is a reading of
five `rfl` theorems — but it is still not a theorem about chains.** -/

/-- ⛔ `Gen.pushFlip?` never rewrites a `subst` block. -/
theorem pushFlip?_subst_eq_none {T_d : TypeDecl} {σ : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {hv : WfVariance D false p T_d σ} {hwf : σ.WellFormed D T_d.boundTyVarCtx}
    {har : σ.ArityOk D} {hα} {hτsh} {hok} {ps} :
    Gen.pushFlip? (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d σ αs αs'
      τs τs' hv hwf har hα hτsh hok ps) = none := rfl

/-- ⛔ `Gen.pushFlip?` never rewrites a `declSub` block. -/
theorem pushFlip?_declSub_eq_none {T_d : TypeDecl} {σ_c σ_p : Value}
    {Γ_d : LftCtx} {αs : List (Option Lifetime)} {τs : List Value}
    {hD : D.WellFormed} {hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p}
    {hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ}
    {har_c : σ_c.ArityOk D} {har_p : σ_p.ArityOk D}
    {hwf_c : σ_c.WellFormed D T_d.tyVarCtx}
    {hwf_p : σ_p.WellFormed D T_d.tyVarCtx} :
    Gen.pushFlip? (Gen.declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p
      hwf_c hwf_p) = none := rfl

/-- ⛔ `Gen.pushFlip?` does not touch a `base` either. -/
theorem pushFlip?_base_eq_none {a b : Value} {h : SubtypeVT D Δ Γ p a b} :
    Gen.pushFlip? (Gen.base h) = none := rfl

/-! ## §29 — ⭐⭐⭐ `both` IS SERVED, AND `p ≠ .invariant` WAS NEVER AN EXCLUSION

⭐ Verified in **this** tree before use:
* `Gen.both` (`SubtypeTGen.lean:191`) — `… .covariant a b → … .covariant b a →`
  **`Gen D Δ Γ .invariant a b`**;
* `HeaderReach.both_asAdtArg?_isSome` (`Scratch/HeaderReach.lean:637`) — ⛔ **no
  polarity hypothesis**, and by `Gen.both`'s type its conclusion **is** a
  statement at `.invariant`.

⇒ ⛔⛔ **`p ≠ .invariant` on a `both` element is not a restriction of the case; it
is FALSE of every element of that shape.**  ⭐ Anything discharged by
`absurd … hp` there was discharged **vacuously**, and deleting `hp` leaves the
case **unhandled**.

⚠⚠ **Third instance today of "`absurd` is not an exclusion", and the worst kind:**
1. `gate3_guard_of_allBase'`'s `absurd hend hnf` — hides a **reachable** case
   behind a **satisfiable** hypothesis;
2. §15's `gate3_of_allBase'` `subst` case, `absurd hab (by simp […])` — same
   species, mine;
3. ⭐ **`both` under `p ≠ .invariant`** — hides the **only** case behind an
   **unsatisfiable** one.
⇒ ⭐ 1 and 2 are *under-coverage*; 3 is *non-coverage disguised as coverage*. -/

/-- A `Gen` element is a `both`. -/
def Gen.IsBoth : {p : Variance} → {a b : Value} → Gen D Δ Γ p a b → Prop
  | _, _, _, .both _ _ => True
  | _, _, _, _ => False

/-- ⭐ **A `both` element's polarity IS `.invariant`** — read off its own
    constructor, not assumed. -/
theorem invariant_of_isBoth {a b : Value} (g : Gen D Δ Γ p a b) (hb : Gen.IsBoth g) :
    p = Variance.invariant := by
  cases g with
  | both _ _ => rfl
  | base _ => exact hb.elim
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact hb.elim
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact hb.elim
  | flip _ => exact hb.elim

/-- ⛔⛔ **`p ≠ Variance.invariant` is UNSATISFIABLE on a `both` element.**  The
    polarity there is not a variable to be restricted — the constructor fixes it.

    ⭐ Stated so the vacuity is a theorem rather than a remark: any proof whose
    `both` case ends `absurd … hp` proves **nothing** about that case. -/
theorem not_isBoth_of_ne_invariant {a b : Value} (hp : p ≠ Variance.invariant)
    (g : Gen D Δ Γ p a b) (hb : Gen.IsBoth g) : False :=
  hp (invariant_of_isBoth g hb)

/-- ⭐ **The `both` element case of the assembly, re-derived in live.**  Consumes
    only shipped `HeaderReach` material; ⛔ the `.invariant` arm of
    `Gen.adtBlockFields?` is **not** involved. -/
theorem singleBoth_asAdtArg?_isSome {x y : Value}
    (g : Gen D Δ Γ Variance.covariant x y)
    (g' : Gen D Δ Γ Variance.covariant y x)
    (h : g.asAdtArg?.isSome = true) (h' : g'.asAdtArg?.isSome = true) :
    (GenChain.asAdtArg? (GenChain.single (Gen.both g g'))).isSome = true := by
  have hb := HeaderReach.both_asAdtArg?_isSome g g' h h'
  cases hx : Gen.asAdtArg? (Gen.both g g') with
  | none => rw [hx] at hb; simp at hb
  | some w => simp [GenChain.asAdtArg?, hx]

/-! ## §30 — ⛔⛔ (ii)'s BLOCK, SPELLED OUT — AND THE NAMED ROUTE **TESTED AND FAILED**

### The obligation, with its full binder list
```lean
∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
  (g : Gen D Δ Γ p a b),
  Gen.BlockAdtShaped g →
  ∀ w, Gen.handOut? g = some w → Gen.BlockAdtShaped w.1
```
(plus the identical statement for `Gen.pushFlip?`).  ⭐ Everything above it — the
three chain-level step lemmas and the four fuel wrappers — has a working template
from (i); **this element-level lemma is the only thing missing.**

### Is it the `subst`-poisoning family?  ⛔ **No — it is worse, and different**
| | `dropReflCons` (mode 2) | `Gen.handOut?` (mode 3) |
|---|---|---|
| `simp only [f]` | ⛔ recursion depth → `whnf` timeout | ⛔ **no equations exist** |
| `rw [f.eq_def]` | ✅ **works** | ⛔ **`Failed to realize constant`** |
| cause | a `subst` inside one arm | ⛔ **overlapping patterns**: `.subst _ (.var x) …` … then `| _ => none`; Lean cannot solve the overlap obligation |

⇒ ⛔ **the mode-2 recipe does not apply**, because it begins with `rw [f.eq_def]`
and that constant **cannot be realized.**

### ⭐ Is the block STRUCTURAL or MECHANICAL?  **Mechanical.**
The function computes: **five** `rfl` theorems about it are landed and green —
`handOut?_base_eq_none`, `handOut?_declSub_eq_none`, `pushFlip?_base_eq_none`,
`pushFlip?_subst_eq_none`, `pushFlip?_declSub_eq_none`.  ⛔ Only *equation-lemma
generation* fails, not evaluation.

### ⛔⛔⛔ **RETRACTION — MY REFUTATION OF THE ROUTE WAS INVALID**

⚠ An earlier revision of this section reported the *"prove it shape by shape with
`rfl`"* route **refuted**, on this probe:
```lean
theorem probe_flip_reduces (g₀ : Gen D Δ Γ p a b) :
    (Gen.handOut? (Gen.flip g₀)).isSome = (Gen.handOut? g₀).isSome := rfl
  →  ⛔ Not a definitional equality
```
⛔⛔ **That probe does not test what I claimed.**  Isolated on plain `Option`,
with no `Gen` and no `handOut?` anywhere:
```lean
theorem probe_map_isSome (x : Option Nat) (f : Nat → Nat) :
    (x.map f).isSome = x.isSome := rfl
  →  ⛔ Not a definitional equality: (Option.map f x).isSome is not
     definitionally equal to x.isSome
```
⇒ ⭐⭐⭐ **the failure is a property of `Option.map` on a STUCK argument, and has
nothing to do with `Gen.handOut?` unfolding.**  The `.flip` arm's reduction was
never tested.

⚠ **And the companion probe was equally uninformative**: `.flip (.base h)`
*passed* only because `Gen.handOut? (Gen.base h)` reduces to `none`, so both
sides became `false` — ⛔ **again not a test of the matcher.**

⇒ ⛔ **Route status: UNTESTED, not refuted.**  ⭐ The correct probe states the
unfolding itself —
`Gen.handOut? (Gen.flip g₀) = (Gen.handOut? g₀).map (fun w => ⟨.flip w.1, …⟩)` —
rather than an `isSome` shortcut that discards the very structure in question.

⭐ **`Gen.handOut?.match_1` EXISTS** (`#check` accepted), so mode 3's fallback is
also still open.

⚠⚠ **Doctrine, paid for twice in two rounds**: *"a probe that can fail for a
reason unrelated to the question answers a different question."*  ⛔ I probed
before reporting — which was right — ⭐ **but I did not check that the probe could
only fail for the reason under test**, and a negative result from such a probe is
worth **nothing**.

### ⇒ WHAT REMAINS (both untried, neither refuted)
1. ⭐ the `rfl` unfolding stated **as the `.map` equation**;
2. ⭐ `Gen.handOut?.match_1` and its splitter equations.

⛔ **Per instruction I stopped here rather than spending rounds silently.** -/

/-! ## §31 — ⭐⭐⭐ MODE 3 HAS A REMEDY: ROUTE 1 **WORKS**

⚠ **Probed with a control this time, per §30's doctrine.**  A toy reproduction of
the same shape — overlapping patterns plus a recursive `.map` arm — was built
first on the simplest type that could exhibit the failure:

```lean
inductive Toy | base : Nat → Toy | wrap : Toy → Toy
def toyF : Toy → Option Nat
  | .base 0 => some 0
  | .wrap t => (toyF t).map (· + 1)
  | _       => none

#check @toyF.eq_def                                              -- ✅ EXISTS
theorem toy_wrap (t : Toy) : toyF (.wrap t) = (toyF t).map (· + 1) := rfl   -- ✅
theorem toy_wrap_isSome (t : Toy) : (toyF (.wrap t)).isSome = (toyF t).isSome := rfl
                                                                 -- ⛔ FAILS
```
⇒ ⭐⭐ **the toy reproduces BOTH outcomes**: the `.map` equation holds by `rfl`,
and the `.isSome` shortcut fails.  ⛔ **Confirming that §30's negative was an
artefact of the shortcut, on a type with no `Gen` in it at all.**
⚠ ⭐ And a second correction falls out: **`toyF.eq_def` EXISTS** — so *overlapping
patterns alone* do not block equation generation.  ⛔ `Gen.handOut?`'s failure
must come from something narrower (its **nested** pattern `.subst _ (.var x) …`
under dependent indices).  ⭐ Mode 3's diagnosis is therefore sharper than
"overlapping patterns": **overlapping NESTED patterns under dependent types.**

⇒ ⭐⭐⭐ **THE MODE-3 REMEDY**: state the arm's **own equation** — the actual
right-hand side — and prove it `:= rfl`.  ⛔ Never an `isSome`/`map`-collapsing
shortcut, which is not definitional for a stuck argument. -/

/-- ⭐⭐⭐ **Mode 3's remedy, demonstrated on the real function.**  This is the
    `.flip` arm of `Gen.handOut?`, stated as its own equation and proved by
    `rfl` — the unfolding §30 wrongly reported unavailable. -/
theorem handOut?_flip {a b : Value} (g₀ : Gen D Δ Γ p a b) :
    Gen.handOut? (Gen.flip g₀) = (Gen.handOut? g₀).map (fun w =>
      ⟨.flip w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
        fun S hS => Gen.Uses.flip hS (w.2.2.2.2.2 S (Gen.Uses.of_flip hS))⟩) := rfl

/-- ⭐⭐ **Mode-3 remedy applied to the `.both` arm.**  The payload is copied
    verbatim from `Gen.handOut?`; ⭐ by proof irrelevance only the `.1` component
    has to match, but the `Prop` fields must still be *supplied*, so the copy is
    the cheapest route. -/
theorem handOut?_both {a b : Value} (g₀ : Gen D Δ Γ Variance.covariant a b)
    (g₁ : Gen D Δ Γ Variance.covariant b a) :
    Gen.handOut? (Gen.both g₀ g₁) =
      ((Gen.handOut? g₀).map (fun w => ⟨.both w.1 g₁, by
          have := w.2.1
          simp only [Gen.npromoAt]; omega, by
          have := w.2.2.1
          simp only [Gen.declSize]; omega, by
          intro s hs
          simp only [Gen.roots, List.mem_append] at hs
          rcases hs with hs | hs
          · exact (w.2.2.2.1 s hs).mono (by
              simp only [Gen.roots]; exact List.subset_append_left _ _)
          · exact Roots.Covers.refl (by
              simp only [Gen.roots, List.mem_append]; exact Or.inr hs), by
          simp only [Gen.nodes]
          exact append_sublist_append w.2.2.2.2.1 (List.Sublist.refl _),
          fun S hS => Gen.Uses.both hS (w.2.2.2.2.2 S (Gen.Uses.of_both hS).1)
            (Gen.Uses.of_both hS).2⟩)).orElse
        (fun _ => (Gen.handOut? g₁).map (fun v => ⟨.both g₀ v.1, by
          have := v.2.1
          simp only [Gen.npromoAt]; omega, by
          have := v.2.2.1
          simp only [Gen.declSize]; omega, by
          intro s hs
          simp only [Gen.roots, List.mem_append] at hs
          rcases hs with hs | hs
          · exact Roots.Covers.refl (by
              simp only [Gen.roots, List.mem_append]; exact Or.inl hs)
          · exact (v.2.2.2.1 s hs).mono (by
              simp only [Gen.roots]; exact List.subset_append_right _ _), by
          simp only [Gen.nodes]
          exact append_sublist_append (List.Sublist.refl _) v.2.2.2.2.1,
          fun S hS => Gen.Uses.both hS (Gen.Uses.of_both hS).1
            (v.2.2.2.2.2 S (Gen.Uses.of_both hS).2)⟩)) := rfl

/-! ### ⛔ (ii)'s ELEMENT LEMMA — FOUR ARMS SERVED, ONE PLUMBING ITEM OPEN

⭐ With `handOut?_flip` and `handOut?_both` the **recursive** arms are unblocked —
they were the item §30 wrongly called refuted:
* `.flip g₀` → `rw [handOut?_flip]`, `Option.map_eq_some_iff`, IH; and
  `Gen.BlockAdtShaped (.flip v.1)` **is** `Gen.BlockAdtShaped v.1` by definition;
* `.both g₀ g₁` → `rw [handOut?_both]`, then case on `Gen.handOut? g₀`;
* `.base` / `.declSub` → the `rfl` facts of §24–§25.

⛔ **What is still open is the `.subst` arm, and it is PLUMBING, not mathematics.**
Under `Gen.BlockAdtShaped` the hypothesis is `(Value.adtArgs? σ).isSome = true`,
and `Value.adtArgs?` accepts exactly `.adt` and `.cons` — ⭐ neither of which
`Gen.handOut?` fires on, so the arm is **vacuous**.  ⚠ Extracting that needs an
inversion helper
```lean
(Value.adtArgs? σ).isSome = true →
  (∃ U βs σs, σ = .adt U βs σs) ∨ (∃ U n βs σs υs, σ = .cons U n βs σs υs)
```
followed by a substitution of `σ`, which a direct `match σ, hb, hw with` cannot
do because `σ` occurs in the element's own `WfVariance`/`WellFormed` fields
(*"Application type mismatch … `WfVariance D false p T_d σ` … expected
`WfVariance D false p T_d (Value.var a✝)`"*).

⛔ **Attempted this round and withdrawn rather than left broken.**  ⚠ Labelled
**plumbing** deliberately — ⭐ and per the standard I set myself two rounds ago,
that label is a *prediction*: ⛔ **if it turns out to be more, it will be
reported as such.** -/

/-- ⭐ `Gen.handOut?` declines a `subst` whose declared type is a folded ADT. -/
theorem handOut?_subst_adt {T_d : TypeDecl} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {hv hwf har hα hτsh hok ps} :
    Gen.handOut? (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (Value.adt U βs σs) αs αs' τs τs' hv hwf har hα hτsh hok ps) = none := rfl

/-- ⭐ …and one whose declared type is a constructor value. -/
theorem handOut?_subst_cons {T_d : TypeDecl} {U : String} {n : Nat}
    {βs : List (Option Lifetime)} {σs υs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {hv hwf har hα hτsh hok ps} :
    Gen.handOut? (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (Value.cons U n βs σs υs) αs αs' τs τs' hv hwf har hα hτsh hok ps)
      = none := rfl

/-- ⭐ **Inversion for `Value.adtArgs?`, stated about `Value` alone** — no `Gen`,
    so no dependent-index entanglement. -/
theorem adtArgs?_isSome_shape {σ : Value}
    (h : (Value.adtArgs? σ).isSome = true) :
    (∃ U βs σs, σ = Value.adt U βs σs) ∨
    (∃ U n βs σs υs, σ = Value.cons U n βs σs υs) := by
  cases σ with
  | adt U βs σs => exact Or.inl ⟨U, βs, σs, rfl⟩
  | cons U n βs σs υs => exact Or.inr ⟨U, n, βs, σs, υs, rfl⟩
  | var _ => exact absurd h (by simp [Value.adtArgs?])
  | lit _ => exact absurd h (by simp [Value.adtArgs?])
  | bot _ => exact absurd h (by simp [Value.adtArgs?])
  | box _ => exact absurd h (by simp [Value.adtArgs?])
  | tuple _ => exact absurd h (by simp [Value.adtArgs?])
  | mutBorrow _ _ _ => exact absurd h (by simp [Value.adtArgs?])
  | shrBorrow _ _ => exact absurd h (by simp [Value.adtArgs?])
  | mutLoan _ _ => exact absurd h (by simp [Value.adtArgs?])
  | shrLoan _ _ => exact absurd h (by simp [Value.adtArgs?])

/-- ⭐⭐⭐ **(ii)'s ELEMENT LEMMA — 5 of 5 arms.** -/
theorem blockAdtShaped_handOut? : {p : Variance} → {a b : Value} →
    (g : Gen D Δ Γ p a b) → Gen.BlockAdtShaped g →
    ∀ w, Gen.handOut? g = some w → Gen.BlockAdtShaped w.1
  | _, _, _, .base _, _, w, hw => by
      rw [handOut?_base_eq_none] at hw; exact absurd hw (by simp)
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, _, w, hw => by
      rw [handOut?_declSub_eq_none] at hw; exact absurd hw (by simp)
  | _, _, _, .subst _ σ _ _ _ _ _ _ _ _ _ _ _, hb, w, hw => by
      rcases adtArgs?_isSome_shape hb with ⟨U, βs, σs, rfl⟩ | ⟨U, n, βs, σs, υs, rfl⟩
      · rw [handOut?_subst_adt] at hw; exact absurd hw (by simp)
      · rw [handOut?_subst_cons] at hw; exact absurd hw (by simp)
  | _, _, _, .flip g₀, hb, w, hw => by
      rw [handOut?_flip] at hw
      simp only [Option.map_eq_some_iff] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact blockAdtShaped_handOut? g₀ hb v hv
  | _, _, _, .both g₀ g₁, hb, w, hw => by
      rw [handOut?_both] at hw
      cases h0 : Gen.handOut? g₀ with
      | some v =>
          rw [h0] at hw
          simp only [Option.map_some, Option.orElse_some,
            Option.some.injEq] at hw
          subst hw
          exact ⟨blockAdtShaped_handOut? g₀ hb.1 v h0, hb.2⟩
      | none =>
          rw [h0] at hw
          simp only [Option.map_none, Option.orElse_none,
            Option.map_eq_some_iff] at hw
          obtain ⟨v, hv, rfl⟩ := hw
          exact ⟨hb.1, blockAdtShaped_handOut? g₁ hb.2 v hv⟩

/-- Every element of the chain has ADT-shaped declared types. -/
def GenChain.AllBlockAdtShaped : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.BlockAdtShaped g
  | _, _, .cons g c => Gen.BlockAdtShaped g ∧ GenChain.AllBlockAdtShaped c

/-- ⭐⭐ **(ii)'s `handOut` chain step** — `interiorFolded_handOut`'s proof
    verbatim in shape, over the element lemma instead of the endpoint fact. -/
theorem allBlockAdtShaped_handOut :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    GenChain.AllBlockAdtShaped c →
    ∀ w, GenChain.handOut c = PSum.inl w →
      GenChain.AllBlockAdtShaped w.1
  | _, _, .single g, hb, w, hw => by
      simp only [GenChain.handOut] at hw
      split at hw
      · exact absurd hw (by simp)
      · injection hw with h
        subst h
        exact blockAdtShaped_handOut? g hb _ (by assumption)
  | _, _, .cons g c, hb, w, hw => by
      simp only [GenChain.handOut] at hw
      split at hw
      · exact absurd hw (by simp)
      · injection hw with h
        subst h
        exact ⟨hb.1, allBlockAdtShaped_handOut c hb.2 _ (by assumption)⟩
      · injection hw with h
        subst h
        exact ⟨blockAdtShaped_handOut? g hb.1 _ (by assumption), hb.2⟩
      · injection hw with h
        subst h
        exact ⟨blockAdtShaped_handOut? g hb.1 _ (by assumption),
          allBlockAdtShaped_handOut c hb.2 _ (by assumption)⟩

/-! ## §32 — ⛔⛔ `Gen.pushFlip?` — **ROUTE 1 DOES NOT TRANSFER, AND THE REASON IS
    STRUCTURAL**

⚠ Checked at source **before** transcribing, because the supervisor flagged that
`refine`-with-`?_` payloads may not behave like `handOut?`'s inline anonymous
constructors.  ⭐ The obstruction turned out to be **elsewhere**, and it is
sharper.

`Gen.pushFlip?`'s pattern list (`PushFlip.lean:104–`):
```lean
  | .base _        => none
  | .subst   … => none
  | .declSub … => none
  | .flip (.base h) => match hres : (Gen.base h.reverseVariance).isRefl? with …   -- ⚠ 4th
  | .flip g₀        => (Gen.pushFlip? g₀).map fun w => by refine ⟨.flip w.1, ?_, …⟩ -- 5th
  | .both (.base (.covariant h₀)) (.base (.covariant h₁)) => by refine …            -- ⚠ 6th
  | .both g₀ g₁     => …                                                           -- 7th
```

⛔⛔ **The patterns are nested ON THE CHILD, not merely on the element.**  ⇒ the
unconditional equation that carried `handOut?`
```lean
    Gen.pushFlip? (Gen.flip g₀) = (Gen.pushFlip? g₀).map …          -- ⛔ FALSE here
```
**does not hold for `g₀ = .base h`**, because the *fourth* pattern catches that
case first.  ⭐ `handOut?`'s `.flip g₀` arm had no such competitor, which is
exactly why route 1 was unconditional there.

⚠⚠ **And a second obstruction stacks on it**: the 4th arm's body is
`match hres : … .isRefl? with` — ⭐ **a discriminant-binding match, i.e. mode 1**,
inside an arm reached only through mode-3 nesting.
⇒ ⛔ **`Gen.pushFlip?` is the first function seen today that combines mode 1 and
mode 3.**

### ⭐ THE ROUTE THAT REMAINS — per-child-shape equations, not one equation
⭐ For the three block/base child shapes the *result* is stated directly and is
much simpler than a `.map` form:
```lean
Gen.pushFlip? (Gen.flip (Gen.subst   …)) = none     -- since pushFlip? (subst …) = none
Gen.pushFlip? (Gen.flip (Gen.declSub …)) = none
```
⛔ and only the genuinely recursive children (`.flip (.flip _)`, `.flip (.both _ _)`,
and the two `both` arms) need the `.map` form with its payload transcribed;
⚠ the `.base`-child arms additionally need `split` for the inner `isRefl?` match.

⛔ **Not written.**  ⭐ **Reported as a finding rather than attempted-and-abandoned**:
the shape of the work is now known and is larger than `handOut?`'s by a factor of
the child-case split.  ⚠ **I did not re-use the "laborious, not hard" label**, and
this is why. -/

/-! ⚰ **OBITUARY — `pushFlip?_flip_subst` was a DUPLICATE and has been removed.**
    It restated, under the **same name**, `FlipFrontGap.pushFlip?_flip_subst`
    (`Scratch/FlipFrontGap.lean:104`), and again in other words
    `ForgetCoverage.Gen.pushFlip?_flip_subst_eq_none` (`:5057`).  ⛔ Both are
    committed and tracked; ⚠ **neither was in this module's import closure**, so a
    name-grep of what I could see reported "absent" with full confidence.
    ⭐ **Fix adopted: run a transitive import-closure walk before pricing an
    item**, not a grep of the visible modules. -/

/-- ⭐ …and over a `declSub` block. -/
theorem pushFlip?_flip_declSub {T_d : TypeDecl} {σ_c σ_p : Value}
    {Γ_d : LftCtx} {αs : List (Option Lifetime)} {τs : List Value}
    {hD : D.WellFormed} {hsub : SubtypeV D T_d.tyVarCtx Γ_d p σ_c σ_p}
    {hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ}
    {har_c : σ_c.ArityOk D} {har_p : σ_p.ArityOk D}
    {hwf_c : σ_c.WellFormed D T_d.tyVarCtx}
    {hwf_p : σ_p.WellFormed D T_d.tyVarCtx} :
    Gen.pushFlip? (Gen.flip (Gen.declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok
      har_c har_p hwf_c hwf_p)) = none := rfl

/-! ## §33 — ⛔ THE COLLAPSE CHECK: **NO**, AND THE `.both` SQUARE PRICED

### ⛔ (1) Can the element lemma come from `pushFlip?`'s NINE bundled conjuncts?  **No.**
`Gen.pushFlip?`'s payload (`PushFlip.lean:97–103`) reports
`npromoAt =` · `declSize =` · `mass ≤` · `flipCount <` · roots-covers ·
`nodes.Subperm` · `handOut? = none →` · `isRefl? = none →` · `Uses S →`.

⛔ **None of the nine constrains the declared type's SHAPE.**  The two nearest, and
exactly how each falls short:
* ⭐ **`Uses` (#9)** — `Gen.Uses` (`SubtypeTGen.lean:375`) reads
  `| .subst _ _ _ _ _ _ _ _ _ _ _ _ _, S => S.subst`: it records **which
  constructor** the element is, ⛔ **and discards every argument.**  ⇒ a `subst`
  over `.var x` and a `subst` over `.adt U βs σs` have **identical `Uses`**.
* ⭐ **`declSize` (#2)** — `Gen.declSize` (`SubtypeTMeasure.lean:777`) is
  `| .subst _ σ … => sizeOf σ`.  ⚠ **This is the only conjunct that mentions `σ`
  at all**, and it mentions it through `sizeOf`, ⛔ **which is not injective** —
  a number cannot pin a shape.

⇒ ⛔ **The item does not collapse**, and the conjunct that comes closest and falls
short is **#2**.  ⭐ Reported as a negative because a negative here justifies the
square.

### ⛔ (2) And mode 2's route is closed for this function too
```
#check @Gen.pushFlip?.eq_def
  →  Failed to realize constant: failed to generate equational theorem for
     `Gen.pushFlip?` — failed to solve overlap assumption
```
⇒ ⭐ **`pushFlip?` is mode 3 as well**, so `rw [eq_def]` is unavailable exactly as
for `handOut?`.

### ⭐⭐ (3) BUT THE FAILURE MESSAGE HANDS US THE SPLITTER, WITH ITS SIDE CONDITIONS
The generated motive's hypotheses are printed in full, and two are the ones that
matter:
```
h_5 : … (g₀ : Gen D Δ Γ p b a) →
        (∀ p₁ h, p.reverse = p₁.reverse → g₀.flip ≍ (Gen.base h).flip → False) → …
h_7 : … (g₀ g₁ : Gen D Δ Γ .covariant …) →
        (∀ h₀ h₁, g₀ = Gen.base (.covariant h₀) → g₁ = Gen.base (.covariant h₁) → False) → …
```
⇒ ⭐⭐⭐ **the "child is not a base" side conditions are explicit in the splitter**,
which is precisely what a per-shape `rfl` enumeration would be re-deriving by
hand.  ⚠ **The splitter exists even though `eq_def` does not.**

### ⛔⛔ (4) THE PRICE, STATED OUT LOUD BEFORE STARTING
* child shapes: `Gen` has 5 constructors, and `.base` must be split by
  `SubtypeVT`'s 3 ⇒ ⭐ **7 shapes per child**;
* `.flip` side: 7 shapes, **2 landed** (`pushFlip?_flip_subst`,
  `pushFlip?_flip_declSub`), **5 left**;
* ⛔ `.both` side: **7 × 7 = 49 cells**, of which exactly **one** is arm 6;
* ⚠ and arm 7's body is `match Gen.pushFlip? g₀, Gen.pushFlip? g₁ with` — a
  **two-discriminant** match, so a further split under each surviving cell.

⇒ ⛔⛔ **Order 50+ `rfl` equations plus splits.**  ⭐ **This is the square, and I am
not starting it without a decision**, per instruction.

### ⭐ (5) THE RESTRUCTURE I WOULD RECOMMEND
⛔ Not (a) strengthening `pushFlip?`'s reported subtype — `PushFlip.lean` is
protected.  ⛔ Not (c) re-targeting (ii) at one of the nine — §33(1) shows none
carries it.
⭐⭐ **(b): prove the element lemma through the SPLITTER** shown in §33(3), whose
`h_5`/`h_7` side conditions are exactly the "not a base" facts, instead of
enumerating 49 cells to re-derive them.  ⚠ **Untested** — ⛔ and I am not calling
it cheap, having priced two things wrong today in opposite directions. -/

/-! ## §34 — ⛔⛔ THE `delta` TECHNIQUE NEEDS A **CONCRETE CHILD** — measured

⭐ `Block1LoanSrcDisposition.pushFlip?_flip_base_isSome`'s docstring supplies a
mode-3 technique I did not have:
> *"`delta Gen.pushFlip? Gen.pushFlip?._f` — which exposes the matcher — then
> `simp only []` to iota-normalise, then `split`."*
⚠ Its **statement** does not serve here (it concludes `isSome`, not a shape), ⭐
but its **method** looked like it would.

⛔⛔ **It does not lift to a variable child.**  Applied to `.flip g₀` with `g₀` a
variable, the `split` fails with **the same overlap obligation** that blocks
`eq_def`:
```
failed to solve overlap assumption, unsolved subgoal
  …  x✝ : a✝.flip ≍ (Gen.base h✝).flip   ⊢ False
```
⇒ ⭐ **the obligation is exactly "this child is not a `.base`"** — undecidable for
a variable, immediate for a constructor.  ⚠ **That is why the precedent works:
its child is the concrete `.base h`.**

⇒ ⛔ **`cases` on the child is MANDATORY before `delta`/`split`**, confirming the
shape priced in §33(5) rather than collapsing it.

### ⇒ THE PRICE, RE-CONFIRMED BY MEASUREMENT
* `.flip g₀` — `cases g₀` (5 `Gen` constructors), then `delta`/`split` per case;
  ⭐ the `subst` / `declSub` children are already served by
  `FlipFrontGap.pushFlip?_flip_subst` and this module's `pushFlip?_flip_declSub`;
* `.both g₀ g₁` — ⭐ **not a square**: arm 6 needs only the single cell
  `(.base (.covariant _), .base (.covariant _))`, which
  `CovBaseResidue.Gen.pushFlip?_both_base_ne_none` shows is one line; the rest
  fall to arm 7 after `cases` on `g₀` and, in the `.base` branch only, on `g₁`.

⛔ **Attempted and withdrawn this round rather than left broken.**  ⚠ The
technique was worth trying — ⭐ **and the failure message is what pinned the
obligation to "child is not a `.base`", which no amount of reading the definition
had made explicit.** -/

/-! ## §35 — ⭐ (ii)'s `pushFlip?` CASES, LANDED **SEPARATELY**

⚠ Decomposed on the supervisor's diagnosis: as one theorem an incomplete attempt
retained nothing, so three rounds netted −1 declaration.  ⭐ Each case is its own
named theorem; a withdrawal now costs one case, not the round.

⭐ **Technique, settled and not re-probed**: `cases` the child (mandatory — §34),
then `delta Gen.pushFlip? Gen.pushFlip?._f`, `simp only []`, `split`.
⭐ **Statement shape**: `.1`-only, so no arm payload is ever transcribed. -/

/-- **Case 1 — arm 4, `.flip (.base h)`.**  The result is a `base`, so the
    block-shape property is `True` on it. -/
theorem blockAdtShaped_pushFlip?_flip_base {a b : Value}
    {h : SubtypeVT D Δ Γ p a b} {w}
    (hw : Gen.pushFlip? (Gen.flip (Gen.base h)) = some w) :
    Gen.BlockAdtShaped w.1 := by
  delta Gen.pushFlip? Gen.pushFlip?._f at hw
  simp only [] at hw
  split at hw
  · exact absurd hw (by simp)
  · injection hw with h'; subst h'; trivial

/-- **Case 2 — arm 5 at a `flip` child.**  `.1`-only: the result is a `flip` of
    the child's result. -/
theorem pushFlip?_flip_flip_val {a b : Value} {g : Gen D Δ Γ p a b} {w}
    (hw : Gen.pushFlip? (Gen.flip (Gen.flip g)) = some w) :
    ∃ v, Gen.pushFlip? (Gen.flip g) = some v ∧ w.1 = Gen.flip v.1 := by
  obtain ⟨v, hv, hvw⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨v, hv, by rw [← hvw]⟩

/-- **Case 3 — arm 5 at a `both` child.** -/
theorem pushFlip?_flip_both_val {a b : Value}
    {g₀ : Gen D Δ Γ Variance.covariant a b}
    {g₁ : Gen D Δ Γ Variance.covariant b a} {w}
    (hw : Gen.pushFlip? (Gen.flip (Gen.both g₀ g₁)) = some w) :
    ∃ v, Gen.pushFlip? (Gen.both g₀ g₁) = some v ∧ w.1 = Gen.flip v.1 := by
  obtain ⟨v, hv, hvw⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨v, hv, by rw [← hvw]⟩

/-- **Case 4 — arm 6, the single `(base-covariant, base-covariant)` cell.**  The
    result is a `base`. -/
theorem blockAdtShaped_pushFlip?_both_base {a b : Value}
    {h₀ : SubtypeT D Δ Γ a b} {h₁ : SubtypeT D Δ Γ b a} {w}
    (hw : Gen.pushFlip? (Gen.both (Gen.base (SubtypeVT.covariant h₀))
      (Gen.base (SubtypeVT.covariant h₁))) = some w) :
    Gen.BlockAdtShaped w.1 := by
  delta Gen.pushFlip? Gen.pushFlip?._f at hw
  simp only [] at hw
  injection hw with h'
  subst h'
  trivial

/-! ### ⛔ CASE 5 — ATTEMPTED, WITHDRAWN, AND **TWO FINDINGS KEPT**

⭐ Stated with the splitter's own `h_7` side condition as its hypothesis (*"not
both halves are `.base (.covariant _)`"*, quoted in §33(3)) and proved by
`cases g₀` with `cases g₁` in the `.base` branch only.

⭐⭐ **FINDING 1 — the `.base` branch is NARROWER than expected.**  Lean rejected
two of my alternatives outright:
```
Alternative `contravariant` is not needed
Alternative `invariant` is not needed
```
⇒ ⭐ **`Gen.both` forces BOTH halves to be `Gen … .covariant …`**
(`SubtypeTGen.lean:191`), so a `.base h` half has `h : SubtypeVT … .covariant …`
and `cases h` has exactly **one** reachable alternative.  ⇒ the `.base` sub-split
is **1 case, not 3** — ⭐ **the `.both` side is smaller again than the last
re-price.**

⛔ **FINDING 2 — the blocker is unchanged and is `simp [Gen.pushFlip?]`.**  The
impossible-arm cases (`.base`-with-non-`flip`/`both` partner) need to discharge
`hw` by reduction, and `simp [Gen.pushFlip?]` fails with the **same** equational
theorem error as everywhere else in §28/§34.  ⭐ The cases that *do* reduce are
exactly those where `Option.map_eq_some_iff.mp` applies — §55.3's defeq route.

⇒ ⭐ **What case 5 needs is a `= none` fact for each impossible pairing**, in the
style of `pushFlip?_base_eq_none` / `pushFlip?_subst_eq_none` (§27) — ⛔ i.e. more
small `rfl` units, which is the decomposition working as intended, not a new
obstruction. -/

/-! ## §36 — ⭐ CASE 5's UNITS, ONE PER `g₀` SHAPE

⭐⭐ **A fourth downward re-price, and this one is forced by the TYPE.**
`Gen.both : Gen D Δ Γ .covariant a b → Gen D Δ Γ .covariant b a →
Gen D Δ Γ .invariant a b` (`SubtypeTGen.lean:191`) and `Gen.both`'s own result is
`.invariant`, so ⛔ **a half of a `both` can never itself be a `both`.**  ⇒ each
half has **4** shapes, not 7 and not 5.

⇒ the units below: `g₀ ∈ {flip, subst, declSub}` (3), then `g₀ = .base` split on
`g₁ ∈ {flip, subst, declSub, base}` (4).  ⭐ Uniform conclusion, so the assembly
of case 5 is a citation list. -/

/-- ⭐ **`Variance.reverse` inversion at `covariant`.**  Needed because
    `Gen.flip`'s index is `p.reverse`, which dependent elimination cannot
    invert (§36.1). -/
theorem variance_reverse_eq_covariant {q : Variance}
    (h : q.reverse = Variance.covariant) : q = Variance.contravariant := by
  cases q <;> simp_all [Variance.reverse]

/-- ⭐ …and at `contravariant`. -/
theorem variance_reverse_eq_contravariant {q : Variance}
    (h : q.reverse = Variance.contravariant) : q = Variance.covariant := by
  cases q <;> simp_all [Variance.reverse]

/-! ## §37 — `Gen` shape inversion through a generic variance

`Gen.flip` concludes at `q.reverse`, so direct dependent elimination at a
literal variance asks Lean to invert `Variance.reverse`.  The constructor
classification below is instead proved while the variance is still generic.
The covariant view then transports only the `flip` payload, after using
`variance_reverse_eq_covariant` to identify its stored variance. -/

def Gen.IsBase : {q : Variance} → {x y : Value} → Gen D Δ Γ q x y → Prop
  | _, _, _, .base _ => True
  | _, _, _, _ => False

def Gen.IsSubst : {q : Variance} → {x y : Value} → Gen D Δ Γ q x y → Prop
  | _, _, _, .subst _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, _, _, _ => False

def Gen.IsDeclSub : {q : Variance} → {x y : Value} → Gen D Δ Γ q x y → Prop
  | _, _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, _, _, _ => False

def Gen.IsFlip : {q : Variance} → {x y : Value} → Gen D Δ Γ q x y → Prop
  | _, _, _, .flip _ => True
  | _, _, _, _ => False

/-- Every `Gen` has exactly one of its five constructor shapes.  The variance
    remains generic while `cases g` exposes the constructors. -/
theorem Gen.shape_inversion {q : Variance} {x y : Value}
    (g : Gen D Δ Γ q x y) :
    Gen.IsBase g ∨ Gen.IsSubst g ∨ Gen.IsDeclSub g ∨ Gen.IsFlip g ∨
      Gen.IsBoth g := by
  cases g with
  | base _ => exact Or.inl trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Or.inr (Or.inl trivial)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact Or.inr (Or.inr (Or.inl trivial))
  | flip _ => exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))
  | both _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr trivial)))

/-- A generic `flip` shape exposes its child together with the reverse-index
    equation.  `HEq` keeps that equation outside constructor elaboration. -/
theorem Gen.flip_data_of_isFlip {q : Variance} {x y : Value}
    (g : Gen D Δ Γ q x y) (hf : Gen.IsFlip g) :
    ∃ (r : Variance) (g' : Gen D Δ Γ r y x),
      r.reverse = q ∧ HEq g (Gen.flip g') := by
  cases g with
  | flip g' => exact ⟨_, g', rfl, HEq.rfl⟩
  | base _ => exact hf.elim
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hf.elim
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hf.elim
  | both _ _ => exact hf.elim

/-- A generic `base` shape exposes its derivation without changing indices. -/
theorem Gen.base_data_of_isBase {q : Variance} {x y : Value}
    (g : Gen D Δ Γ q x y) (hb : Gen.IsBase g) :
    ∃ h : SubtypeVT D Δ Γ q x y, g = Gen.base h := by
  cases g with
  | base h => exact ⟨h, rfl⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hb.elim
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hb.elim
  | flip _ => exact hb.elim
  | both _ _ => exact hb.elim

/-- A generic `subst` shape exposes the constructor telescope.  `HEq` records
    the constructor's endpoint equations without forcing them through the
    theorem statement. -/
theorem Gen.subst_data_of_isSubst {q : Variance} {x y : Value}
    (g : Gen D Δ Γ q x y) (hs : Gen.IsSubst g) :
    ∃ (T_d : TypeDecl) (σ : Value)
      (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
      (hv : WfVariance D false q T_d σ)
      (hwf : σ.WellFormed D T_d.boundTyVarCtx) (har : σ.ArityOk D)
      (hα : ∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name))
      (hτsh : ∀ j (hj : j < T_d.typeVars.length),
        SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name)))
      (hok : SubstWfOk D T_d Δ τs τs')
      (ps : ∀ i, i < T_d.typeVars.length →
        SubtypeVT D Δ Γ (T_d.tyVarVariance i)
          ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
          ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))),
      x = σ.substDecl T_d αs τs ∧
      y = σ.substDecl T_d αs' τs' ∧
      HEq g (Gen.subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps) := by
  cases g with
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      exact ⟨T_d, σ, αs, αs', τs, τs', hv, hwf, har, hα, hτsh, hok, ps,
        rfl, rfl, HEq.rfl⟩
  | base _ => exact hs.elim
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hs.elim
  | flip _ => exact hs.elim
  | both _ _ => exact hs.elim

/-- A generic `declSub` shape exposes the constructor telescope. -/
theorem Gen.declSub_data_of_isDeclSub {q : Variance} {x y : Value}
    (g : Gen D Δ Γ q x y) (hd : Gen.IsDeclSub g) :
    ∃ (T_d : TypeDecl) (σ_c σ_p : Value) (Γ_d : LftCtx)
      (αs : List (Option Lifetime)) (τs : List Value)
      (hD : D.WellFormed) (hsub : SubtypeV D T_d.tyVarCtx Γ_d q σ_c σ_p)
      (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
      (har_c : σ_c.ArityOk D) (har_p : σ_p.ArityOk D)
      (hwf_c : σ_c.WellFormed D T_d.tyVarCtx)
      (hwf_p : σ_p.WellFormed D T_d.tyVarCtx),
      x = σ_c.substDecl T_d αs τs ∧
      y = σ_p.substDecl T_d αs τs ∧
      HEq g (Gen.declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p
        hwf_c hwf_p) := by
  cases g with
  | declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwf_c hwf_p =>
      exact ⟨T_d, σ_c, σ_p, Γ_d, αs, τs, hD, hsub, hok, har_c, har_p,
        hwf_c, hwf_p, rfl, rfl, HEq.rfl⟩
  | base _ => exact hd.elim
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hd.elim
  | flip _ => exact hd.elim
  | both _ _ => exact hd.elim

/-- A flipped contravariant element with a syntactically covariant result type.
    Keeping the reduction behind this wrapper avoids exposing
    `Variance.contravariant.reverse` where `Gen.both` checks its arguments at
    `instances` transparency. -/
def Gen.flipContra {x y : Value}
    (g : Gen D Δ Γ Variance.contravariant y x) :
    Gen D Δ Γ Variance.covariant x y :=
  Gen.flip g

/-- The constructor view transported to literal covariant variance.  A `both`
    is impossible there; a `flip` stores a contravariant child. -/
theorem Gen.covariant_shape_inversion {x y : Value}
    (g : Gen D Δ Γ Variance.covariant x y) :
    Gen.IsBase g ∨ Gen.IsSubst g ∨ Gen.IsDeclSub g ∨
      ∃ g' : Gen D Δ Γ Variance.contravariant y x,
        g = Gen.flipContra g' := by
  rcases Gen.shape_inversion g with hb | hs | hd | hf | hboth
  · exact Or.inl hb
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr (Or.inl hd))
  · obtain ⟨r, g', hr, hg⟩ := Gen.flip_data_of_isFlip g hf
    have hre := variance_reverse_eq_covariant hr
    subst r
    exact Or.inr (Or.inr (Or.inr ⟨g', eq_of_heq hg⟩))
  · exact absurd hboth (not_isBoth_of_ne_invariant (by simp) g)

/-- `pushFlip?` preserves ADT-shaped declared block types.  The proof is the
    tenth component of every successful result. -/
theorem blockAdtShaped_pushFlip? {q : Variance} {x y : Value}
    (g : Gen D Δ Γ q x y) (hb : Gen.BlockAdtShaped g) :
    ∀ w, Gen.pushFlip? g = some w → Gen.BlockAdtShaped w.1 := by
  intro w hw
  exact Gen.blockAdtShaped_of_pushFlip?_eq_some hb hw

/-- The chain-level `pushFlipStep` preserves ADT-shaped declared block types. -/
theorem allBlockAdtShaped_pushFlipStep :
    {x y : Value} → (c : GenChain D Δ Γ p x y) → (hn : c.Normal) →
    (hr : c.NoRefl) → GenChain.AllBlockAdtShaped c →
    ∀ w, GenChain.pushFlipStep c hn hr = PSum.inl w →
      GenChain.AllBlockAdtShaped w.1
  | _, _, .single g, _, _, hb, w, hw => by
      simp only [GenChain.pushFlipStep] at hw
      split at hw
      · exact absurd hw (by simp)
      · injection hw with heq
        subst heq
        exact blockAdtShaped_pushFlip? g hb _ (by assumption)
  | _, _, .cons g c, hn, hr, hb, w, hw => by
      simp only [GenChain.pushFlipStep] at hw
      split at hw
      · exact absurd hw (by simp)
      · injection hw with heq
        subst heq
        exact ⟨hb.1,
          allBlockAdtShaped_pushFlipStep c hn.2 hr.2 hb.2 _ (by assumption)⟩
      · injection hw with heq
        subst heq
        exact ⟨blockAdtShaped_pushFlip? g hb.1 _ (by assumption), hb.2⟩
      · injection hw with heq
        subst heq
        exact ⟨blockAdtShaped_pushFlip? g hb.1 _ (by assumption),
          allBlockAdtShaped_pushFlipStep c hn.2 hr.2 hb.2 _ (by assumption)⟩

/-- Dropping a reflexive element preserves ADT-shaped declared block types
    because the step only removes elements. -/
theorem allBlockAdtShaped_dropReflCons :
    {x m y : Value} → (g : Gen D Δ Γ p x m) →
    (c : GenChain D Δ Γ p m y) →
    (hnorm : (GenChain.cons g c).Normal) →
    GenChain.AllBlockAdtShaped (GenChain.cons g c) →
    ∀ w, GenChain.dropReflCons g c hnorm = PSum.inl w →
      GenChain.AllBlockAdtShaped w.1
  | _, _, _, g, c, hnorm, hb, w, hw => by
      rw [GenChain.dropReflCons.eq_def] at hw
      split at hw
      split at hw
      · rename_i h _
        have he := h.down
        subst he
        injection hw with heq
        subst heq
        exact hb.2
      · split at hw
        · split at hw
          · rename_i h _
            have he := h.down
            subst he
            injection hw with heq
            subst heq
            exact hb.1
          · exact absurd hw (by simp)
        · split at hw
          · exact absurd hw (by simp)
          · injection hw with heq
            subst heq
            exact ⟨hb.1,
              allBlockAdtShaped_dropReflCons _ _ _ hb.2 _ (by assumption)⟩

/-- The `pushFlips` fuel recursion preserves ADT-shaped declared block types. -/
theorem allBlockAdtShaped_pushFlips :
    (n : Nat) → {x y : Value} → (c : GenChain D Δ Γ p x y) →
    (hn : c.Normal) → (hr : c.NoRefl) → (hf : c.flipCount < n) →
    GenChain.AllBlockAdtShaped c →
    GenChain.AllBlockAdtShaped (GenChain.pushFlips n c hn hr hf).1
  | 0, _, _, _, _, _, hf, _ => absurd hf (by omega)
  | n + 1, _, _, c, hn, hr, hf, hb => by
      rw [GenChain.pushFlips.eq_def]
      dsimp only
      split
      · exact hb
      · exact allBlockAdtShaped_pushFlips n _ _ _ _
          (allBlockAdtShaped_pushFlipStep c hn hr hb _ (by assumption))

/-- The `dropRefls` fuel recursion preserves ADT-shaped declared block types. -/
theorem allBlockAdtShaped_dropRefls :
    (n : Nat) → {x y : Value} → (c : GenChain D Δ Γ p x y) →
    (hnorm : c.Normal) → (h : c.decl + c.mass < n) →
    GenChain.AllBlockAdtShaped c →
    ∀ w, GenChain.dropRefls n c hnorm h = PSum.inr w →
      GenChain.AllBlockAdtShaped w.1
  | 0, _, _, _, _, h, _, _, _ => absurd h (by omega)
  | n + 1, _, _, c, hnorm, h, hb, w, hw => by
      rw [GenChain.dropRefls.eq_def] at hw
      dsimp only at hw
      split at hw
      · exact absurd hw (by simp)
      · split at hw
        · injection hw with heq
          subst heq
          exact hb
        · split at hw
          · exact absurd hw (by simp)
          · injection hw with heq
            subst heq
            exact allBlockAdtShaped_dropRefls n _ _ _
              (allBlockAdtShaped_dropReflCons _ _ _ hb _ (by assumption))
              _ (by assumption)

/-- The `normaliseFull` fuel recursion preserves ADT-shaped declared block
    types. -/
theorem allBlockAdtShaped_normaliseFull :
    (n : Nat) → {x y : Value} → (c : GenChain D Δ Γ p x y) →
    (h : c.decl < n) → GenChain.AllBlockAdtShaped c →
    ∀ w, GenChain.normaliseFull n c h = PSum.inr w →
      GenChain.AllBlockAdtShaped w.1
  | 0, _, _, _, h, _, _, _ => absurd h (by omega)
  | n + 1, _, _, c, h, hb, w, hw => by
      rw [GenChain.normaliseFull.eq_def] at hw
      dsimp only at hw
      split at hw
      · split at hw
        · exact absurd hw (by simp)
        · injection hw with heq
          subst heq
          exact allBlockAdtShaped_normaliseFull n _ _
            (allBlockAdtShaped_handOut c hb _ (by assumption)) _ (by assumption)
      · exact allBlockAdtShaped_dropRefls _ _ _ _ hb _ hw

/-- Full normalisation, including `pushFlips`, preserves ADT-shaped declared
    block types. -/
theorem allBlockAdtShaped_normaliseFullFlip :
    (n : Nat) → {x y : Value} → (c : GenChain D Δ Γ p x y) →
    (h : c.decl < n) → GenChain.AllBlockAdtShaped c →
    ∀ w, GenChain.normaliseFullFlip n c h = PSum.inr w →
      GenChain.AllBlockAdtShaped w.1
  | n, _, _, c, h, hb, w, hw => by
      rw [GenChain.normaliseFullFlip.eq_def] at hw
      dsimp only at hw
      split at hw
      · exact absurd hw (by simp)
      · injection hw with heq
        subst heq
        exact allBlockAdtShaped_pushFlips _ _ _ _ _
          (allBlockAdtShaped_normaliseFull n c h hb _ (by assumption))

/-- An element between folded ADTs is type-argument-readable when its block
    declarations are ADT-shaped and it is not reflexive. -/
theorem blockAdtShaped_asAdtArg?_isSome :
    {q : Variance} → {x y : Value} → (g : Gen D Δ Γ q x y) →
    Gen.BlockAdtShaped g → g.isRefl? = none →
    IsFoldedAdt x → IsFoldedAdt y → g.asAdtArg?.isSome = true
  | _, _, _, .base h, _, hnr, hx, hy => by
      obtain ⟨T, αs, τs, hx⟩ := hx
      obtain ⟨T', αs', τs', hy⟩ := hy
      subst hx
      subst hy
      exact Gen.asAdtArg?_isSome_of_base_noRefl hnr
  | _, _, _, .subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps,
      hb, _, hx, _ => by
      rcases adtArgs?_isSome_shape hb with ⟨U, βs, σs, hσ⟩ |
        ⟨U, n, βs, σs, υs, hσ⟩
      · subst hσ
        rfl
      · subst hσ
        obtain ⟨T, αsT, τsT, hx⟩ := hx
        simp only [Value.substDecl] at hx
        contradiction
  | _, _, _, .declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p
      hwf_c hwf_p, hb, _, hx, hy => by
      rcases adtArgs?_isSome_shape hb.1 with ⟨U₁, βs₁, σs₁, hc⟩ |
        ⟨U₁, n₁, βs₁, σs₁, υs₁, hc⟩
      · rcases adtArgs?_isSome_shape hb.2 with ⟨U₂, βs₂, σs₂, hp⟩ |
          ⟨U₂, n₂, βs₂, σs₂, υs₂, hp⟩
        · subst hc
          subst hp
          have hs := Gen.shape_eq
            (Gen.declSub T_d (Value.adt U₁ βs₁ σs₁)
              (Value.adt U₂ βs₂ σs₂) Γ_d αs τs hD hsub hok har_c har_p
              hwf_c hwf_p)
          simp only [Value.substDecl, Value.shape, Shape.adt.injEq] at hs
          have hU : U₁ = U₂ := hs.1
          subst hU
          simp only [Gen.asAdtArg?]
          rw [dif_pos trivial]
          rfl
        · subst hp
          obtain ⟨T, αsT, τsT, hy⟩ := hy
          simp only [Value.substDecl] at hy
          contradiction
      · subst hc
        obtain ⟨T, αsT, τsT, hx⟩ := hx
        simp only [Value.substDecl] at hx
        contradiction
  | _, _, _, .flip g, hb, hnr, hx, hy => by
      rw [HeaderReach.flip_asAdtArg?_isSome]
      exact blockAdtShaped_asAdtArg?_isSome g hb
        (Gen.isRefl?_of_flip_eq_none hnr) hy hx
  | _, _, _, .both g₀ g₁, hb, hnr, hx, hy => by
      exact HeaderReach.both_asAdtArg?_isSome g₀ g₁
        (blockAdtShaped_asAdtArg?_isSome g₀ hb.1
          (Gen.isRefl?_of_both_eq_none hnr) hx hy)
        (blockAdtShaped_asAdtArg?_isSome g₁ hb.2
          (Gen.isRefl?_of_both_eq_none_right hnr) hy hx)

/-- The chain assembly: every element of an interior-folded, block-shaped,
    non-reflexive chain is type-argument-readable. -/
theorem allArgable_of_blockAdtShaped :
    {q : Variance} → {x y : Value} → (c : GenChain D Δ Γ q x y) →
    GenChain.AllBlockAdtShaped c → c.NoRefl → InteriorFolded c →
    IsFoldedAdt x → IsFoldedAdt y → HeaderReach.AllArgable c
  | _, _, _, .single g, hb, hnr, _, hx, hy =>
      blockAdtShaped_asAdtArg?_isSome g hb hnr hx hy
  | _, _, _, .cons g c, hb, hnr, hint, hx, hy => by
      refine ⟨blockAdtShaped_asAdtArg?_isSome g hb.1 hnr.1 hx hint.1, ?_⟩
      exact allArgable_of_blockAdtShaped c hb.2 hnr.2 hint.2 hint.1 hy

/-- The assembled chain fires the type-argument view. -/
theorem asAdtArg?_isSome_of_blockAdtShaped {q : Variance} {x y : Value}
    (c : GenChain D Δ Γ q x y) (hb : GenChain.AllBlockAdtShaped c)
    (hnr : c.NoRefl) (hint : InteriorFolded c)
    (hx : IsFoldedAdt x) (hy : IsFoldedAdt y) :
    c.asAdtArg?.isSome = true :=
  HeaderReach.asAdtArg?_isSome_of_allArgable c
    (allArgable_of_blockAdtShaped c hb hnr hint hx hy)

/-- Endpoint casts do not change an element's block constructors or their
    declared types. -/
theorem blockAdtShaped_castParts {q : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (g : Gen D Δ Γ q x y) :
    Gen.BlockAdtShaped (Gen.castParts hx hy g).1 ↔
      Gen.BlockAdtShaped g := by
  subst hx
  subst hy
  rfl

/-- Every element header emitted by `asAdtHeader?` has ADT-shaped declared
    block types. -/
theorem blockAdtShaped_of_asAdtHeader? :
    {q : Variance} → {x y : Value} → (g : Gen D Δ Γ q x y) →
    ∀ hd ∈ Gen.asAdtHeader? g, Gen.BlockAdtShaped hd.hdr
  | _, _, _, .base h, hd, hmem => by
      simp only [Gen.asAdtHeader?] at hmem
      split at hmem
      · exact absurd hmem (by simp)
      · rw [Option.mem_def] at hmem
        injection hmem with heq
        subst heq
        trivial
  | _, _, _, .subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps,
      hd, hmem => by
      simp only [Gen.asAdtHeader?] at hmem
      split at hmem
      · exact absurd hmem (by simp)
      · rw [Option.mem_def] at hmem
        injection hmem with heq
        subst heq
        rw [blockAdtShaped_castParts]
        rfl
  | _, _, _, .declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p
      hwf_c hwf_p, hd, hmem => by
      simp only [Gen.asAdtHeader?] at hmem
      split at hmem
      · split at hmem
        · rw [Option.mem_def] at hmem
          injection hmem with heq
          subst heq
          rw [blockAdtShaped_castParts]
          exact ⟨rfl, rfl⟩
        · exact absurd hmem (by simp)
      · exact absurd hmem (by simp)
  | _, _, _, .flip g, hd, hmem => by
      simp only [Gen.asAdtHeader?] at hmem
      split at hmem
      · exact absurd hmem (by simp)
      · rename_i w hw
        rw [Option.mem_def] at hmem
        injection hmem with heq
        subst heq
        exact blockAdtShaped_of_asAdtHeader? g w (Option.mem_def.mpr hw)
  | _, _, _, .both g₀ g₁, hd, hmem => by
      simp only [Gen.asAdtHeader?] at hmem
      split at hmem
      · rename_i w v hw hv
        rw [Option.mem_def] at hmem
        injection hmem with heq
        subst heq
        exact ⟨blockAdtShaped_of_asAdtHeader? g₀ w (Option.mem_def.mpr hw),
          (blockAdtShaped_castParts _ _ _).2
            (blockAdtShaped_of_asAdtHeader? g₁ v (Option.mem_def.mpr hv))⟩
      · exact absurd hmem (by simp)

/-- Endpoint casts preserve the block-shape predicate over a chain. -/
theorem allBlockAdtShaped_castEnds {q : Variance} {x x' y y' : Value}
    (hx : x = x') (hy : y = y') (c : GenChain D Δ Γ q x y)
    (hb : GenChain.AllBlockAdtShaped c) :
    GenChain.AllBlockAdtShaped (GenChain.castEnds hx hy c).1 := by
  subst hx
  subst hy
  exact hb

/-- Every header chain emitted by `asAdtHeader?` has ADT-shaped declared block
    types. -/
theorem allBlockAdtShaped_of_asAdtHeader? :
    {q : Variance} → {x y : Value} → (c : GenChain D Δ Γ q x y) →
    ∀ hd ∈ GenChain.asAdtHeader? c, GenChain.AllBlockAdtShaped hd.hdr
  | _, _, _, .single g, hd, hmem => by
      simp only [GenChain.asAdtHeader?] at hmem
      split at hmem
      · exact absurd hmem (by simp)
      · rename_i w hw
        rw [Option.mem_def] at hmem
        injection hmem with heq
        subst heq
        exact blockAdtShaped_of_asAdtHeader? g w (Option.mem_def.mpr hw)
  | _, _, _, .cons g c, hd, hmem => by
      simp only [GenChain.asAdtHeader?] at hmem
      split at hmem
      · rename_i w v hw hv
        rw [Option.mem_def] at hmem
        injection hmem with heq
        subst heq
        exact ⟨blockAdtShaped_of_asAdtHeader? g w (Option.mem_def.mpr hw),
          allBlockAdtShaped_castEnds _ _ _
            (allBlockAdtShaped_of_asAdtHeader? c v (Option.mem_def.mpr hv))⟩
      · exact absurd hmem (by simp)

/-- The normalised header chain is type-argument-readable.  This is the
    preservation wrappers and the chain assembly composed end to end. -/
theorem asAdtArg?_isSome_of_normalised_header
    {q : Variance} {x y : Value} (c : GenChain D Δ Γ q x y) {hd}
    (hh : GenChain.asAdtHeader? c = some hd) {wn}
    (hnf : GenChain.normaliseFullFlip (hd.hdr.decl + 1) hd.hdr
      (Nat.lt_succ_self _) = PSum.inr wn) :
    (GenChain.asAdtArg? wn.1).isSome = true := by
  have hmem : hd ∈ GenChain.asAdtHeader? c := Option.mem_def.mpr hh
  have hb := allBlockAdtShaped_of_asAdtHeader? c hd hmem
  have hb' := allBlockAdtShaped_normaliseFullFlip _ hd.hdr
    (Nat.lt_succ_self _) hb wn hnf
  have hint := interiorFolded_of_asAdtHeader? c hd hmem
  have hint' := interiorFolded_normaliseFullFlip _ hd.hdr
    (Nat.lt_succ_self _) hint wn hnf
  exact asAdtArg?_isSome_of_blockAdtShaped wn.1 hb' wn.2.2.2.1 hint'
    ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩

/-! ### ⛔⛔ UNIT 5a — ATTEMPTED FIVE WAYS, ALL MEASURED, ALL CLOSED

⚠ **The blocker I reported last round was WRONG, and this round's measurement
replaces it.**  §35 said case 5 *"needs a `= none` fact for each impossible
pairing … more small `rfl` units."*  ⛔ **It does not.**  The pairings cannot even
be *stated* independently — `Gen.both`'s two halves have swapped endpoints, so a
`(subst, declSub)` pair forces `αs' = αs` and `τs' = τs` by index unification.
⭐ **`cases` would have generated exactly the solvable configurations for free;
hand-written pairing lemmas re-derive that unification badly.**

### ⛔ THE ACTUAL OBSTRUCTION, at `Gen.both g₀ g₁` with **variable** halves
| route | measured outcome |
|---|---|
| `cases g₀` / `rcases` / `cases … using Gen.casesOn` | ⛔ *"Dependent elimination failed: Failed to solve equation `Variance.covariant = match p with …`"* — ⭐ **`Gen.flip`'s index is `p.reverse`, and `Variance.reverse` is not invertible.**  ⚠ `Gen.casesOn` gets **3 of 4** (`base`, `subst`, `declSub`) and dies on `flip`. |
| `induction g₀` | ⛔ *"Index in target's type is not a variable"* — `Variance.covariant` is literal. |
| term-mode `match g₀ with …` | ⛔ type mismatch: the `subst` arm needs `a`/`b` generalised, and they are the theorem's own binders. |
| `split at hw` | ⛔ *"Could not split an `if` or `match`"* — the matcher is behind `pushFlip?`. |
| `delta … ; simp only [] ; split` | ⛔ *"failed to solve overlap assumption … `x✝ : a✝.flip ≍ (Gen.base h✝).flip ⊢ False`"* — ⭐⭐ **the arm-4/5 overlap obligation is emitted whatever the discriminant is**, so `split` is unavailable on this matcher *globally*, not just at `flip`. |
| `Option.map_eq_some_iff.mp hw` (§55.3's defeq route) | ⛔ *"expected `Option.map ?m.51 ?m.50 = some ?m.48`"* — ⭐ arm 7's body is a **two-discriminant match**, not a `.map`, so higher-order unification has no `?f` to find. |

⭐⭐ **And `delta` shows WHY the mode-3 recipe worked for cases 1–4 and cannot
here**: it exposes `Gen.brecOn`, whose iota-reduction needs the discriminant's
`Gen.below`.  Cases 1 and 4 had **fully concrete** children (`.flip (.base h)`,
`.both (.base _) (.base _)`), so `below` computed; ⛔ `Gen.both (Gen.subst …) g₁`
has a **variable** half and `below g₁` is stuck.  ⇒ `simp only [hv'] at hw` makes
**no progress**, with `hv'` in hand — verified by reading `hw` before and after.

⇒ ⛔⛔⛔ **NAMED OBLIGATION — "arm 7 with a variable half".**  Every route to
`Gen.pushFlip?`'s seventh arm is closed: no equation lemma (`eq_1` … `eq_def` all
fail on the same overlap), no `split`, no `cases`, no `.map` characterisation, no
`simp` reduction.  ⚠ **This is not a plumbing item and I am not calling it one.**

### ⭐ WHAT WOULD OPEN IT (measured, not guessed)
Any **one** of these suffices, and none is available to this lane:
1. an arm-7 equation exported from `PushFlip.lean` itself — ⛔ that file is
   protected, and the equation cannot be stated elsewhere without transcribing
   the arm's nine-conjunct payload;
2. a `Subtype.val`-level characterisation
   `(Gen.pushFlip? (Gen.both g₀ g₁)).map Subtype.val = …` — ⭐ payload-free, ⛔ but
   not `rfl`: defeq does not commute `Option.map` past a `match`;
3. an inversion principle for `Gen` at a **literal** variance, which needs
   `Variance.reverse`'s inverse in the *motive* — the two lemmas below are its
   first half, and the second half (transporting `g₀` across the resulting
   `q = .contravariant`) needs a `≍` cast the elaborator will not accept where
   `Gen.both` demands a syntactic `.covariant`. -/

/-! ## §14 — ⚠⚠ POLARITY AUDIT: WHICH DECLARATIONS CONSUME THE TRICHOTOMY

`UnfGate3.gate3_of_allBase` carries `hp : p ≠ Variance.invariant`, so anything
resting on it is **uncovered at `.invariant`**.  This section records, by source
inspection of *this* file, exactly which declarations do.

⛔ **CONSUME IT — two, and both are stated at a LITERAL polarity so the
restriction is in the type, not hidden:**
* `residue_covariant_allBase` and `composeHeader_eq_none_of_decline_covariant`
  (chain type `GenChain D Δ Γ Variance.covariant a b`);
* `residue_contravariant_allBase` and `…_contravariant`.

The route is
`UnfGate4.composeField_isSome_of_entry_allBase` →
`UnfGate4.composeField_isSome_of_allBase_covariant` →
`UnfGate3.gate3_guard_of_allBase hD _ (by simp) …` — where the `(by simp)`
**is** the polarity discharge, and it closes only because `p` is the *literal*
`Variance.covariant` there.

✅ **DO NOT CONSUME IT — everything else**, in particular the whole split of the
view: `Arm`, `ArmHeaderFires`, `ArmHeaderless`, `arm_of_parts`,
`not_both_folded_at_field_guard`, `composeAdt_isSome_of_folded`,
`eq_adt_of_hasAdtArgs`, `asAdtHeader?_isSome_of_composeHeader`,
`header_dichotomy_of_composeHeader_none`, and all four of §11.  ⇒ ⭐ **the
dispatch argument and the docstring theorem are polarity-free**, and
`arm_of_parts` splits `Arm` at **every** `p`.

⛔⛔ **AND THE GAP IS LIVE, NOT MOOT.**  `AdtArgsChain.args`
(`Step/Adt.lean:1494`) has type
`GenChain D Δ Γ (p.compose ((D.lookup T).tyVarVariance j)) τs[j] τs'[j]`, and
`Variance.compose` (`BC/Declarations.lean:40`) reads
`| .invariant, _ => .invariant` and `| .covariant, v => v`.  ⇒ **a declaration
with an invariant type parameter makes the ADT-argument recursion hand
`composeFuel` an `.invariant` chain**, from a covariant entry.  ⇒ ⛔ `p =
.invariant` is reachable in the cascade, so the restriction on the two
`residue_*` results is a real limit on their reach — **they cover two of the
three polarities and say nothing about the third.**

⚠ `NoDeclSubCoverage` (§13) is likewise stated at `Variance.covariant` only,
mirroring the shipped `UnfGate4` theorem it weakens.  ⛔ Inhabiting it therefore
closes disjunct (2) **at covariant only**; the invariant instance would need the
chain-level trichotomy at `.invariant`, which this tree does not have. -/

/-! ## §28 — ⛔⛔⛔ (ii)'s INDUCTION: A **THIRD** UNFOLDING FAILURE MODE, AND IT IS
    THE WORST OF THE THREE

⚠ (ii)'s induction needs an **element-level** lemma about `Gen.handOut?` and
`Gen.pushFlip?`.  Attempted, and blocked by something new:

```
simp [Gen.handOut?] …
  →  failed to generate equational theorem for `Gen.handOut?`
     failed to solve overlap assumption, unsolved subgoal
#check @Gen.handOut?.eq_def
  →  Failed to realize constant Gen.handOut?.eq_def:
     failed to generate equational theorem for `Gen.handOut?` …
```

⇒ ⛔⛔ **`Gen.handOut?` has NO equational theorems at all** — not `.eq_1`/`.eq_2`,
**and not even `.eq_def`.**  Its arms **overlap** (`.subst _ (.var x) …`,
`.subst _ (.lit l) …`, `.subst _ (.bot _) …`, `.flip`, `.both`, then `| _ =>
none`), and Lean cannot discharge the overlap obligation.

⭐⭐⭐ **THE THREE FAILURE MODES, NOW COMPLETE AND ORDERED BY SEVERITY:**

| mode | example | `simp only [f]` | `rw [f.eq_def]` | what works |
|---|---|:--:|:--:|---|
| 1. discriminant-binding `match hg : e with` | `composeHeader` | ⛔ silently no-ops | ⛔ times out | ⭐ **`split`** |
| 2. `subst` inside an arm | `dropReflCons` | ⛔ recursion depth → `whnf` timeout | ✅ | ⭐ **`rw [eq_def]` · `dsimp only` · `split`×2 · subst-in-proof** |
| 3. ⛔⛔ **overlapping patterns** | **`Gen.handOut?`** | ⛔ **no equations exist** | ⛔ **no equations exist** | ⚠ **per-constructor `rfl` only** |

⭐ Mode 3 is why `handOut?_base_eq_none` and `handOut?_declSub_eq_none` (§24,
§25) are stated as `:= rfl` — ⛔ **that was not a stylistic choice; it is the only
route available**, and it is why those two theorems exist at all.

⚠ ⭐ **And note the discrimination that matters**: `GenChain.handOut` — the
*chain-level* function — **does** have equations, which is why §26's
`interiorFolded_handOut` went through with `simp only [GenChain.handOut]`.  ⛔
The defect is in `Gen.handOut?`, one level down.

⛔ **WHAT (ii) NOW NEEDS** — unchanged in substance, but with the route forced:
the element-level lemmas must be proved **shape by shape with `rfl`**, including
`rfl` unfoldings for the `.flip` and `.both` arms (`Gen.handOut? (.flip g₀) =
(Gen.handOut? g₀).map …`), since no equation lemma can be appealed to.
⭐ The `.subst` arms are **vacuous** under the hypothesis — `adtArgs?` is `none`
at `.var`/`.lit`/`.bot` — so they cost nothing.  ⛔ **Not written.** -/

section Audit

/-! ⭐ **Positive control for §15**: the primed trichotomy instantiates at
    `Variance.invariant`.  ⛔ If an `hp` ever creeps back in, these two lines
    fail — a check that is shown to fire, not one that merely passes. -/

#check fun (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (hD : D.WellFormed)
    (ctor : Nat) => @gate3_of_allBase' D Δ Γ Variance.invariant hD ctor

#check fun (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (a b : Value)
    (hD : D.WellFormed) (ctor : Nat) =>
  @gate3_guard_of_allBase' D Δ Γ Variance.invariant a b hD ctor

#print axioms BorrowCheck.BC.TwentiethView.Arm
#print axioms BorrowCheck.BC.TwentiethView.composeField_eq_none_of_decline
#print axioms BorrowCheck.BC.TwentiethView.asAdtHeader?_isSome_of_composeHeader
#print axioms BorrowCheck.BC.TwentiethView.residue_covariant_allBase
#print axioms BorrowCheck.BC.TwentiethView.residue_contravariant_allBase
#print axioms BorrowCheck.BC.TwentiethView.eq_adt_of_hasAdtArgs
#print axioms BorrowCheck.BC.TwentiethView.composeAdt_isSome_of_folded
#print axioms BorrowCheck.BC.TwentiethView.composeAdt_eq_none_of_decline
#print axioms BorrowCheck.BC.TwentiethView.not_both_folded_at_field_guard
#print axioms BorrowCheck.BC.TwentiethView.not_both_folded_of_decline
#print axioms BorrowCheck.BC.TwentiethView.composeHeader_eq_none_of_decline_covariant
#print axioms BorrowCheck.BC.TwentiethView.composeHeader_eq_none_of_decline_contravariant
#print axioms BorrowCheck.BC.TwentiethView.header_dichotomy_of_composeHeader_none
#print axioms BorrowCheck.BC.TwentiethView.ArmHeaderFires
#print axioms BorrowCheck.BC.TwentiethView.ArmHeaderless
#print axioms BorrowCheck.BC.TwentiethView.arm_of_parts
#print axioms BorrowCheck.BC.TwentiethView.SubtypeT.asAdt?_isSome_or_isRefl
#print axioms BorrowCheck.BC.TwentiethView.SubtypeT.isRefl_of_asAdt?_none
#print axioms BorrowCheck.BC.TwentiethView.SubtypeVT.isRefl_of_asAdt?_none
#print axioms BorrowCheck.BC.TwentiethView.Gen.asAdtArg?_isSome_of_base_noRefl
#print axioms BorrowCheck.BC.TwentiethView.NoDeclSubCoverage
#print axioms BorrowCheck.BC.TwentiethView.no_covariant_decline_of_noDeclSubCoverage
#print axioms BorrowCheck.BC.TwentiethView.consumesUnfold_of_adt_endpointV'
#print axioms BorrowCheck.BC.TwentiethView.base_consumesUnfold_of_adt_endpoint'
#print axioms BorrowCheck.BC.TwentiethView.consumesUnfold_of_allBaseUnfold_adt'
#print axioms BorrowCheck.BC.TwentiethView.gate3_of_allBase'
#print axioms BorrowCheck.BC.TwentiethView.gate3_guard_of_allBase'
#print axioms BorrowCheck.BC.TwentiethView.Gen.asAdtArg?_eq_none_of_right_not_adt
#print axioms BorrowCheck.BC.TwentiethView.Gen.asAdtArg?_eq_none_of_left_not_adt
#print axioms BorrowCheck.BC.TwentiethView.Gen.asAdtArg?_eq_none_of_right_mutLoan
#print axioms BorrowCheck.BC.TwentiethView.adtFields?_isSome_of_adtHeader?_of_not_both_adt
#print axioms BorrowCheck.BC.TwentiethView.ctor_eq_of_hasAdtFields_of_not_adt
#print axioms BorrowCheck.BC.TwentiethView.subtypeVT_adtFields?_isSome_invariant
#print axioms BorrowCheck.BC.TwentiethView.base_step_invariant
#print axioms BorrowCheck.BC.TwentiethView.IsFoldedAdt
#print axioms BorrowCheck.BC.TwentiethView.InteriorFolded
#print axioms BorrowCheck.BC.TwentiethView.NoElementBothFolded
#print axioms BorrowCheck.BC.TwentiethView.not_noElementBothFolded_of_interiorFolded
#print axioms BorrowCheck.BC.TwentiethView.not_interiorFolded_of_noElementBothFolded
#print axioms BorrowCheck.BC.TwentiethView.no_block_route_for_asAdtArg
#print axioms BorrowCheck.BC.TwentiethView.interiorFolded_castEnds
#print axioms BorrowCheck.BC.TwentiethView.interiorFolded_of_asAdtHeader?
#print axioms BorrowCheck.BC.TwentiethView.handOut?_declSub_eq_none
#print axioms BorrowCheck.BC.TwentiethView.interiorFolded_tail
#print axioms BorrowCheck.BC.TwentiethView.handOut?_base_eq_none
#print axioms BorrowCheck.BC.TwentiethView.interiorFolded_handOut
#print axioms BorrowCheck.BC.TwentiethView.interiorFolded_pushFlipStep
#print axioms BorrowCheck.BC.TwentiethView.interiorFolded_dropReflCons
#print axioms BorrowCheck.BC.TwentiethView.interiorFolded_pushFlips
#print axioms BorrowCheck.BC.TwentiethView.interiorFolded_dropRefls
#print axioms BorrowCheck.BC.TwentiethView.interiorFolded_normaliseFull
#print axioms BorrowCheck.BC.TwentiethView.interiorFolded_normaliseFullFlip
#print axioms BorrowCheck.BC.TwentiethView.pushFlip?_subst_eq_none
#print axioms BorrowCheck.BC.TwentiethView.pushFlip?_declSub_eq_none
#print axioms BorrowCheck.BC.TwentiethView.pushFlip?_base_eq_none
#print axioms BorrowCheck.BC.TwentiethView.Gen.IsBoth
#print axioms BorrowCheck.BC.TwentiethView.invariant_of_isBoth
#print axioms BorrowCheck.BC.TwentiethView.not_isBoth_of_ne_invariant
#print axioms BorrowCheck.BC.TwentiethView.singleBoth_asAdtArg?_isSome
#print axioms BorrowCheck.BC.TwentiethView.handOut?_flip
#print axioms BorrowCheck.BC.TwentiethView.handOut?_both
#print axioms BorrowCheck.BC.TwentiethView.handOut?_subst_adt
#print axioms BorrowCheck.BC.TwentiethView.handOut?_subst_cons
#print axioms BorrowCheck.BC.TwentiethView.adtArgs?_isSome_shape
#print axioms BorrowCheck.BC.TwentiethView.blockAdtShaped_handOut?
#print axioms BorrowCheck.BC.TwentiethView.GenChain.AllBlockAdtShaped
#print axioms BorrowCheck.BC.TwentiethView.allBlockAdtShaped_handOut
#print axioms BorrowCheck.BC.TwentiethView.blockAdtShaped_pushFlip?_flip_base
#print axioms BorrowCheck.BC.TwentiethView.pushFlip?_flip_flip_val
#print axioms BorrowCheck.BC.TwentiethView.pushFlip?_flip_both_val
#print axioms BorrowCheck.BC.TwentiethView.blockAdtShaped_pushFlip?_both_base
#print axioms BorrowCheck.BC.TwentiethView.pushFlip?_flip_declSub
#print axioms BorrowCheck.BC.TwentiethView.variance_reverse_eq_covariant
#print axioms BorrowCheck.BC.TwentiethView.variance_reverse_eq_contravariant
#print axioms BorrowCheck.BC.TwentiethView.Gen.IsBase
#print axioms BorrowCheck.BC.TwentiethView.Gen.IsSubst
#print axioms BorrowCheck.BC.TwentiethView.Gen.IsDeclSub
#print axioms BorrowCheck.BC.TwentiethView.Gen.IsFlip
#print axioms BorrowCheck.BC.TwentiethView.Gen.shape_inversion
#print axioms BorrowCheck.BC.TwentiethView.Gen.flip_data_of_isFlip
#print axioms BorrowCheck.BC.TwentiethView.Gen.base_data_of_isBase
#print axioms BorrowCheck.BC.TwentiethView.Gen.subst_data_of_isSubst
#print axioms BorrowCheck.BC.TwentiethView.Gen.declSub_data_of_isDeclSub
#print axioms BorrowCheck.BC.TwentiethView.Gen.flipContra
#print axioms BorrowCheck.BC.TwentiethView.Gen.covariant_shape_inversion
#print axioms BorrowCheck.BC.TwentiethView.blockAdtShaped_pushFlip?
#print axioms BorrowCheck.BC.TwentiethView.allBlockAdtShaped_pushFlipStep
#print axioms BorrowCheck.BC.TwentiethView.allBlockAdtShaped_dropReflCons
#print axioms BorrowCheck.BC.TwentiethView.allBlockAdtShaped_pushFlips
#print axioms BorrowCheck.BC.TwentiethView.allBlockAdtShaped_dropRefls
#print axioms BorrowCheck.BC.TwentiethView.allBlockAdtShaped_normaliseFull
#print axioms BorrowCheck.BC.TwentiethView.allBlockAdtShaped_normaliseFullFlip
#print axioms BorrowCheck.BC.TwentiethView.blockAdtShaped_asAdtArg?_isSome
#print axioms BorrowCheck.BC.TwentiethView.allArgable_of_blockAdtShaped
#print axioms BorrowCheck.BC.TwentiethView.asAdtArg?_isSome_of_blockAdtShaped
#print axioms BorrowCheck.BC.TwentiethView.blockAdtShaped_castParts
#print axioms BorrowCheck.BC.TwentiethView.blockAdtShaped_of_asAdtHeader?
#print axioms BorrowCheck.BC.TwentiethView.allBlockAdtShaped_castEnds
#print axioms BorrowCheck.BC.TwentiethView.allBlockAdtShaped_of_asAdtHeader?
#print axioms BorrowCheck.BC.TwentiethView.asAdtArg?_isSome_of_normalised_header

end Audit

end TwentiethView
end BorrowCheck.BC
