/-
  Scratch.InvPolarityProbe — does the invariant `bot` gap have SIBLINGS?

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No owned file touched (`GlobalCoverage.lean`, `HoleCompare.lean`,
  `Step/Loans.lean`, `MutBorrowBlk*`, `MutBorrowFlipRepoint.lean`,
  `ComposeTable*.lean`, `Eleventh*` all left alone).

  `BotReach` showed that at `DeclCtx.empty` **every** `adtArg` descent from the
  covariant entry lands at `.invariant`, and hands the parent's type-argument
  premise through unchanged.  That is a fact about the polarity, not about `bot`.
  So: which *other* element shapes are reachable at invariant and read by no
  `HasElemView` disjunct?

  ## §0 — the answer, up front

  ⛔ **The hole is SHAPE-specific, not polarity-wide** — the strongest hypothesis
  was tested first and REFUTED (§1).

  ✅ **But `bot` is not alone: it has three siblings**, and they are exactly the
  rules read by nothing except the four polarity-only views (§2).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.InvSplit

namespace BorrowCheck.BC
namespace InvPolarityProbe

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — ⛔ the polarity-wide hypothesis, TESTED AND REFUTED

I first tried the strongest statement: *a `base` element at `.invariant` with
both halves universally quantified is read by no disjunct.*  ⛔ **It does not
prove**, and the failure is the useful part — it classifies the fifteen views:

* **eleven case into the halves**, so they *can* fire at invariant:
  `asBoxB?`, `asTupleB?`, `asAdtHeader?`, `asMutLoanB?`, `asShrLoanB?`,
  `asMutBorrowB?`, `asShrBorrowB?`, `asMutLoanSameLast?`, `asShrLoanRightLast?`,
  `asMutLoanDeadLeftFirst?`, `asShrLoanDeadLeftFirst?`;
* ✅ **four are POLARITY-ONLY** — `none` at invariant whatever the halves are:
  `asMutLoanRightLast?`, `asForgetGate?`, `asForgetGateFirst?`,
  `asMutLoanRightFirst?`.

⚠⚠ So the gap's exact extent is *the rules read by nothing but those four*, and
that is a finite, checkable list.  §2 is that list.

The `IsGated` half of the generic statement **does** hold, because all four of
its disjuncts are polarity-only — which is the same fact, stated positively. -/

/-- ✅ **No invariant `base` element is ever `IsGated`**, whatever its halves.
    All four `IsGated` disjuncts are polarity-only views. -/
theorem inv_base_never_isGated {a b : Value}
    (h₁ : SubtypeT D Δ Γ a b) (h₂ : SubtypeT D Δ Γ b a) :
    ¬ Gen.IsGated (Gen.base (SubtypeVT.invariant h₁ h₂)) := by
  intro h
  simp only [Gen.IsGated] at h
  rcases h with h | h | h | h <;> exact Bool.noConfusion h

/-! ## §2 — the siblings

`SubtypeVT.asForgetGate?` and `asForgetGateFirst?` read exactly three rules —
`bot`, `mutBorrowDeadRight`, `shrBorrowDeadRight` (`ForgetBack.lean:224-237`,
`:1704-1718`) — and both answer `none` at invariant.  `asMutLoanRightLast?` /
`asMutLoanRightFirst?` read one more, `mutLoanRight`.

⚠ `bot` is already known unread (`BotHole.inv_botElem_not_hasElemView`).  The
other three are tested below.  Each invariant element pairs the rule under test
with a `Subtype-Bot` in the opposite direction, which is what makes the two
halves typecheck at distinct endpoints. -/

/-- **`Subtype-SharedBorrow-Dead-Right` at invariant.**

    ⚠ `hfs` is the only hypothesis.  It is satisfiable — a shared borrow at a
    dead lifetime is forgettable — but I have **not** constructed it, so this
    result is conditional and I say so rather than claim a closed term. -/
def invShrBorrowDeadRight {τ : Value} {α : Option Lifetime}
    (hd : LftDead Γ α) (hfs : ForgettableT D Δ Γ false (.shrBorrow α τ)) :
    Gen D Δ Γ .invariant (.bot (.shrBorrow α τ)) (.shrBorrow α τ) :=
  Gen.base (SubtypeVT.invariant
    (SubtypeT.shrBorrowDeadRight (v₀ := .bot (.shrBorrow α τ))
      (v₁ := .shrBorrow α τ) rfl hd (ForgettableT.bot rfl)
      (Compat.bot rfl (Compat.refl rfl)))
    (SubtypeT.bot (v₀ := .shrBorrow α τ) (v₁ := .bot (.shrBorrow α τ))
      rfl rfl hfs (Compat.refl rfl)))

/-- ⛔⛔ **SIBLING 1 — `Subtype-SharedBorrow-Dead-Right` is unread at invariant.** -/
theorem invShrBorrowDeadRight_not_hasElemView {τ : Value} {α : Option Lifetime}
    (hd : LftDead Γ α) (hfs : ForgettableT D Δ Γ false (.shrBorrow α τ))
    (hnr : (invShrBorrowDeadRight hd hfs).isRefl? = none) :
    ¬ Gen.HasElemView (invShrBorrowDeadRight hd hfs) hnr := by
  intro h
  simp only [Gen.HasElemView] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact Bool.noConfusion h

/-- **`Subtype-MutableBorrow-Dead-Right` at invariant.**  Same shape; `hfm` is
    again the one unbuilt hypothesis. -/
def invMutBorrowDeadRight {τ_p τ_c : Value} {α : Option Lifetime}
    (hd : LftDead Γ α) (hpc : Compat D τ_p τ_c)
    (hfm : ForgettableT D Δ Γ false (.mutBorrow α τ_p τ_c)) :
    Gen D Δ Γ .invariant (.bot (.mutBorrow α τ_p τ_c)) (.mutBorrow α τ_p τ_c) :=
  Gen.base (SubtypeVT.invariant
    (SubtypeT.mutBorrowDeadRight (v₀ := .bot (.mutBorrow α τ_p τ_c))
      (v₁ := .mutBorrow α τ_p τ_c) rfl hd (ForgettableT.bot rfl) hpc
      (Compat.bot rfl (Compat.refl rfl)))
    (SubtypeT.bot (v₀ := .mutBorrow α τ_p τ_c)
      (v₁ := .bot (.mutBorrow α τ_p τ_c)) rfl rfl hfm (Compat.refl rfl)))

/-- ⛔⛔ **SIBLING 2 — `Subtype-MutableBorrow-Dead-Right` is unread at invariant.** -/
theorem invMutBorrowDeadRight_not_hasElemView {τ_p τ_c : Value}
    {α : Option Lifetime} (hd : LftDead Γ α) (hpc : Compat D τ_p τ_c)
    (hfm : ForgettableT D Δ Γ false (.mutBorrow α τ_p τ_c))
    (hnr : (invMutBorrowDeadRight hd hpc hfm).isRefl? = none) :
    ¬ Gen.HasElemView (invMutBorrowDeadRight hd hpc hfm) hnr := by
  intro h
  simp only [Gen.HasElemView] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact Bool.noConfusion h

/-! ## §2b — ⚠⚠ the FOURTH candidate, settled by construction

`asMutLoanRightLast?` and `asMutLoanRightFirst?` are the other two polarity-only
views, so `Subtype-MutableLoan-Right` is a candidate sibling.  My first attempt
failed on a `Compat` I could not build; the repair is `Compat-MutableLoan`
(`Compatibility.lean:55`) composed with `Compat-Bot`:

    Compat.symm (Compat.mutLoan rfl (Compat.bot rfl (Compat.refl rfl)))
      : Compat D τ_b (.mutLoan none (.bot τ_b))

⚠ "It did not reduce" was **not** evidence of anything — the witness below is
CLOSED, no hypotheses, so inhabitability is settled by building it. -/

/-- **`Subtype-MutableLoan-Right` at invariant** — CLOSED, no hypotheses.

    `h₁` is the `mutLoanRight`; `h₂` is a `Subtype-Bot` back, which is what makes
    the two halves meet at distinct endpoints. -/
def invMutLoanRight (Y : Value) :
    Gen D Δ Γ .invariant (.bot Y) (.mutLoan none (.bot Y)) :=
  Gen.base (SubtypeVT.invariant
    (SubtypeT.mutLoanRight (v₀ := .bot Y) (v₁ := .mutLoan none (.bot Y))
      rfl rfl (SubtypeT.refl rfl) (ForgettableT.bot rfl))
    (SubtypeT.bot (v₀ := .mutLoan none (.bot Y)) (v₁ := .bot Y) rfl rfl
      (ForgettableT.mutLoan rfl (ForgettableT.bot rfl) (Or.inr LftDead.empty))
      (Compat.symm (Compat.mutLoan rfl (Compat.bot rfl (Compat.refl rfl))))))

/-- ⚠ **THE TEST.**  Is it a fourth sibling? -/
theorem invMutLoanRight_not_hasElemView (Y : Value)
    (hnr : (invMutLoanRight (D := D) (Δ := Δ) (Γ := Γ) Y).isRefl? = none) :
    ¬ Gen.HasElemView (invMutLoanRight (D := D) (Δ := Δ) (Γ := Γ) Y) hnr := by
  intro h
  simp only [Gen.HasElemView] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact Bool.noConfusion h

/-! ## §2c — ⚠⚠⚠ THE DISJUNCT I PROPOSED IS WRONG, AND THE FOURTH SIBLING PROVES IT

⛔ `BotHole` proposed the halves clause as a **disjunction**:

    (halvesS g hp).1.asForgetGate?.isSome ∨ (halvesS g hp).2.asForgetGate?.isSome

⚠⚠ **That over-admits.**  In `invMutLoanRight` the *left* half is the
`mutLoanRight` (not read by `asForgetGate?`) but the *right* half is the
`Subtype-Bot` I used to close the invariant pair — and that **is** read.  So the
disjunctive form fires on the fourth sibling.

⛔ And it has no claimant: `composeForgetGateInv` (`SubtypeTCompose.lean:1734`)
matches `| some v, some v' => … | _, _ => none` — it needs **BOTH** halves
gated.  With only one, the arm declines.  Antecedent satisfied, no arm fires:
exactly the W1 → W3 counterexample the model owner measured for disjunct 15.

✅ **The repair is to mirror the arm: a CONJUNCTION.**

    ∨ ∃ hp : p = .invariant,
        (InvSplit.Gen.halvesS g hp).1.asForgetGate?.isSome = true ∧
        (InvSplit.Gen.halvesS g hp).2.asForgetGate?.isSome = true

⚠ The predicate must have the *shape of its arm's guard*, not merely be implied
by it.  ⛔ I would have shipped the disjunctive form; only building the fourth
sibling exposed it. -/

/-- ⛔ The **left** half of the fourth sibling declines, by `rfl`. -/
theorem invMutLoanRight_leftHalf_asForgetGate?_none (Y : Value) :
    (InvSplit.Gen.halvesS
      (invMutLoanRight (D := D) (Δ := Δ) (Γ := Γ) Y) rfl).1.asForgetGate?
      = none := rfl

/-- ✅ **…so the CONJUNCTIVE clause correctly REJECTS the fourth sibling**, even
    though its right half is gated. -/
theorem invMutLoanRight_fails_conjunctive_clause (Y : Value) :
    ¬ ((InvSplit.Gen.halvesS
          (invMutLoanRight (D := D) (Δ := Δ) (Γ := Γ) Y) rfl).1.asForgetGate?.isSome = true
       ∧ (InvSplit.Gen.halvesS
          (invMutLoanRight (D := D) (Δ := Δ) (Γ := Γ) Y) rfl).2.asForgetGate?.isSome = true) :=
  fun h => Bool.noConfusion h.1

/-- ✅ **…and ACCEPTS `shrBorrowDeadRight`** — both halves gated, by `rfl`. -/
theorem invShrBorrowDeadRight_conjunctive_clause {τ : Value}
    {α : Option Lifetime} (hd : LftDead Γ α)
    (hfs : ForgettableT D Δ Γ false (.shrBorrow α τ)) :
    (InvSplit.Gen.halvesS (invShrBorrowDeadRight hd hfs) rfl).1.asForgetGate?.isSome = true
    ∧ (InvSplit.Gen.halvesS (invShrBorrowDeadRight hd hfs) rfl).2.asForgetGate?.isSome = true :=
  ⟨rfl, rfl⟩

/-- ✅ …and `mutBorrowDeadRight`. -/
theorem invMutBorrowDeadRight_conjunctive_clause {τ_p τ_c : Value}
    {α : Option Lifetime} (hd : LftDead Γ α) (hpc : Compat D τ_p τ_c)
    (hfm : ForgettableT D Δ Γ false (.mutBorrow α τ_p τ_c)) :
    (InvSplit.Gen.halvesS (invMutBorrowDeadRight hd hpc hfm) rfl).1.asForgetGate?.isSome = true
    ∧ (InvSplit.Gen.halvesS (invMutBorrowDeadRight hd hpc hfm) rfl).2.asForgetGate?.isSome = true :=
  ⟨rfl, rfl⟩

/-! ## §3 — the landing proposal, and the ledger

**Four shapes are unread at invariant**, all machine-checked in this file or in
`BotHole`:

| shape | witness | closed? |
|---|---|---|
| `Subtype-Bot` | `BotHole.inv_bot_gap_inhabited` | ✅ closed term |
| `Subtype-SharedBorrow-Dead-Right` | `invShrBorrowDeadRight_not_hasElemView` | one `ForgettableT` hypothesis |
| `Subtype-MutableBorrow-Dead-Right` | `invMutBorrowDeadRight_not_hasElemView` | one `ForgettableT` hypothesis |
| `Subtype-MutableLoan-Right` | `invMutLoanRight_not_hasElemView` | ✅ closed term |

The first three are the **forget-right trio**; the fourth is separate and is
flagged separately, as instructed.

## The proposed clause — arity-robust, by name, no ordinal

Added to `Gen.IsGated` (never to `HasElemView` alone — a disjunct with no
`ViewFires` target is what `HOLE 3`'s notes record as having made `HOLE 3`
false).  **Conjunctive**, mirroring its arm's `| some v, some v'`:

    ∨ ∃ hp : p = .invariant,
        (InvSplit.Gen.halvesS g hp).1.asForgetGate?.isSome = true ∧
        (InvSplit.Gen.halvesS g hp).2.asForgetGate?.isSome = true

`InvSplit.Gen.halvesS` (`InvSplit.lean:65`, real name
`BorrowCheck.BC.InvSplit.Gen.halvesS` — it is inside `namespace InvSplit`, so
dot-notation does not resolve) is elementwise and calls no `Gen.denote`, so it
adds no measure obligation; `GenChain.covHalf` would, and its own docstring says
not to use it on a chain about to be `rec`'d.

## Ledger — the claimant is in place for the three, and NOT for the fourth

| shape | clause fires? | arm | served? |
|---|---|---|---|
| `bot` | ✅ `⟨rfl, rfl⟩` (`BotHole`) | `composeForgetGateInv` | ✅ |
| `shrBorrowDeadRight` | ✅ `invShrBorrowDeadRight_conjunctive_clause` | `composeForgetGateInv` | ✅ |
| `mutBorrowDeadRight` | ✅ `invMutBorrowDeadRight_conjunctive_clause` | `composeForgetGateInv` | ✅ |
| `mutLoanRight` | ⛔ **declines** — `invMutLoanRight_fails_conjunctive_clause` | (`composeMutLoanRight`, covariant-only) | ⛔ **n/a — deliberately not admitted** |

✅ **So the widening admits exactly the shapes it has an arm for.**  The fourth
sibling stays a *known, recorded* gap rather than becoming an unclaimed
antecedent — which is strictly better than admitting it, because an admitted
antecedent with no arm is a manufactured counterexample.

⚠⚠ **The fourth sibling is NOT part of this proposal.**  Closing it needs an
invariant claimant for `Subtype-MutableLoan-Right`, and `composeMutLoanRight` is
covariant-only.  That is separate work and I am not bundling it. -/

/-! ## §4 — the clause, CHECKED as a local copy

⛔ `Gen.IsGated` lives in `Scratch/GlobalCoverage.lean`, which I do not own, so
the clause is defined here as `IsGatedW` and its properties proved against that.
Landing is a one-disjunct edit to the real definition; nothing else changes. -/

/-- **The proposed widened predicate.**  `Gen.IsGated` plus one conjunctive
    clause, mirroring `composeForgetGateInv`'s `| some v, some v'`. -/
def IsGatedW (g : Gen D Δ Γ p a b) : Prop :=
  Gen.IsGated g ∨
    ∃ hp : p = .invariant,
      (InvSplit.Gen.halvesS g hp).1.asForgetGate?.isSome = true ∧
      (InvSplit.Gen.halvesS g hp).2.asForgetGate?.isSome = true

/-- ✅ **PROPERTY 1a — fires on `shrBorrowDeadRight` at invariant.** -/
theorem IsGatedW_shrBorrowDeadRight {τ : Value} {α : Option Lifetime}
    (hd : LftDead Γ α) (hfs : ForgettableT D Δ Γ false (.shrBorrow α τ)) :
    IsGatedW (invShrBorrowDeadRight hd hfs) :=
  Or.inr ⟨rfl, rfl, rfl⟩

/-- ✅ **PROPERTY 1b — fires on `mutBorrowDeadRight` at invariant.** -/
theorem IsGatedW_mutBorrowDeadRight {τ_p τ_c : Value} {α : Option Lifetime}
    (hd : LftDead Γ α) (hpc : Compat D τ_p τ_c)
    (hfm : ForgettableT D Δ Γ false (.mutBorrow α τ_p τ_c)) :
    IsGatedW (invMutBorrowDeadRight hd hpc hfm) :=
  Or.inr ⟨rfl, rfl, rfl⟩

/-- ⛔ **PROPERTY 2 — DECLINES on the fourth sibling.**  A REQUIRED control: the
    disjunctive form fired here, and `composeMutLoanRight` is covariant-only, so
    admitting it would manufacture a counterexample. -/
theorem IsGatedW_declines_mutLoanRight (Y : Value)
    (hbase : ¬ Gen.IsGated (invMutLoanRight (D := D) (Δ := Δ) (Γ := Γ) Y)) :
    ¬ IsGatedW (invMutLoanRight (D := D) (Δ := Δ) (Γ := Γ) Y) := by
  rintro (h | ⟨hp, h1, _⟩)
  · exact hbase h
  · exact Bool.noConfusion h1

/-- ✅ **PROPERTY 3 — unchanged off invariant.**  At any other polarity the
    existential is uninhabited, so the predicate is exactly `Gen.IsGated`. -/
theorem IsGatedW_iff_of_ne_invariant (g : Gen D Δ Γ p a b)
    (hne : p ≠ .invariant) : IsGatedW g ↔ Gen.IsGated g := by
  constructor
  · rintro (h | ⟨hp, _⟩)
    · exact h
    · exact absurd hp hne
  · exact Or.inl

/-! ## §5 — ⛔⛔ THE POSITIONAL MIRROR, and a LATENT flaw my clause would ACTIVATE

⚠⚠ The coverage owner's `lastIsGated` objection was right and I under-applied my
own rule.  My gate checked the arm's guard's **logical** shape (∧ vs ∨).  The
guard also has a **positional** shape, and I did not check it.

**[SRC] `GenChain.forgetGateBack?` (`ForgetBack.lean:1613`) is a TAIL view:**
`| .cons g t => recurse on t`, absorbing the head through `forgetBack`.

**[SRC] `composeForgetGateInv` (`SubtypeTCompose.lean:1728`) calls it TWICE and
needs BOTH `some`:**

    forgetGateBack? … w.1.covHalf hwa,          -- gate at the chain's TAIL
    forgetGateBack? … w.1.reverse.covHalf hwb   -- reverse's tail = the HEAD
    | some v, some v' => …   | _, _ => none

⛔ So the arm requires an invariant chain gated at **BOTH** ends.

**[SRC] `GenChain.gatedAtClaimedEnd` (`GlobalCoverage.lean:634`):**

    | .contravariant => c.headIsGated
    | _              => c.lastIsGated          -- ⚠ invariant falls here

⛔⛔ **The invariant case asks for the TAIL only, while its arm needs BOTH.**
That is a pre-existing mismatch — not created by my clause.

⚠⚠⚠ **But it is LATENT today, and my clause would ACTIVATE it.**  No invariant
element is currently gated at all (`inv_base_never_isGated` above, for `base`;
the other four constructors answer `none` in every one of the four views by
their own `| subst … => none` arms), so `lastIsGated` is unsatisfiable at
invariant and the weakness cannot bite.  **Widening `IsGated` makes it
satisfiable — and the head-only and tail-only chains become admitted-but-unserved
in the same moment.**

✅ **Hence the landing is TWO edits, not one, and they must go together.** -/

/-- **The corrected chain-level marker**, as a local copy.  Invariant now
    mirrors its arm's `| some v, some v'` positionally: **both** ends. -/
def gatedAtClaimedEndW (c : GenChain D Δ Γ p a b) : Prop :=
  match p with
  -- ⚠ D22: re-synced to shipped (this file's own docstring mandates it).
  | .contravariant =>
      c.headIsGated ∨ (GenChain.asMutLoanRightFirstScan? c).isSome = true
  | .invariant => c.headIsGated ∧ c.lastIsGated
  | .covariant => c.lastIsGated

/-- ✅✅ **D21 LANDED: the probe's marker and the shipped marker now COINCIDE at
    invariant.**  `gatedAtClaimedEnd`'s invariant arm was changed from
    `lastIsGated` to `headIsGated ∧ lastIsGated`, which is exactly
    `gatedAtClaimedEndW`.  The proof used to be `h.2` (project out the tail
    conjunct); it is now `h` itself, and the `Iff` below is `Iff.rfl`.

    ⚠ **This theorem has therefore RETIRED ITSELF**: it is kept only as a
    regression witness that the local copy has not drifted from shipped. -/
theorem gatedAtClaimedEndW_imp_shipped_invariant
    (c : GenChain D Δ Γ .invariant a b) (h : gatedAtClaimedEndW c) :
    c.gatedAtClaimedEnd := h

/-- ✅ **…and the converse, so the two are now definitionally the same at
    invariant.**  ⚠ If this ever stops being `Iff.rfl`, the local copy has
    DIVERGED from shipped — that is a report, not a thing to force. -/
theorem gatedAtClaimedEndW_inv (c : GenChain D Δ Γ .invariant a b) :
    gatedAtClaimedEndW c ↔ c.gatedAtClaimedEnd := Iff.rfl

/-- ✅ **…and unchanged at the other two polarities.** -/
theorem gatedAtClaimedEndW_cov (c : GenChain D Δ Γ .covariant a b) :
    gatedAtClaimedEndW c ↔ c.gatedAtClaimedEnd := Iff.rfl

theorem gatedAtClaimedEndW_contra (c : GenChain D Δ Γ .contravariant a b) :
    gatedAtClaimedEndW c ↔ c.gatedAtClaimedEnd := Iff.rfl

end InvPolarityProbe
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.InvPolarityProbe.inv_base_never_isGated
#print axioms BorrowCheck.BC.InvPolarityProbe.invMutLoanRight
#print axioms BorrowCheck.BC.InvPolarityProbe.invMutLoanRight_not_hasElemView
#print axioms BorrowCheck.BC.InvPolarityProbe.invMutLoanRight_leftHalf_asForgetGate?_none
#print axioms BorrowCheck.BC.InvPolarityProbe.invMutLoanRight_fails_conjunctive_clause
#print axioms BorrowCheck.BC.InvPolarityProbe.invShrBorrowDeadRight_conjunctive_clause
#print axioms BorrowCheck.BC.InvPolarityProbe.invMutBorrowDeadRight_conjunctive_clause
#print axioms BorrowCheck.BC.InvPolarityProbe.IsGatedW
#print axioms BorrowCheck.BC.InvPolarityProbe.IsGatedW_shrBorrowDeadRight
#print axioms BorrowCheck.BC.InvPolarityProbe.IsGatedW_mutBorrowDeadRight
#print axioms BorrowCheck.BC.InvPolarityProbe.IsGatedW_declines_mutLoanRight
#print axioms BorrowCheck.BC.InvPolarityProbe.IsGatedW_iff_of_ne_invariant
#print axioms BorrowCheck.BC.InvPolarityProbe.gatedAtClaimedEndW
#print axioms BorrowCheck.BC.InvPolarityProbe.gatedAtClaimedEndW_imp_shipped_invariant
#print axioms BorrowCheck.BC.InvPolarityProbe.gatedAtClaimedEndW_inv
#print axioms BorrowCheck.BC.InvPolarityProbe.gatedAtClaimedEndW_cov
#print axioms BorrowCheck.BC.InvPolarityProbe.gatedAtClaimedEndW_contra
#print axioms BorrowCheck.BC.InvPolarityProbe.invShrBorrowDeadRight
#print axioms BorrowCheck.BC.InvPolarityProbe.invShrBorrowDeadRight_not_hasElemView
#print axioms BorrowCheck.BC.InvPolarityProbe.invMutBorrowDeadRight
#print axioms BorrowCheck.BC.InvPolarityProbe.invMutBorrowDeadRight_not_hasElemView
end Audit
