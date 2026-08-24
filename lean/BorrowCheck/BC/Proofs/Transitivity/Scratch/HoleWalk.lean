/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleWalk —
  **HOLE 3, HOLE 6 and HOLE 7 of `Scratch/GlobalCoverage.lean`.**

  Each lemma below is stated with **exactly** the signature the corresponding
  `sorry` in `GlobalCoverage.lean` carries, so its owner can replace the `sorry`
  by a reference.  ⚠ Nothing here edits `GlobalCoverage.lean`.

  Summary of results:

  * **HOLE 7 (`uniform_cons`) — CLOSED.**  Four lines.
  * **HOLE 6 (`cmp_view_agree`) — CLOSED.**  The key is that each of the seven
    uniform-walk element views returns a `PLift` pinning the element's *right*
    endpoint to its own head constructor, and `GenChain.asMutLoan?` pins the
    tail's *left* endpoint — the same value `m` — to `.mutLoan`.  Six of the
    seven are then constructor disjointness.  ⚠ No `Value.shape`, as the
    docstring warns.
  * **HOLE 3 (`viewFires_single`) — ⚠⚠ NOT A HOLE: IT IS FALSE AS STATED.**
    See §3.  The strongest true form is proved as `viewFires_single_ofNotGate`,
    together with the twelve transfer lemmas it needs, so the repair is a
    one-line change to `GenChain.ViewFires` (or to `viewFires_single`'s
    hypothesis) and *no further proof work*.
-/
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub
import BorrowCheck.BC.Proofs.Transitivity.Step.Fields
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack

namespace BorrowCheck.BC
namespace HoleWalk

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {p : Variance} {a b m : Value}

/-! # §1 — HOLE 7: a uniform walk extends

`GenChain.asMutLoan?`'s `cons` arm (`Step/Loans.lean:829`) matches on **both**
`g.asMutLoanB?` and `c.asMutLoan?` and returns `some` when both are `some`.  So
the lemma is a double `cases` and a `rfl`.

⚠ **Not a corollary of the pre-existing `GenChain.asMutLoan?_isSome_cons`
(`Step/Loans.lean:3546`)**: that one takes the *narrow* hypothesis
`g.asMutLoan?.isSome = true`, while `Gen.IsCmp` supplies the *wide*
`g.asMutLoanB?.isSome = true`, which is strictly weaker as a hypothesis (the
wide view additionally reads `subst` blocks over a loan declared type, §70, and
`flip`/`both` wrappers, §71).  The statement below is therefore **stronger**
than the shipped one — and, because `asMutLoanB?` is exactly what the `cons` arm
scrutinises, its proof is *shorter*. -/

/-- **HOLE 7 — a uniform walk extends.** -/
theorem uniform_cons (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutLoanB?.isSome = true) (ht : t.asMutLoan?.isSome = true) :
    (GenChain.cons g t).asMutLoan?.isSome = true := by
  simp only [GenChain.asMutLoan?]
  cases hw : g.asMutLoanB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asMutLoan? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

/-! # §2 — HOLE 6: adjacent comparisons agree on their view

The docstring's own prescription, followed literally: read the **head
constructor** of the shared value `m` off each view's endpoint `PLift`, never
off `Value.shape`.

Each of the seven uniform-walk element views returns, among its components, a
`PLift (b = …)` fixing the element's **right** endpoint:

| view | component | endpoint fact |
|---|---|---|
| `asBoxB?`        | `.2.2.2.1`         | `m = .box τ'` |
| `asTupleB?`      | `.2.2.2.1`         | `m = .tuple σs'` |
| `asAdtHeader?`   | `.hb`              | `m.HasAdtArgs T αs' τs'` |
| `asMutLoanB?`    | `.2.2.2.2.2.1`     | `m = .mutLoan β τ'` |
| `asShrLoanB?`    | `.2.2.2.2.2.1`     | `m = .shrLoan β τ'` |
| `asMutBorrowB?`  | `.2.2.2.2.2.2.2.1` | `m = .mutBorrow β τ'_p τ'_c` |
| `asShrBorrowB?`  | `.2.2.2.2.2.1`     | `m = .shrBorrow β τ_b` |

and `GenChain.asMutLoan?` returns `.2.2.2.2.1 : PLift (m = .mutLoan α τ)` for the
tail's **left** endpoint — the same `m`.  Six of the seven are then `Value`
constructor disjointness.

⚠ `Value.HasAdtArgs v T αs τs` is `v = .adt T αs τs ∨ ∃ n υs, v = .cons T n αs τs υs`
(`Step/Adt.lean:27`) — **two** disjuncts, both disjoint from `.mutLoan`, so the
ADT-header row costs one extra `rcases` and nothing more.

⚠ `GenChain.wellFormed_iff` is **not needed**: the docstring offers it for the
"constructor inversions", but the `PLift`s are equations on `m` directly and
`Value`'s constructors are already disjoint, so no well-formedness enters. -/

/-- **HOLE 6 — adjacent comparisons agree on their view.** -/
theorem cmp_view_agree (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none)
    (hg : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true)
    (ht : t.asMutLoan?.isSome = true) :
    g.asMutLoanB?.isSome = true := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp ht
  have hm : m = Value.mutLoan v.1 v.2.1 := v.2.2.2.2.1.down
  rcases hg with h | h | h | h | h | h | h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases w.hb with hb | ⟨n, υs, hb⟩
    · exact absurd (hm.symm.trans hb) (by simp)
    · exact absurd (hm.symm.trans hb) (by simp)
  · exact h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)

/-! # §3 — HOLE 3: the twelve transfer lemmas

`GenChain.as…?`'s `single` arm is, in all twelve cases, a bare `match` on the
corresponding element view, so each transfer is a double `cases` and a `rfl`.
⚠ Stated against the **`B?`/`…Last?`/`…First?`** element views, i.e. exactly the
disjuncts `Gen.HasElemView` supplies — the shipped `…_isSome_single` family in
`Step/Loans.lean` takes the *narrow* views instead and so does not compose with
`HasElemView` without a widening step. -/

section Single
variable (g : Gen D Δ Γ p a b)

theorem asBox?_single (hnr : (GenChain.single g).NoRefl)
    (hg : (g.asBoxB? hnr).isSome = true) :
    ((GenChain.single g).asBox? hnr).isSome = true := by
  simp only [GenChain.asBox?]
  cases hw : g.asBoxB? hnr with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem asTuple?_single (hnr : (GenChain.single g).NoRefl)
    (hg : (g.asTupleB? hnr).isSome = true) :
    ((GenChain.single g).asTuple? hnr).isSome = true := by
  simp only [GenChain.asTuple?]
  cases hw : g.asTupleB? hnr with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem asAdtHeader?_single (hg : g.asAdtHeader?.isSome = true) :
    (GenChain.single g).asAdtHeader?.isSome = true := by
  simp only [GenChain.asAdtHeader?]
  cases hw : g.asAdtHeader? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem asMutLoan?_single (hg : g.asMutLoanB?.isSome = true) :
    (GenChain.single g).asMutLoan?.isSome = true := by
  simp only [GenChain.asMutLoan?]
  cases hw : g.asMutLoanB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem asShrLoan?_single (hg : g.asShrLoanB?.isSome = true) :
    (GenChain.single g).asShrLoan?.isSome = true := by
  simp only [GenChain.asShrLoan?]
  cases hw : g.asShrLoanB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

set_option maxHeartbeats 1000000 in
/-- ⚠ Needs a raised heartbeat budget: `GenChain.asMutBorrow?`'s `single` arm
    builds two sub-chains and the `isDefEq` check on its payload is large. -/
theorem asMutBorrow?_single (hg : g.asMutBorrowB?.isSome = true) :
    (GenChain.single g).asMutBorrow?.isSome = true := by
  simp only [GenChain.asMutBorrow?]
  cases hw : g.asMutBorrowB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem asShrBorrow?_single (hg : g.asShrBorrowB?.isSome = true) :
    (GenChain.single g).asShrBorrow?.isSome = true := by
  simp only [GenChain.asShrBorrow?]
  cases hw : g.asShrBorrowB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem asMutLoanSame?_single (hg : g.asMutLoanSameLast?.isSome = true) :
    (GenChain.single g).asMutLoanSame?.isSome = true := by
  simp only [GenChain.asMutLoanSame?]
  cases hw : g.asMutLoanSameLast? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem asShrLoanRight?_single (hg : g.asShrLoanRightLast?.isSome = true) :
    (GenChain.single g).asShrLoanRight?.isSome = true := by
  simp only [GenChain.asShrLoanRight?]
  cases hw : g.asShrLoanRightLast? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem asMutLoanDeadLeft?_single (hg : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (GenChain.single g).asMutLoanDeadLeft?.isSome = true := by
  simp only [GenChain.asMutLoanDeadLeft?]
  cases hw : g.asMutLoanDeadLeftFirst? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem asShrLoanDeadLeft?_single (hg : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (GenChain.single g).asShrLoanDeadLeft?.isSome = true := by
  simp only [GenChain.asShrLoanDeadLeft?]
  cases hw : g.asShrLoanDeadLeftFirst? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

theorem asMutLoanRight?_single (hg : g.asMutLoanRightLast?.isSome = true) :
    (GenChain.single g).asMutLoanRight?.isSome = true := by
  simp only [GenChain.asMutLoanRight?]
  cases hw : g.asMutLoanRightLast? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w => rfl

end Single

/-! # §4 — ⚠⚠ HOLE 3 IS FALSE AS STATED

`viewFires_single` claims

```
    Gen.HasElemView g hnr  →  (GenChain.single g).ViewFires hnr hD ctor
```

Line the two disjunction lists up.  `Gen.HasElemView` has fourteen disjuncts and
`GenChain.ViewFires` has fourteen, but **they are not the same fourteen**:

| `Gen.HasElemView` disjunct | `GenChain.ViewFires` target |
|---|---|
| `asBoxB?`, `asTupleB?`, `asAdtHeader?` | `asBox?`, `asTuple?`, `asAdtHeader?` |
| `asMutLoanB?`, `asShrLoanB?`, `asMutBorrowB?`, `asShrBorrowB?` | the four matching walks |
| `asMutLoanSameLast?`, `asShrLoanRightLast?` | `asMutLoanSame?`, `asShrLoanRight?` |
| `asMutLoanDeadLeftFirst?`, `asShrLoanDeadLeftFirst?` | `asMutLoanDeadLeft?`, `asShrLoanDeadLeft?` |
| `asMutLoanRightLast?` | `asMutLoanRight?` |
| **`asForgetGate?`** | ⚠⚠ **none** |
| **`asForgetGateFirst?`** | ⚠⚠ **none** |

`ViewFires`'s two remaining members, `asAdtField?` and `asLoanCancel?`, are *not*
targets of any element view: `asAdtField?` reads a field block and
`asLoanCancel?` needs an **adjacent pair**, which a one-element chain has none
of.  So the forget-gate disjuncts have **no target at all**, and `viewFires_single`
is false on any element that is read *only* by a forget gate.

⚠ Such an element exists, and `GlobalCoverage.lean` already proves it does:
`bot_isGated` (`:645`) shows a `Subtype-Bot` element is read by
`Gen.asForgetGate?`.  §18's own resolution note says so explicitly — *"thirteen
of the fourteen views do answer `none` by `rfl` — but `Gen.asForgetGate?` does
**not**"*.  What that note did not do is carry the observation forward to
`HOLE 3`, whose hypothesis is `HasElemView` and therefore admits exactly this
element.

Below: the counterexample, machine-checked.  `asForgetGate?` fires; **all
fourteen** `ViewFires` disjuncts are `none`. -/

section BotRefutation

variable {τ τ_b : Value}

/-- A `Subtype-Bot` element, the shape `bot_isGated` uses. -/
noncomputable def botGen (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    Gen D Δ Γ .covariant τ (.bot τ_b) :=
  Gen.base (.covariant (SubtypeT.bot rfl rfl hfg hc))

/-- It is `NoRefl`, so it is a legitimate `viewFires_single` input. -/
theorem botChain_noRefl (hfg : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    (GenChain.single (botGen hfg hc)).NoRefl := rfl

/-- ✅ **It satisfies `Gen.HasElemView`** — via the thirteenth disjunct. -/
theorem botGen_asForgetGate (hfg : ForgettableT D Δ Γ false τ)
    (hc : Compat D τ_b τ) : (botGen hfg hc).asForgetGate?.isSome = true := rfl

/-- ⚠⚠ **…but the one-element chain fires NO `ViewFires` disjunct.**  All
    fourteen, by `rfl`.  Together with `botGen_asForgetGate` this refutes
    `HOLE 3` as stated. -/
theorem botChain_noViewFires (hfg : ForgettableT D Δ Γ false τ)
    (hc : Compat D τ_b τ) (hD : D.WellFormed) (ctor : Nat) :
    ((GenChain.single (botGen hfg hc)).asBox? (botChain_noRefl hfg hc) = none) ∧
    ((GenChain.single (botGen hfg hc)).asTuple? (botChain_noRefl hfg hc) = none) ∧
    ((GenChain.single (botGen hfg hc)).asAdtHeader? = none) ∧
    ((GenChain.single (botGen hfg hc)).asAdtField? hD ctor = none) ∧
    ((GenChain.single (botGen hfg hc)).asMutLoan? = none) ∧
    ((GenChain.single (botGen hfg hc)).asShrLoan? = none) ∧
    ((GenChain.single (botGen hfg hc)).asMutBorrow? = none) ∧
    ((GenChain.single (botGen hfg hc)).asShrBorrow? = none) ∧
    ((GenChain.single (botGen hfg hc)).asMutLoanSame? = none) ∧
    ((GenChain.single (botGen hfg hc)).asShrLoanRight? = none) ∧
    ((GenChain.single (botGen hfg hc)).asMutLoanDeadLeft? = none) ∧
    ((GenChain.single (botGen hfg hc)).asShrLoanDeadLeft? = none) ∧
    ((GenChain.single (botGen hfg hc)).asMutLoanRight? = none) ∧
    ((GenChain.single (botGen hfg hc)).asLoanCancel? = none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BotRefutation

/-! # §5 — the repaired HOLE 3, proved

`viewFires_single` becomes true the moment the two forget-gate disjuncts are
accounted for.  There are exactly two ways to do that, and **both need only the
statement below** — no further proof work:

1. **Extend `GenChain.ViewFires`** with the two chain-level forget-gate views
   `GenChain.forgetGateBack?` and `GenChain.forgetGateFront?`
   (`ForgetBack.lean`).  ⚠ This is arguably the right repair independently:
   `composeFuel` has **eighteen** arms and `ViewFires` lists **fourteen**, and
   `composeForgetGate` / `composeForgetGateContra` are among the missing four —
   so as it stands `ViewFires` under-approximates the dispatch it is meant to
   certify.  ⛔ RETIRED — "**eighteen** arms … the missing **four**":
   `composeFuel` has **NINETEEN** arms (`composeMutLoanRightInv`, position 18), so
   `ViewFires`' fourteen miss **five**, not four.  ⭐ The point stands and is one
   arm stronger: the under-approximation is larger than this paragraph claims.
   With `ViewFires` extended, `viewFires_single` follows from the
   lemma below plus two more transfer lemmas of the same four-line shape.
2. **Weaken `viewFires_single`'s hypothesis** from `Gen.HasElemView` to the
   twelve-fold disjunction below (equivalently: `Gen.IsCmp ∨ Gen.IsIntro ∨
   Gen.IsElim ∨ g.asMutLoanRightLast?.isSome = true`), and route the gated
   single-element chain through `HOLE 11`/`gated_cons` instead.  ⚠ Note
   `gated_cons` as stated takes a `cons`, so it would need a `single`
   counterpart.

The twelve-fold hypothesis is exactly `Gen.HasElemView` with its last two
disjuncts deleted, and the conclusion is exactly `GenChain.ViewFires` unfolded,
so this is drop-in under either repair. -/

/-- ✅ **HOLE 3, repaired and proved.**  A one-element chain fires a `ViewFires`
    view whenever its element is read by any element view **other than the two
    forget gates**. -/
theorem viewFires_single_ofNotGate (g : Gen D Δ Γ p a b) (hD : D.WellFormed)
    (ctor : Nat) (hnr : (GenChain.single g).NoRefl)
    (hv : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true ∨
      g.asMutLoanSameLast?.isSome = true ∨ g.asShrLoanRightLast?.isSome = true ∨
      g.asMutLoanDeadLeftFirst?.isSome = true ∨
      g.asShrLoanDeadLeftFirst?.isSome = true ∨
      g.asMutLoanRightLast?.isSome = true) :
    ((GenChain.single g).asBox? hnr).isSome = true ∨
    ((GenChain.single g).asTuple? hnr).isSome = true ∨
    (GenChain.single g).asAdtHeader?.isSome = true ∨
    ((GenChain.single g).asAdtField? hD ctor).isSome = true ∨
    (GenChain.single g).asMutLoan?.isSome = true ∨
    (GenChain.single g).asShrLoan?.isSome = true ∨
    (GenChain.single g).asMutBorrow?.isSome = true ∨
    (GenChain.single g).asShrBorrow?.isSome = true ∨
    (GenChain.single g).asMutLoanSame?.isSome = true ∨
    (GenChain.single g).asShrLoanRight?.isSome = true ∨
    (GenChain.single g).asMutLoanDeadLeft?.isSome = true ∨
    (GenChain.single g).asShrLoanDeadLeft?.isSome = true ∨
    (GenChain.single g).asMutLoanRight?.isSome = true ∨
    (GenChain.single g).asLoanCancel?.isSome = true := by
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (asBox?_single g hnr h)
  · exact Or.inr (Or.inl (asTuple?_single g hnr h))
  · exact Or.inr (Or.inr (Or.inl (asAdtHeader?_single g h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (asMutLoan?_single g h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (asShrLoan?_single g h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (asMutBorrow?_single g h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (asShrBorrow?_single g h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (asMutLoanSame?_single g h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl (asShrLoanRight?_single g h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl (asMutLoanDeadLeft?_single g h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr
        (Or.inl (asShrLoanDeadLeft?_single g h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (asMutLoanRight?_single g h)))))))))))))

/-! # §6 — the two transfer lemmas repair (1) additionally needs

Same four-line shape as §3's twelve.  Provided so that repair (1) — extending
`GenChain.ViewFires` with the chain-level forget-gate views — is a pure edit to
the *definition* with the proof already in hand.

⚠ `GenChain.forgetGateBack?` and `GenChain.forgetGateFront?` take a
`FrozenGC D Δ` and (for `forgetGateFront?`) `D.WellFormed` and endpoint
well-formedness, so a `ViewFires` extended with them is no longer `hD`-free.
That is a real design cost of repair (1) and an argument for repair (2). -/

/-- ✅ The back gate's transfer is not merely an `isSome` implication — the
    `single` arm of `GenChain.forgetGateBack?` **is** `g.asForgetGate?`
    (`ForgetBack.lean:1612`), so the two agree on the nose. -/
theorem forgetGateBack?_single (g : Gen D Δ Γ .covariant a b)
    (hD : D.WellFormed) (gc : FrozenGC D Δ) (hwa : a.WellFormed D Δ) :
    GenChain.forgetGateBack? hD gc (GenChain.single g) hwa = g.asForgetGate? :=
  rfl

/-- …and the front gate's likewise (`ForgetBack.lean:1735`). -/
theorem forgetGateFront?_single (g : Gen D Δ Γ .contravariant a b)
    (hD : D.WellFormed) (gc : FrozenGC D Δ) (hwb : b.WellFormed D Δ) :
    GenChain.forgetGateFront? hD gc (GenChain.single g) hwb
      = g.asForgetGateFirst? := rfl

/-! # §7 — ⚠⚠ THE DECIDING QUESTION: is a gated singleton `Reachable`?

§4's counterexample refutes `HOLE 3`; which repair is correct depends on whether
the offending chain is one `composeFuel` can actually meet.

**Answer: YES, it is reachable — and cheaply.**  `botSingleton_reachable` below.

**Why [read from the two constructors]:**

* `GenChain.Reachable.entry` (`SubtypeTReachable.lean:73`) takes **any two**
  covariant `SubtypeVT` derivations at matching endpoints and yields
  `Reachable (.cons (.base h₀) (.single (.base h₁)))`.  No constraint on
  endpoints, rules, well-formedness or freshness.
* `GenChain.Reachable.normalise` (`:79`) takes **any** `w : Normalised ch` and
  yields `Reachable w.1`.

⚠ **`Normalised ch` is a `Subtype`, not the output of an algorithm.**  It is
*any* chain `c'` with `ch`'s endpoints satisfying seven side conditions — it is
**not** required to be what `GenChain.normaliseFull` computes.  So exhibiting
one is a construction, not an appeal to the normaliser.

Take `h₀ := Subtype-Refl` at `τ` (which forces the middle endpoint to be `τ`, so
the shortened chain has the parent's endpoints) and `h₁ := Subtype-Bot`.  All
seven conditions hold of `single (base bot)`:

| condition | why |
|---|---|
| `MLe` | `comp₁`/`comp₂` unchanged, `comp₃` drops by the refl's size |
| `Normal` | `Gen.handOut?` is `none` on every `base` |
| `NoRefl` | `botChain_noRefl`, §4 |
| roots covered | `c'.roots` is a suffix of `c.roots`; `Roots.Covers.refl` |
| nodes `Subperm` | suffix again |
| `FlipFree` | `Gen.pushFlip?` is `none` on every `base` |
| `AllUses` transfer | second projection of the `cons` conjunction |

⚠⚠ **Consequence — this changes the skeleton, not just `HOLE 3`.**  Repair (2)
(weakening `viewFires_single`'s hypothesis) is **INSUFFICIENT**: it would drop a
chain the dispatch genuinely has to answer.  **`GenChain.ViewFires` must be
extended with the chain-level forget-gate views**, accepting the `hD`/`gc`
dependence §5 flags. -/

section GatedSingletonReachable

variable {τ τ_b : Value}

/-- The entry chain: a reflexive step at `τ`, then the `Subtype-Bot` gate.
    ⚠ The reflexive step is what makes the *shortened* chain typecheck at the
    parent's endpoints — `refl` forces the middle value to be `τ`. -/
noncomputable def botEntryChain (hfg : ForgettableT D Δ Γ false τ)
    (hc : Compat D τ_b τ) : GenChain D Δ Γ .covariant τ (.bot τ_b) :=
  .cons (Gen.base (.covariant (SubtypeT.refl (v₀ := τ) (τ := τ) rfl)))
    (.single (botGen hfg hc))

/-- ✅ …and it is reachable outright, by `entry`. -/
theorem botEntryChain_reachable (hfg : ForgettableT D Δ Γ false τ)
    (hc : Compat D τ_b τ) : (botEntryChain hfg hc).Reachable :=
  GenChain.Reachable.entry _ _

/-- ✅ **The normalisation witness that drops the reflexive step.** -/
noncomputable def botNormalised (hfg : ForgettableT D Δ Γ false τ)
    (hc : Compat D τ_b τ) : Normalised (botEntryChain hfg hc) := by
  refine ⟨GenChain.single (botGen hfg hc), ?_, rfl, rfl, ?_, ?_, rfl,
    fun S h => h.2⟩
  · simp only [MLe, GenChain.measure, botEntryChain, GenChain.npromoAt,
      GenChain.decl, GenChain.mass, Gen.npromoAt, Gen.declSize, Gen.mass,
      botGen, SubtypeVT.npromo, SubtypeVT.size, SubtypeT.npromo, SubtypeT.size]
    exact ⟨by omega, Or.inr ⟨trivial, by omega⟩⟩
  · intro s hs
    refine Roots.Covers.refl ?_
    simpa only [botEntryChain, GenChain.roots, List.mem_append] using Or.inr hs
  · simpa only [botEntryChain, GenChain.nodes] using
      (List.sublist_append_right _ _).subperm

/-- ⚠⚠ **A GATED SINGLETON IS REACHABLE.**  The one-element chain whose only
    element is `Subtype-Bot` — §4's counterexample to `HOLE 3` — is reached by
    `entry` followed by `normalise`.

    Therefore repair (2) of §5 is **insufficient** and `GenChain.ViewFires`
    **must** be extended with the chain-level forget-gate views. -/
theorem botSingleton_reachable (hfg : ForgettableT D Δ Γ false τ)
    (hc : Compat D τ_b τ) :
    (GenChain.single (botGen hfg hc)).Reachable :=
  GenChain.Reachable.normalise _ (botEntryChain_reachable hfg hc)
    (botNormalised hfg hc)

end GatedSingletonReachable

/-! # §8 — ⚠ CLEARING THE PROMISSORY NOTE: all seven walks, not one

`HOLE 6` and `HOLE 7` are each stated in `GlobalCoverage.lean` for the
`asMutLoan?` member with the note *"the other six are identical"* — **twelve
hidden statements**.  §1 and §2 close the `asMutLoan?` member only.  This section
closes the remaining **twelve**, so the two holes are covered **7 / 7**.

⚠ They are *not* literally identical: `asBox?` and `asTuple?` take the chain's
`NoRefl` proof as an argument, and `asAdtHeader?` reads `Value.HasAdtArgs`
rather than a `PLift` equation — so its row is two head constructors
(`.adt` **and** `.cons`) for one view, on both sides of the argument. -/

/-- **HOLE 6 at the `asBox?` member.** -/
theorem cmp_view_agree_box (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none) (hnr2 : t.NoRefl) 
    (hg : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true)
    (ht : (t.asBox? hnr2).isSome = true) :
    (g.asBoxB? hnr).isSome = true := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp ht
  have hm := v.2.2.1.down
  rcases hg with h | h | h | h | h | h | h
  · exact h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases w.hb with hb | ⟨n, υs, hb⟩ <;>
      exact absurd (hm.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)

/-- **HOLE 7 at the `asBox?` member.** -/
theorem uniform_cons_box (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : (GenChain.cons g t).NoRefl)
    (hg : (g.asBoxB? hnr.1).isSome = true) (ht : (t.asBox? hnr.2).isSome = true) :
    ((GenChain.cons g t).asBox? hnr).isSome = true := by
  simp only [GenChain.asBox?]
  cases hw : g.asBoxB? hnr.1 with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asBox? hnr.2 with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

/-- **HOLE 6 at the `asTuple?` member.** -/
theorem cmp_view_agree_tuple (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none) (hnr2 : t.NoRefl) 
    (hg : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true)
    (ht : (t.asTuple? hnr2).isSome = true) :
    (g.asTupleB? hnr).isSome = true := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp ht
  have hm := v.2.2.1.down
  rcases hg with h | h | h | h | h | h | h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · exact h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases w.hb with hb | ⟨n, υs, hb⟩ <;>
      exact absurd (hm.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)

/-- **HOLE 7 at the `asTuple?` member.** -/
theorem uniform_cons_tuple (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : (GenChain.cons g t).NoRefl)
    (hg : (g.asTupleB? hnr.1).isSome = true) (ht : (t.asTuple? hnr.2).isSome = true) :
    ((GenChain.cons g t).asTuple? hnr).isSome = true := by
  simp only [GenChain.asTuple?]
  cases hw : g.asTupleB? hnr.1 with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asTuple? hnr.2 with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

/-- **HOLE 6 at the `asAdtHeader?` member.** -/
theorem cmp_view_agree_adtHeader (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none) 
    (hg : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true)
    (ht : t.asAdtHeader?.isSome = true) :
    g.asAdtHeader?.isSome = true := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp ht
  have hm := v.ha
  rcases hg with h | h | h | h | h | h | h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases hm with hm | ⟨n, υs, hm⟩ <;>
      exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases hm with hm | ⟨n, υs, hm⟩ <;>
      exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · exact h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases hm with hm | ⟨n, υs, hm⟩ <;>
      exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases hm with hm | ⟨n, υs, hm⟩ <;>
      exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases hm with hm | ⟨n, υs, hm⟩ <;>
      exact absurd (hm.symm.trans w.2.2.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases hm with hm | ⟨n, υs, hm⟩ <;>
      exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)

/-- **HOLE 7 at the `asAdtHeader?` member.** -/
theorem uniform_cons_adtHeader (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asAdtHeader?.isSome = true) (ht : t.asAdtHeader?.isSome = true) :
    (GenChain.cons g t).asAdtHeader?.isSome = true := by
  simp only [GenChain.asAdtHeader?]
  cases hw : g.asAdtHeader? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asAdtHeader? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

/-- **HOLE 6 at the `asMutLoan?` member.** -/
theorem cmp_view_agree_mutLoan (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none) 
    (hg : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true)
    (ht : t.asMutLoan?.isSome = true) :
    g.asMutLoanB?.isSome = true := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp ht
  have hm := v.2.2.2.2.1.down
  rcases hg with h | h | h | h | h | h | h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases w.hb with hb | ⟨n, υs, hb⟩ <;>
      exact absurd (hm.symm.trans hb) (by simp)
  · exact h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)

/-- **HOLE 7 at the `asMutLoan?` member.** -/
theorem uniform_cons_mutLoan (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutLoanB?.isSome = true) (ht : t.asMutLoan?.isSome = true) :
    (GenChain.cons g t).asMutLoan?.isSome = true := by
  simp only [GenChain.asMutLoan?]
  cases hw : g.asMutLoanB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asMutLoan? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

/-- **HOLE 6 at the `asShrLoan?` member.** -/
theorem cmp_view_agree_shrLoan (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none) 
    (hg : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true)
    (ht : t.asShrLoan?.isSome = true) :
    g.asShrLoanB?.isSome = true := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp ht
  have hm := v.2.2.2.2.1.down
  rcases hg with h | h | h | h | h | h | h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases w.hb with hb | ⟨n, υs, hb⟩ <;>
      exact absurd (hm.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · exact h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)

/-- **HOLE 7 at the `asShrLoan?` member.** -/
theorem uniform_cons_shrLoan (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asShrLoanB?.isSome = true) (ht : t.asShrLoan?.isSome = true) :
    (GenChain.cons g t).asShrLoan?.isSome = true := by
  simp only [GenChain.asShrLoan?]
  cases hw : g.asShrLoanB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asShrLoan? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

/-- **HOLE 6 at the `asMutBorrow?` member.** -/
theorem cmp_view_agree_mutBorrow (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none) 
    (hg : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true)
    (ht : t.asMutBorrow?.isSome = true) :
    g.asMutBorrowB?.isSome = true := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp ht
  have hm := v.2.2.2.2.2.2.1.down
  rcases hg with h | h | h | h | h | h | h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases w.hb with hb | ⟨n, υs, hb⟩ <;>
      exact absurd (hm.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · exact h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)

set_option maxHeartbeats 8000000 in
/-- **HOLE 7 at the `asMutBorrow?` member.**  ⚠ Needs a large heartbeat budget:
    the `cons` arm assembles *two* sub-chains with their `Descends` and `nodes`
    payloads, and the final `rfl` elaborates all of it. -/
theorem uniform_cons_mutBorrow (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutBorrowB?.isSome = true) (ht : t.asMutBorrow?.isSome = true) :
    (GenChain.cons g t).asMutBorrow?.isSome = true := by
  simp only [GenChain.asMutBorrow?]
  cases hw : g.asMutBorrowB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asMutBorrow? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

/-- **HOLE 6 at the `asShrBorrow?` member.** -/
theorem cmp_view_agree_shrBorrow (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none) 
    (hg : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true)
    (ht : t.asShrBorrow?.isSome = true) :
    g.asShrBorrowB?.isSome = true := by
  obtain ⟨v, _⟩ := Option.isSome_iff_exists.mp ht
  have hm := v.2.2.2.2.1.down
  rcases hg with h | h | h | h | h | h | h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases w.hb with hb | ⟨n, υs, hb⟩ <;>
      exact absurd (hm.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.1.down) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hm.symm.trans w.2.2.2.2.2.2.2.1.down) (by simp)
  · exact h

/-- **HOLE 7 at the `asShrBorrow?` member.** -/
theorem uniform_cons_shrBorrow (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asShrBorrowB?.isSome = true) (ht : t.asShrBorrow?.isSome = true) :
    (GenChain.cons g t).asShrBorrow?.isSome = true := by
  simp only [GenChain.asShrBorrow?]
  cases hw : g.asShrBorrowB? with
  | none => rw [hw] at hg; exact absurd hg (by simp)
  | some w =>
      cases hv : t.asShrBorrow? with
      | none => rw [hv] at ht; exact absurd ht (by simp)
      | some v => rfl

/-! # §9 — the corrected `viewFires_single`, PROVED

§7 settles the choice: repair (2) is out, `GenChain.ViewFires` must grow.  But
⚠ **the obvious extension does not typecheck**, and this is worth knowing before
anyone attempts it:

* `Gen.asForgetGate?` and `Gen.asForgetGateFirst?` are **polarity-polymorphic**
  (`{p : Variance} … (g : Gen D Δ Γ p a b)`), like `ViewFires` itself;
* but the *chain* views are **polarity-fixed** —
  `GenChain.forgetGateBack?` is stated at `.covariant` only and
  `GenChain.forgetGateFront?` at `.contravariant` only — and both additionally
  take `hD : D.WellFormed`, a `gc : FrozenGC D Δ` and an endpoint
  well-formedness.

So adding the chain views to `ViewFires` costs a polarity case split **and**
three new parameters, losing exactly the `rec`/`hwa`/`hwb`-freedom §4 chose the
view level for.

✅ **At a singleton none of that is needed.**  `forgetGateBack?`'s and
`forgetGateFront?`'s `single` arms **are** the element views on the nose
(`forgetGateBack?_single`, `forgetGateFront?_single`, §6 — equations, by `rfl`),
so the corrected statement can use the two *element* views directly: it stays
polarity-polymorphic, `hD`-free and `gc`-free, and it is **provable now**. -/

/-- ✅ **`viewFires_single`, CORRECTED AND PROVED.**  The conclusion is
    `GenChain.ViewFires` *plus the two forget-gate element views*; the hypothesis
    is the unchanged `Gen.HasElemView`.

    ⚠ The two added disjuncts are exactly the two that §4 showed have no target,
    and §7 showed cannot be dropped.  By §6 they are, at a singleton, the
    chain-level gate views — so this is `ViewFires` extended, not weakened. -/
theorem viewFires_single_corrected (g : Gen D Δ Γ p a b) (hD : D.WellFormed)
    (ctor : Nat) (hnr : (GenChain.single g).NoRefl)
    (hv : (g.asBoxB? hnr).isSome = true ∨ (g.asTupleB? hnr).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true ∨
      g.asMutLoanSameLast?.isSome = true ∨ g.asShrLoanRightLast?.isSome = true ∨
      g.asMutLoanDeadLeftFirst?.isSome = true ∨
      g.asShrLoanDeadLeftFirst?.isSome = true ∨
      g.asMutLoanRightLast?.isSome = true ∨ g.asForgetGate?.isSome = true ∨
      g.asForgetGateFirst?.isSome = true) :
    (((GenChain.single g).asBox? hnr).isSome = true ∨
     ((GenChain.single g).asTuple? hnr).isSome = true ∨
     (GenChain.single g).asAdtHeader?.isSome = true ∨
     ((GenChain.single g).asAdtField? hD ctor).isSome = true ∨
     (GenChain.single g).asMutLoan?.isSome = true ∨
     (GenChain.single g).asShrLoan?.isSome = true ∨
     (GenChain.single g).asMutBorrow?.isSome = true ∨
     (GenChain.single g).asShrBorrow?.isSome = true ∨
     (GenChain.single g).asMutLoanSame?.isSome = true ∨
     (GenChain.single g).asShrLoanRight?.isSome = true ∨
     (GenChain.single g).asMutLoanDeadLeft?.isSome = true ∨
     (GenChain.single g).asShrLoanDeadLeft?.isSome = true ∨
     (GenChain.single g).asMutLoanRight?.isSome = true ∨
     (GenChain.single g).asLoanCancel?.isSome = true) ∨
    g.asForgetGate?.isSome = true ∨ g.asForgetGateFirst?.isSome = true := by
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr (Or.inl h))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr (Or.inr (Or.inl h)))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr
      (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr
      (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl h))))))))))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inl (viewFires_single_ofNotGate g hD ctor hnr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! # §10 — ⚠ HOLE 12's uniform-walk sub-case, assembled

`GenChain.viewFires`'s `cons` case (`GlobalCoverage.lean:864`) names this
family explicitly:

> *the tail fires a uniform walk ⇒ `cmp_view_agree` then `uniform_cons`*

§8 makes that available for **all seven** walks, so the sub-case can be
discharged in one step rather than seven.  `cmp_extends_uniform` below is that
step: head a comparison, tail firing **any** of the seven uniform walks ⇒
`cons g t` fires **the same** one.

⚠ Note the hypothesis is `Gen.IsCmp g hnr.1` (written out — defeq, §2) and the
conclusion is exactly the seven uniform-walk disjuncts of
`GenChain.ViewFires`, in `ViewFires`'s own order, so it drops straight into the
first `rcases` branch. -/

/-- ✅ **HOLE 12, uniform-walk sub-case — all seven walks at once.** -/
theorem cmp_extends_uniform (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : (GenChain.cons g t).NoRefl)
    (hg : (g.asBoxB? hnr.1).isSome = true ∨ (g.asTupleB? hnr.1).isSome = true ∨
      g.asAdtHeader?.isSome = true ∨
      g.asMutLoanB?.isSome = true ∨ g.asShrLoanB?.isSome = true ∨
      g.asMutBorrowB?.isSome = true ∨ g.asShrBorrowB?.isSome = true)
    (ht : (t.asBox? hnr.2).isSome = true ∨ (t.asTuple? hnr.2).isSome = true ∨
      t.asAdtHeader?.isSome = true ∨ t.asMutLoan?.isSome = true ∨
      t.asShrLoan?.isSome = true ∨ t.asMutBorrow?.isSome = true ∨
      t.asShrBorrow?.isSome = true) :
    ((GenChain.cons g t).asBox? hnr).isSome = true ∨
    ((GenChain.cons g t).asTuple? hnr).isSome = true ∨
    (GenChain.cons g t).asAdtHeader?.isSome = true ∨
    (GenChain.cons g t).asMutLoan?.isSome = true ∨
    (GenChain.cons g t).asShrLoan?.isSome = true ∨
    (GenChain.cons g t).asMutBorrow?.isSome = true ∨
    (GenChain.cons g t).asShrBorrow?.isSome = true := by
  rcases ht with h | h | h | h | h | h | h
  · exact Or.inl (uniform_cons_box g t hnr
      (cmp_view_agree_box g t hnr.1 hnr.2 hg h) h)
  · exact Or.inr (Or.inl (uniform_cons_tuple g t hnr
      (cmp_view_agree_tuple g t hnr.1 hnr.2 hg h) h))
  · exact Or.inr (Or.inr (Or.inl (uniform_cons_adtHeader g t
      (cmp_view_agree_adtHeader g t hnr.1 hg h) h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (uniform_cons_mutLoan g t
      (cmp_view_agree_mutLoan g t hnr.1 hg h) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (uniform_cons_shrLoan g t
      (cmp_view_agree_shrLoan g t hnr.1 hg h) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (uniform_cons_mutBorrow g t
        (cmp_view_agree_mutBorrow g t hnr.1 hg h) h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (uniform_cons_shrBorrow g t
        (cmp_view_agree_shrBorrow g t hnr.1 hg h) h))))))

/-! # §11 — ⚠ the marker disjunct at a `cons`: one half is free, one is not

Two one-line facts about `ViewFires`'s fifteenth disjunct
(`c.headIsGated ∨ c.lastIsGated`).  ⚠ **Stated here as text, not as Lean**, on
purpose: `GenChain.headIsGated` / `lastIsGated` / `Gen.IsGated` live in
`GlobalCoverage.lean`, and this file is deliberately **independent of it** —
`ViewFires` has changed shape three times in one day, and a `Scratch/` file that
imports the skeleton becomes a thing the skeleton's owner can break.  Both facts
are `Iff.rfl` and belong *in* `GlobalCoverage.lean`, where they cost one line
each.

* ✅ **`(cons g t).lastIsGated` is `t.lastIsGated`, definitionally**
  (`lastIsGated`'s `cons` arm is `GenChain.lastIsGated t`).  So whenever the
  induction hypothesis returns the tail's `lastIsGated`, the parent's marker is
  the *same proposition* — free, and free in **all four** head classes of
  `GenChain.viewFires`'s `cons` case, not just the comparison one.

* ⚠⚠ **`(cons g t).headIsGated` is `Gen.IsGated g`, NOT `t.headIsGated`**
  (`headIsGated`'s `cons` arm reads the head).  So a tail answering
  `t.headIsGated` gives the parent **nothing**.

  In `HOLE 12`'s comparison branch that leaves a real obligation the
  docstring's three sub-cases do not cover: `g` is a comparison and `t`'s first
  element is gated — a **comparison-then-gate pair**.  `HOLE 12` lists only
  "uniform walk / end read / first read or `asLoanCancel?`" for the tail's
  answer, and the marker is a fourth possibility.  ⚠ The same gap appears in
  the introduction branch (`HOLE 13`).

  Flagged, not closed: it is `HOLE 12`/`HOLE 13`'s, not mine.  ⚠ But it is
  cheap to *state* and easy to miss, because `lastIsGated` passing through
  makes the marker look uniformly free. -/

end HoleWalk
end BorrowCheck.BC
