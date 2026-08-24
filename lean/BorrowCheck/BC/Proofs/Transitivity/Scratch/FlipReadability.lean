/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.FlipReadability —
  **Is the invariant-halving route doomed by the defect that killed the mirror?**

  ## ⛔ ANSWER: **NO.**  And the distinguishing fact is sharp.

  `Gen.flip` is fatal at **exactly seven** element readers — the ones with no
  wrapper level.  `InvSplit.Gen.halvesS` emits a `flip` **only on `subst` and
  `declSub`**, and **never on `.base`**.  Since a gate or an
  introduction/elimination element can only ever be a `.base`, `halvesS` never
  flips anything the seven blind readers are responsible for.

  `GenChain.reverse`, by contrast, flips **every** element indiscriminately —
  gates included.  That is why the mirror died and the halving does not.

  | | flips what | hits a blind reader? |
  |---|---|---|
  | `GenChain.reverse` | ⛔ **every element**, `.base` gates included | ⛔ **yes — fatal** |
  | `InvSplit.Gen.halvesS` | ✅ only `subst` / `declSub` second halves | ✅ **no** |

  ## The three-way split of the element readers [MC below]

  * ✅ **Flip-transparent via a `…F?` wrapper (6)** — `asBoxB?`, `asTupleB?`,
    `asMutLoanB?`, `asShrLoanB?`, `asMutBorrowB?`, `asShrBorrowB?`.  Each
    delegates `.flip g₀` to `g₀.as…Blk?`, and the `Blk?` layer **does read
    `subst` blocks**.
  * ✅ **Flip-transparent by its own arm (1)** — `asAdtHeader?` has a literal
    `| .flip g => … g.asAdtHeader? …` case (`Step/Adt.lean`), swapping `ha`/`hb`
    and `αs`/`αs'`.
  * ⛔ **Flip-BLIND (7)** — `asMutLoanSameLast?`, `asShrLoanRightLast?`,
    `asMutLoanDeadLeftFirst?`, `asShrLoanDeadLeftFirst?`, `asMutLoanRightLast?`,
    `asForgetGate?`, `asForgetGateFirst?`.  Every one ends `| flip _ => none`.

  ⚠ **A correction worth carrying.**  `GlobalCoverage.lean`'s `HasElemView`
  docstring says *"`asAdtHeader?`, the introduction/elimination readers and the
  two forget-gate readers have no wrapper level and are called directly"*,
  which lumps `asAdtHeader?` in with the blind readers.  **It has no wrapper
  level but it is NOT blind** — it handles `flip` itself.  "No wrapper level"
  and "flip-blind" are different properties and only six of the seven listed
  are blind.

  ## ⚠ Why `subst` is the case that matters, and why it is safe

  `Gen.pushFlip?` answers `none` on `.subst`, and its `| .flip g₀ =>` case maps
  over `pushFlip? g₀` — so **`flip (subst …)` is `pushFlip?`-irreducible, i.e.
  `FlipFree`**.  It is a *normal form*: normalisation will not remove it, so it
  must be read where it stands.  It is, by the `…F?` layer (loan/borrow/box/
  tuple declared types) or by `asAdtHeader?`'s own arm (ADT declared types).

  ⚠ `flip (declSub …)` is likewise emitted by `halvesS`, but `declSub` is
  excluded on every reachable chain
  (`NoDeclSub.reachable_allUses_noDeclSub_uncond`), so it does not arise.
-/
import BorrowCheck.BC.Proofs.Transitivity.InvSplit
import BorrowCheck.BC.Proofs.Transitivity.ForgetBack

namespace BorrowCheck.BC
namespace FlipReadability

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — ⛔ the seven FLIP-BLIND readers

All `rfl`: each view's last clause is `| flip _ => exact none`.  These are the
readers `GenChain.reverse` destroys — and, critically, **the only readers a
gate or an introduction/elimination element has**. -/

section Blind
variable {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)

theorem flip_blind_mutLoanRightLast : (Gen.flip g).asMutLoanRightLast? = none := rfl
theorem flip_blind_mutLoanRightFirst : (Gen.flip g).asMutLoanRightFirst? = none := rfl
theorem flip_blind_mutLoanSameLast : (Gen.flip g).asMutLoanSameLast? = none := rfl
theorem flip_blind_shrLoanRightLast : (Gen.flip g).asShrLoanRightLast? = none := rfl
theorem flip_blind_mutLoanDeadLeftFirst :
    (Gen.flip g).asMutLoanDeadLeftFirst? = none := rfl
theorem flip_blind_shrLoanDeadLeftFirst :
    (Gen.flip g).asShrLoanDeadLeftFirst? = none := rfl
theorem flip_blind_forgetGate : (Gen.flip g).asForgetGate? = none := rfl
theorem flip_blind_forgetGateFirst : (Gen.flip g).asForgetGateFirst? = none := rfl

end Blind

/-! # §2 — ✅ the flip-TRANSPARENT readers

The six uniform-walk comparison views see through one `flip` via their `…F?`
layer, which delegates to the `…Blk?` layer — **and `…Blk?` reads `subst`
blocks**.  So `flip (subst …)` over a loan/borrow/box/tuple declared type is
read. -/

section Transparent
variable {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)

theorem flip_sees_mutLoan (h : g.asMutLoanBlk?.isSome = true) :
    (Gen.flip g).asMutLoanB?.isSome = true := by
  simp only [Gen.asMutLoanB?, Gen.asMutLoanF?]
  cases hx : g.asMutLoanBlk? with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some w => rfl

theorem flip_sees_shrLoan (h : g.asShrLoanBlk?.isSome = true) :
    (Gen.flip g).asShrLoanB?.isSome = true := by
  simp only [Gen.asShrLoanB?, Gen.asShrLoanF?]
  cases hx : g.asShrLoanBlk? with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some w => rfl

/-- ✅ **…and `asAdtHeader?` sees through a `flip` by its own arm**, with no
    wrapper at all — the case the `HasElemView` docstring mis-groups. -/
theorem flip_sees_adtHeader (h : g.asAdtHeader?.isSome = true) :
    (Gen.flip g).asAdtHeader?.isSome = true := by
  simp only [Gen.asAdtHeader?]
  cases hx : g.asAdtHeader? with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some w => rfl

end Transparent

/-! # §3 — ⚠⚠ THE DECIDING FACT: `halvesS` never flips a `.base`

`InvSplit.Gen.halvesS` (`InvSplit.lean:65`) emits a `flip` in exactly two clauses —
`.subst` and `.declSub`.  On `.base` **both halves are `.base`**.

⚠ A gate (`Subtype-MutableLoan-Right`, `Subtype-Bot`,
`Subtype-MutableBorrow-Dead-Right`, `Subtype-SharedBorrow-Dead-Right`) and every
introduction/elimination element is a real derivation, hence a `Gen.base`.  So
the seven blind readers of §1 are **never** presented with a `flip` by the
halving route.

That is the whole difference from the mirror. -/

/-- ✅ **`halvesS` on a `.base` produces two `.base`s — no `flip`.** -/
theorem halvesS_base_no_flip {a b : Value}
    (h : SubtypeVT D Δ Γ .invariant a b) :
    InvSplit.Gen.halvesS (Gen.base h) rfl
      = (Gen.base (.covariant h.out_inv.1), Gen.base (.covariant h.out_inv.2)) :=
  rfl

/-- ✅ …so the second half of a halved `.base` is still read by the blind
    readers: it is not wrapped.  Stated for the gate reader, which is the one
    the mirror lost. -/
theorem halvesS_base_second_half_readable {a b : Value}
    (h : SubtypeVT D Δ Γ .invariant a b)
    (hg : (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (.covariant h.out_inv.2)).asMutLoanRightLast?.isSome = true) :
    (InvSplit.Gen.halvesS (Gen.base h) rfl).2.asMutLoanRightLast?.isSome = true := hg

/-! # §4 — ⛔ the contrast, on the mirror side

`GenChain.reverse` flips **every** element.

⛔ RETIRED — this paragraph used to cite §76's `reverse_witness_all_views_none`
(*"merged, `Scratch/ReverseSubsumptionCheck.lean`"*) for the consequence on the
contravariant residue witness: **all six** chain views decline the reversed chain.
⚠ **Neither the declaration nor that file has ever existed in any commit on any
branch.**  ⭐ The claim is therefore **unwarranted, pending re-derivation** — not
refuted; nobody has shown a view that *does* fire.  Do not quote "all six views
decline" as an established result.

✅ What this file does establish, machine-checked, is the **element-level** root
cause from §1, which is strictly weaker but sound: the reversed chain's gate is
`Gen.flip (Gen.base (mutLoanRight …))`, and `asMutLoanRightFirst?` answers `none`
on it — see `flip_destroys_a_gate` directly below, which is stated about
`asMutLoanRightFirst?` only.  (⚠ the `Last?` reader is **not** covered by that
theorem; §1's flip-blind list is the reference for it — `asMutLoanRightLast?`
ends `| flip _ => none` in its source, which is a reading, not a proof here.)
Lifting even the `First?` half from one element to "all six chain views on the
whole reversed witness" is the step that is missing. -/

/-- ⛔ **The mirror's fatal step, isolated.**  A gate element that *is* read
    becomes unread the moment it is flipped. -/
theorem flip_destroys_a_gate {b σ : Value} {α : Option Lifetime}
    (hsub : SubtypeT D Δ (Γ.kill α) b σ) (hfrg : ForgettableT D Δ Γ true b) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .contravariant)
        (.contravariant (SubtypeT.mutLoanRight (v₀ := b) (v₁ := .mutLoan α σ)
          rfl rfl hsub hfrg))).asMutLoanRightFirst?.isSome = true ∧
      (Gen.flip (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .contravariant)
        (.contravariant (SubtypeT.mutLoanRight (v₀ := b) (v₁ := .mutLoan α σ)
          rfl rfl hsub hfrg)))).asMutLoanRightFirst? = none :=
  ⟨rfl, rfl⟩

/-! # §5 — ⚠ ITEM 1: is one scanning mechanism enough for all three polarities?

**No — and the reason is the same readability boundary.**

* **Contravariant.** Solved: `Scratch/ContraScan.lean`'s
  `GenChain.asMutLoanRightFirstScan?`.
* **Covariant.** ⚠ `GenChain.asMutLoanRight?` **already scans**, and I checked
  rather than assumed: its `cons` arm tries `t.asMutLoanRight?` *first*
  (recursing toward the last element) and falls back to §64's row-3 arm (gate at
  the **head**, tail absorbed by `asMutLoan?`).  So it claims a gate at the
  **last** position with any front, and a gate at any position whose **suffix**
  is a `Subtype-MutableLoan` comparison chain.  ⚠ Its limit is the mirror image
  of the contravariant scan's: both walk only through `mutLoan` comparisons.
  **Covariant needs no new mechanism.**
* **Invariant.** ⛔ **No claimant at all, at head or tail** — and no amount of
  scanning fixes it, because the *element* readers decline an invariant element
  outright, whatever its position (§6.1).  ⚠⚠ **Invariant is structurally
  different: it needs the HALVING route, not a scanning route** — and §3 is
  exactly why halving is available for it.

So the polarity-complete family is **scan + scan + halve**, not three scans. -/

/-- ⛔ **§6.1 — both gate readers decline an invariant element outright**,
    for *any* pair of halves and at *any* position.  So the invariant gap is a
    readability gap, not a positional one, and a scanning arm cannot close it. -/
theorem inv_gate_unread {a b : Value}
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (SubtypeVT.invariant h₀ h₁)).asMutLoanRightLast? = none ∧
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
        (SubtypeVT.invariant h₀ h₁)).asMutLoanRightFirst? = none :=
  ⟨rfl, rfl⟩

/-- ✅ **§6.2 — …but halving hands the covariant gate reader a `.base` it can
    read.**  Combined with §3 (`halvesS` never flips a `.base`) this is the
    route for the invariant position: project, then dispatch covariantly. -/
theorem inv_gate_readable_after_halving {a b : Value}
    (h : SubtypeVT D Δ Γ .invariant a b)
    (hg : (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (.covariant h.out_inv.1)).asMutLoanRightLast?.isSome = true) :
    (InvSplit.Gen.halvesS (Gen.base h) rfl).1.asMutLoanRightLast?.isSome
      = true := hg

/-! # §7 — axiom audit, in file -/

#print axioms FlipReadability.flip_blind_mutLoanRightLast
#print axioms FlipReadability.flip_blind_mutLoanRightFirst
#print axioms FlipReadability.flip_blind_mutLoanSameLast
#print axioms FlipReadability.flip_blind_shrLoanRightLast
#print axioms FlipReadability.flip_blind_mutLoanDeadLeftFirst
#print axioms FlipReadability.flip_blind_shrLoanDeadLeftFirst
#print axioms FlipReadability.flip_blind_forgetGate
#print axioms FlipReadability.flip_blind_forgetGateFirst
#print axioms FlipReadability.flip_sees_mutLoan
#print axioms FlipReadability.flip_sees_shrLoan
#print axioms FlipReadability.flip_sees_adtHeader
#print axioms FlipReadability.halvesS_base_no_flip
#print axioms FlipReadability.halvesS_base_second_half_readable
#print axioms FlipReadability.flip_destroys_a_gate
#print axioms FlipReadability.inv_gate_unread
#print axioms FlipReadability.inv_gate_readable_after_halving

end FlipReadability
end BorrowCheck.BC
