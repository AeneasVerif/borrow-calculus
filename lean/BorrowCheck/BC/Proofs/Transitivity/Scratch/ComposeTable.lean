/-
  Scratch.ComposeTable — the endpoint-composability table, in Lean.

  ⚠⚠ Purpose: bound step 2 **without the model**.  An adjacent pair `[g, h]`
  exists only if `g`'s RIGHT endpoint is `h`'s LEFT endpoint, so listing those
  two heads per rule decides mechanically which `[introduction, X]` pairs can
  exist at all.  ⛔ That reasoning is what killed the `shrLoan`-24 cell, and it
  cannot inherit the model's fidelity gaps because it is derived from the rules.

  ⚠ **Level chosen: the VIEWS, not the constructors.**  `Gen.IsIntro` is defined
  as `asMutLoanSameLast?.isSome ∨ asShrLoanRightLast?.isSome`, so a view-level
  table is what the dispatch actually consults, and polarity is handled where
  polarity lives — inside the views.  ⛔ A constructor-level table would have to
  be restated per variance and would not match `IsIntro`.

  ⚠⚠ **The introduction side has exactly TWO rows**, because `Gen.IsIntro` names
  exactly two views.  That is the whole introduction side of the table.

  Provenance: **[MC]** machine-checked, **[SRC]** read from source.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace ComposeTable

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-! ## The introduction side — right endpoints -/

/-- **Row 1.**  A `mutLoanSame` introduction ends at a **mutable loan**. **[MC]** -/
theorem intro_mutLoanSame_right (g : Gen D Δ Γ p a b)
    (hx : g.asMutLoanSameLast?.isSome = true) : ∃ α τ', b = .mutLoan α τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ', _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ', he⟩

/-- **Row 2.**  A `shrLoanRight` introduction ends at a **shared loan**. **[MC]** -/
theorem intro_shrLoanRight_right (g : Gen D Δ Γ p a b)
    (hx : g.asShrLoanRightLast?.isSome = true) : ∃ α τ', b = .shrLoan α τ' := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ', _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ', he⟩

/-- ⚠⚠ **The introduction side, complete.**  `Gen.IsIntro` unfolded: an
    introduction ends at a **loan**, mutable or shared, and at nothing else.

    ⛔ **This is the whole constraint the right-hand neighbour must satisfy: its
    LEFT endpoint must be a `.mutLoan` or a `.shrLoan`.** Every candidate whose
    left endpoint is a `.box`, `.tuple`, `.adt`, `.cons`, `.mutBorrow`,
    `.shrBorrow`, `.lit`, `.var` or `.bot` is **non-composable** and cannot be a
    stranding at all. **[MC]** -/
theorem intro_ends_in_loan (g : Gen D Δ Γ p a b)
    (hi : g.asMutLoanSameLast?.isSome = true ∨
      g.asShrLoanRightLast?.isSome = true) :
    (∃ α τ', b = .mutLoan α τ') ∨ (∃ α τ', b = .shrLoan α τ') := by
  rcases hi with h | h
  · exact Or.inl (intro_mutLoanSame_right g h)
  · exact Or.inr (intro_shrLoanRight_right g h)

/-! ## ⛔⛔ RETRACTION — the one-sided table excluded three cells WRONGLY

An earlier version of this section concluded from `intro_ends_in_loan` that
`bot` (18), `shrBorrowDeadRight` (10) and `mutBorrowDeadRight` (4) were
**non-composable** after an introduction.  ⛔ **All three exclusions are WRONG
and are withdrawn.**  The theorems below are unaffected — the error was in what
was inferred from them.

**[SRC]** `SubtypeT.lean`, left/right endpoints:

| rule | LEFT endpoint `v₀` | RIGHT endpoint `v₁` |
| --- | --- | --- |
| `bot` (`:85`) | ⚠ **`v₀ = τ` — unconstrained** | `.bot τ_b` |
| `mutBorrowDeadRight` (`:92`) | ⚠ **shaped only by `ForgettableT D Δ Γ false v₀`** | `.mutBorrow α τ_p τ_c` |
| `shrBorrowDeadRight` (`:101`) | ⚠ **same** | `.shrBorrow α τ` |

⚠⚠ **These are forget-RIGHT rules: each ENDS at its shape and BEGINS ANYWHERE.**
So all three compose after an introduction, and the 32 occurrences stand.

⚠⚠⚠ **The methodological cause, recorded because it is the point:** the theorem
below was *named* `bot_not_composable_after_intro`, but what it proves is that
**the INTRODUCTION'S OWN right endpoint** is not a `.bot` — it restates
`intro_ends_in_loan` and says nothing whatever about the neighbour.  ⛔ **A name
asserted more than a statement, and three readers reasoned from the name.**  It
is renamed below to what it proves.

⚠ **Hence the table must be TWO-SIDED.**  A right-endpoint list alone cannot
exclude anything: exclusion needs the *neighbour's LEFT* endpoint, and for the
whole forget-right family that is unconstrained (`"?"`).

## ⚠ A real filter on those 18 — and it is NOT a shape condition

For `[introduction, bot]` the `bot` rule needs `ForgettableT D Δ Γ false v₀` of
the introduction's right endpoint.  **[SRC]** `Forgettable.mutLoan`
(`BC/Subtyping.lean:486-491`) carries the premise `(inside = true ∨ LftDead Γ β)`,
so at `inside = false` it forces **`LftDead Γ β`**.

⚠⚠ **That is a LIVENESS condition on the loan's lifetime, invisible to any
endpoint-head table.**  It is the genuine filter on the `bot` cell, and it must
be recorded as *not-shape* so nobody tries to discharge it with a head
constructor. -/

/-- **The introduction's OWN right endpoint is not a `.bot`.**

    ⚠⚠ **This does NOT bound the neighbour.**  `b` here is the introduction's
    right endpoint, so the statement is a corollary of `intro_ends_in_loan` and
    says nothing about what may follow.  ⛔ Its previous name
    (`bot_not_composable_after_intro`) claimed otherwise and caused three wrong
    exclusions; the proof was always correct. **[MC]** -/
theorem intro_right_endpoint_ne_bot (g : Gen D Δ Γ p a b)
    (hi : g.asMutLoanSameLast?.isSome = true ∨
      g.asShrLoanRightLast?.isSome = true) (τ : Value) : b ≠ .bot τ := by
  rcases intro_ends_in_loan g hi with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;>
    rw [he] <;> exact fun h => by simp at h

/-- ⚠⚠ **The not-shape row of the table.**  A mutable loan is forgettable
    *outside* only if its lifetime is dead.

    ⚠ This is the real filter on the `bot` / `mutBorrowDeadRight` /
    `shrBorrowDeadRight` cells: those rules need
    `ForgettableT D Δ Γ false v₀` of the introduction's right endpoint, and an
    introduction ends at a loan (`intro_ends_in_loan`).  ⛔ **It is a LIVENESS
    condition, not a head-constructor condition, so no endpoint table can see
    it.** **[MC]** -/
theorem lftDead_of_forgettable_mutLoan {β : Option Lifetime} {τ : Value}
    (h : ForgettableT D Δ Γ false (.mutLoan β τ)) : LftDead Γ β := by
  cases h with
  | mutLoan hv _ hd =>
      injection hv with hβ hτ
      subst hβ
      exact hd.resolve_left (by simp)
  | _ => simp_all

/-- **The shared-loan mirror.** **[MC]** -/
theorem lftDead_of_forgettable_shrLoan {β : Option Lifetime} {τ : Value}
    (h : ForgettableT D Δ Γ false (.shrLoan β τ)) : LftDead Γ β := by
  cases h with
  | shrLoan hv _ hd =>
      injection hv with hβ hτ
      subst hβ
      exact hd.resolve_left (by simp)
  | _ => simp_all


end ComposeTable
end BorrowCheck.BC

/-! ## Axiom audit — every declaration in this module -/

section AxiomAudit
open BorrowCheck.BC.ComposeTable
#print axioms intro_mutLoanSame_right
#print axioms intro_shrLoanRight_right
#print axioms intro_ends_in_loan
#print axioms intro_right_endpoint_ne_bot
#print axioms lftDead_of_forgettable_mutLoan
#print axioms lftDead_of_forgettable_shrLoan
end AxiomAudit
