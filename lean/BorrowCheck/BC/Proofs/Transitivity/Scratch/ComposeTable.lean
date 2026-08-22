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

/-! ## ⚠⚠ What the introduction side already decides

⚠ **`bot` is NOT composable after an introduction.**  `Subtype-Bot`'s left
endpoint is a `.bot`, and an introduction ends at a `.mutLoan` or a `.shrLoan`;
`Value.bot ≠ Value.mutLoan` and `≠ Value.shrLoan` by `noConfusion`.  ⛔ So the
model's **`bot` 18** cell cannot be an `[introduction, base]` stranding.
⚠ (`Subtype-Bot` is separately HOLE 18's — *"the class this skeleton originally
MISSED"* — and is not designed for here.)

⚠ Likewise `mutBorrowDeadRight` (4) and `shrBorrowDeadRight` (10) begin at a
**borrow**, not a loan, so they too are non-composable after an introduction.

⚠⚠ **Of the model's seven intro-side cells, only three survive composability at
all** — `shrLoan` (24), `mutLoan` (13) and `mutLoanRight` (6) — plus
`shrLoanRight` (1), whose left endpoint is unconstrained.  **`bot` 18,
`shrBorrowDeadRight` 10 and `mutBorrowDeadRight` 4 — 32 of the 76 — are
excluded by endpoint heads alone.** -/

/-- ⚠ **`bot` cannot follow an introduction.**  Stated as the composability
    failure it is. **[MC]** -/
theorem bot_not_composable_after_intro (g : Gen D Δ Γ p a b)
    (hi : g.asMutLoanSameLast?.isSome = true ∨
      g.asShrLoanRightLast?.isSome = true) (τ : Value) : b ≠ .bot τ := by
  rcases intro_ends_in_loan g hi with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;>
    rw [he] <;> exact fun h => by simp at h

end ComposeTable
end BorrowCheck.BC

/-! ## Axiom audit — every declaration in this module -/

section AxiomAudit
open BorrowCheck.BC.ComposeTable
#print axioms intro_mutLoanSame_right
#print axioms intro_shrLoanRight_right
#print axioms intro_ends_in_loan
#print axioms bot_not_composable_after_intro
end AxiomAudit
