import BorrowCheck.BC.Proofs.Transitivity.Scratch.AdtValueDescent
import BorrowCheck.BC.Proofs.Transitivity.SubtypeT

/-! # ⛔⛔⛔ THE THIRD RANK **ERASES** OVER `Prop` DERIVATIONS — it is the shipped cone, not a new route

Checkpoint 17 recommended indexing the joint recursion by the **state's** derivation size,
`size g + size hf`, on the `Type`-valued mirror.  ⭐ The supervisor's deciding question was:

> *"State plainly whether your assembly needs an inhabitant of that cone or manufactures its own
> descent."*

⛔ **It needs that cone.  It IS that cone.**  §1 proves why, in one line, before any row was built.

## ⭐⭐⭐ THE ARGUMENT

`Subtype` is a **`Prop`**.  `Subtype.nonemptyT h : Nonempty (SubtypeT D Δ Γ a b)` has a result type
that is itself a `Prop` **and does not mention `h`** ⇒ by **definitional proof irrelevance** any two
derivations of the same statement give the **same** `Nonempty` proof; and `Nonempty.some` is
`Classical.choice`, which is a function of that proof.

⇒ ⭐⭐⭐ **`h.nonemptyT.some` depends only on `(D, Δ, Γ, a, b)` — NOT on `h`.**  §1 proves it by
`rfl`.

⇒ ⛔ **`(h.nonemptyT.some).size` is a function of the ENDPOINTS ALONE.**  It carries no information
about the derivation, so ⛔ **there is no reason whatsoever for it to drop at a rule's premises** —
the mirror chosen at a premise is picked by `Classical.choice` from the premise's own type, with no
structural relation to the mirror chosen at the conclusion.

⇒ ⭐⭐ **A derivation rank cannot be attached to a `Prop`-level statement at all.**  This is the
same fact the repo's `lean-proofs` rule states for `sizeOf` (*"proof sizes erase to zero"*), but it
bites one level further out: ⛔ **even routing through a `Type`-valued mirror does not rescue it, as
long as the STATEMENT quantifies over `Prop` derivations.**

## ⇒ WHAT THIS MEANS FOR THE ASSEMBLY

⭐ The third rank is real, but it is available **only to a statement that takes `SubtypeT` /
`ForgettableT` as arguments** — because only then is the derivation *data* the rank can read.
⇒ ⛔⛔ **that statement is `ComposeFuel` / `ForgetBackFuel`.**  There is no third route: indexing by
the state's derivation size *is* the shipped construction, restated.

⚠ **Consequences, stated plainly and without softening:**
1. ⛔ An assembly on the third rank **does not manufacture its own descent**; it lands in the
   `ForgetBackFuel` cone, which checkpoint 12 measured **uninhabited** and laneDemand measured
   **`composeFuel`-free (0 of 14)** with all 12 producers conditional.
2. ⭐ This is **not** bad news about the cone — laneDemand's walk makes it a genuinely *separate*
   hole, so inhabiting it does **not** require this lane's blocked arm.
3. ⛔ But it **is** decisive about the shape: ⛔ **there is no `Prop`-level joint recursion that
   covers both the ADT rules and the escape.**  Checkpoint 17's three-row table is correct, and its
   third row is only reachable from `Type`.

## ⭐ WHY THIS WAS WORTH ONE MODULE BEFORE 35 ROWS
The supervisor's instruction was to *"build in the order that exposes the rank fastest — the ADT
rows and the escape first."*  ⭐ §1 exposes it **faster still**, and at zero row-cost: the rank is
refuted **before** any row is written, by a `rfl`.
-/

namespace BorrowCheck.BC
namespace RankErasure

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}

/-! ## §1 — ⭐⭐⭐ THE MIRROR OF A `Prop` DERIVATION IS INDEPENDENT OF THE DERIVATION -/

/-- ⭐⭐⭐ **Definitional proof irrelevance erases the derivation.**  Two different
    `Subtype` derivations of the same statement select the **same** `SubtypeT`
    mirror — so the mirror, and hence its size, is a function of
    `(D, Δ, Γ, a, b)` alone.

    ⛔ ⇒ **`(·.nonemptyT.some).size` cannot serve as a recursion rank over `Prop`
    derivations**, because it contains no information that could decrease at a
    premise. -/
theorem nonemptyT_some_indep (h₁ h₂ : Subtype D Δ Γ a b) :
    h₁.nonemptyT.some = h₂.nonemptyT.some := rfl

/-- ⭐ The same for `Forgettable`, which the state rank's second summand reads. -/
theorem forgettable_nonemptyT_some_indep {ins : Bool} {v : Value}
    (f₁ f₂ : Forgettable D Δ Γ ins v) :
    f₁.nonemptyT.some = f₂.nonemptyT.some := rfl

/-- ⛔ **The rank itself erases**: the state rank computed from `Prop`
    derivations is constant in those derivations. -/
theorem stateRank_indep {ins : Bool} {v : Value}
    (h₁ h₂ : Subtype D Δ Γ a b) (f₁ f₂ : Forgettable D Δ Γ ins v) :
    (h₁.nonemptyT.some).size + (f₁.nonemptyT.some).size
      = (h₂.nonemptyT.some).size + (f₂.nonemptyT.some).size := rfl

/-! ## §2 — ⭐ WHAT REMAINS AVAILABLE, AND WHAT DOES NOT

⛔ **Not available**: any `Prop`-level joint statement indexed by a derivation rank.
⭐ **Available**: the very same rank on a statement whose derivations are **data** —
`SubtypeT` / `ForgettableT` — which is `ComposeFuel` / `ForgetBackFuel`.
⚠ ⛔ **and those remain uninhabited**; nothing here inhabits them, and
`Forgettable.ofSubtypeT` / `ComposeRec.ofFuel` remain banned. -/

end RankErasure
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.RankErasure.nonemptyT_some_indep
#print axioms BorrowCheck.BC.RankErasure.forgettable_nonemptyT_some_indep
#print axioms BorrowCheck.BC.RankErasure.stateRank_indep
end Audit
