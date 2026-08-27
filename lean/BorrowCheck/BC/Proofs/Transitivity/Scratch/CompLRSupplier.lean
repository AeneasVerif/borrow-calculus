import BorrowCheck.BC.Proofs.Transitivity.Scratch.TransPortInfra
import BorrowCheck.BC.Proofs.Transitivity.Scratch.TransPortCasesBoth
import BorrowCheck.BC.Proofs.Transitivity.Scratch.TransPortCasesProm
import BorrowCheck.BC.Proofs.Transitivity.Scratch.TransPortCasesThird

/-! # ⭐⭐ WHO SUPPLIES `CompL` / `CompR` — the live answer

## ⭐ THE SHAPE-SEARCH RESULT, REPORTED BEFORE ANYTHING WAS BUILT

Searching for the **calls** (`Bundle`, `CompL`, `CompR`, `port`) rather than for
descriptions found **one** definition site in live:
`Scratch/TransPortInfra.lean` · `TransPortInfra.Bundle`, a `Prop` with exactly two
conjuncts — *"`.1` composes on the left and `.2` composes on the right"*.
⚠ **`CompL`/`CompR` themselves do not exist in live** under those names; the
identification below is with `Bundle`'s two conjuncts.

Following the **importers** (doctrine 40) gave the complete consumer set:
`TransPortCasesBoth`, `TransPortCasesProm`, `TransPortCasesThird`, and the
existing verdict artefact `TransPortCasesAudit` — ⭐ **an axiom audit that already
existed**, so no verdict was re-derived.

## ⭐⭐⭐ THE ANSWER

**Supplier: a strong induction over `Subtype` whose induction hypothesis is
`Bundle`.**  Every consumer takes `ih : Bundle …` and *produces* a `Bundle`;
`TransPortCasesThird.bundle_refl` is the base case, taking none.

| question | answer |
|---|---|
| Does the supplier **exist** in live? | ⛔ **NO.**  Only the *cases* exist.  ⛔ **No declaration produces `Bundle D Δ Γ x y` from `Subtype D Δ Γ x y`.** |
| Are the existing pieces **circular**? | ✅ **NO.**  All **19** audited declarations are `sorryAx`-free, out of an **error-free** file. |
| *Why* are they non-circular? | ⭐ Because they take the circular ingredients as **PARAMETERS** — `ih : Bundle …` and `ihForget` (backward forgettability).  `TransPortCasesProm`'s own header: *"Each helper takes recursive child compositions, same-parent fuel calls, and backward forgettability explicitly.  **No helper invokes a recursive definition.**"* |
| Is the case set **complete**? | ⛔⛔ **NO — 11 of 19.** |

## ⛔⛔ THE MISSING EIGHT, AND WHAT IS IN THEM

`Subtype` has **19** constructors; `bundle_*` covers **11** (`refl`, `shrBorrow`,
`mutLoan`, `shrLoan`, `box`, `tuple`, `mutLoanDeadLeft`, `shrLoanDeadLeft`,
`mutLoanSame`, `shrLoanRight`, `cons`).

⛔ **Missing**: `adt` · `adtStruct` · `bot` · `consAdt` · `mutBorrow` ·
`mutBorrowDeadRight` · `mutLoanRight` · `shrBorrowDeadRight`.

⇒ ⭐⭐⭐ **The missing set contains EXACTLY the two rules where
`Forgettable.ofSubtypeTStep` takes its `sorryAx` — `mutBorrow` and `adt`** — plus
the rest of the ADT family.
⇒ ⛔ **The direct route does NOT dodge the circularity.  It RELOCATES it into
`Bundle`'s missing cases, and they are the same two rules.**

## ⭐ WHY THAT IS STILL PROGRESS, STATED WITHOUT OVER-CLAIMING

1. ✅ **11 of 19 cases are already proved, non-circularly.**  Whatever is hard is
   confined to eight named constructors.
2. ⭐⭐ **The same induction shape has already succeeded once**:
   `BorrowCheck.BC.SharedSubtype.trans` is **`sorryAx`-free** (measured this
   round, error-free file), and `TransPortInfra` imports precisely that module.
3. ⭐ **`Bundle`'s fuel is NOT `ComposeRec`'s.**  `ComposeRec` is indexed by the
   *chain's* `(comp₁, decl, mass)`; `Bundle` is indexed by `sizeOf z < n` /
   `sizeOf w < n` — the **partner value's size**, supplied by the caller.  ⇒ it is
   a **value-size strong induction**, which is what `SharedSubtype.trans` already
   does.

## ⚠⚠ THE HEDGES — and one is a prediction, not a caveat

* ⛔ **The identity with `-w5`'s `CompL`/`CompR` is a READ.**  Those definitions
  are not in this tree and this lane cannot see them; what is checked here is that
  `Bundle`'s two conjuncts **have** the left-compose / right-compose shape (§1).
  ⚠ *"Same name in two trees"* has been wrong twice this session.
* ⚠⚠ **A PREDICTION about why the eight are missing.**  `Bundle`'s index is
  **value size only**, and the project's standing result is that **values alone do
  not suffice** for full transitivity — the measure must rank the **derivations**.
  ⇒ ⛔ the eight may be missing *for that reason*, not for want of effort.
  ⚠ ⛔ **Not established here**; stated so it can be checked rather than
  rediscovered.
* ⛔ Nothing here asserts the supplier can be completed.  ⚠ The condition and its
  supplier, named together (doctrine 33): the condition is **`BundleSupplied`**
  (§2); its intended supplier is **the strong induction whose cases these are**,
  patterned on `SharedSubtype.trans`.
-/

namespace BorrowCheck.BC
namespace CompLRSupplier

open TransPortInfra

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx} {x y : Value}

/-! ## §1 — THE IDENTIFICATION, AS A TYPE

⭐ Written out so the claim *"`Bundle` is the left/right composition pair"* is a
`rfl`, not a reading of a docstring. -/

/-- Composition **on the left**: extend `x ≤ y` with an arbitrary partner on the
    right.  Fuel-indexed by the **partner's value size**. -/
def CompL (D : DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx) (x y : Value) : Prop :=
  ∀ (n : Nat) {Γ' : LftCtx} {z : Value},
    Ctx.Le Γ₀ Γ' → sizeOf z < n → Subtype D Δ Γ' y z → Subtype D Δ Γ' x z

/-- Composition **on the right**: extend `x ≤ y` with an arbitrary partner on the
    left.  Same fuel index. -/
def CompR (D : DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx) (x y : Value) : Prop :=
  ∀ (n : Nat) {Γ' : LftCtx} {w : Value},
    Ctx.Le Γ₀ Γ' → sizeOf w < n → Subtype D Δ Γ' w x → Subtype D Δ Γ' w y

/-- ⭐⭐ **`Bundle` IS the pair** — definitionally. -/
theorem bundle_eq_compL_and_compR :
    Bundle D Δ Γ₀ x y ↔ (CompL D Δ Γ₀ x y ∧ CompR D Δ Γ₀ x y) := Iff.rfl

/-! ## §2 — THE MISSING SUPPLIER, NAMED

⛔ Nothing in live inhabits this.  It is stated so the gap has a type. -/

/-- ⛔ **The supplier that does not exist.**  What an assembled strong induction
    over `Subtype` would produce, and what every consumer of `Bundle` needs. -/
def BundleSupplied : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {x y : Value},
    D.WellFormed → x.WellFormed D Δ → Subtype D Δ Γ x y → Bundle D Δ Γ x y

/-- ⭐ …and it delivers both halves, for **every** partner, at every fuel. -/
theorem compL_of_supplied (H : BundleSupplied) (hD : D.WellFormed)
    (hwf : x.WellFormed D Δ) (h : Subtype D Δ Γ₀ x y) :
    CompL D Δ Γ₀ x y ∧ CompR D Δ Γ₀ x y :=
  bundle_eq_compL_and_compR.mp (H hD hwf h)

end CompLRSupplier
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.CompLRSupplier.bundle_eq_compL_and_compR
#print axioms BorrowCheck.BC.CompLRSupplier.compL_of_supplied
-- ⚠ Verified to resolve **in this lane's own cone**: the eleven existing cases'
-- home modules, and the precedent induction.
#check @BorrowCheck.BC.TransPortCasesThird.bundle_refl
#check @BorrowCheck.BC.TransPortCasesBoth.bundle_box
#check @BorrowCheck.BC.TransPortCasesProm.bundle_cons
#print axioms BorrowCheck.BC.SharedSubtype.trans
end Audit
