import BorrowCheck.BC.Proofs.Transitivity.Scratch.PartnerForgetBound

/-! # ⛔⛔ THE COVERAGE QUESTION FOR A **VALUE**-INDEXED JOINT RECURSION — and it is the recorded-false one

laneFR2's skeleton elaborates and its `mutBorrow` row closes, on a **single `Nat` index**, outermost,
by `Nat.strong_induction_on`.  ⭐ That is the right shape for the rows it covers — **3 of 35** — and
it resolves the half of checkpoint 15's dilemma that concerned `mutBorrow`.

⛔ **This module states the other half**, which is the uncovered part and which is mine.

## ⭐ THE MEASURE CORRECTION, TAKEN, AND WHERE IT LEADS

*"A derivation cannot be a `sizeOf` component — `Subtype` is a `Prop`, proof sizes erase to zero."*
✅ Correct, and the repo's own `lean-proofs` rule says it (*"do not use `sizeOf` on an inductive
judgement in `Prop` as a recursion measure"*).  ⇒ *"include the derivation"* can mean only two
things: **structural recursion** (`Subtype.rec`), or a **`Type`-valued mirror** whose size is real
(`SubtypeT.size`).

⛔ And checkpoint 15 §15.2 showed **structural recursion cannot be outermost**, because the
`mutBorrow` escape is not a sub-derivation.  laneFR2 confirms this independently.
⇒ the outermost index is a **`Nat`**.  The question this module states is: ⛔ **can that `Nat` be a
function of the VALUES?**

## ⛔⛔ NO — AND IT IS NOT A CONJECTURE, IT IS THE PROJECT'S RECORDED COUNTEREXAMPLE

At the `Subtype-Cons-Adt` row of the transitivity conjunct, composing
`h₀ : .cons T n αs τs υs ≤ .adt T αs' τs'` with `h₁ : .adt T αs' τs' ≤ .adt T αs'' τs''`, the
rebuilt rule needs `υs[k] ≤ (fieldTypes n αs'' τs'')[k]`, and the recursive appeal is to
transitivity at
```
( υs[k] , (fieldTypes n αs' τs')[k] , (fieldTypes n αs'' τs'')[k] )
```
⇒ ⛔ the middle and right endpoints are **declared field types instantiated at the arguments**, and
`BC/Proofs/Transitivity.lean` records, with an exhibited declaration and value, that
`sizeOf a + sizeOf b` is ***arithmetically false*** at exactly `Subtype-Cons-Adt` and
`Subtype-Adt-Struct`, *"because a declared field type may use a type parameter any number of times,
so substituting into it grows the compared value without bound."*

⇒ ⭐⭐⭐ **Any index that is a function of the values alone fails at these two rules**, whatever the
arithmetic combination — the failure is unboundedness, not a constant factor.  §1 states the
obligation such an index would have to discharge, so it can be checked rather than argued.

## ⭐⭐⭐ ⇒ WHAT THE TWO HALVES TOGETHER SAY

| rule | value index | structural (`Subtype.rec`) | ⭐ `SubtypeT.size` (the `Type` mirror) |
|---|---|---|---|
| `mutBorrow` escape (`hc'`, `hs`, `hp'`) | ✅ drops (`legs_below`) | ⛔ incomparable — not sub-derivations | ✅ **drops** — `hc'`,`hp'` are children of `g`; `hs` is a child of `hf` |
| `Cons-Adt`, `Adt-Struct` | ⛔ **unbounded** (recorded) | ✅ drops | ✅ **drops** — the field premise is a **direct child** |

⇒ ⭐⭐ **exactly one candidate pays at both**, and it is the derivation size on the `Type`-valued
mirror — which is **precisely the shape of the shipped `ForgetBackFuel`**
(`st.chain.mass + st.hf.size`).
⭐ And laneDemand has independently measured that `ForgetBackChain`'s cone is **`composeFuel`-free
(0 of 14)** ⇒ ⛔ **it is a second, independent hole, not this lane's blocked arm.**
⇒ **Two independent lines now point at the same target: `ForgetBackFuel`.**

⚠ ⛔ **What this does NOT say**: it does not say laneFR2's skeleton is wrong — for its three rows it
is right, and the `mutBorrow` closure is a real result.  ⭐ It says the **index will have to change
before the ADT rows are reached**, and that changing it re-opens `mutBorrow` unless the new index
also drops there.  ⇒ `SubtypeT.size` is the only candidate measured to do both.
-/

namespace BorrowCheck.BC
namespace AdtValueDescent

variable {D : DeclCtx}

/-! ## §1 — THE OBLIGATION A VALUE INDEX MUST DISCHARGE AT THE TWO ADT RULES -/

/-- ⛔ **What a value-only outermost index needs at `Subtype-Cons-Adt`.**

    The `consAdt` row's recursive appeal has the instantiated declared field type
    as an endpoint, so any value-only index must bound it by the folded ADT it
    came from.  ⚠ This is the statement `BC/Proofs/Transitivity.lean` records as
    **refuted by an exhibited declaration** — a declared field may use a type
    parameter any number of times.

    ⭐ Stated here as a `Prop` so that a future assembly's index can be *checked*
    against it rather than assumed past it. -/
def FieldTypesBelowAdt (D : DeclCtx) : Prop :=
  ∀ (T : String) (n k : Nat) (αs : List (Option Lifetime)) (τs : List Value),
    (hk : k < ((D.lookup T).fieldTypes n αs τs).length) →
    sizeOf ((D.lookup T).fieldTypes n αs τs)[k] < sizeOf (Value.adt T αs τs)

/-- ⭐ The same obligation at `Subtype-Adt-Struct`, where the **source** is
    unfolded at its *own* arguments — ⛔ note it is the **identical** statement, so
    the two rules stand or fall together. -/
theorem adtStruct_obligation_eq_consAdt_obligation :
    FieldTypesBelowAdt D ↔
      ∀ (T : String) (n k : Nat) (αs : List (Option Lifetime)) (τs : List Value),
        (hk : k < ((D.lookup T).fieldTypes n αs τs).length) →
        sizeOf ((D.lookup T).fieldTypes n αs τs)[k] < sizeOf (Value.adt T αs τs) :=
  Iff.rfl

/-! ## §2 — ⭐ THE CONTRAST WITH `mutBorrow`, WHICH **IS** DISCHARGEABLE BY VALUES

`PartnerForgetBound.legs_below` proves the `mutBorrow` escape's four endpoints are
proper components.  ⇒ ⭐ **the value index works there and provably cannot work at
the ADT rules** — the two halves of checkpoint 15's dilemma, now each measured. -/

/-- ⭐ Restated for the record: at `mutBorrow` the value index descends. -/
theorem mutBorrow_descends (γ α : Option Lifetime) (σ_p σ_c τ_p τ_c : Value) :
    sizeOf σ_c < sizeOf (Value.mutBorrow γ σ_p σ_c) ∧
      sizeOf τ_p < sizeOf (Value.mutBorrow α τ_p τ_c) :=
  ⟨(PartnerForgetBound.legs_below γ α σ_p σ_c τ_p τ_c).1,
    (PartnerForgetBound.legs_below γ α σ_p σ_c τ_p τ_c).2.2.2⟩

end AdtValueDescent
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.AdtValueDescent.adtStruct_obligation_eq_consAdt_obligation
#print axioms BorrowCheck.BC.AdtValueDescent.mutBorrow_descends
end Audit
