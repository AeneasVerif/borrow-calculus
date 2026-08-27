import BorrowCheck.BC.Proofs.Transitivity.Scratch.ResidueByShape
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ChosenPhase

/-! # ⛔⛔ THE WALK's TERMINATION OBSTACLE — it is at row **9a**, ⛔ **NOT** row 9b

⛔⛔⛔ **THIS MODULE CORRECTS ADDENDUM 39 §5, WHICH THIS LANE WROTE AND THE
SUPERVISOR RELAYED AS A HEADLINE.**  The claim was:

> *"Row 9b's `Forgettable-Struct` field types are not guaranteed smaller than the
> ADT ⇒ any termination argument for a `forgetBack` clause meets a real obstacle
> there."*

⛔ **Wrong row, and wrong quantity.**  `forgetBack` does **not** recurse on value
size at all.  Its measure is
`(ForgetState.comp₁ c hf, hf.size, c.decl, c.mass)` — the second component is the
**carried DERIVATION's size** (`forgetBackFuel`, `ForgetBack.lean`), which is the
project's own standing result that the measure must rank derivations, not values.
⇒ *"the field types may be larger than the ADT"* is a statement about **values**
and is **not the measure**, so it obstructs nothing.

✅ **Row 9b is SERVED, and it is shipped.**  `forgetStructFront` exists, is wired
into `forgetDispatch`, and terminates: `ForgettableT.AdtView`'s `.struct` payload
**carries** `hsz : ∀ k hk, (fs k hk).size < s` at `s := hf.size`.  §1 extracts it.

⛔⛔ **The obstacle is at row 9a — the `Forgettable-Adt` target — and the shipped
source already says so**, in `ForgetBack.lean`'s §75.7 preamble:

> *"⚠ **`Subtype-Cons-Adt` under a `Forgettable-Adt` target is declined.**  There
> the target's fields are forgettable only through
> `TypeDecl.fieldTypes_forgettable`, **whose derivation is unbounded in the
> inputs** — that is what `FGen` (`SubtypeTGen`) exists for and it needs the
> third, `FG` function.  The `Forgettable-Struct` target is served."*

⛔⛔ **RETRACTED IN REVIEW — the obstacle is NOT what makes the entry witness
decline.**  A draft said *"that is exactly the branch the entry witness needs"*.
✅ The two supporting facts are true — `chainW2`'s declaration has **two**
constructors, so `Forgettable-Struct`'s `hone` is unavailable, and the target's
forgettability is a `Forgettable-Adt` derivation (`GateBridge2.LaneGate.hfmTrueW`).
⛔ **But the witness never reaches the branch this module is about.**
`GateBridge2.forgetUnfoldFront_genW_none` declines through
`unfoldFields?_none_of_ctor_ne_zero` — the **`ctor ≠ 0` guard** — *before*
`hf.adtView` is inspected at all.  ⛔ **And the witness's constructor has ZERO
fields**, so a completed clause would make **no recursive field call there** and
incur **no descent obligation** at that state whatsoever.

⇒ ⭐⭐ **The termination obstacle is a GENERAL-CASE obligation, ⛔ not a blocker
on the entry witness.**  ⚠ That is materially weaker than the draft claimed, and
it changes the priority: it is something any *complete* clause must meet, ⛔ not
something standing between us and this chain.

## ⚠ THE LANDING-SITE COMPARISON — ⛔ **RETRACTED as stated**

A draft claimed the obstacle *"discriminates the two landing sites"* and *"leaves
the ARM route untouched"*.  ⛔ **Not established.**

✅ **What is true**: `MissingArmMutLoanRight.composeMutLoanRightOfSource`'s body
performs **no** `forgetBack` recursion, and its own termination is discharged
(`MissingArmTermination`).
⛔ **What does not follow**: that the arm *route* escapes.  The arm assumes
`hfa : ForgettableT D Δ Γ true a`; a producer of
`MutLoanRightSourceForgettable` is still required, and in the tail-gate case that
producer must transport forgettability from the midpoint to the chain source —
⛔ **the same transport**.  `MissingArmMutLoanRight` §7 says so itself: the
constructor case is *"the same obligation as §1, one level down"*.

⇒ ✅ **Supportable**: the arm **body** has no `forgetBack` call.  ⛔ Route
discrimination waits on a terminating construction of the residue.

## ⚠ WHAT IS ESTABLISHED HERE, AND AT WHAT STRENGTH

✅ **Machine-checked** (§1): `structFieldsSized` **produces** the strictly-smaller
field-type family from the target's derivation alone on the `-Struct` branch, and
answers `none` on the `-Adt` branch — ⛔ **that `none` is the obstacle, exhibited
as a value rather than argued.**
✅ **Machine-checked** (§1): the `-Adt` branch's decrease exists but is over the
**clause-selected type arguments `τs[j]`** (`adtClauseArgsSized`), ⛔ **not** the
instantiated field types an unfold clause needs.  Different index set, different
values ⇒ ⛔ no size fact transfers.  The two branches are exhaustive
(`structFieldsSized_or_adtClauseArgsSized`).
⚠ **Read, not proved**: that *no* producer of field-type forgettability under an
`-Adt` target carries the required bounds; and that no theorem relates the
clause-argument family to the field-type family.  ⭐ Backed by the **type** of the one
that exists — `ChosenPhase.adtTargetFieldsT`'s codomain is a bare
`ForgettableT`, with **no size component** — and by the shipped docstring above.
⛔ *"No such producer exists"* is a claim about the estate, ⛔ **not a type**, and
this lane has been wrong four rounds running by stating exactly that kind of
sentence; it is marked as a read.
-/

namespace BorrowCheck.BC
namespace ForgetAdtDescent

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool}

/-! ## §1 — ✅ THE DECREASE, **PRODUCED FROM `hf` ALONE**, and where it stops

⭐ Stated as functions rather than as restatements of their own hypotheses: each
takes only the target's `ForgettableT` and returns the strictly-smaller family
its branch carries.  ⛔ The `none` branch of the first **is the obstacle**. -/

/-- ✅⛔ **Row 9b's decrease, and row 9a's absence, in one function.**

    Given the target's forgettability, `ForgettableT.adtView` is total; its
    `Forgettable-Struct` branch **carries** `hsz`, so the instantiated field
    types come with derivations strictly smaller than `hf`'s — which is exactly
    what `forgetBackFuel`'s second measure component needs, and why
    `forgetStructFront` is shipped and terminates.

    ⚠ **And it answers `none` on the `Forgettable-Adt` branch.**  ⛔ *Corrected
    in review*: that `none` is a fact about **how this function dispatches**, ⛔
    **not** a proof that no field-family producer exists.  What it shows is that
    **the view itself** offers no field-type family on that branch. -/
noncomputable def structFieldsSized {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} (hf : ForgettableT D Δ Γ ins (.adt T αs τs)) :
    Option ((τf : List Value) ×'
      (fs : ∀ k (hk : k < τf.length), ForgettableT D Δ Γ ins τf[k]) ×'
      ∀ k (hk : k < τf.length), (fs k hk).size < hf.size) :=
  match hf.adtView with
  | .struct τf _ _ _ _ fs _ hsz _ => some ⟨τf, fs, hsz⟩
  | .adt _ _ _ _ _ _ _ _ _ _ => none

/-- ✅ **Row 9a does descend — on the WRONG FAMILY.**  The `Forgettable-Adt`
    branch carries `hsz` too, but for the **clause-selected type arguments**
    `τs[j]`, indexed by `j` through `C.vars`.

    ⚠ An unfold clause needs the **instantiated field types**
    `(D.lookup T).fieldTypes n αs τs`, indexed by `k`.  ⛔ *Corrected in review*:
    that the two families are differently indexed does **not by itself** prove no
    size fact relates them — **this declaration supplies no such conversion**,
    which is all that is claimed. -/
noncomputable def adtClauseArgsSized {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} (hf : ForgettableT D Δ Γ ins (.adt T αs τs)) :
    Option ((C : ForgetClause) ×'
      (qs : ∀ j (hj : j < τs.length) (ij : Bool),
        C.vars[j]? = some (some ij) → ForgettableT D Δ Γ ij τs[j]) ×'
      ∀ j (hj : j < τs.length) (ij : Bool)
        (hij : C.vars[j]? = some (some ij)), (qs j hj ij hij).size < hf.size) :=
  match hf.adtView with
  | .adt C _ _ _ _ _ qs _ hsz _ => some ⟨C, qs, hsz⟩
  | .struct _ _ _ _ _ _ _ _ _ => none

/-- ⭐ **The two are exhaustive** — `adtView` is total, so at least one family is
    available.  ⚠ *Corrected in review*: the type is a plain `∨`, so ⛔ it does
    **not** state mutual exclusivity; only exhaustiveness is claimed. -/
theorem structFieldsSized_or_adtClauseArgsSized {T : String}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hf : ForgettableT D Δ Γ ins (.adt T αs τs)) :
    (structFieldsSized hf).isSome = true ∨
      (adtClauseArgsSized hf).isSome = true := by
  unfold structFieldsSized adtClauseArgsSized
  cases hf.adtView with
  | adt => exact Or.inr rfl
  | struct => exact Or.inl rfl

/-! ## §2 — ⛔⛔ THE OBLIGATION THE MISSING CLAUSE NEEDS, AND IT IS A **DIFFERENT
FAMILY**

An unfold clause under a `Forgettable-Adt` target needs forgettability of the
**instantiated field types** `(D.lookup T).fieldTypes n αs τs`, indexed by `k`.
`Forgettable-Adt` supplies it for the **clause-selected type arguments** `τs[j]`,
indexed by `j` through `C.vars`.  ⛔ Different index set, different values,
⇒ **no size fact transfers**. -/

/-- ⛔⛔ **THE DESCENT OBLIGATION, STATED FIRST.**  What a
    `Forgettable-Adt`-target unfold clause must be handed for `forgetBack`'s
    measure to descend.

    ⚠⚠ **Corrected in review**: a size bound alone is **NOT** the obligation.
    `FLt` compares `ForgetState.comp₁` *first* and `hf.size` second, and the
    shipped calls discharge **both** — `forgetStructFront` and
    `forgetUnfoldFront` pair `ForgetState.comp₁_le` (a **node** bound) with
    `FLt.of_card_le_of_size_lt`.  A `q` whose nodes are unbounded can raise
    `comp₁`, and then a smaller size proves nothing.  ⇒ the node clause is
    carried here too.

    ⚠ `ChosenPhase.adtTargetFieldsT` produces this family with **neither**
    component — its codomain is a bare `ForgettableT` (`#check`ed below). -/
def AdtTargetFieldsSized (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Type :=
  ∀ {ins : Bool} {T : String} {αs : List (Option Lifetime)} {τs : List Value},
    D.WellFormed → D.Mem T → (∀ v ∈ τs, v.WellFormed D Δ) →
    ∀ (hf : ForgettableT D Δ Γ ins (.adt T αs τs)) (n : Nat)
      (τ : Value), τ ∈ (D.lookup T).fieldTypes n αs τs →
      { q : ForgettableT D Δ Γ ins τ //
        q.size < hf.size ∧ q.nodes.Subperm hf.nodes }

/-- ⭐ **The sized obligation entails the unsized producer.**
    ⚠ *Corrected in review*: ⛔ no converse is established here, and *"strictly
    stronger"* would be an estate claim rather than a type. -/
noncomputable def adtTargetFields_of_sized (H : AdtTargetFieldsSized D Δ Γ)
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (hD : D.WellFormed) (hmem : D.Mem T) (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hf : ForgettableT D Δ Γ ins (.adt T αs τs)) (n : Nat) :
    (τ : Value) → τ ∈ (D.lookup T).fieldTypes n αs τs →
      ForgettableT D Δ Γ ins τ :=
  fun τ hτ => (H hD hmem hargs hf n τ hτ).1

/-- ⭐⭐ …and it **discharges the descent** that `forgetBack`'s second measure
    component needs. -/
theorem adtTargetFields_of_sized_size_lt (H : AdtTargetFieldsSized D Δ Γ)
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (hD : D.WellFormed) (hmem : D.Mem T) (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hf : ForgettableT D Δ Γ ins (.adt T αs τs)) (n : Nat)
    (τ : Value) (hτ : τ ∈ (D.lookup T).fieldTypes n αs τs) :
    (adtTargetFields_of_sized H hD hmem hargs hf n τ hτ).size < hf.size
      ∧ (adtTargetFields_of_sized H hD hmem hargs hf n τ hτ).nodes.Subperm
          hf.nodes :=
  (H hD hmem hargs hf n τ hτ).2

end ForgetAdtDescent
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetAdtDescent.structFieldsSized
#print axioms BorrowCheck.BC.ForgetAdtDescent.adtClauseArgsSized
#print axioms
  BorrowCheck.BC.ForgetAdtDescent.structFieldsSized_or_adtClauseArgsSized
#print axioms BorrowCheck.BC.ForgetAdtDescent.adtTargetFields_of_sized
#print axioms BorrowCheck.BC.ForgetAdtDescent.adtTargetFields_of_sized_size_lt
-- ⚠ The existing producer's type, for comparison: its codomain is a bare
-- `ForgettableT`, with no size component.
#check @BorrowCheck.BC.ChosenPhase.adtTargetFieldsT
end Audit
