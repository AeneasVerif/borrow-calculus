import BorrowCheck.BC.Proofs.Transitivity.Scratch.MissingArmMutLoanRight
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ChosenPhase

/-! # ⚠ THE REFUTATION ATTEMPT ON `MutLoanRightSourceForgettable` — **INCONCLUSIVE**

The assignment was to attack the residue from the refutation side: exhibit a
state satisfying every hypothesis of
`MissingArmMutLoanRight.MutLoanRightSourceForgettable` on which
`ForgettableT D Δ Γ true a` is **false**, aimed at the two degeneracies the only
known witness has — **zero fields** and **`α = none`**.

⚠⚠ **VERDICT: NEITHER REFUTED NOR BLOCKED — the attempt is INCONCLUSIVE on both
axes.**  ⛔ An earlier wording of this module said "not refutable" and "the fix
needs no side condition"; ⛔ **both were retracted in review as claiming more than
the Lean below shows.**  Per doctrine 5 in the negative direction, what matters is
saying exactly what stopped the attempt, and exactly how far the checked part
reaches.

## Axis 1 — `α ≠ none`: ⚠ no counterexample constructed, and ⛔ **NOT ruled out**

✅ **What is true**: the residue's **conclusion**, `ForgettableT D Δ Γ true a`, is
syntactically independent of `α` — `α` is bound inside
`GenChain.asMutLoanRight?`'s payload and appears in the view's content chain
(`GenChain D Δ (Γ.kill α) p a τ'`) and builder, ⛔ not in the conclusion.

⛔ **What does NOT follow**: that no `α`-keyed side condition could be needed.
`α` **does** occur in the residue's *antecedents* — both the view and the walk
inspect a chain whose gate element carries it — and a restriction on a variable
occurring only in the antecedent can still be load-bearing.  ⚠ **Nothing here
compares the `α = none` row with the `α ≠ none` row**, and no theorem below
mentions `α` at all.

⇒ ✅ What **is** settled about `α` is a different question, in
`MissingArmMutLoanRight` §8: it decides whether the `Subtype-MutableLoan-Same`
re-wrap is available **as a route**, and there it is machine-checked (by probe)
that the re-wrap type-checks only when `Γ.kill α` and `Γ` coincide.
⛔ **Route ≠ residue.**

## Axis 2 — a constructor **with fields**: ⚠ narrowed, ⛔ not blocked

This is the axis where the residue could conceivably fail, since
`Forgettable-Cons` needs **every field value** forgettable and
`Subtype-Cons-Adt` supplies only `υ_k ≤ τf_k`.

✅ **What is checked below**: `ConsAdtSourceFieldsForgettable`
(`MissingArmMutLoanRight` §7) has **two** parameters, and the **target-side** one
is not a residue — `ChosenPhase.adtTargetFieldsT` produces it from `hD`,
`D.Mem T`, argument well-formedness and the target's own `ForgettableT`, on the
`Forgettable-Adt` reading.  ⇒ **two parameters become one.**

⛔ **What does NOT follow**: that a field counterexample "would have to defeat
`hD`".  `consSourceForgettable_of_transport` still takes
`H : ConsAdtSourceFieldsForgettable` — the **backward transport itself** — as a
parameter.  `hD` never produces the *source*-field conclusion.  ⇒ the fields axis
is **narrowed, not blocked**: what a counterexample would have to defeat is the
transport, which is precisely what is open.

⚠ Two further limits on §1 below:
* it returns an **`Option`** and answers `none` on the `Forgettable-Struct`
  reading of the target, where the field types come from the **source's**
  arguments.  That branch carries its per-field family as a direct premise, so it
  should be easy — ⛔ but it is **named, not built**;
* `targetFieldsT_of_wellFormed` needs `hmem`, `hargs` and the target `ForgettableT`
  as well as `hD`.  ⛔ *"from `hD` alone"* would be wrong.

## ⛔⛔ THE OVER-GENERALISATION, RETRACTED

`MutLoanRightSourceForgettable` quantifies over an **arbitrary** source value
`a`.  Everything below concerns `a = .cons …` only.  ⛔ **No analysis here covers**
`.box`, `.tuple`, `.var`, `.adt`, `.lit`, `.mutLoan`, `.shrLoan`, `.mutBorrow`,
`.shrBorrow` or `.bot` — and their `ForgettableT` constructors have materially
different premises (`Forgettable-MutableBorrow` carries a *subtyping* premise and
a recursive forgettability premise, for instance).
⇒ ⛔ **"the missing case needs no side condition" is WITHDRAWN.**  The supportable
statement is: *two attempted witness variations produced no checked
counterexample, and the `cons` axis was narrowed by one parameter.*

## ⚠ Why an outright proof is unavailable here

`Subtype.forgettable_left` — the theorem that would close the residue — is
**`sorryAx`-dependent in live** (measured this round:
`[propext, sorryAx, Classical.choice, Quot.sound]`), i.e. it is downstream of the
very `sorry` under repair.  ⛔ Consuming it is circular and banned.  ⇒ the residue
remains **open**, and inhabiting it is laneFR2's assignment.
-/
namespace BorrowCheck.BC
namespace RefutationBlocked

/-! ## §1 — ⭐ THE FIELDS AXIS, NARROWED BY ONE PARAMETER

`ConsAdtSourceFieldsForgettable` (`MissingArmMutLoanRight` §7) has two
parameters.  The **target** one is dischargeable; the **source** one — the
backward transport — is not, and remains the residue.

⚠ `ChosenPhase.adtTargetFieldsT` returns an `Option` — it declines on the
`Forgettable-Struct` reading of the target, where the field types come from the
**source's** arguments instead.  `Forgettable-Struct` carries its per-field family
as a *direct premise*, so on that branch the parameter should be immediate —
⛔ but that branch is **named, not built**. -/

/-- ⭐ **The target-side parameter of §7, produced non-circularly.**

    ⚠ From `hD` **together with** `D.Mem T`, the argument well-formedness family,
    and the target's own `ForgettableT` — ⛔ *not* from `hD` alone.

    ⛔ Nothing circular: `TypeDecl.fieldTypes_forgettable` and
    `Forgettable.substDeclTrans` are both `sorryAx`-free (verified this round),
    and neither is downstream of `composeFuel`. -/
noncomputable def targetFieldsT_of_wellFormed {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ins : Bool} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} (hD : D.WellFormed) (hmem : D.Mem T)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hf : ForgettableT D Δ Γ ins (.adt T αs τs)) (n : Nat) :
    Option ((τ : Value) → τ ∈ (D.lookup T).fieldTypes n αs τs →
      ForgettableT D Δ Γ ins τ) :=
  ChosenPhase.adtTargetFieldsT hD hmem hargs hf n

/-- ⭐ **§7 with its target parameter discharged.**  One parameter left — the
    per-field backward transport `H` — and it is the *same* obligation as
    `MutLoanRightSourceForgettable`, one level down.

    ⚠⚠ **This does NOT block a field counterexample.**  `H` is still assumed, and
    `hD` never produces the source-side conclusion.  ⇒ what a counterexample
    would have to defeat is **the transport**, which is exactly what is open.
    ⚠ And the result is an `Option`: `none` on the `Forgettable-Struct` reading. -/
noncomputable def consSourceForgettable_of_transport
    (H : MissingArmMutLoanRight.ConsAdtSourceFieldsForgettable)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {T : String}
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value}
    (hD : D.WellFormed) (hmem : D.Mem T)
    (hargs : ∀ v ∈ τs', v.WellFormed D Δ)
    (hftgt : ForgettableT D Δ Γ ins (.adt T αs' τs'))
    (hfields : (D.lookup T).fieldTypes n αs' τs' = τf)
    (hlenα : (D.lookup T).lifetimes.length = αs.length)
    (hlenτ : (D.lookup T).typeVars.length = τs.length)
    (hn : n < (D.lookup T).constructors.length)
    (hlenc : υs.length = ((D.lookup T).ctor n).fields.length)
    (hlen : υs.length = τf.length)
    (hwυ : ∀ k (hk : k < υs.length), (υs[k]).WellFormed D Δ)
    (hsub : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k]) :
    Option (ForgettableT D Δ Γ ins (.cons T n αs τs υs)) :=
  match targetFieldsT_of_wellFormed hD hmem hargs hftgt n with
  | none => none
  | some q =>
      some (MissingArmMutLoanRight.consSourceForgettable_of_fields H hD
        hlenα hlenτ hn hlenc hlen hwυ hsub
        (fun k hk => q τf[k] (by rw [hfields] at q ⊢; exact List.getElem_mem hk)))

end RefutationBlocked
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.RefutationBlocked.targetFieldsT_of_wellFormed
#print axioms BorrowCheck.BC.RefutationBlocked.consSourceForgettable_of_transport
end Audit
