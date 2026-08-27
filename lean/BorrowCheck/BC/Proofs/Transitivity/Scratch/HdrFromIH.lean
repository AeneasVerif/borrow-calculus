import BorrowCheck.BC.Proofs.Transitivity.Scratch.AdtHeaderFromIH

/-! # ⭐⭐⭐ THE HEADER, BUILT FROM THE INDUCTION HYPOTHESES — **no `Subtype.trans`**

Addendum 46 named the one missing object: **`SubtypeV.Comp`**, the `motive_2` of a
`Subtype.rec` assembly, whose four projections are precisely the four closures
`SubstHdrT.ofPositional` consumes.  This module **builds it and uses it.**

## ⭐⭐ WHAT IS ESTABLISHED HERE

`hdrOfComp` (§2) produces a **`SubstHdrT`** — the header
`Subtype.substDeclTrans` takes as a parameter — from
* a family of **`SubtypeVComp`** at the type-argument premises (`motive_2`), and
* a family of **`ForgetComp`** at the same premises (`motive_3`),

and ⛔ **nothing else**.  ⭐⭐⭐ **It does not consume `Subtype.trans`,
`Forgettable.of_subtype`, `Forgettable.ofSubtypeT`, `ComposeRec.ofFuel` or
`Subtype.forgettable_left`** — the axiom audit below is the check, and it is read
out of an **error-free** elaboration.

⇒ **The `adt` case's header is suppliable from the induction hypotheses, exactly
as `SharedSubtype.trans` supplies its own** — *"header premises are supplied here
from the `M`/`N` induction hypotheses at this rule's own type-argument premises."*

⭐ **The six closures line up conjunct-for-conjunct**, and the correspondence was
checked against `SharedSubtype.trans`'s own projection order
(`.2.1` → post, `.2.2.2` → postRev, `.1` → pre, `.2.2.1` → preRev):

| `ofPositional` closure | supplied by |
|---|---|
| `hpost` | `SubtypeVComp`'s 2nd conjunct |
| `hpostRev` | `SubtypeVComp`'s 4th |
| `hpre` | `SubtypeVComp`'s 1st |
| `hpreRev` | `SubtypeVComp`'s 3rd |
| `hforget` | `ForgetComp`'s 1st ⭐ (`motive_3`) |
| `hforgetRev` | `ForgetComp`'s 2nd ⭐ (`motive_3`) |

⭐ **`SubstHdrT` needs SIX closures**, and all six come from the **type-argument
premise**: four from `SubtypeVComp` and two from `ForgetComp`, both carried by
`motive_2`.  ⚠ An earlier wording split them across `motive_2`/`motive_3`; ⛔ that
was wrong (Addendum 49).

## ⭐⭐⭐ THE CRUX — **`eqInst`'s fixpoint does NOT arise.  `OutBounded` was an
artefact of the size index.**

I have flagged three rounds running that *"'does not need the index' is not 'does
not need the fixpoint'."*  ⭐ **Writing the header settles it**, and the answer is
visible without writing the ADT case at all:

* `SizeIndexedHeader`'s obstruction is `hout` — *"a **bound** on `postN`/`preRevN`'s
  **output**"*.  ⛔ **A bound is a statement about a SIZE.**
* The shipped `SubstHdrT` carries **no index**, so `eqInst` has **no bound to
  need**.  ⇒ ⛔ **there is no `hout` to supply and no fixpoint to reach.**
* ✅ **And the decisive evidence is already measured**: `SubstHdrT.eqInst` is
  consumed by **`Subtype.substDeclTrans`**, which is **shipped and `sorryAx`-free**
  (Addendum 44).  ⛔ A surviving fixpoint obligation would have to appear
  *somewhere*, and it does not appear there.

⇒ ⭐⭐ **`OutBounded` is an obligation of the size-indexed EXPERIMENT, not of the
header.**  ✅ **Retired by construction**, as the assignment asked.
⚠ **The honest scope**: this says the fixpoint does not arise **for the unindexed
`SubstHdrT`**.  ⛔ It says nothing about the size-indexed variant, which remains
obstructed — and ⛔ nothing about whether a *different* obligation appears when
the ADT case is written.

## ⛔ WHAT IS STILL NOT DONE

⛔ **The ADT `bundle_*` cases are not written.**  §2 supplies the header they
need; ⛔ assembling the case additionally requires the inner fuel induction for
the header comparison (`sizeOf_adt_lt_cons`, already public in `TransPortInfra`)
and the per-field `Subtype.substDeclTrans` application.  ⚠ Named, not built.
-/

namespace BorrowCheck.BC
namespace HdrFromIH

open TransPortInfra AdtHeaderFromIH

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — `motive_2`'s SECOND COMPONENT: backward forgettability at a type
argument

⛔⛔ **CORRECTED (Addendum 49).**  An earlier wording called this *"`motive_3`'s
carrier"*.  ⛔ It is not: `ForgetComp` is indexed by a **variance and two values**,
which is **`motive_2`'s** index shape — `motive_3` is over a **single** value and
a `Forgettable` derivation.  ⭐ `ForgetComp` is a **second component of
`motive_2`**, and its cases are `SubtypeV`'s **three** constructors
(`ForgetCompCases`). -/

/-- The **backward-forgettability** half at a type-argument premise: the two
    variance-guarded transports `SubstHdrT.ofPositional` consumes. -/
def ForgetComp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {ins : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' ins b → Forgettable D Δ Γ' ins a) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {ins : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' ins a → Forgettable D Δ Γ' ins b)

/-! ## §2 — ⭐⭐⭐ THE HEADER, FROM THE INDUCTION HYPOTHESES -/

/-- ⭐⭐⭐ **`SubstHdrT` built from `motive_2` and `motive_3` alone.**

    ⛔ No `Subtype.trans`.  ⛔ No `Forgettable.of_subtype`.  The six closures are
    the six projections of the two families.

    ⚠ This is the `Subtype` transcription of `SharedSubtype.trans`'s own header
    assembly, which supplies `SubstHdr.ofPositional`'s four closures from
    `ih j hj : SharedSubtypeV.Comp`. -/
theorem hdrOfComp (hD : D.WellFormed) {T_d : TypeDecl}
    (hndl : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (comp : ∀ j (hj : j < τs.length),
      SubtypeVComp D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (fcomp : ∀ j (hj : j < τs.length),
      ForgetComp D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    SubstHdrT D Δ Γ T_d αs αs' τs τs' :=
  SubstHdrT.ofPositional hD hndl hndt hwf hlenα hα hlenτ hτ
    (fun j hj hp _ _ hΓ' h => (comp j hj).2.1 hp hΓ' h)
    (fun j hj hp _ _ hΓ' h => (comp j hj).2.2.2 hp hΓ' h)
    (fun j hj hp _ _ hΓ' h => (comp j hj).1 hp hΓ' h)
    (fun j hj hp _ _ hΓ' h => (comp j hj).2.2.1 hp hΓ' h)
    (fun j hj hp _ _ hΓ' h => (fcomp j hj).1 hp hΓ' h)
    (fun j hj hp _ _ hΓ' h => (fcomp j hj).2 hp hΓ' h)

end HdrFromIH
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.HdrFromIH.hdrOfComp
-- ⭐ The crux's evidence, re-stated in this lane's own cone.
#print axioms BorrowCheck.BC.Subtype.substDeclTrans
end Audit
