import BorrowCheck.BC.Proofs.Transitivity

/-! # ⭐⭐⭐ DOES `SharedSubtype.substDeclTrans` HAVE A `Subtype` ANALOGUE? — **YES, AND IT IS SHIPPED**

## ⭐ THE MANDATED SHAPE-SEARCH, REPORTED BEFORE ANYTHING WAS BUILT

Searching for the **calls** (`substDeclTrans`) rather than for descriptions found
**exactly three** definition sites in the estate:

| # | declaration | module |
|---|---|---|
| 1 | `SharedSubtype.substDeclTrans` | `Proofs/VarianceTransport.lean` |
| 2 | ⭐ **`Subtype.substDeclTrans`** | `Proofs/SubtypeTransport.lean` |
| 3 | `Forgettable.substDeclTrans` | `Proofs/SubtypeTransport.lean` |

⇒ ⭐⭐ **The analogue is not missing.  It exists, for `Subtype` AND for
`Forgettable`, and both are inside `BorrowCheck.BC`'s shipped cone.**

⛔ **No existing `#print axioms` covers any of the three** — searched before
measuring, so this module derives a verdict that did not already exist.

Following the **importers** (doctrine 40): `Proofs/Transitivity.lean` imports
`VarianceTransport` and states in its own header *why* —

> *"These live in their own module because their **ADT cases** need
> `SharedSubtype.substDeclTrans` from `BC.Proofs.VarianceTransport`, which in turn
> needs `WfVariance.substDeclShared` … Splitting them out is what breaks that
> cycle."*

⇒ ⭐ **The ADT transport is already load-bearing for the shipped development**, and
its module split exists precisely to keep it non-circular.

## ⭐⭐⭐ THE MINIMAL DIFFERENCE — what `SharedSubtype` has that `Subtype` lacks

⚠ The assignment asked for this sentence, and the shipped source states it
outright (`Proofs/Transitivity.lean` header):

> *"`Subtype-Adt-Struct` grows a term covariantly by unfolding a structure and
> `Subtype-Cons-Adt` grows it contravariantly by introducing a constructor, so
> **neither side of the comparison shrinks** — and §58.2 … exhibits a declaration
> for which `sizeOf a + sizeOf b` is **arithmetically false** at both rules.  **No
> measure on the `Prop` derivation can see the descent either**: `Subtype` admits
> no large elimination and proof irrelevance makes every admissible measure a
> function of `(D, Δ, Γ, inside, a, b)` alone.  So the proof runs on `SubtypeT`,
> the `Type`-valued mirror …"*

⇒ **Stated minimally: on the ADT-unfolding rules, `Subtype` has NO usable
measure — not on the values (arithmetically refuted) and not on the derivation
(`Prop`, no large elimination).  `SharedSubtype` never needs one there, because
its ADT case is closed by the manufactured transport rather than by a measure.**

⚠ ⭐ **And that is why `Bundle` is a viable shape**: `Bundle` is a `Prop` motive
eliminated by `Subtype.rec` — **`Prop → Prop` elimination, which is legal** — so
the `Bundle` assembly needs **no** measure on the `Prop` derivation and **no**
`SubtypeT` mirror.  ⛔ *Not established here*; recorded as the next question.

## ⭐⭐⭐ THE VERDICT — MEASURED, out of an **error-free** elaboration

| declaration | axioms | |
|---|---|---|
| `SharedSubtype.substDeclTrans` | `[propext, Classical.choice, Quot.sound]` | ✅ clean |
| ⭐ **`Subtype.substDeclTrans`** | `[propext, Classical.choice, Quot.sound]` | ✅ **CLEAN** |
| `Forgettable.substDeclTrans` | `[propext, Classical.choice, Quot.sound]` | ✅ clean |
| `SharedSubtype.trans` | `[propext, Classical.choice, Quot.sound]` | ✅ clean |
| ⛔ `Forgettable.of_subtype` | `[propext, **sorryAx**, Classical.choice, Quot.sound]` | ⛔ tainted |

⇒ ⭐⭐⭐ **THE ADT TRANSPORT IS NOT THE OBSTACLE.**  All three `substDeclTrans`
are `sorryAx`-free.  The *manufactured variance transport on the side the
recursion is not descending on* — the thing `SharedSubtype.trans` names as the
case that "cannot be closed by an induction hypothesis at all" — **already exists
for `Subtype`, is shipped, and is non-circular.**

## ⛔ THE SHARPENING — it is the HEADER, not the transport

⚠ ⛔ **This does NOT close `Bundle`'s `adt` case**, and the reason is precise:
`Subtype.substDeclTrans` takes `hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs'` as a
**parameter**.  The header's four subtyping transports must be *supplied* — and
the shipped supplier `SubstHdrT.ofPositional`, at its `Proofs/Transitivity.lean`
call site, builds them **out of `Subtype.trans`**, the circular one.

⇒ ⭐⭐ **The question reduces**, from
*"can a variance transport be manufactured?"* — ✅ **answered: yes, it is shipped
and clean** — to
> ⛔ **"can the HEADER be built without `Subtype.trans`?"**

⭐⭐ **And that is exactly where `Scratch/SizeIndexedHeader.lean` already landed**:
the four transports, size-indexed, go through for consumer 1 (`varTrans`) and need
a **fixpoint** (`SubstHdrTN.OutBounded`) for consumer 2 (`eqInst`).
⇒ ⭐⭐⭐ **ONE ROOT CAUSE, NOW REACHED FROM A FOURTH DIRECTION — and sharpened
from "the ADT case" to "the ADT case's HEADER SUPPLIER."**
-/

namespace BorrowCheck.BC
namespace SubstDeclTransAudit

/-! ## §1 — THE ANALOGUE, AS A TYPE

⭐ `#check`ed rather than described, and **in this lane's own cone**. -/

section Shapes
#check @BorrowCheck.BC.SharedSubtype.substDeclTrans
#check @BorrowCheck.BC.Subtype.substDeclTrans
#check @BorrowCheck.BC.Forgettable.substDeclTrans
end Shapes

end SubstDeclTransAudit
end BorrowCheck.BC

section Audit
-- ⚠ The verdict this module exists to record.  Read only out of an error-free
-- elaboration: an elaboration failure MANUFACTURES `sorryAx`.
#print axioms BorrowCheck.BC.SharedSubtype.substDeclTrans
#print axioms BorrowCheck.BC.Subtype.substDeclTrans
#print axioms BorrowCheck.BC.Forgettable.substDeclTrans
-- The two consumers whose status the ADT question turns on.
#print axioms BorrowCheck.BC.SharedSubtype.trans
#print axioms BorrowCheck.BC.Forgettable.of_subtype
end Audit
