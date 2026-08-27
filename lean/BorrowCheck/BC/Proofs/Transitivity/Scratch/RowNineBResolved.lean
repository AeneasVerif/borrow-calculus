import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetAdtDescent
import BorrowCheck.BC.Proofs.Transitivity.Scratch.SizeIndexedHeader

/-! # ⭐⭐ THE TWO-LANE TENSION, RESOLVED — ⛔ **there is none: row 9b was already retracted**

## ⛔⛔ FIRST, A STALE GATING ITEM

The tension was posed as: laneFR2 says *"the recursion is legitimate (fields are
strict subterms) ⇒ a **coverage** residue, ⛔ not a well-foundedness one"*, versus
this lane's *"row 9b: `Forgettable-Struct`'s field TYPES are not guaranteed
smaller ⇒ a real termination obstacle"*.

⛔ **This lane RETRACTED row 9b before the tension was posed** (Addendum 40).
⇒ ⭐ **There is no contradiction, and (a) is NOT gated on row 9b.**  ⚠ Any
gating list carrying it is one round stale.

## ⭐ THE RESOLUTION, AND IT IS THE FIRST CANDIDATE READING

**They are about different quantities, and neither is the one the recursion
ranks.**

| claim | quantity | in `forgetBackFuel`'s measure? |
|---|---|---|
| laneFR2: field **values** are strict subterms | value structure | ⛔ no |
| retracted: field **TYPES** not smaller than the ADT | value **size** | ⛔ no |
| what actually pays | `ForgetState.comp₁` (a **node** count) and `hf.size` (the **carried derivation's** size) | ✅ **yes — these two, in that order** |

⭐ This is the project's own standing result — the measure must rank the
**derivations**, values alone do not suffice — read off the shipped measure
rather than argued.  §1 states it as a type: the descent is discharged from a
node bound and a **derivation**-size bound, ⛔ with **no** value-size hypothesis
anywhere in the statement.

⇒ ✅ **laneFR2 is right**: at the `Forgettable-Struct` target this is a coverage
question, ⛔ **not** a well-foundedness one.  `forgetStructFront` is shipped and
its recursive call is paid by `ForgettableT.AdtView`'s `.struct` payload
(`hsz` and `hnd`).

## ⛔⛔ AND THE "CANNOT" QUESTION HAS AN ANSWER ALREADY IN LIVE

The complementary question assigned to this lane was: *is there a reason the
`Subtype.trans` uses **cannot** be discharged from a recursion parameter at a
strictly smaller measure?*

⭐⭐ **Yes — and the estate already isolated it.**  `Scratch/SizeIndexedHeader.lean`
tests exactly that conjecture in its size-indexed form and reports **two
consumers with opposite verdicts**:

* ✅ **Consumer 1, `SubstHdrT.varTrans`** — the input *is* the derivation the
  recursor is at, so a bound travels with it; `varTransN` goes through with **no
  extra hypothesis**.  ⇒ the conjecture is **right here**.
* ⛔⛔ **Consumer 2, `SubstHdrT.eqInst`** — the input is `hdr.transport`, built
  from `hdr.tyV`, which is **`hdr.post … (.refl rfl)` — the header's OWN
  OUTPUT**.  `eqInstVarN` therefore needs `hout`, *"one hypothesis that the
  structure does not supply and that no producer can supply"*: a bound on
  `postN`/`preRevN`'s **output**.
  ⇒ ⭐⭐⭐ **the index would have to be a FIXPOINT** — `n` must bound both the
  derivations fed in from outside **and** the header's own composites.  That is
  `SizeIndexedHeader.SubstHdrTN.OutBounded`, and `eqInstVarN_of_outBounded` shows
  the `var`/`var` leaf is exactly its consumer.

⚠⚠ **And that consumer is on the `mutBorrow` path** — the module records `eqInst`
as reached from `Subtype.substDeclTrans`'s `Subtype-Refl` case, which
*"`Forgettable.substDeclTrans`'s `fmutBorrow` genuinely uses"*.

⇒ ⛔ **A recursion parameter keyed on the INPUT derivation cannot discharge
consumer 2**, because at that site the input is the parameter's own output.
⭐ This is a **structural** obstruction, so it is measure-agnostic: it applies to
any index keyed on the input, including a `ComposeRec`-style one.

## ⚠ THE HEDGES, AND THEY ARE LOAD-BEARING

⚠ `SizeIndexedHeader` indexes on **`SubtypeT.size`**, ⛔ not on `ComposeRec`'s
`(comp₁, decl, mass)`.  ⇒ *"therefore a `ComposeRec`-keyed parameter also
fails"* is a **transfer**, and the transferable part is only the **structural**
fact (input = own output ⇒ fixpoint), ⛔ **not** a machine-checked statement about
`ComposeRec`.  ⚠ Marked as a **read**.
⛔ **This lane did not re-run laneFR2's construction question** and does not
claim consumer 1's verdict extends to the `adt` case's four closures.
⚠ Those closures (`SubtypeTransport.SubstHdrT.ofPositional`'s
`hpost`/`hpostRev`/`hpre`/`hpreRev`) quantify `Γ'` and `w` **universally**; ⭐ per
consumer 1 that is *not by itself* fatal, since a bound can travel with a
sub-derivation.  ⛔ **Undetermined here.**

## ⛔ NON-VACUITY — the hazard this lane must carry

Instantiating the residue at a concrete chain needs a `FrozenGC`, which
**carries a `ComposeRec`** — the circular supplier.  ⇒ ⛔ **no per-shape verdict
in `ResidueByShape` may be reported as non-vacuous on that ground.**  ⚠ Rows 1–3
are unaffected: they are **unconditional inhabitants**, proved with their
hypotheses unused, so they need no antecedent to be satisfiable.
⭐ Adopted alongside *"the Lean statement first, the sentence second"*:
**when you name a residue, name its SUPPLIER in the same breath.**
-/

namespace BorrowCheck.BC
namespace RowNineBResolved

/-! ## §1 — THE RESOLUTION, AS A TYPE

⛔ No value-size hypothesis occurs anywhere below.  The descent is bought by a
**node** bound and a **derivation-size** bound, which are the measure's first two
components in order. -/

/-- ⭐⭐ **The descent `forgetStructFront`'s recursive call must exhibit**,
    discharged from exactly the two facts `ForgettableT.AdtView`'s `.struct`
    payload supplies.

    ⇒ the retracted row-9b claim (about the **size of field types**) and
    laneFR2's claim (about field **values** as subterms) are both about
    quantities that do **not** appear here. -/
theorem structFront_descent {k k' s s' d d' m m' : Nat}
    (hcard : k ≤ k') (hsize : s < s') :
    FLt (k, s, d, m) (k', s', d', m') :=
  FLt.of_card_le_of_size_lt hcard hsize

/-! ⚠ A second theorem *"`structFieldsSized` supplies the size half"* was drafted
and **removed**: it was a projection of the payload's third component with the
`= some v` hypothesis **unread**, i.e. exactly the inert-premise shape this
tree's own ratchet exists to catch — and `_hv` would have been silencing, not
fixing.  ⭐ `ForgetAdtDescent.structFieldsSized`'s **return type** already states
the size fact; nothing further is needed. -/

end RowNineBResolved
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.RowNineBResolved.structFront_descent
-- ⚠ Verified to resolve **in this lane's own cone**, not merely to exist:
-- the fixpoint condition and its consumer.
#check @BorrowCheck.BC.SizeIndexedHeader.SubstHdrTN.OutBounded
#check @BorrowCheck.BC.SizeIndexedHeader.SubstHdrTN.eqInstVarN_of_outBounded
end Audit
