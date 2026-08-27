import BorrowCheck.BC.Proofs.Transitivity.Scratch.AdtStructStep

/-! # ⭐⭐⭐ THE 28th CASE — **NEEDS-A-LEMMA, AND THE LEMMA IS IN HAND**

> ⭐⭐⭐ **NO UNEXAMINED CASE REMAINS.  (a) is a finite transcription.**

## ⭐ THE REFERENT, RESOLVED FIRST — and the step caught itself

⚠ The first `awk` for `| adtStruct :` returned **`SharedSubtype`'s** constructor,
not `Subtype`'s — there are **two**, at `Subtyping.lean:211` and `:403`.
⭐ **The resolve-the-referent step caught its own sixth instance**, which is the
first time this session the check fired *before* a claim rather than after.

**`Subtype.adtStruct` (`:403`), opened:**
`v₀ = .adt T αs τs` · `v₁ = .cons T 0 αs' τs' υs` ·
`hone : (D.lookup T).constructors.length = 1` ·
`hhdr : Subtype … (.adt T αs τs) (.adt T αs' τs')` ·
`hτf : (D.lookup T).fieldTypes 0 αs τs = τf` — ⭐ **at the SOURCE's own arguments**
(the source comments this) · `hlenυ : τf.length = υs.length` ·
`hfields : ∀ k, Subtype … τf[k] υs[k]`.
⇒ `motive_1` here is `Bundle D Δ Γ (.adt T αs τs) (.cons T 0 αs' τs' υs)`, with
IHs at the header premise and at each field premise.

## ⭐⭐ THE EXISTING VERDICT — `SharedSubtype.trans`'s own `case adtStruct`

⛔ **Not re-derived; read.**  Both halves are mechanical, and ⭐ **neither uses
`substDeclTrans`**:

* **`.1` half** (compose left) — `refl` · `cons` (re-apply `adtStruct` from
  `ihadt.1` and `ihυ k .1`) · ⭐ **`consAdt` COLLAPSES to `ihadt.1` alone** —
  `Adt-Struct ∘ Cons-Adt` needs no transport at all · `bot` and the two
  dead-rights by `Compat.trans` · `mutLoanRight`/`shrLoanRight` by the inner fuel
  induction · everything else `nomatch`.
* **`.2` half** (compose right) — `refl` · ⭐⭐ **`adt`**, which is
  `Adt ∘ Adt-Struct` **from the other side**, closed by
  **`TypeDecl.fieldTypes_sharedSubtype`** · `consAdt` (re-apply `Subtype-Cons`) ·
  `mutLoanDeadLeft`/`shrLoanLeft` by the inner induction · rest `nomatch`.

⇒ ⭐⭐⭐ **`Adt ∘ Adt-Struct` arises TWICE, with TWO DIFFERENT INSTRUMENTS**:

| where | instrument | status |
|---|---|---|
| `case adt`'s `.1` (derivation `adt`, partner `adtStruct`) | `substDeclTrans` + header from IHs | ✅ **closed** (`AdtStructStep.fieldStep_ofComp`) |
| `case adtStruct`'s `.2` (derivation `adtStruct`, partner `adt`) | ⭐ **`TypeDecl.fieldTypes_*subtype`** — a **declaration-level** fact | ✅ **exists, clean** (§1) |

⚠ **They are not the same obligation**, and treating the second as covered by the
first would have been a seventh mis-placement.

## ⭐⭐⭐ THE VERDICT

**Standalone `adtStruct`: NEEDS-A-LEMMA — and the lemma is
`TypeDecl.fieldTypes_subtype`, which is shipped and `sorryAx`-free.**
⛔ **HARD: none.**  ⇒ **every one of the 28 cases now has its instrument named and
in hand.**

## ⚠ WHAT IS **NOT** SHOWN — the substitution refused a fifth time

⛔ **The case is not written.**  What is established is that its two halves have
**existing, clean instruments** and a **complete model** in
`SharedSubtype.trans`'s own `case adtStruct`.  ⛔ The transcription — including
the two inner fuel inductions and the `List.map` index bookkeeping — is unwritten.
⚠ *"Instrument in hand" is a classification, ⛔ not a proof.*
-/

namespace BorrowCheck.BC
namespace AdtStructCase

/-! ## §1 — THE INSTRUMENT, IN THIS LANE'S OWN CONE

⭐ `#check`ed and axiom-audited here, ⛔ not cited from another module. -/

section Instrument
#check @BorrowCheck.BC.TypeDecl.fieldTypes_subtype
#check @BorrowCheck.BC.TypeDecl.fieldTypes_wellFormed
end Instrument

end AdtStructCase
end BorrowCheck.BC

section Audit
-- ⚠ Read out of an error-free elaboration only.
#print axioms BorrowCheck.BC.TypeDecl.fieldTypes_subtype
#print axioms BorrowCheck.BC.TypeDecl.fieldTypes_wellFormed
end Audit
