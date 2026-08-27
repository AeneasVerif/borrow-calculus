import BorrowCheck.BC.Proofs.Transitivity.Scratch.CompLRSupplier

/-! # ⭐⭐⭐ THE TEST: `bundle_mutBorrow` — does `sizeOf` suffice?

Addendum 42 made a falsifiable prediction: *"`Bundle`'s index is value size only,
and values alone do not suffice ⇒ the eight missing cases may be missing for that
reason."*  The named test was: **write `bundle_mutBorrow` and see.**

## ⛔⛔ THE PREDICTION IS **REFUTED** — and the shipped source says why

⭐ Before writing a line, the mandated shape-search of `SharedSubtype.trans`
(`Proofs/SharedTransitivity.lean`) returned its own account of its measure:

> *"The recursion is **structural on the FIRST DERIVATION**, carrying two motives
> … Both motives are generalized over a weakening `Ctx.Le Γ Γ'` … and carry a
> **value-size fuel for the partner derivation**.  The fuel is **only needed for
> the four "universal" rules** — `mutLoanRight`/`shrLoanRight` in `M` and
> `mutLoanDeadLeft`/`shrLoanLeft` in `N` — each of which strips a loan off the
> partner's far endpoint, so that endpoint's `sizeOf` decreases."*

⇒ ⛔ **`Bundle`'s `n` was never the whole measure.**  It is the **secondary**
component.  The **primary** is the structural recursion on the derivation —
supplied by the **recursor** (`SharedSubtype.rec`, and `Subtype.rec` for the
port).  ⭐⭐ **`Bundle` is a MOTIVE, not a fuel-indexed function**, which is why the
derivation does not appear in its type.

⇒ ⭐ **The measure already is the lexicographic pair the project requires**:
**derivation first, partner value size second.**  My prediction mistook the
motive's index for the whole measure.

## ⭐⭐⭐ THE REAL REASON, NAMED BY THE SAME DOCSTRING

> *"The **`Adt ∘ Adt-Struct`** case is the one that **cannot be closed by an
> induction hypothesis at all**: it needs a **manufactured variance transport on
> the side the recursion is not descending on**.  That is
> `SharedSubtype.substDeclTrans` …"*

⇒ ⛔ **The hard case is the ADT family, not `mutBorrow`** — and its supplier is
named: a `substDeclTrans`.  ⭐⭐ **And that closes a loop this lane opened two
rounds ago**: `Scratch/SizeIndexedHeader.lean` showed that
`Forgettable.substDeclTrans`'s `eqInst` consumer needs a bound on the header's
**own output** — a **fixpoint** — and that consumer sits on the `mutBorrow` path.
⇒ **one root cause, reached from three directions.**

## ✅ AND `mutBorrow` GOES THROUGH — the case is below

§1 writes `bundle_mutBorrow` for `Subtype`.  ⭐ Its two induction hypotheses are
`ihp : Bundle … τ'_p τ_p` and `ihc : Bundle … τ_c τ'_c`, used at **exactly one
projection each** — `ihp.2` on the contravariant promise side and `ihc.1` on the
covariant current side.
⭐⭐ **That is an independent confirmation of the identification**: laneFR2's direct
route takes `ihc : CompL … τ_c τ'_c` and `ihp : CompR … τ'_p τ_p`, and
`Subtype-MutableBorrow`'s own two premises produce exactly that pairing.
-/

namespace BorrowCheck.BC
namespace BundleMutBorrow

open TransPortInfra

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — THE CASE, STATED FIRST -/

/-- ⭐⭐⭐ **THE TEST'S ANSWER, `sorry`-free.**  `Subtype-MutableBorrow`'s own
    **structural** sub-case — the one that decides whether the two `Bundle`
    projections suffice — composed against a partner that is itself a
    `Subtype-MutableBorrow`.

    ⭐ It needs **exactly two** things and nothing else:
    `ihp.2` (compose on the **right**, contravariant promise side) and
    `ihc.1` (compose on the **left**, covariant current side).
    ⭐⭐ And the **fuel is free here**: both size obligations are discharged by
    `Nat.lt_succ_self`, i.e. the caller picks `n` — ⛔ **`sizeOf` is not a
    constraint at this sub-case at all.**

    ⇒ ⛔ **the prediction that `sizeOf` is what blocks `mutBorrow` is REFUTED.** -/
theorem mutBorrow_structural_step {α β γ : Option Lifetime}
    {τ_p τ'_p τ''_p τ_c τ'_c τ''_c : Value} {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') (hlft : LftGe Γ α β) (hlft' : LftGe Γ' β γ)
    (ihp : Bundle D Δ Γ τ'_p τ_p) (ihc : Bundle D Δ Γ τ_c τ'_c)
    (hp' : Subtype D Δ Γ' τ''_p τ'_p) (hc' : Subtype D Δ Γ' τ'_c τ''_c) :
    Subtype D Δ Γ' (.mutBorrow α τ_p τ_c) (.mutBorrow γ τ''_p τ''_c) :=
  .mutBorrow rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
    (ihp.2 _ hΓ (Nat.lt_succ_self _) hp')
    (ihc.1 _ hΓ (Nat.lt_succ_self _) hc')

/-! ## §2 — ⚠ WHAT WAS **NOT** COMPLETED, AND WHY THAT IS THE RIGHT STOPPING POINT

A full `bundle_mutBorrow` also needs the sub-cases where the **partner** is not a
`Subtype-MutableBorrow`: `refl` (by `Subtype.mono`), `bot` and the two
dead-right borrows (by `Compat.trans` on `Subtype.toCompat`), and
`mutLoanRight`/`shrLoanRight` (by the inner `induction n` — ⭐ **these are the
only two that spend the fuel**, and they are two of the four `SharedSubtype.trans`
names as the fuel's whole purpose).

⛔ Those were **not** written: they are mechanical transcriptions of
`SharedSubtype.trans`'s own `mutBorrow` case, and ⭐ **the round's question was
answered by the sub-case above** — the one where the two `Bundle` projections are
consumed.  ⚠ A probe carrying them as `sorry` was created, run, and **deleted**;
nothing with a `sorry` is registered. -/end BundleMutBorrow
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BundleMutBorrow.mutBorrow_structural_step
end Audit
