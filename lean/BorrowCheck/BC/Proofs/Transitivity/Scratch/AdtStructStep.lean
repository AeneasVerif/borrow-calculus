import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetCompCases

/-! # ⭐⭐⭐ THE HARD CASE'S INSTRUMENT **CLOSES UNDER THE STRUCTURAL RECURSION**

## ⛔ FIRST, A PLACEMENT CORRECTION TO ADDENDUM 50

Addendum 50's family-A table listed **`adtStruct`** as a standalone HARD row.
⛔ **Mis-placed.**  Re-reading the source quotation with its subject attached:

> *"The **`Adt ∘ Adt-Struct`** case is the one that cannot be closed by an
> induction hypothesis at all …"*

⇒ ⭐ **`Adt ∘ Adt-Struct` is a COMPOSITION**: the **derivation** is
`Subtype-Adt` and the **partner** is `Subtype-Adt-Struct`.  It is therefore a
*partner sub-case inside the `adt` case*, ⛔ **not** the standalone `adtStruct`
case of `motive_1`.  In `SharedSubtype.trans` it is literally the
`| adtStruct … =>` branch **inside** `case adt`.
⇒ ⚠ **Addendum 50's rows 7 and 8 should be merged**: the hard part lives inside
row 7 (`adt`), and the standalone `adtStruct` row is a different, unexamined case.
⭐ **Fifth structural mis-placement of the session** — and again it came from
reading a phrase rather than resolving what it ranges over.

## ⭐⭐⭐ THE TEST, AND ITS RESULT

⭐ **The decisive observation, from opening the proof rather than the signature:**
**`Subtype.substDeclTrans` is itself proved by `Subtype.rec`** — its
`motive_1 := fun Γ' v w _ => …` is visible at `Proofs/SubtypeTransport.lean` —
i.e. ⭐⭐ **the "manufactured variance transport on the side the recursion is not
descending on" is ALREADY a structural recursion for `Subtype`, and it is
`sorryAx`-free** (measured, Addendum 44).

⇒ **What the hard case needs is not a new induction.  It needs that transport's
one parameter, `hdr : SubstHdrT` — and `HdrFromIH.hdrOfComp` supplies it from the
induction hypotheses.**

§1 below is the composition step itself: the exact line
`SharedSubtype.trans` uses in its `Adt ∘ Adt-Struct` branch, transcribed to
`Subtype`.  ✅ **It compiles.**

⇒ ⭐⭐⭐ **THE INSTRUMENT CLOSES.**  ⚠ Scope, exactly: what closes is the
**per-field transport** — the step the source calls unclosable by an induction
hypothesis, because it needs the manufactured transport rather than an IH.  ⛔ It
is **not** the whole `adt` case (see §3).

## ⚠ AND THE QUOTATION'S SCOPE, KEPT EXACT FOR THE THIRD TIME

*"Cannot be closed by an induction hypothesis at all"* is ⭐ **true and remains
true**: the step is **not** closed by an IH here either.  It is closed by
`substDeclTrans`, ⛔ **a manufactured transport** — exactly as the source says.
⇒ ⭐ **The source was never claiming the case is impossible; it was naming which
instrument the case needs.**  ⚠ This lane read it as an obstruction for four
rounds; ⛔ it is a **signpost**.
-/

namespace BorrowCheck.BC
namespace AdtStructStep

open TransPortInfra HdrFromIH AdtHeaderFromIH

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — ⭐⭐⭐ THE PER-FIELD TRANSPORT, FOR `Subtype` -/

/-- ⭐⭐⭐ **The `Adt ∘ Adt-Struct` field step.**  Given the header and a partner
    field derivation whose *source* is the field type at the **primed**
    arguments, produce the derivation whose source is the field type at the
    **unprimed** ones — i.e. move the field premise across the header.

    ⭐ This is `SharedSubtype.trans`'s `(… .substDeclTrans hD hdr hd hΓ hf).2.2.1
    Variance.le_refl` line, transcribed; on `Subtype` the projection is
    `.1.2.2.1`, because `Subtype.substDeclTrans`'s result is a **pair** whose
    first component is the four-conjunct package. -/
theorem fieldStep (hD : D.WellFormed) {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {v₀ w₀ : Value} (hd : Subtype D Δ Γ₀ v₀ w₀)
    (hΓ : Ctx.Le Γ Γ₀) {p : Variance} {f : Value}
    (hf : WfDeclTy D false p T_d f) (hcov : Variance.covariant ≤ p)
    (heq : v₀ = f.substDecl T_d αs' τs') :
    Subtype D Δ Γ₀ (f.substDecl T_d αs τs) w₀ :=
  (Subtype.substDeclTrans hD hdr hd hΓ hf).1.2.2.1 hcov heq

/-- ⭐ The mirror on the other side — the partner's *target* moved across the
    header.  Present so the pairing is visible, not because §3 needs it. -/
theorem targetStep (hD : D.WellFormed) {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {v₀ w₀ : Value} (hd : Subtype D Δ Γ₀ v₀ w₀)
    (hΓ : Ctx.Le Γ Γ₀) {p : Variance} {f : Value}
    (hf : WfDeclTy D false p T_d f) (hcov : Variance.covariant ≤ p)
    (heq : w₀ = f.substDecl T_d αs τs) :
    Subtype D Δ Γ₀ v₀ (f.substDecl T_d αs' τs') :=
  (Subtype.substDeclTrans hD hdr hd hΓ hf).1.1 hcov heq

/-! ## §2 — ⭐⭐ THE STEP, FED ENTIRELY FROM THE INDUCTION HYPOTHESES

⭐ `hdrOfComp` builds the header from `motive_1`; `fieldStep` consumes the header.
Composing them gives the hard case's instrument **with no header parameter left
over** — the two halves of this session's construction meeting. -/

/-- ⭐⭐⭐ **The field step with its header supplied from the IHs.**
    ⛔ No `Subtype.trans`, no `Forgettable.of_subtype`, no assumed header. -/
theorem fieldStep_ofComp (hD : D.WellFormed) {T_d : TypeDecl}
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
      ForgetComp D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    {Γ₀ : LftCtx} {v₀ w₀ : Value} (hd : Subtype D Δ Γ₀ v₀ w₀)
    (hΓ : Ctx.Le Γ Γ₀) {p : Variance} {f : Value}
    (hf : WfDeclTy D false p T_d f) (hcov : Variance.covariant ≤ p)
    (heq : v₀ = f.substDecl T_d αs' τs') :
    Subtype D Δ Γ₀ (f.substDecl T_d αs τs) w₀ :=
  fieldStep hD (hdrOfComp hD hndl hndt hwf hlenα hα hlenτ hτ comp fcomp)
    hd hΓ hf hcov heq

/-! ## §3 — ⛔ WHAT IS **NOT** SHOWN

⛔ **This is not the whole `adt` case.**  Assembling it additionally needs:
1. the **header comparison** — the partner's `adt ≤ adt` premise composed with the
   derivation's, which `SharedSubtype.trans` takes from its **inner fuel
   induction** (`ihn hΓ (sizeOf_adt_lt_cons hsz) hadt'`).  ⚠ `sizeOf_adt_lt_cons`
   is already public in `TransPortInfra`; ⛔ the inner induction is unwritten;
2. the **index bookkeeping** — `TypeDecl.fieldTypes` is a `List.map`, so the field
   indices move through `List.getElem_map` / `List.length_map` at every step, as
   Shared's `simpa only [TypeDecl.fieldTypes, List.length_map]` lines show;
3. ⛔ the **standalone `adtStruct` case** of `motive_1`, which the placement
   correction above separates out and which is **unexamined**.

⇒ ⭐ **The instrument closes; the case is not written.**  ⛔ Reporting the first
as the second would be exactly the substitution this lane has refused three times.
-/

end AdtStructStep
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.AdtStructStep.fieldStep
#print axioms BorrowCheck.BC.AdtStructStep.targetStep
#print axioms BorrowCheck.BC.AdtStructStep.fieldStep_ofComp
end Audit
