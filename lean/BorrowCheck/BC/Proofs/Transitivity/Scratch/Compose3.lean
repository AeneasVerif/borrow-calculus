import BorrowCheck.BC.Proofs.Transitivity.Scratch.RankErasure

/-! # ⭐ THE TERNARY COMPOSITION PRIMITIVE — K1's constructive residue

laneFR2's **K1**: *"`F`'s `mutBorrow` makes **nested** calls — the third takes `h1`, the **OUTPUT**
of the previous call ⇒ the obligation becomes `∀ h1, size h1 + size hp₂ < size g + size hf`,
quantified over a derivation the recursion does not control.  Reordering only moves which call gets
the manufactured argument.  The fix, if any, is a **TERNARY composition primitive** — all three legs
children at once."*

⭐ This module builds it, rebuilds the `mutBorrow` row on it, and states **exactly** what it buys
and what it does not.

## ⭐⭐⭐ ANSWER TO THE COMMISSIONING QUESTION, UP FRONT

> *"Report either the primitive with the row rebuilt on it and the rank now evaluable — or a precise
> statement of why all three legs cannot be children at once."*

✅ **They CAN all be children — in the `ForgetBack` (conjunct-3) orientation, and only there.**

| orientation | leg 1 `hc` | leg 2 `hs` | leg 3 `hp` |
|---|---|---|---|
| ⭐ **`ForgetBack` at `Subtype.mutBorrow`** | **child of `h`** (the rule's covariant premise) | **child of `hf`** (`Forgettable-MutableBorrow`'s subtyping premise) | **child of `h`** (the rule's contravariant premise) |
| ⛔ `PartnerForget` at `Subtype.mutBorrow` | child of the **partner `g`** | from `hf`, but about the **partner's** endpoints | child of the **partner `g`** |

⇒ ⭐⭐ **K1 is fixable in the orientation live already uses** (`ForgetBackCases.fb_mutBorrow`), and
⛔ **not fixable in the `PartnerForget` orientation**, where *no* leg is a child of the eliminated
derivation.  §3 records that asymmetry; it is the same one that separates the ✅ and ⛔ rows of the
handover's three-orientation table.

## ⚠ THE TRAP, MET HEAD-ON

The commissioning note warns: *"a ternary primitive stated with free endpoints IS transitivity and
buys nothing."*  ⭐ **Confirmed here rather than avoided** — §2 proves `Compose3 ↔ TransAll`.
⇒ ⛔ **the primitive's value is NOT in its statement.**  It is in §4: the row rebuilt on it makes
**one call per sub-case and takes no output as an argument**, and §5 proves the resulting rank
obligation is **dischargeable by `omega`** because all four leg endpoints are proper components of
the row's own two values.  ⭐ **That, and only that, is K1 resolved.**
-/

namespace BorrowCheck.BC
namespace TernaryCompose

open TransPortInfra BundleElim BundleGapShape

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — THE PRIMITIVE

⭐ The context and lifetime plumbing is **exactly** the shape `ForgetBackCases.fb_mutBorrow`
consumes: leg 2 arrives at `Γ'.kill β` (from `Forgettable-MutableBorrow`), the conclusion is wanted
at `Γ'.kill α` (for `Subtype-MutableBorrow`'s `α`), and `LftGe Γ α β` is the rule's own premise. -/

/-- ⭐ **The ternary composition primitive.**  Three legs, **simultaneously**, none of them the
    output of another call. -/
def Compose3 (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ Γ' : LftCtx} {α β : Option Lifetime} {τ_c τ'_c τ'_p τ_p : Value},
    Ctx.Le Γ Γ' → LftGe Γ α β →
    Subtype D Δ Γ          τ_c  τ'_c →      -- leg 1
    Subtype D Δ (Γ'.kill β) τ'_c τ'_p →     -- leg 2
    Subtype D Δ Γ          τ'_p τ_p →       -- leg 3
    Subtype D Δ (Γ'.kill α) τ_c τ_p

/-- The same, **bounded by the ambient value budget** — the form a rank-indexed
    recursion actually carries.  ⭐ `N` bounds the four leg endpoints, all of which
    §5 shows are proper components of the row's own two values. -/
def Compose3Below (D : DeclCtx) (Δ : TyVarCtx) (N : Nat) : Prop :=
  ∀ {Γ Γ' : LftCtx} {α β : Option Lifetime} {τ_c τ'_c τ'_p τ_p : Value},
    sizeOf τ_c + sizeOf τ'_c + sizeOf τ'_p + sizeOf τ_p < N →
    Ctx.Le Γ Γ' → LftGe Γ α β →
    Subtype D Δ Γ          τ_c  τ'_c →
    Subtype D Δ (Γ'.kill β) τ'_c τ'_p →
    Subtype D Δ Γ          τ'_p τ_p →
    Subtype D Δ (Γ'.kill α) τ_c τ_p

/-! ## §2 — ⚠ THE TRAP, VERIFIED: with free endpoints the primitive **is** transitivity -/

/-- ⛔ **`Compose3` unfuelled is `TransAll`.**  Take `Γ' := Γ`, `α = β = none`
    (so both `kill`s vanish definitionally) and `τ'_c := τ'_p := b`, making leg 2
    `Subtype-Refl`. -/
theorem transAll_of_compose3 (H : Compose3 D Δ) : TransAll D Δ :=
  fun {Γ _ b _} h₀ h₁ =>
    H (Γ' := Γ) (α := none) (β := none) (Ctx.Le.refl Γ) (LftLe.refl rfl)
      h₀ (Subtype.refl (rfl : b = b)) h₁

/-- …and the converse, so the two are the same statement. -/
theorem compose3_of_transAll (H : TransAll D Δ) : Compose3 D Δ :=
  fun {_ Γ' α _ _ _ _ _} hΓ hge hc hs hp =>
    H (H (hc.mono (hΓ.trans (Ctx.Le.kill_self Γ' α)))
        (hs.mono (Ctx.Le.kill_le (hΓ.lftLe hge))))
      (hp.mono (hΓ.trans (Ctx.Le.kill_self Γ' α)))

/-- ⛔⛔ **`Compose3 ↔ TransAll`.**  ⇒ ⭐ the primitive buys **nothing as a statement**; everything
    it buys is in §4–§5. -/
theorem compose3_iff_transAll : Compose3 D Δ ↔ TransAll D Δ :=
  ⟨transAll_of_compose3, compose3_of_transAll⟩

/-- ⚠ And the bounded form is no different **once quantified over every budget** — ⭐ which is
    exactly why the bound must come from an **ambient** induction, not from the statement. -/
theorem transAll_of_forall_compose3Below (H : ∀ N, Compose3Below D Δ N) : TransAll D Δ :=
  fun {Γ a b c} h₀ h₁ =>
    H (sizeOf a + sizeOf b + sizeOf b + sizeOf c + 1) (by omega)
      (Γ' := Γ) (α := none) (β := none) (Ctx.Le.refl Γ) (LftLe.refl rfl)
      h₀ (Subtype.refl (rfl : b = b)) h₁

/-! ## §3 — ⭐⭐ WHERE THE THREE LEGS ARE CHILDREN, AND WHERE THEY ARE NOT

⭐ In `ForgetBackCases.fb_mutBorrow` the legs are, verbatim from the case:
`hc` and `hp` are `Subtype-MutableBorrow`'s **own two premises**, and `hpc` is
`Forgettable-MutableBorrow`'s **own subtyping premise**.  ⇒ **all three are children.**
⛔ In `PartnerForgetStep.MutBorrowLegP` the outer two are the **partner `g`**'s premises and the
middle comes from `hf` about the partner's endpoints ⇒ **none is a child of the eliminated
derivation**, and a ternary primitive cannot help: it would still have to be supplied at three
foreign legs, which is `mutBorrowLegP_iff_transAll`. -/

/-! ## §4 — ⭐⭐⭐ THE ROW REBUILT: **one call per sub-case, no output is an argument** -/

/-- ⭐⭐⭐ **`ForgetBack`'s `mutBorrow` row on the ternary primitive.**

    Compare `ForgetBackCases.fb_mutBorrow`, which reads
    `ihp.2 _ hΓk _ (ihc.1 _ hΓk _ hpc')` — ⛔ **a nested pair, the inner call's
    output feeding the outer.**  Here each sub-case makes **exactly one** call, and
    every argument is a premise of `h` or of the `Forgettable` hypothesis.
    ⇒ ⭐ **K1's `∀ h1, size h1 + … < …` obligation does not arise.**

    ⚠ The `mutBorrowEndable` sub-case uses the primitive at `α = β = none`, where
    `LftCtx.kill Γ' none = Γ'` definitionally — so the *same* primitive serves the
    un-killed reading. -/
theorem fb_mutBorrow_of_compose3 (C3 : Compose3 D Δ)
    {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (he₀ : v₀ = .mutBorrow α τ_p τ_c) (he₁ : v₁ = .mutBorrow β τ'_p τ'_c)
    (hlft : LftGe Γ α β)
    (hc : Subtype D Δ Γ τ_c τ'_c) (hp : Subtype D Δ Γ τ'_p τ_p)
    (ihcForget : ForgetBack D Δ Γ τ_c τ'_c) :
    ForgetBack D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  intro Γ' ins hΓ h
  cases h with
  | mutBorrow hv hpc hcurrent =>
      injection hv with hβ hp' hc'
      subst hβ
      subst hp'
      subst hc'
      exact .mutBorrow rfl (C3 hΓ hlft hc hpc hp) (ihcForget hΓ hcurrent)
  | mutBorrowEndable hv hpc =>
      injection hv with hβ hp' hc'
      subst hβ
      subst hp'
      subst hc'
      exact .mutBorrowEndable rfl
        (C3 (α := none) (β := none) hΓ (LftLe.refl rfl) hc hpc hp)
  | var hv _ _ => exact nomatch hv
  | box hv _ => exact nomatch hv
  | tuple hv _ => exact nomatch hv
  | lit hv => exact nomatch hv
  | shrBorrow hv => exact nomatch hv
  | mutLoan hv _ _ => exact nomatch hv
  | shrLoan hv _ _ => exact nomatch hv
  | adt hv _ _ _ _ _ _ => exact nomatch hv
  | cons hv _ _ _ _ _ => exact nomatch hv
  | struct hv _ _ _ _ _ => exact nomatch hv
  | bot hv => exact nomatch hv

/-! ## §5 — ⭐⭐⭐ THE RANK IS NOW EVALUABLE -/

/-- ⭐⭐⭐ **K1 resolved, as a type.**  The ternary call's budget obligation is a
    statement about **four values that are all proper components** of the row's own
    two — so it is discharged by `omega`, with no quantification over a
    manufactured derivation.

    ⛔ Contrast K1's obligation `∀ h1, size h1 + size hp₂ < size g + size hf`,
    which ranges over a derivation the recursion does not produce. -/
theorem legs_within (α β : Option Lifetime) (τ_p τ'_p τ_c τ'_c : Value) :
    sizeOf τ_c + sizeOf τ'_c + sizeOf τ'_p + sizeOf τ_p
      < sizeOf (Value.mutBorrow α τ_p τ_c) + sizeOf (Value.mutBorrow β τ'_p τ'_c) := by
  simp only [Value.mutBorrow.sizeOf_spec]
  omega

/-! ## §6 — ⛔ WHAT THIS IS AND IS NOT

* ✅ **K1 is resolved for this row**: one call per sub-case, no output as an argument, and §5
  discharges the budget by `omega`.
* ⛔ **`Compose3` is NOT INHABITED here.**  It is a hypothesis, and §2 proves it equivalent to
  `TransAll`.  ⭐ **Doctrine 21**: `fb_mutBorrow_of_compose3` is `sorryAx`-free **and conditional**;
  that is not evidence a supplier exists.
* ⭐ **What is unconditional is the shape claim**: `legs_within` and the single-call structure hold
  outright, and they are what K1 asked for.
* ⛔ **It does not touch K2** (`F`'s `consAdt`/`adtStruct`, where the argument is *manufactured* by
  `TypeDecl.fieldTypes_forgettable`) — that is a different break with an independent cause, and it
  is `-w4`'s.
* ⛔ **It does not touch the ADT rank failure** (`AdtValueDescent.FieldTypesBelowAdt`) nor the
  `PartnerForget` orientation (§3), where no leg is a child at all.
* ⭐ **Live already closes this row without the primitive**: `ForgetBackCases.fb_mutBorrow` uses
  `Bundle` IHs, which accept an **arbitrary** partner and so need no rank on it.  ⇒ the primitive
  matters for a **rank-indexed** `F` family, not for live's `motive_1` assembly.
-/

end TernaryCompose
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.TernaryCompose.transAll_of_compose3
#print axioms BorrowCheck.BC.TernaryCompose.compose3_of_transAll
#print axioms BorrowCheck.BC.TernaryCompose.compose3_iff_transAll
#print axioms BorrowCheck.BC.TernaryCompose.transAll_of_forall_compose3Below
#print axioms BorrowCheck.BC.TernaryCompose.fb_mutBorrow_of_compose3
#print axioms BorrowCheck.BC.TernaryCompose.legs_within
end Audit
