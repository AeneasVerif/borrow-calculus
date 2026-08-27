import BorrowCheck.BC.Proofs.Transitivity.Scratch.SubtypeVCompCases

/-! # ⭐⭐ `ForgetComp` INHABITED — **3 of 3** — and ⛔ a correction to Addendum 48

## ⛔⛔ FIRST, THE CORRECTION — it was relayed, so it must be retracted loudly

Addendum 48 said of `ForgetComp`:

> ⛔ *"its cases are `Forgettable`'s constructors, not `SubtypeV`'s, so **it is not
> three cases** and it is not this round's result."*

⛔ **WRONG ON BOTH COUNTS.**  Opening the definition rather than reading it off:

```lean
def ForgetComp (D) (Δ) (Γ) (q : Variance) (a b : Value) : Prop := …
```

⇒ it is indexed by a **variance and TWO values** — ⭐ **exactly `motive_2`'s index
shape, identical to `SubtypeVComp`** — and ⛔ **not** `motive_3`'s, which is
`(Γ) (ins : Bool) (v : Value) → Forgettable … → Prop`, over **one** value.

⇒ ✅ **`ForgetComp`'s cases ARE `SubtypeV`'s three constructors, and it IS three
cases.**  ⛔ And calling it *"`motive_3`'s carrier"* in `HdrFromIH` was the same
error; ⭐ it is a **second component of `motive_2`**.

⚠⚠ **This is the FOURTH time I have mis-read a structure without opening it**
(`Value`'s 11 constructors · `FLt`'s 4 components · the measure's 2 levels · this).
⛔ And I did it **in the very sentence where I was being careful about something
else** — declining to score a prediction on the wrong set while mis-stating what
the next object was.  ⭐ **The remedy is the step, not the rule: open the
definition, every time.**

✅ For the record, opened and counted: **`Forgettable` has 13 constructors** —
`var · box · tuple · lit · mutBorrow · mutBorrowEndable · shrBorrow · mutLoan ·
shrLoan · adt · cons · struct · bot`.  ⭐ Those are **`motive_3`'s** cases, a
different motive, which the header assembly does **not** consume.

## ✅ THE RESULT — `motive_2`'s SECOND COMPONENT, COMPLETE

Structurally identical to `SubtypeVCompCases`, with `ForgetBack` (`BundleElim`)
in place of `Bundle`: at each `SubtypeV` constructor, the backward forgettability
transport along the constructor's own `Subtype` premises.

⇒ ⭐⭐ **`hdrOfComp`'s two families are now BOTH inhabited** — `SubtypeVComp`
(Addendum 48) and `ForgetComp` (here) — so the header is supplied from
`motive_1` alone, at every type argument.
-/

namespace BorrowCheck.BC
namespace ForgetCompCases

open TransPortInfra HdrFromIH BundleElim AdtHeaderFromIH

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — THE THREE CASES -/

/-- **`SubtypeV-Covariant`.**  The premise is `Subtype … τ τ'`, so `motive_1`
    hands over `ForgetBack … τ τ'`, which is conjunct 1; the contravariant guard
    is refuted. -/
theorem fcomp_covariant {τ τ' : Value} (ih : ForgetBack D Δ Γ τ τ') :
    ForgetComp D Δ Γ .covariant τ τ' := by
  refine ⟨?_, ?_⟩
  case refine_1 => intro _ Γ' ins hΓ h; exact ih hΓ h
  case refine_2 => intro hp; exact absurd hp Variance.contravariant_not_le_covariant

/-- **`SubtypeV-Contravariant`.**  ⭐ The premise runs backwards (`Subtype … τ' τ`),
    so the transport is `ForgetBack … τ' τ` and it fills conjunct 2 instead. -/
theorem fcomp_contravariant {τ τ' : Value} (ih : ForgetBack D Δ Γ τ' τ) :
    ForgetComp D Δ Γ .contravariant τ τ' := by
  refine ⟨?_, ?_⟩
  case refine_1 => intro hp; exact absurd hp Variance.covariant_not_le_contravariant
  case refine_2 => intro _ Γ' ins hΓ h; exact ih hΓ h

/-- **`SubtypeV-Invariant`.**  Both premises are present, so both conjuncts are. -/
theorem fcomp_invariant {τ τ' : Value}
    (ih₀ : ForgetBack D Δ Γ τ τ') (ih₁ : ForgetBack D Δ Γ τ' τ) :
    ForgetComp D Δ Γ .invariant τ τ' := by
  refine ⟨?_, ?_⟩
  case refine_1 => intro _ Γ' ins hΓ h; exact ih₀ hΓ h
  case refine_2 => intro _ Γ' ins hΓ h; exact ih₁ hΓ h

/-- ⭐⭐ **The three packaged as the variance-indexed step**, exhaustive by
    construction — the mirror of `SubtypeVCompCases.comp_of_bundles`. -/
theorem fcomp_of_forgetBacks {q : Variance} {τ τ' : Value}
    (hfwd : Variance.covariant ≤ q → ForgetBack D Δ Γ τ τ')
    (hbwd : Variance.contravariant ≤ q → ForgetBack D Δ Γ τ' τ) :
    ForgetComp D Δ Γ q τ τ' := by
  refine ⟨?_, ?_⟩
  case refine_1 => intro hp Γ' ins hΓ h; exact (hfwd hp) hΓ h
  case refine_2 => intro hp Γ' ins hΓ h; exact (hbwd hp) hΓ h

/-! ## §2 — ⭐⭐ BOTH OF `hdrOfComp`'s FAMILIES, FROM `motive_1` ALONE

`motive_1` must carry the **pair** `Bundle ∧ ForgetBack` — which
`BundleElim` already elaborated as a legal `motive_1`.  This section shows that
pair is exactly what the header's two families need. -/

/-- ⭐⭐⭐ **From a `motive_1` pair at the two possible premise directions, both of
    `hdrOfComp`'s families follow.**  ⛔ Nothing else is consumed. -/
theorem compPair_of_motive1 {q : Variance} {τ τ' : Value}
    (hfwd : Variance.covariant ≤ q →
      Bundle D Δ Γ τ τ' ∧ ForgetBack D Δ Γ τ τ')
    (hbwd : Variance.contravariant ≤ q →
      Bundle D Δ Γ τ' τ ∧ ForgetBack D Δ Γ τ' τ) :
    SubtypeVComp D Δ Γ q τ τ' ∧ ForgetComp D Δ Γ q τ τ' :=
  ⟨SubtypeVCompCases.comp_of_bundles (fun hp => (hfwd hp).1) (fun hp => (hbwd hp).1),
   fcomp_of_forgetBacks (fun hp => (hfwd hp).2) (fun hp => (hbwd hp).2)⟩

end ForgetCompCases
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetCompCases.fcomp_covariant
#print axioms BorrowCheck.BC.ForgetCompCases.fcomp_contravariant
#print axioms BorrowCheck.BC.ForgetCompCases.fcomp_invariant
#print axioms BorrowCheck.BC.ForgetCompCases.fcomp_of_forgetBacks
#print axioms BorrowCheck.BC.ForgetCompCases.compPair_of_motive1
end Audit
