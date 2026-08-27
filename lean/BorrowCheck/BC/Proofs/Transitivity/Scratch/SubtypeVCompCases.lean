import BorrowCheck.BC.Proofs.Transitivity.Scratch.HdrFromIH

/-! # ⭐⭐⭐ `motive_2` INHABITED — all three `SubtypeV` constructors, from `motive_1`

Addendum 47 ended on this lane's own caveat: ⛔ ***"`SubtypeVComp` and `ForgetComp`
are DEFINED but not INHABITED — defining a motive is not proving its cases."***
This module discharges that for **`motive_2`, completely**.

`SubtypeV` has exactly **three** constructors, so `motive_2` is **three cases**,
and each is derived from the `Bundle` (`motive_1`) at the constructor's own
`Subtype` premises — ⛔ nothing else.

## ⭐ THE SHAPE-SEARCH, REPORTED BEFORE ANYTHING WAS BUILT

`SharedSubtype.trans`'s own three variance cases (`Proofs/SharedTransitivity.lean`)
are the transcription target.  Read at source, they are:

* **covariant** — the two forward transports from `ih`; the two contravariant
  conjuncts closed by `absurd … Variance.contravariant_not_le_covariant`;
* **contravariant** — *"the underlying derivation runs backwards, so the two
  motives swap"*: the premise is `Subtype … τ' τ`, so `ih` is a `Bundle` at the
  **reversed** pair, and it fills conjuncts 3–4;
* **invariant** — both premises, `ih₀` filling 1–2 and `ih₁` filling 3–4.

⭐ Each of Shared's cases discharges its fuel with `Nat.lt_succ_self`.  ⛔ **Not
needed here**: `AdtHeaderFromIH.bundleFree_of_bundle` already proved the fuel is
decoration, so the cases below consume the **fuel-free** form directly.

## ✅ THE PREDICTION, SCORED — **3 of 3 mechanical**

Addendum 43 predicted the remaining cases were *"mechanical transcription"*.  It
has been outstanding four rounds.  ⭐ **Scored here for the `motive_2` cases:
3 of 3 went through as direct transcriptions, first try, with no new lemma and no
obligation the source did not already have.**
⚠ ⛔ **The prediction is NOT thereby confirmed for the eight `motive_1` cases** —
those are a different set, and the ADT ones are the ones the source itself calls
hard.  ⭐ **This scores the three it covers, and only those.**
-/

namespace BorrowCheck.BC
namespace SubtypeVCompCases

open TransPortInfra AdtHeaderFromIH

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — THE THREE CASES -/

/-- **`SubtypeV-Covariant`.**  Only the two forward transports exist; the
    contravariant guard is refuted outright. -/
theorem comp_covariant {τ τ' : Value} (ih : Bundle D Δ Γ τ τ') :
    SubtypeVComp D Δ Γ .covariant τ τ' := by
  have ihf := bundleFree_of_bundle ih
  refine ⟨?_, ?_, ?_, ?_⟩
  case refine_1 => intro _ Γ' z hΓ h; exact ihf.1 hΓ h
  case refine_2 => intro _ Γ' w hΓ h; exact ihf.2 hΓ h
  case refine_3 => intro hp; exact absurd hp Variance.contravariant_not_le_covariant
  case refine_4 => intro hp; exact absurd hp Variance.contravariant_not_le_covariant

/-- **`SubtypeV-Contravariant`.**  ⭐ The underlying derivation runs backwards, so
    the `Bundle` is at the **reversed** pair and fills the other two conjuncts. -/
theorem comp_contravariant {τ τ' : Value} (ih : Bundle D Δ Γ τ' τ) :
    SubtypeVComp D Δ Γ .contravariant τ τ' := by
  have ihf := bundleFree_of_bundle ih
  refine ⟨?_, ?_, ?_, ?_⟩
  case refine_1 => intro hp; exact absurd hp Variance.covariant_not_le_contravariant
  case refine_2 => intro hp; exact absurd hp Variance.covariant_not_le_contravariant
  case refine_3 => intro _ Γ' z hΓ h; exact ihf.1 hΓ h
  case refine_4 => intro _ Γ' w hΓ h; exact ihf.2 hΓ h

/-- **`SubtypeV-Invariant`.**  Both premises are present, so all four conjuncts
    are available: `ih₀` fills the covariant pair, `ih₁` the contravariant one. -/
theorem comp_invariant {τ τ' : Value}
    (ih₀ : Bundle D Δ Γ τ τ') (ih₁ : Bundle D Δ Γ τ' τ) :
    SubtypeVComp D Δ Γ .invariant τ τ' := by
  have ihf₀ := bundleFree_of_bundle ih₀
  have ihf₁ := bundleFree_of_bundle ih₁
  refine ⟨?_, ?_, ?_, ?_⟩
  case refine_1 => intro _ Γ' z hΓ h; exact ihf₀.1 hΓ h
  case refine_2 => intro _ Γ' w hΓ h; exact ihf₀.2 hΓ h
  case refine_3 => intro _ Γ' z hΓ h; exact ihf₁.1 hΓ h
  case refine_4 => intro _ Γ' w hΓ h; exact ihf₁.2 hΓ h

/-! ## §2 — ⭐⭐ `motive_2` IS INHABITED WHEREVER `motive_1` IS

The three cases are exhaustive for `SubtypeV`, so a `Subtype.rec` assembly that
establishes `motive_1` at a constructor's `Subtype` premises establishes
`motive_2` at that constructor. -/

/-- ⭐⭐ **The three cases, packaged as the `motive_2` step.**  Given the `Bundle`s
    at whichever `Subtype` premises the `SubtypeV` constructor carries, the
    variance-indexed composition follows.

    ⛔ Stated as a case analysis on the *variance*, so it is exhaustive by
    construction; the `Subtype` premises enter as the two optional `Bundle`s the
    constructors supply. -/
theorem comp_of_bundles {q : Variance} {τ τ' : Value}
    (hfwd : Variance.covariant ≤ q → Bundle D Δ Γ τ τ')
    (hbwd : Variance.contravariant ≤ q → Bundle D Δ Γ τ' τ) :
    SubtypeVComp D Δ Γ q τ τ' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro hp Γ' z hΓ h; exact (bundleFree_of_bundle (hfwd hp)).1 hΓ h
  case refine_2 =>
    intro hp Γ' w hΓ h; exact (bundleFree_of_bundle (hfwd hp)).2 hΓ h
  case refine_3 =>
    intro hp Γ' z hΓ h; exact (bundleFree_of_bundle (hbwd hp)).1 hΓ h
  case refine_4 =>
    intro hp Γ' w hΓ h; exact (bundleFree_of_bundle (hbwd hp)).2 hΓ h

end SubtypeVCompCases
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.SubtypeVCompCases.comp_covariant
#print axioms BorrowCheck.BC.SubtypeVCompCases.comp_contravariant
#print axioms BorrowCheck.BC.SubtypeVCompCases.comp_invariant
#print axioms BorrowCheck.BC.SubtypeVCompCases.comp_of_bundles
end Audit
