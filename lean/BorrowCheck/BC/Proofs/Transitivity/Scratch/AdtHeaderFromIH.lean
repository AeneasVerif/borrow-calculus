import BorrowCheck.BC.Proofs.Transitivity.Scratch.BundleElim

/-! # ⭐⭐⭐ THE ADT HEADER **IS** SUPPLIABLE FROM THE INDUCTION HYPOTHESES — and the one missing object is named

## ⭐ THE MANDATED SHAPE-SEARCH, REPORTED BEFORE ANYTHING WAS BUILT

Searching the **calls** inside `SharedSubtype.trans`'s ADT case found the header
assembly verbatim (`Proofs/SharedTransitivity.lean`):

```lean
have hdr : SubstHdr D Δ Γ₁ (D.lookup T) αs αs' τs τs' :=
  SubstHdr.ofPositional hndl hndt hsubwf hlenα hα hlenτ
    (fun j hj hp _ _ hΓ' h => (ih j hj).2.1   hp hΓ' h)
    (fun j hj hp _ _ hΓ' h => (ih j hj).2.2.2 hp hΓ' h)
    (fun j hj hp _ _ hΓ' h => (ih j hj).1     hp hΓ' h)
    (fun j hj hp _ _ hΓ' h => (ih j hj).2.2.1 hp hΓ' h)
```

⇒ ⭐⭐ **All four header transports come from `ih j hj` — the induction hypotheses
at the rule's own type-argument premises — and ⛔ there is NO `SharedSubtype.trans`
call anywhere in the assembly.**  Its own comment says so: *"it is the **only**
place where a transport must be manufactured on the side the recursion is not
descending on."*

⭐ Following the importers (doctrine 40, fourth round running) put the two proofs
side by side, and the difference is now exact:

| | supplies `ofPositional`'s four closures from |
|---|---|
| `SharedSubtype.trans` | ⭐ **`ih` — the induction hypotheses** |
| `Subtype`'s `Forgettable.ofSubtypeTStep` (`Proofs/Transitivity.lean`) | ⛔ **`Subtype.trans`** — the circular one |

⇒ **That is the minimal difference at the finest grain available.**

## ⛔ THE OBSTRUCTION I EXPECTED — and it **DISSOLVES**

`SharedSubtypeV.Comp` (the type-argument motive) is **FUEL-FREE**: four conjuncts,
each `∀ {Γ'} {z}, Ctx.Le Γ Γ' → … → …`, ⛔ **with no `sizeOf z < n`**.
`TransPortInfra.Bundle` **carries** a fuel.  A fuel-indexed hypothesis supplying a
fuel-free obligation is exactly the mismatch that has killed three routes this
session.

⭐⭐⭐ **It does not kill this one.**  `Bundle`'s `n` is **universally quantified
INSIDE** `Bundle` (`∀ (n : Nat), … sizeOf z < n → …`), ⛔ **not a parameter of
it** — so the *consumer* picks `n`.  Taking `n := sizeOf z + 1` and
`Nat.lt_succ_self` discharges the bound outright.
⇒ ⭐⭐ **THE FUEL IS DECORATION**, and §1 proves it: **`Bundle ↔ BundleFree`.**
⚠ Same observation as `BundleMutBorrow.mutBorrow_structural_step`, where both size
obligations fell to `Nat.lt_succ_self` — ⭐ **now proved in general rather than
noticed at one site.**

## ⭐⭐⭐ ⇒ THE ONE MISSING OBJECT, NAMED

`ofPositional`'s four closures are **variance-guarded** (`covariant ≤ …` /
`contravariant ≤ …`), i.e. they are the **four**-conjunct `Comp` shape, not
`Bundle`'s two.  In `SharedSubtype.trans` they come from `ih j hj :
SharedSubtypeV.Comp` — ⭐ **`motive_2`, over `SharedSubtypeV`.**

⛔ **`SubtypeV.Comp` DOES NOT EXIST IN LIVE.**  Searched for the *definition*, not
the word: the only `…V.Comp` in the estate is `SharedSubtypeV.Comp`.

⇒ ⭐⭐⭐ **THE SINGLE NAMED MISSING OBJECT IS `SubtypeV.Comp` — the `motive_2` of a
`Subtype.rec` assembly.**  §2 states it.  With it, `ofPositional`'s four closures
are its four projections, exactly as one language down.

## ⚠ WHAT IS **NOT** ESTABLISHED

⛔ **The ADT `bundle_*` cases are not written.**  What is established is that the
**header is suppliable in principle**: the fuel is free (§1, proved) and the
missing carrier is named (§2, stated).
⛔ **Whether `eqInst`'s `OutBounded` fixpoint survives** is still **undetermined** —
⚠ `SizeIndexedHeader` indexes on `SubtypeT.size`, an index a **structural**
assembly does not need, ⛔ but "does not need the index" is **not** "does not need
the fixpoint", and this module does **not** close that.
⛔ Nothing here consumes `Subtype.trans`, `Forgettable.ofSubtypeT`,
`Forgettable.of_subtype`, `ComposeRec.ofFuel` or `Subtype.forgettable_left`.
-/

namespace BorrowCheck.BC
namespace AdtHeaderFromIH

open TransPortInfra

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx} {x y : Value}

/-! ## §1 — ⭐⭐ THE FUEL IS DECORATION -/

/-- `Bundle` with the fuel removed — the shape `SubstHdrT.ofPositional`'s closures
    actually have, and the shape `SharedSubtypeV.Comp` already has. -/
def BundleFree (D : DeclCtx) (Δ : TyVarCtx) (Γ₀ : LftCtx) (x y : Value) : Prop :=
  (∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ₀ Γ' →
      Subtype D Δ Γ' y z → Subtype D Δ Γ' x z) ∧
  (∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ₀ Γ' →
      Subtype D Δ Γ' w x → Subtype D Δ Γ' w y)

/-- ⭐⭐⭐ **The fuel is free.**  `Bundle`'s `n` is quantified *inside*, so the
    consumer picks it; `Nat.lt_succ_self` discharges the bound. -/
theorem bundleFree_of_bundle (h : Bundle D Δ Γ₀ x y) : BundleFree D Δ Γ₀ x y := by
  refine ⟨?_, ?_⟩
  case refine_1 => intro Γ' z hΓ g; exact h.1 _ hΓ (Nat.lt_succ_self _) g
  case refine_2 => intro Γ' w hΓ g; exact h.2 _ hΓ (Nat.lt_succ_self _) g

/-- …and the converse is immediate, so the two are equivalent. -/
theorem bundle_of_bundleFree (h : BundleFree D Δ Γ₀ x y) : Bundle D Δ Γ₀ x y := by
  refine ⟨?_, ?_⟩
  case refine_1 => intro n Γ' z hΓ _hsz g; exact h.1 hΓ g
  case refine_2 => intro n Γ' w hΓ _hsz g; exact h.2 hΓ g

/-- ⭐⭐ **`Bundle` and its fuel-free form are the same proposition.**
    ⇒ ⛔ the fuel is **not** an obstruction to supplying a fuel-free header. -/
theorem bundle_iff_bundleFree : Bundle D Δ Γ₀ x y ↔ BundleFree D Δ Γ₀ x y :=
  ⟨bundleFree_of_bundle, bundle_of_bundleFree⟩

/-! ## §2 — ⭐⭐⭐ THE MISSING OBJECT, GIVEN A TYPE

The `motive_2` a `Subtype.rec` assembly would carry, mirroring
`SharedSubtypeV.Comp` conjunct for conjunct.  ⛔ **Nothing in live defines this.** -/

/-- ⛔ **`SubtypeV.Comp` — the missing `motive_2`.**  Four variance-guarded
    compositions, fuel-free, exactly `SubstHdrT.ofPositional`'s four closures. -/
def SubtypeVComp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' b z → Subtype D Δ Γ' a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' w a → Subtype D Δ Γ' w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' a z → Subtype D Δ Γ' b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' w b → Subtype D Δ Γ' w a)

/-! ⭐ **It is a legal `motive_2`** — elaborated, ⛔ not read off a signature. -/

section Elaborates
#check fun (D : DeclCtx) (Δ : TyVarCtx) =>
  @Subtype.rec D Δ
    (fun Γ a b _ => Bundle D Δ Γ a b)
    (fun Γ q a b _ => SubtypeVComp D Δ Γ q a b)   -- ⭐ the missing motive_2
    (fun Γ ins v _ => Forgettable D Δ Γ ins v → True)
end Elaborates

/-- ⭐⭐ **And at a covariant type argument its first two projections ARE the
    fuel-free `Bundle`** — i.e. `motive_1` and `motive_2` agree where the header
    reads them. -/
theorem bundleFree_of_subtypeVComp {q : Variance} {a b : Value}
    (h : SubtypeVComp D Δ Γ₀ q a b) (hq : Variance.covariant ≤ q) :
    BundleFree D Δ Γ₀ a b := by
  refine ⟨?_, ?_⟩
  case refine_1 => intro Γ' z hΓ g; exact h.1 hq hΓ g
  case refine_2 => intro Γ' w hΓ g; exact h.2.1 hq hΓ g

end AdtHeaderFromIH
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.AdtHeaderFromIH.bundle_iff_bundleFree
#print axioms BorrowCheck.BC.AdtHeaderFromIH.bundleFree_of_subtypeVComp
end Audit
