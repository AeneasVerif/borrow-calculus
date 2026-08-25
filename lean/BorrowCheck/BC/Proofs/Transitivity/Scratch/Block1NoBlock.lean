/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1NoBlock — laneH1.

  ⭐⭐ **The `NoBlockOfNotAllBlk` induction — foundation + discharged rows.**

  Target (reachability form): `Reachable c → ¬ c.AllElemBlk → c.NoBlock`, instantiated at
  `s.w.1` (reachable via `Reachable.normalise`), giving `NoBlockOfNotAllBlk`
  (`Block1Split.lean`).  This module lands the element-level characterisation of
  `IsSubstMutBorrowBlock` and the `entry` base case; the remaining constructor rows are
  tracked in `reports/report-laneH1-route.md` (round 9).

  ⭐ **Key element fact.**  `IsSubstMutBorrowBlock g := asMutBorrowBlk?.isSome ∧ asMutBorrowB? = none`
  holds for **no** `base`/`both`/`flip` element, because on those `asMutBorrowBlk?` is
  literally `asMutBorrowB?.map _` — so `asMutBorrowBlk?.isSome ↔ asMutBorrowB?.isSome`, and
  the two conjuncts contradict.  ⇒ `IsSubstMutBorrowBlock` is carried **only** by
  `subst`@`.mutBorrow` elements, exactly as `NoBlock` intends.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Split

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## §1 — element-level: `base`/`both` are never `subst`@`.mutBorrow` blocks

⚠ **`flip` was REMOVED** from this list in round 12: with the flip-closed
`Gen.IsSubstMutBorrowBlock`, `flip(subst@mutBorrow)` **is** a block (laneShr's §A). -/

/-- ✅ A `base` element is never a `subst`@`.mutBorrow` block (structural: `base` matches the
    catch-all `_ => False`). -/
theorem Gen.not_isSubstMutBorrowBlock_base {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    ¬ (Gen.base h).IsSubstMutBorrowBlock := id

/-- ✅ A `both` element is never (directly) a `subst`@`.mutBorrow` block.
    ⚠ NOTE: this does **not** rule out `both` *wrapping* a block half — see the round-12
    report's `both` flag. -/
theorem Gen.not_isSubstMutBorrowBlock_both {a b : Value}
    (g₀ : Gen D Δ Γ .covariant a b) (g₁ : Gen D Δ Γ .covariant b a) :
    ¬ (Gen.both g₀ g₁).IsSubstMutBorrowBlock := id

/-! ## §1b — `subst`@`.mutBorrow` IS a block (the `fieldBlock` engine's block direction)

`Gen.fieldBlock` (`Step/Adt.lean:1625`) builds a field derivation `Gen.subst T_d σ …` with
`σ = (T_d.ctor n).fields[k]` — the **fixed declared field type**.  So a field chain's
block-status is a function of that fixed type: a `.mutBorrow` field yields
`subst`@`.mutBorrow` elements (blocks), by the lemma below. -/

/-- ✅ **A `subst`@`.mutBorrow` element IS a `subst`@`.mutBorrow` block.**  Repackages
    `asMutBorrowBlk?_fires_on_block`'s `⟨asMutBorrowB? = none, asMutBorrowBlk?.isSome⟩`. -/
theorem Gen.isSubstMutBorrowBlock_subst_mutBorrow (T_d : TypeDecl)
    (β₀ : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).IsSubstMutBorrowBlock :=
  True.intro



/-- ⭐ **Row `entry` — DISCHARGED.**  The compose entry chain
    `cons (base h₀) (single (base h₁))` is `NoBlock` (its two `base` elements carry no
    block), so the mixed shape never arises at the induction's only base case. -/
theorem GenChain.noBlock_entry {a b c : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a b) (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).NoBlock :=
  ⟨Gen.not_isSubstMutBorrowBlock_base h₀, Gen.not_isSubstMutBorrowBlock_base h₁⟩

/-- ⭐ **`flip(subst`@`.mutBorrow)` IS a block (round-12 flip closure).**  This is exactly
    the shape the old reader-based predicate missed. -/
theorem Gen.isSubstMutBorrowBlock_flip_subst_mutBorrow (T_d : TypeDecl)
    (β₀ : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps)).IsSubstMutBorrowBlock :=
  True.intro

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Gen.not_isSubstMutBorrowBlock_base
#print axioms BorrowCheck.BC.Gen.not_isSubstMutBorrowBlock_both
#print axioms BorrowCheck.BC.Gen.isSubstMutBorrowBlock_subst_mutBorrow
#print axioms BorrowCheck.BC.Gen.isSubstMutBorrowBlock_flip_subst_mutBorrow
#print axioms BorrowCheck.BC.GenChain.noBlock_entry
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
