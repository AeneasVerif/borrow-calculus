/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ScanDecline —
  **was a scratch measurement; now inside the shipped closure.**

  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

  ⚠⚠ **Does `GenChain.asLoanCancelBlk?` decline the §36.2 wall?**  Asked from the
  `rfl`/decision angle, complementary to the structural `pairContract?` argument.

  ## The obstacle, and the way through

  `Gen.pairContractBlk?` (`Step/BlockCancel.lean:125-133`) is

  ```
  match g.pairContract? h with
  | some r => some r
  | none   => @dite _ (D.WellFormed ∧ a.WellFormed D Δ) (Classical.propDecidable _)
                (fun hw => (Gen.contractShrBlk? hw.1 hw.2 g h).map (·.1))
                (fun _  => none)
  ```

  ⚠ `Classical.propDecidable` is **opaque**, so `rfl`/`decide` cannot see past
  the `dite` — the same wall that made `rfl` inconclusive on `Gen.pairContract?`.
  ✅ **The way through is to `split` the guard and discharge BOTH branches**, and
  §1 does exactly that, once, reusably.

  ## The load-bearing observation

  `Gen.contractShrBlk?` binds on **`h.asShrBorrowBlk?`**
  (`Step/BlockCancel.lean:70`), and `Gen.asShrBorrowBlk?_eq_none_of_src_ne`
  (`:179`) says that view is `none` whenever the element's **left** endpoint is
  not a `.shrBorrow`.

  ⚠⚠ **On the §36.2 wall the shared endpoint is a `.cons`** — the wall is
  `[Subtype-Cons, Subtype-Cons-Adt]` running `.cons → .cons → .adt`.  So the
  contraction's only block arm is unreachable **for endpoint reasons**, which is
  an argument that needs no concrete witness and holds of the whole wall class.

  ⚠ **This does NOT by itself close the scan**: `Gen.pairStep?` is a separate
  disjunct and is left as an explicit hypothesis (§2).  See the report.

  No `sorry`, no `axiom`, no `native_decide`.
-/
-- ⛔⛔ **`import BorrowCheck.BC.Proofs.Transitivity` REPLACED (lanePromote).**
-- This file used the umbrella module only for what it re-exports — it cites
-- none of the ten declarations `Transitivity.lean` itself makes.  But that
-- import made `Transitivity.lean`, the home of `Subtype.trans`, *upstream* of
-- `Scratch/Assembly.lean`, so `Subtype.trans` could never be re-pointed at the
-- coverage theorem without an import cycle.  `Step/BlockCancel` is what §1
-- actually reads (`Gen.pairContractBlk?`, `Gen.contractShrBlk?`,
-- `Gen.asShrBorrowBlk?_eq_none_of_src_ne`).  Verified: elaborates error-free.
import BorrowCheck.BC.Proofs.Transitivity.Step.BlockCancel

namespace BorrowCheck.BC
namespace ScanDecline

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m b : Value}

/-! ## §1 — ⚠ splitting the opaque `Classical.propDecidable` guard, once -/

/-- ✅ **The contraction's block arm is unreachable when the shared endpoint is
    not a shared borrow.**  `Gen.contractShrBlk?` binds on `h.asShrBorrowBlk?`,
    whose payload pins that element's *left* endpoint — which is the pair's
    shared value `m`. -/
theorem contractShrBlk?_eq_none_of_mid
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hm : ∀ (α : Option Lifetime) (τ : Value), m ≠ .shrBorrow α τ) :
    Gen.contractShrBlk? hD hwa g h = none := by
  have hb : h.asShrBorrowF? = none :=
    Gen.asShrBorrowF?_eq_none_of_src_ne h hm
  simp only [Gen.contractShrBlk?, hb, Option.bind_none]
  split <;> rfl

/-- ⭐ laneShr: the contravariant row dies to the **same** hypothesis, and for a
    pleasing reason — it reads `g.asShrBorrowF?`, whose payload pins **`g`'s
    RIGHT endpoint**, which is the same `m`.  ⇒ one `hm` kills both rows. -/
theorem contractShrBlkContra?_eq_none_of_mid
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hm : ∀ (α : Option Lifetime) (τ : Value), m ≠ .shrBorrow α τ) :
    Gen.contractShrBlkContra? hD hwa g h = none := by
  have hb : g.asShrBorrowF? = none := by
    cases hq : g.asShrBorrowF? with
    | none => rfl
    | some w => exact absurd w.2.2.2.2.2.1.down (hm _ _)
  simp only [Gen.contractShrBlkContra?, hb, Option.bind_none]
  split <;> rfl

/-- ✅✅ **The reusable `split`.**  `Gen.pairContractBlk?` declines whenever the
    shipped `pairContract?` declines **and** the shared endpoint is not a shared
    borrow — with the `Classical.propDecidable` `dite` discharged on **both**
    branches, which is what `rfl` alone cannot do. -/
theorem pairContractBlk?_eq_none_of_mid
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hpc : g.pairContract? h = none)
    (hm : ∀ (α : Option Lifetime) (τ : Value), m ≠ .shrBorrow α τ)
    -- ⭐⭐ **laneShr, CHANNEL-1 REPAIR (mutable landing).**  ⛔ This lemma was
    -- FALSE the moment the mutable row landed: `hm` pins the middle away from a
    -- SHARED borrow, which the mutable reader's payload (`m = .mutBorrow …`)
    -- **satisfies**.  ⚠ The shared rows are reader-keyed on `shrBorrow`, so `hm`
    -- killed both of them; it does not reach `Gen.contractMutBlkContra?`.
    -- ⭐ The symmetric pin is the whole repair.
    (hmm : ∀ (α : Option Lifetime) (τ_p τ_c : Value),
      m ≠ .mutBorrow α τ_p τ_c) :
    g.pairContractBlk? h = none := by
  simp only [Gen.pairContractBlk?, hpc]
  split
  case isTrue hw =>
      simp only [Gen.contractMutBlk?_eq_none_of_mid hw.1 hw.2 g h hmm,
        contractShrBlk?_eq_none_of_mid hw.1 hw.2 g h hm,
        contractShrBlkContra?_eq_none_of_mid hw.1 hw.2 g h hm,
        Gen.contractMutBlkContra?_eq_none_of_mid hw.1 hw.2 g h hmm]
      rfl
  case isFalse => rfl

/-- ⭐ **The right-keyed variant** — for chains whose middle genuinely IS a
    `mutBorrow`, where the mid-pin cannot be supplied.  (laneShr.) -/
theorem pairContractBlk?_eq_none_of_mid_rightNotBase
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hpc : g.pairContract? h = none)
    (hm : ∀ (α : Option Lifetime) (τ : Value), m ≠ .shrBorrow α τ)
    (hmR : h.asMutBorrowBlkFF? = none)
    (hnb : ∀ k : SubtypeVT D Δ Γ p m b, h ≠ Gen.base k) :
    g.pairContractBlk? h = none := by
  simp only [Gen.pairContractBlk?, hpc]
  split
  case isTrue hw =>
      simp only [Gen.contractMutBlk?_eq_none_of_noMutBorrow hw.1 hw.2 g h hmR,
        contractShrBlk?_eq_none_of_mid hw.1 hw.2 g h hm,
        contractShrBlkContra?_eq_none_of_mid hw.1 hw.2 g h hm,
        Gen.contractMutBlkContra?_eq_none_of_rightNotBase hw.1 hw.2 g h hnb]
      rfl
  case isFalse => rfl

/-- ⭐ …and the two-element scan through it. -/
theorem asLoanCancelBlk?_cons_single_eq_none_rightNotBase
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hs : g.pairStep? h = none) (hpc : g.pairContract? h = none)
    (hm : ∀ (α : Option Lifetime) (τ : Value), m ≠ .shrBorrow α τ)
    (hmR : h.asMutBorrowBlkFF? = none)
    (hnb : ∀ k : SubtypeVT D Δ Γ p m b, h ≠ Gen.base k) :
    GenChain.asLoanCancelBlk? (GenChain.cons g (GenChain.single h)) = none := by
  simp only [GenChain.asLoanCancelBlk?, hs,
    pairContractBlk?_eq_none_of_mid_rightNotBase g h hpc hm hmR hnb]

/-- Two symbolic elements decline the complete block contraction family. -/
theorem pairContractBlk?_eq_none_of_bothNotBase
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hpc : g.pairContract? h = none)
    (hsR : h.asShrBorrowF? = none) (hsL : g.asShrBorrowF? = none)
    (hnbL : ∀ k : SubtypeVT D Δ Γ p a m, g ≠ Gen.base k)
    (hnbR : ∀ k : SubtypeVT D Δ Γ p m b, h ≠ Gen.base k) :
    g.pairContractBlk? h = none := by
  simp only [Gen.pairContractBlk?, hpc]
  split
  · next hw =>
      rw [Gen.contractMutBlk?_eq_none_of_leftNotBase hw.1 hw.2 g h hnbL,
        Gen.contractShrBlk?_eq_none_of_noShrBorrow hw.1 hw.2 g h hsR,
        Gen.contractShrBlkContra?_eq_none_of_noShrBorrow hw.1 hw.2 g h hsL,
        Gen.contractMutBlkContra?_eq_none_of_rightNotBase hw.1 hw.2 g h hnbR]
      rfl
  · rfl

/-- The two-block scan variant. -/
theorem asLoanCancelBlk?_cons_single_eq_none_bothNotBase
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hs : g.pairStep? h = none) (hpc : g.pairContract? h = none)
    (hsR : h.asShrBorrowF? = none) (hsL : g.asShrBorrowF? = none)
    (hnbL : ∀ k : SubtypeVT D Δ Γ p a m, g ≠ Gen.base k)
    (hnbR : ∀ k : SubtypeVT D Δ Γ p m b, h ≠ Gen.base k) :
    GenChain.asLoanCancelBlk? (GenChain.cons g (GenChain.single h)) = none := by
  simp only [GenChain.asLoanCancelBlk?, hs,
    pairContractBlk?_eq_none_of_bothNotBase g h hpc hsR hsL hnbL hnbR]

/-! ## §2 — the scan, assembled

⚠ Stated with `pairStep?`'s decline as an **explicit hypothesis** rather than
assumed: `Gen.pairStep? = match g.cancel? h with … | none => g.pairRewriteStep? h`
(`Step/Loans.lean:3091-3096`) is a *different* disjunct with its own content, and
folding it in silently would be exactly the over-claim this session has been
correcting. -/

/-- ✅ **The two-element scan declines** when both its disjuncts do. -/
theorem asLoanCancelBlk?_cons_single_eq_none
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hs : g.pairStep? h = none)
    (hpc : g.pairContract? h = none)
    (hm : ∀ (α : Option Lifetime) (τ : Value), m ≠ .shrBorrow α τ)
    -- ⭐ laneShr: the symmetric mutable pin, threaded through.
    (hmm : ∀ (α : Option Lifetime) (τ_p τ_c : Value),
      m ≠ .mutBorrow α τ_p τ_c) :
    GenChain.asLoanCancelBlk? (GenChain.cons g (GenChain.single h)) = none := by
  simp only [GenChain.asLoanCancelBlk?, hs,
    pairContractBlk?_eq_none_of_mid g h hpc hm hmm]

/-- ⚠ **The §36.2 wall instance.**  Its shared endpoint is a `.cons`, so `hm` is
    discharged by constructor disjointness and the scan's *contraction* disjunct
    is dead for endpoint reasons alone — no witness, no `Fam`, no measure. -/
theorem asLoanCancelBlk?_wall_eq_none
    {T : String} {n : Nat} {βs : List (Option Lifetime)} {τs υs : List Value}
    (g : Gen D Δ Γ p a (.cons T n βs τs υs))
    (h : Gen D Δ Γ p (.cons T n βs τs υs) b)
    (hs : g.pairStep? h = none)
    (hpc : g.pairContract? h = none) :
    GenChain.asLoanCancelBlk? (GenChain.cons g (GenChain.single h)) = none :=
  -- ⭐ laneShr: the second pin is the same constructor-disjointness argument —
  -- a `.cons` is neither a `shrBorrow` nor a `mutBorrow`.
  asLoanCancelBlk?_cons_single_eq_none g h hs hpc (by simp) (by simp)

/-! ## §3 — ⚠⚠ POSITIVE CONTROL: the method can say **CLAIMS**

*"A 'declines' result from a method that can only say 'declines' is worthless."*

`Gen.pairContractBlk?_isSome_of_pairContract?` (`Step/BlockCancel.lean:136`) is
the complementary direction, shipped and proved: when the shipped contraction
fires, so does the block-extended one.  Re-exported here so the pair of facts
sits together and the discrimination is visible in one place. -/

/-- ✅ **Control (positive).**  Under the *complementary* hypothesis the very
    same view answers `some` — so §1's `none` is a discrimination, not an
    artefact of a method that always says `none`. -/
theorem control_pairContractBlk?_claims
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hgh : (g.pairContract? h).isSome = true) :
    (g.pairContractBlk? h).isSome = true :=
  Gen.pairContractBlk?_isSome_of_pairContract? g h hgh

/-- ✅ **Control (the two are exclusive).**  §1's hypothesis and §3's are
    contradictory, which is what makes them a genuine dichotomy rather than two
    unrelated statements. -/
theorem control_hypotheses_exclusive
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hpc : g.pairContract? h = none)
    (hclaim : (g.pairContract? h).isSome = true) : False := by
  rw [hpc] at hclaim; exact absurd hclaim (by simp)

end ScanDecline
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ScanDecline.contractShrBlk?_eq_none_of_mid
#print axioms BorrowCheck.BC.ScanDecline.contractShrBlkContra?_eq_none_of_mid
#print axioms BorrowCheck.BC.ScanDecline.pairContractBlk?_eq_none_of_mid
#print axioms BorrowCheck.BC.ScanDecline.pairContractBlk?_eq_none_of_mid_rightNotBase
#print axioms BorrowCheck.BC.ScanDecline.asLoanCancelBlk?_cons_single_eq_none_rightNotBase
#print axioms BorrowCheck.BC.ScanDecline.asLoanCancelBlk?_cons_single_eq_none
#print axioms BorrowCheck.BC.ScanDecline.asLoanCancelBlk?_wall_eq_none
#print axioms BorrowCheck.BC.ScanDecline.control_pairContractBlk?_claims
#print axioms BorrowCheck.BC.ScanDecline.control_hypotheses_exclusive
end Audit
