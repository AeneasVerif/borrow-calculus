/-
  Scratch.Hole11Fuse — the FUSED `gated_cons_ext` for `Scratch/Assembly.lean`.

  Additive.  ⛔ **STALE AS OF THE PROMOTION — this module IS now in the shipped `BC`
  closure** (`lake build BC`, via `BC/Proofs/Transitivity.lean` →
  `Scratch/Assembly.lean`).  It stays under `Scratch/` and stays registered in
  `Scratch.lean`, so it is now checked by **both** targets; but it is no longer
  "outside the construction", and a change here can redden `lake build BC`.

   No `sorry`, no `axiom`, no `native_decide`.
  ⛔ `GlobalCoverage.lean` and `Assembly.lean` are NOT edited by this file.

  This module fuses the covariant/contravariant/invariant discharge of the
  gated-head case of `Assembly.viewFiresA` into a single citation,
  `gated_cons_ext`, matching the caller's available hypotheses:

      Gen.IsGated g → t.ViewFires hnr.2 hD ctor → t.FlipFree → a.WellFormed D Δ →
      (GenChain.cons g t).ViewFires hnr hD ctor
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGated
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole11
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ChainCombination
import BorrowCheck.BC.Proofs.Transitivity.Scratch.CovBaseResidue
import BorrowCheck.BC.Proofs.Transitivity.Step.BlockCancel

namespace BorrowCheck.BC
namespace Hole11Fuse

open GlobalCoverage
open Coverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — view → input-shape inversions (kill the impossible head-reads) -/

theorem asBox_start {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (hnr : c.NoRefl) (h : (c.asBox? hnr).isSome = true) :
    ∃ τ, a = .box τ := by
  rw [Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w.1, w.2.2.1.down⟩

theorem asTuple_start {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (hnr : c.NoRefl) (h : (c.asTuple? hnr).isSome = true) :
    ∃ σs, a = .tuple σs := by
  rw [Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w.1, w.2.2.1.down⟩

theorem asAdtHeader_start {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : c.asAdtHeader?.isSome = true) :
    (∃ T αs τs, a = .adt T αs τs) ∨ (∃ T n αs τs υs, a = .cons T n αs τs υs) := by
  rw [Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  rcases w.ha with h' | ⟨n, υs, h'⟩
  · exact Or.inl ⟨w.T, w.αs, w.τs, h'⟩
  · exact Or.inr ⟨w.T, n, w.αs, w.τs, υs, h'⟩

theorem asAdtField_start {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (hD : D.WellFormed) (ctor : Nat) (h : (c.asAdtField? hD ctor).isSome = true) :
    (∃ T αs τs, a = .adt T αs τs) ∨ (∃ T n αs τs υs, a = .cons T n αs τs υs) := by
  rw [Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  rcases w.ha with ⟨h', _⟩ | ⟨υs, h', _⟩
  · exact Or.inl ⟨w.T, w.αs, w.τs, h'⟩
  · exact Or.inr ⟨w.T, ctor, w.αs, w.τs, υs, h'⟩

theorem asMutLoan_start {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : c.asMutLoan?.isSome = true) :
    ∃ α τ, a = .mutLoan α τ := by
  rw [Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w.1, w.2.1, w.2.2.2.2.1.down⟩

theorem asShrLoan_start {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : c.asShrLoan?.isSome = true) :
    ∃ α τ, a = .shrLoan α τ := by
  rw [Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w.1, w.2.1, w.2.2.2.2.1.down⟩

theorem asMutBorrow_start {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : c.asMutBorrow?.isSome = true) :
    ∃ α τ_p τ_c, a = .mutBorrow α τ_p τ_c := by
  rw [Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.2.2.2.1.down⟩

theorem asShrBorrow_start {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (h : c.asShrBorrow?.isSome = true) :
    ∃ α τ, a = .shrBorrow α τ := by
  rw [Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w.1, w.2.1, w.2.2.2.2.1.down⟩

theorem asMutLoanDeadLeft_start {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.asMutLoanDeadLeft?.isSome = true) :
    ∃ α τ, a = .mutLoan α τ := by
  rw [Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w.1, w.2.1, w.2.2.2.1.down⟩

theorem asShrLoanDeadLeft_start {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.asShrLoanDeadLeft?.isSome = true) :
    ∃ α τ, a = .shrLoan α τ := by
  rw [Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  exact ⟨w.1, w.2.1, w.2.2.2.1.down⟩

/-! # §4 — ⭐ the BLOCK-AWARE d8 route (drops `noBlock` once `ViewFires`'s 14th
    disjunct is repointed to `asLoanCancelBlk?`)

Verbatim mirrors of `GenChain.asLoanCancel?_isSome_of_pairContract_single/_cons`
(`Step/Loans.lean:3447`,`:3462`) with `pairContract?` → `pairContractBlk?`. -/

theorem asLoanCancelBlk?_isSome_of_pairContractBlk?_single {p : Variance}
    {a m b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hgh : (g.pairContractBlk? h).isSome = true) :
    (GenChain.asLoanCancelBlk? (GenChain.cons g (GenChain.single h))).isSome
      = true := by
  simp only [GenChain.asLoanCancelBlk?]
  cases hs : g.pairStep? h with
  | some r => rfl
  | none =>
      cases hcn : g.pairContractBlk? h with
      | none => rw [hcn] at hgh; exact absurd hgh (by simp)
      | some r => rfl

theorem asLoanCancelBlk?_isSome_of_pairContractBlk?_cons {p : Variance}
    {a m m' b : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m m')
    (t : GenChain D Δ Γ p m' b) (hgh : (g.pairContractBlk? h).isSome = true) :
    (GenChain.asLoanCancelBlk? (GenChain.cons g (GenChain.cons h t))).isSome
      = true := by
  simp only [GenChain.asLoanCancelBlk?]
  cases hs : g.pairStep? h with
  | some r => rfl
  | none =>
      cases hcn : g.pairContractBlk? h with
      | none => rw [hcn] at hgh; exact absurd hgh (by simp)
      | some r => rfl

/-- ✅ **The `shrBorrowDeadRight` gate contracts (block-aware) with a
    shared-borrow *block*.**  `Gen.contractShrBlk?` binds `h.asShrBorrowF?`
    before it inspects `g`, so it holds of an **abstract** block head (through
    one `flip` too) — no per-shape casing, no `subst`/`declSub` exclusion, no
    `noBlock`. -/
theorem contractShrBlk?_isSome_gate
    {w τ_p : Value} {α : Option Lifetime} {m b : Value}
    (hvm : m = .shrBorrow α τ_p) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false w) (hc : Compat D w (.shrBorrow α τ_p))
    (head : Gen D Δ Γ .covariant m b) (hD : D.WellFormed)
    (hwa : (w : Value).WellFormed D Δ) (hpos : 0 < head.declSize)
    (hbb : head.asShrBorrowF?.isSome = true) :
    (Gen.contractShrBlk? hD hwa
      (Gen.base (Γ := Γ) (p := .covariant)
        (SubtypeVT.covariant (SubtypeT.shrBorrowDeadRight (v₀ := w) hvm hd hf hc)))
      head).isSome = true := by
  simp only [Gen.contractShrBlk?]
  rw [dif_pos hpos]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hbb
  obtain ⟨α', τ_a, β, τ_b, ⟨hm⟩, hb', hlc, hss⟩ := v
  rw [hv]
  simp only [Option.bind_some]
  subst hvm
  injection hm with hαe hτe
  subst hαe; subst hτe
  rfl

/-! # §2 — covariant gated head -/

/-- d5 productive: a `mutLoanRight` gate head followed by a `mutLoan`-comparison
    tail makes the chain's `asMutLoanRight?` fire (via the row-3 shift). -/
theorem asMutLoanRight?_isSome_cons_gate_mutLoanTail {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (hg : g.asMutLoanRightLast?.isSome = true)
    (ht : t.asMutLoan?.isSome = true) :
    (GenChain.cons g t).asMutLoanRight?.isSome = true := by
  simp only [GenChain.asMutLoanRight?]
  cases hc : t.asMutLoanRight? with
  | some w => rfl
  | none =>
      cases hcg : g.asMutLoanRightLast? with
      | none => rw [hcg] at hg; exact absurd hg (by simp)
      | some wg =>
          cases hct : t.asMutLoan? with
          | none => rw [hct] at ht; exact absurd ht (by simp)
          | some wt => rfl

/-- ✅ **A covariant, `FlipFree`, `NoRefl` head read by the mutable-borrow block
    view is a covariant `base` `Subtype-MutableBorrow` comparison.**  The flip
    head that would otherwise slip through (the counterexample's tail) is
    excluded by `pushFlip? = none`. -/
theorem head_covBase_mutBorrow {p : Variance} {a b : Value} (hp : p = .covariant)
    (h : Gen D Δ Γ p a b) (hb : h.asMutBorrowB?.isSome = true)
    (hff : h.pushFlip? = none) (hnr : h.isRefl? = none) :
    h.IsCovBase ∧ h.cls? = some (Cls.cmp Fam.mutBorrow) := by
  cases h with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?])
  | both _ _ => exact absurd hp (by decide)
  | flip g0 =>
      cases g0 with
      | base h0 =>
          exact absurd hff (Coverage.Gen.pushFlip?_flip_base_ne_none
            (Gen.isRefl?_of_flip_eq_none hnr))
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?])
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?])
      | flip _ =>
          exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?])
      | both _ _ =>
          exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?])
  | base h0 =>
      cases h0 with
      | contravariant _ => exact absurd hp (by decide)
      | invariant _ _ => exact absurd hp (by decide)
      | covariant g0 =>
          cases g0 with
          | mutBorrow _ _ _ _ _ => exact ⟨trivial, rfl⟩
          | refl _ => exact absurd hnr (by simp [Gen.isRefl?])
          | box _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | tuple _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | mutLoan _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | shrLoan _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | shrBorrow _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | bot _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | mutBorrowDeadRight _ _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | shrBorrowDeadRight _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | mutLoanDeadLeft _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | shrLoanDeadLeft _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | mutLoanRight _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | mutLoanSame _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | shrLoanRight _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | adt _ _ _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | cons _ _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | consAdt _ _ _ _ _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])
          | adtStruct _ _ _ _ _ _ _ _ => exact absurd hb (by simp [Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, SubtypeVT.descMutBorrow?])

/-- Head extraction: a chain whose `asMutBorrow?` fires has a head read by the
    mutable-borrow block view. -/
theorem head_asMutBorrowB_of_chain {p : Variance} {a m b : Value}
    (h : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (ht : (GenChain.cons h t).asMutBorrow?.isSome = true) :
    h.asMutBorrowB?.isSome = true := by
  cases hw : h.asMutBorrowB? with
  | some w => rfl
  | none => simp [GenChain.asMutBorrow?, hw] at ht

theorem head_asMutBorrowB_of_single {p : Variance} {a b : Value}
    (h : Gen D Δ Γ p a b) (ht : (GenChain.single h).asMutBorrow?.isSome = true) :
    h.asMutBorrowB?.isSome = true := by
  cases hw : h.asMutBorrowB? with
  | some w => rfl
  | none => simp [GenChain.asMutBorrow?, hw] at ht

/-- ✅ d7 productive: a `mutBorrowDeadRight` (or `bot`/`shrBorrowDeadRight`) gate
    head whose tail is a mutable-borrow comparison contracts into `asLoanCancel?`. -/
theorem loanCancel_gate_mutBorrowTail {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (hgb : g.IsCovBase)
    (hgc : g.cls? = some Cls.gate) (hwa : a.WellFormed D Δ) (hD : D.WellFormed)
    (t : GenChain D Δ Γ .covariant m b)
    (ht : t.asMutBorrow?.isSome = true) (hff : t.FlipFree) (hnrt : t.NoRefl) :
    (GenChain.cons g t).asLoanCancel?.isSome = true := by
  cases t with
  | single h =>
      obtain ⟨hhcb, hhcls⟩ :=
        head_covBase_mutBorrow rfl h (head_asMutBorrowB_of_single h ht) hff hnrt
      exact GenChain.asLoanCancel?_isSome_of_pairContract_single g h
        (Coverage.Gen.pairContract?_isSome_of_gate_cmp hD hwa g h hgb hhcb hgc
          (Or.inl hhcls))
  | cons h rest =>
      obtain ⟨hhcb, hhcls⟩ :=
        head_covBase_mutBorrow rfl h (head_asMutBorrowB_of_chain h rest ht)
          hff.1 hnrt.1
      exact GenChain.asLoanCancel?_isSome_of_pairContract_cons g h rest
        (Coverage.Gen.pairContract?_isSome_of_gate_cmp hD hwa g h hgb hhcb hgc
          (Or.inl hhcls))

/-! ## d8 — shared-borrow mirror of d7 -/

/-- At any non-invariant polarity the shared-borrow block view and its `F`-view
    agree (they differ only on `Gen.both`, which is invariant). -/
theorem asShrBorrowB?_eq_asShrBorrowF? {p : Variance} {a b : Value}
    (hp : p ≠ .invariant) (h : Gen D Δ Γ p a b) :
    h.asShrBorrowB? = h.asShrBorrowF? := by
  cases h with
  | base _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => exact absurd rfl hp

/-- `pairContractBlk?` fires whenever the block canceller `contractShrBlk?` does. -/
theorem pairContractBlk?_isSome_of_contractShrBlk? {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ)
    (hcs : (Gen.contractShrBlk? hD hwa g h).isSome = true) :
    (g.pairContractBlk? h).isSome = true := by
  simp only [Gen.pairContractBlk?]
  cases hpc : g.pairContract? h with
  | some r => rfl
  | none =>
      -- ⭐ laneShr: `pairContractBlk?` now tries `contractShrBlk?` first and
      -- `contractShrBlkContra?` only on its `none` branch, so the covariant row
      -- firing still forces the whole view — via `Option.orElse` rather than
      -- directly.
      rw [dif_pos (show D.WellFormed ∧ a.WellFormed D Δ from ⟨hD, hwa⟩),
        Option.isSome_map]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hcs
      simp [hr]

/-- ✅ **A covariant, `FlipFree`, `NoRefl` head read by the shared-borrow view is
    a covariant `base` `Subtype-SharedBorrow` comparison — provided it is not a
    block** (`declSize = 0`).  The `declSize = 0` guard excludes `subst` /
    `declSub` / `flip (subst …)` (all have positive `declSize`); `flip (base …)`
    is excluded by `pushFlip? = none`. -/
theorem head_covBase_shrBorrow_dz {p : Variance} {a b : Value} (hp : p = .covariant)
    (h : Gen D Δ Γ p a b) (hb : h.asShrBorrowB?.isSome = true)
    (hff : h.pushFlip? = none) (hnr : h.isRefl? = none) (hdz : h.declSize = 0) :
    h.IsCovBase ∧ h.cls? = some (Cls.cmp Fam.shrBorrow) := by
  cases h with
  | subst _ σ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hdz (by cases σ <;> simp [Gen.declSize])
  | declSub _ σc _ _ _ _ _ _ _ _ _ _ _ => exact absurd hdz (by cases σc <;> simp [Gen.declSize])
  | both _ _ => exact absurd hp (by decide)
  | flip g0 =>
      cases g0 with
      | base h0 =>
          exact absurd hff (Coverage.Gen.pushFlip?_flip_base_ne_none
            (Gen.isRefl?_of_flip_eq_none hnr))
      | subst _ σ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hdz (by cases σ <;> simp [Gen.declSize])
      | declSub _ σc _ _ _ _ _ _ _ _ _ _ _ => exact absurd hdz (by cases σc <;> simp [Gen.declSize])
      | flip _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?])
      | both _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?])
  | base h0 =>
      cases h0 with
      | contravariant _ => exact absurd hp (by decide)
      | invariant _ _ => exact absurd hp (by decide)
      | covariant g0 =>
          cases g0 with
          | shrBorrow _ _ _ _ => exact ⟨trivial, rfl⟩
          | refl _ => exact absurd hnr (by simp [Gen.isRefl?])
          | box _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | tuple _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | mutLoan _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | shrLoan _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | mutBorrow _ _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | bot _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | mutBorrowDeadRight _ _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | shrBorrowDeadRight _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | mutLoanDeadLeft _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | shrLoanDeadLeft _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | mutLoanRight _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | mutLoanSame _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | shrLoanRight _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | adt _ _ _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | cons _ _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | consAdt _ _ _ _ _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])
          | adtStruct _ _ _ _ _ _ _ _ => exact absurd hb (by simp [Gen.asShrBorrowB?, Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, SubtypeVT.descShrBorrow?])

/-- ✅✅ **`pairContractBlk?` fires for a `shrBorrowDeadRight` gate against any
    `FlipFree`, `NoRefl` shared-borrow head — base *or* block (incl. `flip(subst)`).**
    Base heads (`declSize = 0`) contract via the shipped `pairContract?`; blocks
    (`declSize > 0`) via `contractShrBlk?` (reading through one `flip`). -/
theorem pairContractBlk?_isSome_gate_shrBorrow
    {w τ_p : Value} {α : Option Lifetime} {m b : Value}
    (hvm : m = .shrBorrow α τ_p) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false w) (hc : Compat D w (.shrBorrow α τ_p))
    (head : Gen D Δ Γ .covariant m b) (hD : D.WellFormed)
    (hwa : (w : Value).WellFormed D Δ)
    (hb : head.asShrBorrowB?.isSome = true)
    (hff : head.pushFlip? = none) (hnr : head.isRefl? = none) :
    ((Gen.base (Γ := Γ) (p := .covariant)
        (SubtypeVT.covariant (SubtypeT.shrBorrowDeadRight (v₀ := w) hvm hd hf hc))
      : Gen D Δ Γ .covariant w m).pairContractBlk? head).isSome = true := by
  by_cases hdz : 0 < head.declSize
  · -- block head: `contractShrBlk?`
    have hbf : head.asShrBorrowF?.isSome = true := by
      rwa [asShrBorrowB?_eq_asShrBorrowF? (by decide) head] at hb
    exact pairContractBlk?_isSome_of_contractShrBlk? _ head hD hwa
      (contractShrBlk?_isSome_gate hvm hd hf hc head hD hwa hdz hbf)
  · -- base head: shipped `pairContract?`
    obtain ⟨hhcb, hhcls⟩ :=
      head_covBase_shrBorrow_dz rfl head hb hff hnr (by omega)
    refine Gen.pairContractBlk?_isSome_of_pairContract? _ head ?_
    have hgc : (Gen.base (Γ := Γ) (p := .covariant)
        (SubtypeVT.covariant (SubtypeT.shrBorrowDeadRight (v₀ := w) hvm hd hf hc))).cls?
        = some Cls.gate := by cases hvm; rfl
    exact Coverage.Gen.pairContract?_isSome_of_gate_cmp hD hwa _ head trivial hhcb
      hgc (Or.inr hhcls)

/-- ✅✅ **d8, block-aware — no `noBlock` hypothesis.**  A `shrBorrowDeadRight`
    gate head whose `FlipFree` tail fires `asShrBorrow?` contracts into
    `asLoanCancelBlk?`, whatever the shared-borrow head is (base, `subst` block,
    or `flip (subst)` block). -/
theorem head_asShrBorrowB_of_chain {p : Variance} {a m b : Value}
    (h : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (ht : (GenChain.cons h t).asShrBorrow?.isSome = true) :
    h.asShrBorrowB?.isSome = true := by
  cases hw : h.asShrBorrowB? with
  | some w => rfl
  | none => simp [GenChain.asShrBorrow?, hw] at ht

theorem head_asShrBorrowB_of_single {p : Variance} {a b : Value}
    (h : Gen D Δ Γ p a b) (ht : (GenChain.single h).asShrBorrow?.isSome = true) :
    h.asShrBorrowB?.isSome = true := by
  cases hw : h.asShrBorrowB? with
  | some w => rfl
  | none => simp [GenChain.asShrBorrow?, hw] at ht

theorem loanCancelBlk_gate_shrBorrowTail
    {w τ_p : Value} {α : Option Lifetime} {m b : Value}
    (hvm : m = .shrBorrow α τ_p) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false w) (hc : Compat D w (.shrBorrow α τ_p))
    (hD : D.WellFormed) (hwa : (w : Value).WellFormed D Δ)
    (t : GenChain D Δ Γ .covariant m b)
    (ht : t.asShrBorrow?.isSome = true) (hff : t.FlipFree) (hnrt : t.NoRefl) :
    (GenChain.cons
      (Gen.base (Γ := Γ) (p := .covariant)
        (SubtypeVT.covariant (SubtypeT.shrBorrowDeadRight (v₀ := w) hvm hd hf hc)))
      t).asLoanCancelBlk?.isSome = true := by
  cases t with
  | single h =>
      exact asLoanCancelBlk?_isSome_of_pairContractBlk?_single _ h
        (pairContractBlk?_isSome_gate_shrBorrow hvm hd hf hc h hD hwa
          (head_asShrBorrowB_of_single h ht) hff hnrt)
  | cons h rest =>
      exact asLoanCancelBlk?_isSome_of_pairContractBlk?_cons _ h rest
        (pairContractBlk?_isSome_gate_shrBorrow hvm hd hf hc h hD hwa
          (head_asShrBorrowB_of_chain h rest ht) hff.1 hnrt.1)

/-! ## d11 — mutLoanRight gate followed by a mutLoanDeadLeft elimination -/

theorem head_covBase_elim {p : Variance} {a b : Value} (hp : p = .covariant)
    (h : Gen D Δ Γ p a b) (hh : h.asMutLoanDeadLeftFirst?.isSome = true) :
    h.IsCovBase ∧ h.cls? = some Cls.elim := by
  cases h with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?])
  | flip _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?])
  | both _ _ => exact absurd hp (by decide)
  | base h0 =>
      cases h0 with
      | contravariant _ => exact absurd hp (by decide)
      | invariant _ _ => exact absurd hp (by decide)
      | covariant g0 =>
          cases g0 with
          | mutLoanDeadLeft _ _ _ _ => exact ⟨trivial, rfl⟩
          | refl _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | box _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | tuple _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | mutLoan _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | shrLoan _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | mutBorrow _ _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | shrBorrow _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | bot _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | mutBorrowDeadRight _ _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | shrBorrowDeadRight _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | shrLoanDeadLeft _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | mutLoanRight _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | mutLoanSame _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | shrLoanRight _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | adt _ _ _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | cons _ _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | consAdt _ _ _ _ _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])
          | adtStruct _ _ _ _ _ _ _ _ => exact absurd hh (by simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?])

theorem head_elim_of_chain {p : Variance} {a m b : Value}
    (h : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (ht : (GenChain.cons h t).asMutLoanDeadLeft?.isSome = true) :
    h.asMutLoanDeadLeftFirst?.isSome = true := by
  cases hw : h.asMutLoanDeadLeftFirst? with
  | some w => rfl
  | none => simp [GenChain.asMutLoanDeadLeft?, hw] at ht

theorem head_elim_of_single {p : Variance} {a b : Value}
    (h : Gen D Δ Γ p a b) (ht : (GenChain.single h).asMutLoanDeadLeft?.isSome = true) :
    h.asMutLoanDeadLeftFirst?.isSome = true := by
  cases hw : h.asMutLoanDeadLeftFirst? with
  | some w => rfl
  | none => simp [GenChain.asMutLoanDeadLeft?, hw] at ht

/-- ✅ d11 productive: a `mutLoanRight` gate head followed by a `mutLoanDeadLeft`
    elimination admits a local step, so `asLoanCancel?` fires. -/
theorem loanCancel_gate_elimTail {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (hgb : g.IsCovBase)
    (hgr : g.cls? = some Cls.gateR) (hgnr : g.isRefl? = none)
    (t : GenChain D Δ Γ .covariant m b)
    (ht : t.asMutLoanDeadLeft?.isSome = true) :
    (GenChain.cons g t).asLoanCancel?.isSome = true := by
  cases t with
  | single h =>
      obtain ⟨hhcb, hhcls⟩ := head_covBase_elim rfl h (head_elim_of_single h ht)
      rcases Coverage.pred_of_elim_pairStep g h hgnr hgb hhcb hhcls with hs | hs
      · exact GenChain.asLoanCancel?_isSome_of_pairStep_single g h hs
      · exact absurd (hgr.symm.trans hs) (by simp)
  | cons h rest =>
      obtain ⟨hhcb, hhcls⟩ := head_covBase_elim rfl h (head_elim_of_chain h rest ht)
      rcases Coverage.pred_of_elim_pairStep g h hgnr hgb hhcb hhcls with hs | hs
      · exact GenChain.asLoanCancel?_isSome_of_pairStep_cons g h rest hs
      · exact absurd (hgr.symm.trans hs) (by simp)

theorem gated_cons_ext_cov {p : Variance} {a m b : Value} (hp : p = .covariant)
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hg : Gen.IsGated g)
    (hvt : t.ViewFires hnr.2 hD ctor)
    (hff : t.FlipFree)
    (hwa : a.WellFormed D Δ) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  cases g with
  | base h =>
      cases h with
      | contravariant _ => exact absurd hp (by decide)
      | invariant _ _ => exact absurd hp (by decide)
      | covariant hsub =>
          cases hsub with
          | refl => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | mutBorrow => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | shrBorrow => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | mutLoan => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | shrLoan => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | box => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | tuple => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | mutLoanDeadLeft => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | shrLoanDeadLeft => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | mutLoanSame => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | shrLoanRight => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | adt => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | cons => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | consAdt => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | adtStruct => rcases hg with h | h | h | h <;> exact Bool.noConfusion h
          | bot hv hv' hfb hc =>
              rcases hvt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
              · obtain ⟨τ, heq⟩ := asBox_start t hnr.2 h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨σs, heq⟩ := asTuple_start t hnr.2 h
                exact absurd (hv' ▸ heq) (by simp)
              · rcases asAdtHeader_start t h with ⟨T, αs, τs, heq⟩ | ⟨T, n, αs, τs, υs, heq⟩ <;>
                  exact absurd (hv' ▸ heq) (by simp)
              · rcases asAdtField_start t hD ctor h with ⟨T, αs, τs, heq⟩ | ⟨T, n, αs, τs, υs, heq⟩ <;>
                  exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asMutLoan_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asShrLoan_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τp, τc, heq⟩ := asMutBorrow_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asShrBorrow_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr (Or.inl h)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr (Or.inr (Or.inl h))
              · obtain ⟨α, τ, heq⟩ := asMutLoanDeadLeft_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asShrLoanDeadLeft_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inl h)))
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inr (Or.inr h))))
          | mutBorrowDeadRight hv' hdead hfb hpc hc =>
              rcases hvt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
              · obtain ⟨τ, heq⟩ := asBox_start t hnr.2 h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨σs, heq⟩ := asTuple_start t hnr.2 h
                exact absurd (hv' ▸ heq) (by simp)
              · rcases asAdtHeader_start t h with ⟨T, αs, τs, heq⟩ | ⟨T, n, αs, τs, υs, heq⟩ <;>
                  exact absurd (hv' ▸ heq) (by simp)
              · rcases asAdtField_start t hD ctor h with ⟨T, αs, τs, heq⟩ | ⟨T, n, αs, τs, υs, heq⟩ <;>
                  exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asMutLoan_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asShrLoan_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · refine HoleGated.viewFires_of_loanCancel hnr hD ctor ?_
                exact loanCancel_gate_mutBorrowTail
                  (Gen.base (SubtypeVT.covariant
                    (SubtypeT.mutBorrowDeadRight hv' hdead hfb hpc hc)))
                  trivial rfl hwa hD t h hff hnr.2
              · obtain ⟨α, τ, heq⟩ := asShrBorrow_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr (Or.inl h)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr (Or.inr (Or.inl h))
              · obtain ⟨α, τ, heq⟩ := asMutLoanDeadLeft_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asShrLoanDeadLeft_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inl h)))
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inr (Or.inr h))))
          | shrBorrowDeadRight hv' hdead hfb hc =>
              rcases hvt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
              · obtain ⟨τ, heq⟩ := asBox_start t hnr.2 h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨σs, heq⟩ := asTuple_start t hnr.2 h
                exact absurd (hv' ▸ heq) (by simp)
              · rcases asAdtHeader_start t h with ⟨T, αs, τs, heq⟩ | ⟨T, n, αs, τs, υs, heq⟩ <;>
                  exact absurd (hv' ▸ heq) (by simp)
              · rcases asAdtField_start t hD ctor h with ⟨T, αs, τs, heq⟩ | ⟨T, n, αs, τs, υs, heq⟩ <;>
                  exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asMutLoan_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asShrLoan_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τp, τc, heq⟩ := asMutBorrow_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · exact HoleGated.viewFires_of_loanCancelBlk hnr hD ctor
                  (loanCancelBlk_gate_shrBorrowTail hv' hdead hfb hc hD hwa t h
                    hff hnr.2)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr (Or.inl h)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr (Or.inr (Or.inl h))
              · obtain ⟨α, τ, heq⟩ := asMutLoanDeadLeft_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asShrLoanDeadLeft_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inl h)))
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inr (Or.inr h))))
          | mutLoanRight hv hv' hsub hfrg =>
              rcases hvt with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
              · obtain ⟨τ, heq⟩ := asBox_start t hnr.2 h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨σs, heq⟩ := asTuple_start t hnr.2 h
                exact absurd (hv' ▸ heq) (by simp)
              · rcases asAdtHeader_start t h with ⟨T, αs, τs, heq⟩ | ⟨T, n, αs, τs, υs, heq⟩ <;>
                  exact absurd (hv' ▸ heq) (by simp)
              · rcases asAdtField_start t hD ctor h with ⟨T, αs, τs, heq⟩ | ⟨T, n, αs, τs, υs, heq⟩ <;>
                  exact absurd (hv' ▸ heq) (by simp)
              · refine HoleGated.viewFires_of_mutLoanRight hnr hD ctor ?_
                exact asMutLoanRight?_isSome_cons_gate_mutLoanTail _ t
                  (Gen.asMutLoanRightLast?_isSome_mutLoanRight hv hv' hsub hfrg) h
              · obtain ⟨α, τ, heq⟩ := asShrLoan_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τp, τc, heq⟩ := asMutBorrow_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · obtain ⟨α, τ, heq⟩ := asShrBorrow_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr (Or.inl h)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr (Or.inr (Or.inl h))
              · refine HoleGated.viewFires_of_loanCancel hnr hD ctor ?_
                exact loanCancel_gate_elimTail
                  (Gen.base (SubtypeVT.covariant
                    (SubtypeT.mutLoanRight hv hv' hsub hfrg)))
                  trivial rfl rfl t h
              · obtain ⟨α, τ, heq⟩ := asShrLoanDeadLeft_start t h
                exact absurd (hv' ▸ heq) (by simp)
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inl h)))
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Hole11.gated_cons_cov_tail_recursive _ t hD ctor hnr
                  (Or.inr (Or.inr (Or.inr (Or.inr h))))
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hg with h | h | h | h <;> exact Bool.noConfusion h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hg with h | h | h | h <;> exact Bool.noConfusion h
  | flip _ =>
      rcases hg with h | h | h | h <;> exact Bool.noConfusion h
  | both _ _ =>
      rcases hg with h | h | h | h <;> exact Bool.noConfusion h

/-! # §3 — the fused, polarity-general citation for `Assembly.viewFiresA` -/

/-- ✅✅ **The fused gated-head extension lemma.**  Replaces
    `Assembly.viewFiresA`'s `exact gated_cons g t hD ctor hnr hgt` with a single
    citation, covering all three polarities:

    * `contravariant` — the marker reads the head, `HoleGated.gated_cons_contra`;
    * `invariant` — `Gen.IsGated` is unsatisfiable, `Hole11.inv_not_isGated`;
    * `covariant` — the real work: cases the gate to `mutLoanRight` / `bot` /
      `mutBorrowDeadRight` / `shrBorrowDeadRight`, then cases the tail's fired
      view into impossible head-reads (endpoint clash with the gate output),
      recursive tails (`Hole11.gated_cons_cov_tail_recursive`), and the
      productive head-reads (shift/contract into `asMutLoanRight?` /
      `asLoanCancelBlk?`).

    ✅ **Exactly the four caller-suppliable hypotheses** — no `noBlock`.  The
    `shrBorrowDeadRight` gate + shared-borrow tail case (d8) contracts through
    the block-aware `Gen.contractShrBlk?` (flip arm) into `asLoanCancelBlk?`
    (`ViewFires`' repointed 14th disjunct), so `subst` and `flip (subst)`
    shared-borrow blocks are *served*, not excluded. -/
theorem gated_cons_ext {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hg : Gen.IsGated g)
    (hvt : t.ViewFires hnr.2 hD ctor)
    (hff : t.FlipFree)
    (hwa : a.WellFormed D Δ) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  match p, g, t, hnr, hff, hwa, hg, hvt with
  | .covariant, g, t, hnr, hff, hwa, hg, hvt =>
      exact gated_cons_ext_cov rfl g t hD ctor hnr hg hvt hff hwa
  | .contravariant, g, t, hnr, _, _, hg, _ =>
      exact HoleGated.gated_cons_contra g t hD ctor hnr hg
  | .invariant, g, _, _, _, _, hg, _ =>
      exact absurd hg (Hole11.inv_not_isGated rfl g)

end Hole11Fuse
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Hole11Fuse.gated_cons_ext
#print axioms BorrowCheck.BC.Hole11Fuse.gated_cons_ext_cov
#print axioms BorrowCheck.BC.Hole11Fuse.head_covBase_mutBorrow
#print axioms BorrowCheck.BC.Hole11Fuse.head_covBase_shrBorrow_dz
#print axioms BorrowCheck.BC.Hole11Fuse.head_covBase_elim
#print axioms BorrowCheck.BC.Hole11Fuse.loanCancel_gate_mutBorrowTail
#print axioms BorrowCheck.BC.Hole11Fuse.loanCancelBlk_gate_shrBorrowTail
#print axioms BorrowCheck.BC.Hole11Fuse.loanCancel_gate_elimTail
end Audit
