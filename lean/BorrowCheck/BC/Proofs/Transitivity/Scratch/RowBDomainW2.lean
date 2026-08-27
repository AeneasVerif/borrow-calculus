import BorrowCheck.BC.Proofs.Transitivity.Scratch.MissingArmMutLoanRight
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1RowBReroute
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockRepair
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Empty

/-! # ⚠⚠ IS `chainW2` INSIDE ROW B's DOMAIN?  — the question that decides Item 2

`Block1RowBReroute` §4 closes row B conditionally on two parameters, of which the
second is

> **N2** `CovariantUnfoldLoanCancel` — on row B's states whose normalisation
> **has** an unfold node, `GenChain.asLoanCancelBlk?`'s chain view fires.

laneDemand (`-w3`) machine-checked that `GenChain.asLoanCancelBlk?` **declines on
`chainW2` with the guard DISCHARGED**.  ⇒ if `chainW2` satisfies N2's antecedents,
**N2 is false** and the closer stands on a refuted parameter.

Row B's domain, read off `Block1RowBReroute.CovariantUnfoldLoanCancel`, is four
conjuncts.  ⭐ **All four read `s.w.1` (or a `Normalised` certificate of it) and
none reads `s.recur`**, so all four are evaluable on the chain alone — which is
what makes this decidable at all, since `AdmittedState` cannot be inhabited
(`recur : ComposeRec` is circular).

| conjunct | source |
|---|---|
| `Block1Empty.blockView s` | `= s.w.1.AllElemViewQ s.w.2.2.2.1` |
| `¬ s.GateBlockR` | `= ¬ s.w.1.GateBlockCov`, and at covariant that is `¬ s.w.1.AnyGate` (`GenChain.gateBlockCov_covariant`, `Iff.rfl`) |
| `¬ s.w.1.HeadIsLoanIntroP` | Addendum 32, live |
| `¬ RowBNoUnfold s.w.1` | `s.w.1.nodes ≠ []` |

⚠ `s.p = .covariant` is the fifth, and `chainW2` is covariant by construction.
-/

namespace BorrowCheck.BC
namespace RowBDomainW2

open GateBridge2 GateBridge2.LaneGate

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the four conjuncts, on the chain -/

/-- ⭐ **Conjunct 2** — `¬ AnyGate`, i.e. `¬ GateBlockR` at covariant.
    Neither element is a forget gate: `Gen.asForgetGate?`'s three rules all fix
    the element's **right** endpoint (`.bot` / `.mutBorrow` / `.shrBorrow`), and
    ours are `.adt` and `.mutLoan`.

    ⭐ Proved here in live rather than imported: laneFR2's
    `LaneFRRowB.chainW2_not_anyGate` lives in `-w5`. -/
theorem chainW2_not_anyGate :
    ¬ (chainW2 (Δ := Δ) (Γ := Γ)).AnyGate := by
  intro h
  simp only [chainW2, GenChain.AnyGate,
    show (genW (Δ := Δ) (Γ := Γ)).asForgetGate? = none from rfl,
    show (genMLRW (Δ := Δ) (Γ := Γ)).asForgetGate? = none from rfl] at h
  exact absurd h (by simp)

/-- ⭐ …stated at the predicate row B's consumer actually names. -/
theorem chainW2_not_gateBlockCov :
    ¬ (chainW2 (Δ := Δ) (Γ := Γ)).GateBlockCov :=
  fun h => chainW2_not_anyGate
    ((GenChain.gateBlockCov_covariant (chainW2 (Δ := Δ) (Γ := Γ))).mp h)

/-- ⭐ **Conjunct 1** — every element is read by a shipped element view.
    `genW` (a `Subtype-Cons-Adt`) is read by `Gen.asAdtHeader?`; `genMLRW`
    (a `Subtype-MutableLoan-Right`) by `Gen.asMutLoanRightLast?`. -/
theorem chainW2_allElemViewQ :
    (chainW2 (Δ := Δ) (Γ := Γ)).AllElemViewQ chainW2_noRefl := by
  refine ⟨Or.inl ?_, Or.inl ?_⟩
  case refine_1 =>
    exact Or.inr (Or.inr (Or.inl rfl))
  case refine_2 =>
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))
    exact Gen.asMutLoanRightLast?_isSome_mutLoanRight rfl rfl _ _

/-- ⭐ **Conjunct 4** — the normalisation carries an unfold node, so
    `RowBNoUnfold` fails.  `SubtypeTNodes` tags `Subtype-Cons-Adt` as an unfold.

    ⭐ Proved here in live rather than imported: laneFR2's `chainW2_not_noUnfold`
    lives in `-w5`, and Addendum 33 could only take it as a hypothesis. -/
theorem chainW2_not_rowBNoUnfold :
    ¬ Block1RowBReroute.RowBNoUnfold (chainW2 (Δ := Δ) (Γ := Γ)) := by
  intro h
  simp [Block1RowBReroute.RowBNoUnfold, chainW2, GenChain.nodes, Gen.nodes,
    SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel, ForgettableT.skel, genW, gW,
    genMLRW, gMLRW, hfmTrueW, DerivSkel.nodes, SubTag.isUnfold, listUpTo] at h

/-! ## §2 — ⛔⛔ THE VERDICT, AT CHAIN LEVEL -/

/-- ⛔⛔ **`chainW2` MEETS EVERY CHAIN-LEVEL ANTECEDENT OF ROW B's UNFOLD HALF.**

    Conjunct 3 (`¬ HeadIsLoanIntroP`) is Addendum 32's
    `Block1RowBReroute.chainW2_not_headIsLoanIntroP`.

    ⇒ combined with laneDemand's `-w3` result that `GenChain.asLoanCancelBlk?`
    declines on this very chain **with the guard discharged**, the parameter
    `Block1RowBReroute.CovariantUnfoldLoanCancel` is **refuted at chain level**.

    ⚠ **A state-level refutation remains unavailable**, for the standing reason:
    `AdmittedState.recur : ComposeRec` is circular, so no counterexample *state*
    can be built.  This is the fifth time that boundary has been the stopping
    point.  ⇒ the honest verdict is *"refuted at chain level"*, ⛔ not *"N2 is
    false"* as a closed statement. -/
theorem chainW2_meets_rowB_unfold_antecedents :
    (chainW2 (Δ := Δ) (Γ := Γ)).AllElemViewQ chainW2_noRefl
      ∧ ¬ (chainW2 (Δ := Δ) (Γ := Γ)).GateBlockCov
      ∧ ¬ (chainW2 (Δ := Δ) (Γ := Γ)).HeadIsLoanIntroP
      ∧ ¬ Block1RowBReroute.RowBNoUnfold (chainW2 (Δ := Δ) (Γ := Γ)) :=
  ⟨chainW2_allElemViewQ, chainW2_not_gateBlockCov,
   Block1RowBReroute.chainW2_not_headIsLoanIntroP, chainW2_not_rowBNoUnfold⟩

/-! ## §3 — ⛔⛔ THE REFUTATION, CONDITIONAL ON ONE CROSS-TREE FACT

laneDemand's `-w3` result — `GenChain.asLoanCancelBlk?` declines on `chainW2`
with the `pairContract` guard **discharged** — is carried below as a
**hypothesis**, ⛔ not re-proved and ⛔ not assumed: `-w3`'s
`Scratch/RowBCaseSplitProbe.lean` is not in live's cone, and *"same name in two
trees"* has been wrong twice this session. -/

/-- ⛔⛔ **ROW B's UNFOLD HALF IS REFUTED AT CHAIN LEVEL.**

    Every chain-level antecedent of `Block1RowBReroute.CovariantUnfoldLoanCancel`
    holds of `chainW2`, and its conclusion fails there.

    ⚠ **What this is not**: a refutation of `CovariantUnfoldLoanCancel` *as
    stated*, which quantifies over `AdmittedState`.  ⛔ No counterexample **state**
    can be built, because `AdmittedState.recur : ComposeRec` is circular — the
    fifth time this boundary has been the stopping point.  ⇒ the verdict is
    **"refuted at chain level"**, and the residual gap is exactly *"is there an
    admitted state whose normalisation is this chain?"* -/
theorem chainW2_refutes_rowB_unfold_half
    (hcancel : GenChain.asLoanCancelBlk? (chainW2 (Δ := Δ) (Γ := Γ)) = none) :
    ((chainW2 (Δ := Δ) (Γ := Γ)).AllElemViewQ chainW2_noRefl
        ∧ ¬ (chainW2 (Δ := Δ) (Γ := Γ)).GateBlockCov
        ∧ ¬ (chainW2 (Δ := Δ) (Γ := Γ)).HeadIsLoanIntroP
        ∧ ¬ Block1RowBReroute.RowBNoUnfold (chainW2 (Δ := Δ) (Γ := Γ)))
      ∧ (GenChain.asLoanCancelBlk? (chainW2 (Δ := Δ) (Γ := Γ))).isSome ≠ true := by
  refine ⟨chainW2_meets_rowB_unfold_antecedents, ?_⟩
  rw [hcancel]
  simp

end RowBDomainW2
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.RowBDomainW2.chainW2_not_anyGate
#print axioms BorrowCheck.BC.RowBDomainW2.chainW2_allElemViewQ
#print axioms BorrowCheck.BC.RowBDomainW2.chainW2_not_rowBNoUnfold
#print axioms BorrowCheck.BC.RowBDomainW2.chainW2_meets_rowB_unfold_antecedents
#print axioms BorrowCheck.BC.RowBDomainW2.chainW2_refutes_rowB_unfold_half
end Audit

namespace BorrowCheck.BC
namespace RowBDomainW2

open GateBridge2 GateBridge2.LaneGate

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §4 — ⭐⭐ THE CROSS-TREE HYPOTHESIS, DISCHARGED **IN LIVE**

§3 carried laneDemand's `-w3` decline as a hypothesis.  It can be re-derived
here, because the discriminator `Gen.pairContractBlk?` (laneShr's fourth row
`contractMutBlk?`) is present in **live and `-w3` only** — so live is not
dependent on `-w3` for this.

⚠ Every step below is *discharged*, not *reduced past*: the `pairContract`
family's guards are `Classical.propDecidable` `dite`s, so a `rfl`/`decide`
non-reduction would prove nothing.  `DW.WellFormed ∧ aW.WellFormed DW Δ` is
supplied outright and the guard is entered by `dif_pos`. -/

/-- Step 1 — the rewriting view declines, **guard-free**. -/
theorem chainW2_pairStep_none :
    (genW (Δ := Δ) (Γ := Γ)).pairStep? (genMLRW (Δ := Δ) (Γ := Γ)) = none := rfl

/-- Step 2 — the shipped contraction view declines, guard **DISCHARGED**. -/
theorem chainW2_pairContract_none :
    (genW (Δ := Δ) (Γ := Γ)).pairContract? (genMLRW (Δ := Δ) (Γ := Γ)) = none := by
  unfold Gen.pairContract?
  rw [dif_pos ⟨DW_wellFormed, aW_wellFormed⟩]
  rfl

/-- Step 3 — the **widened** contraction view declines too, guard
    **DISCHARGED**.  ⭐ This is the row laneShr added (`contractMutBlk?`), the
    one that made `composeLoanCancel` fire on `ceChain2`; it does not fire
    here. -/
theorem chainW2_pairContractBlk_none :
    (genW (Δ := Δ) (Γ := Γ)).pairContractBlk? (genMLRW (Δ := Δ) (Γ := Γ))
      = none := by
  unfold Gen.pairContractBlk?
  rw [chainW2_pairContract_none]
  rw [dif_pos ⟨DW_wellFormed, aW_wellFormed⟩]
  rfl

/-- ⛔⛔ **Step 4 — `GenChain.asLoanCancelBlk?` DECLINES on `chainW2`.**
    Live's own derivation of laneDemand's `-w3` result. -/
theorem chainW2_asLoanCancelBlk_none :
    GenChain.asLoanCancelBlk? (chainW2 (Δ := Δ) (Γ := Γ)) = none := by
  simp only [chainW2, GenChain.asLoanCancelBlk?, chainW2_pairStep_none,
    chainW2_pairContractBlk_none]

/-- ⛔⛔⛔ **THE UNCONDITIONAL CHAIN-LEVEL REFUTATION.**  §3 with its hypothesis
    discharged in live. -/
theorem rowB_unfold_half_refuted :
    ((chainW2 (Δ := Δ) (Γ := Γ)).AllElemViewQ chainW2_noRefl
        ∧ ¬ (chainW2 (Δ := Δ) (Γ := Γ)).GateBlockCov
        ∧ ¬ (chainW2 (Δ := Δ) (Γ := Γ)).HeadIsLoanIntroP
        ∧ ¬ Block1RowBReroute.RowBNoUnfold (chainW2 (Δ := Δ) (Γ := Γ)))
      ∧ (GenChain.asLoanCancelBlk? (chainW2 (Δ := Δ) (Γ := Γ))).isSome ≠ true :=
  chainW2_refutes_rowB_unfold_half chainW2_asLoanCancelBlk_none

end RowBDomainW2
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.RowBDomainW2.chainW2_pairStep_none
#print axioms BorrowCheck.BC.RowBDomainW2.chainW2_pairContract_none
#print axioms BorrowCheck.BC.RowBDomainW2.chainW2_pairContractBlk_none
#print axioms BorrowCheck.BC.RowBDomainW2.chainW2_asLoanCancelBlk_none
#print axioms BorrowCheck.BC.RowBDomainW2.rowB_unfold_half_refuted
end Audit
