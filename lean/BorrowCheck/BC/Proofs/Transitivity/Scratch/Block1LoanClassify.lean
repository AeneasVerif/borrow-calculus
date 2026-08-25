/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanClassify — laneThird.

  ⭐⭐ **`AllLoanRule → Covered`, `hT`-free** — the serving half of obligation 3.

  laneRec's `H4LoanFragment.allLoanFragment_covered` (mixed-family, axiom-clean) gives
  `AllLoanRule c → LoanCovered c` (the 7-way loan view disjunction).  This module supplies
  the missing `LoanCovered → Covered` bridge, so a uniformly-loan (mut-OR-shr, either
  family, {cmp,intro,elim}) residue chain is `Covered` — **with no `hT`, no walk, no
  forgettability**.  Every one of the seven `LoanCovered` views is served view-only:
  arms 5/6 (comparison) via `GlobalCoverage.guard_isSome_of_view_{mutLoan,shrLoan}`, arms
  9–12 (intro/elim) and arm 19 (scan) via `H4RLoanView.covered_of_loanChainViewFires`
  (with `asLoanCancel? ⇒ asLoanCancelBlk?` widened by `asLoanCancelBlk?_isSome_of_asLoanCancel?`).

  ⭐ This is exactly the asymmetry T33 recorded: the plain loan views serve view-only; only
  the forget-gated `mutLoanRight` (NOT in `AllLoanRule`) needs the hard hypothesis.  So the
  all-loan slice of `Hgf` closes here, `hT`-free; `mutLoanRight` and `.both` are handled by
  their own routes.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4LoanFragment
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RLoanView
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1GateFreeLeg
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block4Residue

namespace BorrowCheck.BC
namespace Block1LoanClassify

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ✅ **`LoanCovered → Covered`, `hT`-free.**  Each of the seven loan chain views is
    served by its own arm from the view alone. -/
theorem covered_of_loanCovered (s : AdmittedState D Δ)
    (h : H4LoanFragment.GenChain.LoanCovered s.w.1) : s.Covered := by
  rcases h with hmc | hms | hmd | hsc | hsr | hsd | hlc
  · -- asMutLoan? ⇒ arm 5 (composeMutLoan)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (GlobalCoverage.guard_isSome_of_view_mutLoan s.hwa s.hwb s.c s.hr s.hf s.w s.recur hmc)))))
  · -- asMutLoanSame? ⇒ arm 9
    exact H4RLoanView.covered_of_loanChainViewFires s (Or.inl hms)
  · -- asMutLoanDeadLeft? ⇒ arm 11
    exact H4RLoanView.covered_of_loanChainViewFires s (Or.inr (Or.inr (Or.inl hmd)))
  · -- asShrLoan? ⇒ arm 6 (composeShrLoan)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (GlobalCoverage.guard_isSome_of_view_shrLoan s.hwa s.hwb s.c s.hr s.hf s.w s.recur hsc))))))
  · -- asShrLoanRight? ⇒ arm 10
    exact H4RLoanView.covered_of_loanChainViewFires s (Or.inr (Or.inl hsr))
  · -- asShrLoanDeadLeft? ⇒ arm 12
    exact H4RLoanView.covered_of_loanChainViewFires s (Or.inr (Or.inr (Or.inr (Or.inl hsd))))
  · -- asLoanCancel? ⇒ (widen to asLoanCancelBlk?) ⇒ arm 19
    exact H4RLoanView.covered_of_loanChainViewFires s
      (Or.inr (Or.inr (Or.inr (Or.inr
        (GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? s.w.1 hlc)))))

/-- ⭐⭐ **`AllLoanRule → Covered`, `hT`-free** — the serving half of obligation 3, via
    laneRec's mixed-family coverage induction composed with the view-only bridge. -/
theorem covered_of_allLoanRule (s : AdmittedState D Δ)
    (h : H4LoanFragment.GenChain.AllLoanRule s.w.1) : s.Covered :=
  covered_of_loanCovered s (H4LoanFragment.allLoanFragment_covered s.w.1 h)

/-! # §2 — the classification disjunction and its (proved) consuming direction

  ⭐ Consumer check (T36): the loan residue is served `hT`-free **except** one shape — a
  COVARIANT chain whose `asMutLoanRight?` fires but which has NO contractible pair
  (`asLoanCancelBlk? = none`): an un-eliminated (stranded) `mutLoanRight`.  We isolate that
  shape as a NAMED predicate and take it as an abstract hypothesis, so `Hgf` closes by
  discharging exactly one named premise — and if laneProm's `NoStrandedIntro`/`Normalised`
  exclusion holds, that predicate is uninhabited on the residue and the disjunct is empty.
  The other three disjuncts are discharged here, `hT`-free. -/

/-- ⭐ **The sole `hT`/reachability residue, ISOLATED.**  A covariant state whose
    `asMutLoanRight?` view fires with NO contractible pair — the stranded terminal
    `mutLoanRight` the consumer check pinned as unserved by any `hT`-free arm.  Stated at
    chain level on the views; no state premise beyond polarity. -/
def StrandedMutLoanRight (s : AdmittedState D Δ) : Prop :=
  s.p = .covariant ∧ (GenChain.asMutLoanRight? s.w.1).isSome = true ∧
    (GenChain.asLoanCancelBlk? s.w.1).isSome = false

/-- The four-way loan-residue classification (three served `hT`-free, one isolated). -/
def LoanResidueClass (s : AdmittedState D Δ) : Prop :=
  H4LoanFragment.GenChain.AllLoanRule s.w.1 ∨
    (GenChain.asLoanCancelBlk? s.w.1).isSome = true ∨
    Block1GateFreeLeg.BothLoanFires s ∨
    StrandedMutLoanRight s

/-- ⭐⭐⭐ **The classification's CONSUMING direction, `sorry`-free.**  Given the residue is
    classified and the stranded shape is served (abstract `Hstranded`), the state is
    `coveredPlusGB`.  The first three disjuncts are discharged `hT`-free:
    `AllLoanRule` → `covered_of_allLoanRule`; contractible pair → arm 19 via
    `covered_of_loanChainViewFires`; `.both` → the `.both` arms. -/
theorem coveredPlusGB_of_loanResidueClass
    (Hstranded : ∀ s : AdmittedState D Δ,
      StrandedMutLoanRight s → Block1CoveredPlus.coveredPlusGB s)
    (s : AdmittedState D Δ) (h : LoanResidueClass s) :
    Block1CoveredPlus.coveredPlusGB s := by
  rcases h with hall | hcp | hboth | hstr
  · exact Block1CoveredPlus.coveredPlusGB_of_covered s (covered_of_allLoanRule s hall)
  · exact Block1CoveredPlus.coveredPlusGB_of_covered s
      (H4RLoanView.covered_of_loanChainViewFires s
        (Or.inr (Or.inr (Or.inr (Or.inr hcp)))))
  · exact Block1GateFreeLeg.coveredPlusGB_of_bothLoanFires s hboth
  · exact Hstranded s hstr

/-- ⭐ **Gate-ending settled: a `¬AnyGate` (= `¬GateBlockR` at covariant) chain does NOT end
    in a gate.**  ⇒ the covariant loan residue is never gate-ending, so `LoanResidueClass`
    needs NO 5th `EndsInGate` disjunct — the classification is complete at FOUR.  (⛔ arm 15
    `composeForgetGate` is NOT `hT`-free — it fires iff `forgetGateBackOr?.isSome`, the dead
    forget-back totality — so a gate-ending disjunct could not be served `hT`-free anyway;
    this lemma shows it is moot.) -/
theorem not_endsInGate_of_not_anyGate {Γ : LftCtx} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (h : ¬ c.AnyGate) : ¬ c.EndsInGate :=
  fun he => h (GenChain.anyGate_of_endsInGate c he)

/-- ⭐⭐⭐ **The `¬SomeGate` bulk of `Hgf`'s covariant slice, via existing `h4R_allCovBase`.**
    An all-covariant-`base`, gate-free (`¬SomeGate`) state is `coveredPlusGB` — the entire
    lift induction (disjuncts 1/2: `AllLoanRule`/contractible) is discharged by
    `covBase_covered_or_gate` + `covered_of_coveredC` (`Block4Residue`, axiom-clean, NO `hT`;
    all 12 `CoveredC` views serve view-only via `composeX_isSome`).  `hAdt` (HOLE 15) is the
    one residual view (`asAdtHeader?`). ⇒ the `SomeGate ∖ AnyGate` residue is exactly
    `StrandedMutLoanRight` (served by laneProm). -/
theorem coveredPlusGB_of_allCovBase (s : AdmittedState D Δ)
    (hAdt : (GenChain.asAdtHeader? s.w.1).isSome = true → s.Covered)
    (hng : ¬ GenChain.SomeGate s.w.1)
    (hcb : GenChain.AllCovBase s.w.1) :
    Block1CoveredPlus.coveredPlusGB s :=
  Block1CoveredPlus.coveredPlusGB_of_covered s (h4R_allCovBase s hAdt hng hcb)

end Block1LoanClassify
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LoanClassify.covered_of_loanCovered
#print axioms BorrowCheck.BC.Block1LoanClassify.covered_of_allLoanRule
#print axioms BorrowCheck.BC.Block1LoanClassify.coveredPlusGB_of_loanResidueClass
#print axioms BorrowCheck.BC.Block1LoanClassify.not_endsInGate_of_not_anyGate
#print axioms BorrowCheck.BC.Block1LoanClassify.coveredPlusGB_of_allCovBase
end Audit
