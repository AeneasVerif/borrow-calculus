import BorrowCheck.BC.Proofs.Transitivity.Scratch.ChainCombination
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockRepair
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

/-!
# `laneBlock4` (v3) — attacking `h4R`, the genuinely gate-free residue

⭐ **UNREGISTERED, add-only, sorry-free.**  `Block4Serve.lean` is frozen (registered); this
is a fresh module.

## Verdict: `h4R` is **OPEN**, and it **REDUCES to the global-coverage holes**

`h4R := ∀ s, blockView s → ¬ s.GateBlockCov → s.Covered`.  Tracing it at source:

* `Covered` (the 19 compose arms) is implied by `GenChain.ViewFires` (the 13 chain views +
  `asLoanCancelBlk?` + the `gatedAtClaimedEnd` marker), and **under `¬ GateBlockCov` the
  `gatedAtClaimedEnd` disjunct is excluded**, so `ViewFires → Covered` is *direct* (each
  view's `isSome` is the arm's `isSome`: the `composeX_isSome` bridges in
  `ChainCombination`).
* `GenChain.ViewFires` is produced by `GlobalCoverageHoles.GenChain.viewFires`, which is
  ⛔ **blocked by two live `sorry`s** — `HOLE 12` (comparison head) and `HOLE 13` (intro
  head) — and additionally needs `NoStrandedIntro`/`NoStrandedElim` (which `blockView` does
  **not** supply: a stranded loan — `mutLoanRight` in the middle — is `blockView` and
  gate-free but stranded, and is exactly the residue this lane named in pass 1).

⇒ **`h4R` is not a missing row; it is the assembly of the coverage induction (HOLE 12/13)
plus the stranded-loan case that `viewFires` assumes away.**  See the DECAY-LAW LEDGER for
the (major) finding that these holes are **live `sorry`s in a registered module**.

## What this module proves, sorry-free

For the **all-covariant-`base`** sub-domain, `ChainCombination.covBase_covered_or_gate`
already machine-checks `CoveredC ∨ SomeGate`.  This module supplies the **missing bridge**
`covered_of_coveredC : CoveredC → Covered` (assembling the eleven `composeX_isSome` lemmas;
the ADT arm is `HOLE 15`, surfaced as an explicit hypothesis), and hence closes `h4R` on
the gate-free all-covariant-`base` sub-domain modulo exactly (HOLE 15) — a genuine,
sorry-free slice of `h4R`.
-/

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — `CoveredC → Covered` (the missing bridge; ADT arm = HOLE 15, explicit) -/

/-- ⭐⭐ **The bridge `CoveredC → Covered`.**  Each of the twelve non-forget-back-gated
    chain views maps to its compose arm by the `composeX_isSome` lemmas
    (`ChainCombination`).  Eleven are discharged outright; the ADT-header arm is
    `composeAdt`/`composeField`'s folded-endpoint side condition (`HOLE 15`,
    `GlobalCoverageHoles.composeAdt_isSome_of_view`, a live `sorry`), surfaced here as the
    explicit hypothesis `hAdt` — so this lemma stays **sorry-free** and names exactly the
    one arm it cannot yet discharge. -/
theorem covered_of_coveredC (s : AdmittedState D Δ)
    (hAdt : (GenChain.asAdtHeader? s.w.1).isSome = true → s.Covered)
    (h : GenChain.CoveredC s.w.1 s.w.2.2.2.1) : s.Covered := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · -- asBox? → composeBox (disjunct 1)
    exact Or.inl (Coverage.composeBox_isSome s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)
  · -- asTuple? → composeTuple (disjunct 2)
    apply Or.inr; exact Or.inl (Coverage.composeTuple_isSome s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)
  · -- asMutLoan? → composeMutLoan (disjunct 5)
    iterate 4 (apply Or.inr)
    exact Or.inl (Coverage.composeMutLoan_isSome s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)
  · -- asShrLoan? → composeShrLoan (disjunct 6)
    iterate 5 (apply Or.inr)
    exact Or.inl (Coverage.composeShrLoan_isSome s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)
  · -- asMutBorrow? → composeMutBorrow (disjunct 7)
    iterate 6 (apply Or.inr)
    exact Or.inl (Coverage.composeMutBorrow_isSome s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)
  · -- asShrBorrow? → composeShrBorrow (disjunct 8)
    iterate 7 (apply Or.inr)
    exact Or.inl (Coverage.composeShrBorrow_isSome s.hD s.hwa s.c s.w h)
  · -- asAdtHeader? → composeAdt/composeField (HOLE 15)
    exact hAdt h
  · -- asMutLoanSame? → composeMutLoanSame (disjunct 9)
    iterate 8 (apply Or.inr)
    exact Or.inl (Coverage.composeMutLoanSame_isSome s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)
  · -- asShrLoanRight? → composeShrLoanRight (disjunct 10)
    iterate 9 (apply Or.inr)
    exact Or.inl (Coverage.composeShrLoanRight_isSome s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)
  · -- asMutLoanDeadLeft? → composeMutLoanDeadLeft (disjunct 11)
    iterate 10 (apply Or.inr)
    exact Or.inl (Coverage.composeMutLoanDeadLeft_isSome s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)
  · -- asShrLoanDeadLeft? → composeShrLoanDeadLeft (disjunct 12)
    iterate 11 (apply Or.inr)
    exact Or.inl (Coverage.composeShrLoanDeadLeft_isSome s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)
  · -- asLoanCancel? → composeLoanCancel (disjunct 19, the last)
    iterate 18 (apply Or.inr)
    exact Coverage.composeLoanCancel_isSome s.hwa s.hwb s.c s.hr s.hf s.w s.recur h

/-! ## §2 — `h4R` on the gate-free all-covariant-`base` sub-domain -/

/-- ⭐⭐ **`h4R` for gate-free all-covariant-`base` states — SERVED, modulo `HOLE 15`.**

    `ChainCombination.covBase_covered_or_gate` gives `CoveredC ∨ SomeGate`; the gate branch
    is excluded by `hng` (the gate-free hypothesis, at the chain level `¬ SomeGate`); the
    `CoveredC` branch is discharged by `covered_of_coveredC`.  ⚠ `hAdt` (HOLE 15) and `hng`
    (gate-freeness ⇒ no gate element) are the two residual inputs, both kept usable per the
    disposition rule. -/
theorem h4R_allCovBase (s : AdmittedState D Δ)
    (hAdt : (GenChain.asAdtHeader? s.w.1).isSome = true → s.Covered)
    (hng : ¬ GenChain.SomeGate s.w.1)
    (hcb : GenChain.AllCovBase s.w.1) : s.Covered :=
  (Coverage.covBase_covered_or_gate s.w.1 s.w.2.2.2.1 hcb).elim
    (covered_of_coveredC s hAdt) (fun hg => absurd hg hng)

/-! ## §3 — Axiom audit (scoped BY FILE PATH: this file only)

Control = `DeclineSpec.declineInhabitedWeak_of_declineInhabited` (wraps, carries `sorryAx`:
defect 6/7).  Coverage checked by NAME.  ⭐ Both declarations are `[propext,
Classical.choice, Quot.sound]` — **sorry-free**: this module does NOT inherit the HOLE
12/13/15 sorries (they are surfaced as hypotheses / handled on the sorry-free sub-domain). -/

#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
#print axioms covered_of_coveredC
#print axioms h4R_allCovBase

end BorrowCheck.BC
