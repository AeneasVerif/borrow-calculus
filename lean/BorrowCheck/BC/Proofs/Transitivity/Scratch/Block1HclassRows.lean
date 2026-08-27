import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW5Scoreboard
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockRepair

/-! # `Hclass` decomposed into checked rows

`Block1HloanW5Scoreboard.GateFreeHeadLoanIntroClass` is the input the `Hgf` leg
had always required but never named: it connects
`Block1Empty.blockView` / `GateBlockR` to the chain-level premises that
`GateFreeLoanDichotomy*` quantifies over.

⭐ **One of its three conjuncts is free.**  `AdmittedState.GateBlockR` is
`s.w.1.GateBlockCov`, and `GenChain.GateBlockCov` at `.covariant` is *literally*
`AnyGate` (`GateBlockRepair.lean:60`).  So on the `¬ GateBlockR` branch at
covariant polarity, `¬ s.w.1.AnyGate` needs no proof at all — it is the branch
condition.  The obligation is therefore strictly smaller than stated, and this
module proves it.

What remains is a two-row residue, both rows of the form "this state is already
covered":

| row | condition | status |
|---|---|---|
| A | covariant, head **is** a loan introduction | ✅ discharged here (`¬AnyGate` free) |
| B | covariant, head is **not** a loan introduction | `CovariantNonIntroCovered` — OPEN |
| C | polarity ≠ covariant | `NonCovariantGateFreeCovered` — OPEN |

⚠ Neither residue mentions the loan dichotomy, so neither can be discharged by
widening the loan escape; they are arm-firing questions about the *other* arms.
-/

namespace BorrowCheck.BC
namespace Block1HclassRows

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — ⭐ the free conjunct -/

/-- ⭐ **`¬ AnyGate` is the branch condition, not an obligation.**  At covariant
polarity `GateBlockR` unfolds to `AnyGate`, so the `Hgf` branch of the
`GateBlockR` split already *is* the gate-free branch. -/
theorem anyGate_free_of_covariant
    (s : AdmittedState D Δ) (hp : s.p = .covariant) (hgR : ¬ s.GateBlockR) :
    ¬ s.w.1.AnyGate := by
  rcases s with ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  dsimp at hp
  subst p
  intro hag
  exact hgR hag

/-! ## §2 — the two residual rows -/

/-- Row B: a covariant gate-free block state whose head is **not** a loan
introduction is already covered. -/
def CovariantNonIntroCovered : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR →
    s.p = .covariant → ¬ s.w.1.HeadIsLoanIntroP →
    Block1CoveredPlus.coveredPlusGBL s

/-- Row C: a non-covariant block state off the `GateBlockR` branch is already
covered.  ⚠ At `contravariant`/`invariant`, `GateBlockR` reads the *reversed* or
*halved* chain, so this row is **not** about the state being gate-free in any
naive sense. -/
def NonCovariantGateFreeCovered : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR →
    s.p ≠ .covariant →
    Block1CoveredPlus.coveredPlusGBL s

/-! ## §3 — the reduction -/

/-- ⭐ **`Hclass` reduces to exactly the two rows.**  Row A needs no hypothesis. -/
theorem gateFreeHeadLoanIntroClass_of_rows
    (HB : CovariantNonIntroCovered) (HC : NonCovariantGateFreeCovered) :
    Block1HloanW5Scoreboard.GateFreeHeadLoanIntroClass := by
  intro D Δ s hbv hgR
  by_cases hp : s.p = .covariant
  case pos =>
    by_cases hh : s.w.1.HeadIsLoanIntroP
    case pos =>
      exact Or.inr ⟨hp, anyGate_free_of_covariant s hp hgR, hh⟩
    case neg =>
      exact Or.inl (HB s hbv hgR hp hh)
  case neg =>
    exact Or.inl (HC s hbv hgR hp)

/-! ## §4 — the conjunct really was redundant

`GateFreeHeadLoanIntroClass` and the version without `¬ AnyGate` are the **same
proposition**, so the scoreboard hypothesis can be stated in the smaller form. -/

def GateFreeHeadLoanIntroClassSlim : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR →
    Block1CoveredPlus.coveredPlusGBL s ∨
      (s.p = .covariant ∧ s.w.1.HeadIsLoanIntroP)

theorem class_of_slim (H : GateFreeHeadLoanIntroClassSlim) :
    Block1HloanW5Scoreboard.GateFreeHeadLoanIntroClass := by
  intro D Δ s hbv hgR
  rcases H s hbv hgR with hcov | ⟨hp, hh⟩
  case inl => exact Or.inl hcov
  case inr =>
    exact Or.inr ⟨hp, anyGate_free_of_covariant s hp hgR, hh⟩

theorem slim_of_class
    (H : Block1HloanW5Scoreboard.GateFreeHeadLoanIntroClass) :
    GateFreeHeadLoanIntroClassSlim := by
  intro D Δ s hbv hgR
  rcases H s hbv hgR with hcov | ⟨hp, _, hh⟩
  case inl => exact Or.inl hcov
  case inr => exact Or.inr ⟨hp, hh⟩

/-! ## §5 — the leg, restated on the smaller hypothesis -/

theorem Hgf_of_slim_of_W5
    (Hslim : GateFreeHeadLoanIntroClassSlim)
    (Hloan : Block1HloanW5.GateFreeLoanDichotomyW5)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (s : AdmittedState D Δ)
    (hbv : Block1Empty.blockView s) (hgR : ¬ s.GateBlockR) :
    Block1CoveredPlus.coveredPlusGBL s :=
  Block1HloanW5Scoreboard.Hgf_of_W5 (class_of_slim Hslim) Hloan Hcore s hbv hgR

end Block1HclassRows
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1HclassRows.anyGate_free_of_covariant
#print axioms BorrowCheck.BC.Block1HclassRows.CovariantNonIntroCovered
#print axioms BorrowCheck.BC.Block1HclassRows.NonCovariantGateFreeCovered
#print axioms BorrowCheck.BC.Block1HclassRows.gateFreeHeadLoanIntroClass_of_rows
#print axioms BorrowCheck.BC.Block1HclassRows.class_of_slim
#print axioms BorrowCheck.BC.Block1HclassRows.slim_of_class
#print axioms BorrowCheck.BC.Block1HclassRows.Hgf_of_slim_of_W5
end Audit
