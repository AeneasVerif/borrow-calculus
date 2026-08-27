import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HclassRows
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanCancelClosure
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LoanCancelQuantHead
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockContraFix

/-! # `Hclass` rows B and C — what they actually are

`Block1HclassRows` reduced `Hclass` to two rows and discharged row A for free.
This module says what is left, precisely, and lands the two structural facts
that determine how rows B and C must be attacked.

⛔ **Row C is not a gate question — and at contravariant it is not even a
restricted one.**  `GenChain.not_gateBlockCov_of_contravariant`
(`GateBlockContraFix.lean:75`, laneGB/laneScanW) proves `GateBlockCov` is
*always* false on a contravariant chain: `GateBlockR` reads `reverse.AnyGate`
and every reversed element is wrapped in `Gen.flip`, on which `asForgetGate?` is
`none`.  So on the contravariant half of row C the hypothesis `¬ s.GateBlockR`
is **satisfied by every state** and therefore carries **no information at all**:
row C's contravariant half is *equivalent* to the unconditional contravariant
cover (`rowC_contra_iff_unconditional`).

⇒ ⚠ Nobody should budget row C as "the leftover gate-free corner".  It is the
whole contravariant leg plus a genuinely gate-restricted invariant corner, and
only the invariant corner can use `¬ GateBlockR` at all.

⛔ **Row B is disjoint from this lane's escape, by construction.**  Its
hypothesis is `¬ s.w.1.HeadIsLoanIntroP`, and by the closure module's
enumeration lemma that is *exactly* "all three loan end-readers decline on the
head" (`rowB_all_loan_readers_decline`).  So no widening of the loan escape —
W7, W8, or any other — can ever contribute to row B.  This is the machine-checked
form of the observation that neither residue is a loan question.

⚠ **Status, stated honestly.**  Neither row is proved here and neither is
refuted here.  Refuting a *state*-level obligation needs a complete
`AdmittedState`, whose `hw` field is an equation on `normaliseFullFlip` — a
**computed** normalisation, not a choice — so "no counterexample was found" is
weak evidence at this level, unlike the chain-level refutations W2–W6, which are
decisive.  What is landed here is the decomposition and the two facts that fix
the shape of the remaining work.
-/

namespace BorrowCheck.BC
namespace Block1HclassRowsBC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — row C, split by polarity -/

/-- The contravariant half of row C, stated **without** the gate hypothesis. -/
def ContravariantCovered : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.p = .contravariant →
    Block1CoveredPlus.coveredPlusGBL s

/-- The invariant half of row C.  ⭐ This is the **only** half in which
`¬ s.GateBlockR` says anything: at invariant, `GateBlockCov` reads
`covHalf.AnyGate ∨ reverse.covHalf.AnyGate`, which is not identically false. -/
def InvariantGateFreeCovered : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR → s.p = .invariant →
    Block1CoveredPlus.coveredPlusGBL s

/-- ⛔ **At contravariant, `¬ GateBlockR` is free.**  Lifted from
`GenChain.not_gateBlockCov_of_contravariant` to the state level. -/
theorem not_gateBlockR_of_contravariant (s : AdmittedState D Δ)
    (hp : s.p = .contravariant) : ¬ s.GateBlockR := by
  rcases s with ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, rec⟩
  dsimp at hp
  subst p
  exact GenChain.not_gateBlockCov_of_contravariant w.1

/-- ⛔⭐ **Row C's contravariant half gains nothing from the gate hypothesis.**
The two statements are equivalent, so anyone attacking row C at contravariant is
attacking the unconditional contravariant cover. -/
theorem rowC_contra_iff_unconditional :
    ContravariantCovered ↔
      ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.p = .contravariant →
        Block1CoveredPlus.coveredPlusGBL s := by
  constructor
  case mp =>
    intro H D Δ s hbv _ hp
    exact H s hbv hp
  case mpr =>
    intro H D Δ s hbv hp
    exact H s hbv (not_gateBlockR_of_contravariant s hp) hp

/-- Row C from its two halves.  ⚠ `Variance` has exactly three constructors, so
`s.p ≠ .covariant` really is this two-way split. -/
theorem nonCovariantGateFreeCovered_of_halves
    (HC1 : ContravariantCovered) (HC2 : InvariantGateFreeCovered) :
    Block1HclassRows.NonCovariantGateFreeCovered := by
  intro D Δ s hbv hgR hp
  cases hpc : s.p with
  | covariant => exact absurd hpc hp
  | contravariant => exact HC1 s hbv hpc
  | invariant => exact HC2 s hbv hgR hpc

/-! ## §2 — row B, and why the loan escape can never reach it -/

/-- ⭐ **Row B's hypothesis is exactly "all three loan end-readers decline on the
head".**  Via `Block1LoanCancelClosure.loanIntroEndReads_single_iff`, which is an
`iff`, so this is an exact characterisation and not a weakening. -/
theorem rowB_all_loan_readers_decline {Γ : LftCtx} {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (h : ¬ (GenChain.cons g t).HeadIsLoanIntroP) :
    ¬ (GenChain.single g).asMutLoanSame?.isSome = true ∧
      ¬ (GenChain.single g).asShrLoanRight?.isSome = true ∧
      ¬ (GenChain.single g).asMutLoanRight?.isSome = true := by
  refine ⟨?_, ?_, ?_⟩
  case refine_1 =>
    intro hms
    exact h ((Block1LoanCancelClosure.loanIntroEndReads_single_iff g).mp
      (Or.inl hms))
  case refine_2 =>
    intro hsr
    exact h ((Block1LoanCancelClosure.loanIntroEndReads_single_iff g).mp
      (Or.inr (Or.inl hsr)))
  case refine_3 =>
    intro hmr
    exact h ((Block1LoanCancelClosure.loanIntroEndReads_single_iff g).mp
      (Or.inr (Or.inr hmr)))

/-- The single-element form of the same fact. -/
theorem rowB_all_loan_readers_decline_single {Γ : LftCtx} {a b : Value}
    (g : Gen D Δ Γ .covariant a b)
    (h : ¬ (GenChain.single g).HeadIsLoanIntroP) :
    ¬ Block1LoanCancelClosure.GenChain.LoanIntroEndReads (GenChain.single g) := by
  intro hread
  exact h ((Block1LoanCancelClosure.loanIntroEndReads_single_iff g).mp hread)

/-! ## §2b — ⛔ row C is disjoint from the loan escape too, and for a *harder*
reason than row B

Row B is disjoint because its hypothesis negates the head class (§2).  Row C is
disjoint **by typing**: `GenChain.LoanCancelInteriorData` — and therefore every
`W_n Escape` this lane has stated or will state — is indexed at `.covariant`, so
at `s.p ≠ .covariant` the escape is not merely false, it does not typecheck.

⇒ ⭐ Together, §2 and §2b are the machine-checked form of Addendum 4's claim that
**neither residue is a loan question**: no widening of `E`, at any future `W_n`,
can contribute to either row. -/

/-- ⛔ **The `Subtype-MutableLoan-Right` reader — the head the W6 repair added —
is empty off covariant.**  `SubtypeVT.descMutLoanRight?` answers `none` at both
`contravariant` and `invariant` (`MutLoanRight.lean:78`), because at those
polarities the same right end reads as a *left* end of the reversed derivation:
a different rule set.

⚠ Contrast `descMutLoanSame?`/`descShrLoanRight?`, which **do** fire off
covariant (`Step/Loans.lean:2187`, `:2255`).  So this is a fact about the
forget-back-gated rule specifically, not about loan introductions in general. -/
theorem asMutLoanRightLast?_eq_none_of_ne_covariant {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) (hp : p ≠ .covariant) :
    g.asMutLoanRightLast? = none := by
  cases g with
  | base h =>
      cases h with
      | covariant h₀ => exact absurd rfl hp
      | contravariant h₀ => rfl
      | invariant h₀ h₁ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- ⛔ **Row C cannot be served by this lane's escape at all.**  The
head-quantified loan-cancellation family carries `s.p = .covariant` in its very
first component, so it is empty on row C by construction. -/
theorem not_loanCancelHeadQuant_of_ne_covariant (s : AdmittedState D Δ)
    (hp : s.p ≠ .covariant) :
    ¬ Block1LoanCancelQuantHead.AdmittedState.LoanCancelHeadQuant s := by
  intro h
  obtain ⟨hp', _, _, _, _, _, _⟩ := h
  exact hp hp'

/-- ⭐ **Both residues, disjoint from the loan escape, in one statement.** -/
theorem rows_BC_disjoint_from_loan_escape (s : AdmittedState D Δ) :
    (s.p ≠ .covariant →
        ¬ Block1LoanCancelQuantHead.AdmittedState.LoanCancelHeadQuant s) ∧
      (∀ {Γ : LftCtx} {a b : Value} (g : Gen D Δ Γ .covariant a b),
        ¬ (GenChain.single g).HeadIsLoanIntroP →
        ¬ Block1LoanCancelClosure.GenChain.LoanIntroEndReads
            (GenChain.single g)) :=
  ⟨not_loanCancelHeadQuant_of_ne_covariant s,
   fun g h => rowB_all_loan_readers_decline_single g h⟩

/-! ## §3 — `Hclass` from the three-way split -/

/-- ⭐ `Hclass` from row B and the two halves of row C — the smallest form this
lane can state it in. -/
theorem gateFreeHeadLoanIntroClass_of_three
    (HB : Block1HclassRows.CovariantNonIntroCovered)
    (HC1 : ContravariantCovered) (HC2 : InvariantGateFreeCovered) :
    Block1HloanW5Scoreboard.GateFreeHeadLoanIntroClass :=
  Block1HclassRows.gateFreeHeadLoanIntroClass_of_rows HB
    (nonCovariantGateFreeCovered_of_halves HC1 HC2)

/-- ⭐ **The whole `Hgf` leg, at the W6 escape and the three-way `Hclass`.**
Every input is named; none is vacuous. -/
theorem Hgf_of_W6_of_three
    (HB : Block1HclassRows.CovariantNonIntroCovered)
    (HC1 : ContravariantCovered) (HC2 : InvariantGateFreeCovered)
    (Hloan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx},
      Block1HloanW5.GateFreeLoanDichotomyE (D := D) (Δ := Δ) (Γ := Γ)
        Block1HloanW6.W6Escape)
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (s : AdmittedState D Δ)
    (hbv : Block1Empty.blockView s) (hgR : ¬ s.GateBlockR) :
    Block1CoveredPlus.coveredPlusGBL s :=
  Block1HloanW6.Hgf_of_W6 (gateFreeHeadLoanIntroClass_of_three HB HC1 HC2)
    (Block1HloanW6.gateFreeLoanDichotomyW6_of_E Hloan) Hcore s hbv hgR

end Block1HclassRowsBC
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1HclassRowsBC.not_gateBlockR_of_contravariant
#print axioms BorrowCheck.BC.Block1HclassRowsBC.rowC_contra_iff_unconditional
#print axioms BorrowCheck.BC.Block1HclassRowsBC.nonCovariantGateFreeCovered_of_halves
#print axioms BorrowCheck.BC.Block1HclassRowsBC.rowB_all_loan_readers_decline
#print axioms BorrowCheck.BC.Block1HclassRowsBC.rowB_all_loan_readers_decline_single
#print axioms BorrowCheck.BC.Block1HclassRowsBC.asMutLoanRightLast?_eq_none_of_ne_covariant
#print axioms BorrowCheck.BC.Block1HclassRowsBC.not_loanCancelHeadQuant_of_ne_covariant
#print axioms BorrowCheck.BC.Block1HclassRowsBC.rows_BC_disjoint_from_loan_escape
#print axioms BorrowCheck.BC.Block1HclassRowsBC.gateFreeHeadLoanIntroClass_of_three
#print axioms BorrowCheck.BC.Block1HclassRowsBC.Hgf_of_W6_of_three
end Audit
