/-
  Scratch.SectionALoanCancelBridge — Residual G (`LoanCancelBridge`), discharged
  by the SHIPPED lemma, with the consumer fit verified independently.

  ## What Residual G is

  The supervisor's `Scratch/Assembly.lean` needs

      LoanCancelBridge D Δ Γ p :=
        ∀ {a b} (c : GenChain D Δ Γ p a b),
          c.asLoanCancel?.isSome = true → (GenChain.asLoanCancelBlk? c).isSome = true

  because `GenChain.ViewFires`' fourteenth disjunct hands out
  `GenChain.asLoanCancel?` (`Step/Loans.lean:3213`) while the guard lemma
  `GlobalCoverage.guard_isSome_of_view_loanCancel` (`Scratch/HoleGuards.lean:257`)
  and `composeLoanCancel` both read `GenChain.asLoanCancelBlk?`
  (`Step/BlockCancel.lean:191`).

  ## The finding

  Residual G needs **no new proof**.  Its exact statement is already the SHIPPED
  theorem `GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel?`
  (`Step/BlockCancel.lean:248`), which is part of `lake build BC`.  So the
  50-line local re-proof in `Assembly.lean:297-344` is redundant; the bridge is a
  one-liner over the shipped lemma.  Moreover the fully-crossed consumer form
  `asLoanCancel?.isSome → composeLoanCancel.isSome` already ships too, as
  `GlobalCoverage.guard_isSome_of_view_loanCancel'` (`Scratch/HoleGuards.lean:625`).

  This file re-derives both from scratch, standalone, so the verdict does not
  depend on the `sorryAx`-tainted `Assembly.lean`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGuards

namespace BorrowCheck.BC
namespace SectionALoanCancelBridge

/-! ## §1 — the bridge proposition, verbatim from `Assembly.lean:175` -/

/-- The `Assembly.lean` residual-G proposition, restated so this file is
    independent of `Assembly` (which carries a `sorryAx` from `gated_cons`). -/
abbrev LoanCancelBridge (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance) :
    Prop :=
  ∀ {a b : Value} (c : GenChain D Δ Γ p a b),
    c.asLoanCancel?.isSome = true → (GenChain.asLoanCancelBlk? c).isSome = true

/-- ✅✅ **Residual G, discharged by the shipped lemma in one line.**  The
    50-line local re-proof at `Assembly.lean:297-344` is unnecessary:
    `GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel?` (`Step/BlockCancel.lean:248`,
    shipped) has this exact statement. -/
theorem loanCancelBridge_shipped {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : LoanCancelBridge D Δ Γ p :=
  fun c h => GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? c h

/-! ## §2 — the CONSUMER FIT, verified independently

The governing lesson: a bridge is worth nothing unless the consumer can apply it
with the hypotheses in scope.  `guardsOfViewFires` (`Assembly.lean:236`) applies
it at position 14 as `guard_isSome_of_view_loanCancel … (Hcancel w.1 h)`, where
`h : (GenChain.asLoanCancel? w.1).isSome = true` is the raw `ViewFires` disjunct.
Below is that exact crossing, re-proved from the two shipped facts — mirroring
`GlobalCoverage.guard_isSome_of_view_loanCancel'` (`HoleGuards.lean:625`). -/

open GlobalCoverage in
/-- ✅✅ **The consumer applies the bridge.**  From the raw fourteenth
    `ViewFires` disjunct (`asLoanCancel?`) to the guard `composeLoanCancel`, with
    exactly the hypotheses `composeFuel`'s fall-through has in scope. -/
theorem consumer_accepts_bridge {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.asLoanCancel? w.1).isSome = true) :
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true :=
  guard_isSome_of_view_loanCancel hwa hwb c hr hf w rec
    (loanCancelBridge_shipped w.1 hv)

end SectionALoanCancelBridge
end BorrowCheck.BC

/-! ## §3 — axiom audit -/

#print axioms BorrowCheck.BC.SectionALoanCancelBridge.loanCancelBridge_shipped
#print axioms BorrowCheck.BC.SectionALoanCancelBridge.consumer_accepts_bridge
