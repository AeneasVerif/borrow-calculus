/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ConsCover —
  ⭐ laneBlock1's SEVENTH working module (UNREGISTERED — do not add to `Scratch.lean`).

  ⭐⭐ HARDENING the 20th-arm argument against `AdmittedState.not_isSingle`
  (`AdmittedWitness.lean`): no admitted state's `w.1` is a `.single`
  (`normaliseFullFlip`'s `.inr` output is always a `cons`). ⇒ the seventh-pass
  witness — an *isolated single* `subst`@`.mutBorrow` — is out of domain.

  ⭐ But the argument **generalises to a `cons`** and survives:
  * `composeField` on a `cons` ADT parent (`not_isSingle` ⇒ every parent IS a cons)
    produces **`cons` field chains** (`GenChain.asAdtField?`'s `cons` arm builds
    `.cons (w.fs k) …`, `Step/Fields.lean:2320`), so `rec` is handed a `cons`
    all-`subst`@`.mutBorrow` field chain, never a single;
  * `composeMutBorrow`'s `GenChain.asMutBorrow?` on a `cons` keys off the HEAD's
    `asMutBorrowB?` (`Step/Loans.lean:1516`), which is `none` on a block — so it
    declines whatever the tail is (`substMutBorrow_cons_asMutBorrow_none` below);
  * the structural arms key off the endpoints, both `.mutBorrow` here, so decline.
  ⇒ a `cons` all-`subst`@`.mutBorrow` field chain is an **in-domain** (cons,
  reachable via `Reachable.adtField`) `¬ blockView` state that no arm covers.
  The 20th arm is STILL FORCED; `not_isSingle` refutes the single *witness*, not
  the *argument*. See `reports/report-laneBlock1-empty.md` (tenth pass).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Cover

namespace BorrowCheck.BC
namespace Block1ConsCover

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §K — `composeMutBorrow` declines on a `cons` headed by a `subst`@`.mutBorrow` -/

/-- ⭐⭐ **`GenChain.asMutBorrow?` declines a `cons` whose head is a
    `subst`@`.mutBorrow` block, for ANY tail.**  The `cons` arm keys off the
    head's `asMutBorrowB?` (`= none` on the block), so `composeMutBorrow` cannot
    serve any chain — single OR cons — headed by the block. This is the
    `not_isSingle`-proof form of `Block1Cover.single_substMutBorrow_asMutBorrow_none`. -/
theorem substMutBorrow_cons_asMutBorrow_none {p : Variance} {mm bb : Value}
    (T_d : TypeDecl) (β₀ : Option Lifetime) (σp σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (t : GenChain D Δ Γ p mm bb)
    (hmm : mm = (Value.mutBorrow β₀ σp σc).substDecl T_d αs' τs') :
    GenChain.asMutBorrow? (GenChain.cons
      (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
        αs αs' τs τs' hv hwf har hα hτsh hok ps)
      (hmm ▸ t)) = none := by
  simp only [GenChain.asMutBorrow?, Block1Reach.substMutBorrow_asMutBorrowB_none]

end Block1ConsCover
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1ConsCover.substMutBorrow_cons_asMutBorrow_none
-- ⭐ wrap-exercising positive control (defect 7).
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
