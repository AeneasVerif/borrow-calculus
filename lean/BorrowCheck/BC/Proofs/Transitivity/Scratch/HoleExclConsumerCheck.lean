import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleCompare
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleExcl

/-!
  # Consumer-applicability checks for residual C (`PairResidual`)

  The supervisor's rule: a residual lemma is worthless unless the CONSUMER can
  apply it with the hypotheses it actually has in scope.  This file discharges
  `hole12`'s `Hpair` argument **inline**, using only what `Assembly.viewFiresA`'s
  comparison branch has in context (`hc : Gen.IsCmp g hnr.1` from
  `elem_quadrichotomy`, and `hse' : t.headIsElim → Gen.IsElim g ∨ headMoves g t`
  from destructuring `NoStrandedElim`).  It calls the REAL `hole12`, so a green
  build proves the global `PairResidual` hypothesis can be dropped from
  `viewFiresA` / `globalCoverageA` and replaced by this inline term.
-/

namespace BorrowCheck.BC
namespace GlobalCoverage
namespace HoleExcl

open HoleCompare

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m b : Value}

/-- **The exact `Hpair` argument `hole12` wants, built inline from the comparison
    branch's context.**  No global `PairResidual` needed. -/
theorem hole12_pairArg_of_isCmp (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : (GenChain.cons g t).NoRefl) (hc : Gen.IsCmp g hnr.1)
    (hse : t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t) :
    t.headIsElim → GenChain.headMoves g t :=
  fun he => (hse he).resolve_left (not_isElim_of_isCmp g hnr.1 hc)

/-- **`hole12` fully applied with `Hpair` discharged inline.**  Every hypothesis
    here is present in `Assembly.viewFiresA`'s comparison branch; calling the real
    `hole12` proves the comparison branch closes without a global `PairResidual`. -/
theorem hole12_without_pairResidual (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hc : Gen.IsCmp g hnr.1) (hIH : t.ViewFires hnr.2 hD ctor)
    (Hfield : (t.asAdtField? hD ctor).isSome = true →
      (GenChain.cons g t).ViewFires hnr hD ctor)
    (Hgated : p ≠ .covariant → t.gatedAtClaimedEnd →
      (GenChain.cons g t).ViewFires hnr hD ctor)
    (hse : t.headIsElim → Gen.IsElim g ∨ GenChain.headMoves g t) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  hole12 g t hD ctor hnr hc hIH Hfield Hgated
    (fun he => (hse he).resolve_left (not_isElim_of_isCmp g hnr.1 hc))

end HoleExcl
end GlobalCoverage
end BorrowCheck.BC
