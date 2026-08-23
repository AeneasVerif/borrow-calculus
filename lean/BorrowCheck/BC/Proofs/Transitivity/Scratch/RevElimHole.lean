import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

/-!
  # The reversal→normalise hole in `bc-stranded`'s flip argument

  `reverseAux`/`reverse` wrap every element in `Gen.flip` (`SubtypeTGen.lean:431`),
  and a `flip` is never an elim (`bc-stranded`'s `not_isElim_flip`).  BUT the
  `normalise` `Reachable` descent runs `Gen.pushFlip?`, whose `.flip (.base h)`
  arm returns `base h.reverseVariance` (`PushFlip.lean:98-116`) — a genuine
  `base`, no longer a `flip`.  For `h = covariant (mutLoanSame …)` that base is
  `contravariant (mutLoanSame …)`, which **IS a dead-left elimination**
  (`descMutLoanDeadLeft?`'s contravariant arm fires on `mutLoanSame`,
  `Step/Loans.lean:2353`).

  So after `mutLoanRightFront` THEN `normalise`, a reversed covariant
  introduction becomes a `base` elimination — `not_isElim_flip` no longer
  applies, and the block-left-of-elim adjacency (the reverse of the reachable
  intro-block witness `[intro, block]`) can arise.
-/

namespace BorrowCheck.BC
namespace GlobalCoverage
namespace HoleExcl

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- **The crux: a contravariant `mutLoanSame` — what a reversed-then-normalised
    covariant introduction becomes — is a genuine dead-left ELIMINATION.**  It is
    a `base` (so `isElim_isBase` is satisfied) and no longer a `flip` (so
    `not_isElim_flip` does not apply). -/
theorem contra_mutLoanSame_isElim {a b : Value} {α : Option Lifetime}
    {τ τ' : Value} (hv : a = τ) (hv' : b = .mutLoan α τ')
    (hin : SubtypeT D Δ Γ τ τ') :
    Gen.IsElim (Gen.base (Γ := Γ) (p := .contravariant)
      (.contravariant (.mutLoanSame hv hv' hin))) := by
  subst hv; subst hv'
  left
  simp [Gen.asMutLoanDeadLeftFirst?, SubtypeVT.descMutLoanDeadLeft?]

end HoleExcl
end GlobalCoverage
end BorrowCheck.BC
