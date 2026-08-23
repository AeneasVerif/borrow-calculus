import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

/-!
  # `HOLE 1` and `HOLE 2` — the element quadrichotomy's negative facts

  Standalone home for `isIntro_excl` (HOLE 1) and `isElim_excl` (HOLE 2) of
  `Scratch/GlobalCoverage.lean`, kept out of that shared file so it stays
  mergeable.  The finished theorems are pasted back into `GlobalCoverage.lean`
  by the supervisor.

  ## Census (verified at source)

  On `Gen.base h` every element view reduces to a `SubtypeVT`/`SubtypeT`
  descent on `h`; on `subst`/`declSub`/`flip`/`both` the intro/elim views are
  `none`.  The `(variance, rule[s])` leaves at which each view fires are
  pairwise disjoint, so the four classes are mutually exclusive:

  * **intro**  `asMutLoanSameLast?`  : cov `mutLoanSame` · contra `mutLoanDeadLeft` · inv(`mutLoanSame`,`mutLoanDeadLeft`)
  * **intro**  `asShrLoanRightLast?` : cov `shrLoanRight` · contra `shrLoanDeadLeft` · inv(`shrLoanRight`,`shrLoanDeadLeft`)
  * **elim**   `asMutLoanDeadLeftFirst?` : cov `mutLoanDeadLeft` · contra `mutLoanSame` · inv(`mutLoanDeadLeft`,`mutLoanSame`)
  * **elim**   `asShrLoanDeadLeftFirst?` : cov `shrLoanDeadLeft` · contra `shrLoanRight` · inv(`shrLoanDeadLeft`,`shrLoanRight`)
  * **cmp**    box/tuple/adt/mutLoan/shrLoan/mutBorrow/shrBorrow, at cov/contra/inv of the matching rule
  * **gated**  `asMutLoanRightLast?` cov `mutLoanRight` · `asMutLoanRightFirst?` contra `mutLoanRight`
               · `asForgetGate?` cov {`bot`,`mutBorrowDeadRight`,`shrBorrowDeadRight`}
               · `asForgetGateFirst?` contra {`bot`,`mutBorrowDeadRight`,`shrBorrowDeadRight`}

  The invariant intro/elim leaves differ from each other only by the ORDER of
  the two children, so they never coincide.
-/

namespace BorrowCheck.BC
namespace GlobalCoverage
namespace HoleExcl

/- The full delegation chain of every element view, so `simp` reduces each
    view on a concrete `Gen.base (SubtypeVT.· (SubtypeT.· ..))` leaf. -/
attribute [local simp]
  Gen.asMutLoanSameLast? Gen.asShrLoanRightLast?
  Gen.asBoxB? Gen.asTupleB? Gen.asAdtHeader?
  Gen.asMutLoanB? Gen.asShrLoanB? Gen.asMutBorrowB? Gen.asShrBorrowB?
  Gen.asMutLoanDeadLeftFirst? Gen.asShrLoanDeadLeftFirst?
  Gen.asMutLoanRightLast? Gen.asForgetGate? Gen.asForgetGateFirst?
  Gen.asMutLoanRightFirst?
  Gen.asBoxF? Gen.asBox? SubtypeVT.asBox? SubtypeT.asBox?
  Gen.asTupleF? Gen.asTuple? SubtypeVT.asTuple? SubtypeT.asTuple?
  SubtypeVT.adtHeader? SubtypeT.adtHeader?
  Gen.asMutLoanF? Gen.asMutLoanBlk? Gen.asMutLoan? SubtypeVT.descMutLoan?
  SubtypeVT.descMutLoanSame?
  Gen.asShrLoanF? Gen.asShrLoanBlk? Gen.asShrLoan? SubtypeVT.descShrLoan?
  SubtypeVT.descShrLoanRight?
  Gen.asMutBorrowF? Gen.asMutBorrow? SubtypeVT.descMutBorrow?
  Gen.asShrBorrowF? Gen.asShrBorrowBlk? Gen.asShrBorrow? SubtypeVT.descShrBorrow?
  SubtypeVT.descMutLoanDeadLeft? SubtypeVT.descShrLoanDeadLeft?
  SubtypeVT.descMutLoanRight? SubtypeVT.descMutLoanRightFirst?
  SubtypeVT.asForgetGate? SubtypeVT.asForgetGateFirst?

theorem isIntro_excl (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (hg : Gen.IsIntro g) :
    ¬ Gen.IsCmp g hnr ∧ ¬ Gen.IsElim g ∧ ¬ Gen.IsGated g := by
  unfold Gen.IsIntro at hg
  unfold Gen.IsCmp Gen.IsElim Gen.IsGated
  cases g with
  | base h =>
      cases h with
      | covariant h₀ =>
          cases h₀ with
          | mutLoanSame hv hv' hin => exact ⟨by simp, by simp, by simp⟩
          | shrLoanRight hv hv' hin => exact ⟨by simp, by simp, by simp⟩
          | _ => exact absurd hg (by simp)
      | contravariant h₀ =>
          cases h₀ with
          | mutLoanDeadLeft hv hv' hd hin => exact ⟨by simp, by simp, by simp⟩
          | shrLoanDeadLeft hv hv' hd hin => exact ⟨by simp, by simp, by simp⟩
          | _ => exact absurd hg (by simp)
      | invariant h₀ h₁ =>
          cases h₀ with
          | mutLoanSame hv hv' hin =>
              cases h₁ with
              | mutLoanDeadLeft hw hw' hd hin' => exact ⟨by simp, by simp, by simp⟩
              | _ => exact absurd hg (by simp)
          | shrLoanRight hv hv' hin =>
              cases h₁ with
              | shrLoanDeadLeft hw hw' hd hin' => exact ⟨by simp, by simp, by simp⟩
              | _ => exact absurd hg (by simp)
          | _ => exact absurd hg (by simp)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg (by simp)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg (by simp)
  | flip _ => exact absurd hg (by simp)
  | both _ _ => exact absurd hg (by simp)

theorem isElim_excl (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (hg : Gen.IsElim g) :
    ¬ Gen.IsCmp g hnr ∧ ¬ Gen.IsIntro g ∧ ¬ Gen.IsGated g := by
  unfold Gen.IsElim at hg
  unfold Gen.IsCmp Gen.IsIntro Gen.IsGated
  cases g with
  | base h =>
      cases h with
      | covariant h₀ =>
          cases h₀ with
          | mutLoanDeadLeft hv hv' hd hin => exact ⟨by simp, by simp, by simp⟩
          | shrLoanDeadLeft hv hv' hd hin => exact ⟨by simp, by simp, by simp⟩
          | _ => exact absurd hg (by simp)
      | contravariant h₀ =>
          cases h₀ with
          | mutLoanSame hv hv' hin => exact ⟨by simp, by simp, by simp⟩
          | shrLoanRight hv hv' hin => exact ⟨by simp, by simp, by simp⟩
          | _ => exact absurd hg (by simp)
      | invariant h₀ h₁ =>
          cases h₀ with
          | mutLoanDeadLeft hv hv' hd hin =>
              cases h₁ with
              | mutLoanSame hw hw' hin' => exact ⟨by simp, by simp, by simp⟩
              | _ => exact absurd hg (by simp)
          | shrLoanDeadLeft hv hv' hd hin =>
              cases h₁ with
              | shrLoanRight hw hw' hin' => exact ⟨by simp, by simp, by simp⟩
              | _ => exact absurd hg (by simp)
          | _ => exact absurd hg (by simp)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg (by simp)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg (by simp)
  | flip _ => exact absurd hg (by simp)
  | both _ _ => exact absurd hg (by simp)

/-! ## Priority 1 — the consumer-shaped implication and `PairResidual`

`not_isElim_of_isCmp` is the contrapositive of `isElim_excl`'s first conjunct,
in the form the assembly's comparison branch consumes. -/

/-- **A comparison element is not an elimination.**  Consumer form of
    `isElim_excl`'s `¬ Gen.IsCmp` conjunct, contraposed. -/
theorem not_isElim_of_isCmp (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none)
    (hc : Gen.IsCmp g hnr) : ¬ Gen.IsElim g :=
  fun he => (isElim_excl g hnr he).1 hc

/-- **`PairResidual`, discharged from `NoStrandedElim` in the comparison
    branch.**  This is how the assembly's `cons` case closes `headMoves g t`
    when its head `g` is a comparison: `NoStrandedElim` on the `cons` gives
    `t.headIsElim → Gen.IsElim g ∨ headMoves g t`, and the left disjunct is
    refuted by `not_isElim_of_isCmp`.

    ⚠ The bare `PairResidual` (`∀ g t, t.headIsElim → headMoves g t`) is **not**
    a theorem: `headMoves g t` unfolds to `g.pairStep?`/`g.pairContract?` firing,
    which requires `g` to be a comparison — an introduction head against an
    elimination tail does not move.  The residual is dischargeable only with the
    comparison hypothesis and the `NoStrandedElim` step, both present in the
    assembly's `cons` case. -/
theorem pairMoves_of_isCmp_headElim (g : Gen D Δ Γ p a m) (hnr : g.isRefl? = none)
    (hc : Gen.IsCmp g hnr) (t : GenChain D Δ Γ p m b)
    (hns : (GenChain.cons g t).NoStrandedElim) (he : t.headIsElim) :
    GenChain.headMoves g t ∨ (GenChain.cons g t).endElimFires :=
  (hns.1 he).resolve_left (not_isElim_of_isCmp g hnr hc)

end HoleExcl
end GlobalCoverage
end BorrowCheck.BC
