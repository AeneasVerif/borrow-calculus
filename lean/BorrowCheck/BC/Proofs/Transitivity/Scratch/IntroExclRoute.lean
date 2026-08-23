import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

/-!
  # Does the exclusivity route rescue residual D?  — the decisive check

  The proposed route: in `hole13`'s `t.headIsIntro` sub-branch, use the tail's
  induction hypothesis `t.ViewFires` and `isIntro_excl` to force the fired chain
  view to be an END-READ introduction (`asMutLoanSame?`/`asShrLoanRight?`), the
  way `not_isElim_of_isCmp` forced the comparison branch for residual C.

  **Answer: the route does NOT yield residual D.**  `isIntro_excl` constrains
  the tail's **HEAD** element, but `asMutLoanSame?`/`asShrLoanRight?` read the
  tail's **LAST** element.  A tail can be a **loan cancellation** — an
  introduction immediately followed by a dead-left elimination — whose head is
  an introduction (so `headIsIntro` holds) and whose `ViewFires` holds via the
  `asLoanCancel?` disjunct (so the IH DOES supply it — unlike the stranded-block
  counterexample, which fires nothing), yet whose last element is the
  elimination, so **both** end-read targets decline.

  Hence `t.headIsIntro ∧ t.ViewFires → asMutLoanSame? ∨ asShrLoanRight?` is
  FALSE, and no application of `isIntro_excl` (an element-level fact about the
  head) can repair it.
-/

namespace BorrowCheck.BC
namespace GlobalCoverage
namespace HoleExcl

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- **The loan-cancel tail refutes the exclusivity route.**

    For any two-element tail `t = cons g (single h)` whose

    * head `g` is an introduction (`hg`), so `t.headIsIntro` holds, and
    * first pair cancels (`hcancel`), so `t.asLoanCancel?` fires and hence
      `t.ViewFires` holds — the IH genuinely supplies it, and
    * last element `h` is neither end-read introduction (`hhm`, `hhs`),

    both end-read targets decline.  So `headIsIntro ∧ ViewFires` does not imply
    the target, and the route cannot produce residual D.

    ⚠⚠ **`hhblk` is NEW, forced by `lanefg2`'s R1 fold.**  `GenChain.asMutLoanSame?`
    now also reads the trailing element as a *mutable-loan block*
    (`GenChain.endReadArm?`), so "`h` is not an introduction" no longer suffices
    to make the view decline: `h` must additionally not be a mutable-loan block.
    Without `hhblk` the statement is **false**.  The instantiation below supplies
    it by `rfl` (a covariant dead-left elimination has a non-loan right end).

    ⚠ The hypotheses are jointly SATISFIABLE: `g = base (covariant (mutLoanSame …))`
    (an introduction) and `h = base (covariant (mutLoanDeadLeft …))` (a
    covariant dead-left elimination) cancel — this is exactly `pairStep`'s row 1
    (`Gen.pairStep?_isSome_row1`, `Step/Loans.lean`) — and a covariant
    `mutLoanDeadLeft` has `asMutLoanSameLast? = asShrLoanRightLast? = none`. -/
theorem route_refuted_by_loanCancel {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hg : g.asMutLoanSameLast?.isSome = true)
    (hcancel : (GenChain.cons g (GenChain.single h)).asLoanCancel?.isSome = true)
    (hhm : h.asMutLoanSameLast? = none)
    (hhblk : h.asMutLoanBlk? = none)
    (hhsblk : h.asShrLoanBlk? = none)
    (hhs : h.asShrLoanRightLast? = none) :
    (GenChain.cons g (GenChain.single h)).headIsIntro
      ∧ (GenChain.cons g (GenChain.single h)).asLoanCancel?.isSome = true
      ∧ (GenChain.cons g (GenChain.single h)).asMutLoanSame?.isSome = false
      ∧ (GenChain.cons g (GenChain.single h)).asShrLoanRight?.isSome = false := by
  refine ⟨?_, hcancel, ?_, ?_⟩
  · simp only [GenChain.headIsIntro, Gen.IsIntro]
    exact Or.inl hg
  · simp only [GenChain.asMutLoanSame?_cons_single_eq_none g h hhm
      (GenChain.endReadArm?_eq_none_of_blk g h hhblk), Option.isSome_none]
  · first
      | simp only [GenChain.asShrLoanRight?_cons_single_eq_none g h hhs
          (GenChain.shrEndReadArm?_eq_none_of_blk g h hhsblk), Option.isSome_none]
      | simp only [GenChain.asShrLoanRight?, hhs, Option.isSome_none]

/-- **The counterexample is genuinely inhabited.**  Given only the minimal
    ambient data any real loan cancellation needs — a dead lifetime `α` and two
    subtyping derivations — the covariant chain
    `base (mutLoanSame) :: base (mutLoanDeadLeft)` satisfies the route-breaking
    profile.  No view is assumed; every fact is discharged from the shipped
    constructor lemmas.  So `t.headIsIntro ∧ t.ViewFires ∧ ¬target` is REALIZED,
    not merely consistent. -/
theorem loanCancel_tail_realized {α : Option Lifetime} {τ τ' τ₃ : Value}
    (hd : LftDead Γ α) (hin : SubtypeT D Δ Γ τ τ') (hin' : SubtypeT D Δ Γ τ' τ₃) :
    let g : Gen D Δ Γ .covariant τ (.mutLoan α τ') :=
      Gen.base (.covariant (.mutLoanSame rfl rfl hin))
    let h : Gen D Δ Γ .covariant (.mutLoan α τ') τ₃ :=
      Gen.base (.covariant (.mutLoanDeadLeft rfl rfl hd hin'))
    (GenChain.cons g (GenChain.single h)).headIsIntro
      ∧ (GenChain.cons g (GenChain.single h)).asLoanCancel?.isSome = true
      ∧ (GenChain.cons g (GenChain.single h)).asMutLoanSame?.isSome = false
      ∧ (GenChain.cons g (GenChain.single h)).asShrLoanRight?.isSome = false := by
  intro g h
  refine route_refuted_by_loanCancel g h ?_ ?_ ?_ ?_ ?_ ?_
  · exact Gen.asMutLoanSameLast?_isSome_mutLoanSame rfl rfl hin
  · have hps := Gen.pairStep?_isSome_row1 (Γ := Γ) rfl rfl hin rfl rfl hd hin'
    simp only [GenChain.asLoanCancel?]
    cases hc : g.pairStep? h with
    | none => rw [hc] at hps; exact absurd hps (by simp)
    | some _ => rfl
  · exact Gen.asMutLoanSameLast?_none_mutLoanDeadLeft rfl rfl hd hin'
  · rfl
  · rfl
  · rfl

end HoleExcl
end GlobalCoverage
end BorrowCheck.BC
