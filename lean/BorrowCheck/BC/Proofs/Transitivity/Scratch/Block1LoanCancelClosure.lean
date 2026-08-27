import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanW6

/-! # ⭐⭐ CLOSURE — the elimination-tailed loan family is served for EVERY head

⛔ **Why this module exists instead of a W7.**  The `Hgf` loan residual has been
refuted five times — W2, W3, W4, W5, W6 — and every witness had the same shape

```text
[ ⟨loan-intro head⟩ , ⟨structural loan run⟩ , ⟨dead-loan elimination⟩ ]
```

with only the **head** changing (`mutLoanSame` in W4, `mutLoanRight` in W6; the
two refuters differ in nothing else).  Widening the escape once per head is a
losing game.  This module ends it by quantifying the head:

* `loanIntroEndReads_single_iff` — ⭐ the **enumeration lemma**.  `HeadIsLoanIntroP`
  is `Gen.IsIntro ∨ asMutLoanRightLast?`, i.e. exactly `asMutLoanSameLast?`,
  `asShrLoanRightLast?`, `asMutLoanRightLast?`, and those are **precisely** the
  three chain end-readers `asMutLoanSame?`, `asShrLoanRight?`, `asMutLoanRight?`
  that the three `LoanCancelInteriorData` arms consume.  There is no fourth.
* `nonempty_loanCancelInteriorData_of_reads` — the 3 × 2 case analysis.  Three of
  the six combinations are **structurally impossible** (a midpoint cannot be both
  a `mutLoan` and a `shrLoan`), and the remaining three are the three arms.
* `w6Escape_of_headIntro_of_runTail` — the closure corollary: a loan-intro head
  followed by an elimination-closed run **always** escapes.

⭐ The arm is head-agnostic — `composeInteriorLoanCancel` returns `rec d.child`
and `d.child` carries the parent's own endpoints whichever head produced it — so
nothing beyond the certificate had to be generalised.

⇒ **A W7 of this shape is impossible.**  The class is closed, not open-ended:
any future refutation of the loan residual must change the *tail* or the
*polarity*, not the head.

⚠ Scope, stated honestly.  This closes the family by **head**.  It does not claim
`LoanPrefixScanW6` itself is true: that statement also quantifies over chains
whose tail is *not* an elimination-closed run, and this lane has no evidence
either way about those.  What is proved here is that the specific mechanism that
produced W2–W6 cannot produce a W7.
-/

namespace BorrowCheck.BC
namespace Block1LoanCancelClosure

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the two quantified conditions -/

/-- ⭐ **A loan introduction is readable at the chain's end** — the head
condition, quantified over all three introduction rules rather than enumerated
case by case. -/
def GenChain.LoanIntroEndReads {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) : Prop :=
  c.asMutLoanSame?.isSome = true ∨ c.asShrLoanRight?.isSome = true ∨
    c.asMutLoanRight?.isSome = true

/-- **The tail is a structural loan run closed by a dead-loan elimination** —
the shape every refuting witness had. -/
def GenChain.LoanRunDeadLeft {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) : Prop :=
  c.asMutLoanRunDeadLeft?.isSome = true ∨
    c.asShrLoanRunDeadLeft?.isSome = true

/-! ## §2 — ⭐ the enumeration lemma: exactly three heads, exactly three readers -/

theorem single_asMutLoanSame?_isSome_iff {a b : Value}
    (g : Gen D Δ Γ .covariant a b) :
    (GenChain.single g).asMutLoanSame?.isSome = true ↔
      g.asMutLoanSameLast?.isSome = true := by
  cases hg : g.asMutLoanSameLast? with
  | none =>
      simp only [GenChain.asMutLoanSame?, hg, Option.isSome_none,
        Bool.false_eq_true]
  | some w =>
      simp only [GenChain.asMutLoanSame?, hg, Option.isSome_some]

theorem single_asShrLoanRight?_isSome_iff {a b : Value}
    (g : Gen D Δ Γ .covariant a b) :
    (GenChain.single g).asShrLoanRight?.isSome = true ↔
      g.asShrLoanRightLast?.isSome = true := by
  cases hg : g.asShrLoanRightLast? with
  | none =>
      simp only [GenChain.asShrLoanRight?, hg, Option.isSome_none,
        Bool.false_eq_true]
  | some w =>
      simp only [GenChain.asShrLoanRight?, hg, Option.isSome_some]

theorem single_asMutLoanRight?_isSome_iff {a b : Value}
    (g : Gen D Δ Γ .covariant a b) :
    (GenChain.single g).asMutLoanRight?.isSome = true ↔
      g.asMutLoanRightLast?.isSome = true := by
  cases hg : g.asMutLoanRightLast? with
  | none =>
      simp only [GenChain.asMutLoanRight?, hg, Option.isSome_none,
        Bool.false_eq_true]
  | some w =>
      simp only [GenChain.asMutLoanRight?, hg, Option.isSome_some]

/-- ⭐⭐ **THE ENUMERATION LEMMA.**  "The head is a loan introduction" and "the
one-element prefix end-reads for some loan introduction" are the **same
condition**.  Both directions are proved, so this is an exhaustiveness
statement, not a sufficiency one: there is no loan-intro head outside the three
readers, and no reader that fires on a non-intro head. -/
theorem loanIntroEndReads_single_iff {a b : Value}
    (g : Gen D Δ Γ .covariant a b) :
    GenChain.LoanIntroEndReads (GenChain.single g) ↔
      (Gen.IsIntro g ∨ g.asMutLoanRightLast?.isSome = true) := by
  constructor
  case mp =>
    intro h
    rcases h with hms | hsr | hmr
    case inl =>
      exact Or.inl (Or.inl ((single_asMutLoanSame?_isSome_iff g).mp hms))
    case inr.inl =>
      exact Or.inl (Or.inr ((single_asShrLoanRight?_isSome_iff g).mp hsr))
    case inr.inr =>
      exact Or.inr ((single_asMutLoanRight?_isSome_iff g).mp hmr)
  case mpr =>
    intro h
    rcases h with (hms | hsr) | hmr
    case inl.inl =>
      exact Or.inl ((single_asMutLoanSame?_isSome_iff g).mpr hms)
    case inl.inr =>
      exact Or.inr (Or.inl ((single_asShrLoanRight?_isSome_iff g).mpr hsr))
    case inr =>
      exact Or.inr (Or.inr ((single_asMutLoanRight?_isSome_iff g).mpr hmr))

/-- The head condition of the residual, transferred to the one-element prefix. -/
theorem loanIntroEndReads_of_headIsLoanIntroP {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (h : (GenChain.cons g t).HeadIsLoanIntroP) :
    GenChain.LoanIntroEndReads (GenChain.single g) :=
  (loanIntroEndReads_single_iff g).mpr h

/-! ## §3 — the midpoint pins the mutable/shared side

⭐ This is why the case analysis is 3 × 2 and not 3 × 2 *with a matching
hypothesis*: three of the six combinations are impossible because a value cannot
be both a `mutLoan` and a `shrLoan`. -/

theorem mid_mutLoan_of_asMutLoanSame? {a m : Value}
    (left : GenChain D Δ Γ .covariant a m)
    (h : left.asMutLoanSame?.isSome = true) :
    ∃ α τ, m = Value.mutLoan α τ :=
  ⟨_, _, (left.asMutLoanSame?.get h).2.2.2.1.down⟩

theorem mid_mutLoan_of_asMutLoanRight? {a m : Value}
    (left : GenChain D Δ Γ .covariant a m)
    (h : left.asMutLoanRight?.isSome = true) :
    ∃ α τ, m = Value.mutLoan α τ :=
  ⟨_, _, (left.asMutLoanRight?.get h).2.2.2.1.down⟩

theorem mid_shrLoan_of_asShrLoanRight? {a m : Value}
    (left : GenChain D Δ Γ .covariant a m)
    (h : left.asShrLoanRight?.isSome = true) :
    ∃ α τ, m = Value.shrLoan α τ :=
  ⟨_, _, (left.asShrLoanRight?.get h).2.2.2.1.down⟩

theorem mid_mutLoan_of_asMutLoanRunDeadLeft? {m b : Value}
    (right : GenChain D Δ Γ .covariant m b)
    (h : right.asMutLoanRunDeadLeft?.isSome = true) :
    ∃ α τ, m = Value.mutLoan α τ :=
  ⟨_, _, (right.asMutLoanRunDeadLeft?.get h).2.2.1.down⟩

theorem mid_shrLoan_of_asShrLoanRunDeadLeft? {m b : Value}
    (right : GenChain D Δ Γ .covariant m b)
    (h : right.asShrLoanRunDeadLeft?.isSome = true) :
    ∃ α τ, m = Value.shrLoan α τ :=
  ⟨_, _, (right.asShrLoanRunDeadLeft?.get h).2.2.1.down⟩

/-- A midpoint cannot be both a mutable and a shared loan. -/
theorem not_mutLoan_and_shrLoan {m : Value}
    (hm : ∃ α τ, m = Value.mutLoan α τ)
    (hs : ∃ α τ, m = Value.shrLoan α τ) : False := by
  obtain ⟨α, τ, hα⟩ := hm
  obtain ⟨β, σ, hβ⟩ := hs
  rw [hα] at hβ
  exact Value.noConfusion hβ

/-! ## §4 — ⭐⭐ THE CLOSURE THEOREM -/

/-- ⭐⭐ **CLOSURE.**  Any covariant chain that splits into a prefix on which
*some* loan-introduction end-reader fires and a suffix that is a loan run closed
by a dead-loan elimination carries a `LoanCancelInteriorData` — hence is served
by `Block1InteriorLoanCancelArm.composeInteriorLoanCancel`.

⭐ **The head is quantified, not enumerated.**  The three readers are handled
uniformly by the three arms, the three cross combinations are refuted by the
midpoint, and the `mutRight` arm needs **no** side condition because
`Block1LoanRunDead` derives its deadness from the run itself.

⇒ There is no head shape left over, so no W7 of this family can exist. -/
theorem nonempty_loanCancelInteriorData_of_reads {a m b : Value}
    (left : GenChain D Δ Γ .covariant a m)
    (right : GenChain D Δ Γ .covariant m b)
    (hL : GenChain.LoanIntroEndReads left)
    (hR : GenChain.LoanRunDeadLeft right) :
    Nonempty ((left.append right).LoanCancelInteriorData) := by
  rcases hL with hms | hsr | hmr
  case inl =>
    rcases hR with hmutRun | hshrRun
    case inl =>
      exact ⟨.mutable
        { split :=
            { mid := m
              left := left
              right := right
              whole := rfl
              left_read := hms }
          right_read := hmutRun }⟩
    case inr =>
      exact absurd (mid_shrLoan_of_asShrLoanRunDeadLeft? right hshrRun)
        (fun hs => not_mutLoan_and_shrLoan
          (mid_mutLoan_of_asMutLoanSame? left hms) hs)
  case inr.inl =>
    rcases hR with hmutRun | hshrRun
    case inl =>
      exact absurd (mid_mutLoan_of_asMutLoanRunDeadLeft? right hmutRun)
        (fun hm => not_mutLoan_and_shrLoan hm
          (mid_shrLoan_of_asShrLoanRight? left hsr))
    case inr =>
      exact ⟨.shared
        { split :=
            { mid := m
              left := left
              right := right
              whole := rfl
              left_read := hsr }
          right_read := hshrRun }⟩
  case inr.inr =>
    rcases hR with hmutRun | hshrRun
    case inl =>
      exact ⟨.mutRight
        (Block1LoanRunDead.mutLoanRightCancelInteriorData_of_split
          { mid := m
            left := left
            right := right
            whole := rfl
            left_read := hmr }
          hmutRun)⟩
    case inr =>
      exact absurd (mid_shrLoan_of_asShrLoanRunDeadLeft? right hshrRun)
        (fun hs => not_mutLoan_and_shrLoan
          (mid_mutLoan_of_asMutLoanRight? left hmr) hs)

/-- ⭐ **The closure corollary, on the residual's own shape.**  For **every**
loan-intro head `g` — quantified — a chain `g :: t` whose tail `t` is an
elimination-closed loan run escapes.  W4's `[mutLoanSame, subst@mutLoan,
mutLoanDeadLeft]` and W6's `[mutLoanRight, subst@mutLoan, mutLoanDeadLeft]` are
two instances of this one theorem. -/
theorem w6Escape_of_headIntro_of_runTail {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (hhead : (GenChain.cons g t).HeadIsLoanIntroP)
    (hrun : GenChain.LoanRunDeadLeft t) :
    Block1HloanW6.W6Escape (GenChain.cons g t) :=
  Or.inr (Or.inr (Or.inr (Or.inr
    (nonempty_loanCancelInteriorData_of_reads (GenChain.single g) t
      (loanIntroEndReads_of_headIsLoanIntroP g t hhead) hrun))))

/-- ⛔ **The standing check that the closure covers the two known refuters.**
Both enter through the *same* theorem, differing only in the head. -/
theorem w4_and_w6_refuters_are_instances :
    Block1HloanW6.W6Escape Block1HloanClose.ReachRightCancelChain ∧
      Block1HloanW6.W6Escape Block1HloanClose.ReachCancelChain :=
  ⟨w6Escape_of_headIntro_of_runTail Block1HloanClose.ReachRightElem
      (.cons Block1HloanClose.ReachConcreteBlock
        (.single Block1HloanClose.ReachDeadElem))
      Block1HloanClose.ReachRightCancel_headIntro
      (Or.inl Block1HloanW6.ReachRightSuffix_runDeadLeft),
   w6Escape_of_headIntro_of_runTail Block1HloanClose.ReachHeadElem
      (.cons Block1HloanClose.ReachConcreteBlock
        (.single Block1HloanClose.ReachDeadElem))
      Block1HloanClose.ReachCancel_headIntro
      (Or.inl Block1HloanW6.ReachRightSuffix_runDeadLeft)⟩

end Block1LoanCancelClosure
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LoanCancelClosure.single_asMutLoanSame?_isSome_iff
#print axioms BorrowCheck.BC.Block1LoanCancelClosure.single_asShrLoanRight?_isSome_iff
#print axioms BorrowCheck.BC.Block1LoanCancelClosure.single_asMutLoanRight?_isSome_iff
#print axioms BorrowCheck.BC.Block1LoanCancelClosure.loanIntroEndReads_single_iff
#print axioms BorrowCheck.BC.Block1LoanCancelClosure.loanIntroEndReads_of_headIsLoanIntroP
#print axioms BorrowCheck.BC.Block1LoanCancelClosure.not_mutLoan_and_shrLoan
#print axioms BorrowCheck.BC.Block1LoanCancelClosure.nonempty_loanCancelInteriorData_of_reads
#print axioms BorrowCheck.BC.Block1LoanCancelClosure.w6Escape_of_headIntro_of_runTail
#print axioms BorrowCheck.BC.Block1LoanCancelClosure.w4_and_w6_refuters_are_instances
end Audit
