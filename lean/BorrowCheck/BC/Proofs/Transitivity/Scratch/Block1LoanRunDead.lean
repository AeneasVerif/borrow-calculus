import BorrowCheck.BC.Proofs.Transitivity.InteriorSplit

/-! # Deadness walks backwards along a mutable-loan run

⭐ **The fact that makes the W6 repair unconditional.**

`GenChain.MutLoanRightCancelInteriorData` needs `LftDead Γ α` to transport its
content child from `Γ.kill α` back to `Γ` (`Ctx.Le.kill_dead`).  That looks like
an extra hypothesis about the world.  It is not:

* the run's terminal element is a `Subtype-MutableLoan-Dead-Left` elimination,
  whose rule premise **is** `LftDead Γ α_end` (`BC/Subtyping.lean:330`);
* every structural element of the run exports
  `LftComp Γ p.reverse α β`, which at `p = .covariant` is literally
  `LftLe Γ α β` (`LftComp`, `BC/Subtyping.lean:32`);
* `LftDead.leDead : LftDead Γ α → LftLe Γ β α → LftDead Γ β`
  (`BC/Lifetime.lean:91`) therefore carries deadness **backwards**, one element
  at a time, from the elimination to the head of the run.

So `asMutLoanRunDeadLeft?` firing already *proves* the head loan's lifetime dead.
⛔ No `FrozenGC.splice?`, no `GCForgetRec`, no forgettability transport.

⚠ Covariance is essential and is not decoration: `SubtypeVT.descMutLoanDeadLeft?`
matches `mutLoanDeadLeft` at `covariant` but `mutLoanSame` at `contravariant`
(`Step/Loans.lean:3186`), and `mutLoanSame` carries **no** deadness premise.  The
statements below are therefore covariant-only.
-/

namespace BorrowCheck.BC
namespace Block1LoanRunDead

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the element: the elimination's own premise -/

/-- The dead-loan elimination's lifetime is dead — read straight off the rule.

⚠ Stated with `p` a **variable** plus `hp : p = .covariant`: `cases` on a `Gen`
at a literal variance fails on the `flip` constructor, whose index is
`p.reverse` (§41.6). -/
theorem lftDead_of_asMutLoanDeadLeftFirst? {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p = .covariant)
    (hs : g.asMutLoanDeadLeftFirst?.isSome = true) :
    LftDead Γ (g.asMutLoanDeadLeftFirst?.get hs).1 := by
  cases g with
  | base h =>
      subst hp
      cases h with
      | covariant h₀ =>
          cases h₀ with
          | mutLoanDeadLeft hv hv' hdead hin =>
              subst hv'
              exact hdead
          | _ => exact Bool.noConfusion hs
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Bool.noConfusion hs
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact Bool.noConfusion hs
  | flip _ => exact Bool.noConfusion hs
  | both _ _ => exact Bool.noConfusion hs

/-- Membership form, for use under a `cases hg : …` rewrite. -/
theorem lftDead_of_mem_asMutLoanDeadLeftFirst? {a b : Value}
    (g : Gen D Δ Γ .covariant a b) (v)
    (hv : g.asMutLoanDeadLeftFirst? = some v) : LftDead Γ v.1 := by
  have hs : g.asMutLoanDeadLeftFirst?.isSome = true := by
    rw [hv]
    rfl
  have hget : g.asMutLoanDeadLeftFirst?.get hs = v := by
    simp only [hv, Option.get_some]
  rw [← hget]
  exact lftDead_of_asMutLoanDeadLeftFirst? g rfl hs

/-! ## §2 — the run: deadness walks backwards -/

/-- ⭐ **The head of a mutable-loan run closed by a dead-loan elimination has a
dead lifetime.**  Structural induction on the chain; the step is one
`LftDead.leDead` against the element's own `LftComp`. -/
theorem lftDead_of_mem_asMutLoanRunDeadLeft? :
    {a b : Value} → (c : GenChain D Δ Γ .covariant a b) →
    ∀ w ∈ c.asMutLoanRunDeadLeft?, LftDead Γ w.1
  | _, _, .single g => by
      intro w hw
      rw [Option.mem_def] at hw
      cases hg : g.asMutLoanDeadLeftFirst? with
      | none =>
          rw [show (GenChain.single g).asMutLoanRunDeadLeft? = none by
                simp only [GenChain.asMutLoanRunDeadLeft?, hg]] at hw
          exact absurd hw (by simp)
      | some v =>
          have hw1 : w.1 = v.1 := by
            simp only [GenChain.asMutLoanRunDeadLeft?, hg,
              Option.some.injEq] at hw
            rw [← hw]
          rw [hw1]
          exact lftDead_of_mem_asMutLoanDeadLeftFirst? g v hg
  | _, _, .cons g t => by
      intro w hw
      rw [Option.mem_def] at hw
      cases hg : g.asMutLoanDeadLeftFirst? with
      | some v =>
          have hw1 : w.1 = v.1 := by
            simp only [GenChain.asMutLoanRunDeadLeft?, hg,
              Option.some.injEq] at hw
            rw [← hw]
          rw [hw1]
          exact lftDead_of_mem_asMutLoanDeadLeftFirst? g v hg
      | none =>
          cases hb : g.asMutLoanB? with
          | none =>
              rw [show (GenChain.cons g t).asMutLoanRunDeadLeft? = none by
                    simp only [GenChain.asMutLoanRunDeadLeft?, hg, hb]] at hw
              exact absurd hw (by simp)
          | some wB =>
              cases hr : t.asMutLoanRunDeadLeft? with
              | none =>
                  rw [show (GenChain.cons g t).asMutLoanRunDeadLeft? = none by
                        simp only [GenChain.asMutLoanRunDeadLeft?, hg, hb,
                          hr]] at hw
                  exact absurd hw (by simp)
              | some v =>
                  have hmid : Value.mutLoan wB.2.2.1 wB.2.2.2.1
                      = Value.mutLoan v.1 v.2.1 :=
                    wB.2.2.2.2.2.1.down.symm.trans v.2.2.1.down
                  have hα : wB.2.2.1 = v.1 := by injection hmid
                  have hdead : LftDead Γ wB.2.2.1 := by
                    rw [hα]
                    exact lftDead_of_mem_asMutLoanRunDeadLeft? t v hr
                  have hle : LftLe Γ wB.1 wB.2.2.1 := wB.2.2.2.2.2.2.1.down
                  have hw1 : w.1 = wB.1 := by
                    simp only [GenChain.asMutLoanRunDeadLeft?, hg, hb, hr,
                      Option.some.injEq] at hw
                    rw [← hw]
                  rw [hw1]
                  exact LftDead.leDead hdead hle

/-- The `Option.get` form, which is what
`GenChain.MutLoanRightCancelInteriorData.dead` asks for. -/
theorem lftDead_of_asMutLoanRunDeadLeft? {a b : Value}
    (c : GenChain D Δ Γ .covariant a b)
    (hs : c.asMutLoanRunDeadLeft?.isSome = true) :
    LftDead Γ (c.asMutLoanRunDeadLeft?.get hs).1 :=
  lftDead_of_mem_asMutLoanRunDeadLeft? c _ (Option.get_mem hs)

/-! ## §3 — the certificate needs no side condition

⭐ With §2 in hand the `dead` field is **derivable from the other two**, so a
`mutLoanRight` interior split with an elimination-closed run is *always* a
cancellation certificate.  That is what makes the closure theorem downstream
unconditional. -/
noncomputable def mutLoanRightCancelInteriorData_of_split {a b : Value}
    {c : GenChain D Δ Γ .covariant a b} (split : c.MutLoanRightInteriorSplit)
    (right_read : split.right.asMutLoanRunDeadLeft?.isSome = true) :
    c.MutLoanRightCancelInteriorData where
  split := split
  right_read := right_read
  dead := lftDead_of_asMutLoanRunDeadLeft? split.right right_read

end Block1LoanRunDead
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LoanRunDead.lftDead_of_asMutLoanDeadLeftFirst?
#print axioms BorrowCheck.BC.Block1LoanRunDead.lftDead_of_mem_asMutLoanDeadLeftFirst?
#print axioms BorrowCheck.BC.Block1LoanRunDead.lftDead_of_mem_asMutLoanRunDeadLeft?
#print axioms BorrowCheck.BC.Block1LoanRunDead.lftDead_of_asMutLoanRunDeadLeft?
#print axioms BorrowCheck.BC.Block1LoanRunDead.mutLoanRightCancelInteriorData_of_split
end Audit
