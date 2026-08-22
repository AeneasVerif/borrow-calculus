/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleCompare —
  **HOLE 12 / HOLE 13 of `Scratch/GlobalCoverage.lean`: the stated blocker,
  removed.**

  Both holes reduce to two things:

  * **(a)** getting the induction hypothesis on the tail `t` from the hypotheses
    held at `cons g t` — blocked, per `GlobalCoverage.lean:707-711`, by
    `t.Reachable`;
  * **(b)** a three-way analysis of *which* view the tail fires.

  **This module closes (a)**, by exactly the route the hole's own docstring
  proposes:

  > The honest fix is to weaken this theorem's `Reachable` hypothesis to the
  > three facts actually used (`Normal`, `FlipFree`, `AllUses NDS` via
  > `NoDeclSub.reachable_allUses_noDeclSub_uncond`), all three of which *are*
  > elementwise and so restrict to the tail.

  ⚠ **It deliberately imports only SHIPPED modules**, not
  `Scratch/GlobalCoverage.lean`, because that module does not currently
  elaborate in this clone.

  ⚠ **Clone state, read from source, 2026-08-22.**
  `Scratch/BlockAdjacency.lean` — which `GlobalCoverage.lean` imports — fails to
  elaborate: it uses `GenChain.forgetGateBackOr?`, which *is* defined, at
  `Transitivity/FrontWalk.lean:282`, but
  (i) `FrontWalk.lean` is imported by **nothing** — not by
      `Proofs/Transitivity.lean`, not by `BlockAdjacency.lean`; and
  (ii) adding that import does **not** fix it: the call sites at
      `BlockAdjacency.lean:835` and `:943` then fail with
      *"Application type mismatch"*, so `BlockAdjacency` was written against a
      **different** `forgetGateBackOr?` — presumably the one in
      `Transitivity/ForgetBlock.lean`, which is **absent** from this worktree.
  Neither file is mine; this is reported, not repaired.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace HoleCompare

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {p : Variance} {a b m : Value}

/-! # §1 — `Reachable` does not restrict to the tail; the replacement does

**Read from source.**  `GenChain.Reachable` (`SubtypeTReachable.lean:84-246`) has
**20 constructors**: the compose entry, one per descent, and the two splice arms.
**None concludes at a `GenChain.cons` of an arbitrary reachable tail.**  So
`(cons g t).Reachable → t.Reachable` has no constructor proof.  (I claim only
that; that it is *underivable* would need a model.)

The hypotheses that **do** restrict are these. -/

theorem noRefl_tail {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : (GenChain.cons g t).NoRefl) : t.NoRefl := h.2

theorem normal_tail {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : (GenChain.cons g t).Normal) : t.Normal := h.2

theorem flipFree_tail {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : (GenChain.cons g t).FlipFree) : t.FlipFree := h.2

theorem allUses_tail {S : GenKinds} {g : Gen D Δ Γ p a m}
    {t : GenChain D Δ Γ p m b} (h : (GenChain.cons g t).AllUses S) :
    t.AllUses S := h.2

/-- ✅✅ **THE BRIDGE.**  `Reachable` *implies* the replacement, so a `viewFires`
    stated with `AllUses NDS` in place of `Reachable` is **strictly more
    general** and every existing caller discharges it unchanged.

    This is `NoDeclSub.reachable_allUses_noDeclSub_uncond`, promoted into the
    shipped import closure precisely so a downstream module could use it — this
    is that use. -/
theorem reachable_gives_allUses {c : GenChain D Δ Γ p a b} (hr : c.Reachable) :
    c.AllUses NoDeclSub.NDS :=
  NoDeclSub.reachable_allUses_noDeclSub_uncond hr

/-- ✅✅ **…and, unlike `Reachable`, it reaches the tail.**  These two lemmas are
    the whole of the fix HOLE 12 and HOLE 13 ask for. -/
theorem reachable_gives_tail_allUses {g : Gen D Δ Γ p a m}
    {t : GenChain D Δ Γ p m b} (hr : (GenChain.cons g t).Reachable) :
    t.AllUses NoDeclSub.NDS :=
  allUses_tail (reachable_gives_allUses hr)

/-- **The replacement hypothesis bundle**, as the induction consumes it. -/
structure TailOk (c : GenChain D Δ Γ p a b) : Prop where
  normal : c.Normal
  flipFree : c.FlipFree
  uses : c.AllUses NoDeclSub.NDS

/-- ✅ **The bundle restricts to the tail** — the property `Reachable` lacks. -/
theorem TailOk.tail {g : Gen D Δ Γ p a m} {t : GenChain D Δ Γ p m b}
    (h : TailOk (GenChain.cons g t)) : TailOk t :=
  ⟨normal_tail h.normal, flipFree_tail h.flipFree, allUses_tail h.uses⟩

/-- ✅ **…and `Reachable` supplies it**, so the weakening is free at the call
    site. -/
theorem TailOk.of_reachable {c : GenChain D Δ Γ p a b}
    (hn : c.Normal) (hff : c.FlipFree) (hr : c.Reachable) : TailOk c :=
  ⟨hn, hff, reachable_gives_allUses hr⟩

/-! # §2 — the sub-cases of HOLE 12 / HOLE 13 that need nothing open

Stated in **shipped** vocabulary so they do not depend on `GlobalCoverage`;
`GlobalCoverage.Gen.PairMoves` and `GenChain.headMoves` are definitionally these.

⚠ These say the head is *irrelevant* in these sub-cases — which is why HOLE 12
is much less than it looks. -/

/-- The shipped-vocabulary form of `GenChain.headMoves`. -/
def HeadMoves (g : Gen D Δ Γ p a m) : {b : Value} → GenChain D Δ Γ p m b → Prop
  | _, .single h =>
      (g.pairStep? h).isSome = true ∨ (g.pairContract? h).isSome = true
  | _, .cons h _ =>
      (g.pairStep? h).isSome = true ∨ (g.pairContract? h).isSome = true

/-- ✅ **A moving head pair puts the whole chain in `asLoanCancel?`.**  The
    shipped-vocabulary restatement of `GlobalCoverage.loanCancel_of_headMoves`
    (HOLE 9, closed), available here without that import. -/
theorem loanCancel_of_headMoves (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hm : HeadMoves g t) :
    (GenChain.cons g t).asLoanCancel?.isSome = true := by
  cases t with
  | single h =>
      rcases (hm : (g.pairStep? h).isSome = true ∨
          (g.pairContract? h).isSome = true) with hs | hc
      · exact GenChain.asLoanCancel?_isSome_of_pairStep_single g h hs
      · exact GenChain.asLoanCancel?_isSome_of_pairContract_single g h hc
  | cons h t' =>
      rcases (hm : (g.pairStep? h).isSome = true ∨
          (g.pairContract? h).isSome = true) with hs | hc
      · exact GenChain.asLoanCancel?_isSome_of_pairStep_cons g h t' hs
      · exact GenChain.asLoanCancel?_isSome_of_pairContract_cons g h t' hc

/-- ✅ **HOLE 12 sub-case 3a — the tail already fires `asLoanCancel?`.**  A
    *segment scan* that fires on the tail fires on the whole chain, head
    irrelevant.  ⚠ The hole's own sketch routes this through
    `pairStep_isSome_of_cmpElim` (HOLE 10, open); **it does not need to.** -/
theorem loanCancel_of_tail (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (ht : t.asLoanCancel?.isSome = true) :
    (GenChain.cons g t).asLoanCancel?.isSome = true :=
  GenChain.asLoanCancel?_isSome_cons g t ht

section Audit
#print axioms BorrowCheck.BC.HoleCompare.noRefl_tail
#print axioms BorrowCheck.BC.HoleCompare.normal_tail
#print axioms BorrowCheck.BC.HoleCompare.flipFree_tail
#print axioms BorrowCheck.BC.HoleCompare.allUses_tail
#print axioms BorrowCheck.BC.HoleCompare.reachable_gives_allUses
#print axioms BorrowCheck.BC.HoleCompare.reachable_gives_tail_allUses
#print axioms BorrowCheck.BC.HoleCompare.TailOk.tail
#print axioms BorrowCheck.BC.HoleCompare.TailOk.of_reachable
#print axioms BorrowCheck.BC.HoleCompare.loanCancel_of_headMoves
#print axioms BorrowCheck.BC.HoleCompare.loanCancel_of_tail
end Audit

end HoleCompare
end BorrowCheck.BC
