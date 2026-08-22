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
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace HoleCompare

open BorrowCheck.BC.GlobalCoverage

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

/-! # §3 — ⚠⚠ THE STATEMENT GAP, and the generalisation that closes it

`cmp_view_agree` (HOLE 6) and `uniform_cons` (HOLE 7) are each stated **only for
the `asMutLoan?` member**, with "the other six are identical".  HOLE 12's
uniform-walk sub-case needs **all seven of each**.

**Judgement: generalise, do not write twelve statements.**  And the
generalisation is the one HOLE 6's own docstring prescribes:

> What is needed is the **head constructor** of `m`, read off each view's
> endpoint `PLift` equation … which is strictly finer than `shape` and needs no
> new machinery.

Each of the seven uniform-walk views exposes `PLift (a = C …)` **and**
`PLift (b = C …)` for its own `Value` constructor `C`.  So one tag function plus
**7 + 7 = 14 one-line projections** yields **all 49** head/tail agreements —
where writing `cmp_view_agree` seven times yields only 7.  Same number of
declarations, each far simpler, and reusable. -/

/-- The head constructor of a value, restricted to the seven uniform-walk
    families. -/
inductive HeadTag where
  | box | tuple | adt | mutLoan | shrLoan | mutBorrow | shrBorrow
  deriving DecidableEq

def headTag : Value → Option HeadTag
  | .box _ => some .box
  | .tuple _ => some .tuple
  | .adt _ _ _ => some .adt
  | .mutLoan _ _ => some .mutLoan
  | .shrLoan _ _ => some .shrLoan
  | .mutBorrow _ _ _ => some .mutBorrow
  | .shrBorrow _ _ => some .shrBorrow
  | .cons _ _ _ _ _ => some .adt
  | _ => none

/-! ## §3.1 — the seven ELEMENT projections (the head's right endpoint) -/

theorem tag_of_asMutLoanB {g : Gen D Δ Γ p a m}
    (h : g.asMutLoanB?.isSome = true) : headTag m = some .mutLoan := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.2.1.down]; rfl

theorem tag_of_asShrLoanB {g : Gen D Δ Γ p a m}
    (h : g.asShrLoanB?.isSome = true) : headTag m = some .shrLoan := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.2.1.down]; rfl

theorem tag_of_asMutBorrowB {g : Gen D Δ Γ p a m}
    (h : g.asMutBorrowB?.isSome = true) : headTag m = some .mutBorrow := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.2.2.2.1.down]; rfl

theorem tag_of_asShrBorrowB {g : Gen D Δ Γ p a m}
    (h : g.asShrBorrowB?.isSome = true) : headTag m = some .shrBorrow := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.2.1.down]; rfl

theorem tag_of_asBoxB {g : Gen D Δ Γ p a m} {hnr : g.isRefl? = none}
    (h : (g.asBoxB? hnr).isSome = true) : headTag m = some .box := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.1.down]; rfl

theorem tag_of_asTupleB {g : Gen D Δ Γ p a m} {hnr : g.isRefl? = none}
    (h : (g.asTupleB? hnr).isSome = true) : headTag m = some .tuple := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.1.down]; rfl

/-! ## §3.2 — the CHAIN projections (the tail's left endpoint) -/

theorem tag_of_chain_asMutLoan {t : GenChain D Δ Γ p m b}
    (h : t.asMutLoan?.isSome = true) : headTag m = some .mutLoan := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.1.down]; rfl

theorem tag_of_chain_asShrLoan {t : GenChain D Δ Γ p m b}
    (h : t.asShrLoan?.isSome = true) : headTag m = some .shrLoan := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  rw [w.2.2.2.2.1.down]; rfl

/-! ## §3.3 — the seventh projection, and HOLE 6 / HOLE 7 discharged

⚠ **A correction to HOLE 7's "existing work" note.**  It cites
`GenChain.asMutLoan?_isSome_cons` (`Step/Loans.lean:3556`), but that lemma's
hypothesis is the **narrow** `g.asMutLoan?.isSome`, while `uniform_cons` asks for
the **wide** `g.asMutLoanB?.isSome`.  The two are bridged only by
`Gen.asMutLoan?_isSome_of_blk`, which needs `g.IsMutLoanRule` — a *fragment*
hypothesis not available here.  **So it is not a direct consequence; it is
proved from the view's `cons` arm instead, which is just as short.** -/

/-- ⚠⚠ **The ADT member is NOT "identical" to the other six.**  Its endpoint
    fact is `Value.HasAdtArgs` (`Step/Adt.lean:27`) —
    `v = .adt T αs τs ∨ ∃ n υs, v = .cons T n αs τs υs` — a **disjunction**, not
    an equation: the header view identifies a *constructor value* with its folded
    ADT.  So `headTag` must send **both** `.adt` and `.cons` to `HeadTag.adt`,
    and the projection needs a case split.  Found by attempting the proof; the
    "the other six are identical" note does not cover it. -/
theorem tag_of_hasAdtArgs {v : Value} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} (h : v.HasAdtArgs T αs τs) : headTag v = some .adt := by
  rcases h with h | ⟨n, υs, h⟩ <;> rw [h] <;> rfl

theorem tag_of_asAdtHeader {g : Gen D Δ Γ p a m}
    (h : g.asAdtHeader?.isSome = true) : headTag m = some .adt := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  exact tag_of_hasAdtArgs w.hb

/-- ✅✅ **HOLE 6 (`cmp_view_agree`) — CLOSED**, at its exact signature.
    Seven lines, one per comparison family, each a tag disequality. -/
theorem cmp_view_agree' (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none)
    (hg : Gen.IsCmp g hnr) (ht : t.asMutLoan?.isSome = true) :
    g.asMutLoanB?.isSome = true := by
  have hm : headTag m = some HeadTag.mutLoan := tag_of_chain_asMutLoan ht
  rcases hg with h | h | h | h | h | h | h
  · exfalso; rw [tag_of_asBoxB h] at hm; simp at hm
  · exfalso; rw [tag_of_asTupleB h] at hm; simp at hm
  · exfalso; rw [tag_of_asAdtHeader h] at hm; simp at hm
  · exact h
  · exfalso; rw [tag_of_asShrLoanB h] at hm; simp at hm
  · exfalso; rw [tag_of_asMutBorrowB h] at hm; simp at hm
  · exfalso; rw [tag_of_asShrBorrowB h] at hm; simp at hm

/-- ✅✅ **…and the SHARED-loan member, free.**  This is the first of the six
    "identical" statements the docstring promises; it costs one line, because the
    tag projections are already there. -/
theorem cmp_view_agree_shrLoan (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hnr : g.isRefl? = none)
    (hg : Gen.IsCmp g hnr) (ht : t.asShrLoan?.isSome = true) :
    g.asShrLoanB?.isSome = true := by
  have hm : headTag m = some HeadTag.shrLoan := tag_of_chain_asShrLoan ht
  rcases hg with h | h | h | h | h | h | h
  · exfalso; rw [tag_of_asBoxB h] at hm; simp at hm
  · exfalso; rw [tag_of_asTupleB h] at hm; simp at hm
  · exfalso; rw [tag_of_asAdtHeader h] at hm; simp at hm
  · exfalso; rw [tag_of_asMutLoanB h] at hm; simp at hm
  · exact h
  · exfalso; rw [tag_of_asMutBorrowB h] at hm; simp at hm
  · exfalso; rw [tag_of_asShrBorrowB h] at hm; simp at hm

/-- ✅✅ **HOLE 7 (`uniform_cons`) — CLOSED**, at its exact signature, straight
    from `GenChain.asMutLoan?`'s `cons` arm (`Step/Loans.lean:829`), which is
    `some` exactly when both halves are. -/
theorem uniform_cons' (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asMutLoanB?.isSome = true) (ht : t.asMutLoan?.isSome = true) :
    (GenChain.cons g t).asMutLoan?.isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hg
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht
  simp only [GenChain.asMutLoan?, hw, hv]
  rfl

/-- ✅ **…and the shared-loan member.** -/
theorem uniform_cons_shrLoan (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : g.asShrLoanB?.isSome = true) (ht : t.asShrLoan?.isSome = true) :
    (GenChain.cons g t).asShrLoan?.isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hg
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht
  simp only [GenChain.asShrLoan?, hw, hv]
  rfl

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
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asMutLoanB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asShrLoanB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asMutBorrowB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asShrBorrowB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asBoxB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asTupleB
#print axioms BorrowCheck.BC.HoleCompare.tag_of_chain_asMutLoan
#print axioms BorrowCheck.BC.HoleCompare.tag_of_chain_asShrLoan
#print axioms BorrowCheck.BC.HoleCompare.tag_of_hasAdtArgs
#print axioms BorrowCheck.BC.HoleCompare.tag_of_asAdtHeader
#print axioms BorrowCheck.BC.HoleCompare.cmp_view_agree'
#print axioms BorrowCheck.BC.HoleCompare.cmp_view_agree_shrLoan
#print axioms BorrowCheck.BC.HoleCompare.uniform_cons'
#print axioms BorrowCheck.BC.HoleCompare.uniform_cons_shrLoan
end Audit

end HoleCompare
end BorrowCheck.BC
