/-
  BorrowCheck.BC.Proofs.Transitivity.Step.LoansFlipChain — laneH1.

  ⭐⭐⭐ **The core flip-aware mutable-borrow-block CHAIN view — the reachability key.**

  The core ELEMENT view `Gen.asMutBorrowBlkFF?` (`Step/Loans.lean:1729`, laneDecl's
  PREREQUISITE M) already reads a `flip(subst@mutBorrow)` block and flip-adjusts its
  children — additive over the flip-blind `Gen.asMutBorrowBlkF?`.  This file lifts it to a
  CHAIN view, a **verbatim** copy of `GenChain.asMutBorrowBlkF?` with the element view
  swapped `asMutBorrowBlkF? → asMutBorrowBlkFF?`; same `MutBorrowChainBlkF` payload, same
  `castLeft`/`cons_castLeft_sublist` gluing.

  ⭐ Why it must live in **core**, not Scratch: the flip arm's reachability provider (`hrp`)
  needs `Reachable` descent constructors, and a constructor keyed to a Scratch view is the
  circular import the original brief flagged (`Reachable` is upstream of Scratch).  Keyed to
  THIS core chain view, the two additive descents `mutBorrowPromiseBlkFF`/
  `mutBorrowCurrentBlkFF` (`SubtypeTReachable.lean`) reach the flip block's children — the
  one gap the three shipped-machinery routes (`covHalfMutBorrow`, `materialise`, `halvesS`)
  provably cannot fill (report-laneH1-route round 24).
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans

namespace BorrowCheck.BC

set_option maxHeartbeats 4000000 in
/-- ⭐⭐ **The flip-aware mutable-borrow-block chain view.**  `GenChain.asMutBorrowBlkF?`'s
    walk with the element view replaced by the flip-reading `Gen.asMutBorrowBlkFF?`, so a
    chain **mixing** a `flip(subst@mutBorrow)` element with ordinary block elements walks —
    which the flip-blind core chain view declines at the flip. -/
noncomputable def GenChain.asMutBorrowBlkFF? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option (MutBorrowChainBlkF D Δ Γ p a b c.nodes)
  | _, _, .single g =>
      (Gen.asMutBorrowBlkFF? g).map fun w =>
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
          w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
          .single w.2.2.2.2.2.2.2.2.2.1,
          ⟨.single w.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, .cons g c =>
      match Gen.asMutBorrowBlkFF? g, GenChain.asMutBorrowBlkFF? c with
      | some w, some v => by
          have hm := Value.mutBorrow_inj3
            (w.2.2.2.2.2.2.2.1.down.symm.trans v.2.2.2.2.2.2.1.down)
          exact some ⟨w.1, w.2.1, w.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
            v.2.2.2.2.2.1, w.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1,
            ⟨LftComp.trans_of_eq hm.1 w.2.2.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.2.2.1.down⟩,
            .cons w.2.2.2.2.2.2.2.2.2.1
              (GenChain.castLeft hm.2.1.symm v.2.2.2.2.2.2.2.2.2.1).1,
            ⟨.cons w.2.2.2.2.2.2.2.2.2.2.1
              (GenChain.castLeft hm.2.2.symm v.2.2.2.2.2.2.2.2.2.2.1).1,
              GenChain.cons_castLeft_sublist g c hm.2.2.symm
                w.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1
                w.2.2.2.2.2.2.2.2.2.2.2 v.2.2.2.2.2.2.2.2.2.2.2⟩⟩
      | _, _ => none

/- ⭐ **Additive at the chain level** (deferred): `GenChain.asMutBorrowBlkFF?` fires whenever
   the flip-blind `GenChain.asMutBorrowBlkF?` does, since the element view is additive
   (`Gen.asMutBorrowBlkFF?_isSome_of_asMutBorrowBlkF?`).  A no-regression nicety, not needed
   for the `hrp` discharge; the `cons` defeq times out and is left for a dedicated pass. -/

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GenChain.asMutBorrowBlkFF?
end Audit
