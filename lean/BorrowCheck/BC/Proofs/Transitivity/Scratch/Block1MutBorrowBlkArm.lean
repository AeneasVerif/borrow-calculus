/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1MutBorrowBlkArm —
  ⭐ laneBlock1's working module (UNREGISTERED — do not add to `Scratch.lean`).

  ⭐⭐⭐ **THE 20th COMPOSE ARM — `composeMutBorrowBlk` — BUILT.**

  Retracts the pass-8→16 `BLOCKED-ON-TERMINATION` verdict.  The recursion key
  `comp₁` is `GenChain.comp₁ = DerivSkel.card nodes` (`SubtypeTNodes.lean:981`),
  **not** `npromoAt`; `ComposeRec` reads only `MLt (c'.comp₁, c'.decl, c'.mass) m`
  (`ForgetBack.lean:302`); and the block chain view's promise child already carries
  `nodes.Subperm` (`MutBorrowBlkChain.lean:169`), which bounds that `comp₁`.  So
  the promise leg orders through `MeasureFirstComp.of_card_le_of_descends₀_normalised`
  — the landed bridge that **discards** the `npromoAt` first component — exactly as
  the shipped `composeMutBorrow` (`SubtypeTCompose.lean:1400`) already orders its own
  reversed-variance promise child through `MLt.of_card_le_of_descends_normalised`.

  ⇒ this arm is `composeMutBorrow` verbatim, with two swaps:
  * the element/chain view `GenChain.asMutBorrow?` → `GenChain.asMutBorrowBlk?`;
  * the **promise** leg's bridge `of_card_le_of_descends_normalised` →
    `of_card_le_of_descends₀_normalised` (the promise obligation weakened to
    `Descends₀`).  The **content** leg is unchanged (`Descends`).

  ⚠ **THE ONE REMAINING OBLIGATION, isolated as an explicit provider `hrp`.**
  `rec : ComposeRec` needs each recursive child to be `GenChain.Reachable`.  The
  shipped arm gets this from the `Reachable` constructors `mutBorrowPromise` /
  `mutBorrowCurrent`, which are keyed to `asMutBorrow?`.  The block descent needs
  the *analogous* two constructors keyed to `asMutBorrowBlk?` — an **additive**
  `Reachable` change that also adds one mechanical case to each of ~10 sibling
  `induction hr` sites.  That is cross-cutting (it would type-error sibling lanes'
  exhaustive inductions), so it is **NOT done here**; instead the two reachability
  facts are taken as the hypothesis `hrp`, which the additive constructors
  discharge.  This keeps the arm a total, `sorry`-free definition and pins the
  remaining work to a single named obligation.  See
  `reports/report-laneBlock1-empty.md` (eighteenth pass).
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkChain
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ConsumerReroute

namespace BorrowCheck.BC
namespace Block1MutBorrowBlkArm

open MeasureFirstComp

/-- ⭐⭐⭐ **The forced 20th compose arm.**  The compose-side reader for a chain
    whose mutable-borrow head may be a `subst` block over a `.mutBorrow` declared
    type — the element the shipped `GenChain.asMutBorrow?` declines and which no
    shipped compose arm serves.  A verbatim transcription of `composeMutBorrow`
    over the block chain view, with the promise leg ordered by the `Descends₀`
    bridge.

    ⚠ `hrp` supplies the two children's `Reachable` facts — the only piece the
    additive block `Reachable` constructors would provide; everything else is
    shipped machinery. -/
noncomputable def composeMutBorrowBlk {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hrp : c.Reachable →
            ∀ (v : MutBorrowChainBlk D Δ Γ p a b (w.1).measure (w.1).nodes),
            GenChain.asMutBorrowBlk? w.1 = some v →
            (v.2.2.2.2.2.2.2.2.2.1.1).Reachable ∧
              (v.2.2.2.2.2.2.2.2.2.2.1).Reachable) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hmb : GenChain.asMutBorrowBlk? w.1 with
  | none => none
  | some v =>
      some (SubtypeVT.castEnds v.2.2.2.2.2.2.1.down.symm
        v.2.2.2.2.2.2.2.1.down.symm
        (SubtypeVT.mutBorrowV v.2.2.2.2.2.2.2.2.1.down
          (rec v.2.2.2.2.2.2.2.2.2.1.1
            (hrp hr v hmb).1
            (GenChain.Fresh.of_subperm v.2.2.2.2.2.2.2.2.2.1.2.2
              (Normalised.fresh w hf))
            (Value.WellFormed.mutBorrow_iff.mp
              (v.2.2.2.2.2.2.1.down ▸ hwa)).2.1
            (Value.WellFormed.mutBorrow_iff.mp
              (v.2.2.2.2.2.2.2.1.down ▸ hwb)).2.1
            (MeasureFirstComp.of_card_le_of_descends₀_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset
                  v.2.2.2.2.2.2.2.2.2.1.2.2.subset)
                (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
              v.2.2.2.2.2.2.2.2.2.1.2.1 w.2.1))
          (rec v.2.2.2.2.2.2.2.2.2.2.1
            (hrp hr v hmb).2
            (GenChain.Fresh.of_sublist v.2.2.2.2.2.2.2.2.2.2.2.2
              (Normalised.fresh w hf))
            (Value.WellFormed.mutBorrow_iff.mp
              (v.2.2.2.2.2.2.1.down ▸ hwa)).2.2
            (Value.WellFormed.mutBorrow_iff.mp
              (v.2.2.2.2.2.2.2.1.down ▸ hwb)).2.2
            (MLt.of_card_le_of_descends_normalised
              (Nat.le_trans (m := (w.1).comp₁)
                (DerivSkel.card_le_card_of_subset
                  v.2.2.2.2.2.2.2.2.2.2.2.2.subset)
                (GenChain.comp₁_le_of_nodes_subperm w.2.2.2.2.2.1))
              v.2.2.2.2.2.2.2.2.2.2.2.1 w.2.1)))).1

/-- ✅ **The arm serves whatever the block chain view accepts.**  When
    `GenChain.asMutBorrowBlk?` fires on the normalised chain, `composeMutBorrowBlk`
    returns `some` — so, given the reachability provider, the cons `subst`@`.mutBorrow`
    residue block 1 isolates (viewed by `asMutBorrowBlk?`, declined by every shipped
    arm) is served. -/
theorem composeMutBorrowBlk_isSome_of_view {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hrp : c.Reachable →
            ∀ (v : MutBorrowChainBlk D Δ Γ p a b (w.1).measure (w.1).nodes),
            GenChain.asMutBorrowBlk? w.1 = some v →
            (v.2.2.2.2.2.2.2.2.2.1.1).Reachable ∧
              (v.2.2.2.2.2.2.2.2.2.2.1).Reachable)
    (v : MutBorrowChainBlk D Δ Γ p a b (w.1).measure (w.1).nodes)
    (hmb : GenChain.asMutBorrowBlk? w.1 = some v) :
    (composeMutBorrowBlk hwa hwb c hr hf w rec hrp).isSome = true := by
  unfold composeMutBorrowBlk
  split
  · rename_i hnone; rw [hmb] at hnone; exact absurd hnone (by simp)
  · simp

end Block1MutBorrowBlkArm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1MutBorrowBlkArm.composeMutBorrowBlk
#print axioms BorrowCheck.BC.Block1MutBorrowBlkArm.composeMutBorrowBlk_isSome_of_view
end Audit
