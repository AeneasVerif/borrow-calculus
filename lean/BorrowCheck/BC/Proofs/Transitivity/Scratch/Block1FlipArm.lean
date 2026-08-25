/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipArm — laneH1.

  ⭐⭐⭐ **Path 2, step 4: the flip-aware element view WITH CHILDREN — Scratch-side.**

  ⭐ ROUND-22 ITEM-1 RESULT, IN CODE: a `halvesS`-style projection exists for `.flip`.
  `Gen.halvesS` (`InvSplit.lean:65`) projects a `.both` element to two covariant halves on
  which the shipped readers fire; analogously, `flip g₀` **strips to the inner `g₀`** (at
  reversed variance), on which the shipped Scratch view `Gen.asMutBorrowBlk?` fires — because
  its `subst`@`.mutBorrow` arm is variance-polymorphic.

  So the flip-aware element view `Gen.asMutBorrowBlkFlip?` is Scratch-side and needs **no**
  `Step/Loans.lean` core edit: on `flip g₀` it reads the inner `g₀.asMutBorrowBlk?` and
  **flip-adjusts** the payload (endpoints swap, both children become `flip` of the inner's
  children, `LftComp` reverses); on every other head it delegates to the shipped
  `g.asMutBorrowBlk?`.  Framed on the *natural* flip binding (`g₀ : Gen q c d` ⟹
  `flip g₀ : Gen q.reverse d c`) every variance cast vanishes and the adjustment is
  measure/nodes-neutral (`Gen.measure_flip` is `rfl`, `nodes` preserved), so the
  `Descends₀`/`Descends`/`Subperm`/`Sublist` certificates transfer **definitionally**.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkChain
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipView
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ConsumerReroute

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐⭐ **The flip-adjust on the element payload.**  Given the inner block payload `w₀` for
    `g₀ : Gen q c d`, produce the payload for `flip g₀ : Gen q.reverse d c`: the two
    endpoint decompositions swap, the `LftComp` reverses (`LftComp.to_reverse`), and each
    child becomes `flip` of the corresponding inner child.  No variance cast — the target
    variance `q.reverse` is exactly `flip`'s, and measure/nodes are `flip`-neutral, so the
    descent certificates carry through definitionally. -/
noncomputable def MutBorrowBlkGC.ofFlip {q : Variance} {c d : Value}
    (g₀ : Gen D Δ Γ q c d)
    (w₀ : MutBorrowBlkGC D Δ Γ q c d g₀.measure g₀.nodes) :
    MutBorrowBlkGC D Δ Γ q.reverse d c (Gen.flip g₀).measure (Gen.flip g₀).nodes :=
  ⟨w₀.2.2.2.1, w₀.2.2.2.2.1, w₀.2.2.2.2.2.1, w₀.1, w₀.2.1, w₀.2.2.1,
    w₀.2.2.2.2.2.2.2.1, w₀.2.2.2.2.2.2.1,
    ⟨w₀.2.2.2.2.2.2.2.2.1.down.to_reverse⟩,
    ⟨Gen.flip w₀.2.2.2.2.2.2.2.2.2.1.1,
      w₀.2.2.2.2.2.2.2.2.2.1.2.1, w₀.2.2.2.2.2.2.2.2.2.1.2.2⟩,
    ⟨Gen.flip w₀.2.2.2.2.2.2.2.2.2.2.1,
      w₀.2.2.2.2.2.2.2.2.2.2.2.1, w₀.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- ⭐⭐⭐ **The flip-aware element view, WITH CHILDREN.**  On `flip g₀` it reads the inner
    block via the shipped `Gen.asMutBorrowBlk?` and flip-adjusts; on every other head it
    delegates to the shipped view unchanged.  Scratch-side — **no `Step/Loans` edit**. -/
noncomputable def Gen.asMutBorrowBlkFlip? {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    Option (MutBorrowBlkGC D Δ Γ p a b g.measure g.nodes) :=
  match g with
  | .flip g₀ => (g₀.asMutBorrowBlk?).map (MutBorrowBlkGC.ofFlip g₀)
  | g => g.asMutBorrowBlk?

/-- ✅ **Recognises the §A element `flip(subst@mutBorrow)` WITH children** — the gap the two
    shipped views (`asMutBorrowBlk?`, core `asMutBorrowBlkF?`) both decline. -/
theorem Gen.asMutBorrowBlkFlip?_fires_on_flip_block {p : Variance} (T_d : TypeDecl)
    (β₀ : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
      αs αs' τs τs' hv hwf har hα hτsh hok ps)).asMutBorrowBlkFlip?.isSome = true := by
  simp only [Gen.asMutBorrowBlkFlip?, Option.isSome_map]
  exact (Gen.asMutBorrowBlk?_fires_on_block T_d β₀ σp σc αs αs' τs τs'
    hv hwf har hα hτsh hok ps).2

open MeasureFirstComp in
/-! ### §4.chain — the flip-aware CHAIN view.

A verbatim copy of `GenChain.asMutBorrowBlk?`'s uniform walk with the element view
`Gen.asMutBorrowBlk?` replaced by the flip-aware `Gen.asMutBorrowBlkFlip?`.  Same
`MutBorrowChainBlk` payload, same `castLeft` descent lemmas — only the per-element view
changes, so a chain **mixing** a `flip(subst@mutBorrow)` element with ordinary block
elements now walks. -/
set_option maxHeartbeats 1600000 in
noncomputable def GenChain.asMutBorrowBlkFlip? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option (MutBorrowChainBlk D Δ Γ p a b c.measure c.nodes)
  | _, _, .single g =>
      match g.asMutBorrowBlkFlip? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
            ⟨.single w.2.2.2.2.2.2.2.2.2.1.1,
              w.2.2.2.2.2.2.2.2.2.1.2.1, w.2.2.2.2.2.2.2.2.2.1.2.2⟩,
            ⟨.single w.2.2.2.2.2.2.2.2.2.2.1,
              w.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | _, _, .cons g c =>
      match g.asMutBorrowBlkFlip?, c.asMutBorrowBlkFlip? with
      | some w, some v => by
          have hm := Value.mutBorrow_inj3
            (w.2.2.2.2.2.2.2.1.down.symm.trans v.2.2.2.2.2.2.1.down)
          exact some ⟨w.1, w.2.1, w.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
            v.2.2.2.2.2.1, w.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1,
            ⟨LftComp.trans_of_eq hm.1 w.2.2.2.2.2.2.2.2.1.down
              v.2.2.2.2.2.2.2.2.1.down⟩,
            ⟨.cons w.2.2.2.2.2.2.2.2.2.1.1
              (GenChain.castLeft hm.2.1.symm v.2.2.2.2.2.2.2.2.2.1.1).1,
              GenChain.cons_castLeft_descends₀ g c hm.2.1.symm
                w.2.2.2.2.2.2.2.2.2.1.1 v.2.2.2.2.2.2.2.2.2.1.1
                w.2.2.2.2.2.2.2.2.2.1.2.1 v.2.2.2.2.2.2.2.2.2.1.2.1,
              GenChain.cons_castLeft_subperm g c hm.2.1.symm
                w.2.2.2.2.2.2.2.2.2.1.1 v.2.2.2.2.2.2.2.2.2.1.1
                w.2.2.2.2.2.2.2.2.2.1.2.2 v.2.2.2.2.2.2.2.2.2.1.2.2⟩,
            ⟨.cons w.2.2.2.2.2.2.2.2.2.2.1
              (GenChain.castLeft hm.2.2.symm v.2.2.2.2.2.2.2.2.2.2.1).1,
              GenChain.cons_castLeft_descends g c hm.2.2.symm
                w.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1
                w.2.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.2.1,
              GenChain.cons_castLeft_sublist g c hm.2.2.symm
                w.2.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1
                w.2.2.2.2.2.2.2.2.2.2.2.2 v.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
      | _, _ => none

namespace Block1FlipArm

open MeasureFirstComp

/-- ⭐⭐⭐ **THE 21st COMPOSE ARM — `composeMutBorrowBlkFlip`.**  A verbatim transcription of
    the shipped `composeMutBorrow` / the 20th arm `composeMutBorrowBlk`, over the **flip-aware**
    chain view `GenChain.asMutBorrowBlkFlip?`.  The `MutBorrowChainBlk` payload is identical,
    so the promise leg orders through the `Descends₀` bridge and the content leg through the
    `Descends` bridge exactly as the 20th arm does — the flip adjustment is measure-neutral, so
    **no new termination content**.  `hrp` supplies the two children's `Reachable` facts. -/
noncomputable def composeMutBorrowBlkFlip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hrp : c.Reachable →
            ∀ (v : MutBorrowChainBlk D Δ Γ p a b (w.1).measure (w.1).nodes),
            GenChain.asMutBorrowBlkFlip? w.1 = some v →
            (v.2.2.2.2.2.2.2.2.2.1.1).Reachable ∧
              (v.2.2.2.2.2.2.2.2.2.2.1).Reachable) :
    Option (SubtypeVT D Δ Γ p a b) :=
  match hmb : GenChain.asMutBorrowBlkFlip? w.1 with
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

/-- ✅ **The 21st arm serves whatever the flip-aware chain view accepts** — in particular the
    §A residue `flip(subst@mutBorrow)` block-flip chains that every shipped arm declines. -/
theorem composeMutBorrowBlkFlip_isSome_of_view {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hrp : c.Reachable →
            ∀ (v : MutBorrowChainBlk D Δ Γ p a b (w.1).measure (w.1).nodes),
            GenChain.asMutBorrowBlkFlip? w.1 = some v →
            (v.2.2.2.2.2.2.2.2.2.1.1).Reachable ∧
              (v.2.2.2.2.2.2.2.2.2.2.1).Reachable)
    (v : MutBorrowChainBlk D Δ Γ p a b (w.1).measure (w.1).nodes)
    (hmb : GenChain.asMutBorrowBlkFlip? w.1 = some v) :
    (composeMutBorrowBlkFlip hwa hwb c hr hf w rec hrp).isSome = true := by
  unfold composeMutBorrowBlkFlip
  split
  · rename_i hnone; rw [hmb] at hnone; exact absurd hnone (by simp)
  · simp

end Block1FlipArm

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.MutBorrowBlkGC.ofFlip
#print axioms BorrowCheck.BC.Gen.asMutBorrowBlkFlip?
#print axioms BorrowCheck.BC.Gen.asMutBorrowBlkFlip?_fires_on_flip_block
#print axioms BorrowCheck.BC.GenChain.asMutBorrowBlkFlip?
#print axioms BorrowCheck.BC.Block1FlipArm.composeMutBorrowBlkFlip
#print axioms BorrowCheck.BC.Block1FlipArm.composeMutBorrowBlkFlip_isSome_of_view
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
