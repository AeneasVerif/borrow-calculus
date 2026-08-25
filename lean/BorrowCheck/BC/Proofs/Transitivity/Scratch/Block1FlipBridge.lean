/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipBridge — laneH1.

  ⭐⭐ **The flip view-agreement bridge** — the analogue of `Block1ViewBridge.chain_agree`
  for the flip views, and the `hrp` discharge for the 21st arm.

  The compose-side flip view `GenChain.asMutBorrowBlkFlip?` (Scratch, `Block1FlipArm`) and the
  core F-side flip view `GenChain.asMutBorrowBlkFF?` (`Step/LoansFlipChain`) return the **same**
  promise/current children — stated `asMutBorrowBlkFF? = (asMutBorrowBlkFlip?).map toFChain`.
  So the additive `Reachable` descents `mutBorrowPromiseBlkFF`/`mutBorrowCurrentBlkFF`, keyed to
  the core flip view, transfer to the compose-side children the arm recurses on.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipArm
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ViewBridge

namespace BorrowCheck.BC
namespace Block1FlipBridge

open Block1ViewBridge

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

set_option maxHeartbeats 3200000 in
/-- ⭐ **Element-level flip agreement**, map form. -/
theorem gen_agree_flip {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hpf : g.pushFlip? = none) (hnr : g.isRefl? = none) :
    g.asMutBorrowBlkFF? = (g.asMutBorrowBlkFlip?).map toFElem := by
  cases g with
  | base h =>
      simp only [Gen.asMutBorrowBlkFF?, Gen.asMutBorrowBlkFlip?]
      exact gen_agree (Gen.base h) hpf hnr
  | both g₀ g₁ =>
      simp only [Gen.asMutBorrowBlkFF?, Gen.asMutBorrowBlkFlip?]
      exact gen_agree (Gen.both g₀ g₁) hpf hnr
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      simp only [Gen.asMutBorrowBlkFF?, Gen.asMutBorrowBlkFlip?]
      cases σ <;> rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [Gen.asMutBorrowBlkFF?, Gen.asMutBorrowBlkFlip?]; rfl
  | flip g₀ =>
      have hpf₀ := Coverage.Gen.pushFlip?_of_flip_eq_none hpf
      have hnr₀ := Gen.isRefl?_of_flip_eq_none hnr
      cases g₀ with
      | base h =>
          exact absurd hpf (Coverage.Gen.pushFlip?_flip_base_ne_none
            (Gen.isRefl?_of_flip_eq_none hnr))
      | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
          cases σ <;> rfl
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      | flip g₁ =>
          simp only [Gen.asMutBorrowBlkFF?, Gen.asMutBorrowBlkFlip?]
          rw [gen_agree (Gen.flip g₁) hpf₀ hnr₀]
          cases (Gen.flip g₁).asMutBorrowBlk? with
          | none => rfl
          | some w' => rfl
      | both g₁ g₂ =>
          simp only [Gen.asMutBorrowBlkFF?, Gen.asMutBorrowBlkFlip?]
          rw [gen_agree (Gen.both g₁ g₂) hpf₀ hnr₀]
          cases (Gen.both g₁ g₂).asMutBorrowBlk? with
          | none => rfl
          | some w' => rfl

set_option maxHeartbeats 6400000 in
/-- ⭐⭐ **Chain-level flip agreement**, map form — no `FlipFree`-removal needed since **both**
    the Scratch and core flip views read stuck flips; the hypotheses are exactly those a
    `Normalised` witness carries. -/
theorem chain_agree_flip {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    c.FlipFree → c.NoRefl →
    c.asMutBorrowBlkFF? = (c.asMutBorrowBlkFlip?).map toFChain := by
  induction c with
  | single g =>
      intro hff hnr
      have hg := gen_agree_flip g hff hnr
      simp only [GenChain.asMutBorrowBlkFF?, GenChain.asMutBorrowBlkFlip?, hg]
      cases g.asMutBorrowBlkFlip? <;> rfl
  | cons g c ih =>
      intro hff hnr
      have hg := gen_agree_flip g hff.1 hnr.1
      have ihc := ih hff.2 hnr.2
      simp only [GenChain.asMutBorrowBlkFF?, GenChain.asMutBorrowBlkFlip?, hg, ihc]
      cases hgb : g.asMutBorrowBlkFlip? with
      | none => cases c.asMutBorrowBlkFlip? <;> rfl
      | some w =>
          cases hcb : c.asMutBorrowBlkFlip? with
          | none => rfl
          | some v => rfl

/-- ⭐⭐⭐ **The `hrp` discharge (children reachable).**  When the compose-side flip view fires
    on a normalised reachable chain, both children are `Reachable` — via the core flip view
    agreement and the additive `mutBorrowPromiseBlkFF`/`mutBorrowCurrentBlkFF` descents. -/
theorem reachable_children_flip {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (w : Normalised c)
    (v : MutBorrowChainBlk D Δ Γ p a b (w.1).measure (w.1).nodes)
    (hv : GenChain.asMutBorrowBlkFlip? w.1 = some v) :
    (v.2.2.2.2.2.2.2.2.2.1.1).Reachable ∧ (v.2.2.2.2.2.2.2.2.2.2.1).Reachable := by
  have hff : (w.1).FlipFree := w.2.2.2.2.2.2.1
  have hnr : (w.1).NoRefl := w.2.2.2.1
  have hca := chain_agree_flip w.1 hff hnr
  rw [hv] at hca
  have hrw1 : (w.1).Reachable := GenChain.Reachable.normalise c hr w
  refine ⟨?_, ?_⟩
  · exact GenChain.Reachable.mutBorrowPromiseBlkFF w.1 hrw1
      (toFChain v) (Option.mem_def.mpr hca)
  · exact GenChain.Reachable.mutBorrowCurrentBlkFF w.1 hrw1
      (toFChain v) (Option.mem_def.mpr hca)

/-- The `hrp` provider packaged as `composeMutBorrowBlkFlip`'s reachability argument. -/
theorem hrpFlipOf {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (w : Normalised c) :
    c.Reachable → ∀ (v : MutBorrowChainBlk D Δ Γ p a b (w.1).measure (w.1).nodes),
      GenChain.asMutBorrowBlkFlip? w.1 = some v →
      (v.2.2.2.2.2.2.2.2.2.1.1).Reachable ∧ (v.2.2.2.2.2.2.2.2.2.2.1).Reachable :=
  fun hr' v hv => reachable_children_flip c hr' w v hv

end Block1FlipBridge
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1FlipBridge.gen_agree_flip
#print axioms BorrowCheck.BC.Block1FlipBridge.chain_agree_flip
#print axioms BorrowCheck.BC.Block1FlipBridge.reachable_children_flip
#print axioms BorrowCheck.BC.Block1FlipBridge.hrpFlipOf
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
