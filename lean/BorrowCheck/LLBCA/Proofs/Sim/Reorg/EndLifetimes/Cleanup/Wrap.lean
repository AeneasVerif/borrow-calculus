module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # The post-phase eager ⊥-wrap

`reports/bc3-assess-typedcontainer.md` §3 (approved, proof-internal). After `Reorg-EndLifetimes`
the live form of `frozen_kill_steps` fails for a live tracked borrow inside a folded value not
hiding its initial lifetime whose region in the folded value's field typing is `⊥` (TC-L, false:
TC1, TC3). The phase therefore keeps only `Env.FrozenKillStepsPreWrap`
(`Env.FrozenKillStepsPreWrap.reorgEnd_exit`). The simulation appends to the closing drop of the
hidden shared loans at `∅` LLBCα-only `Reorg-Subtype` steps (BC image `Reorg-Refl`) that wrap every
such borrow into an LLBCα bottom (Subtype-Adt folded→folded, Subtype-Bot at the field, premise
`Forgettable(false, M)` from TC-K and the enclosing `⊥`). Below `⊥` the borrow is no longer inside
a folded value not hiding its initial lifetime, so `frozen_kill_steps` holds; at non-`⊥` regions
the live form follows from the phase's evidence (E1 BC `endable`, E2 `endable_dying`, E3). -/

/-- TODO(selfref): **the post-phase eager ⊥-wrap** (`reports/bc3-assess-typedcontainer.md` §3,
    route (b), approved; outer frames per `reports/bc3-refute-postwrap.md` §3). After the closing
    End of a checked `Reorg-EndLifetimes` phase, the drop of the hidden shared loans at `∅`
    followed by the wrap walk, in the current frame and in the outer frames (F2: a tracked
    outer-class borrow with a live view inside a folded value not hiding its initial lifetime, at
    a `⊥` region, G3 item 7), reaches a state of `sim_inv` up to policy P's pins, with the same
    BC image, the outer frames related by outer ⊥-wraps (`Env.OuterWrapped`, hence a
    `FrameTransport`: `NamedImage.of_eq`), the kill-step carry of the caller-frozen lifetimes
    (for the outer wraps `Env.postPhaseWrap_outer`, unconditional: a wrapped borrow may be
    caller-born, design v17.1 §3.3), the same hidden lifetimes and anchor pairs, the var payloads kept and the pin premises
    kept (the wrapped borrows are invisible). TRUE (argued, typed-container §2.1–§2.3, §3;
    refutation §2.2–§2.3: no break of these conjuncts): wrap legality at `⊥` regions (outer: ORC's
    forgettable ancestor), the live form at the other regions from the phase evidence (outer:
    the entry clause for unmoved borrows, E2 for given-back ones); residuals CE-A1 (anchored,
    owner) and R-b′ (P9/Q5). -/
theorem Env.postPhaseWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.killSet Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω) :
    ∃ Ω_w, Reorg D Δ (Γ.endLifetimes Alpha) Ω (Γ.endLifetimes Alpha) Ω_w ∧
      Env.SimInvariantPending D Δ (Γ.endLifetimes Alpha) Ω_w ∧ Ω_w.toBC = Ω.toBC ∧
      (∀ Γ₀ : BC.LftCtx, (∀ b ∈ Ω.bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω_w.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden →
        Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω_w) ∧
      Env.OuterWrapped Ω.dropDeadHidden Ω_w ∧
      Call.FrameTransport Ω.dropDeadHidden.outFrames Ω_w.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ (Γ.endLifetimes Alpha) Ω.dropDeadHidden (Γ.endLifetimes Alpha) Ω_w) ∧
      Ω_w.hidden = Ω.dropDeadHidden.hidden ∧
      Ω_w.anchors.Perm Ω.dropDeadHidden.anchors := by
  sorry

end BorrowCheck.LLBCA

end
