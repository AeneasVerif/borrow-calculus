module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem killSet_empty (Γ : BC.LftCtx) : Γ.killSet ∅ = Γ := by
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]

theorem endable_empty (Γ : BC.LftCtx) : BC.EndableLifetimeCtx Γ ∅ := by
  rw [BC.EndableLifetimeCtx, killSet_empty]
  rintro ⟨α, hα, hdead⟩
  exact hdead.not_live (Γ.frozenLive hα)

/-- Empty-seed ending can normalize metadata without a source simulation
    invariant. Endability and phase-exit cleanliness are still real premises. -/
theorem reorg_empty_ending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hendable : Endable D Δ Γ Ω)
    (hnone : Ω.noLifetimeFor Γ) (hclosed : Ω.ClosedCycles)
    (hend : Env.EndLifetimes D Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' := by
  have hendableTarget : Endable D Δ (Γ.killSet ∅) Ω := by
    rw [killSet_empty]
    exact hendable
  apply Relation.ReflTransGen.single
  refine .endLifetimes (Alpha := ∅) (Ωe := Ω) (endable_empty Γ)
    hendableTarget (killSet_empty Γ).symm ?_ ?_ hclosed ?_
  · exact Relation.ReflTransGen.refl
  · simpa only [killSet_empty] using hnone
  · simpa only [killSet_empty] using hend

/-- Lift the exact BC ending and discharge every additional operational gate.
    Hereditary weak WF excludes malformed raw ADTs, including hidden bindings.
    The result is a legal reorganization, not just an unrelated normalized image. -/
theorem normalize_with_image {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω'_r : BC.Env}
    (hweak : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hendable : Endable D Δ Γ Ω)
    (hnone : Ω.noLifetimeFor Γ) (hclosed : Ω.ClosedCycles)
    (hend : BC.Env.EndLifetimes D Γ Ω.toBC Ω'_r) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧
      Env.EndLifetimes D Γ Ω Ω' ∧ Ω'.toBC = Ω'_r := by
  obtain ⟨Ω', hmeta, himage⟩ := Env.endLifetimes_lift hweak hnone hend
  exact ⟨Ω', reorg_empty_ending hendable hnone hclosed hmeta, hmeta, himage⟩

/-- Normalize raw call-entry annotations into the unchanged full invariant.
    Endability is an operational obligation, not inferred from metadata
    existence. No source outer-frame invariant is assumed. -/
theorem normalize_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω'_r : BC.Env}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze Ω)
    (hdrop : Env.AnonDroppable D Δ Γ.freeze Ω)
    (hendable : Endable D Δ Γ.freeze Ω)
    (hnone : Ω.noLifetimeFor Γ.freeze) (hclosed : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
    (hend : BC.Env.EndLifetimes D Γ.freeze Ω.toBC Ω'_r) :
    ∃ Ω', Reorg D Δ Γ.freeze Ω Γ.freeze Ω' ∧
      Env.SimInvariant D Δ Γ.freeze [] Ω' ∧
      Env.EndLifetimes D Γ.freeze Ω Ω' ∧ Ω'.toBC = Ω'_r := by
  obtain ⟨Ω', hreorg, hmeta, himage⟩ :=
    normalize_with_image
      (fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf)
      hendable hnone hclosed hend
  have hwf₀ : Env.WellFormedAndLive D Δ (Γ.freeze.killSet ∅) Ω := by
    simpa only [killSet_empty] using hwf
  have hdrop₀ : Env.AnonDroppable D Δ (Γ.freeze.killSet ∅) Ω := by
    rw [killSet_empty]
    exact hdrop
  have hnone₀ : Ω.noLifetimeFor (Γ.freeze.killSet ∅) := by
    simpa only [killSet_empty] using hnone
  have hmeta₀ : Env.EndLifetimes D (Γ.freeze.killSet ∅) Ω Ω' := by
    simpa only [killSet_empty] using hmeta
  have hfrozen : ∀ α, BC.LftLive (Γ.freeze.killSet ∅) α →
      α ∈ (Γ.freeze.killSet ∅).frozen := by
    simp only [killSet_empty, BC.LftLive, BC.LftCtx.freeze]
    intro α hα
    exact Finset.mem_union_left _ hα
  have hinv := Env.SimInvariant.of_metadataEnding
    hwf₀ hdrop₀ hclosed hacyc hnone₀ hmeta₀ hfrozen
  have hinv' : Env.SimInvariant D Δ Γ.freeze [] Ω' := by
    simpa only [BC.LftCtx.endLifetimes, killSet_empty] using hinv
  exact ⟨Ω', hreorg, hinv', hmeta, himage⟩

end BorrowCheck.LLBCA.Call

namespace BorrowCheck.LLBCA

/-- Every block form admits a legal prefix by composing its initial Reorg.
    Fuel, syntax and the final outcome are unchanged. -/
theorem EvalBlock.reorg_prefix {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {n : Nat} {b : BC.Block} {o : Outcome}
    (hprefix : Reorg D Δ Γ Ω Γ' Ω') (hbody : EvalBlock D Δ Γ' Ω' n b o) :
    EvalBlock D Δ Γ Ω n b o := by
  cases hbody with
  | empty hb hr ho => exact .empty hb (hprefix.trans hr) ho
  | seqContinue hb hr hs ht => exact .seqContinue hb (hprefix.trans hr) hs ht
  | seqExit hb hr hs ho => exact .seqExit hb (hprefix.trans hr) hs ho

/-- Apply the unchanged body simulation contract only after a legal prefix
    has established its actual source invariant and exact BC input. -/
theorem evalBlock_of_normalized_simulation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {n : Nat} {b : BC.Block}
    {Out : Set BC.Outcome}
    (hprefix : Reorg D Δ Γ Ω Γ' Ω')
    (hinv : Env.SimInvariant D Δ Γ' [] Ω')
    (hbc : BC.EvalBlock D Δ.toBC Γ' Ω'.toBC b Out)
    (hbody : BlockSim D Δ Γ' n Ω' b) :
    ∃ out, EvalBlock D Δ Γ Ω n b out ∧ Outcome.Sim D Δ Out out := by
  obtain ⟨out, heval, hout⟩ := hbody hinv Out hbc
  exact ⟨out, heval.reorg_prefix hprefix, hout⟩

/-- Use the ordinary lower-fuel block contract after a legal call-entry
    normalization. The resulting evaluation starts at the original raw frame,
    not at a silently substituted source environment. -/
theorem Call.body_sim_of_normalizable_entry
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω'_r : BC.Env} {n : Nat} {b : BC.Block}
    {Out : Set BC.Outcome}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze Ω)
    (hdrop : Env.AnonDroppable D Δ Γ.freeze Ω)
    (hendable : Endable D Δ Γ.freeze Ω)
    (hnone : Ω.noLifetimeFor Γ.freeze) (hclosed : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
    (hend : BC.Env.EndLifetimes D Γ.freeze Ω.toBC Ω'_r)
    (hbc : BC.EvalBlock D Δ.toBC Γ.freeze Ω'_r b Out)
    (hbody : ∀ Ω', BlockSim D Δ Γ.freeze n Ω' b) :
    ∃ out, EvalBlock D Δ Γ.freeze Ω n b out ∧ Outcome.Sim D Δ Out out := by
  obtain ⟨Ω', hreorg, hinv, hmeta, himage⟩ :=
    normalize_entry hwf hdrop hendable hnone hclosed hacyc hend
  have hbc' : BC.EvalBlock D Δ.toBC Γ.freeze Ω'.toBC b Out := by
    rw [himage]
    exact hbc
  exact evalBlock_of_normalized_simulation hreorg hinv hbc' (hbody Ω')

end BorrowCheck.LLBCA

end
