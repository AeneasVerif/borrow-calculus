module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.PreparationSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotPass
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem snapshot_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {bases : SnapTable} {hidden : Bool} {v : Value} {Α : BC.LftSet}
    (hD : D.WellFormed) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hrel : CyclicRepr D Δ Γ v (v.cyclicSnapshot bases hidden Α))
    (hvars : ∀ {Q name w}, Read v Q (.var name w) → w.Frozen Γ₀) :
    ∀ {Q name w}, Read (v.cyclicSnapshot bases hidden Α) Q (.var name w) →
      w.Frozen Γ₀ := by
  intro Q name w hr
  obtain ⟨old, hold, hshape⟩ := hrel.read_back hr
  obtain ⟨payload, rfl, hpayload⟩ := hshape.invert_back
  obtain ⟨out, hread, hstar⟩ := hold.cyclicSnapshot bases hidden Α
  simp only [Value.cyclicSnapshot] at hstar
  rw [Value.RealizedStar.inv_var hstar] at hread
  have heq := hread.det hr
  simp only [Value.var.injEq, true_and] at heq
  rw [← heq]
  have hpb := (hb.subread hold).subread (Read.var rfl rfl (.base rfl rfl))
  exact payload.cyclicSnapshot_frozen bases _ _ (hpb.viewsFrozen hD) (hvars hold)

theorem snapshot_bindings_map (bases : SnapTable) (Ω : Env) :
    (Ω.cyclicSnapshot bases).bindings =
      Ω.bindings.map (fun p => (p.1, p.2.cyclicSnapshot bases false ∅)) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  exact Env.cyclicSnapshot_bindings bases Ω i

/-- The actual source table and same-binding partners preserve validity in
any original context and original opaque payloads throughout a complete pass. -/
theorem snapshot_binding_provenance
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : Ω.SnapshotTable D Δ (Env.wfCtx Γ Ω) bases)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) :
    List.Forall₂ (fun p q : Binder × Value =>
      ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
      Ω.bindings (Ω.cyclicSnapshot bases).bindings ∧
      (∀ b ∈ (Ω.cyclicSnapshot bases).bindings, ∀ {Q name w},
        Read b.2 Q (.var name w) → w.Frozen Γ₀) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have each (p : Binder × Value) (hp : p ∈ Ω.bindings) :
      (∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
        Value.AllValidLifetimes Ξ
          (p.2.cyclicSnapshot bases false ∅).eraseHiddenLoanLifetimes.eraseCyclicSets) ∧
      (∀ {Q name w}, Read (p.2.cyclicSnapshot bases false ∅) Q (.var name w) →
        w.Frozen Γ₀) := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have hl : Ω.lookup i = some p.2 := by simp [Env.lookup, hi]
    have hv := hwf.bindingsWf p hp
    have hb := hwf.snapshot_bounds htable hl
    have hpairs := hclosed.snapshot_partners htable hl
    have hrel := p.2.cyclicSnapshot_repr false hwf.declsWf hv hb
    constructor
    · intro Ξ hvalid
      exact Value.cyclicSnapshot_erasedValid false hwf.declsWf (hv.weak hwf.declsWf) hvalid hb hpairs
    · exact snapshot_var_frozen hwf.declsWf hb hrel (hvars p hp)
  constructor
  · rw [snapshot_bindings_map]
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp, ?_⟩
    intro i hi hi'
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (each _ (List.getElem_mem hi)).1
  · intro p hp Q name w hr
    rw [snapshot_bindings_map] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (each q hq).2 hr

theorem cyclic_snapshot_support
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : Ω.SnapshotTable D Δ (Env.wfCtx Γ Ω) bases) :
    PreparationSupport Ω (Ω.cyclicSnapshot bases) := by
  refine ⟨fun Γ₀ hvars => (snapshot_binding_provenance hinv htable hvars).2, ?_⟩
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w},
      Read b.2 Q (.var name w) → w.Frozen (Env.wfCtx Γ Ω) := by
    intro b hb Q name w hr
    exact var_payload_frozen_of_wf (hwf.bindingsWf b hb) hr hwf.declsWf
  exact (snapshot_binding_provenance hinv htable hvars).1

theorem cyclic_snapshot_root_support
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {bases : SnapTable} {i : Nat} {v : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : Ω.SnapshotTable D Δ (Env.wfCtx Γ Ω) bases)
    (hl : Ω.lookup i = some v) :
    PreparationSupport Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
  have hv := hwf.bindingsWf (b, v) hb
  have hbound := hwf.snapshot_bounds htable hl
  have hpairs := hclosed.snapshot_partners htable hl
  have hrel := v.cyclicSnapshot_repr false hwf.declsWf hv hbound
  refine PreparationSupport.update hl ?_ ?_
  · intro Ξ hvalid
    exact Value.cyclicSnapshot_erasedValid false hwf.declsWf (hv.weak hwf.declsWf) hvalid hbound hpairs
  · intro Γ₀ hvars
    exact snapshot_var_frozen hwf.declsWf hbound hrel hvars

end BorrowCheck.LLBCA.Call
