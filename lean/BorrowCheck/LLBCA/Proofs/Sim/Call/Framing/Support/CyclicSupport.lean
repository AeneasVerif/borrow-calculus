module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.PreparationSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotPass

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem snapshot_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {bases : LoanId → BC.Value} {hidden : Bool} {v : Value}
    (hrel : CyclicRepr D Δ Γ v (v.cyclicSnapshot bases hidden))
    (hvars : ∀ {Q name w}, Read v Q (.var name w) → w.Frozen Γ₀) :
    ∀ {Q name w}, Read (v.cyclicSnapshot bases hidden) Q (.var name w) →
      w.Frozen Γ₀ := by
  intro Q name w hr
  obtain ⟨old, hold, hshape⟩ := hrel.read_back hr
  obtain ⟨payload, rfl, hpayload⟩ := hshape.invert_back
  obtain ⟨hidden', hread⟩ := hold.cyclicSnapshot bases hidden
  have heq := hread.det hr
  simp only [Value.cyclicSnapshot, Value.var.injEq, true_and] at heq
  rw [← heq]
  exact payload.cyclicSnapshot_frozen bases hidden' (hvars hold)

theorem snapshot_bindings_map (bases : LoanId → BC.Value) (Ω : Env) :
    (Ω.cyclicSnapshot bases).bindings =
      Ω.bindings.map (fun p => (p.1, p.2.cyclicSnapshot bases false)) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  exact Env.cyclicSnapshot_bindings bases Ω i

/-- The actual source table and same-binding partners preserve validity in
any original context and original opaque payloads throughout a complete pass. -/
theorem snapshot_binding_provenance
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    {bases : LoanId → BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τp τc : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τp τc c) → bases ℓ = c.toBC)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) :
    List.Forall₂ (fun p q : Binder × Value =>
      ∀ Ξ, p.2.eraseHiddenLoanLifetimes.AllValidLifetimes Ξ →
        q.2.eraseHiddenLoanLifetimes.AllValidLifetimes Ξ)
      Ω.bindings (Ω.cyclicSnapshot bases).bindings ∧
      (∀ b ∈ (Ω.cyclicSnapshot bases).bindings, ∀ {Q name w},
        Read b.2 Q (.var name w) → w.Frozen Γ₀) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have each (p : Binder × Value) (hp : p ∈ Ω.bindings) :
      (∀ Ξ, p.2.eraseHiddenLoanLifetimes.AllValidLifetimes Ξ →
        (p.2.cyclicSnapshot bases false).eraseHiddenLoanLifetimes.AllValidLifetimes Ξ) ∧
      (∀ {Q name w}, Read (p.2.cyclicSnapshot bases false) Q (.var name w) →
        w.Frozen Γ₀) := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have hl : Ω.lookup i = some p.2 := by simp [Env.lookup, hi]
    have hv := hwf.bindingsWf p hp
    have hb := hwf.snapshot_bounds htable hl
    have hpairs := hclosed.snapshot_partners htable hl
    have hrel := p.2.cyclicSnapshot_repr false hwf.declsWf hv hb
    constructor
    · intro Ξ hvalid
      exact Value.cyclicSnapshot_erasedValid false (hv.weak hwf.declsWf) hvalid hpairs
    · exact snapshot_var_frozen hrel (hvars p hp)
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
    {bases : LoanId → BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τp τc : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τp τc c) → bases ℓ = c.toBC) :
    PreparationSupport Ω (Ω.cyclicSnapshot bases) := by
  refine ⟨fun Γ₀ hvars => (snapshot_binding_provenance hinv htable hvars).2, ?_⟩
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w},
      Read b.2 Q (.var name w) → w.Frozen Γ := by
    intro b hb Q name w hr
    exact var_payload_frozen_of_wf (hwf.bindingsWf b hb) hr
  exact (snapshot_binding_provenance hinv htable hvars).1

theorem cyclic_snapshot_root_support
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {bases : LoanId → BC.Value} {i : Nat} {v : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τp τc : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τp τc c) → bases ℓ = c.toBC)
    (hl : Ω.lookup i = some v) :
    PreparationSupport Ω (Ω.update i (v.cyclicSnapshot bases false)) := by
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
    exact Value.cyclicSnapshot_erasedValid false (hv.weak hwf.declsWf) hvalid hpairs
  · intro Γ₀ hvars
    exact snapshot_var_frozen hrel hvars

end BorrowCheck.LLBCA.Call
