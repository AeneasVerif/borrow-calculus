module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.PreparationSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotPass
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotRead

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.headLifetimes_cyclicSnapshot (bases : SnapTable) (A : BC.LftSet) (v : Value) :
    (v.cyclicSnapshot bases false A).headLifetimes = v.headLifetimes := by
  cases v with
  | bot w τ =>
      cases w with
      | none => simp [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.headLifetimes]
      | some w => simp [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.headLifetimes]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
  | fnPtr | ifThenElse =>
      simp [Value.cyclicSnapshot, Value.headLifetimes]

theorem Value.unkeptEdge_cyclicSnapshot (bases : SnapTable) (A : BC.LftSet) (v : Value) :
    (v.cyclicSnapshot bases false A).unkeptEdge = v.unkeptEdge := by
  funext e
  cases v with
  | bot w τ =>
      cases w with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.unkeptEdge]
      | some w =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.unkeptEdge]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
  | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.cyclicSnapshot, Value.unkeptEdge]

theorem Value.cyclicSnapshot_childAt_none (bases : SnapTable) (A : BC.LftSet) {v : Value}
    {e : PathElem} (h : v.childAt e = none) :
    (v.cyclicSnapshot bases false A).childAt e = none := by
  cases v with
  | bot w τ =>
      cases w with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.childAt]
      | some w =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp_all [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.childAt]
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt, List.getElem?_eq_none_iff] at h
          simp only [Value.cyclicSnapshot, Value.childAt]
          rw [List.getElem?_eq_none_iff, Values.cyclicSnapshot_length]
          exact h
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.cyclicSnapshot, Value.childAt]
  | adt T n cons αs τs vs ηs τ_h_0? =>
      cases e with
      | field i =>
          simp only [Value.childAt, List.getElem?_eq_none_iff] at h
          simp only [Value.cyclicSnapshot, Value.childAt]
          rw [SnapTable.realizeFields_of_not bases _ (Or.inr (Or.inl rfl)),
            List.getElem?_eq_none_iff, Values.cyclicSnapshot_length]
          exact h
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.cyclicSnapshot, Value.childAt]
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp_all [Value.cyclicSnapshot, Value.childAt]

private theorem Value.snapshotChildMode_of_kept {v c : Value} {e : PathElem}
    (hc : v.childAt e = some c) (hk : Value.KeptPath v [e] c) :
    v.snapshotChildMode false = false := by
  cases v with
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c w =>
      exact ((Value.UnkeptChild.of_unkeptEdge hc (by
        cases e with
        | cycle => rfl
        | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc)).not_keptPath
        hk).elim
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
      exact ((Value.UnkeptChild.of_unkeptEdge hc (by
        cases e with
        | loan => rfl
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)).not_keptPath
        hk).elim
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | box | adt | bot | fnPtr | ifThenElse =>
      rfl

/-- The visible pass keeps the head lifetimes along the kept paths. -/
theorem Value.cyclicSnapshot_keptHeadsIn {S : Set Lifetime} {bases : SnapTable} :
    ∀ {v : Value} (A : BC.LftSet), v.KeptHeadsIn S →
      (v.cyclicSnapshot bases false A).KeptHeadsIn S := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      intro A h
      apply Value.KeptHeadsIn.of_children_fwd
      · intro x hx
        rw [Value.headLifetimes_cyclicSnapshot] at hx
        exact h [] v (.base rfl rfl) x hx
      · exact Value.unkeptEdge_cyclicSnapshot bases A v
      · exact fun e he => Value.cyclicSnapshot_childAt_none bases A he
      · intro e c hc hk c' hc'
        rw [Value.cyclicSnapshot_childAt_visible hc, Value.snapshotChildMode_of_kept hc hk]
          at hc'
        cases hc'
        exact ih (sizeOf c) (hsize ▸ Value.sizeOf_childAt hc) rfl _
          (fun _ w hw => h _ w (hk.append hw))

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

theorem snapshot_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {bases : SnapTable} {hidden : Bool} {v : Value} {Α : BC.LftSet}
    (hD : D.WellFormed) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hrel : CyclicRepr D Δ Γ v (v.cyclicSnapshot bases hidden Α))
    (hvars : ∀ {Q name w}, Read v Q (.var name w) → w.FrozenValue Γ₀) :
    ∀ {Q name w}, Read (v.cyclicSnapshot bases hidden Α) Q (.var name w) →
      w.FrozenValue Γ₀ := by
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
  exact Value.FrozenValue.of_frozenIn
    (by rw [Value.cyclicSnapshot_hiddenLists]; exact (hvars hold).2.2.1)
    (payload.cyclicSnapshot_frozen bases _ _ (hpb.viewsFrozen hD) (hvars hold).2.2.2)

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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Ω : Env}
    {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : Ω.SnapshotTable D Δ Γ bases)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.FrozenValue Γ₀) :
    List.Forall₂ (fun p q : Binder × Value => InitsTransport p.2 q.2)
      Ω.bindings (Ω.cyclicSnapshot bases).bindings ∧
      (∀ b ∈ (Ω.cyclicSnapshot bases).bindings, ∀ {Q name w},
        Read b.2 Q (.var name w) → w.FrozenValue Γ₀) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have each (p : Binder × Value) (hp : p ∈ Ω.bindings) :
      InitsTransport p.2 (p.2.cyclicSnapshot bases false ∅) ∧
      (∀ {Q name w}, Read (p.2.cyclicSnapshot bases false ∅) Q (.var name w) →
        w.FrozenValue Γ₀) := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have hl : Ω.lookup i = some p.2 := by simp [Env.lookup, hi]
    have hv := hwf.bindingsWf p hp
    have hb := hwf.snapshot_bounds htable hl hinv.hiddenListsWf_nil
    have hrel := p.2.cyclicSnapshot_repr false hwf.declsWf hv hb
    constructor
    · exact ⟨fun F X => ⟨fun h => Value.cyclicSnapshot_initsFrozen h _,
        fun h => Value.cyclicSnapshot_initsKept h _⟩, fun S h => Value.cyclicSnapshot_keptHeadsIn _ h⟩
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : Ω.SnapshotTable D Δ Γ bases) :
    PreparationSupport Ω (Ω.cyclicSnapshot bases) := by
  refine ⟨fun Γ₀ hvars => (snapshot_binding_provenance hinv htable hvars).2, ?_⟩
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w},
      Read b.2 Q (.var name w) → w.FrozenValue Γ := by
    intro b hb Q name w hr
    exact var_payload_frozen_of_wf (hwf.bindingsWf b hb) hr hwf.declsWf
  exact (snapshot_binding_provenance hinv htable hvars).1

theorem cyclic_snapshot_root_support
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {bases : SnapTable} {i : Nat} {v : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : Ω.SnapshotTable D Δ Γ bases)
    (hl : Ω.lookup i = some v) :
    PreparationSupport Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
  have hv := hwf.bindingsWf (b, v) hb
  have hbound := hwf.snapshot_bounds htable hl hinv.hiddenListsWf_nil
  have hrel := v.cyclicSnapshot_repr false hwf.declsWf hv hbound
  refine PreparationSupport.update hl ?_ ?_
  · exact ⟨fun F X => ⟨fun h => Value.cyclicSnapshot_initsFrozen h _,
      fun h => Value.cyclicSnapshot_initsKept h _⟩, fun S h => Value.cyclicSnapshot_keptHeadsIn _ h⟩
  · intro Γ₀ hvars
    exact snapshot_var_frozen hwf.declsWf hbound hrel hvars

end BorrowCheck.LLBCA.Call
