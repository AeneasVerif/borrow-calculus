module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotImage
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.SharedPreparation

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Prepare the first `n` physical bindings using one fixed SOURCE table.
    Lookup is in the original environment, not the partially prepared one. -/
noncomputable def Env.cyclicSnapshotPrefix (bases : SnapTable) (Ω : Env) : Nat → Env
  | 0 => Ω
  | n + 1 =>
      match Ω.bindings[n]? with
      | none => Ω.cyclicSnapshotPrefix bases n
      | some (_, v) =>
          (Ω.cyclicSnapshotPrefix bases n).update n (v.cyclicSnapshot bases false ∅)

theorem Env.cyclicSnapshotPrefix_bindings
    (bases : SnapTable) (Ω : Env) (n i : Nat) :
    (Ω.cyclicSnapshotPrefix bases n).bindings[i]? =
      Ω.bindings[i]?.map (fun p =>
        (p.1, if i < n then p.2.cyclicSnapshot bases false ∅ else p.2)) := by
  induction n generalizing i with
  | zero =>
      simp only [Env.cyclicSnapshotPrefix, Nat.not_lt_zero, ↓reduceIte]
      cases Ω.bindings[i]? with
      | none => rfl
      | some p => rfl
  | succ n ih =>
      rw [Env.cyclicSnapshotPrefix]
      cases hget : Ω.bindings[n]? with
      | none =>
          rw [ih]
          by_cases hin : i = n
          · subst i
            rw [hget]
            rfl
          · have hiff : i < n + 1 ↔ i < n := by omega
            simp only [hiff]
      | some p =>
          obtain ⟨b, v⟩ := p
          have hlook := ih n
          rw [hget] at hlook
          simp only [Option.map_some, Nat.lt_irrefl, ↓reduceIte] at hlook
          rw [Env.bindings_update _ _ _ hlook]
          by_cases hin : i = n
          · subst i
            have hn := (List.getElem?_eq_some_iff.mp hlook).1
            simp only [List.getElem?_set_self hn, hget, Option.map_some,
              Nat.lt_succ_self, ↓reduceIte]
          · rw [List.getElem?_set_ne (Ne.symm hin), ih]
            have hiff : i < n + 1 ↔ i < n := by omega
            simp only [hiff]

theorem Env.cyclicSnapshotPrefix_frameLength
    (bases : SnapTable) (Ω : Env) (n : Nat) :
    (Ω.cyclicSnapshotPrefix bases n).curFrame.bindings.length =
      Ω.curFrame.bindings.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Env.cyclicSnapshotPrefix]
      cases Ω.bindings[n]? with
      | none => exact ih
      | some p =>
          exact (Env.curFrame_bindings_length_update _ _ _).trans ih

private theorem closedCycles_of_invariant
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Ω.ClosedCycles := by
  simpa only [Env.consAnonList_nil] using hinv.closedCycles

/-- The snapshot prefix keeps the hidden lifetimes of the environment. -/
theorem Env.hidden_cyclicSnapshotPrefix (bases : SnapTable) (Ω : Env) (n : Nat) :
    (Ω.cyclicSnapshotPrefix bases n).hidden = Ω.hidden := by
  have h : (Ω.cyclicSnapshotPrefix bases n).bindings.map (fun p => p.2.hidden) =
      Ω.bindings.map (fun p => p.2.hidden) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map, Env.cyclicSnapshotPrefix_bindings]
    cases Ω.bindings[i]? with
    | none => rfl
    | some p =>
        simp only [Option.map_some]
        split
        · rw [Value.hidden_cyclicSnapshot_selfref]
        · rfl
  simp only [Env.hidden, List.flatMap]
  rw [h]

/-- Fixed source bounds remain available when preparing a later binding:
    its entire physical value is still the original source value. -/
theorem Env.SimInvariant.cyclicSnapshotPrefix_refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : Ω.SnapshotTable D Δ (Env.hctx Γ Ω) bases)
    (n : Nat) :
    Refine D Δ Γ Ω (Ω.cyclicSnapshotPrefix bases n) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshotPrefix bases n) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := closedCycles_of_invariant hinv
  induction n with
  | zero => exact ⟨.refl rfl, hinv⟩
  | succ n ih =>
      obtain ⟨href, hi⟩ := ih
      rw [Env.cyclicSnapshotPrefix]
      cases hget : Ω.bindings[n]? with
      | none => exact ⟨href, hi⟩
      | some p =>
          obtain ⟨b, v⟩ := p
          have hsource : Ω.lookup n = some v := by
            simp only [Env.lookup, hget, Option.map_some]
          have hget' := Env.cyclicSnapshotPrefix_bindings bases Ω n n
          rw [hget] at hget'
          simp only [Option.map_some, Nat.lt_irrefl, ↓reduceIte] at hget'
          have hlook : (Ω.cyclicSnapshotPrefix bases n).lookup n = some v := by
            simp only [Env.lookup, hget', Option.map_some]
          obtain ⟨hstep, hi'⟩ := hi.cyclicSnapshot_checked_of_bounds
            (by rw [href.hctx_eq hΩ.declsWf]; exact hΩ.snapshot_bounds htable hsource)
            (hclosed.snapshot_partners htable hsource) hlook
          have htail : Refine D Δ Γ (Ω.cyclicSnapshotPrefix bases n)
              ((Ω.cyclicSnapshotPrefix bases n).update n (v.cyclicSnapshot bases false ∅)) :=
            .step hstep (.refl rfl)
          exact ⟨href.trans htail, hi'⟩

theorem Env.SimInvariant.cyclicSnapshotPrefix_views
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : Ω.SnapshotTable D Δ (Env.hctx Γ Ω) bases)
    (n : Nat) :
    Env.CyclicRepr D Δ (Env.hctx Γ Ω) Ω (Ω.cyclicSnapshotPrefix bases n) ∧
      Env.BindingImages Ω (Ω.cyclicSnapshotPrefix bases n) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := closedCycles_of_invariant hinv
  have each (i : Nat) {b : Binder} {v : Value}
      (hget : Ω.bindings[i]? = some (b, v)) :
      LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω) v (v.cyclicSnapshot bases false ∅) ∧
        (v.cyclicSnapshot bases false ∅).toBC = v.toBC := by
    have hlook : Ω.lookup i = some v := by
      simp only [Env.lookup, hget, Option.map_some]
    have hv := hΩ.bindingsWf _ (List.mem_of_getElem? hget)
    exact ⟨v.cyclicSnapshot_repr false hΩ.declsWf hv
      (hΩ.snapshot_bounds htable hlook),
      v.cyclicSnapshot_toBC bases ∅ (hclosed.cyclesHidden hlook)⟩
  constructor
  · intro i
    rw [Env.cyclicSnapshotPrefix_bindings]
    cases hget : Ω.bindings[i]? with
    | none => exact .none
    | some p =>
        obtain ⟨b, v⟩ := p
        by_cases hi : i < n
        · simp only [Option.map_some, if_pos hi]
          exact .some ⟨rfl, (each i hget).1⟩
        · simp only [Option.map_some, if_neg hi]
          exact .some ⟨rfl, LLBCA.CyclicRepr.refl v⟩
  · intro i
    rw [Env.cyclicSnapshotPrefix_bindings]
    cases hget : Ω.bindings[i]? with
    | none => exact .none
    | some p =>
        obtain ⟨b, v⟩ := p
        by_cases hi : i < n
        · simp only [Option.map_some, if_pos hi]
          exact .some ⟨rfl, (each i hget).2⟩
        · simp only [Option.map_some, if_neg hi]
          exact .some ⟨rfl, rfl⟩

/-- The visible pass keeps shared-loan visibility along every spine: realization only
    happens in hidden mode, off the spines. -/
theorem Value.cyclicSnapshot_spineVis (bases : SnapTable) (A : BC.LftSet) (v : Value) :
    CyclicRepr.SpineVis v (v.cyclicSnapshot bases false A) := by
  have hlist : ∀ (B : BC.LftSet) (vs : List Value),
      (∀ i (hi : i < vs.length), CyclicRepr.SpineVis vs[i] (vs[i].cyclicSnapshot bases false B)) →
      ∀ i (h₁ : i < vs.length) (h₂ : i < (Values.cyclicSnapshot bases false B vs).length),
        CyclicRepr.SpineVis vs[i] (Values.cyclicSnapshot bases false B vs)[i] := by
    intro B vs hall i h₁ h₂
    rw [Values.cyclicSnapshot_get bases false B vs i h₁]
    exact hall i h₁
  cases v with
  | box c =>
      simpa only [Value.cyclicSnapshot, CyclicRepr.SpineVis] using
        Value.cyclicSnapshot_spineVis bases A c
  | mutBorrow _ α₀ _ __0 _ c =>
      simpa only [Value.cyclicSnapshot, CyclicRepr.SpineVis] using
        Value.cyclicSnapshot_spineVis bases _ c
  | shrLoan vis _ α c =>
      simpa only [Value.cyclicSnapshot, CyclicRepr.SpineVis, true_and] using
        Value.cyclicSnapshot_spineVis bases _ c
  | fakeMutLoan _ c =>
      simpa only [Value.cyclicSnapshot, CyclicRepr.SpineVis] using
        Value.cyclicSnapshot_spineVis bases A c
  | resLoan _ _ α₀ _ _ c =>
      simpa only [Value.cyclicSnapshot, CyclicRepr.SpineVis] using
        Value.cyclicSnapshot_spineVis bases _ c
  | tuple vs =>
      simp only [Value.cyclicSnapshot, CyclicRepr.SpineVis]
      refine hlist A vs (fun i hi => ?_)
      have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact Value.cyclicSnapshot_spineVis bases A vs[i]
  | adt T n cons αs τs vs =>
      cases cons with
      | true =>
          simp only [Value.cyclicSnapshot, CyclicRepr.SpineVis,
            SnapTable.realizeFields_of_not bases _ (.inl rfl)]
          refine hlist A vs (fun i hi => ?_)
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          exact Value.cyclicSnapshot_spineVis bases A vs[i]
      | false => simp only [Value.cyclicSnapshot, CyclicRepr.SpineVis]
  | ifThenElse _ _ c =>
      simpa only [Value.cyclicSnapshot, CyclicRepr.SpineVis] using
        Value.cyclicSnapshot_spineVis bases A c
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan
  | shrBorrow | deadShrBorrow | bot | resBorrow | activatedResLoan | activatedResBorrow
  | cyclicResLoan | cyclicResBorrow | fnPtr =>
      simp only [Value.cyclicSnapshot, CyclicRepr.SpineVis]
  | variants T n τs vs V =>
      /- The fields' initial lifetimes, unguarded: those of the tuple of the fields. -/
      have he := (Value.tuple vs).cyclicSnapshot_initLfts bases A
      simp only [Value.cyclicSnapshot, Value.initLfts] at he
      simpa only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte, CyclicRepr.SpineVis]
        using he
termination_by sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem Env.cyclicSnapshotPrefix_spineVis (Ω : Env) (bases : SnapTable) (n : Nat) :
    Env.SpineVis Ω (Ω.cyclicSnapshotPrefix bases n) := by
  intro i
  rw [Env.cyclicSnapshotPrefix_bindings]
  cases hget : Ω.bindings[i]? with
  | none => exact .none
  | some p =>
      obtain ⟨b, v⟩ := p
      by_cases hi : i < n
      · simp only [Option.map_some, if_pos hi]
        exact .some (Value.cyclicSnapshot_spineVis bases ∅ v)
      · simp only [Option.map_some, if_neg hi]
        exact .some (CyclicRepr.SpineVis.refl v)

/-- A complete finite pass through all bindings, including outer frames. -/
noncomputable def Env.cyclicSnapshot (bases : SnapTable) (Ω : Env) : Env :=
  Ω.cyclicSnapshotPrefix bases Ω.bindings.length

theorem Env.cyclicSnapshot_bindings
    (bases : SnapTable) (Ω : Env) (i : Nat) :
    (Ω.cyclicSnapshot bases).bindings[i]? =
      Ω.bindings[i]?.map (fun p => (p.1, p.2.cyclicSnapshot bases false ∅)) := by
  rw [Env.cyclicSnapshot, Env.cyclicSnapshotPrefix_bindings]
  cases hget : Ω.bindings[i]? with
  | none => rfl
  | some p =>
      have hi := (List.getElem?_eq_some_iff.mp hget).1
      simp only [Option.map_some, if_pos hi]

/-- One finite, checked, BC-invisible pass for an arbitrary retained graph.
    All replacements refer to the same source snapshot. This is not an
    assertion that any fixed number of passes suffices for matching. -/
theorem Env.SimInvariant.cyclicSnapshot_refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ bases : SnapTable,
      Ω.SnapshotTable D Δ (Env.hctx Γ Ω) bases ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshot bases) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshot bases) ∧
      Env.CyclicRepr D Δ (Env.hctx Γ Ω) Ω (Ω.cyclicSnapshot bases) ∧
      Env.BindingImages Ω (Ω.cyclicSnapshot bases) ∧
      (Ω.cyclicSnapshot bases).curFrame.bindings.length = Ω.curFrame.bindings.length ∧
      (Ω.cyclicSnapshot bases).toBC = Ω.toBC := by
  have hΩ : Env.WellFormed D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.toWellFormed
  obtain ⟨bases, htable⟩ := hΩ.snapshot_table
    (by simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.allLive)
  obtain ⟨hr, hi⟩ := hinv.cyclicSnapshotPrefix_refines htable Ω.bindings.length
  obtain ⟨hv, himages⟩ := hinv.cyclicSnapshotPrefix_views htable Ω.bindings.length
  have hframe := Ω.cyclicSnapshotPrefix_frameLength bases Ω.bindings.length
  exact ⟨bases, htable, hr, hi, hv, himages, hframe, himages.toBC_eq hframe⟩

end BorrowCheck.LLBCA

end
