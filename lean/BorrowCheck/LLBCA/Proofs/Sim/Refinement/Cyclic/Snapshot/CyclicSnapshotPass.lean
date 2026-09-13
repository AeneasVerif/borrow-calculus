module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotImage

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Prepare the first `n` physical bindings using one fixed SOURCE table.
    Lookup is in the original environment, not the partially prepared one. -/
def Env.cyclicSnapshotPrefix (bases : LoanId → BC.Value) (Ω : Env) : Nat → Env
  | 0 => Ω
  | n + 1 =>
      match Ω.bindings[n]? with
      | none => Ω.cyclicSnapshotPrefix bases n
      | some (_, v) =>
          (Ω.cyclicSnapshotPrefix bases n).update n (v.cyclicSnapshot bases false)

theorem Env.cyclicSnapshotPrefix_bindings
    (bases : LoanId → BC.Value) (Ω : Env) (n i : Nat) :
    (Ω.cyclicSnapshotPrefix bases n).bindings[i]? =
      Ω.bindings[i]?.map (fun p =>
        (p.1, if i < n then p.2.cyclicSnapshot bases false else p.2)) := by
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
    (bases : LoanId → BC.Value) (Ω : Env) (n : Nat) :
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
  intro π vis ℓ α τ_f τs hr
  have hr' : EnvRead (Env.consAnonList [] Ω) π (.cyclicMutLoan vis ℓ α τ_f τs) := by
    simpa only [Env.consAnonList_nil] using hr
  obtain ⟨π_b, β, τ_p, τ_c, c, hc, hp⟩ := hinv.closedCycles hr'
  exact ⟨π_b, β, τ_p, τ_c, c, by simpa only [Env.consAnonList_nil] using hc, hp⟩

/-- Fixed source bounds remain available when preparing a later binding:
    its entire physical value is still the original source value. -/
theorem Env.SimInvariant.cyclicSnapshotPrefix_refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {bases : LoanId → BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (htable : ∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c c) → bases ℓ = c.toBC)
    (n : Nat) :
    Refine D Δ Γ Ω (Ω.cyclicSnapshotPrefix bases n) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshotPrefix bases n) ∧
      (Ω.cyclicSnapshotPrefix bases n).BorrowDepAcyclic := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := closedCycles_of_invariant hinv
  induction n with
  | zero => exact ⟨.refl rfl, hinv, hacyc⟩
  | succ n ih =>
      obtain ⟨href, hi, ha⟩ := ih
      rw [Env.cyclicSnapshotPrefix]
      cases hget : Ω.bindings[n]? with
      | none => exact ⟨href, hi, ha⟩
      | some p =>
          obtain ⟨b, v⟩ := p
          have hsource : Ω.lookup n = some v := by
            simp only [Env.lookup, hget, Option.map_some]
          have hget' := Env.cyclicSnapshotPrefix_bindings bases Ω n n
          rw [hget] at hget'
          simp only [Option.map_some, Nat.lt_irrefl, ↓reduceIte] at hget'
          have hlook : (Ω.cyclicSnapshotPrefix bases n).lookup n = some v := by
            simp only [Env.lookup, hget', Option.map_some]
          have hstep := hi.cyclicSnapshot_step_of_bounds false
            (hΩ.toWellFormed.snapshot_bounds htable hsource)
            (hclosed.snapshot_partners htable hsource) hlook
          obtain ⟨hi', ha'⟩ := hstep.preserves hi ha
          have htail : Refine D Δ Γ (Ω.cyclicSnapshotPrefix bases n)
              ((Ω.cyclicSnapshotPrefix bases n).update n (v.cyclicSnapshot bases false)) :=
            .step hstep (.refl rfl)
          exact ⟨href.trans htail, hi', ha'⟩

theorem Env.SimInvariant.cyclicSnapshotPrefix_views
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {bases : LoanId → BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : ∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c c) → bases ℓ = c.toBC)
    (n : Nat) :
    Env.CyclicRepr D Δ Γ Ω (Ω.cyclicSnapshotPrefix bases n) ∧
      Env.BindingImages Ω (Ω.cyclicSnapshotPrefix bases n) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := closedCycles_of_invariant hinv
  have each (i : Nat) {b : Binder} {v : Value}
      (hget : Ω.bindings[i]? = some (b, v)) :
      LLBCA.CyclicRepr D Δ Γ v (v.cyclicSnapshot bases false) ∧
        (v.cyclicSnapshot bases false).toBC = v.toBC := by
    have hlook : Ω.lookup i = some v := by
      simp only [Env.lookup, hget, Option.map_some]
    have hv := hΩ.bindingsWf _ (List.mem_of_getElem? hget)
    exact ⟨v.cyclicSnapshot_repr false hΩ.declsWf hv
      (hΩ.toWellFormed.snapshot_bounds htable hlook),
      v.cyclicSnapshot_toBC bases (hclosed.cyclesHidden hlook)⟩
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

/-- A complete finite pass through all bindings, including outer frames. -/
def Env.cyclicSnapshot (bases : LoanId → BC.Value) (Ω : Env) : Env :=
  Ω.cyclicSnapshotPrefix bases Ω.bindings.length

theorem Env.cyclicSnapshot_bindings
    (bases : LoanId → BC.Value) (Ω : Env) (i : Nat) :
    (Ω.cyclicSnapshot bases).bindings[i]? =
      Ω.bindings[i]?.map (fun p => (p.1, p.2.cyclicSnapshot bases false)) := by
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
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic) :
    ∃ bases : LoanId → BC.Value,
      (∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime}
        {τ_p τ_c : BC.Value} {c : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c c) → bases ℓ = c.toBC) ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshot bases) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshot bases) ∧
      (Ω.cyclicSnapshot bases).BorrowDepAcyclic ∧
      Env.CyclicRepr D Δ Γ Ω (Ω.cyclicSnapshot bases) ∧
      Env.BindingImages Ω (Ω.cyclicSnapshot bases) ∧
      (Ω.cyclicSnapshot bases).curFrame.bindings.length = Ω.curFrame.bindings.length ∧
      (Ω.cyclicSnapshot bases).toBC = Ω.toBC := by
  have hΩ : Env.WellFormed D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.toWellFormed
  obtain ⟨bases, htable⟩ := hΩ.snapshot_table
  obtain ⟨hr, hi, ha⟩ := hinv.cyclicSnapshotPrefix_refines hacyc htable Ω.bindings.length
  obtain ⟨hv, himages⟩ := hinv.cyclicSnapshotPrefix_views htable Ω.bindings.length
  have hframe := Ω.cyclicSnapshotPrefix_frameLength bases Ω.bindings.length
  exact ⟨bases, htable, hr, hi, ha, hv, himages, hframe, himages.toBC_eq hframe⟩

end BorrowCheck.LLBCA

end
