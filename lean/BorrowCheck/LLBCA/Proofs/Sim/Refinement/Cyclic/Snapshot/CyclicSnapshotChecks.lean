module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotLocal
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotSource
public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsInvariant

@[expose] public section

namespace BorrowCheck.LLBCA

theorem CyclicRepr.mutBorrowLinked_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v w : Value} (h : CyclicRepr D Δ Γ v w)
    (hm : v.MutBorrowLinked D Δ Γ Ω) : w.MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α₀ α τ_p c hr
  obtain ⟨old, hold, hrel⟩ := h.read_back hr
  obtain ⟨oldChild, rfl, hc⟩ := hrel.invert_back
  exact hm hold

theorem CyclicRepr.sharedBorrowLinked_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v w : Value} (h : CyclicRepr D Δ Γ v w)
    (hq : v.SharedBorrowLinked D Δ Γ Ω) : w.SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ P α₀ τ₀ α τ hr
  obtain ⟨old, hold, hrel⟩ := h.read_back hr
  obtain ⟨oldCurrent, rfl, hs⟩ := hrel.invert_back
  exact hq hold

def Value.SnapshotLives (Γ : BC.LftCtx) (bases : LoanId → BC.Value) (v : Value) : Prop :=
  ∀ P vis ℓ α τ_f τs, Read v P (.cyclicMutLoan vis ℓ α τ_f τs) →
    (bases ℓ).AllValidLifetimes Γ

theorem Value.SnapshotLives.subread
    {Γ : BC.LftCtx} {bases : LoanId → BC.Value} {v c : Value} {P : PathElems}
    (h : v.SnapshotLives Γ bases) (hr : Read v P c) :
    c.SnapshotLives Γ bases := by
  intro Q vis ℓ α τ_f τs hc
  exact h _ _ _ _ _ _ (hr.append hc)

private theorem Values.snapshot_allValid
    {Γ : BC.LftCtx} {bases : LoanId → BC.Value} {hidden : Bool}
    (vs : List Value)
    (h : ∀ i (hi : i < vs.length), (vs[i].cyclicSnapshot bases hidden).AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ (Values.cyclicSnapshot bases hidden vs) := by
  induction vs with
  | nil =>
      rw [Values.cyclicSnapshot]
      trivial
  | cons v vs ih =>
      rw [Values.cyclicSnapshot]
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

theorem Value.cyclicSnapshot_allValid
    {Γ : BC.LftCtx} {bases : LoanId → BC.Value}
    (v : Value) (hidden : Bool)
    (hal : v.AllValidLifetimes Γ) (hb : v.SnapshotLives Γ bases) :
    (v.cyclicSnapshot bases hidden).AllValidLifetimes Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | resLoan vis ℓ α₀ α p c β₀ β f ts =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
        c.cyclicSnapshot_allValid hidden hal.2.2.2.2.1
          (hb.subread (Read.resLoan rfl rfl (.base rfl rfl))), hal.2.2.2.2.2⟩
  | resBorrow | cyclicResBorrow => exact hal
  | activatedResLoan α p c β f l =>
      exact ⟨hal.1, hal.2.1, l.cyclicSnapshot_allValid hidden hal.2.2.1
        (hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))), hal.2.2.2⟩
  | activatedResBorrow α p β f b =>
      exact ⟨hal.1, hal.2.1, b.cyclicSnapshot_allValid hidden hal.2.2.1
        (hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))), hal.2.2.2⟩
  | cyclicResLoan vis ℓ β₀ β f ts c =>
      exact ⟨hal.1, hal.2.1, c.cyclicSnapshot_allValid true hal.2.2.1
        (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl))), hal.2.2.2⟩
  | lit l | mutLoan vis ℓ α₀ α τ_f τs => exact hal
  | var name c =>
      exact c.cyclicSnapshot_allValid hidden hal
        (hb.subread (Read.var rfl rfl (.base rfl rfl)))
  | box c =>
      exact c.cyclicSnapshot_allValid hidden hal
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α τ c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, c.cyclicSnapshot_allValid hidden hal.2.2.2
        (hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  | cyclicMutBorrow ℓ α τ_p τ_c c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, c.cyclicSnapshot_allValid true hal.2.2.2
        (hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      exact ⟨hal.1, hal.2.1, c.cyclicSnapshot_allValid hidden hal.2.2.1
        (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))), hal.2.2.2⟩
  | fakeMutLoan α c =>
      exact ⟨hal.1, c.cyclicSnapshot_allValid hidden hal.2
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))⟩
  | shrLoan vis ℓ α c =>
      exact ⟨hal.1, c.cyclicSnapshot_allValid hidden hal.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))⟩
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hal
      | true => exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.1⟩
  | cyclicMutLoan vis ℓ α τ_f τs =>
      have hbase := hb [] vis ℓ α τ_f τs (.base rfl rfl)
      refine ⟨hal.1, hbase, ?_⟩
      intro σ hs
      obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hs
      exact hbase
  | deadMutBorrow α τ_p τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hal
      | some c =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, c.cyclicSnapshot_allValid hidden hal.2.2.2
            (hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl)))⟩
  | deadShrBorrow α τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hal
      | some c =>
          exact ⟨hal.1, hal.2.1, c.cyclicSnapshot_allValid hidden hal.2.2
            (hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl)))⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => trivial
      | some c =>
          exact c.cyclicSnapshot_allValid hidden hal
            (hb.subread (Read.bot rfl rfl (.base rfl rfl)))
  | tuple cs =>
      apply Values.snapshot_allValid
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact cs[i].cyclicSnapshot_allValid hidden (Values.AllValidLifetimes.get hal i hi)
        (hb.subread (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | adt T n cons αs τs cs =>
      have hfields : Values.AllValidLifetimes Γ cs := by
        cases αs with
        | none => exact hal
        | some αs => exact hal.2.2
      have hout : Values.AllValidLifetimes Γ (Values.cyclicSnapshot bases hidden cs) := by
        apply Values.snapshot_allValid
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_allValid hidden (Values.AllValidLifetimes.get hfields i hi)
          (hb.subread (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      dsimp only
      split
      · exact hout
      · cases αs with
        | none => exact hout
        | some αs => exact ⟨hal.1, hal.2.1, hout⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Same-binding partners make the pass preserve lifetime validity in ANY
    source lifetime set, including the frozen-only context of outer frames. -/
theorem Value.snapshot_lives_of_partners
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx} {bases : LoanId → BC.Value} {v : Value}
    (hw : v.WeakWellFormed D Δ)
    (hal : v.AllValidLifetimes Γ')
    (hp : ∀ P vis ℓ α τ_f τs, Read v P (.cyclicMutLoan vis ℓ α τ_f τs) →
      ∃ Q β τ_p τ_c c, Read v Q (.cyclicMutBorrow ℓ β τ_p τ_c c) ∧ bases ℓ = c.toBC) :
    v.SnapshotLives Γ' bases := by
  intro P vis ℓ α τ_f τs hr
  obtain ⟨Q, β, τ_p, τ_c, c, hc, heq⟩ := hp _ _ _ _ _ _ hr
  rw [heq]
  exact toBC_allLive (hw.read hc).2.2.1 (hal.read hc).2.2.2 rfl

/-- Local source bounds and same-binding partners suffice for a checked pass.
    This form permits a fixed source table while other bindings are prepared. -/
theorem Env.SimInvariant.cyclicSnapshot_step_of_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : LoanId → BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hidden : Bool)
    (hb : v.SnapshotBounds D Δ Γ bases)
    (hp : ∀ P vis ℓ α τ_f τs, Read v P (.cyclicMutLoan vis ℓ α τ_f τs) →
      ∃ Q β τ_p τ_c c, Read v Q (.cyclicMutBorrow ℓ β τ_p τ_c c) ∧ bases ℓ = c.toBC)
    (hlook : Ω.lookup i = some v) :
    DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases hidden)) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have hmem := List.mem_of_getElem? hget
  have hroot : EnvRead Ω ⟨i, []⟩ v := .base hlook (.base rfl rfl)
  have hv := hΩ.bindingsWf _ hmem
  have hr := v.cyclicSnapshot_repr hidden hΩ.declsWf hv hb
  have hw := v.cyclicSnapshot_wellFormed hidden hΩ.declsWf hv hb
  have hal := hΩ.allLive_of_envRead hroot
  have hcheck : CheckBinding D Δ Γ Ω i (v.cyclicSnapshot bases hidden) := by
    refine ⟨b, v, hget, hw,
      v.cyclicSnapshot_allValid hidden hal (Value.snapshot_lives_of_partners (hv.weak hΩ.declsWf) hal hp),
      hr.mutBorrowLinked_source (hΩ.mutBorrowLinked_of_envRead hroot),
      hr.sharedBorrowLinked_source (hΩ.sharedBorrowLinked_of_envRead hroot), ?_, ?_⟩
    · intro hAnon
      exact hr.forgettable_lower hΩ.declsWf (v.cyclicSnapshot_ordinaryBases hidden hb)
        hv hw (hinv.core.anonDroppable hmem hAnon)
    · intro houter
      have houtget : Ω.outFrames.bindings[i - Ω.curFrame.bindings.length]? = some (b, v) := by
        rw [Env.outFrames_bindings]
        rwa [Env.bindings_eq_curFrame_append, List.getElem?_append_right houter] at hget
      have hf := hinv.core.outerFrozen _ (List.mem_of_getElem? houtget)
      exact v.cyclicSnapshot_allValid hidden hf (Value.snapshot_lives_of_partners (hv.weak hΩ.declsWf) hf hp)
  have hpairs := hΩ.toWellFormed.cyclicPairs_of_closed hinv.closedCycles hlook
  exact .cyclic hlook hr hcheck (v.cyclicSnapshot_pairs hidden hΩ.declsWf hv hb hp hpairs hw)
    (.base hlook (.base rfl rfl) rfl)

/-- A source-snapshot pass is a real checked cyclic refinement. All binding
    and retained contracts are derived, with checks against this exact source. -/
theorem Env.SimInvariant.cyclicSnapshot_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : LoanId → BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hidden : Bool)
    (htable : ∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c c) → bases ℓ = c.toBC)
    (hlook : Ω.lookup i = some v) :
    DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases hidden)) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  exact hinv.cyclicSnapshot_step_of_bounds hidden
    (hΩ.toWellFormed.snapshot_bounds htable hlook)
    (hclosed.snapshot_partners htable hlook) hlook

end BorrowCheck.LLBCA

end
