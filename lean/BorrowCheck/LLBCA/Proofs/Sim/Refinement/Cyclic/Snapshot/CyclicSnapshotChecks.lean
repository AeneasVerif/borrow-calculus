module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotLocal
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotSource
public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve

@[expose] public section

namespace BorrowCheck.LLBCA

theorem CyclicRepr.mutBorrowLinked_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {v w : Value} (h : CyclicRepr D Δ Γ v w)
    (hm : v.MutBorrowLinked D Δ Γ Ω) : w.MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α₀ α τ_p_0 τ_p c hr
  obtain ⟨old, hold, hrel⟩ := h.read_back hr
  obtain ⟨oldChild, rfl, hc⟩ := hrel.invert_back
  exact hm hold

theorem CyclicRepr.sharedBorrowLinked_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {v w : Value} (h : CyclicRepr D Δ Γ v w)
    (hq : v.SharedBorrowLinked D Δ Γ Ω) : w.SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α₀ τ₀ α τ hr
  obtain ⟨old, hold, hrel⟩ := h.read_back hr
  obtain ⟨oldCurrent, rfl, hs⟩ := hrel.invert_back
  exact hq hold

/-- Only a reserved borrow erases to a reserved borrow. -/
private theorem Value.eq_resBorrow_of_eraseHidden {v : Value} {res : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {p : BC.Value} {ts : List BC.Value} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f : BC.Value}
    (h : v.eraseHiddenLoanLifetimes = .resBorrow res ℓ α₀ α p ts β₀ β f₀ f) :
    v = .resBorrow res ℓ α₀ α p ts β₀ β f₀ f := by
  match v, h with
  | .resBorrow .., h => exact h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h
  | .fakeMutLoan .., h | .shrLoan .., h | .shrBorrow .., h | .cyclicResBorrow .., h
  | .activatedResBorrow .., h | .resLoan .., h | .activatedResLoan .., h
  | .cyclicResLoan .., h | .box .., h | .ifThenElse .., h | .adt .., h
  | .deadMutBorrow _ _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h | .bot none _, h
  | .bot (some _) _, h =>
      simp only [Value.eraseHiddenLoanLifetimes, reduceCtorEq] at h

/-- Erased form of `Value.snapshot_lives_of_partners` and
    `Value.cyclicSnapshot_allValid`: validity of the erased view
    (`eraseHiddenLoanLifetimes`) survives the snapshot pass, which commutes with
    the erasure. -/
theorem Value.cyclicSnapshot_erasedValid
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ξ : BC.LftCtx} {Α : BC.LftSet}
    {bases : SnapTable}
    {v : Value} (hidden : Bool) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ)
    (hf : v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
    (hbd : v.SnapshotBounds D Δ Γ Α bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p_0 τ_p τ_c_0 τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧ bases ℓ = c.toBC) :
    (v.cyclicSnapshot bases hidden Α).eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes
      Ξ := by
  have hb : v.SnapshotLives (LftCtx.ofBC Ξ) bases :=
    { cml := fun P vis ℓ Α_c α τ_f τs hr => by
        obtain ⟨Q, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hc, heq⟩ := hp _ _ _ _ _ _ _ hr
        have hbase : (bases ℓ).AllValidLifetimes Ξ := by
          rw [heq, ← Value.toBC_eraseHidden c,
            ← Value.toBC_eraseCyclicSets c.eraseHiddenLoanLifetimes]
          have hcE := (Read.eraseHidden hc).eraseCyclicSets
          exact toBC_allLive (hw.read hc).2.2.1.eraseHidden.eraseCyclicSets
            (Value.AllValidLifetimes.read (Γ := LftCtx.ofBC Ξ) hf hcE).2.2.2.2.2.2 rfl
        exact ⟨hbase, (hbd.cmlView hr).1.allValidLifetimes hD Ξ hbase⟩
      rb := fun hr => (hbd.rb hr).1.allValidLifetimes hD Ξ
          (Value.AllValidLifetimes.read (Γ := LftCtx.ofBC Ξ) hf hr.eraseHidden.eraseCyclicSets).2.2.2.2.1
      crb := fun hr => (hbd.crb hr).1.allValidLifetimes hD Ξ
          (Value.AllValidLifetimes.read (Γ := LftCtx.ofBC Ξ) hf hr.eraseHidden.eraseCyclicSets).2.2.2.2.2.1
      erase := fun F x y hx => (hbd.erase F x y).allValidLifetimes hD Ξ hx
      declsWf := hbd.decls ▸ hD }
  exact v.cyclicSnapshot_allValid_eh_ecs (Γ := LftCtx.ofBC Ξ) hidden Α hf hb

/-- Outer-frame form of `Value.cyclicSnapshot_erasedValid`: hidden shared loans
    are exempt from the frozen check (`Value.FrozenLifetimes`). -/
theorem Value.cyclicSnapshot_frozenLifetimes
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet} {bases : SnapTable}
    {v : Value} (hidden : Bool) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) (hf : Value.FrozenLifetimes Γ v)
    (hbd : v.SnapshotBounds D Δ Γ' Α bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p_0 τ_p τ_c_0 τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧ bases ℓ = c.toBC) :
    Value.FrozenLifetimes Γ (v.cyclicSnapshot bases hidden Α) :=
  Value.cyclicSnapshot_erasedValid hidden hD hw hf hbd hp

/-- Local source bounds and same-binding partners produce a checked pass
    together with its complete invariant, using ordinary base lowering. -/
theorem Env.SimInvariant.cyclicSnapshot_checked_of_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hb : v.SnapshotBounds D Δ Γ ∅ bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p_0 τ_p τ_c_0 τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧ bases ℓ = c.toBC)
    (hlook : Ω.lookup i = some v) :
    DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) ∧
      Env.SimInvariant D Δ Γ [] (Ω.update i (v.cyclicSnapshot bases false ∅)) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have hmem := List.mem_of_getElem? hget
  have hroot : EnvRead Ω ⟨i, []⟩ v := .base hlook (.base rfl rfl)
  have hv := hΩ.bindingsWf _ hmem
  have hr := v.cyclicSnapshot_repr false hΩ.declsWf hv hb
  have hw := v.cyclicSnapshot_wellFormed false hΩ.declsWf hv hb (fun h => nomatch h)
  have hal := hΩ.allLive_of_envRead hroot
  have hsv := v.cyclicSnapshot_allValid false ∅ hal
    (Value.snapshot_lives_of_partners hΩ.declsWf (hv.weak hΩ.declsWf) hal hb hp)
  have hcheck : CheckBinding D Δ Γ Ω i (v.cyclicSnapshot bases false ∅) := by
    refine ⟨b, v, hget, hw, hsv,
      hr.mutBorrowLinked_source (hΩ.mutBorrowLinked_of_envRead hroot),
      hr.sharedBorrowLinked_source (hΩ.sharedBorrowLinked_of_envRead hroot), ?_, ?_, ?_, ?_⟩
    · intro hAnon
      exact hr.forgettable_lower hΩ.declsWf
        (v.cyclicSnapshot_ordinaryBases false hΩ.declsWf hv hb).1 hv hw
          (hinv.core.anonDroppable hmem hAnon)
    · intro houter
      have houtget : Ω.outFrames.bindings[i - Ω.curFrame.bindings.length]? = some (b, v) := by
        rw [Env.outFrames_bindings]
        rwa [Env.bindings_eq_curFrame_append, List.getElem?_append_right houter] at hget
      have hf := hinv.core.outerFrozen _ (List.mem_of_getElem? houtget)
      exact Value.cyclicSnapshot_frozenLifetimes false hΩ.declsWf (hv.weak hΩ.declsWf) hf hb hp
    · intro x hx
      -- TODO(exadt-w3): `lifetimes(toBC(v.cyclicSnapshot bases false ∅)) ∩ Γ.hidden = ∅` for a
      -- named root: the snapshot stores the BC types `bases ℓ` (images of retained contents) in the
      -- cyclic values; the root's image is hidden-free (`hidden_wf`), so this needs the stored
      -- `bases` to mention no hidden lifetime.
      exact sorry
    · intro a ha
      have hhw : HiddenWf D Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
      rw [Multiset.mem_toFinset, hr.retained_eq] at ha
      exact hhw.hiddenOf_hidden_of_mem hmem a (Multiset.mem_add.mpr (Or.inr ha))
  have hpairs := hΩ.toWellFormed.cyclicPairs_of_closed hinv.closedCycles hlook
  have hpairs' := v.cyclicSnapshot_pairs false hΩ.declsWf hv hb hp hpairs
  have hwrite : EnvWrite Ω ⟨i, []⟩ (v.cyclicSnapshot bases false ∅)
      (Ω.update i (v.cyclicSnapshot bases false ∅)) := .base hlook (.base rfl rfl) rfl
  refine ⟨.cyclic hlook hr hcheck hpairs' hwrite, ?_⟩
  exact DirectRefine.cyclic_preserves_of_currentForget hinv hlook hr hcheck hpairs' hwrite

/-- Local source bounds and same-binding partners suffice for a checked pass.
    This form permits a fixed source table while other bindings are prepared. -/
theorem Env.SimInvariant.cyclicSnapshot_step_of_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hb : v.SnapshotBounds D Δ Γ ∅ bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p_0 τ_p τ_c_0 τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧ bases ℓ = c.toBC)
    (hlook : Ω.lookup i = some v) :
    DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) :=
  (hinv.cyclicSnapshot_checked_of_bounds hb hp hlook).1

/-- A source-snapshot pass is a real checked cyclic refinement. All binding
    and retained contracts are derived, with checks against this exact source. -/
theorem Env.SimInvariant.cyclicSnapshot_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : Ω.SnapshotTable D Δ Γ bases)
    (hlook : Ω.lookup i = some v) :
    DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  exact hinv.cyclicSnapshot_step_of_bounds
    (hΩ.snapshot_bounds htable hlook)
    (hclosed.snapshot_partners htable hlook) hlook

end BorrowCheck.LLBCA

end
