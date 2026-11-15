module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotChecks
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.BindingImages

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A fully checked hidden preparation exists for every source binding, with
    the original BC environment and the complete counted invariant preserved. -/
theorem Env.SimInvariant.hiddenCyclicSnapshot
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {v : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) :
    ∃ bases : SnapTable,
      Ω.SnapshotTable D Δ Γ bases ∧
      DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) ∧
      DirectRefine.HiddenSafe Γ Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) ∧
      Env.SimInvariant D Δ Γ [] (Ω.update i (v.cyclicSnapshot bases false ∅)) ∧
      Env.BindingImages Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) ∧
      (Ω.update i (v.cyclicSnapshot bases false ∅)).toBC = Ω.toBC := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨bases, htable⟩ := hΩ.toWellFormed.snapshot_table hΩ.allLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  obtain ⟨hstep, hsafe, hinv'⟩ := hinv.cyclicSnapshot_checked_of_bounds
    (hΩ.snapshot_bounds htable hlook hinv.hiddenListsWf_nil)
    (hclosed.snapshot_partners htable hlook) hlook
  have hh : v.CyclesHidden := by
    intro P vis ℓ Α_c α τ_f τs hr
    have hr' : EnvRead (Env.consAnonList [] Ω) ⟨i, P⟩
        (.cyclicMutLoan vis ℓ Α_c α τ_f τs) := by
      simpa only [Env.consAnonList_nil] using EnvRead.base (π := ⟨i, P⟩) hlook hr
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hc, hp⟩ := hinv.closedCycles.1 hr'
    exact hp.2.subset (by simp)
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have himage := Env.BindingImages.update hget (v.cyclicSnapshot_toBC bases ∅ hh)
  exact ⟨bases, htable, hstep, hsafe, hinv', himage,
    himage.toBC_eq (Env.curFrame_bindings_length_update _ _ _)⟩

end BorrowCheck.LLBCA

end
