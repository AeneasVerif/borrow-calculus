/-
  Checked environment refinement preserves the simulation invariant.
  See `doc/Proofs/llbca.typ`, § Environment refinement.
-/
module

public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Refine.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h : Refine D Δ Γ Ω Ω₁) (h' : Refine D Δ Γ Ω₁ Ω₂) :
    Refine D Δ Γ Ω Ω₂ := by
  induction h with
  | refl heq =>
      subst_vars
      exact h'
  | step hstep htail ih => exact .step hstep (ih h')

open BorrowCheck.BC (LftCtx)

/-- A root write is precisely the corresponding binding update. -/
theorem EnvWrite.root_eq {Ω Ω' : Env} {i : Nat} {v v' : Value}
    (hlook : Ω.lookup i = some v) (hwrite : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Ω' = Ω.update i v' :=
  hwrite.det (.base hlook (.base rfl rfl) rfl)

/-- A checked root replacement respects the frozen outer frames, whether the
    selected binding lies in the current frame or an outer frame. -/
theorem CheckBinding.outerFramesFrozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : CheckBinding D Δ Γ Ω i v') (hlook : Ω.lookup i = some v)
    (hf : Env.OuterFramesFrozen Γ Ω) :
    Env.OuterFramesFrozen Γ (Ω.update i v') := by
  by_cases hi : i < Ω.curFrame.bindings.length
  · exact hf.update_of_lt hi
  · obtain ⟨b, old, hget, hwf, hal, hmb, hsb, hforget, hfrozen⟩ := h
    exact hf.update hlook (fun _ => hfrozen (Nat.le_of_not_gt hi))

/-- A checked root replacement supplies local guards for every output binding;
    all outgoing pointers here are still checked against the source. -/
theorem CheckBinding.bindings {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v' : Value}
    (h : CheckBinding D Δ Γ Ω i v')
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hanon : Env.AnonDroppable D Δ Γ Ω) :
    ∀ p ∈ (Ω.update i v').bindings,
      p.2.WellFormed D Δ Γ ∅ false ∧ p.2.AllValidLifetimes Γ ∧
      p.2.MutBorrowLinked D Δ Γ Ω ∧ p.2.SharedBorrowLinked D Δ Γ Ω ∧
      (p.1 = .anon → Forgettable₀ D Δ (.ext Γ) ∅ false p.2) := by
  obtain ⟨b, old, hget, hwf', hal, hmb, hsb, hforget, hfrozen⟩ := h
  intro p hp
  rw [Env.bindings_update Ω i v' hget] at hp
  rcases List.mem_or_eq_of_mem_set hp with hp | rfl
  · obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hp
    have hlook : Ω.lookup j = some p.2 := by
      simp only [Env.lookup, List.getElem?_eq_getElem hj, heq, Option.map_some]
    have hr : EnvRead Ω ⟨j, []⟩ p.2 := .base hlook (.base rfl rfl)
    exact ⟨hwf.bindingsWf p hp, hwf.allLive_of_envRead hr,
      hwf.mutBorrowLinked_of_envRead hr, hwf.sharedBorrowLinked_of_envRead hr,
      hanon hp⟩
  · exact ⟨hwf', hal, hmb, hsb, hforget⟩

/-- Every checked ordinary root subtype preserves the complete invariant and
    counted acyclicity. This includes anonymous and outer-frame bindings. -/
theorem DirectRefine.physical_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v)
    (hsub : Subtype D Δ (.ext Γ) ∅ Ω.loanSet v v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hwrite : EnvWrite Ω ⟨i, []⟩ v' Ω')
    (hkeep : Value.CyclicContentsKept D Δ Γ v v') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hf := hcheck.outerFramesFrozen hlook hinv.core.outerFrozen
  obtain ⟨b, old, hget, hwf', hal, hmb, hsb, hforget, hfrozen⟩ := hcheck
  have hlookOld : Ω.lookup i = some old := by
    simp only [Env.lookup, hget, Option.map_some]
  have heq : old = v := Option.some.inj (hlookOld.symm.trans hlook)
  subst old
  have hbindings :=
    RetargetedBindings.updateAt hwf hget hforget hsub hal hwf' hmb hsb hkeep
  have hΩ := hwrite.root_eq hlook
  subst Ω'
  exact hbindings.simInvariant_of_permissive hwf.declsWf hwf.mono_allowDead
    hinv.core.anonDroppable hclosed hinv.borrowDepAcyclic hf

/-- Lift a value-level initial refinement through its actual root write. -/
theorem EnvWrite.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {i : Nat} {v w : Value}
    (hwrite : EnvWrite Ω ⟨i, []⟩ w Ω') (hlook : Ω.lookup i = some v)
    (hrel : InitialViews D Δ Γ v w) : Env.InitialViews D Δ Γ Ω Ω' := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have heq := hwrite.root_eq hlook
  subst Ω'
  exact Env.InitialViews.update hget hrel

/-- Every initial-view generator preserves counted acyclicity. Its local
    checks are needed for typing/linkage preservation, but not for this exact
    runtime-graph transport. -/
theorem DirectRefine.initial_acyclic
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value}
    {α : Option Lifetime}
    (hacyc : Ω.BorrowDepAcyclic) (hlook : Ω.lookup i = some v)
    (hread : Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') : Ω'.BorrowDepAcyclic :=
  (hroot.initialViews hlook (InitialViews.of_write hread hsub hwrite)).borrowDepAcyclic hacyc

/-- Every checked initial-view refinement preserves the complete simulation
    invariant and counted acyclicity, including opaque and outer-frame writes. -/
theorem DirectRefine.initial_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value}
    {α : Option Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v)
    (hread : Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have henv := hroot.initialViews hlook (InitialViews.of_write hread hsub hwrite)
  have hΩ := hroot.root_eq hlook
  subst Ω'
  have hf := hcheck.outerFramesFrozen hlook hinv.core.outerFrozen
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hwf' := henv.wellFormed hwf.toWellFormed
    (fun p hp => (hguards p hp).1)
    (fun p hp => (hguards p hp).2.2.1)
    (fun p hp => (hguards p hp).2.2.2.1)
  have hwal : Env.WellFormedAndLive D Δ Γ (Ω.update i v') :=
    ⟨hwf', fun p hp => (hguards p hp).2.1⟩
  refine ⟨⟨?_, ?_, hf⟩, ?_, henv.borrowDepAcyclic hinv.borrowDepAcyclic, ?_, ?_, ?_, ?_⟩
  · simpa only [Env.consAnonList_nil] using hwal
  · intro b w hp hAnon
    exact (hguards (b, w) hp).2.2.2.2 hAnon
  · rw [Env.consAnonList_nil]
    exact henv.closedCycles hclosed
  · have hhwf : HiddenWf D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    simpa only [Env.consAnonList_nil] using hhwf.initialViews henv
  · have hhcv : HiddenConstraintsValid Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid
    simpa only [Env.consAnonList_nil] using hhcv.initialViews henv
  · have hcsc : CyclicSetsCovered Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.cyclicSetsCovered
    simpa only [Env.consAnonList_nil] using hcsc.initialViews henv
  · -- TODO(exadt-w3): `shc_closed(Γ, Ω')` after a checked root refinement: the refinement changes the views of
    -- the refined borrows only (initial lifetimes, loans and their contents are kept), so the shared
    -- borrows and loans of `Ω'` match those of `Ω`.
    exact sorry

/-- Lift current-view transport through the actual root update. -/
theorem EnvWrite.currentViews {D : BC.DeclCtx} {Γ_s : LftCtx}
    {Ω Ω' : Env} {i : Nat} {v w : Value}
    (hwrite : EnvWrite Ω ⟨i, []⟩ w Ω') (hlook : Ω.lookup i = some v)
    (hrel : CurrentViews D Γ_s v w) : Env.CurrentViews D Γ_s Ω Ω' := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have heq := hwrite.root_eq hlook
  subst Ω'
  exact Env.CurrentViews.update hget hrel

/-- Every checked current-view generator preserves the full invariant and
    counted acyclicity. The current BC image may genuinely become more precise. -/
theorem DirectRefine.current_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Value}
    {α : Option Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v)
    (hspine : CurrentViewSpine Γ v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hwfNew : v'.WellFormed D Δ Γ ∅ false := by
    obtain ⟨b, old, hget, hnew⟩ := hcheck
    exact hnew.1
  have hwritten := hwfNew.read_at hwrite.readback hwf.declsWf
  have hc := hsub.toCompatRec hwf.declsWf hwritten.2.2.2.toL
  have henv := hroot.currentViews hlook (CurrentViews.of_write hspine hc hwrite)
  have hΩ := hroot.root_eq hlook
  subst Ω'
  have hf := hcheck.outerFramesFrozen hlook hinv.core.outerFrozen
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hwf' := henv.wellFormed hwf.toWellFormed
    (fun p hp => (hguards p hp).1)
    (fun p hp => (hguards p hp).2.2.1)
    (fun p hp => (hguards p hp).2.2.2.1)
  have hwal : Env.WellFormedAndLive D Δ Γ (Ω.update i v') :=
    ⟨hwf', fun p hp => (hguards p hp).2.1⟩
  refine ⟨⟨?_, ?_, hf⟩, ?_, henv.borrowDepAcyclic hinv.borrowDepAcyclic, ?_, ?_, ?_, ?_⟩
  · simpa only [Env.consAnonList_nil] using hwal
  · intro b w hp hAnon
    exact (hguards (b, w) hp).2.2.2.2 hAnon
  · rw [Env.consAnonList_nil]
    exact henv.closedCycles hclosed
  · -- TODO(exadt-w3): hiddenWf preservation by a checked root refinement: the refined
    -- root keeps the ADT values (headers and hidden lists) and the named bindings' BC
    -- lifetimes of the hidden set; needs a hidden-list transport for the refinement
    -- relation.
    sorry
  · have hhcv : HiddenConstraintsValid Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid
    simpa only [Env.consAnonList_nil] using hhcv.currentViews henv
  · have hcsc : CyclicSetsCovered Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.cyclicSetsCovered
    simpa only [Env.consAnonList_nil] using hcsc.currentViews henv
  · -- TODO(exadt-w3): `shc_closed(Γ, Ω')` after a checked root refinement: the refinement changes the views of
    -- the refined borrows only (initial lifetimes, loans and their contents are kept), so the shared
    -- borrows and loans of `Ω'` match those of `Ω`.
    exact sorry

/-- Lift structural cyclic representation through its actual root write. -/
theorem EnvWrite.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {i : Nat} {v w : Value}
    (hwrite : EnvWrite Ω ⟨i, []⟩ w Ω') (hlook : Ω.lookup i = some v)
    (hrel : CyclicRepr D Δ Γ v w) : Env.CyclicRepr D Δ Γ Ω Ω' := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have heq := hwrite.root_eq hlook
  subst Ω'
  exact Env.CyclicRepr.update hget hrel

/-- Preserve the complete invariant for a checked cyclic replacement whose
    actual retained CRL currents are forgettable. -/
theorem DirectRefine.cyclic_preserves_of_currentForget
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) (hrel : CyclicRepr D Δ Γ v v')
    (hcheck : CheckBinding D Δ Γ Ω i v') (hpairs : CyclicPairs D Δ Γ v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have henv := hroot.cyclicRepr hlook hrel
  have hΩ := hroot.root_eq hlook
  subst Ω'
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have hf := hcheck.outerFramesFrozen hlook hinv.core.outerFrozen
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hpairs' := CyclicPairs.update_bindings hwf.toWellFormed hclosed hget hpairs
  have hwf' := henv.wellFormed_of_currentForget hwf.toWellFormed
    (fun p hp => (hguards p hp).1) hpairs'
  have hwal : Env.WellFormedAndLive D Δ Γ (Ω.update i v') :=
    ⟨hwf', fun p hp => (hguards p hp).2.1⟩
  refine ⟨⟨?_, ?_, hf⟩, ?_, henv.borrowDepAcyclic hinv.borrowDepAcyclic, ?_, ?_, ?_, ?_⟩
  · simpa only [Env.consAnonList_nil] using hwal
  · intro b w hp hAnon
    exact (hguards (b, w) hp).2.2.2.2 hAnon
  · rw [Env.consAnonList_nil]
    exact henv.closedCycles hclosed
  · -- TODO(exadt-w3): hiddenWf preservation by a checked root refinement: the refined
    -- root keeps the ADT values (headers and hidden lists) and the named bindings' BC
    -- lifetimes of the hidden set; needs a hidden-list transport for the refinement
    -- relation.
    sorry
  · -- TODO(exadt-w3): hiddenConstraintsValid preservation by a checked root refinement:
    -- the shared loans, the ADT values below them and the mutable borrows / reserved
    -- loans on the way keep their lifetimes.
    sorry
  · -- TODO(exadt-w3): `cyclic_sets_covered(Γ, Ω.update i v')` preserved by a checked root
    -- refinement (`Env.CyclicRepr`): the cyclic pairs of the refined root are those of `v` at the
    -- same places with the same `Α_c` (cyclic values keep their stored set), but a visible
    -- shared loan on an anchor walk may be hidden, so the walk of the refined environment
    -- loses its lifetime: a member kept or used as a cover through it must be re-covered by
    -- a BC-visible lifetime (`reports/exadt-cyclic-pair.md` §4.2, tracked witnesses).
    sorry
  · -- TODO(exadt-w3): `shc_closed(Γ, Ω')` after a checked root refinement: the refinement changes the views of
    -- the refined borrows only (initial lifetimes, loans and their contents are kept), so the shared
    -- borrows and loans of `Ω'` match those of `Ω`.
    exact sorry

/-- Every checked cyclic generator preserves the full invariant and counted
    acyclicity. The unrestricted shared-base case uses its general WF theorem. -/
theorem DirectRefine.cyclic_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) (hrel : CyclicRepr D Δ Γ v v')
    (hcheck : CheckBinding D Δ Γ Ω i v') (hpairs : CyclicPairs D Δ Γ v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  exact DirectRefine.cyclic_preserves_of_currentForget hinv hlook hrel hcheck hpairs hroot

/-- Universal preservation for all four checked generators. -/
theorem DirectRefine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : DirectRefine D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  cases h with
  | physical hlook hs hc hw =>
      refine DirectRefine.physical_preserves hinv hlook hs hc hw ?_
      -- TODO(exadt-w3): `Value.CyclicContentsKept D Δ Γ v v'` for the checked physical step
      -- (P-SHV). `DirectRefine.physical` does not record it, and it does not follow from the
      -- root subtype (Subtype-CyclicMutableBorrow / -CyclicReservedLoan may subtype a retained
      -- value below the loan's base future type; counterexample in `reports/exadt-par-w2.md`,
      -- session 2). Its only producer, `EnvWrite.physicalRefine`, has it
      -- (`Write.cyclicContentsKept_of_writeRead` from `hkeepNew`). DECISION: add the premise
      -- `Value.CyclicContentsKept D Δ Γ v v'` to `DirectRefine.physical` (proof-side judgement,
      -- `doc/Proofs/llbca.typ`, checked refinement).
      exact sorry
  | initial hlook hr hs hcurrent hw hc hroot =>
      exact DirectRefine.initial_preserves hinv hlook hr hs hw hc hroot
  | current hlook hspine hnonempty hinitial hs hw hc hroot =>
      exact DirectRefine.current_preserves hinv hlook hspine hs hw hc hroot
  | cyclic hlook hr hc hp hw =>
      exact DirectRefine.cyclic_preserves hinv hlook hr hc hp hw

/-- Every finite checked refinement chain preserves the unchanged simulation
    invariant and the counted borrow-dependency acyclicity condition. -/
theorem Refine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Refine D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  revert hinv
  induction h with
  | refl heq =>
      intro hinv
      subst_vars
      exact hinv
  | step hstep htail ih =>
      intro hinv
      exact ih (hstep.preserves hinv)

/-- A selected physical retarget below a named current-frame binding is an
    actual checked refinement step. The existing binding retarget proof
    supplies the root subtype and all source-environment checks. -/
theorem EnvWrite.physicalRefine {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} {x : String}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hfind : Ω.findVarPos x = some π.pos)
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ (.ext Γ) (Ω.alphaAt Γ π) Ω.loanSet old new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hwfNew : new.WellFormed D Δ Γ (Ω.alphaAt Γ π))
    (halNew : new.AllValidLifetimes Γ)
    (hmbNew : new.MutBorrowLinked D Δ Γ Ω)
    (hsbNew : new.SharedBorrowLinked D Δ Γ Ω)
    (hkeepNew : Value.CyclicContentsKept D Δ Γ old new) :
    Refine D Δ Γ Ω Ω' := by
  have hbindings :=
    hwrite.retargetNamed hwf hfind hread hsub hback hwfNew halNew hmbNew hsbNew hkeepNew
  cases hwrite with
  | @base root out hlook hw hΩ =>
      subst Ω'
      obtain ⟨⟨b, v⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hv
      subst v
      obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
      have hget' : (Ω.update π.pos out).bindings[π.pos]? = some (b, out) := by
        rw [Env.bindings_update Ω π.pos out hget]
        simp [hi]
      obtain ⟨hi', hvalue'⟩ := List.getElem?_eq_some_iff.mp hget'
      have hroot := hbindings.forall₂.get hi hi'
      change BindingRetargets D Δ Γ Ω Ω.bindings[π.pos]
        (Ω.update π.pos out).bindings[π.pos] at hroot
      rw [hvalue, hvalue'] at hroot
      obtain ⟨hb, hdrop, hs, hal, hwfOut, hml, hmb, hsb⟩ := hroot
      have hnamed := Env.binder_of_findVarPos hfind hget
      have hlt : π.pos < Ω.curFrame.bindings.length := by
        rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
        exact hfind.1
      refine .step (.physical hlook hs ?_ (.base hlook (.base rfl rfl) rfl)) (.refl rfl)
      refine ⟨b, root, hget, hwfOut, hal, hmb, hsb, ?_, ?_⟩
      · intro hAnon
        rw [hnamed] at hAnon
        cases hAnon
      · intro houter
        exact (Nat.not_le_of_gt hlt houter).elim

end BorrowCheck.LLBCA

end
