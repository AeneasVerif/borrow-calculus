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
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Layout
public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransport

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

/-- The framing rule survives a root replacement that lists no new hidden lifetime, provided an
    outer root is replaced by a value satisfying it. -/
theorem Env.OuterFramesViewFrozen.checkedUpdate {Γ : LftCtx} {Ω : Env} {i : Nat}
    {v v' : Value} (hlook : Ω.lookup i = some v) (hf : Env.OuterFramesViewFrozen Γ Ω)
    (hlists : (Ω.update i v').hiddenLists ⊆ Ω.hiddenLists)
    (hnew : Ω.curFrame.bindings.length ≤ i →
      v'.toBC.lifetimes ⊆ Γ.frozen ∧ v'.InitsFrozen Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists)) :
    Env.OuterFramesViewFrozen Γ (Ω.update i v') := by
  by_cases hi : i < Ω.curFrame.bindings.length
  · exact hf.update_of_lt hi hlists
  · exact hf.update hlook hlists (fun _ _ _ _ => hnew (Nat.le_of_not_gt hi))

/-- `Env.OuterFramesViewFrozen.checkedUpdate` for the third conjunct of the framing rule. -/
theorem Env.OuterFramesInitsKept.checkedUpdate {Γ : LftCtx} {Ω : Env} {i : Nat}
    {v v' : Value} (hlook : Ω.lookup i = some v) (hf : Env.OuterFramesInitsKept Γ Ω)
    (hlists : (Ω.update i v').hiddenLists ⊆ Ω.hiddenLists)
    (hnew : Ω.curFrame.bindings.length ≤ i →
      v'.InitsKept Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists)) :
    Env.OuterFramesInitsKept Γ (Ω.update i v') := by
  by_cases hi : i < Ω.curFrame.bindings.length
  · exact hf.update_of_lt hi hlists
  · exact hf.update hlook hlists (fun _ _ _ => hnew (Nat.le_of_not_gt hi))

/-- A checked root replacement that lists no new hidden lifetime respects the framing rule,
    whether the selected binding lies in the current frame or an outer frame. -/
theorem CheckBinding.outerFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : CheckBinding D Δ Γ Ω i v') (hlook : Ω.lookup i = some v)
    (hview : Env.OuterFramesViewFrozen Γ Ω) (hkept : Env.OuterFramesInitsKept Γ Ω)
    (hlists : (Ω.update i v').hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen Γ (Ω.update i v') ∧
      Env.OuterFramesInitsKept Γ (Ω.update i v') := by
  obtain ⟨b, old, hget, -, -, -, -, -, hfr⟩ := h
  have hlookOld : Ω.lookup i = some old := by
    simp only [Env.lookup, hget, Option.map_some]
  have heq : old = v := Option.some.inj (hlookOld.symm.trans hlook)
  subst old
  by_cases hi : i < Ω.curFrame.bindings.length
  · exact ⟨hview.update_of_lt hi hlists, hkept.update_of_lt hi hlists⟩
  · have hge := Nat.le_of_not_gt hi
    refine ⟨hview.update hlook hlists fun x hm hv hf => ?_,
      hkept.update hlook hlists fun x hm hk => ?_⟩
    · obtain ⟨h₁, h₂, -⟩ := hfr hge hv hf (hkept x v hm)
      exact ⟨h₁, h₂⟩
    · obtain ⟨hv, hf⟩ := hview x v hm
      exact (hfr hge hv hf hk).2.2

/-- An environment whose every ADT read comes back to an ADT read of `Ω` with the same hidden
    list lists no new hidden lifetime. -/
theorem Env.hiddenLists_subset_of_adtReads {Ω Ω' : Env} (g : Path → Path)
    (hread : ∀ {π : Path} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value},
      EnvRead Ω' π (.adt T n cons αs? τs υs ηs τ_h_0?) →
      ∃ T₀ n₀ cons₀ αs₀ τs₀ υs₀ τ₀, EnvRead Ω (g π) (.adt T₀ n₀ cons₀ αs₀ τs₀ υs₀ ηs τ₀)) :
    Ω'.hiddenLists ⊆ Ω.hiddenLists := by
  intro η hη
  obtain ⟨p, hp, hηp⟩ := Env.mem_hiddenLists.mp hη
  obtain ⟨Q, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩ := Value.mem_hiddenLists.mp hηp
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
  have hl : Ω'.lookup i = some p.2 := by
    simp only [Env.lookup, List.getElem?_eq_getElem hi, hget, Option.map_some]
  obtain ⟨_, _, _, _, _, _, _, hr₀⟩ := hread (π := ⟨i, Q⟩) (.base hl hr)
  exact hr₀.hiddenLists_subset (Value.mem_hiddenLists_adt hm)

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
      (p.1 = .anon → Forgettable D Δ Γ ∅ false p.2) := by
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

/-- The per-step fact of a refinement step from `Ω` to `Ω'` that the generators do not
    provide: `hidden_wf` is preserved and no new hidden lifetime is listed. The construction
    sites establish it from the hidden lists kept or dropped binding-wise and the named BC
    views of `Ω'` avoiding the hidden lifetimes (`Env.HiddenWf.of_kept`). Proof-only. -/
def DirectRefine.HiddenSafe (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  Env.HiddenWf Γ Ω → Env.HiddenWf Γ Ω' ∧ Ω'.hiddenLists ⊆ Ω.hiddenLists

/-- Every checked ordinary root subtype preserves the complete invariant and
    counted acyclicity. This includes anonymous and outer-frame bindings. -/
theorem DirectRefine.physical_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v)
    (hsub : Subtype D Δ Γ ∅ Ω.loanSet v v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hwrite : EnvWrite Ω ⟨i, []⟩ v' Ω')
    (hsafe : DirectRefine.HiddenSafe Γ Ω Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hhid : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  have hΩ := hwrite.root_eq hlook
  subst Ω'
  obtain ⟨hhid', hlists⟩ := hsafe hhid
  obtain ⟨hview, hkept⟩ := hcheck.outerFrames hlook
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerView)
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerKept) hlists
  obtain ⟨b, old, hget, hwf', hal, hmb, hsb, hforget, -⟩ := hcheck
  have hlookOld : Ω.lookup i = some old := by
    simp only [Env.lookup, hget, Option.map_some]
  have heq : old = v := Option.some.inj (hlookOld.symm.trans hlook)
  subst old
  have hbindings :=
    RetargetedBindings.updateAt hwf hget hforget hsub hal hwf' hmb hsb
  exact hbindings.simInvariant_of_permissive_hiddenWf hwf.declsWf hwf.mono_allowDead
    hinv.core.anonDroppable hclosed hinv.borrowDepAcyclic hview hkept hhid'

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
  have hlists : (Ω.update i v').hiddenLists ⊆ Ω.hiddenLists := by
    refine Env.hiddenLists_subset_of_adtReads id fun hr => ?_
    cases hr with
    | base hlook' hread' =>
        obtain ⟨v₀, hlook₀, hrel⟩ := henv.lookup_back hlook'
        obtain ⟨r, hr', hrel'⟩ := hrel.read_back hread'
        obtain ⟨cs, rfl, -⟩ := hrel'.invert_back
        exact ⟨_, _, _, _, _, cs, _, .base hlook₀ hr'⟩
  obtain ⟨hview, hkept⟩ := hcheck.outerFrames hlook
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerView)
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerKept) hlists
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hwf' := henv.wellFormed hwf.toWellFormed
    (fun p hp => (hguards p hp).1)
    (fun p hp => (hguards p hp).2.2.1)
    (fun p hp => (hguards p hp).2.2.2.1)
  have hwal : Env.WellFormedAndLive D Δ Γ (Ω.update i v') :=
    ⟨hwf', fun p hp => (hguards p hp).2.1⟩
  refine ⟨⟨?_, ?_, by simpa only [Env.consAnonList_nil] using hview,
    by simpa only [Env.consAnonList_nil] using hkept, ?_⟩, ?_,
    henv.borrowDepAcyclic hinv.borrowDepAcyclic⟩
  · simpa only [Env.consAnonList_nil] using hwal
  · intro b w hp hAnon
    exact (hguards (b, w) hp).2.2.2.2 hAnon
  · have hhid : Env.HiddenWf Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
    rw [Env.consAnonList_nil]
    refine hhid.transferLists id ?_ (fun _ _ he => he) ?_
    · intro π T n cons αs? τs υs ηs τ_h_0? hr
      cases hr with
      | base hlook' hread' =>
          obtain ⟨v₀, hlook₀, hrel⟩ := henv.lookup_back hlook'
          obtain ⟨r, hr', hrel'⟩ := hrel.read_back hread'
          obtain ⟨cs, rfl, -⟩ := hrel'.invert_back
          exact ⟨T, n, cons, αs?, τs, cs, τ_h_0?, .base hlook₀ hr'⟩
    · intro x w hmem
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      have hrel := henv j
      rw [List.getElem?_eq_getElem hj, hget] at hrel
      cases hget₀ : Ω.bindings[j]? with
      | none =>
          rw [hget₀] at hrel
          cases hrel
      | some entry =>
          rw [hget₀] at hrel
          cases hrel with
          | some hr =>
              obtain ⟨hb, hvw⟩ := hr
              rw [hvw.toBC_eq]
              have hentry : (BC.Binder.named x, entry.2) = entry := Prod.ext hb.symm rfl
              exact hhid.2.2 x entry.2 (by rw [hentry]; exact List.mem_of_getElem? hget₀)
  · rw [Env.consAnonList_nil]
    exact henv.closedCycles hclosed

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
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω')
    (hnamed : ∀ (x : String) (w : Value), (.named x, w) ∈ Ω'.bindings →
      w.toBC.lifetimes ∩ Γ.hidden = ∅) :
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
  have hlists : (Ω.update i v').hiddenLists ⊆ Ω.hiddenLists := by
    refine Env.hiddenLists_subset_of_adtReads id fun hr => ?_
    obtain ⟨r, hr', hrel⟩ := henv.read_back hr
    obtain ⟨cs, rfl, -⟩ := hrel.symm.adt
    exact ⟨_, _, _, _, _, cs, _, hr'⟩
  obtain ⟨hview, hkept⟩ := hcheck.outerFrames hlook
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerView)
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerKept) hlists
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hwf' := henv.wellFormed hwf.toWellFormed
    (fun p hp => (hguards p hp).1)
    (fun p hp => (hguards p hp).2.2.1)
    (fun p hp => (hguards p hp).2.2.2.1)
  have hwal : Env.WellFormedAndLive D Δ Γ (Ω.update i v') :=
    ⟨hwf', fun p hp => (hguards p hp).2.1⟩
  refine ⟨⟨?_, ?_, by simpa only [Env.consAnonList_nil] using hview,
    by simpa only [Env.consAnonList_nil] using hkept, ?_⟩, ?_,
    henv.borrowDepAcyclic hinv.borrowDepAcyclic⟩
  · simpa only [Env.consAnonList_nil] using hwal
  · intro b w hp hAnon
    exact (hguards (b, w) hp).2.2.2.2 hAnon
  · have hhid : Env.HiddenWf Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
    rw [Env.consAnonList_nil]
    refine hhid.transferLists id ?_ (fun _ _ he => he) hnamed
    intro π T n cons αs? τs υs ηs τ_h_0? hr
    obtain ⟨r, hr', hrel⟩ := henv.read_back hr
    obtain ⟨cs, rfl, -⟩ := hrel.symm.adt
    exact ⟨T, n, cons, αs?, τs, cs, τ_h_0?, hr'⟩
  · rw [Env.consAnonList_nil]
    exact henv.closedCycles hclosed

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
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω')
    (hnamed : ∀ (x : String) (w : Value), (.named x, w) ∈ Ω'.bindings →
      w.toBC.lifetimes ∩ Γ.hidden = ∅) :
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
  have hlists : (Ω.update i v').hiddenLists ⊆ Ω.hiddenLists := by
    refine Env.hiddenLists_subset_of_adtReads id fun hr => ?_
    obtain ⟨r, hr', hrel⟩ := henv.read_back hr
    obtain ⟨q, αs₀, cs, rfl, -, -⟩ := hrel.invert_back
    exact ⟨_, _, q, αs₀, _, cs, _, hr'⟩
  obtain ⟨hview, hkept⟩ := hcheck.outerFrames hlook
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerView)
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerKept) hlists
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hpairs' := CyclicPairs.update_bindings hwf.toWellFormed hclosed hget hpairs
  have hwf' := henv.wellFormed_of_currentForget hwf.toWellFormed
    (fun p hp => (hguards p hp).1) hpairs'
  have hwal : Env.WellFormedAndLive D Δ Γ (Ω.update i v') :=
    ⟨hwf', fun p hp => (hguards p hp).2.1⟩
  refine ⟨⟨?_, ?_, by simpa only [Env.consAnonList_nil] using hview,
    by simpa only [Env.consAnonList_nil] using hkept, ?_⟩, ?_,
    henv.borrowDepAcyclic hinv.borrowDepAcyclic⟩
  · simpa only [Env.consAnonList_nil] using hwal
  · intro b w hp hAnon
    exact (hguards (b, w) hp).2.2.2.2 hAnon
  · have hhid : Env.HiddenWf Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
    rw [Env.consAnonList_nil]
    refine hhid.transferLists id ?_ (fun _ _ he => he) hnamed
    intro π T n cons αs? τs υs ηs τ_h_0? hr
    obtain ⟨r, hr', hrel⟩ := henv.read_back hr
    obtain ⟨q, αs₀, cs, rfl, -, -⟩ := hrel.invert_back
    exact ⟨T, n, q, αs₀, τs, cs, τ_h_0?, hr'⟩
  · rw [Env.consAnonList_nil]
    exact henv.closedCycles hclosed

/-- Every checked cyclic generator preserves the full invariant and counted
    acyclicity. The unrestricted shared-base case uses its general WF theorem. -/
theorem DirectRefine.cyclic_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) (hrel : CyclicRepr D Δ Γ v v')
    (hcheck : CheckBinding D Δ Γ Ω i v') (hpairs : CyclicPairs D Δ Γ v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω')
    (hnamed : ∀ (x : String) (w : Value), (.named x, w) ∈ Ω'.bindings →
      w.toBC.lifetimes ∩ Γ.hidden = ∅) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  exact DirectRefine.cyclic_preserves_of_currentForget hinv hlook hrel hcheck hpairs hroot hnamed

/-- A cyclic step whose new root adds no lifetime to the BC view of the old root preserves
    `hidden_wf`: every ADT read of the new root comes back to an ADT read of the old root
    with the same list. -/
theorem DirectRefine.cyclic_hiddenSafe
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hlook : Ω.lookup i = some v) (hrel : CyclicRepr D Δ Γ v v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω')
    (hlft : v'.toBC.lifetimes ⊆ v.toBC.lifetimes) :
    DirectRefine.HiddenSafe Γ Ω Ω' := by
  intro hhid
  have henv := hroot.cyclicRepr hlook hrel
  have hΩ := hroot.root_eq hlook
  subst Ω'
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  refine ⟨hhid.transferLists id ?_ (fun _ _ he => he) (hhid.named_update hget hlft),
    Env.hiddenLists_subset_of_adtReads id fun hr => ?_⟩
  · intro π T n cons αs? τs υs ηs τ_h_0? hr
    obtain ⟨r, hr', hrel'⟩ := henv.read_back hr
    obtain ⟨q, αs₀, cs, rfl, -, -⟩ := hrel'.invert_back
    exact ⟨T, n, q, αs₀, τs, cs, τ_h_0?, hr'⟩
  · obtain ⟨r, hr', hrel'⟩ := henv.read_back hr
    obtain ⟨q, αs₀, cs, rfl, -, -⟩ := hrel'.invert_back
    exact ⟨_, _, q, αs₀, _, cs, _, hr'⟩

/-- A write of a value without ADT whose BC view adds no lifetime to the BC view of the
    overwritten value preserves `hidden_wf`. -/
theorem EnvWrite.leaf_hiddenSafe {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hwrite : EnvWrite Ω π new Ω') (hread : EnvRead Ω π old)
    (hnew : ∀ S T n c a t u ηs p, ¬ Read new S (.adt T n c a t u ηs p))
    (hlft : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    DirectRefine.HiddenSafe Γ Ω Ω' := by
  intro hhid
  cases hwrite with
  | @base root out hlook hw hΩ =>
      subst Ω'
      obtain ⟨⟨b, v⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hv
      subst v
      have hr : Read root π.projs old := by
        cases hread with
        | base hlook' hr =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hr
      have hsubset := hw.toBC_lifetimes_subset_of (S := ∅) hr
        (by simpa only [Finset.union_empty] using hlft)
      rw [Finset.union_empty] at hsubset
      refine ⟨hhid.update_of_subset hget (hw.listsKept_noAdt hnew) hsubset, ?_⟩
      intro η hη
      rcases Finset.mem_union.mp (Env.hiddenLists_update_subset Ω π.pos out hη) with h | h
      · exact h
      · obtain ⟨hlw, -⟩ := hhid.listsWf.2.read (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl))
        exact Env.hiddenLists_subset_of_lookup hlook ((hw.listsKept_noAdt hnew hlw).2 h)

private theorem values_closed_of_mem {τs : List BC.Value} {τ : BC.Value}
    (hc : BC.Values.ClosedIn [] τs) (hm : τ ∈ τs) : τ.Closed := by
  induction τs with
  | nil => exact absurd hm List.not_mem_nil
  | cons σ τs ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hc.1
      · exact ih hc.2 hm

/-- The constructor view `T::c(field_types(T_d, c, α⃗, τ⃗, []))` of a closed ADT type
    `T⟨α⃗, τ⃗⟩` mentions no lifetime outside it (in `lifetimes_nl`). -/
theorem BC.Value.cons_fieldTypes_lifetimes_subset {D : BC.DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : BC.TypeDecl} (hd : D.HasTypeDecl T T_d) {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hcl : (BC.Value.adt T αs τs).Closed) :
    (BC.Value.cons T c τs (T_d.fieldTypes c αs τs [])).lifetimes ⊆
      (BC.Value.adt T αs τs).lifetimes := by
  intro x hx
  simp only [BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff, Finset.notMem_empty,
    false_or] at hx
  obtain ⟨τ, hτ, hxτ⟩ := hx
  have hτs : ∀ τ ∈ τs, τ.Closed := fun τ hm => values_closed_of_mem hcl.2 hm
  rcases BC.TypeDecl.fieldTypes_lifetimes hD hd hτs hτ hxτ with h | h | ⟨τ', hτ', h⟩
  · simp only [BC.Value.lifetimes, coeLft_eq_map, Finset.mem_union, List.mem_toFinset,
      List.mem_flatMap, List.mem_map]
    exact Or.inl ⟨_, ⟨some x, h, rfl⟩, by simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]⟩
  · simp at h
  · simp only [BC.Value.lifetimes, Finset.mem_union, BC.Values.mem_foldl_lifetimes_iff,
      Finset.notMem_empty, false_or]
    exact Or.inr ⟨τ', hτ', h⟩

/-- A shared borrow reads no ADT. -/
theorem Value.shrBorrow_noAdt {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ : BC.Value}
    {α : Option Lifetime} :
    ∀ S T n c a t u ηs p, ¬ Read (.shrBorrow ℓ α₀ τ₀ α τ) S (.adt T n c a t u ηs p) := by
  intro S T n c a t u ηs p hr
  cases S with
  | nil => cases hr.det (.base rfl rfl)
  | cons e S =>
      obtain ⟨w, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => cases hc

/-- Place projection only reaches types whose lifetimes occur in the projected type. -/
theorem BC.Access.lifetimes_subset {Γ : BC.LftCtx} {τ τ' : BC.Value} {P : List BC.Proj}
    {k : BC.Capa} {Pi : BC.PathElems} (h : BC.Access Γ τ P k τ' Pi) :
    τ'.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | base hP hout hPi =>
      subst hout
      exact Finset.Subset.refl _
  | derefBox hv hP hPi hacc ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes]
      exact ih hx
  | derefMutBorrow hv hP hPi hk hacc ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih hx)
  | derefSharedBorrow hv hP hPi hk hacc ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih hx)
  | enterMutableLoan hv hdead hP hPi hacc ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih hx)
  | enterSharedLoan hv hk hP hPi hacc ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih hx)
  | enterReservedLoan hv hl hk hP hPi hacc ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (ih hx)))
  | fieldTuple hv hget hP hPi hacc ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff, Finset.notMem_empty,
        false_or]
      exact ⟨_, List.mem_of_getElem? hget, ih hx⟩
  | fieldCons hv hget hP hPi hacc ih =>
      subst hv
      intro x hx
      simp only [BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff, Finset.notMem_empty,
        false_or]
      exact ⟨_, List.mem_of_getElem? hget, ih hx⟩

/-- Writing the constructor view `T::c(field_types(T_d, c, α⃗, τ⃗, []))` over a closed ADT
    type `T⟨α⃗, τ⃗⟩` reached by place projection from `τ` adds no lifetime to `τ`. -/
theorem BC.Write.cons_fieldTypes_lifetimes_subset {D : BC.DeclCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {τ τ' : BC.Value} {Q : List BC.Proj} {k : BC.Capa} {Pi : BC.PathElems}
    {T : String} {T_d : BC.TypeDecl} (hd : D.HasTypeDecl T T_d) {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hcl : τ.Closed) (hacc : BC.Access Γ τ Q k (.adt T αs τs) Pi)
    (hwr : BC.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs [])) τ') :
    τ'.lifetimes ⊆ τ.lifetimes := by
  intro z hz
  rcases bcWrite_lifetimes hwr z hz with h | h
  · exact h
  · exact BC.Access.lifetimes_subset hacc
      (BC.Value.cons_fieldTypes_lifetimes_subset hD hd (hacc.closed hcl) h)

/-- Universal preservation for all four checked generators. -/
theorem DirectRefine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : DirectRefine D Δ Γ Ω Ω') (hsafe : DirectRefine.HiddenSafe Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hhid : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  have hnamed := (hsafe hhid).1.2.2
  cases h with
  | physical hlook hs hc hw =>
      exact DirectRefine.physical_preserves hinv hlook hs hc hw hsafe
  | initial hlook hr hs hcurrent hw hc hroot =>
      exact DirectRefine.initial_preserves hinv hlook hr hs hw hc hroot
  | current hlook hspine hnonempty hinitial hs hw hc hroot =>
      exact DirectRefine.current_preserves hinv hlook hspine hs hw hc hroot hnamed
  | cyclic hlook hr hc hp hw =>
      exact DirectRefine.cyclic_preserves hinv hlook hr hc hp hw hnamed

/-- Checked environment refinement whose every step preserves `hidden_wf`
    (`DirectRefine.HiddenSafe`): the refinements the simulation builds. Proof-only. -/
inductive SafeRefine (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Env → Env → Prop where
  | refl : ∀ {Ω Ω' : Env},
      Ω' = Ω →
      SafeRefine D Δ Γ Ω Ω'
  | step : ∀ {Ω₀ Ω₁ Ω₂ : Env},
      DirectRefine D Δ Γ Ω₀ Ω₁ →
      DirectRefine.HiddenSafe Γ Ω₀ Ω₁ →
      SafeRefine D Δ Γ Ω₁ Ω₂ →
      SafeRefine D Δ Γ Ω₀ Ω₂

theorem SafeRefine.toRefine {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : SafeRefine D Δ Γ Ω Ω') : Refine D Δ Γ Ω Ω' := by
  induction h with
  | refl heq => exact .refl heq
  | step hstep _ _ ih => exact .step hstep ih

theorem SafeRefine.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h : SafeRefine D Δ Γ Ω Ω₁) (h' : SafeRefine D Δ Γ Ω₁ Ω₂) :
    SafeRefine D Δ Γ Ω Ω₂ := by
  induction h with
  | refl heq =>
      subst_vars
      exact h'
  | step hstep hsafe htail ih => exact .step hstep hsafe (ih h')

/-- Every finite checked refinement chain preserves the unchanged simulation
    invariant and the counted borrow-dependency acyclicity condition. -/
theorem SafeRefine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : SafeRefine D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  revert hinv
  induction h with
  | refl heq =>
      intro hinv
      subst_vars
      exact hinv
  | step hstep hsafe htail ih =>
      intro hinv
      exact ih (hstep.preserves hsafe hinv)

/-- A selected physical retarget below a named current-frame binding is an
    actual checked refinement step. The existing binding retarget proof
    supplies the root subtype and all source-environment checks. -/
theorem EnvWrite.physicalRefine {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} {x : String}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhid₀ : Env.HiddenWf Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hfind : Ω.findVarPos x = some π.pos)
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ Γ.seal (Ω.alphaAt Γ π) Ω.loanSet old new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hwfNew : new.WellFormed D Δ Γ (Ω.alphaAt Γ π))
    (halNew : new.AllValidLifetimes Γ)
    (hmbNew : new.MutBorrowLinked D Δ Γ Ω)
    (hsbNew : new.SharedBorrowLinked D Δ Γ Ω)
    (hlft : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    SafeRefine D Δ Γ Ω Ω' := by
  have hbindings :=
    hwrite.retargetNamed hwf hhid₀ hfind hread hsub hback hwfNew halNew hmbNew hsbNew
  have hsafe : DirectRefine.HiddenSafe Γ Ω Ω' := fun hhid =>
    hwrite.retarget_hiddenWf hwf hhid hread hsub hback halNew hlft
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
      refine .step (.physical hlook hs ?_ (.base hlook (.base rfl rfl) rfl)) hsafe (.refl rfl)
      refine ⟨b, root, hget, hwfOut, hal, hmb, hsb, ?_, ?_⟩
      · intro hAnon
        rw [hnamed] at hAnon
        cases hAnon
      · intro houter
        exact (Nat.not_le_of_gt hlt houter).elim

end BorrowCheck.LLBCA

end
