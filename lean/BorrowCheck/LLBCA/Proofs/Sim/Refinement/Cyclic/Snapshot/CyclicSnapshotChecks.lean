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
  | .deadMutBorrow _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h | .bot none _, h
  | .bot (some _) _, h =>
      simp only [Value.eraseHiddenLoanLifetimes, reduceCtorEq] at h

/-- Erased form of `Value.snapshot_lives_of_partners` and
    `Value.cyclicSnapshot_allValid`: validity of the erased view
    (`eraseHiddenLoanLifetimes`) survives the snapshot pass, which commutes with
    the erasure. -/
theorem Value.cyclicSnapshot_erasedValid
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ξ : BC.LftCtx} {Α : BC.LftSet} {bases : SnapTable}
    {v : Value} (hidden : Bool) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ)
    (hf : v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
    (hbd : v.SnapshotBounds D Δ Γ Α bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p_0 τ_p τ_c_0 τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧ bases ℓ = c.toBC) :
    (v.cyclicSnapshot bases hidden Α).eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes
      Ξ := by
  have hb : v.SnapshotLives Ξ bases :=
    { cml := fun P vis ℓ Α_c α τ_f τs hr => by
        obtain ⟨Q, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hc, heq⟩ := hp _ _ _ _ _ _ _ hr
        have hbase : (bases ℓ).AllValidLifetimes Ξ := by
          rw [heq, ← Value.toBC_eraseHidden c,
            ← Value.toBC_eraseCyclicSets c.eraseHiddenLoanLifetimes]
          have hcE := (Read.eraseHidden hc).eraseCyclicSets
          exact toBC_allLive (hw.read hc).2.2.1.eraseHidden.eraseCyclicSets
            (Value.AllValidLifetimes.read hf hcE).2.2.2.2.2.2 rfl
        exact ⟨hbase, (hbd.cmlView hr).1.allValidLifetimes hD Ξ hbase⟩
      rb := fun hr => (hbd.rb hr).1.allValidLifetimes hD Ξ
          (Value.AllValidLifetimes.read hf hr.eraseHidden.eraseCyclicSets).2.2.2.2.1
      crb := fun hr => (hbd.crb hr).1.allValidLifetimes hD Ξ
          (Value.AllValidLifetimes.read hf hr.eraseHidden.eraseCyclicSets).2.2.2.2.2.1
      erase := fun F x y hx => (hbd.erase F x y).allValidLifetimes hD Ξ hx
      declsWf := hbd.decls ▸ hD
      folded := fun hr => by
        obtain ⟨T_d, -, hshape, -⟩ := (hw.read hr).1
        exact absurd (hshape.mpr rfl) Bool.false_ne_true }
  exact v.cyclicSnapshot_allValid_eh_ecs hidden Α hf hb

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

/-- The pass started outside all retained regions keeps `inits_frozen`: it changes no
    initial lifetime, and only nodes whose clause has no premise. -/
theorem Value.cyclicSnapshot_initsFrozen {Γ : BC.LftCtx} {X : Finset Lifetime}
    {bases : SnapTable} {v : Value} (h : v.InitsFrozen Γ X) :
    ∀ A, (v.cyclicSnapshot bases false A).InitsFrozen Γ X := by
  induction h with
  | lit he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .lit rfl
  | var he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .var rfl
  | bot he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .bot rfl
  | fnPtr he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .fnPtr rfl
  | deadMutBorrow he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .deadMutBorrow rfl
  | deadShrBorrow he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .deadShrBorrow rfl
  | cyclicMutLoan he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .cyclicMutLoan rfl
  | cyclicMutBorrow he =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .cyclicMutBorrow rfl
  | cyclicResBorrow he =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .cyclicResBorrow rfl
  | activatedResBorrow he =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .activatedResBorrow rfl
  | activatedResLoan he =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .activatedResLoan rfl
  | adtFolded he =>
      intro A; subst he
      simp only [Value.cyclicSnapshot, Bool.false_or, Bool.false_and]
      exact .adtFolded rfl
  | @tuple _ vs he _ ih =>
      intro A; subst he
      simp only [Value.cyclicSnapshot]
      refine .tuple rfl fun i hi => ?_
      have hi' : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
      rw [Values.cyclicSnapshot_get bases false A vs i hi']
      exact ih i hi' A
  | @adt _ T n αs? τs υs ηs τ_h_0? he _ ih =>
      intro A; subst he
      simp only [Value.cyclicSnapshot, Bool.true_or]
      rw [SnapTable.realizeFields_of_not bases _ (Or.inr (Or.inl rfl))]
      refine .adt rfl fun k hk => ?_
      have hk' : k < υs.length := by simpa only [Values.cyclicSnapshot_length] using hk
      rw [Values.cyclicSnapshot_get bases false A υs k hk']
      exact ih k hk' A
  | box he _ ih => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .box rfl (ih A)
  | fakeMutLoan he _ ih =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .fakeMutLoan rfl (ih A)
  | shrLoan he _ ih => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .shrLoan rfl (ih _)
  | ifThenElse he _ ih =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .ifThenElse rfl (ih A)
  | mutBorrow he hα _ ih =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .mutBorrow rfl hα (ih _)
  | shrBorrow he hα =>
      intro A; subst he
      simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]
      exact .shrBorrow rfl hα
  | mutLoan he hα => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .mutLoan rfl hα
  | virtualMutLoan he hα =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .virtualMutLoan rfl hα
  | resBorrow he hα hβ =>
      intro A; subst he
      simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]
      exact .resBorrow rfl hα hβ
  | resLoan he hα hβ _ ih =>
      intro A; subst he; simp only [Value.cyclicSnapshot]
      exact .resLoan rfl hα hβ fun hres => ih hres _
  | cyclicResLoan he hβ =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .cyclicResLoan rfl hβ

/-- `Value.cyclicSnapshot_initsFrozen` for `inits_kept`. -/
theorem Value.cyclicSnapshot_initsKept {Γ : BC.LftCtx} {X : Finset Lifetime}
    {bases : SnapTable} {v : Value} (h : v.InitsKept Γ X) :
    ∀ A, (v.cyclicSnapshot bases false A).InitsKept Γ X := by
  induction h with
  | lit he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .lit rfl
  | var he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .var rfl
  | bot he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .bot rfl
  | fnPtr he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .fnPtr rfl
  | deadMutBorrow he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .deadMutBorrow rfl
  | deadShrBorrow he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .deadShrBorrow rfl
  | cyclicMutLoan he => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .cyclicMutLoan rfl
  | cyclicMutBorrow he =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .cyclicMutBorrow rfl
  | cyclicResBorrow he =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .cyclicResBorrow rfl
  | shrBorrow he =>
      intro A; subst he
      simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]
      exact .shrBorrow rfl
  | @tuple _ _ vs he _ ih =>
      intro A; subst he
      simp only [Value.cyclicSnapshot]
      refine .tuple rfl fun i hi => ?_
      have hi' : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
      rw [Values.cyclicSnapshot_get bases false A vs i hi']
      exact ih i hi' A
  | @adt _ _ T n αs? τs υs ηs τ_h_0? he _ ih =>
      intro A; subst he
      simp only [Value.cyclicSnapshot, Bool.true_or]
      rw [SnapTable.realizeFields_of_not bases _ (Or.inr (Or.inl rfl))]
      refine .adt rfl fun k hk => ?_
      have hk' : k < υs.length := by simpa only [Values.cyclicSnapshot_length] using hk
      rw [Values.cyclicSnapshot_get bases false A υs k hk']
      exact ih k hk' A
  | @adtFolded _ _ T n αs? τs υs ηs τ_h_0? he _ ih =>
      intro A; subst he
      simp only [Value.cyclicSnapshot, Bool.false_or, Bool.false_and]
      rw [SnapTable.realizeFields_of_not bases _ (Or.inr (Or.inl rfl))]
      refine .adtFolded rfl fun k hk => ?_
      have hk' : k < υs.length := by simpa only [Values.cyclicSnapshot_length] using hk
      rw [Values.cyclicSnapshot_get bases false A υs k hk']
      exact ih k hk' A
  | box he _ ih => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .box rfl (ih A)
  | fakeMutLoan he _ ih =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .fakeMutLoan rfl (ih A)
  | shrLoan he _ ih => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .shrLoan rfl (ih _)
  | ifThenElse he _ ih =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .ifThenElse rfl (ih A)
  | activatedResBorrow he _ ih =>
      intro A; subst he
      simp only [Value.cyclicSnapshot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact .activatedResBorrow rfl (ih A)
  | activatedResLoan he _ ih =>
      intro A; subst he
      simp only [Value.cyclicSnapshot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact .activatedResLoan rfl (ih A)
  | mutBorrow he hα _ ih =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .mutBorrow rfl hα (ih _)
  | mutLoan he hα => intro A; subst he; simp only [Value.cyclicSnapshot]; exact .mutLoan rfl hα
  | virtualMutLoan he hα₀ hα =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .virtualMutLoan rfl hα₀ hα
  | resBorrow he hα hβ =>
      intro A; subst he
      simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]
      exact .resBorrow rfl hα hβ
  | resLoan he hα hβ _ ih =>
      intro A; subst he; simp only [Value.cyclicSnapshot]
      exact .resLoan rfl hα hβ (ih _)
  | cyclicResLoan he hβ =>
      intro A; subst he; simp only [Value.cyclicSnapshot]; exact .cyclicResLoan rfl hβ

/-- Every physical cyclic loan is below a retained-payload projection. -/
def Value.CyclesHidden (v : Value) : Prop :=
  ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) → PathElem.cycle ∈ P

theorem Value.CyclesHidden.subread {v c : Value} {P : PathElems}
    (h : v.CyclesHidden) (hr : Read v P c) (hP : PathElem.cycle ∉ P) :
    c.CyclesHidden := by
  intro Q vis ℓ Α_c α τ_f τs hc
  rcases List.mem_append.mp (h _ _ _ _ _ _ _ (hr.append hc)) with hm | hm
  · exact (hP hm).elim
  · exact hm

theorem Env.ClosedCycles.cyclesHidden
    {Ω : Env} {i : Nat} {v : Value}
    (h : Ω.ClosedCycles) (hlook : Ω.lookup i = some v) : v.CyclesHidden := by
  intro P vis ℓ Α_c α τ_f τs hr
  obtain ⟨π_b, β, _, τ_p, _, τ_c, c, hc, hp⟩ :=
    h.1 (EnvRead.base (π := ⟨i, P⟩) hlook hr)
  exact hp.2.subset (by simp)

private theorem Values.snapshot_images (bases : SnapTable) (A : BC.LftSet) (vs : List Value)
    (h : ∀ i (hi : i < vs.length), (vs[i].cyclicSnapshot bases false A).toBC = vs[i].toBC) :
    (Values.cyclicSnapshot bases false A vs).map Value.toBC = vs.map Value.toBC := by
  induction vs with
  | nil => simp only [Values.cyclicSnapshot, List.map_nil]
  | cons v vs ih =>
      rw [Values.cyclicSnapshot]
      have hv : (v.cyclicSnapshot bases false A).toBC = v.toBC := h 0 (by simp)
      simp only [List.map_cons, hv, ih (fun i hi => h (i + 1) (by simpa using hi))]

/-- The pass is BC-invisible when started outside all retained regions.
    ClosedCycles supplies the physical hiding premise in a source binding. -/
theorem Value.cyclicSnapshot_toBC
    (bases : SnapTable) (A : BC.LftSet) (v : Value) (hh : v.CyclesHidden) :
    (v.cyclicSnapshot bases false A).toBC = v.toBC := by
  cases v with
  | ifThenElse s b child τ_i_0 τ =>
      have hc := hh.subread (.ifThenElse rfl rfl (.base rfl rfl)) (by simp)
      simp only [Value.cyclicSnapshot, Value.toBC, child.cyclicSnapshot_toBC bases _ hc]
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      have hc := hh.subread (Read.resLoan rfl rfl (.base rfl rfl)) (by simp)
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.cyclicSnapshot, Value.toBC]
          | true => simp only [Value.cyclicSnapshot, Value.toBC]
      | true => simp only [Value.cyclicSnapshot, Value.toBC, c.cyclicSnapshot_toBC bases _ hc]
  | resBorrow | cyclicResBorrow =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.false_eq_true, ↓reduceIte]
  | activatedResLoan | activatedResBorrow =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      cases vis with
      | false => simp only [Value.cyclicSnapshot, Value.toBC]
      | true => simp only [Value.cyclicSnapshot, Value.toBC]
  | lit q l | var name c | mutLoan vis ℓ α₀ α τ_f τs
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c | virtualMutLoan α₀ α c τ_f τs
  | deadMutBorrow α τ_p τ_c c | deadShrBorrow α τ c | bot c τ
  | shrBorrow ℓ α₀ τ₀ α τ | fnPtr =>
      simp only [Value.cyclicSnapshot, Value.toBC, Bool.false_eq_true, if_false]
  | box c =>
      have hc := hh.subread (Read.derefBox rfl rfl (.base rfl rfl)) (by simp)
      simp only [Value.cyclicSnapshot, Value.toBC, c.cyclicSnapshot_toBC bases _ hc]
  | mutBorrow ℓ α₀ α τ₀ τ c =>
      have hc := hh.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl)) (by simp)
      simp only [Value.cyclicSnapshot, Value.toBC, c.cyclicSnapshot_toBC bases _ hc]
  | fakeMutLoan α c =>
      have hc := hh.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)) (by simp)
      simp only [Value.cyclicSnapshot, Value.toBC, c.cyclicSnapshot_toBC bases _ hc]
  | shrLoan vis ℓ α c =>
      have hc := hh.subread (Read.shrLoan rfl rfl (.base rfl rfl)) (by simp)
      cases vis with
      | false | true =>
          simp only [Value.cyclicSnapshot, Value.toBC, c.cyclicSnapshot_toBC bases _ hc]
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      have hm := hh [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      cases hm
  | tuple cs =>
      have hm : (Values.cyclicSnapshot bases false A cs).map Value.toBC = cs.map Value.toBC := by
        apply Values.snapshot_images
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_toBC bases _
          (hh.subread
            (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))
      simp only [Value.cyclicSnapshot, Value.toBC, hm]
  | adt T n cons αs τs cs =>
      have hm : (Values.cyclicSnapshot bases false A cs).map Value.toBC = cs.map Value.toBC := by
        apply Values.snapshot_images
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_toBC bases _
          (hh.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))
      simp only [Value.cyclicSnapshot, Bool.false_and, Bool.or_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte,
        SnapTable.realizeFields_of_not _ _ (Or.inr (Or.inl rfl))]
      cases cons with
      | false =>
          cases αs with
          | none | some αs => simp only [Value.toBC]
      | true => simp only [Value.toBC, hm]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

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
      DirectRefine.HiddenSafe Γ Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) ∧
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
      hr.sharedBorrowLinked_source (hΩ.sharedBorrowLinked_of_envRead hroot), ?_, ?_⟩
    · intro hAnon
      exact hr.forgettable_lower hΩ.declsWf
        (v.cyclicSnapshot_ordinaryBases false hΩ.declsWf hv hb).1 hv hw hsv hb.listsFree
          (hinv.core.anonDroppable hmem hAnon)
    · intro _ hview hfr hkept
      refine ⟨?_, Value.cyclicSnapshot_initsFrozen hfr _, Value.cyclicSnapshot_initsKept hkept _⟩
      rw [v.cyclicSnapshot_toBC bases ∅ (Env.ClosedCycles.cyclesHidden (by
        simpa only [Env.consAnonList_nil] using hinv.closedCycles) hlook)]
      exact hview
  have hpairs := hΩ.toWellFormed.cyclicPairs_of_closed hinv.closedCycles hlook
  have hpairs' := v.cyclicSnapshot_pairs false hΩ.declsWf hv hb hp hpairs
  have hwrite : EnvWrite Ω ⟨i, []⟩ (v.cyclicSnapshot bases false ∅)
      (Ω.update i (v.cyclicSnapshot bases false ∅)) := .base hlook (.base rfl rfl) rfl
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have hsafe : DirectRefine.HiddenSafe Γ Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) :=
    DirectRefine.cyclic_hiddenSafe hlook hr hwrite
      (by rw [v.cyclicSnapshot_toBC bases ∅ (hclosed.cyclesHidden hlook)])
  exact ⟨.cyclic hlook hr hcheck hpairs' hwrite, hsafe,
    DirectRefine.preserves (.cyclic hlook hr hcheck hpairs' hwrite) hsafe hinv⟩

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
    (hΩ.snapshot_bounds htable hlook hinv.hiddenListsWf_nil)
    (hclosed.snapshot_partners htable hlook) hlook

end BorrowCheck.LLBCA

end
