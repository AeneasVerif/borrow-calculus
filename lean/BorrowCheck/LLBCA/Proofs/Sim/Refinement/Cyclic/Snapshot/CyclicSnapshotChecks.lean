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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v w : Value} (h : CyclicRepr D Δ Γ v w)
    (hm : v.MutBorrowLinked D Δ Γ Ω) : w.MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α₀ α τ_p_0 τ_p c hr
  obtain ⟨old, hold, hrel⟩ := h.read_back hr
  obtain ⟨oldChild, rfl, hc⟩ := hrel.invert_back
  exact hm hold

theorem CyclicRepr.sharedBorrowLinked_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx} {Α : BC.LftSet} {bases : SnapTable}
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
      declsWf := hbd.decls ▸ hD }
  exact v.cyclicSnapshot_allValid_eh_ecs hidden Α hf hb

/-- Outer-frame form of `Value.cyclicSnapshot_erasedValid`: hidden shared loans
    are exempt from the frozen check (`Value.FrozenLifetimes`). -/
theorem Value.cyclicSnapshot_frozenLifetimes
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet} {bases : SnapTable}
    {v : Value} (hidden : Bool) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) (hf : Value.FrozenLifetimes Γ v)
    (hbd : v.SnapshotBounds D Δ Γ' Α bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p_0 τ_p τ_c_0 τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧ bases ℓ = c.toBC) :
    Value.FrozenLifetimes Γ (v.cyclicSnapshot bases hidden Α) :=
  Value.cyclicSnapshot_erasedValid hidden hD hw hf hbd hp

private theorem Values.hidden_congr {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), (ws[i]'(hlen ▸ hi)).hidden = vs[i].hidden) :
    Values.hidden ws = Values.hidden vs := by
  induction vs generalizing ws with
  | nil =>
      cases ws with
      | nil => rfl
      | cons w ws => simp at hlen
  | cons v vs ih =>
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
          have h0 := h 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          simp only [Values.hidden, h0,
            ih (by simpa using hlen) (fun i hi => h (i + 1) (by simpa using hi))]

/-- A realization keeps the hidden lists: it keeps every ADT's `η⃗` and only rewrites types
    and annotations. -/
theorem Value.Realized.hidden_eq {D : BC.DeclCtx} {Γ : BC.LftCtx} {v w : Value}
    (h : Value.Realized D Γ v w) : w.hidden = v.hidden := by
  induction h with
  | refl he => rw [he]
  | tuple hv hw hlen _ ih =>
      subst hv hw
      simpa only [Value.hidden] using Values.hidden_congr hlen ih
  | adt hv hw hlen _ ih =>
      subst hv hw
      simp only [Value.hidden, Values.hidden_congr hlen ih]
  | box hv hw _ ih | fakeMutLoan hv hw _ ih | mutBorrow hv hw _ ih =>
      subst hv hw
      simpa only [Value.hidden] using ih
  | shrLoan hv hw _ _ ih | ifThenElse hv hw _ _ ih | resLoan hv hw _ _ ih =>
      subst hv hw
      simpa only [Value.hidden] using ih
  | mutLoan hv hw | virtualMutLoan hv hw | cyclicMutLoan hv hw | cyclicResLoan hv hw
  | resBorrow hv hw | cyclicResBorrow hv hw | activatedResLoan hv hw
  | activatedResBorrow hv hw =>
      subst hv hw
      simp only [Value.hidden]

/-- The cyclic snapshot keeps the hidden lists: it rewrites types and annotations, keeps every
    `η⃗`, and the realization of the fields of an exposed abstract ADT is a `Value.Realized`
    step. -/
theorem Value.hidden_cyclicSnapshot (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (v : Value) : (v.cyclicSnapshot bases hidden A).hidden = v.hidden := by
  suffices key : ∀ N, ∀ v : Value, sizeOf v < N → ∀ (hidden : Bool) (A : BC.LftSet),
      (v.cyclicSnapshot bases hidden A).hidden = v.hidden from key _ v (Nat.lt_succ_self _) hidden A
  intro N
  induction N with
  | zero => intro v hv; omega
  | succ N ih =>
  intro v hv hidden A
  cases v with
  | lit | fnPtr | mutLoan | deadMutBorrow | deadShrBorrow | cyclicMutLoan =>
      simp only [Value.cyclicSnapshot, Value.hidden]
  | shrBorrow | resBorrow | cyclicResBorrow =>
      simp only [Value.cyclicSnapshot, Value.hidden]
  | ifThenElse s b c τ_i_0 τ =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | var x c =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | box c =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c c =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | virtualMutLoan α₀ α c τ_f τs =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | fakeMutLoan α c =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | shrLoan vis ℓ α c =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih c (by simp at hv; omega) _ _]
  | activatedResLoan α p c β f u =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih u (by simp at hv; omega) _ _]
  | activatedResBorrow α p β f u =>
      simp only [Value.cyclicSnapshot, Value.hidden, ih u (by simp at hv; omega) _ _]
  | bot ov τ =>
      cases ov with
      | none => simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.hidden]
      | some c =>
          simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.hidden,
            ih c (by simp at hv; omega) _ _]
  | tuple cs =>
      have hm : Values.hidden (Values.cyclicSnapshot bases hidden A cs) = Values.hidden cs := by
        apply Values.hidden_congr (Values.cyclicSnapshot_length bases hidden A cs).symm
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        rw [Values.cyclicSnapshot_get bases hidden A cs i hi]
        exact ih cs[i] (by simp at hv; omega) _ _
      simp only [Value.cyclicSnapshot, Value.hidden, hm]
  | adt T n cons αs τs cs ηs ζ φ =>
      have hm : Values.hidden (Values.cyclicSnapshot bases hidden A cs) = Values.hidden cs := by
        apply Values.hidden_congr (Values.cyclicSnapshot_length bases hidden A cs).symm
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        rw [Values.cyclicSnapshot_get bases hidden A cs i hi]
        exact ih cs[i] (by simp at hv; omega) _ _
      have hr : ∀ (e : Bool) (ss : List Value),
          Values.hidden (bases.realizeFields e A T n cons αs τs ss) = Values.hidden ss := by
        intro e ss
        apply Values.hidden_congr (SnapTable.realizeFields_length ..).symm
        intro i hi
        rw [SnapTable.realizeFields_getElem]
        exact (SnapTable.realizeAt_realized ..).hidden_eq
      simp only [Value.cyclicSnapshot, Value.hidden, hr, hm]

/-- The cyclic snapshot of a binding keeps its hidden list. -/
theorem Value.hidden_cyclicSnapshot_selfref (bases : SnapTable) (A : BC.LftSet) (v : Value) :
    (v.cyclicSnapshot bases false A).hidden = v.hidden :=
  v.hidden_cyclicSnapshot bases false A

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
  | pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c c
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
      cases cons with
      | false =>
          cases αs with
          | none | some αs =>
              simp only [Value.cyclicSnapshot, Bool.false_and, Bool.or_false, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, Value.toBC]
      | true =>
          simp only [Value.cyclicSnapshot, Bool.false_and, Bool.or_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Value.toBC,
            SnapTable.realizeFields_of_not _ _ (Or.inl rfl), hm]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

private theorem Values.snapshot_initLfts (bases : SnapTable) (A : BC.LftSet) (vs : List Value)
    (h : ∀ i (hi : i < vs.length),
      (vs[i].cyclicSnapshot bases false A).initLfts = vs[i].initLfts) :
    Values.initLfts (Values.cyclicSnapshot bases false A vs) = Values.initLfts vs := by
  induction vs with
  | nil => simp only [Values.cyclicSnapshot, Values.initLfts]
  | cons v vs ih =>
      rw [Values.cyclicSnapshot]
      have hv : (v.cyclicSnapshot bases false A).initLfts = v.initLfts := h 0 (by simp)
      simp only [Values.initLfts, hv, ih (fun i hi => h (i + 1) (by simpa using hi))]

/-- Outside retained regions the pass keeps every borrow and loan with its lifetimes, so the
    initial lifetimes BC sees are unchanged. -/
theorem Value.cyclicSnapshot_initLfts (bases : SnapTable) (A : BC.LftSet) (v : Value) :
    (v.cyclicSnapshot bases false A).initLfts = v.initLfts := by
  cases v with
  | ifThenElse s b c τ_i_0 τ =>
      simp only [Value.cyclicSnapshot, Value.initLfts, c.cyclicSnapshot_initLfts bases A]
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      simp only [Value.cyclicSnapshot, Value.initLfts, c.cyclicSnapshot_initLfts bases _]
  | box c =>
      simp only [Value.cyclicSnapshot, Value.initLfts, c.cyclicSnapshot_initLfts bases A]
  | mutBorrow ℓ α₀ α τ₀ τ c =>
      simp only [Value.cyclicSnapshot, Value.initLfts, c.cyclicSnapshot_initLfts bases _]
  | fakeMutLoan α c =>
      simp only [Value.cyclicSnapshot, Value.initLfts, c.cyclicSnapshot_initLfts bases A]
  | shrLoan vis ℓ α c =>
      simp only [Value.cyclicSnapshot, Value.initLfts, c.cyclicSnapshot_initLfts bases _]
  | lit | var | mutLoan | cyclicMutBorrow | virtualMutLoan | pinnedMutBorrow | deadMutBorrow
  | deadShrBorrow | bot | shrBorrow | fnPtr | resBorrow | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicMutLoan =>
      simp only [Value.cyclicSnapshot, Value.initLfts]
  | tuple cs =>
      have hm : Values.initLfts (Values.cyclicSnapshot bases false A cs) = Values.initLfts cs := by
        apply Values.snapshot_initLfts
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_initLfts bases A
      simp only [Value.cyclicSnapshot, Value.initLfts, hm]
  | adt T n cons αs τs cs =>
      have hm : Values.initLfts (Values.cyclicSnapshot bases false A cs) = Values.initLfts cs := by
        apply Values.snapshot_initLfts
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_initLfts bases A
      cases cons with
      | false =>
          simp only [Value.cyclicSnapshot, Bool.false_and, Bool.or_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Value.initLfts]
      | true =>
          simp only [Value.cyclicSnapshot, Bool.false_and, Bool.or_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Value.initLfts,
            SnapTable.realizeFields_of_not _ _ (Or.inl rfl), hm]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

private theorem Values.anchorsHidden_iff {vs : List Value} :
    Values.AnchorsHidden vs ↔ ∀ v ∈ vs, v.AnchorsHidden := by
  induction vs with
  | nil => simp only [Values.AnchorsHidden, List.not_mem_nil, false_imp_iff, implies_true]
  | cons v vs ih => simp only [Values.AnchorsHidden, ih, List.mem_cons, forall_eq_or_imp]

private theorem Values.anchorsHidden_of_get {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), (ws[i]'(hlen ▸ hi)).AnchorsHidden) :
    Values.AnchorsHidden ws := by
  rw [Values.anchorsHidden_iff]
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  exact h i (hlen ▸ hi)

/-- A realization keeps the fold anchors. -/
theorem Value.Realized.anchorsHidden {D : BC.DeclCtx} {Γ : BC.LftCtx} {v w : Value}
    (h : Value.Realized D Γ v w) : v.AnchorsHidden → w.AnchorsHidden := by
  induction h with
  | refl he => intro hv; rw [he]; exact hv
  | tuple hv hw hlen _ ih =>
      subst hv hw
      intro hv
      simp only [Value.AnchorsHidden, Values.anchorsHidden_iff] at hv ⊢
      apply (Values.anchorsHidden_iff).mp (Values.anchorsHidden_of_get hlen _)
      intro i hi
      exact ih i hi (hv _ (List.getElem_mem hi))
  | adt hv hw hlen _ ih =>
      subst hv hw
      intro hv
      simp only [Value.AnchorsHidden] at hv ⊢
      refine ⟨hv.1, Values.anchorsHidden_of_get hlen fun i hi => ih i hi ?_⟩
      exact (Values.anchorsHidden_iff.mp hv.2) _ (List.getElem_mem hi)
  | box hv hw _ ih | fakeMutLoan hv hw _ ih | mutBorrow hv hw _ ih =>
      subst hv hw
      simpa only [Value.AnchorsHidden] using ih
  | shrLoan hv hw _ _ ih | ifThenElse hv hw _ _ ih | resLoan hv hw _ _ ih =>
      subst hv hw
      simpa only [Value.AnchorsHidden] using ih
  | mutLoan hv hw | virtualMutLoan hv hw | cyclicMutLoan hv hw | cyclicResLoan hv hw
  | resBorrow hv hw | cyclicResBorrow hv hw | activatedResLoan hv hw
  | activatedResBorrow hv hw =>
      subst hv hw
      simp only [Value.AnchorsHidden]
      exact id

/-- The cyclic snapshot keeps the fold anchors: it only resets the anchor of a value it turns
    into a constructor application. -/
theorem Value.anchorsHidden_cyclicSnapshot (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (v : Value) (h : v.AnchorsHidden) : (v.cyclicSnapshot bases hidden A).AnchorsHidden := by
  suffices key : ∀ N, ∀ v : Value, sizeOf v < N → v.AnchorsHidden → ∀ (hidden : Bool)
      (A : BC.LftSet), (v.cyclicSnapshot bases hidden A).AnchorsHidden from
    key _ v (Nat.lt_succ_self _) h hidden A
  intro N
  induction N with
  | zero => intro v hv; omega
  | succ N ih =>
  intro v hv h hidden A
  cases v with
  | lit | fnPtr | mutLoan | deadMutBorrow | deadShrBorrow | cyclicMutLoan | shrBorrow
  | resBorrow | cyclicResBorrow | bot =>
      simp only [Value.cyclicSnapshot, Value.AnchorsHidden]
  | ifThenElse s b c τ_i_0 τ =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | var x c =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | box c =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c c =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | virtualMutLoan α₀ α c τ_f τs =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | fakeMutLoan α c =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | shrLoan vis ℓ α c =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih c (by simp at hv; omega) h _ _
  | activatedResLoan α p c β f u =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih u (by simp at hv; omega) h _ _
  | activatedResBorrow α p β f u =>
      simpa only [Value.cyclicSnapshot, Value.AnchorsHidden] using
        ih u (by simp at hv; omega) h _ _
  | tuple cs =>
      simp only [Value.AnchorsHidden] at h
      simp only [Value.cyclicSnapshot, Value.AnchorsHidden]
      apply Values.anchorsHidden_of_get (Values.cyclicSnapshot_length bases hidden A cs).symm
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      rw [Values.cyclicSnapshot_get bases hidden A cs i hi]
      exact ih cs[i] (by simp at hv; omega)
        ((Values.anchorsHidden_iff.mp h) _ (List.getElem_mem hi)) _ _
  | adt T n cons αs τs cs ηs ζ φ =>
      simp only [Value.AnchorsHidden] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Value.cyclicSnapshot, Value.AnchorsHidden, ite_self]
      refine ⟨trivial, ?_⟩
      apply Values.anchorsHidden_of_get (SnapTable.realizeFields_length ..).symm
      intro i hi
      have hi' : i < (Values.cyclicSnapshot bases hidden A cs).length := by
        simpa only [SnapTable.realizeFields_length] using hi
      have hi'' : i < cs.length := by
        simpa only [Values.cyclicSnapshot_length] using hi'
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi'')
      rw [SnapTable.realizeFields_getElem]
      apply (SnapTable.realizeAt_realized ..).anchorsHidden
      rw [Values.cyclicSnapshot_get bases hidden A cs i hi'']
      exact ih cs[i] (by simp at hv; omega)
        ((Values.anchorsHidden_iff.mp h) _ (List.getElem_mem hi'')) _ _

/-- The hidden-lifetime conjuncts of `CheckBinding` for the cyclic snapshot of a binding: the
    snapshot keeps the fold anchors, and its BC view is that of the binding. -/
theorem Value.cyclicSnapshot_hiddenChecks
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder}
    {v : Value} (bases : SnapTable)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hget : Ω.bindings[i]? = some (b, v)) :
    (v.cyclicSnapshot bases false ∅).AnchorsHidden ∧
      (∀ x, b = .named x →
        Ω.hidden.toFinset ∩ (v.cyclicSnapshot bases false ∅).toBC.lifetimes = ∅) := by
  have hwf : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hclosed : Ω.ClosedCycles := by
    have hc : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at hc
  have hmem := List.mem_of_getElem? hget
  have hlook : Ω.lookup i = some v := by simp [Env.lookup, hget]
  refine ⟨v.anchorsHidden_cyclicSnapshot bases false ∅ (hwf.2.2.2 b v hmem), ?_⟩
  intro x hx
  subst hx
  rw [v.cyclicSnapshot_toBC bases ∅ (hclosed.cyclesHidden hlook)]
  exact hwf.2.2.1 x v hmem

/-- Local source bounds and same-binding partners produce a checked pass
    together with its complete invariant, using ordinary base lowering. -/
theorem Env.SimInvariant.cyclicSnapshot_checked_of_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hb : v.SnapshotBounds D Δ (Γ.extend Ω.hidden []) ∅ bases)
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
  have hob := (v.cyclicSnapshot_ordinaryBases false hΩ.declsWf hv hb).1
  obtain ⟨hanc, hnamed⟩ :=
    Value.cyclicSnapshot_hiddenChecks bases hinv hget
  have hanon : b = .anon →
      Forgettable D Δ (Γ.extend Ω.hidden []) ∅ false (v.cyclicSnapshot bases false ∅) :=
    fun hba => hr.forgettable_lower hΩ.declsWf hob hv hw hsv
      (hinv.core.anonDroppable hmem hba)
  have hcheck : CheckBinding D Δ Γ Ω i (v.cyclicSnapshot bases false ∅) := by
    refine ⟨b, v, hget, hw, hsv,
      hr.mutBorrowLinked_source (hΩ.mutBorrowLinkedH_of_envRead hroot),
      hr.sharedBorrowLinked_source (hΩ.sharedBorrowLinkedH_of_envRead hroot), hanon, ?_,
      Value.hidden_cyclicSnapshot_selfref bases ∅ v, hanc, hnamed⟩
    intro _ hsrc
    have hclosed : Ω.ClosedCycles := by
      have hc : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
      rwa [Env.consAnonList_nil] at hc
    rw [v.cyclicSnapshot_toBC bases ∅ (hclosed.cyclesHidden hlook),
      v.cyclicSnapshot_initLfts bases ∅]
    exact hsrc
  have hpairs := hΩ.toWellFormed.cyclicPairs_of_closed hinv.closedCycles hlook
  have hpairs' := v.cyclicSnapshot_pairs false hΩ.declsWf hv hb hp hpairs
  have hwrite : EnvWrite Ω ⟨i, []⟩ (v.cyclicSnapshot bases false ∅)
      (Ω.update i (v.cyclicSnapshot bases false ∅)) := .base hlook (.base rfl rfl) rfl
  have hinit : (v.cyclicSnapshot bases false ∅).initLfts ⊆ v.initLfts := fun a ha => by
    rwa [Value.cyclicSnapshot_initLfts] at ha
  refine ⟨.cyclic hlook hr hcheck hpairs' hob hinit hwrite, ?_⟩
  exact DirectRefine.cyclic_preserves_of_currentForget hinv hlook hr hcheck hpairs' hob hinit
    hwrite

/-- Local source bounds and same-binding partners suffice for a checked pass.
    This form permits a fixed source table while other bindings are prepared. -/
theorem Env.SimInvariant.cyclicSnapshot_step_of_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hb : v.SnapshotBounds D Δ (Γ.extend Ω.hidden []) ∅ bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p_0 τ_p τ_c_0 τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧ bases ℓ = c.toBC)
    (hlook : Ω.lookup i = some v) :
    DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) :=
  (hinv.cyclicSnapshot_checked_of_bounds hb hp hlook).1

/-- A source-snapshot pass is a real checked cyclic refinement. All binding
    and retained contracts are derived, with checks against this exact source. -/
theorem Env.SimInvariant.cyclicSnapshot_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (htable : Ω.SnapshotTable D Δ (Γ.extend Ω.hidden []) bases)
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
