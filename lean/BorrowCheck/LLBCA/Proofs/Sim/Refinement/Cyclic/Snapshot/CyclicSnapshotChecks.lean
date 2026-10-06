module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotLocal
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotSource
public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement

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
  intro Q ℓ α₀ τ₀ α τ hr
  obtain ⟨old, hold, hrel⟩ := h.read_back hr
  obtain ⟨oldCurrent, rfl, hs⟩ := hrel.invert_back
  exact hq hold

/-- Lifetime validity of the table entries a snapshot of `v` materializes: the
    cyclic-loan bases and rollback views, and the reserved-borrow views. -/
structure Value.SnapshotLives (Γ : BC.LftCtx) (bases : SnapTable) (v : Value) : Prop where
  cml : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    (bases ℓ).AllValidLifetimes Γ ∧ (bases.lview ℓ).AllValidLifetimes Γ
  rb : ∀ {P : PathElems} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Value}
    {ts : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f : BC.Value},
    Read v P (.resBorrow res ℓ α₀ α p ts β₀ β f) → (bases.bview ℓ).AllValidLifetimes Γ
  crb : ∀ {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f p : BC.Value} {ts : List BC.Value},
    Read v P (.cyclicResBorrow ℓ Α_c β₀ β f p ts) → (bases.bview ℓ).AllValidLifetimes Γ

theorem Value.SnapshotLives.subread
    {Γ : BC.LftCtx} {bases : SnapTable} {v c : Value} {P : PathElems}
    (h : v.SnapshotLives Γ bases) (hr : Read v P c) :
    c.SnapshotLives Γ bases where
  cml _ _ _ _ _ _ _ hc := h.cml _ _ _ _ _ _ _ (hr.append hc)
  rb hc := h.rb (hr.append hc)
  crb hc := h.crb (hr.append hc)

private theorem replicate_allValid {Γ : BC.LftCtx} {σ : BC.Value} {n : Nat}
    (h : σ.AllValidLifetimes Γ) : ∀ τ ∈ List.replicate n σ, τ.AllValidLifetimes Γ := by
  intro τ hτ
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hτ
  exact h

private theorem Values.snapshot_allValid
    {Γ : BC.LftCtx} {bases : SnapTable} {hidden : Bool}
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

private theorem Values.snapshotImage_allValid
    {Γ : BC.LftCtx} {bases : SnapTable} (vs : List Value)
    (h : ∀ i (hi : i < vs.length), (vs[i].cyclicSnapshot bases true).toBC.AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ ((Values.cyclicSnapshot bases true vs).map Value.toBC) := by
  induction vs with
  | nil => simp only [Values.cyclicSnapshot, List.map_nil, BC.Values.AllValidLifetimes]
  | cons v vs ih =>
      rw [Values.cyclicSnapshot, List.map_cons]
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

/-- Hidden snapshots expose every visited ADT, so their BC images are live
    without an additional weak-WF assumption on malformed folded heads. -/
theorem Value.cyclicSnapshot_image_allValid
    {Γ : BC.LftCtx} {bases : SnapTable}
    (v : Value) (hal : v.AllValidLifetimes Γ) (hb : v.SnapshotLives Γ bases) :
    (v.cyclicSnapshot bases true).toBC.AllValidLifetimes Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | lit q l =>
      cases q with
      | none => simp only [Value.toBC, BC.Value.AllValidLifetimes]
      | some tag =>
          obtain ⟨s, vis⟩ := tag
          cases vis with
          | false => simp only [Value.toBC, BC.Value.AllValidLifetimes]
          | true => simp only [Value.toBC, BC.Value.AllValidLifetimes]
  | ifThenElse s b child τ =>
      have hc := child.cyclicSnapshot_image_allValid hal.1
        (hb.subread (.ifThenElse rfl rfl (.base rfl rfl)))
      cases b with
      | false =>
          simp only [Value.toBC]
          exact ⟨hal.2, hc⟩
      | true =>
          simp only [Value.toBC]
          exact ⟨hc, hal.2⟩
  | var name child => simp only [Value.toBC, BC.Value.AllValidLifetimes]
  | box child =>
      simp only [Value.toBC, BC.Value.AllValidLifetimes]
      exact child.cyclicSnapshot_image_allValid hal
        (hb.subread (.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α p child =>
      simp only [Value.toBC]
      exact ⟨hal.2.1, hal.2.2.1, child.cyclicSnapshot_image_allValid hal.2.2.2
        (hb.subread (.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  | fakeMutLoan α child =>
      simp only [Value.toBC]
      exact ⟨hal.1, child.cyclicSnapshot_image_allValid hal.2
        (hb.subread (.fakeMutLoan rfl rfl (.base rfl rfl)))⟩
  | shrLoan vis ℓ α child =>
      have hc := child.cyclicSnapshot_image_allValid hal.2
        (hb.subread (.shrLoan rfl rfl (.base rfl rfl)))
      cases vis with
      | false => simpa only [Value.toBC] using hc
      | true => simp only [Value.toBC]; exact ⟨hal.1, hc⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.toBC]
      exact ⟨hal.2.2.1, hal.2.1⟩
  | mutLoan vis ℓ α₀ α f ts =>
      have hf := BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true => simp only [Value.toBC]; exact ⟨hal.2.1, hf⟩
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      have hb' := hb.cml [] vis ℓ Α_c α f ts (.base rfl rfl)
      have hf : (latestFuture (bases ℓ)
          (List.replicate ts.length (bases.lview ℓ))).AllValidLifetimes Γ :=
        BC.Value.AllValidLifetimes.latestFuture hb'.1 (replicate_allValid hb'.2)
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true => simp only [Value.toBC]; exact ⟨hal.1, hf⟩
  | cyclicMutBorrow ℓ Α_c α p c child =>
      simp only [Value.toBC]
      exact ⟨hal.1, hal.2.2.1, hal.2.2.2.1⟩
  | virtualMutLoan α₀ α child f ts =>
      simp only [Value.toBC]
      exact ⟨hal.2.1, BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2⟩
  | resLoan res ℓ α₀ α p child vis β₀ β f ts =>
      obtain ⟨ha₀, ha, hb₀, hβ, hc, hp, hf, hs⟩ := hal
      have hfuture := BC.Value.AllValidLifetimes.latestFuture hf hs
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hfuture
          | true => simp only [Value.toBC]; exact ⟨hβ, hfuture⟩
      | true =>
          simp only [Value.toBC]
          exact ⟨ha, hβ, hp, child.cyclicSnapshot_image_allValid hc
            (hb.subread (.resLoan rfl rfl (.base rfl rfl))), hfuture⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f =>
      obtain ⟨ha₀, ha, hb₀, hβ, hp, hf, hs⟩ := hal
      have hl := BC.Value.AllValidLifetimes.latestFuture hp
        (replicate_allValid (n := ts.length) (hb.rb (.base rfl rfl)))
      cases res_b with
      | false =>
          simp only [Value.toBC, ↓reduceIte]
          exact ⟨hβ, hf, hl⟩
      | true =>
          simp only [Value.toBC, ↓reduceIte]
          exact ⟨ha, hβ, hl, hf⟩
  | activatedResLoan α p c β f child =>
      have hc := child.cyclicSnapshot_image_allValid hal.2.2.1
        (hb.subread (.activatedResLoan rfl rfl (.base rfl rfl)))
      simp only [Value.toBC]
      refine ⟨hal.1, hal.2.1, hal.2.2.2.1, hal.2.2.2.2.1, ?_⟩
      cases β with
      | none => exact hc
      | some β => exact hal.2.2.2.2.2
  | activatedResBorrow α p β f child =>
      have hchildLive := child.cyclicSnapshot_image_allValid hal.2.2.1
        (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
      simp only [Value.toBC]
      refine ⟨hal.1, hal.2.1, ?_, hal.2.2.2.2⟩
      cases β with
      | none => exact hal.2.2.2.1
      | some β =>
          simp only [Bool.true_and, Option.isSome_some, ↓reduceIte]
          cases he : (child.cyclicSnapshot bases true).toBC.borrowCurrent with
          | none => simpa only [he, Option.getD_none] using hal.2.2.2.1
          | some current =>
              simpa only [he, Option.getD_some] using BC.Value.borrowCurrent_allValid hchildLive he
  | cyclicResLoan vis ℓ Α_c β₀ β f ts child =>
      have hf := BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true => simp only [Value.toBC]; exact ⟨hal.2.1, hf⟩
  | cyclicResBorrow ℓ Α_c β₀ β f p ts =>
      simp only [Value.toBC, ↓reduceIte]
      exact ⟨hal.2.1, hal.2.2.2.1, BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1
        (replicate_allValid (n := ts.length) (hb.crb (.base rfl rfl)))⟩
  | deadMutBorrow α p c child =>
      cases child with
      | none => simp only [Value.cyclicSnapshotOpt, Value.toBC]; exact ⟨hal.1, hal.2.1, hal.2.2⟩
      | some child => simp only [Value.cyclicSnapshotOpt, Value.toBC]; exact ⟨hal.1, hal.2.1, hal.2.2.1⟩
  | deadShrBorrow α τ child =>
      cases child with
      | none => simp only [Value.cyclicSnapshotOpt, Value.toBC]; exact ⟨hal.1, hal.2⟩
      | some child => simp only [Value.cyclicSnapshotOpt, Value.toBC]; exact ⟨hal.1, hal.2.1⟩
  | bot child τ => simp only [Value.toBC, BC.Value.AllValidLifetimes]
  | tuple vs =>
      simp only [Value.toBC, BC.Value.AllValidLifetimes]
      apply Values.snapshotImage_allValid
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact vs[i].cyclicSnapshot_image_allValid (Values.AllValidLifetimes.get hal i hi)
        (hb.subread (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | adt T n cons αs τs vs =>
      have hfields : Values.AllValidLifetimes Γ vs := by
        cases αs with
        | none => exact hal
        | some αs => exact hal.2.2
      simp only [Bool.or_true, Value.toBC, BC.Value.AllValidLifetimes]
      apply Values.snapshotImage_allValid
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact vs[i].cyclicSnapshot_image_allValid (Values.AllValidLifetimes.get hfields i hi)
        (hb.subread (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

theorem Value.cyclicSnapshot_allValid
    {Γ : BC.LftCtx} {bases : SnapTable}
    (v : Value) (hidden : Bool)
    (hal : v.AllValidLifetimes Γ) (hb : v.SnapshotLives Γ bases) :
    (v.cyclicSnapshot bases hidden).AllValidLifetimes Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | ifThenElse s b child τ =>
      exact ⟨child.cyclicSnapshot_allValid hidden hal.1
        (hb.subread (.ifThenElse rfl rfl (.base rfl rfl))), hal.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
        c.cyclicSnapshot_allValid hidden hal.2.2.2.2.1
          (hb.subread (Read.resLoan rfl rfl (.base rfl rfl))), hal.2.2.2.2.2⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f =>
      cases hidden with
      | false => exact hal
      | true =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
            hal.2.2.2.2.1, hal.2.2.2.2.2.1, replicate_allValid (hb.rb (.base rfl rfl))⟩
  | cyclicResBorrow ℓ Α_c b₀ β f p ts =>
      cases hidden with
      | false => exact hal
      | true =>
          exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1,
            replicate_allValid (hb.crb (.base rfl rfl))⟩
  | activatedResLoan α p c β f l =>
      have hbc := hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))
      refine ⟨hal.1, hal.2.1, l.cyclicSnapshot_allValid hidden hal.2.2.1 hbc,
        hal.2.2.2.1, hal.2.2.2.2.1, ?_⟩
      cases hidden with
      | false => exact hal.2.2.2.2.2
      | true =>
          cases β with
          | none => exact l.cyclicSnapshot_image_allValid hal.2.2.1 hbc
          | some β => exact hal.2.2.2.2.2
  | activatedResBorrow α p β f b =>
      refine ⟨hal.1, hal.2.1, b.cyclicSnapshot_allValid hidden hal.2.2.1
        (hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))), ?_, hal.2.2.2.2⟩
      cases hidden with
      | false => exact hal.2.2.2.1
      | true =>
          cases β with
          | none => exact hal.2.2.2.1
          | some β =>
              simp only [Bool.true_and, Option.isSome_some, ↓reduceIte]
              have hchildLive := b.cyclicSnapshot_image_allValid hal.2.2.1
                (hb.subread (.activatedResBorrow rfl rfl (.base rfl rfl)))
              cases he : (b.cyclicSnapshot bases true).toBC.borrowCurrent with
              | none => simpa only [he, Option.getD_none] using hal.2.2.2.1
              | some current =>
                  simpa only [he, Option.getD_some] using BC.Value.borrowCurrent_allValid hchildLive he
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, c.cyclicSnapshot_allValid true hal.2.2.2.1
        (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl))), hal.2.2.2.2⟩
  | lit q l | mutLoan vis ℓ α₀ α τ_f τs => exact hal
  | var name c =>
      exact c.cyclicSnapshot_allValid hidden hal
        (hb.subread (Read.var rfl rfl (.base rfl rfl)))
  | box c =>
      exact c.cyclicSnapshot_allValid hidden hal
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α τ c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, c.cyclicSnapshot_allValid hidden hal.2.2.2
        (hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  | cyclicMutBorrow ℓ Α_c α τ_p τ_c c =>
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
        c.cyclicSnapshot_allValid true hal.2.2.2.2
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
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hal
      | true => exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      have hbase := hb.cml [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      exact ⟨hal.1, hal.2.1, hbase.1, replicate_allValid hbase.2⟩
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

/-- Same-binding partners and the source bounds make the pass preserve lifetime
    validity in ANY source lifetime set, including the frozen-only context of
    outer frames: the rollback views are erasures, which keep validity. -/
theorem Value.snapshot_lives_of_partners
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet}
    {bases : SnapTable} {v : Value}
    (hw : v.WeakWellFormed D Δ)
    (hal : v.AllValidLifetimes Γ')
    (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) ∧ bases ℓ = c.toBC) :
    v.SnapshotLives Γ' bases where
  cml P vis ℓ Α_c α τ_f τs hr := by
    obtain ⟨Q, β, τ_p, τ_c, c, hc, heq⟩ := hp _ _ _ _ _ _ _ hr
    have hbase : (bases ℓ).AllValidLifetimes Γ' := by
      rw [heq]
      exact toBC_allLive (hw.read hc).2.2.1 (hal.read hc).2.2.2.2 rfl
    exact ⟨hbase, (hb.cmlView hr).1.allValidLifetimes Γ' hbase⟩
  rb hr := (hb.rb hr).1.allValidLifetimes Γ' (hal.read hr).2.2.2.2.1
  crb hr := (hb.crb hr).1.allValidLifetimes Γ' (hal.read hr).2.2.2.2.1

/-- Only a reserved borrow erases to a reserved borrow. -/
private theorem Value.eq_resBorrow_of_eraseHidden {v : Value} {res : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {p : BC.Value} {ts : List BC.Value} {β₀ : Lifetime}
    {β : Option Lifetime} {f : BC.Value}
    (h : v.eraseHiddenLoanLifetimes = .resBorrow res ℓ α₀ α p ts β₀ β f) :
    v = .resBorrow res ℓ α₀ α p ts β₀ β f := by
  match v, h with
  | .resBorrow .., h => exact h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h
  | .fakeMutLoan .., h | .shrLoan .., h | .shrBorrow .., h | .cyclicResBorrow .., h
  | .activatedResBorrow .., h | .resLoan .., h | .activatedResLoan .., h
  | .cyclicResLoan .., h | .box .., h | .ifThenElse .., h | .adt .., h
  | .deadMutBorrow _ _ _ none, h | .deadMutBorrow _ _ _ (some _), h
  | .deadShrBorrow _ _ none, h | .deadShrBorrow _ _ (some _), h | .bot none _, h
  | .bot (some _) _, h =>
      simp only [Value.eraseHiddenLoanLifetimes, reduceCtorEq] at h

mutual
/-- The snapshot pass commutes with erasing hidden-loan lifetimes. -/
private theorem Value.cyclicSnapshot_eraseHidden (bases : SnapTable)
    (v : Value) (hidden : Bool) :
    (v.cyclicSnapshot bases hidden).eraseHiddenLoanLifetimes =
      v.eraseHiddenLoanLifetimes.cyclicSnapshot bases hidden := by
  match v with
  | .tuple vs =>
      simp only [Value.cyclicSnapshot, Value.eraseHiddenLoanLifetimes,
        Values.cyclicSnapshot_eraseHidden bases vs hidden]
  | .adt T n cons αs τs vs =>
      simp only [Value.cyclicSnapshot, Value.eraseHiddenLoanLifetimes,
        Values.cyclicSnapshot_eraseHidden bases vs hidden]
  | .ifThenElse _ _ c _ | .var _ c | .box c | .mutBorrow _ _ _ _ c
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c
  | .resLoan _ _ _ _ _ c _ _ _ _ _ =>
      simp only [Value.cyclicSnapshot, Value.eraseHiddenLoanLifetimes,
        Value.cyclicSnapshot_eraseHidden bases c hidden]
  | .cyclicMutBorrow _ _ _ _ _ c | .cyclicResLoan _ _ _ _ _ _ _ c =>
      simp only [Value.cyclicSnapshot, Value.eraseHiddenLoanLifetimes,
        Value.cyclicSnapshot_eraseHidden bases c true]
  | .activatedResLoan _ _ _ _ _ c | .activatedResBorrow _ _ _ _ c =>
      simp only [Value.cyclicSnapshot, Value.eraseHiddenLoanLifetimes,
        ← Value.cyclicSnapshot_eraseHidden bases c hidden, Value.toBC_eraseHidden]
  | .deadMutBorrow _ _ _ none | .deadShrBorrow _ _ none | .bot none _ =>
      simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt,
        Value.eraseHiddenLoanLifetimes]
  | .deadMutBorrow _ _ _ (some c) | .deadShrBorrow _ _ (some c) | .bot (some c) _ =>
      simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt,
        Value.eraseHiddenLoanLifetimes, Value.cyclicSnapshot_eraseHidden bases c hidden]
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. =>
      simp only [Value.cyclicSnapshot, Value.eraseHiddenLoanLifetimes]
termination_by sizeOf v

private theorem Values.cyclicSnapshot_eraseHidden (bases : SnapTable)
    (vs : List Value) (hidden : Bool) :
    Values.eraseHiddenLoanLifetimes (Values.cyclicSnapshot bases hidden vs) =
      Values.cyclicSnapshot bases hidden (Values.eraseHiddenLoanLifetimes vs) := by
  match vs with
  | [] => simp only [Values.cyclicSnapshot, Values.eraseHiddenLoanLifetimes]
  | v :: vs =>
      simp only [Values.cyclicSnapshot, Values.eraseHiddenLoanLifetimes,
        Value.cyclicSnapshot_eraseHidden bases v hidden,
        Values.cyclicSnapshot_eraseHidden bases vs hidden]
termination_by sizeOf vs
end

mutual
/-- The snapshot pass commutes with erasing stored cyclic sets. -/
private theorem Value.cyclicSnapshot_eraseCyclicSets (bases : SnapTable)
    (v : Value) (hidden : Bool) :
    (v.cyclicSnapshot bases hidden).eraseCyclicSets =
      v.eraseCyclicSets.cyclicSnapshot bases hidden := by
  match v with
  | .tuple vs =>
      simp only [Value.cyclicSnapshot, Value.eraseCyclicSets,
        Values.cyclicSnapshot_eraseCyclicSets bases vs hidden]
  | .adt T n cons αs τs vs =>
      simp only [Value.cyclicSnapshot, Value.eraseCyclicSets,
        Values.cyclicSnapshot_eraseCyclicSets bases vs hidden]
  | .ifThenElse _ _ c _ | .var _ c | .box c | .mutBorrow _ _ _ _ c
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c
  | .resLoan _ _ _ _ _ c _ _ _ _ _ =>
      simp only [Value.cyclicSnapshot, Value.eraseCyclicSets,
        Value.cyclicSnapshot_eraseCyclicSets bases c hidden]
  | .cyclicMutBorrow _ _ _ _ _ c | .cyclicResLoan _ _ _ _ _ _ _ c =>
      simp only [Value.cyclicSnapshot, Value.eraseCyclicSets,
        Value.cyclicSnapshot_eraseCyclicSets bases c true]
  | .activatedResLoan _ _ _ _ _ c | .activatedResBorrow _ _ _ _ c =>
      simp only [Value.cyclicSnapshot, Value.eraseCyclicSets,
        ← Value.cyclicSnapshot_eraseCyclicSets bases c hidden, Value.toBC_eraseCyclicSets]
  | .deadMutBorrow _ _ _ none | .deadShrBorrow _ _ none | .bot none _ =>
      simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt,
        Value.eraseCyclicSets]
  | .deadMutBorrow _ _ _ (some c) | .deadShrBorrow _ _ (some c) | .bot (some c) _ =>
      simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt,
        Value.eraseCyclicSets, Value.cyclicSnapshot_eraseCyclicSets bases c hidden]
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. =>
      simp only [Value.cyclicSnapshot, Value.eraseCyclicSets]
termination_by sizeOf v

private theorem Values.cyclicSnapshot_eraseCyclicSets (bases : SnapTable)
    (vs : List Value) (hidden : Bool) :
    Values.eraseCyclicSets (Values.cyclicSnapshot bases hidden vs) =
      Values.cyclicSnapshot bases hidden (Values.eraseCyclicSets vs) := by
  match vs with
  | [] => simp only [Values.cyclicSnapshot, Values.eraseCyclicSets]
  | v :: vs =>
      simp only [Values.cyclicSnapshot, Values.eraseCyclicSets,
        Value.cyclicSnapshot_eraseCyclicSets bases v hidden,
        Values.cyclicSnapshot_eraseCyclicSets bases vs hidden]
termination_by sizeOf vs
end

/-- Only a reserved borrow erases to a reserved borrow. -/
private theorem Value.eq_resBorrow_of_eraseCyclicSets {v : Value} {res : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {p : BC.Value} {ts : List BC.Value} {β₀ : Lifetime}
    {β : Option Lifetime} {f : BC.Value}
    (h : v.eraseCyclicSets = .resBorrow res ℓ α₀ α p ts β₀ β f) :
    v = .resBorrow res ℓ α₀ α p ts β₀ β f := by
  match v, h with
  | .resBorrow .., h => exact h
  | .cyclicMutLoan .., h | .cyclicResBorrow .., h =>
      simp only [Value.eraseCyclicSets, reduceCtorEq] at h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .activatedResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ none, h
  | .deadMutBorrow _ _ _ (some _), h | .deadShrBorrow _ _ none, h
  | .deadShrBorrow _ _ (some _), h | .bot none _, h | .bot (some _) _, h =>
      simp only [Value.eraseCyclicSets, reduceCtorEq] at h

/-- Snapshot liveness ignores the stored cyclic sets. -/
private theorem Value.SnapshotLives.eraseCyclicSets {Γ : BC.LftCtx} {bases : SnapTable}
    {v : Value} (h : v.SnapshotLives Γ bases) : v.eraseCyclicSets.SnapshotLives Γ bases where
  cml _ _ _ _ _ _ _ hr := by
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseCyclicSets hr
    obtain ⟨Α', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets hreq.symm
    exact h.cml _ _ _ _ _ _ _ hr'
  rb hr := by
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseCyclicSets hr
    have hrv := Value.eq_resBorrow_of_eraseCyclicSets hreq.symm
    subst hrv
    exact h.rb hr'
  crb hr := by
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseCyclicSets hr
    obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets hreq.symm
    exact h.crb hr'

/-- Erased form of `Value.snapshot_lives_of_partners` and
    `Value.cyclicSnapshot_allValid`: validity of the erased view
    (`eraseHiddenLoanLifetimes`) survives the snapshot pass, which commutes with
    the erasure. -/
theorem Value.cyclicSnapshot_erasedValid
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx} {Α : BC.LftSet} {bases : SnapTable}
    {v : Value} (hidden : Bool)
    (hw : v.WeakWellFormed D Δ) (hf : v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
    (hbd : v.SnapshotBounds D Δ Γ Α bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) ∧ bases ℓ = c.toBC) :
    (v.cyclicSnapshot bases hidden).eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ := by
  have hb : v.eraseHiddenLoanLifetimes.SnapshotLives Ξ bases :=
    { cml := fun P vis ℓ Α_c α τ_f τs hr => by
        obtain ⟨r, hr', hreq⟩ := Read.of_eraseHidden hr
        have hrv := Value.eq_cyclicMutLoan_of_eraseHidden hreq.symm
        subst hrv
        obtain ⟨Q, β, τ_p, τ_c, c, hc, heq⟩ := hp _ _ _ _ _ _ _ hr'
        have hbase : (bases ℓ).AllValidLifetimes Ξ := by
          rw [heq, ← Value.toBC_eraseHidden c,
            ← Value.toBC_eraseCyclicSets c.eraseHiddenLoanLifetimes]
          have hcE := (Read.eraseHidden hc).eraseCyclicSets
          exact toBC_allLive (hw.read hc).2.2.1.eraseHidden.eraseCyclicSets
            (Value.AllValidLifetimes.read hf hcE).2.2.2.2 rfl
        exact ⟨hbase, (hbd.cmlView hr').1.allValidLifetimes Ξ hbase⟩
      rb := fun hr => by
        obtain ⟨r, hr', hreq⟩ := Read.of_eraseHidden hr
        have hrv := Value.eq_resBorrow_of_eraseHidden hreq.symm
        subst hrv
        exact (hbd.rb hr').1.allValidLifetimes Ξ
          (Value.AllValidLifetimes.read hf hr.eraseCyclicSets).2.2.2.2.1
      crb := fun hr => by
        obtain ⟨r, hr', hreq⟩ := Read.of_eraseHidden hr
        have hrv := Value.eq_cyclicResBorrow_of_eraseHidden hreq.symm
        subst hrv
        exact (hbd.crb hr').1.allValidLifetimes Ξ
          (Value.AllValidLifetimes.read hf hr.eraseCyclicSets).2.2.2.2.1 }
  rw [Value.cyclicSnapshot_eraseHidden, Value.cyclicSnapshot_eraseCyclicSets]
  exact v.eraseHiddenLoanLifetimes.eraseCyclicSets.cyclicSnapshot_allValid hidden hf
    hb.eraseCyclicSets

/-- Outer-frame form of `Value.cyclicSnapshot_erasedValid`: hidden shared loans
    are exempt from the frozen check (`Value.FrozenLifetimes`). -/
theorem Value.cyclicSnapshot_frozenLifetimes
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet} {bases : SnapTable}
    {v : Value} (hidden : Bool)
    (hw : v.WeakWellFormed D Δ) (hf : Value.FrozenLifetimes Γ v)
    (hbd : v.SnapshotBounds D Δ Γ' Α bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) ∧ bases ℓ = c.toBC) :
    Value.FrozenLifetimes Γ (v.cyclicSnapshot bases hidden) :=
  Value.cyclicSnapshot_erasedValid hidden hw hf hbd hp

/-- Local source bounds and same-binding partners produce a checked pass
    together with its complete invariant, using ordinary base lowering. -/
theorem Env.SimInvariant.cyclicSnapshot_checked_of_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hidden : Bool)
    (hb : v.SnapshotBounds D Δ Γ ∅ bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) ∧ bases ℓ = c.toBC)
    (hlook : Ω.lookup i = some v) :
    DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases hidden)) ∧
      Env.SimInvariant D Δ Γ [] (Ω.update i (v.cyclicSnapshot bases hidden)) := by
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
      v.cyclicSnapshot_allValid hidden hal
        (Value.snapshot_lives_of_partners (hv.weak hΩ.declsWf) hal hb hp),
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
      exact Value.cyclicSnapshot_frozenLifetimes hidden (hv.weak hΩ.declsWf) hf hb hp
  have hpairs := hΩ.toWellFormed.cyclicPairs_of_closed hinv.closedCycles hlook
  have hpairs' := v.cyclicSnapshot_pairs hidden hΩ.declsWf hv hb hp hpairs hw
  have hwrite : EnvWrite Ω ⟨i, []⟩ (v.cyclicSnapshot bases hidden)
      (Ω.update i (v.cyclicSnapshot bases hidden)) := .base hlook (.base rfl rfl) rfl
  refine ⟨.cyclic hlook hr hcheck hpairs' hwrite, ?_⟩
  exact DirectRefine.cyclic_preserves_of_currentForget hinv hlook hr hcheck hpairs' hwrite

/-- Local source bounds and same-binding partners suffice for a checked pass.
    This form permits a fixed source table while other bindings are prepared. -/
theorem Env.SimInvariant.cyclicSnapshot_step_of_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hidden : Bool)
    (hb : v.SnapshotBounds D Δ Γ ∅ bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) ∧ bases ℓ = c.toBC)
    (hlook : Ω.lookup i = some v) :
    DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases hidden)) :=
  (hinv.cyclicSnapshot_checked_of_bounds hidden hb hp hlook).1

/-- A source-snapshot pass is a real checked cyclic refinement. All binding
    and retained contracts are derived, with checks against this exact source. -/
theorem Env.SimInvariant.cyclicSnapshot_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {bases : SnapTable}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hidden : Bool)
    (htable : Ω.SnapshotTable D Δ Γ bases)
    (hlook : Ω.lookup i = some v) :
    DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases hidden)) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  exact hinv.cyclicSnapshot_step_of_bounds hidden
    (hΩ.snapshot_bounds htable hlook)
    (hclosed.snapshot_partners htable hlook) hlook

end BorrowCheck.LLBCA

end
