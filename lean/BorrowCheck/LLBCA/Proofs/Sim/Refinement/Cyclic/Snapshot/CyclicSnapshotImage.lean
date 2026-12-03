module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotChecks
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.BindingImages

@[expose] public section

namespace BorrowCheck.LLBCA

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
  | variants T n τs cs V =>
      have hm : (Values.cyclicSnapshot bases false A cs).map Value.toBC = cs.map Value.toBC := by
        apply Values.snapshot_images
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_toBC bases _
          (hh.subread
            (Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)) (by simp))
      simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte, Value.toBC, hm]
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
              simp only [Value.cyclicSnapshot, Bool.or_false, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte, Value.toBC]
      | true =>
          simp only [Value.cyclicSnapshot, Bool.or_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Value.toBC,
            SnapTable.realizeFields_of_not _ _ (Or.inl rfl), hm]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- A fully checked hidden preparation exists for every source binding, with
    the original BC environment and the complete counted invariant preserved. -/
theorem Env.SimInvariant.hiddenCyclicSnapshot
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) :
    ∃ bases : SnapTable,
      Ω.SnapshotTable D Δ Γ bases ∧
      DirectRefine D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) ∧
      Env.SimInvariant D Δ Γ [] (Ω.update i (v.cyclicSnapshot bases false ∅)) ∧
      Env.BindingImages Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) ∧
      (Ω.update i (v.cyclicSnapshot bases false ∅)).toBC = Ω.toBC := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨bases, htable⟩ := hΩ.toWellFormed.snapshot_table hΩ.allLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  obtain ⟨hstep, hinv'⟩ := hinv.cyclicSnapshot_checked_of_bounds
    (hΩ.snapshot_bounds htable hlook) (hclosed.snapshot_partners htable hlook) hlook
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
  exact ⟨bases, htable, hstep, hinv', himage,
    himage.toBC_eq (Env.curFrame_bindings_length_update _ _ _)⟩

end BorrowCheck.LLBCA

end
