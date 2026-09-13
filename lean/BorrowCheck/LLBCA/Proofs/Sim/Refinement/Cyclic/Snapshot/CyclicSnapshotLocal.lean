module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshot
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

theorem CyclicRepr.hasType_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v w : Value} {τ : BC.Value}
    (hΓ : BC.Ctx.Le Γ Γ') (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow)
    (ht : HasType D Δ Γ' Α v τ) :
    HasType D Δ Γ' Α w τ := by
  obtain ⟨σ, hto, hs⟩ := ht
  rw [← hto.toBC_eq] at hs
  exact ⟨w.toBC, ToBC.total (Value.WellFormed.consIndexed _ hw),
    ((h.toBC_subtype hb hv hw).mono hΓ).trans hs⟩

theorem CyclicRepr.forgettable_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow inside : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow)
    (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w := by
  exact Forgettable.of_toBC hD hw (ToBC.total (Value.WellFormed.consIndexed _ hw))
    (BC.Forgettable.of_subtype hD hw.toBC (h.toBC_subtype hb hv hw) hf.toBC)

mutual
theorem Value.cyclicSnapshot_frozen
    {Γ : BC.LftCtx} (bases : LoanId → BC.Value) (hidden : Bool)
    (v : Value) (hf : v.Frozen Γ) :
    (v.cyclicSnapshot bases hidden).Frozen Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | lit l | mutLoan vis ℓ α₀ α τ_f τs => exact hf
  | var name c | box c => exact c.cyclicSnapshot_frozen bases hidden hf
  | tuple cs => exact Values.cyclicSnapshot_frozen bases hidden cs hf
  | mutBorrow ℓ α₀ α τ c =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, c.cyclicSnapshot_frozen bases hidden hf.2.2.2⟩
  | cyclicMutBorrow ℓ α τ_p τ_c c =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, c.cyclicSnapshot_frozen bases true hf.2.2.2⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      exact ⟨hf.1, hf.2.1, c.cyclicSnapshot_frozen bases hidden hf.2.2.1,
        hf.2.2.2⟩
  | fakeMutLoan α c | shrLoan vis ℓ α c =>
      exact ⟨hf.1, c.cyclicSnapshot_frozen bases hidden hf.2⟩
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hf
      | true => exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.1⟩
  | cyclicMutLoan vis ℓ α τ_f τs => exact hf.elim
  | deadMutBorrow α τ_p τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hf
      | some c =>
          exact ⟨hf.1, hf.2.1, hf.2.2.1, c.cyclicSnapshot_frozen bases hidden hf.2.2.2⟩
  | deadShrBorrow α τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hf
      | some c => exact ⟨hf.1, hf.2.1, c.cyclicSnapshot_frozen bases hidden hf.2.2⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => trivial
      | some c => exact c.cyclicSnapshot_frozen bases hidden hf
  | adt T n cons αs τs cs =>
      exact ⟨hf.1, hf.2.1, Values.cyclicSnapshot_frozen bases hidden cs hf.2.2⟩
termination_by sizeOf v

theorem Values.cyclicSnapshot_frozen
    {Γ : BC.LftCtx} (bases : LoanId → BC.Value) (hidden : Bool)
    (vs : List Value) (hf : Values.Frozen Γ vs) :
    Values.Frozen Γ (Values.cyclicSnapshot bases hidden vs) := by
  cases vs with
  | nil =>
      rw [Values.cyclicSnapshot]
      trivial
  | cons v vs =>
      rw [Values.cyclicSnapshot]
      exact ⟨v.cyclicSnapshot_frozen bases hidden hf.1,
        Values.cyclicSnapshot_frozen bases hidden vs hf.2⟩
termination_by sizeOf vs
end

/-- Frozen named regions keep their structural forget constraints even when
    the constraint's index differs from the region's local typing index. -/
theorem Value.cyclicSnapshot_frozen_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α_f : BC.LftSet} {allow inside : Bool} {v : Value}
    {bases : LoanId → BC.Value} (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hw : (v.cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ bases) (hfr : v.Frozen Γ)
    (hf : Forgettable D Δ Γ Α_f inside v) :
    Forgettable D Δ Γ Α_f inside (v.cyclicSnapshot bases hidden) := by
  cases hf with
  | var heq hx hi =>
      subst v
      exact .var (by rw [Value.cyclicSnapshot]) hx hi
  | lit heq =>
      subst v
      exact .lit (by rw [Value.cyclicSnapshot])
  | @tuple Α_f inside v vs heq hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      refine .tuple rfl ?_
      intro i hi
      have hi₀ : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
      rw [Values.cyclicSnapshot_get _ _ _ i hi₀]
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      exact Value.cyclicSnapshot_frozen_forgettable hidden hD (Values.WellFormed.get hv i hi₀)
        (by simpa only [Values.cyclicSnapshot_get bases hidden vs i hi₀] using
          Values.WellFormed.get hw i hi)
        (hb.subread
          (Read.fieldTuple rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl)))
        (Values.Frozen.get hfr i hi₀) (hf i hi₀)
  | @mutBorrow Α_f inside v c ℓ β₀ β τ_p τ_c heq hto hs hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hbc := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hrel := c.cyclicSnapshot_repr hidden hD hv.2.2.1 hbc
      have hdec := hrel.toBC_subtype
        (c.cyclicSnapshot_ordinaryBases hidden hbc) hv.2.2.1 hw.2.2.1
      rw [← hto.toBC_eq] at hs
      exact .mutBorrow rfl (ToBC.total (Value.WellFormed.consIndexed _ hw.2.2.1))
        ((hdec.mono (BC.Ctx.Le.kill_self Γ β)).trans hs)
        (Value.cyclicSnapshot_frozen_forgettable hidden hD
          hv.2.2.1 hw.2.2.1 hbc hfr.2.2.2 hf)
  | deadMutBorrow heq hf =>
      subst v
      exact .deadMutBorrow (by rw [Value.cyclicSnapshot]) hf
  | mutLoan heq hf =>
      subst v
      exact .mutLoan (by rw [Value.cyclicSnapshot]) hf
  | cyclicMutLoan heq hf =>
      subst v
      exact hfr.elim
  | cyclicMutBorrow heq hs hf =>
      subst v
      exact .cyclicMutBorrow (by rw [Value.cyclicSnapshot]) hs hf
  | virtualMutLoan heq hloan hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .virtualMutLoan rfl hloan (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.1 hw.1
        (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))) hfr.2.2.1 hf)
  | fakeMutLoan heq hi hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .fakeMutLoan rfl hi (Value.cyclicSnapshot_frozen_forgettable hidden hD hv hw
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hfr.2 hf)
  | shrLoan heq hi hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .shrLoan rfl hi (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2 hw.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl))) hfr.2 hf)
  | shrBorrow heq =>
      subst v
      exact .shrBorrow (by rw [Value.cyclicSnapshot])
  | deadShrBorrow heq =>
      subst v
      exact .deadShrBorrow (by rw [Value.cyclicSnapshot])
  | box heq hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .box rfl (Value.cyclicSnapshot_frozen_forgettable hidden hD hv hw
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl))) hfr hf)
  | @adt Α_f inside v T T_d n m cons αs τs vs heq hT hα hτ hn hc hlen hfold hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      refine .adt rfl hT hα hτ hn hc
        (by simpa only [Values.cyclicSnapshot_length] using hlen) ?_ ?_
      · intro hfalse
        exact hfold (Bool.or_eq_false_iff.mp hfalse).1
      · intro i hi
        have hi₀ : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get _ _ _ i hi₀]
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        exact Value.cyclicSnapshot_frozen_forgettable hidden hD (Values.WellFormed.get hv.2.1 i hi₀)
          (by simpa only [Values.cyclicSnapshot_get bases hidden vs i hi₀] using
            Values.WellFormed.get hw.2.1 i hi)
          (hb.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl)))
          (Values.Frozen.get hfr.2.2 i hi₀) (hf i hi₀)
  | bot heq =>
      subst v
      exact .bot (by rw [Value.cyclicSnapshot])
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

private theorem Values.snapshot_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value} {hidden : Bool}
    (vs : List Value)
    (h : ∀ i (hi : i < vs.length),
      (vs[i].cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow) :
    Values.WellFormed D Δ Γ Α (Values.cyclicSnapshot bases hidden vs) allow := by
  induction vs with
  | nil =>
      rw [Values.cyclicSnapshot]
      trivial
  | cons v vs ih =>
      rw [Values.cyclicSnapshot]
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

/-- Every local typing check of the snapshot is constructed from source W
    and the source table. The proof covers retained, named, and killed-context
    contracts, rather than assuming local W as a cyclic-step guard. -/
theorem Value.cyclicSnapshot_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ Γ Α allow) (hb : v.SnapshotBounds D Δ Γ bases) :
    (v.cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | lit l | mutLoan vis ℓ α₀ α τ_f τs => exact hv
  | var name c =>
      obtain ⟨τ, hτ, hc, ht, hf, hwτ, hforget⟩ := hv
      have hbc := hb.subread (Read.var rfl rfl (.base rfl rfl))
      have hc' := c.cyclicSnapshot_wellFormed hidden hD hc hbc
      have hr := c.cyclicSnapshot_repr hidden hD hc hbc
      have ho := c.cyclicSnapshot_ordinaryBases hidden hbc
      refine ⟨τ, hτ, hc', hr.hasType_lower (.refl _) ho hc hc' ht,
        c.cyclicSnapshot_frozen bases hidden hf, hwτ, ?_⟩
      intro inside hi
      exact Value.cyclicSnapshot_frozen_forgettable hidden hD hc hc' hbc hf (hforget inside hi)
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hv
      | true => exact ⟨hv.1, .refl rfl, hv.2.2.1, hv.2.2.1⟩
  | cyclicMutLoan vis ℓ α τ_f τs =>
      have hwBase := (hb [] vis ℓ α τ_f τs (.base rfl rfl)).1
      refine ⟨hv.1, subtypeSequence.repeat Α (bases ℓ) τs.length, hwBase, ?_⟩
      intro σ hs
      obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hs
      exact hwBase
  | box c =>
      exact c.cyclicSnapshot_wellFormed hidden hD hv
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α τ c =>
      have hbc := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hc := c.cyclicSnapshot_wellFormed hidden hD hv.2.2.1 hbc
      have hr := c.cyclicSnapshot_repr hidden hD hv.2.2.1 hbc
      exact ⟨hv.1, hr.compatType hD hv.2.2.1 hc hv.2.1, hc, hv.2.2.2⟩
  | cyclicMutBorrow ℓ α τ_p τ_c c =>
      have hbc := hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hc := c.cyclicSnapshot_wellFormed true hD hv.2.2.2.1 hbc
      have hr := c.cyclicSnapshot_repr true hD hv.2.2.2.1 hbc
      have ht := hr.hasType_lower (.refl _)
        (c.cyclicSnapshot_ordinaryBases true hbc) hv.2.2.2.1 hc hv.2.2.1
      exact ⟨hv.1, hv.2.1, ht, hc, hv.2.2.2.2⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      have hbc := hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))
      have hc := c.cyclicSnapshot_wellFormed hidden hD hv.1 hbc
      have hr := c.cyclicSnapshot_repr hidden hD hv.1 hbc
      have ho := c.cyclicSnapshot_ordinaryBases hidden hbc
      have ht := hr.hasType_lower (BC.Ctx.Le.kill_self Γ (some α₀)) ho hv.1 hc hv.2.2.1
      have hf : Forgettable D Δ Γ Α true c :=
        hv.2.2.2.2.1.change_alpha (fun _ _ => Or.inl rfl)
      have hf' := hr.forgettable_lower hD ho hv.1 hc hf
      exact ⟨hc, hv.2.1, ht, hv.2.2.2.1,
        hf'.change_alpha (fun _ _ => Or.inl rfl), hv.2.2.2.2.2⟩
  | fakeMutLoan α c =>
      exact c.cyclicSnapshot_wellFormed hidden hD hv
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
  | shrLoan vis ℓ α c =>
      exact ⟨hv.1, c.cyclicSnapshot_wellFormed hidden hD hv.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))⟩
  | deadMutBorrow α τ_p τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hv
      | some c =>
          have hbc := hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl))
          have hc := c.cyclicSnapshot_wellFormed hidden hD hv.2.2.2.2.1 hbc
          have hr := c.cyclicSnapshot_repr hidden hD hv.2.2.2.2.1 hbc
          have ho := c.cyclicSnapshot_ordinaryBases hidden hbc
          exact ⟨hv.1, hv.2.1,
            hr.hasType_lower (.refl _) ho hv.2.2.2.2.1 hc hv.2.2.1,
            hr.forgettable_lower hD ho hv.2.2.2.2.1 hc hv.2.2.2.1, hc, hv.2.2.2.2.2⟩
  | deadShrBorrow α τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hv
      | some c =>
          have hbc := hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl))
          have hc := c.cyclicSnapshot_wellFormed hidden hD hv.2.2.2.1 hbc
          have hr := c.cyclicSnapshot_repr hidden hD hv.2.2.2.1 hbc
          exact ⟨hv.1, hr.compatType hD hv.2.2.2.1 hc hv.2.1,
            hr.forgettable_lower hD (c.cyclicSnapshot_ordinaryBases hidden hbc)
              hv.2.2.2.1 hc hv.2.2.1, hc, hv.2.2.2.2⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hv
      | some c =>
          have hbc := hb.subread (Read.bot rfl rfl (.base rfl rfl))
          have hc := c.cyclicSnapshot_wellFormed hidden hD hv.2.2.1 hbc
          have hr := c.cyclicSnapshot_repr hidden hD hv.2.2.1 hbc
          exact ⟨hr.forgettable_lower hD (c.cyclicSnapshot_ordinaryBases hidden hbc)
              hv.2.2.1 hc hv.1, hr.compatType hD hv.2.2.1 hc hv.2.1, hc, hv.2.2.2⟩
  | tuple cs =>
      apply Values.snapshot_wellFormed
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact cs[i].cyclicSnapshot_wellFormed hidden hD (Values.WellFormed.get hv i hi)
        (hb.subread
          (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | adt T n cons αs τs cs =>
      obtain ⟨hdecl, hcs, hhead⟩ := hv
      have hnew : ∀ i (hi : i < cs.length),
          (cs[i].cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_wellFormed hidden hD (Values.WellFormed.get hcs i hi)
          (hb.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      obtain ⟨T_d, hT, hα, hτ, c, hn, hc, hfields⟩ := hdecl
      refine ⟨⟨T_d, hT, hα, hτ, c, hn, hc, ?_⟩,
        Values.snapshot_wellFormed cs hnew, hhead⟩
      intro τf heq
      obtain ⟨hlen, hcomp, htyped⟩ := hfields τf heq
      refine ⟨(Values.cyclicSnapshot_length bases hidden cs).trans hlen, ?_, ?_⟩
      · intro i hi hi'
        have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get bases hidden cs i hi₀]
        have hbc := hb.subread
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
        have hwi := Values.WellFormed.get hcs i hi₀
        exact (cs[i].cyclicSnapshot_repr hidden hD hwi hbc).compatType
          hD hwi (hnew i hi₀) (hcomp i hi₀ hi')
      · intro hfalse i hi hi'
        have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get bases hidden cs i hi₀]
        have hbc := hb.subread
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
        have hwi := Values.WellFormed.get hcs i hi₀
        exact (cs[i].cyclicSnapshot_repr hidden hD hwi hbc).hasType_lower (.refl _)
          (cs[i].cyclicSnapshot_ordinaryBases hidden hbc) hwi (hnew i hi₀)
          (htyped (Bool.or_eq_false_iff.mp hfalse).1 i hi₀ hi')
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end BorrowCheck.LLBCA

end
