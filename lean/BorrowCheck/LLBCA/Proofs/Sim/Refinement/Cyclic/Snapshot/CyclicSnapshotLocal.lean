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
  exact BC.Subtype.trans ((h.toBC_subtype hb hv hw).mono hΓ) ht

theorem CyclicRepr.forgettable_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow inside : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow)
    (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w := by
  exact Forgettable.of_toBC hD hw rfl
    (BC.Forgettable.of_subtype hD hw.toBC (h.toBC_subtype hb hv hw) (hf.toBC hv))

mutual
theorem Value.cyclicSnapshot_frozen
    {Γ : BC.LftCtx} (bases : LoanId → BC.Value) (hidden : Bool)
    (v : Value) (hf : v.Frozen Γ) :
    (v.cyclicSnapshot bases hidden).Frozen Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | resLoan vis ℓ α₀ α p c β₀ β f ts =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
        c.cyclicSnapshot_frozen bases hidden hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  | resBorrow | cyclicResBorrow => exact hf
  | activatedResLoan α p c β f l | activatedResBorrow α p β f l =>
      exact ⟨hf.1, hf.2.1, l.cyclicSnapshot_frozen bases hidden hf.2.2.1, hf.2.2.2⟩
  | cyclicResLoan vis ℓ β₀ β f ts c =>
      exact ⟨hf.1, hf.2.1, c.cyclicSnapshot_frozen bases true hf.2.2.1, hf.2.2.2⟩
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
      refine ⟨Values.cyclicSnapshot_frozen bases hidden cs hf.1, ?_⟩
      intro hfalse
      obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
      simp only [hhidden, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hf.2 hcons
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
  | resLoan he hs hf hfuture =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      rename_i c vis ℓ α₀ β₀ β α p f ts
      have hbc := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
      have hrel := c.cyclicSnapshot_repr hidden hD hv.2.2.2.1 hbc
      have hdec := hrel.toBC_subtype
        (c.cyclicSnapshot_ordinaryBases hidden hbc) hv.2.2.2.1 hw.2.2.2.1
      exact .resLoan rfl
        ((hdec.mono (BC.Ctx.Le.kill_self Γ α)).trans hs)
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.2.2.1 hw.2.2.2.1
          hbc hfr.2.2.2.2.1 hf) hfuture
  | resBorrow he hf =>
      subst v
      exact .resBorrow (by rw [Value.cyclicSnapshot]) hf
  | cyclicResLoan he hf =>
      subst v
      exact .cyclicResLoan (by rw [Value.cyclicSnapshot]) hf
  | cyclicResBorrow he hf =>
      subst v
      exact .cyclicResBorrow (by rw [Value.cyclicSnapshot]) hf
  | activatedResLoan he htype hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .activatedResLoan rfl htype
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.2.1 hw.2.2.1
          (hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))) hfr.2.2.1 hf)
  | activatedResBorrow he htype hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .activatedResBorrow rfl htype
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.1 hw.2.1
          (hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))) hfr.2.2.1 hf)
  | var heq hx =>
      subst v
      exact .var (by rw [Value.cyclicSnapshot]) hx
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
  | @mutBorrow Α_f inside v c ℓ β₀ β τ_p heq hs hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hbc := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hrel := c.cyclicSnapshot_repr hidden hD hv.2.2.1 hbc
      have hdec := hrel.toBC_subtype
        (c.cyclicSnapshot_ordinaryBases hidden hbc) hv.2.2.1 hw.2.2.1
      exact .mutBorrow rfl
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
  | @adt Α_f inside v T T_d n cons αs τs vs heq hT hα hτ hc hlen hfold hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      obtain ⟨Td, hd, hshape, hrest⟩ := hw.1
      refine .adt rfl hT hshape hτ hc
        (by simpa only [Values.cyclicSnapshot_length] using hlen) ?_ ?_
      · intro hfalse
        obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
        simpa only [hhidden, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hfold hcons
      · intro i hi
        have hi₀ : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get _ _ _ i hi₀]
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        exact Value.cyclicSnapshot_frozen_forgettable hidden hD (Values.WellFormed.get hv.2.1 i hi₀)
          (by simpa only [Values.cyclicSnapshot_get bases hidden vs i hi₀] using
            Values.WellFormed.get hw.2.1 i hi)
          (hb.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl)))
          (Values.Frozen.get hfr.1 i hi₀) (hf i hi₀)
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
  | resLoan vis ℓ α₀ α p c β₀ β f ts =>
      have hbc := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
      have hc := c.cyclicSnapshot_wellFormed hidden hD hv.2.2.2.1 hbc
      have hr := c.cyclicSnapshot_repr hidden hD hv.2.2.2.1 hbc
      have ho := c.cyclicSnapshot_ordinaryBases hidden hbc
      refine ⟨hv.1, hv.2.1, hv.2.2.1, hc,
        hr.compatType hD hv.2.2.2.1 hc hv.2.2.2.2.1,
        hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, ?_, hv.2.2.2.2.2.2.2.2⟩
      intro he
      obtain ⟨hd, ht, hf⟩ := hv.2.2.2.2.2.2.2.1 he
      exact ⟨hd, hr.hasType_lower (.refl _) ho hv.2.2.2.1 hc ht,
        hr.forgettable_lower hD ho hv.2.2.2.1 hc hf⟩
  | resBorrow | cyclicResBorrow => exact hv
  | cyclicResLoan vis ℓ β₀ β f ts c =>
      exact ⟨hv.1, hv.2.1, hv.2.2.1,
        c.cyclicSnapshot_wellFormed true hD hv.2.2.2.1
          (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl))), hv.2.2.2.2⟩
  | activatedResLoan α p c β f l =>
      have hbc := hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))
      have hl := l.cyclicSnapshot_wellFormed hidden hD hv.2.2.1 hbc
      have hr := l.cyclicSnapshot_repr hidden hD hv.2.2.1 hbc
      exact ⟨hv.1, hv.2.1, hl,
        hr.hasType_lower (.refl _) (l.cyclicSnapshot_ordinaryBases hidden hbc)
          hv.2.2.1 hl hv.2.2.2⟩
  | activatedResBorrow α p β f b =>
      have hbc := hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))
      have hb' := b.cyclicSnapshot_wellFormed hidden hD hv.2.1 hbc
      have hr := b.cyclicSnapshot_repr hidden hD hv.2.1 hbc
      exact ⟨hv.1, hb',
        hr.hasType_lower (.refl _) (b.cyclicSnapshot_ordinaryBases hidden hbc)
          hv.2.1 hb' hv.2.2⟩
  | lit l | mutLoan vis ℓ α₀ α τ_f τs => exact hv
  | var name c =>
      obtain ⟨τ, hτ, hc, ht, hf, hwτ, hforget⟩ := hv
      have hbc := hb.subread (Read.var rfl rfl (.base rfl rfl))
      have hc' := c.cyclicSnapshot_wellFormed hidden hD hc hbc
      have hr := c.cyclicSnapshot_repr hidden hD hc hbc
      have ho := c.cyclicSnapshot_ordinaryBases hidden hbc
      refine ⟨τ, hτ, hc', hr.hasType_lower (.refl _) ho hc hc' ht,
        c.cyclicSnapshot_frozen bases hidden hf, hwτ, ?_⟩
      intro hi
      exact Value.cyclicSnapshot_frozen_forgettable hidden hD hc hc' hbc hf (hforget hi)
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
      dsimp only
      obtain ⟨hdecl, hcs, hhead⟩ := hv
      have hnew : ∀ i (hi : i < cs.length),
          (cs[i].cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_wellFormed hidden hD (Values.WellFormed.get hcs i hi)
          (hb.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      obtain ⟨T_d, hT, hshape, hα, hτ, hc, hfields⟩ := hdecl
      have hshape' : (cons || hidden) = true ↔
          (if !cons && hidden then none else αs) = none := by
        cases cons with
        | true => simpa using hshape
        | false =>
            cases hidden with
            | false => simpa using hshape
            | true => simp
      have harity : ∀ xs, (if !cons && hidden then none else αs) = some xs →
          xs.length = T_d.lifetimes.length := by
        intro xs hx
        split at hx
        · cases hx
        · exact hα xs hx
      have holdHeader :
          (BC.Value.adt T (αs.getD (List.replicate T_d.lifetimes.length none)) τs).WellFormed D Δ.toBC :=
        BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hT, by
          cases αs with
          | none => simp
          | some xs => exact (hα xs rfl).symm, hτ.symm⟩, hhead⟩
      have hnewHeader :
          (BC.Value.adt T ((if !cons && hidden then none else αs).getD
            (List.replicate T_d.lifetimes.length none)) τs).WellFormed D Δ.toBC := by
        split
        · exact BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hT, by simp, hτ.symm⟩, hhead⟩
        · exact holdHeader
      refine ⟨⟨T_d, hT, hshape', harity, hτ, hc, ?_⟩,
        Values.snapshot_wellFormed cs hnew, hhead⟩
      dsimp only
      rintro τf rfl
      obtain ⟨hlen, hcomp, htyped⟩ := hfields _ rfl
      have hlenf :
          (T_d.fieldTypes n (αs.getD (List.replicate T_d.lifetimes.length none)) τs).length =
          (T_d.fieldTypes n ((if !cons && hidden then none else αs).getD
            (List.replicate T_d.lifetimes.length none)) τs).length := by
        simp only [BC.TypeDecl.fieldTypes, List.length_map]
      refine ⟨(Values.cyclicSnapshot_length bases hidden cs).trans (hlen.trans hlenf), ?_, ?_⟩
      · intro i hi hi'
        have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get bases hidden cs i hi₀]
        have hbc := hb.subread
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
        have hwi := Values.WellFormed.get hcs i hi₀
        have hcomp' := (cs[i].cyclicSnapshot_repr hidden hD hwi hbc).compatType
          hD hwi (hnew i hi₀) (hcomp i hi₀ (by omega))
        exact BC.Compat.trans hcomp'
          (BC.TypeDecl.fieldTypes_compat hD hT holdHeader hnewHeader rfl i (by omega) hi')
      · intro hfalse i hi hi'
        obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
        subst hidden
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hi' ⊢
        have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get bases false cs i hi₀]
        have hbc := hb.subread
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
        have hwi := Values.WellFormed.get hcs i hi₀
        exact (cs[i].cyclicSnapshot_repr false hD hwi hbc).hasType_lower (.refl _)
          (cs[i].cyclicSnapshot_ordinaryBases false hbc) hwi (hnew i hi₀)
          (htyped hcons i hi₀ hi')
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

private theorem snapshot_exposure_regression
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (bases : LoanId → BC.Value) (hD : D.WellFormed)
    (hv : (Value.adt T n false (some αs) τs []).WellFormed D Δ Γ Α allow) :
    (Value.adt T n false (some αs) τs []).cyclicSnapshot bases true =
        .adt T n true none τs [] ∧
    Value.WellFormed D Δ Γ Α (.adt T n true none τs []) allow ∧
    CyclicRepr D Δ Γ (.adt T n false (some αs) τs []) (.adt T n true none τs []) := by
  have hb : (Value.adt T n false (some αs) τs []).SnapshotBounds D Δ Γ bases := by
    intro P vis ℓ α τf ts hr
    cases P with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e P =>
        obtain ⟨v, he, hr⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field => simp [Value.childAt] at he
  have he : (Value.adt T n false (some αs) τs []).cyclicSnapshot bases true =
      .adt T n true none τs [] := by
    simp only [Value.cyclicSnapshot, Values.cyclicSnapshot, Bool.false_or,
      Bool.not_false, Bool.true_and, ↓reduceIte]
  exact ⟨he, he ▸ Value.cyclicSnapshot_wellFormed _ true hD hv hb,
    he ▸ Value.cyclicSnapshot_repr _ true hD hv hb⟩

private theorem snapshot_unchanged_metadata_regression
    (bases : LoanId → BC.Value) (T : String) (n : Nat)
    (αs : Option (List (Option Lifetime))) (τs : List BC.Value) :
    (Value.adt T n false αs τs []).cyclicSnapshot bases false =
        .adt T n false αs τs [] ∧
    (Value.adt T n true αs τs []).cyclicSnapshot bases true =
        .adt T n true αs τs [] := by
  simp only [Value.cyclicSnapshot, Values.cyclicSnapshot, Bool.false_or,
    Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.true_or,
    Bool.false_eq_true, ↓reduceIte, and_self]

end BorrowCheck.LLBCA

end
