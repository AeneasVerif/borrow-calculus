module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshot
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotValid
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicFoldsOk

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem bcLCv_of_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Ty}
    (h : τ.WellFormed D Δ) : τ.Closed :=
  BC.Ty.WellFormed.closed _ h

/-- Materialize an empty-future activated loan from (an erasure of) the prepared
    payload's actual image, using a compatible annotation change. -/
theorem Value.materialize_activatedResLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {α : Option Lifetime} {p c f f' : BC.Ty} {v w : Value}
    (hD : D.WellFormed)
    (hv : (Value.activatedResLoan α p c none f v).WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow)
    (hf' : BC.Subtype D Δ.toBC Γ Α w.toBC f')
    (hle : BC.Subtype D Δ.toBC Γ ∅ f' f) :
    (Value.activatedResLoan α p c none f' w).WellFormed D Δ Γ Α allow := by
  have hw' : f'.WellFormedL D Δ.toBC := (hf'.wellFormedL_iff hD).mp hw.toBC
  have hcomp := hle.toCompatRec hD hw'
  have hhead := hv.2.1
  rw [BC.Ty.WellFormed.resLoan_iff] at hhead
  have hw'' : f'.WellFormed D Δ.toBC := hf'.wf_fwd hD (hw.weak hD).toBCWF
  have hhead' : (BC.Ty.resLoan α p c none f').WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.resLoan_iff.mpr
      ⟨hhead.1, hhead.2.1.trans hcomp.symm, hhead.2.2.1, hhead.2.2.2.1, hw'', hhead.2.2.2.2.2⟩
  exact ⟨hv.1, hhead', hw, .mutLoanRightOld rfl rfl hf'⟩

theorem CyclicRepr.hasType_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Α : BC.LftSet} {v w : Value} {τ : BC.Ty}
    (hΓ : BC.Ctx.Le Γ Γ') (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w) (hvw : v.WeakWellFormed D Δ)
    (ht : HasType D Δ Γ' Α v τ) (hD : D.WellFormed := by assumption) :
    HasType D Δ Γ' Α w τ := by
  exact BC.Subtype.trans ((h.toBC_subtype hb hvw).mono hΓ) ht

theorem CyclicRepr.forgettable_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow inside : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow) {Γv : BC.LftCtx} (hwv : w.AllValidLifetimes Γv)
    (hHL : w.HiddenLive Γ) (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w :=
  CyclicRepr.forgettable_transport hD h hb hv.to_allowDead hw.to_allowDead hwv hHL
    (BC.Ctx.Le.refl Γ) subset_rfl (fun _ hx => hx)
    (fun β hβ => Or.inr (Or.inr ⟨β, hβ, BC.LftLe.reflOld rfl⟩)) hf

/-- `CyclicRepr.forgettable_lower` at `inside = true`, where the forgettability
    index is inert: the values may be well formed at any index `Α_w`. -/
theorem CyclicRepr.forgettable_lower_inside
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α_w : BC.LftSet} {allow : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α_w allow)
    (hw : w.WellFormed D Δ Γ Α_w allow) {Γv : BC.LftCtx} (hwv : w.AllValidLifetimes Γv)
    (hHL : w.HiddenLive Γ) (hf : Forgettable D Δ Γ Α true v) :
    Forgettable D Δ Γ Α true w :=
  CyclicRepr.forgettable_transport hD h hb hv.to_allowDead hw.to_allowDead hwv hHL
    (BC.Ctx.Le.refl Γ) subset_rfl (fun _ hx => hx) (fun _ _ => Or.inl rfl) hf

theorem Values.Frozen.of_forall_get {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].Frozen Γ) : Values.Frozen Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

/-- Realization keeps a value frozen: appended views and replaced annotations are
    erasures of frozen annotations, and hidden shared loans are exempt. -/
theorem Value.Realized.frozen {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx} {s d : Value}
    (hD : D.WellFormed) (h : Value.Realized D Γ s d) (hf : s.Frozen Γ') : d.Frozen Γ' := by
  have hstep : ∀ {b : BC.Ty} {τs τs' : List BC.Ty}, SuffixStep D Γ b τs τs' →
      BCValueAllFrozenDeep Γ' b → (∀ τ ∈ τs, BCValueAllFrozenDeep Γ' τ) →
      ∀ τ ∈ τs', BCValueAllFrozenDeep Γ' τ := by
    intro b τs τs' hs hb hτs τ hτ
    rcases hs with rfl | ⟨e, rfl, F, he⟩
    · exact hτs τ hτ
    · rcases List.mem_append.mp hτ with hτ | hτ
      · exact hτs τ hτ
      · rw [List.mem_singleton.mp hτ]
        refine BCValueAllFrozenDeep.snapErasure hD he ?_
        rcases List.mem_cons.mp (latestFuture_mem b τs) with he' | hm
        · rw [he']
          exact hb
        · exact hτs _ hm
  induction h with
  | refl he =>
      subst he
      exact hf
  | tuple hv hw hlen _ ih =>
      subst hv hw
      exact Values.Frozen.of_forall_get fun i hi =>
        ih i (by omega) (Values.Frozen.get hf i (by omega))
  | adt hv hw hlen _ ih =>
      subst hv hw
      exact ⟨Values.Frozen.of_forall_get fun i hi =>
        ih i (by omega) (Values.Frozen.get hf.1 i (by omega)), hf.2⟩
  | box hv hw _ ih =>
      subst hv hw
      exact ih hf
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      exact ⟨hf.1, ih hf.2⟩
  | mutBorrow hv hw _ ih =>
      subst hv hw
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ih hf.2.2.2.2⟩
  | shrLoan hv hw hvis _ ih =>
      subst hv hw
      refine ⟨?_, ih hf.2⟩
      rcases hvis with rfl | rfl
      · exact hf.1
      · exact Or.inl rfl
  | ifThenElse hv hw _ hτ ih =>
      subst hv hw
      obtain ⟨F, he⟩ := hτ
      exact ⟨ih hf.1, hf.2.1, BCValueAllFrozenDeep.snapErasure hD he hf.2.2⟩
  | mutLoan hv hw hs =>
      subst hv hw
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hstep hs hf.2.2.1 hf.2.2.2⟩
  | virtualMutLoan hv hw hs =>
      subst hv hw
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hstep hs hf.2.2.2.1 hf.2.2.2.2⟩
  | cyclicMutLoan hv hw hs =>
      subst hv hw
      exact hf.elim
  | resLoan hv hw _ hs ih =>
      subst hv hw
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ih hf.2.2.2.2.1, hf.2.2.2.2.2.1,
        hf.2.2.2.2.2.2.1, hstep hs hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2⟩
  | cyclicResLoan hv hw hs =>
      subst hv hw
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hstep hs hf.2.2.2.1 hf.2.2.2.2⟩
  | resBorrow hv hw hs =>
      subst hv hw
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
        hf.2.2.2.2.2.2.1, hstep hs hf.2.2.2.2.1 hf.2.2.2.2.2.2.2⟩
  | cyclicResBorrow hv hw hs =>
      subst hv hw
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
        hstep hs hf.2.2.2.2.1 hf.2.2.2.2.2⟩
  | activatedResLoan hv hw hf' =>
      subst hv hw
      obtain ⟨F, he⟩ := hf'
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
        BCValueAllFrozenDeep.snapErasure hD he hf.2.2.2.2.2⟩
  | activatedResBorrow hv hw hp =>
      subst hv hw
      obtain ⟨F, he⟩ := hp
      exact ⟨hf.1, hf.2.1, hf.2.2.1, BCValueAllFrozenDeep.snapErasure hD he hf.2.2.2.1,
        hf.2.2.2.2⟩
  | variants hv hw hlen _ hnV hann ih =>
      subst hv hw
      obtain ⟨F, he⟩ := hann
      exact ⟨Values.Frozen.of_forall_get fun i hi =>
        ih i (by omega) (Values.Frozen.get hf.1 i (by omega)),
        BCValueAllFrozenDeep.snapErasure hD he hf.2⟩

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
  | lit | fnPtr | mutLoan | cyclicMutLoan =>
      simp only [Value.cyclicSnapshot, Value.hidden]
  | shrBorrow | resBorrow | cyclicResBorrow =>
      simp only [Value.cyclicSnapshot, Value.hidden]
  | deadMutBorrow _ _ _ _ _ ov =>
      cases ov with
      | none => simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.hidden]
      | some c =>
          simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.hidden,
            ih c (by simp at hv; omega) _ _]
  | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.hidden]
      | some c =>
          simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.hidden,
            ih c (by simp at hv; omega) _ _]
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
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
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
  | variants T n τs cs V =>
      have hm : Values.hidden (Values.cyclicSnapshot bases hidden A cs) = Values.hidden cs := by
        apply Values.hidden_congr (Values.cyclicSnapshot_length bases hidden A cs).symm
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        rw [Values.cyclicSnapshot_get bases hidden A cs i hi]
        exact ih cs[i] (by simp at hv; omega) _ _
      cases hidden with
      | false => simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte, Value.hidden, hm]
      | true => simp only [Value.cyclicSnapshot, ↓reduceIte, Value.hidden, List.nil_append, hm]

/-- The hidden lifetimes of a snapshot are live: they are the source's. -/
theorem Value.SnapshotBounds.hiddenLive_cyclicSnapshot {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {bases : SnapTable} {v : Value}
    (hb : v.SnapshotBounds D Δ Γ Α bases) (hidden : Bool) (A : BC.LftSet) :
    (v.cyclicSnapshot bases hidden A).HiddenLive Γ := fun η hη =>
  hb.hiddenLive η (by rwa [Value.hidden_cyclicSnapshot] at hη)

set_option hygiene false in
/-- The image of a sub-value of the validated value `d` is closed outside its
    layout annotations. -/
local macro "lcv_d" : tactic => `(tactic| first
  | lcv_close
  | (have hdl := Value.toBC_LCv hwd
     try simp only [Value.toBC] at hdl
     lcv_close))

/-- Realization keeps a value forgettable: every replaced BC annotation lies below the
    old one, and BC forgettability is downward closed. -/
theorem Value.Realized.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    {s d : Value} (hD : D.WellFormed) (h : Value.Realized D Γ s d) :
    ∀ {Γ' : BC.LftCtx} {Α Α' : BC.LftSet} {allow inside : Bool} {Γv : BC.LftCtx},
      d.WellFormed D Δ Γw Α' allow →
      d.AllValidLifetimes Γv → s.WeakWellFormed D Δ → s.HiddenLive Γ' →
      Forgettable D Δ Γ' Α inside s → Forgettable D Δ Γ' Α inside d := by
  induction h with
  | refl he =>
      subst he
      exact fun _ _ _ _ hf => hf
  | tuple hv hw hlen _ ih =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | tuple he hall =>
          cases he
          exact .tuple rfl fun i hi =>
            ih i (by omega) (Values.WellFormed.get hwd i hi) (Values.AllValidLifetimes.get hvd i hi)
              (Values.WeakWellFormed.mem hws (List.getElem_mem _))
              (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη)) (hall i (by omega))
  | adt hv hw hlen _ ih =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | mutBorrow he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | adt he hT hshape hτ hn hl hfold hΓh hall =>
          cases he
          exact .adt rfl hT hshape hτ hn (by omega) hfold hΓh fun i hi =>
            ih i (by omega) (Values.WellFormed.get hwd.adt_values i hi)
              (Values.AllValidLifetimes.get hvd.adt_fields i hi)
              (Values.WeakWellFormed.mem hws.2.1 (List.getElem_mem _))
              (fun η hη => by
                subst hΓh
                exact (BC.LftCtx.mem_extend_live_iff_of_longer
                  (BC.anchorConstraints_longer _ _)).2 <| .inl
                  (hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem (by omega) hη))))
              (hall i (by omega))
  | variants hv hw hlen _ hnV hann ih =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he
      | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | mutBorrow he | adt he | ifThenElse he | fnPtr he =>
          cases he
      | variants he hall hbc =>
          cases he
          exact .variants rfl (fun i hi =>
            ih i (by omega) (Values.WellFormed.get hwd.2.2 i hi)
              (Values.AllValidLifetimes.get hvd.1 i hi)
              (Values.WeakWellFormed.mem hws.2.2 (List.getElem_mem _))
              (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη)) (hall i (by omega)))
            (by
              obtain ⟨T_dF, hdF, -, hbcF, -⟩ := hws.2.1
              exact BC.Forgettable.of_subtype
                (hann.le Δ.toBC hD (hbcF.variants_phantom hws.1) _ _) hbc)
  | box hv hw _ ih =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | box he hc =>
          cases he
          exact .box rfl (ih hwd hvd hws (fun η hη => hHL η (by simpa only [Value.hidden] using hη)) hc)
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | fakeMutLoan he hi hc =>
          cases he
          exact .fakeMutLoan rfl hi (ih hwd hvd.2 hws (fun η hη => hHL η (by simpa only [Value.hidden] using hη)) hc)
  | mutBorrow hv hw hr ih =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | mutBorrow he hsub hc =>
          cases he
          exact .mutBorrow rfl ((hr.toBC_le Δ.toBC hD hws.2.1.toBCWF _ ∅).trans hsub)
            (ih hwd.2.2.2.1 hvd.2.2.2.2 hws.2.1 (fun η hη => hHL η (by simpa only [Value.hidden] using hη)) hc)
  | shrLoan hv hw hvis _ ih =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | mutBorrow he | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | shrLoan he hi hc =>
          cases he
          rcases hvis with rfl | rfl
          · exact .shrLoan rfl hi (ih hwd.2 hvd.2 hws (fun η hη => hHL η (by simpa only [Value.hidden] using hη)) hc)
          · exact .shrLoan rfl (fun h => by cases h)
              (ih hwd.2 hvd.2 hws (fun η hη => hHL η (by simpa only [Value.hidden] using hη))
                (hc.of_shrLoan_alpha (hHL := (fun η hη => hHL η (by simpa only [Value.hidden] using hη))) hi))
  | ifThenElse hv hw _ hτ ih =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | mutBorrow he | adt he | fnPtr he | variants he =>
          cases he
      | ifThenElse he hc ht =>
          cases he
          refine .ifThenElse rfl (ih hwd.1 hvd.1 hws.1 (fun η hη => hHL η (by simpa only [Value.hidden] using hη)) hc)
            (BC.Forgettable.of_subtype
              (hτ.le Δ.toBC hD hws.2.1 _ _) ht)
  | mutLoan hv hw hs =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | cyclicMutLoan he | cyclicMutBorrow he | pinnedMutBorrow he
      | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | mutLoan he hb =>
          cases he
          exact .mutLoan rfl (BC.Forgettable.of_subtype
            (.mutLoan (α := some _) (β := some _) rfl rfl (.refl)
              (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.1 hws.2) _ _)) hb)
  | virtualMutLoan hv hw hs =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | fakeMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | virtualMutLoan he hb hc =>
          cases he
          exact .virtualMutLoan rfl (BC.Forgettable.of_subtype
            (.mutLoan (α := some _) (β := some _) rfl rfl (.refl)
              (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.2.2.1 hws.2.2.2) _ _)) hb) hc
  | cyclicMutLoan hv hw hs =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutBorrow he | pinnedMutBorrow he
      | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | cyclicMutLoan he hb =>
          cases he
          exact .cyclicMutLoan rfl (BC.Forgettable.of_subtype
            (.mutLoan rfl rfl (.refl)
              (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.1 hws.2) _ _)) hb)
  | resLoan hv hw hr hs ih =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | resLoan he hsub hc hb =>
          cases he
          obtain ⟨-, -, -, hcw, -, -, -, -, -, -, hfw, hτs⟩ := id hwd
          exact .resLoan rfl ((hr.toBC_le Δ.toBC hD hws.1.toBCWF _ ∅).trans hsub)
            (ih hcw hvd.2.2.2.2.1 hws.1 (fun η hη => hHL η (by simpa only [Value.hidden] using hη)) hc)
            (BC.Forgettable.of_subtype
              (.mutLoan rfl rfl (.refl)
                (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.2.2.2.2.1 hws.2.2.2.2.2) _ _)) hb)
  | cyclicResLoan hv hw hs =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | box he | bot he | tuple he | mutBorrow he | adt he
      | ifThenElse he | fnPtr he | variants he =>
          cases he
      | cyclicResLoan he hb =>
          cases he
          exact .cyclicResLoan rfl (BC.Forgettable.of_subtype
            (.mutLoan (α := some _) (β := some _) rfl rfl (.refl)
              (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.2.1 hws.2.2) _ _)) hb)
  | @resBorrow v w res ℓ α₀ α β₀ β p f₀ f ts ts' hv hw hs =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | resBorrow he hb =>
          cases he
          exact .resBorrow rfl (BC.Forgettable.of_subtype
            (.mutBorrow rfl rfl (.refl) (.refl)
              (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.2.1 hws.2.2.2.2.2) _ _)) hb)
  | cyclicResBorrow hv hw hs =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | cyclicResBorrow he hb =>
          cases he
          exact .cyclicResBorrow rfl (BC.Forgettable.of_subtype
            (.mutBorrow rfl rfl (.refl) (.refl)
                (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.2.2.2.2.1 hws.2.2.2.2.2) _ _)) hb)
  | activatedResLoan hv hw hf' =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he | adt he
      | ifThenElse he | fnPtr he | variants he =>
          cases he
      | activatedResLoan he hb hc =>
          -- only the future view changes; Forgettable-ActivatedReservedLoan does not read it
          cases he
          exact .activatedResLoan rfl hb hc
  | activatedResBorrow hv hw hp =>
      subst hv hw
      intro Γ' Α Α' allow inside Γv hwd hvd hws hHL hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | pinnedMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he | variants he =>
          cases he
      | activatedResBorrow he hb hc =>
          cases he
          exact .activatedResBorrow rfl (BC.Forgettable.of_subtype
            (.resBorrow rfl rfl (.refl) (.refl)
              (hp.le Δ.toBC hD (BC.Ty.WellFormed.resBorrow_iff.mp hws.1).2.1 _ _) (.refl))
              hb) hc

/-- The rollback views of the reserved borrows read in `v` are strongly frozen
    whenever the promise they roll back is. -/
def SnapTable.ViewsFrozen (Γ : BC.LftCtx) (bases : SnapTable) (v : Value) : Prop :=
  (∀ {P : PathElems} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Ty}
    {ts : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Ty},
    Read v P (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) →
    BCValueAllFrozenDeep Γ p → BCValueAllFrozenDeep Γ (bases.bview ℓ)) ∧
  (∀ {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Ty} {ts : List BC.Ty},
    Read v P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
    BCValueAllFrozenDeep Γ p → BCValueAllFrozenDeep Γ (bases.bview ℓ)) ∧
  (∀ F x y, BCValueAllFrozenDeep Γ x → BCValueAllFrozenDeep Γ (bases.erase F x y)) ∧
  (∀ A T n αs τs k s, Value.Frozen Γ s → (bases.realize A T n αs τs k s).Frozen Γ)

theorem SnapTable.ViewsFrozen.subread {Γ : BC.LftCtx} {bases : SnapTable}
    {v c : Value} {P : PathElems} (h : SnapTable.ViewsFrozen Γ bases v)
    (hr : Read v P c) : SnapTable.ViewsFrozen Γ bases c :=
  ⟨fun hc => h.1 (hr.append hc), fun hc => h.2.1 (hr.append hc), h.2.2.1, h.2.2.2⟩

theorem Value.SnapshotBounds.viewsFrozen
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet}
    {bases : SnapTable} {v : Value} (hD : D.WellFormed)
    (hb : v.SnapshotBounds D Δ Γ Α bases) : SnapTable.ViewsFrozen Γ' bases v :=
  ⟨fun hr => BCValueAllFrozenDeep.snapErasure hD (hb.rb hr).1,
    fun hr => BCValueAllFrozenDeep.snapErasure hD (hb.crb hr).1,
    fun F x y => BCValueAllFrozenDeep.snapErasure hD (hb.erase F x y),
    fun A T n αs τs k s hs => by
      have hrel := bases.realizeRel A T n αs τs k s
      rw [hb.decls] at hrel
      exact hrel.frozen hD hs⟩

mutual
theorem Value.cyclicSnapshot_frozen
    {Γ : BC.LftCtx} (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (v : Value) (hb : SnapTable.ViewsFrozen Γ bases v) (hf : v.Frozen Γ) :
    (v.cyclicSnapshot bases hidden A).Frozen Γ := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | ifThenElse s b c τ_i_0 τ =>
      exact ⟨c.cyclicSnapshot_frozen bases hidden _
        (hb.subread (.ifThenElse rfl rfl (.base rfl rfl))) hf.1, hf.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
        c.cyclicSnapshot_frozen bases hidden _
          (hb.subread (Read.resLoan rfl rfl (.base rfl rfl))) hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      cases hidden with
      | false => exact hf
      | true =>
          refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
            hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, ?_⟩
          intro τ hτ
          obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hτ
          exact hb.1 (.base rfl rfl) hf.2.2.2.2.1
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      cases hidden with
      | false => exact hf
      | true =>
          refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, ?_⟩
          intro τ hτ
          obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hτ
          exact hb.2.1 (.base rfl rfl) hf.2.2.2.2.1
  | activatedResLoan α p c β f l =>
      have hchild := l.cyclicSnapshot_frozen bases hidden A
        (hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))) hf.2.2.1
      refine ⟨hf.1, hf.2.1, hchild, hf.2.2.2.1, hf.2.2.2.2.1, ?_⟩
      split
      · exact hb.2.2.1 _ _ _ hchild.toBCDeep
      · exact hf.2.2.2.2.2
  | activatedResBorrow α p β f l =>
      have hchild := l.cyclicSnapshot_frozen bases hidden A
        (hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))) hf.2.2.1
      refine ⟨hf.1, hf.2.1, hchild, ?_, hf.2.2.2.2⟩
      split
      · cases he : (l.cyclicSnapshot bases hidden A).toBC.borrowCurrent with
        | none => simpa only [Option.map_none, Option.getD_none] using hf.2.2.2.1
        | some c =>
            simpa only [Option.map_some, Option.getD_some] using
              hb.2.2.1 _ _ _ (BC.Ty.borrowCurrent_frozen hchild.toBCDeep he)
      · exact hf.2.2.2.1
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      exact ⟨hf.1, hf.2.1, c.cyclicSnapshot_frozen bases true _
        (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl))) hf.2.2.1, hf.2.2.2⟩
  | lit q l | mutLoan vis ℓ α₀ α τ_f τs | fnPtr => exact hf
  | var name c =>
      exact c.cyclicSnapshot_frozen bases hidden _
        (hb.subread (Read.var rfl rfl (.base rfl rfl))) hf
  | box c =>
      exact c.cyclicSnapshot_frozen bases hidden _
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl))) hf
  | tuple cs =>
      refine Values.cyclicSnapshot_frozen bases hidden _ cs ?_ hf
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      exact hb.subread (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
  | mutBorrow ℓ α₀ α τ_0 τ c =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, c.cyclicSnapshot_frozen bases hidden _
        (hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))) hf.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
        c.cyclicSnapshot_frozen bases true _
          (hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))) hf.2.2.2.2.2⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
        c.cyclicSnapshot_frozen bases true _
          (hb.subread (Read.pinnedMutBorrow rfl rfl (.base rfl rfl))) hf.2.2.2.2⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      exact ⟨hf.1, hf.2.1, c.cyclicSnapshot_frozen bases hidden _
        (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))) hf.2.2.1, hf.2.2.2⟩
  | fakeMutLoan α c =>
      exact ⟨hf.1, c.cyclicSnapshot_frozen bases hidden _
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hf.2⟩
  | shrLoan vis ℓ α c =>
      exact ⟨hf.1, c.cyclicSnapshot_frozen bases hidden _
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl))) hf.2⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hf
      | true => exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact hf.elim
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hf
      | some c =>
          exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
            c.cyclicSnapshot_frozen bases hidden _
              (hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl))) hf.2.2.2.2.2⟩
  | deadShrBorrow α τ₀ τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hf
      | some c =>
          exact ⟨hf.1, hf.2.1, hf.2.2.1,
            c.cyclicSnapshot_frozen bases hidden _
              (hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl))) hf.2.2.2⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => trivial
      | some c =>
          exact c.cyclicSnapshot_frozen bases hidden _
            (hb.subread (Read.bot rfl rfl (.base rfl rfl))) hf
  | adt T n cons αs τs cs ηs =>
      have hcs : ∀ c ∈ cs, SnapTable.ViewsFrozen Γ bases c := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        exact hb.subread (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
      refine ⟨?_, ?_⟩
      · have hss := Values.cyclicSnapshot_frozen bases hidden A cs hcs hf.1
        refine Values.Frozen.of_forall_get fun i hi => ?_
        have hi₀ : i < (Values.cyclicSnapshot bases hidden A cs).length := by
          simpa only [SnapTable.realizeFields_length] using hi
        rw [SnapTable.realizeFields_getElem]
        have hfi := Values.Frozen.get hss i hi₀
        have key : ∀ e, Value.Frozen Γ (bases.realizeAt e A T n cons αs τs i
            (Values.cyclicSnapshot bases hidden A cs)[i]) := by
          intro e
          cases cons with
          | true => exact hfi
          | false =>
              cases e with
              | false => exact hfi
              | true =>
                  cases αs with
                  | none => exact hfi
                  | some αs => exact hb.2.2.2 _ _ _ _ _ _ _ hfi
        exact key _
      intro hfalse
      obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
      simp only [hhidden, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hf.2 hcons
  | variants T n τs cs V =>
      have hcs : ∀ c ∈ cs, SnapTable.ViewsFrozen Γ bases c := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        exact hb.subread (Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
      have hss := Values.cyclicSnapshot_frozen bases hidden A cs hcs hf.1
      cases hidden with
      | false => exact ⟨hss, hf.2⟩
      | true => exact ⟨hss, fun hc => by cases hc⟩
termination_by sizeOf v

theorem Values.cyclicSnapshot_frozen
    {Γ : BC.LftCtx} (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (vs : List Value) (hb : ∀ v ∈ vs, SnapTable.ViewsFrozen Γ bases v)
    (hf : Values.Frozen Γ vs) :
    Values.Frozen Γ (Values.cyclicSnapshot bases hidden A vs) := by
  cases vs with
  | nil =>
      rw [Values.cyclicSnapshot]
      trivial
  | cons v vs =>
      rw [Values.cyclicSnapshot]
      exact ⟨v.cyclicSnapshot_frozen bases hidden _ (hb v (by simp)) hf.1,
        Values.cyclicSnapshot_frozen bases hidden _ vs
          (fun c hc => hb c (by simp [hc])) hf.2⟩
termination_by sizeOf vs
end

private theorem Values.snapshot_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α A : BC.LftSet} {allow : Bool} {bases : SnapTable} {hidden : Bool}
    (vs : List Value)
    (h : ∀ i (hi : i < vs.length),
      (vs[i].cyclicSnapshot bases hidden A).WellFormed D Δ Γ Α allow) :
    Values.WellFormed D Δ Γ Α (Values.cyclicSnapshot bases hidden A vs) allow := by
  induction vs with
  | nil =>
      rw [Values.cyclicSnapshot]
      trivial
  | cons v vs ih =>
      rw [Values.cyclicSnapshot]
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

private theorem snapshot_shape_of_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : (v.cyclicSnapshot bases hidden Α).WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ Α bases) :
    (v.cyclicSnapshot bases hidden Α).toBC.shape = v.toBC.shape := by
  have hctx := hb.ctx
  subst hctx
  have mutShape {a : Option BC.LftVar} {p c c' : BC.Ty}
      (h₀ : (BC.Ty.mutBorrow a p c).WellFormedL D Δ.toBC)
      (h₁ : (BC.Ty.mutBorrow a p c').WellFormedL D Δ.toBC) :
      (BC.Ty.mutBorrow a p c').shape = (BC.Ty.mutBorrow a p c).shape := by
    have he := (BC.Ty.WellFormedL.mutBorrow_iff.mp h₁).1.toShape.symm.trans
      (BC.Ty.WellFormedL.mutBorrow_iff.mp h₀).1.toShape
    simp only [BC.Ty.shape, he]
  have resShape {a b : Option BC.LftVar} {p p' f : BC.Ty}
      (h₀ : (BC.Ty.resBorrow a p b f).WellFormedL D Δ.toBC)
      (h₁ : (BC.Ty.resBorrow a p' b f).WellFormedL D Δ.toBC) :
      (BC.Ty.resBorrow a p' b f).shape = (BC.Ty.resBorrow a p b f).shape := by
    have he := (BC.Ty.WellFormedL.resBorrow_iff.mp h₁).1.toShape.trans
      (BC.Ty.WellFormedL.resBorrow_iff.mp h₀).1.toShape.symm
    simp only [BC.Ty.shape, he]
  rw [Value.cyclicSnapshot.eq_def] at hw
  cases v with
  | lit | var | mutLoan | cyclicMutBorrow | pinnedMutBorrow | activatedResLoan | fnPtr =>
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape]
  | variants =>
      cases hidden with
      | false =>
          simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte, Value.toBC,
            BC.Ty.shape]
      | true => simp only [Value.cyclicSnapshot, ↓reduceIte, Value.toBC, BC.Ty.shape]
  | deadMutBorrow | deadShrBorrow | bot =>
      simp only [Value.cyclicSnapshot, Value.toBC]
  | activatedResBorrow =>
      simpa only [Value.cyclicSnapshot, Value.toBC] using
        resShape (by simpa only [Value.toBC] using hv.toBC)
          (by simpa only [Value.toBC] using hw.toBC)
  | resBorrow res_b =>
      cases res_b with
      | false =>
          simpa only [Value.cyclicSnapshot, Value.toBC] using
            mutShape (by simpa only [Value.toBC] using hv.toBC)
              (by simpa only [Value.toBC] using hw.toBC)
      | true =>
          simpa only [Value.cyclicSnapshot, Value.toBC] using
            resShape (by simpa only [Value.toBC] using hv.toBC)
              (by simpa only [Value.toBC] using hw.toBC)
  | cyclicResBorrow =>
      simpa only [Value.cyclicSnapshot, Value.toBC] using
        mutShape (by simpa only [Value.toBC] using hv.toBC)
          (by simpa only [Value.toBC] using hw.toBC)
  | cyclicResLoan vis =>
      cases vis with
      | false | true => simp only [Value.cyclicSnapshot, Value.toBC]
  | virtualMutLoan => simp only [Value.cyclicSnapshot, Value.toBC]
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => simp only [Value.cyclicSnapshot, Bool.false_eq_true, if_false, Value.toBC]
      | true =>
          simp only [Value.cyclicSnapshot, if_true, Value.toBC, BC.Ty.shape, hv.2.1.toShape]
  | ifThenElse s b child τ_i_0 τ =>
      have hw' : (child.cyclicSnapshot bases hidden Α).toBC.shape = τ.shape := by
        exact hw.2.2.1.toShape
      cases b with
      | false =>
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.false_eq_true, if_false,
            BC.Ty.shape]
      | true =>
          simpa only [Value.cyclicSnapshot, Value.toBC, if_true, BC.Ty.shape] using
            hw'.trans hv.2.2.1.toShape.symm
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨hwBase, hbase⟩ := hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      have hle := latestFuture_replicate_le hbase (hb.cmlView (.base rfl rfl)).2
      have hwl : (latestFuture (bases ℓ)
          (List.replicate τs.length (bases.lview ℓ))).WellFormedL D Δ.toBC := by
        cases vis with
        | false | true => simpa only [Value.toBC, BC.Ty.WellFormedL] using hw.toBC
      have hcl : (latestFuture (bases ℓ)
          (List.replicate τs.length (bases.lview ℓ))).Closed := by
        have h := hw.toBC_closed
        cases vis with
        | false => simpa only [Value.toBC] using h
        | true =>
            simp only [Value.toBC] at h
            lcv_close
      have he := hle.toCompatRec hD hwl hcl
      cases vis with
      | false | true =>
          simpa only [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape] using he.toShape
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false | true => simp only [Value.cyclicSnapshot, Value.toBC]
      | true =>
          have he := snapshot_shape_of_wellFormed c hidden hD hv.2.2.2.1 hw.2.2.2.1
            (hb.subread (.resLoan rfl rfl (.base rfl rfl)))
          simpa only [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape] using he
  | box c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv hw
        (hb.subread (.derefBox rfl rfl (.base rfl rfl)))
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape, he]
  | mutBorrow ℓ a₀ α p₀ p c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv.2.2.2.1 hw.2.2.2.1
        (hb.subread (.derefMutBorrow rfl rfl (.base rfl rfl)))
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape, he]
  | fakeMutLoan α c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv hw
        (hb.subread (.fakeMutLoan rfl rfl (.base rfl rfl)))
      simpa only [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape] using he
  | shrLoan vis ℓ α c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv.2 hw.2
        (hb.subread (.shrLoan rfl rfl (.base rfl rfl)))
      cases vis with
      | false | true => simpa only [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape] using he
  | tuple vs =>
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape, BC.Shape.tuple.injEq]
      apply List.ext_getElem
      · simp [Values.cyclicSnapshot_length]
      · intro i hi hi'
        have hiv : i < vs.length := by simpa using hi'
        have hwv := Values.WellFormed.get hw i (by simpa [Values.cyclicSnapshot_length] using hiv)
        rw [Values.cyclicSnapshot_get bases hidden _ vs i hiv] at hwv
        have he := snapshot_shape_of_wellFormed vs[i] hidden hD
          (Values.WellFormed.get hv i hiv) hwv
          (hb.subread_at (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl))
            (Value.alphaAt_fieldTuple hiv))
        simp only [List.getElem_map]
        rw [Values.cyclicSnapshot_get bases hidden _ vs i hiv]
        exact he
  | adt T n cons αs τs vs ηs =>
      cases cons with
      | false =>
          cases hidden with
          | true =>
              cases αs with
              | none => simp [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape]
              | some hdr =>
                  obtain ⟨xs, θ₀⟩ := hdr
                  cases ηs with
                  | nil => simp [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape]
                  | cons => simp [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape]
          | false =>
              cases αs with
              | none => simp [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape]
              | some hdr =>
                  obtain ⟨xs, θ₀⟩ := hdr
                  simp [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape]
      | true => simp [Value.cyclicSnapshot, Value.toBC, BC.Ty.shape]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega

theorem subtypeSequence.replicate_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {τ r : BC.Ty} (h : BC.Subtype D Δ.toBC Γ Α τ r) (n : Nat) :
    subtypeSequence D Δ Γ Α τ (List.replicate n r) := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨h, subtypeSequence.repeat Α r n⟩

theorem latestFuture_replicate_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {τ r : BC.Ty} {n : Nat} (hτ : τ.WellFormedL D Δ) (hr : r.WellFormedL D Δ) :
    (latestFuture τ (List.replicate n r)).WellFormedL D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ (List.replicate n r)) with he | hm
  · rw [he]
    exact hτ
  · rw [(List.mem_replicate.mp hm).2]
    exact hr

theorem latestFuture_replicate_closed {τ r : BC.Ty} {n : Nat} (hτ : τ.Closed) (hr : r.Closed) :
    (latestFuture τ (List.replicate n r)).Closed := by
  rcases List.mem_cons.mp (latestFuture_mem τ (List.replicate n r)) with he | hm
  · rw [he]
    exact hτ
  · rw [(List.mem_replicate.mp hm).2]
    exact hr

/-- The image facts and the exposure of the pass, for every value smaller than `v`.
    They are established by `Value.cyclicSnapshot_ordinaryBases`, by induction on the
    size of the value; well-formedness and representation of the pass consume them. -/
def Value.SnapSmaller (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (bases : SnapTable)
    (v : Value) : Prop :=
  ∀ (c : Value) (A : BC.LftSet) (hidden : Bool), sizeOf c < sizeOf v →
    c.WellFormed D Δ Γ A true → c.SnapshotBounds D Δ Γ A bases →
    CyclicRepr.OrdinaryBases D Δ Γ c (c.cyclicSnapshot bases hidden A) ∧
      (hidden = true → (c.cyclicSnapshot bases hidden A).Exposed)

theorem Value.SnapSmaller.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : SnapTable} {v c : Value} (hs : v.SnapSmaller D Δ Γ bases)
    (hlt : sizeOf c < sizeOf v) : c.SnapSmaller D Δ Γ bases :=
  fun d A hidden hd => hs d A hidden (Nat.lt_trans hd hlt)

theorem Value.SnapSmaller.child {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : SnapTable} {v c : Value} {e : PathElem} {A : BC.LftSet} {allow : Bool}
    (hs : v.SnapSmaller D Δ Γ bases) (hc : v.childAt e = some c)
    (hw : c.WellFormed D Δ Γ A allow) (hb : c.SnapshotBounds D Δ Γ A bases)
    (hidden : Bool) (hD : D.WellFormed := by assumption) :
    CyclicRepr.OrdinaryBases D Δ Γ c (c.cyclicSnapshot bases hidden A) ∧
      (hidden = true → (c.cyclicSnapshot bases hidden A).Exposed) :=
  hs c A hidden (Value.sizeOf_childAt hc) hw.to_allowDead hb

/-- The representation step of an activated reserved borrow, from the decrease of its
    payload. -/
theorem Value.cyclicSnapshot_repr_arb
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {bases : SnapTable} {α β : Option Lifetime} {p f : BC.Ty} {u : Value}
    (hidden : Bool) (hD : D.WellFormed)
    (hv : (Value.activatedResBorrow α p β f u).WellFormed D Δ Γ Α allow)
    (hw : (u.cyclicSnapshot bases hidden Α).WellFormed D Δ Γ Α allow)
    (hb : (Value.activatedResBorrow α p β f u).SnapshotBounds D Δ Γ Α bases)
    (hchild : CyclicRepr D Δ Γ u (u.cyclicSnapshot bases hidden Α))
    (hdec : BC.Subtype D Δ.toBC Γ Α (u.cyclicSnapshot bases hidden Α).toBC u.toBC) :
    CyclicRepr D Δ Γ (.activatedResBorrow α p β f u)
      ((Value.activatedResBorrow α p β f u).cyclicSnapshot bases hidden Α) := by
  have hctx := hb.ctx
  subst hctx
  rw [Value.cyclicSnapshot]
  refine ⟨rfl, ?_, hchild⟩
  cases hidden with
  | false => exact .refl
  | true =>
      cases β with
      | none => exact .refl
      | some β =>
          cases hc : (u.cyclicSnapshot bases true Α).toBC.borrowCurrent with
          | none =>
              simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, Option.map_none,
                Option.getD_none]
              exact .refl
          | some c =>
              simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, Option.map_some,
                Option.getD_some]
              have hsub := hdec.trans hv.2.2
              have htf := hsub.toTransFreeRec hD (hw.weak hD).toBCWF hw.toBC_closed
                ((hsub.closed_iff hD).mp hw.toBC_closed)
              obtain ⟨hcur, -⟩ := htf.borrowCurrent_idx
                (hb.ready (.base rfl rfl)) hc (BC.Ty.WellFormed.resBorrow_iff.mp hv.1).2.2.1
              have hhead := hv.1
              rw [BC.Ty.WellFormed.resBorrow_iff] at hhead
              have hcl := BC.Ty.ClosedIn.toLCv (A := [])
                (BC.Ty.WellFormed.closed _ (BC.Ty.borrowCurrent_wellFormed (hw.weak hD).toBCWF hc))
              exact hb.eraseLe _ _ _ hcur
                (BC.Ty.borrowCurrent_wellFormed (hw.weak hD).toBCWF hc)

/-- The pass keeps a well-formed folded ADT with hidden lifetimes well formed: its header is
    unchanged, and its fields are their snapshots, below them in BC (in `kill(Γ, ζ)` as well). -/
theorem Value.cyclicSnapshot_kept_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {T : String} {n : Nat} {xs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {cs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hidden : Bool) (hD : D.WellFormed) (hne : ηs ≠ [])
    (hv : (Value.adt T n false (some (xs, θ₀)) τs cs ηs ζ φ).WellFormed D Δ bases.ctx Α allow)
    (hnew : ∀ i (hi : i < cs.length),
      (cs[i].cyclicSnapshot bases hidden Α).WellFormed D Δ bases.ctx Α allow)
    (hrep : ∀ i (hi : i < cs.length),
      CyclicRepr D Δ bases.ctx cs[i] (cs[i].cyclicSnapshot bases hidden Α))
    (hord : ∀ i (hi : i < cs.length),
      CyclicRepr.OrdinaryBases D Δ bases.ctx cs[i] (cs[i].cyclicSnapshot bases hidden Α)) :
    ((Value.adt T n false (some (xs, θ₀)) τs cs ηs ζ φ).cyclicSnapshot bases hidden Α).WellFormed
      D Δ bases.ctx Α allow := by
  rw [Value.cyclicSnapshot_adt_kept bases hidden Α hne]
  obtain ⟨T_d, hT, hshape, hα, hτ, hn, hcons, hnc, hrest⟩ := hv
  refine ⟨T_d, hT, hshape, hα, hτ, hn, hcons, hnc, ?_⟩
  obtain ⟨hlen₀, hcomp₀, htyped₀, hcs, hhead⟩ := hrest
  refine ⟨by simpa only [Values.cyclicSnapshot_length] using hlen₀, ?_, ?_, ?_, hhead⟩
  · intro i hi hi'
    have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
    rw [Values.cyclicSnapshot_get bases hidden _ cs i hi₀]
    exact (hrep i hi₀).compatType hD (Values.WellFormed.get hcs i hi₀) (hnew i hi₀)
      (hcomp₀ i hi₀ hi')
  · intro hc i hi hi'
    have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
    rw [Values.cyclicSnapshot_get bases hidden _ cs i hi₀]
    exact (hrep i hi₀).hasType_lower (BC.Ctx.Le.kill_self _ ζ) (hord i hi₀)
      ((Values.WellFormed.get hcs i hi₀).weak hD) (htyped₀ hc i hi₀ hi')
  · apply Values.WellFormed.of_forall_get
    intro i hi
    have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
    rw [Values.cyclicSnapshot_get bases hidden _ cs i hi₀]
    exact hnew i hi₀

/-- `Value.cyclicSnapshot_kept_wellFormed` with the pass unfolded one step, for a folded ADT
    that is not a plain fold. -/
theorem Value.cyclicSnapshot_kept_wellFormed'
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {cs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hidden : Bool) (hD : D.WellFormed) (hsimple : ¬(ηs = [] ∧ ζ = none))
    (hv : (Value.adt T n cons αs τs cs ηs ζ φ).WellFormed D Δ bases.ctx Α allow)
    (hnew : ∀ i (hi : i < cs.length),
      (cs[i].cyclicSnapshot bases hidden Α).WellFormed D Δ bases.ctx Α allow)
    (hrep : ∀ i (hi : i < cs.length),
      CyclicRepr D Δ bases.ctx cs[i] (cs[i].cyclicSnapshot bases hidden Α))
    (hord : ∀ i (hi : i < cs.length),
      CyclicRepr.OrdinaryBases D Δ bases.ctx cs[i] (cs[i].cyclicSnapshot bases hidden Α)) :
    (Value.adt T n (cons || (hidden && (ηs.isEmpty || αs.isNone)))
      (if !cons && (hidden && (ηs.isEmpty || αs.isNone)) then none else αs) τs
      (bases.realizeFields (hidden && (ηs.isEmpty || αs.isNone)) Α T n cons αs τs
        (Values.cyclicSnapshot bases hidden Α cs))
      ηs (if !cons && (hidden && (ηs.isEmpty || αs.isNone)) then none else ζ)
      (if !cons && (hidden && (ηs.isEmpty || αs.isNone)) then false else φ)).WellFormed
      D Δ bases.ctx Α allow := by
  obtain ⟨rfl, hne, xs, rfl⟩ := Value.WellFormed.adt_kept hv hsimple
  have h := Value.cyclicSnapshot_kept_wellFormed hidden hD hne hv hnew hrep hord
  rw [Value.cyclicSnapshot_adt_kept bases hidden Α hne] at h
  have hE : ηs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp only [hE, Option.isNone_some, Bool.or_false, Bool.and_false, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  rwa [SnapTable.realizeFields_of_not _ _ (Or.inr (Or.inl rfl))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
mutual

/-- Frozen named regions keep their structural forget constraints even when
    the constraint's index differs from the region's local typing index. The
    forgettability is checked in a weakening `Γ_f` of the snapshot context in which the hidden
    lifetimes of `v` are live: the field context of a kept fold. -/
theorem Value.cyclicSnapshot_frozen_forgettable_at
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_f : BC.LftCtx}
    {Α Α_f : BC.LftSet} {allow inside : Bool} {v : Value}
    {bases : SnapTable} (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hw : (v.cyclicSnapshot bases hidden Α).WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ Α bases) (hs : v.SnapSmaller D Δ Γ bases)
    (hfr : v.Frozen Γ) (hΓf : BC.Ctx.Le Γ Γ_f) (hHL : v.HiddenLive Γ_f)
    (hf : Forgettable D Δ Γ_f Α_f inside v) :
    Forgettable D Δ Γ_f Α_f inside (v.cyclicSnapshot bases hidden Α) := by
  have hctx := hb.ctx
  subst hctx
  cases hf with
  | @ifThenElse _ Α_f inside source child s b τ_i_0 τ he hc ht =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .ifThenElse rfl
        (Value.cyclicSnapshot_frozen_forgettable_at hidden hD hv.1 hw.1
          (hb.subread (.ifThenElse rfl rfl (.base rfl rfl)))
          (hs.mono (Value.sizeOf_childAt (e := .ifThenElse) rfl)) hfr.1 hΓf hHL hc) ht
  | resLoan he hsub hf hfuture =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      rename_i c res vis ℓ α₀ β₀ α β p f ts
      have hbc := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .resLoan res ℓ α₀ α p c vis β₀ β f ts)
        (e := .loan) rfl
      have hrel := c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.1 hw.2.2.2.1 hbc (hs.mono hlt)
      have ho := (hs.child (e := .loan) rfl hv.2.2.2.1 hbc hidden).1
      have hsnap :
          BC.Subtype D Δ.toBC (Γ_f.killOpt α) ∅ (c.cyclicSnapshot bases hidden _).toBC p :=
        (((hrel.toBC_subtype_empty ho (hv.2.2.2.1.weak hD)).mono hΓf).mono
          (BC.Ctx.Le.kill_self Γ_f α)).trans hsub
      exact .resLoan rfl hsnap
        (Value.cyclicSnapshot_frozen_forgettable_at hidden hD hv.2.2.2.1 hw.2.2.2.1
            hbc (hs.mono hlt) hfr.2.2.2.2.1 hΓf hHL hf) hfuture
  | @resBorrow _ Α_f inside res_b v ℓ a₀ α b₀ β p f₀ f ts he hf =>
      subst v
      cases hidden with
      | false =>
          exact .resBorrow (res := res_b) (ℓ := ℓ) (α₀ := a₀) (α := α) (β₀ := b₀) (τ_f_0 := f₀)
            (by simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]) hf
      | true =>
          rw [Value.cyclicSnapshot] at hw ⊢
          refine .resBorrow rfl ?_
          simp only [↓reduceIte] at hw ⊢
          have hsub : BC.Subtype D Δ.toBC bases.ctx Α_f
              (.mutBorrow β f (latestFuture p (List.replicate ts.length (bases.bview ℓ))))
              (.mutBorrow β f (latestFuture p ts)) :=
            .mutBorrow rfl rfl (.refl) (.refl)
              (latestFuture_replicate_le (.refl) (hb.rb (.base rfl rfl)).2).of_empty_alpha
          have hwbc : (BC.Ty.mutBorrow β f
              (latestFuture p (List.replicate ts.length (bases.bview ℓ)))).WellFormed
                D Δ.toBC :=
            BC.Ty.WellFormed.mutBorrow_iff.mpr
              ⟨hw.2.2.2.2.2.1.symm, hw.2.2.2.2.2.2.2.2.1,
                latestFuture_bcWellFormed hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2,
                lftVar_LC_bind _ _⟩
          exact BC.Forgettable.of_subtype (hsub.mono hΓf) hf
  | cyclicResLoan he hf =>
      subst v
      exact .cyclicResLoan (by rw [Value.cyclicSnapshot]) hf
  | @cyclicResBorrow _ Α_f inside v ℓ Α_c β₀ β f₀ f p ts he hf =>
      subst v
      cases hidden with
      | false =>
          exact .cyclicResBorrow (ℓ := ℓ) (Α_c := Α_c) (β₀ := β₀) (τ_f_0 := f₀)
            (by simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]) hf
      | true =>
          rw [Value.cyclicSnapshot] at hw ⊢
          refine .cyclicResBorrow rfl ?_
          simp only [↓reduceIte] at hw ⊢
          have hsub : BC.Subtype D Δ.toBC bases.ctx Α_f
              (.mutBorrow β f (latestFuture p (List.replicate ts.length (bases.bview ℓ))))
              (.mutBorrow β f (latestFuture p ts)) :=
            .mutBorrow rfl rfl (.refl) (.refl)
              (latestFuture_replicate_le (.refl) (hb.crb (.base rfl rfl)).2).of_empty_alpha
          have hwbc : (BC.Ty.mutBorrow β f
              (latestFuture p (List.replicate ts.length (bases.bview ℓ)))).WellFormed
                D Δ.toBC := by
            simpa only [Value.toBC] using (hw.weak hD).toBCWF
          exact BC.Forgettable.of_subtype (hsub.mono hΓf) hf
  | @activatedResLoan _ Α_f inside v l α β p c f he htype hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hfl := Value.cyclicSnapshot_frozen_forgettable_at hidden hD hv.2.2.1 hw.2.2.1
        (hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2.2.1 hΓf hHL hf
      /- the snapshot rewrites only the future view, which Forgettable-ActivatedReservedLoan
         does not read -/
      exact .activatedResLoan rfl htype hfl
  | activatedResBorrow he htype hf =>
      subst v
      rename_i u α β p f
      have hbc := hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .activatedResBorrow α p β f u) (e := .loan) rfl
      rw [Value.cyclicSnapshot] at hw
      have hchild := u.cyclicSnapshot_repr_of hidden hD hv.2.1 hw.2.1 hbc (hs.mono hlt)
      have hrep := Value.cyclicSnapshot_repr_arb hidden hD hv hw.2.1 hb hchild
        (hchild.toBC_subtype (hs.child (e := .loan) rfl hv.2.1 hbc hidden).1 (hv.2.1.weak hD))
      rw [Value.cyclicSnapshot] at hrep ⊢
      refine .activatedResBorrow rfl ?_
        (Value.cyclicSnapshot_frozen_forgettable_at hidden hD hv.2.1 hw.2.1
          hbc (hs.mono hlt) hfr.2.2.1 hΓf hHL hf)
      have hwbc := (hw.weak hD).toBCWF
      simp only [Value.toBC] at hwbc
      exact BC.Forgettable.of_subtype
        (.resBorrow rfl rfl (.refl) (.refl) (BC.Subtype.of_empty_alpha (hrep.2.1.mono hΓf))
          (.refl)) htype
  | var heq hx =>
      subst v
      exact .var (by rw [Value.cyclicSnapshot]) hx
  | lit heq =>
      subst v
      exact .lit (by rw [Value.cyclicSnapshot])
  | fnPtr heq =>
      subst v
      exact .fnPtr (by rw [Value.cyclicSnapshot])
  | @tuple _ Α_f inside v vs heq hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      refine .tuple rfl ?_
      intro i hi
      have hi₀ : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
      rw [Values.cyclicSnapshot_get _ _ _ _ i hi₀]
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      exact Value.cyclicSnapshot_frozen_forgettable_at hidden hD (Values.WellFormed.get hv i hi₀)
        (by simpa only [Values.cyclicSnapshot_get bases hidden _ vs i hi₀] using
          Values.WellFormed.get hw i hi)
        (hb.subread_at
          (Read.fieldTuple rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
          (Value.alphaAt_fieldTuple hi₀))
        (hs.mono (Value.sizeOf_childAt (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi₀])))
        (Values.Frozen.get hfr i hi₀) hΓf
        (fun η hη => hHL η (Values.mem_hidden_of_getElem hi₀ hη)) (hf i hi₀)
  | @mutBorrow _ Α_f inside v c ℓ β₀ β τ_p_0 τ_p heq hsub hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hbc := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .mutBorrow ℓ β₀ β τ_p_0 τ_p c) (e := .deref) rfl
      have hrel := c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.1 hw.2.2.2.1 hbc (hs.mono hlt)
      exact .mutBorrow rfl
        ((((hrel.toBC_subtype_empty (hs.child (e := .deref) rfl hv.2.2.2.1 hbc hidden).1
          (hv.2.2.2.1.weak hD)).mono hΓf).mono
          (BC.Ctx.Le.kill_self Γ_f β)).trans hsub)
        (Value.cyclicSnapshot_frozen_forgettable_at hidden hD
          hv.2.2.2.1 hw.2.2.2.1 hbc (hs.mono hlt) hfr.2.2.2.2 hΓf hHL hf)
  | deadMutBorrow heq hf =>
      subst v
      exact .deadMutBorrow (by rw [Value.cyclicSnapshot]) hf
  | mutLoan heq hf =>
      subst v
      exact .mutLoan (by rw [Value.cyclicSnapshot]) hf
  | cyclicMutLoan heq hf =>
      subst v
      exact hfr.elim
  | cyclicMutBorrow heq hsub hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .cyclicMutBorrow rfl hsub
        (Value.cyclicSnapshot_frozen_forgettable_at true hD hv.2.2.2.1 hw.2.2.2.1
          (hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))
          (hs.mono (Value.sizeOf_childAt (e := .cycle) rfl)) hfr.2.2.2.2.2 hΓf hHL hf)
  | pinnedMutBorrow heq hsub hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .pinnedMutBorrow rfl hsub
        (Value.cyclicSnapshot_frozen_forgettable_at true hD hv.2.2.2.1 hw.2.2.2.1
          (hb.subread (Read.pinnedMutBorrow rfl rfl (.base rfl rfl)))
          (hs.mono (Value.sizeOf_childAt (e := .deref) rfl)) hfr.2.2.2.2 hΓf hHL hf)
  | virtualMutLoan heq hloan hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .virtualMutLoan rfl hloan (Value.cyclicSnapshot_frozen_forgettable_at hidden hD hv.1
        hw.1 (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2.2.1 hΓf hHL hf)
  | fakeMutLoan heq hi hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .fakeMutLoan rfl hi (Value.cyclicSnapshot_frozen_forgettable_at hidden hD hv hw
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2 hΓf hHL hf)
  | shrLoan heq hi hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .shrLoan rfl hi (Value.cyclicSnapshot_frozen_forgettable_at hidden hD hv.2 hw.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2 hΓf hHL hf)
  | shrBorrow heq =>
      subst v
      exact .shrBorrow (by rw [Value.cyclicSnapshot])
  | deadShrBorrow heq =>
      subst v
      exact .deadShrBorrow (by rw [Value.cyclicSnapshot])
  | box heq hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .box rfl (Value.cyclicSnapshot_frozen_forgettable_at hidden hD hv hw
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .deref) rfl)) hfr hΓf hHL hf)
  | @adt _ Α_f inside v T T_d n cons αs τs vs ηs ζ φ Γ_h heq hT hc hτ hn hlen hfold hΓh hf =>
      subst v
      cases ηs with
      | cons η ηs =>
          obtain ⟨rfl, hne, xs, rfl⟩ :=
            Value.WellFormed.adt_kept hv (fun h => List.cons_ne_nil η ηs h.1)
          rw [Value.cyclicSnapshot_adt_kept bases hidden Α hne]
          clear hw
          subst hΓh
          refine .adt rfl hT hc hτ hn
            (by simpa only [Values.cyclicSnapshot_length] using hlen) hfold rfl ?_
          intro i hi
          have hi₀ : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
          rw [Values.cyclicSnapshot_get _ _ _ _ i hi₀]
          have hbc := hb.subread_at
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
            (Value.alphaAt_fieldAdt hi₀)
          have hlt := Value.sizeOf_childAt (v := .adt T n false (some xs) τs vs (η :: ηs) ζ φ)
            (c := vs[i]) (e := .field i)
            (by simp only [Value.childAt, List.getElem?_eq_getElem hi₀])
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
          have hvi := (Values.WellFormed.get hv.adt_values i hi₀).to_allowDead
          have hwi := vs[i].cyclicSnapshot_wellFormed_of hidden hD hvi hbc (fun _ => rfl)
            (hs.mono hlt)
          have hC := BC.anchorConstraints_longer ζ (η :: ηs)
          exact Value.cyclicSnapshot_frozen_forgettable_at hidden hD hvi hwi hbc (hs.mono hlt)
            (Values.Frozen.get hfr.1 i hi₀)
            (BC.Ctx.Le.extend_anchor_of_live hΓf fun x hx => hHL x (List.mem_append_left _ hx))
            (fun x hx => (BC.LftCtx.mem_extend_live_iff_of_longer hC).mpr
              (Or.inl (hHL x (List.mem_append_right _ (Values.mem_hidden_of_getElem hi₀ hx)))))
            (hf i hi₀)
      | nil =>
          rw [Value.cyclicSnapshot] at hw ⊢
          simp only [List.isEmpty_nil, Bool.true_or, Bool.and_true] at hw ⊢
          have hnilGen : ∀ o : Option Lifetime,
              (o.toList.flatMap fun ζ => ([] : List Lifetime).map fun η =>
                (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = [] := by
            intro o
            cases o with
            | none => rfl
            | some _ => rfl
          rw [hΓh, hnilGen, BC.LftCtx.extend_nil_nil] at hf
          obtain ⟨Td, hd, hshape, -⟩ := id hw
          refine .adt rfl hT hshape hτ hn
            (by simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length]
              using hlen) ?_ (by rw [hnilGen, BC.LftCtx.extend_nil_nil]) ?_
          · intro hfalse
            obtain ⟨hor, hφ⟩ := hfalse
            obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hor
            subst hcons
            subst hhidden
            simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hφ ⊢
            exact hfold ⟨rfl, hφ⟩
          · intro i hi
            have hi₀ : i < vs.length := by
              simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
            have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
            have hwi := Values.WellFormed.get hw.adt_values i hi
            rw [SnapTable.realizeFields_getElem] at hwi ⊢
            rw [Values.cyclicSnapshot_get _ _ _ _ i hi₀] at hwi ⊢
            have hbc := hb.subread_at
              (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
              (Value.alphaAt_fieldAdt hi₀)
            have hlt := Value.sizeOf_childAt (v := .adt T n cons αs τs vs [] ζ φ) (c := vs[i])
              (e := .field i)
              (by simp only [Value.childAt, List.getElem?_eq_getElem hi₀])
            have hvi := Values.WellFormed.get hv.adt_values i hi₀
            have hwi' := vs[i].cyclicSnapshot_wellFormed_of hidden hD hvi.to_allowDead hbc
              (fun _ => rfl) (hs.mono hlt)
            have hfi := Value.cyclicSnapshot_frozen_forgettable_at hidden hD hvi.to_allowDead hwi'
              hbc (hs.mono hlt) (Values.Frozen.get hfr.1 i hi₀) hΓf
              (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hi₀ hη)))
              (hf i hi₀)
            have hrel := bases.realizeAt_realized hidden Α T n cons αs τs i
              (vs[i].cyclicSnapshot bases hidden Α)
            rw [hb.decls] at hrel
            exact hrel.forgettable hD hwi (hrel.allValid (hbc.snapshot_allValid hD _ _))
              (hwi'.weak hD)
              (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hi₀
                (by rwa [Value.hidden_cyclicSnapshot] at hη))))
              hfi
  | bot heq =>
      subst v
      exact .bot (by rw [Value.cyclicSnapshot])
  | @variants _ Α_f inside v T n τs vs V heq hf hbc =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hws : Values.WellFormed D Δ bases.ctx Α (Values.cyclicSnapshot bases hidden Α vs)
          allow := by
        cases hidden with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hw
            exact hw.2.2
        | true =>
            simp only [↓reduceIte] at hw
            exact hw.adt_values
      have hfs : ∀ i (hi : i < (Values.cyclicSnapshot bases hidden Α vs).length),
          Forgettable D Δ Γ_f Α_f inside (Values.cyclicSnapshot bases hidden Α vs)[i] := by
        intro i hi
        have hi₀ : i < vs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get _ _ _ _ i hi₀]
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        exact Value.cyclicSnapshot_frozen_forgettable_at hidden hD
          (Values.WellFormed.get hv.2.2 i hi₀)
          (by simpa only [Values.cyclicSnapshot_get bases hidden _ vs i hi₀] using
            Values.WellFormed.get hws i hi)
          (hb.subread_at
            (Read.fieldVariants rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
            (Value.alphaAt_fieldVariants hi₀))
          (hs.mono (Value.sizeOf_childAt (e := .field i)
            (by simp only [Value.childAt, List.getElem?_eq_getElem hi₀])))
          (Values.Frozen.get hfr.1 i hi₀) hΓf
          (fun η hη => hHL η (Values.mem_hidden_of_getElem hi₀ hη)) (hf i hi₀)
      cases hidden with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact .variants rfl hfs hbc
      | true =>
          simp only [↓reduceIte]
          obtain ⟨-, ⟨T_d, hT, hn, hbcV, hfields⟩, -⟩ := hv
          obtain ⟨-, ⟨T_d', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hbcV.toL
          obtain rfl := hT.unique hd'
          obtain ⟨hlen, -⟩ := hfields _ rfl
          refine .adt rfl hT (by simp) hτlen hn ?_ (fun hc => by cases hc.1)
            (BC.LftCtx.extend_nil_of_live (X := []) (fun _ hx => nomatch hx)).symm hfs
          simpa only [Values.cyclicSnapshot_length, BC.TypeDecl.fieldTypes, List.length_map,
            BC.Constructor.length_types] using hlen

termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Every local typing check of the snapshot is constructed from source W
    and the source table. The proof covers retained, named, and killed-context
    contracts, rather than assuming local W as a cyclic-step guard. The fields of an
    exposed abstract ADT are realized in permissive mode, hence the hidden mode
    requires it. -/
theorem Value.cyclicSnapshot_wellFormed_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ Γ Α allow) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hallow : hidden = true → allow = true) (hs : v.SnapSmaller D Δ Γ bases) :
    (v.cyclicSnapshot bases hidden Α).WellFormed D Δ Γ Α allow := by
  have hctx := hb.ctx
  subst hctx
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | ifThenElse s b child τ_i_0 τ =>
      have hbc := hb.subread (.ifThenElse rfl rfl (.base rfl rfl))
      have hc := child.cyclicSnapshot_wellFormed_of hidden hD hv.1 hbc hallow
        (hs.mono (Value.sizeOf_childAt (e := .ifThenElse) rfl))
      have he := snapshot_shape_of_wellFormed child hidden hD hv.1 hc hbc
      exact ⟨hc, hv.2.1, BC.Compat.ofShapeRec hc.toBC hv.2.1.toL (hc.weak hD).toBC_closed hv.2.1.closed
        (he.trans hv.2.2.1.toShape),
        hv.2.2.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      have hbc := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .resLoan res ℓ α₀ α p c vis β₀ β f ts)
        (e := .loan) rfl
      have hc := c.cyclicSnapshot_wellFormed_of hidden hD hv.2.2.2.1 hbc hallow (hs.mono hlt)
      have hr := c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.1 hc hbc (hs.mono hlt)
      have ho := (hs.child (e := .loan) rfl hv.2.2.2.1 hbc hidden).1
      refine ⟨hv.1, hv.2.1, hv.2.2.1, hc,
        hr.compatType hD hv.2.2.2.1 hc hv.2.2.2.2.1,
        hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, ?_, hv.2.2.2.2.2.2.2.2⟩
      intro he
      obtain ⟨hd, ht, hf⟩ := hv.2.2.2.2.2.2.2.1 he
      exact ⟨hd, (hr.toBC_subtype_empty ho (hv.2.2.2.1.weak hD)).trans ht,
        (hr.forgettable_lower hD ho hv.2.2.2.1 hc (hbc.snapshot_allValid hD _ _)
          (hbc.hiddenLive_cyclicSnapshot _ _) (hf.change_alpha_inside)).change_alpha_inside⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      cases hidden with
      | false => exact hv
      | true =>
          have hview := hb.rb (.base rfl rfl)
          have hwr := hview.1.wellFormed (Δ := Δ.toBC) hD hv.2.2.2.2.2.2.2.1
          have hwl := latestFuture_replicate_wellFormed (n := ts.length)
            hv.2.2.2.2.2.2.2.1.toL hwr.toL
          have hp := (latestFuture_replicate_le (.refl) hview.2).toCompatRec hD hwl
            (latestFuture_replicate_closed hv.2.2.2.2.2.2.2.1.closed hwr.closed)
          simp only [↓reduceIte]
          refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1,
            subtypeSequence.replicate_of (hview.1.sound hD hv.2.2.2.2.2.2.2.1) ts.length,
            hp.trans hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1,
            hv.2.2.2.2.2.2.2.2.1, ?_⟩
          intro τ hτ
          obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hτ
          exact hwr
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      cases hidden with
      | false => exact hv
      | true =>
          have hview := hb.crb (.base rfl rfl)
          have hwr := hview.1.wellFormed (Δ := Δ.toBC) hD hv.2.2.2.2.2.2.1
          have hwl := latestFuture_replicate_wellFormed (n := ts.length) hv.2.2.2.2.2.2.1.toL
            hwr.toL
          have hp := (latestFuture_replicate_le (.refl) hview.2).toCompatRec hD hwl
            (latestFuture_replicate_closed hv.2.2.2.2.2.2.1.closed hwr.closed)
          simp only [↓reduceIte]
          refine ⟨hv.1, hv.2.1, hv.2.2.1.trans hp.symm, hv.2.2.2.1,
            subtypeSequence.replicate_of (hview.1.sound hD hv.2.2.2.2.2.2.1) ts.length,
            hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, ?_⟩
          intro τ hτ
          obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hτ
          exact hwr
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      have hbc := hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .cyclicResLoan vis ℓ Α_c β₀ β f ts c)
        (e := .loan) rfl
      have hc := c.cyclicSnapshot_wellFormed_of true hD hv.2.2.2.1 hbc (fun _ => rfl)
        (hs.mono hlt)
      have hr := c.cyclicSnapshot_repr_of true hD hv.2.2.2.1 hc hbc (hs.mono hlt)
      exact ⟨hv.1, hv.2.1, hv.2.2.1, hc,
        hr.forgettable_lower_inside hD (hs.child (e := .loan) rfl hv.2.2.2.1 hbc true).1
          hv.2.2.2.1 hc (hbc.snapshot_allValid hD _ _) (hbc.hiddenLive_cyclicSnapshot _ _)
          hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  | activatedResLoan α p c β f l =>
      have hbc := hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .activatedResLoan α p c β f l) (e := .loan) rfl
      have hl := l.cyclicSnapshot_wellFormed_of hidden hD hv.2.2.1 hbc hallow (hs.mono hlt)
      have hr := l.cyclicSnapshot_repr_of hidden hD hv.2.2.1 hl hbc (hs.mono hlt)
      have ho := (hs.child (e := .loan) rfl hv.2.2.1 hbc hidden).1
      have hregular : (Value.activatedResLoan α p c β f
          (l.cyclicSnapshot bases hidden Α)).WellFormed D Δ bases.ctx Α allow :=
        ⟨hv.1, hv.2.1, hl, hr.hasType_lower (.refl _) ho (hv.2.2.1.weak hD) hv.2.2.2⟩
      cases hidden with
      | false => exact hregular
      | true =>
          cases β with
          | some β => exact hregular
          | none =>
              have hdec := hr.toBC_subtype (Α := Α) ho (hv.2.2.1.weak hD)
              have hf : BC.Subtype D Δ.toBC bases.ctx Α (l.cyclicSnapshot bases true Α).toBC f :=
                BC.SubtypeM.trans (BC.SubtypeM.trans hdec hv.2.2.2) (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl)
                    (.refl))
              exact Value.materialize_activatedResLoan hD hv hl
                ((hb.erase _ _ _).sound hD (hl.weak hD).toBCWF)
                (hb.eraseLe _ _ _ hf (hl.weak hD).toBCWF)
  | activatedResBorrow α p β f b =>
      have hbc := hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .activatedResBorrow α p β f b) (e := .loan) rfl
      have hb' := b.cyclicSnapshot_wellFormed_of hidden hD hv.2.1 hbc hallow (hs.mono hlt)
      have hr := b.cyclicSnapshot_repr_of hidden hD hv.2.1 hb' hbc (hs.mono hlt)
      have hdec := hr.toBC_subtype (Α := Α) (hs.child (e := .loan) rfl hv.2.1 hbc hidden).1
        (hv.2.1.weak hD)
      cases hidden with
      | false => exact ⟨hv.1, hb', hdec.trans hv.2.2⟩
      | true =>
          cases β with
          | none => exact ⟨hv.1, hb', hdec.trans hv.2.2⟩
          | some β =>
              cases hproj : (b.cyclicSnapshot bases true Α).toBC.borrowCurrent with
              | none =>
                  simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, hproj,
                    Option.map_none, Option.getD_none]
                  exact ⟨hv.1, hb', hdec.trans hv.2.2⟩
              | some c =>
                  have hsub := hdec.trans hv.2.2
                  have htf := hsub.toTransFreeRec hD (hb'.weak hD).toBCWF hb'.toBC_closed
                    ((hsub.closed_iff hD).mp hb'.toBC_closed)
                  obtain ⟨hcur, hrep⟩ := htf.borrowCurrent_idx
                    (hb.ready (.base rfl rfl)) hproj
                    (BC.Ty.WellFormed.resBorrow_iff.mp hv.1).2.2.1
                  have he := hb.erase
                    ((b.cyclicSnapshot bases true Α).toBC.currentIdx bases.ctx Α) c p
                  have hhead := hv.toBC
                  simp only [Value.toBC, BC.Ty.WellFormedL] at hhead
                  have hcW := BC.Ty.borrowCurrent_wellFormed (hb'.weak hD).toBCWF hproj
                  have hpw := (he.wellFormed hD hcW).toL
                  have hcl := BC.Ty.ClosedIn.toLCv (A := []) (BC.Ty.WellFormed.closed _ hcW)
                  have hpc := ((hb.eraseLe _ _ _ hcur hcW).toCompatRec
                    hD hpw (he.lc hD (by lcv_close))).trans hhead.1
                  simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, hproj,
                    Option.map_some, Option.getD_some]
                  refine ⟨?_, hb', hrep _ (he.sound hD hcW)⟩
                  have hh := BC.Ty.WellFormed.resBorrow_iff.mp hv.1
                  have hpw' : BC.Ty.WellFormed D Δ.toBC
                      (bases.erase ((b.cyclicSnapshot bases true Α).toBC.currentIdx bases.ctx Α)
                        c p) := by
                    exact hpc.wf_bwd hD hh.2.2.1
                  exact BC.Ty.WellFormed.resBorrow_iff.mpr
                    ⟨hpc, hpw', hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2⟩
  | lit l | mutLoan vis ℓ α₀ α τ_f τs | fnPtr => exact hv
  | var name c =>
      obtain ⟨τ, hτ, hc, ht, hf, hwτ, hforget, hcopy⟩ := hv
      have hbc := hb.subread (Read.var rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .var name c) (e := .var) rfl
      have hc' := c.cyclicSnapshot_wellFormed_of hidden hD hc hbc (fun _ => rfl) (hs.mono hlt)
      have hr := c.cyclicSnapshot_repr_of hidden hD hc hc' hbc (hs.mono hlt)
      have ho := (hs.child (e := .var) rfl hc hbc hidden).1
      refine ⟨τ, hτ, hc', hr.hasType_lower (.refl _) ho (hc.weak hD) ht,
        c.cyclicSnapshot_frozen bases hidden _ (hbc.viewsFrozen hD) hf, hwτ, ?_, hcopy⟩
      intro hi
      exact Value.cyclicSnapshot_frozen_forgettable_at hidden hD hc hc' hbc (hs.mono hlt) hf
        (BC.Ctx.Le.refl _) hbc.hiddenLive (hforget hi)
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hv
      | true => exact ⟨hv.1, .refl, hv.2.2.1, hv.2.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      have hwBase := (hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)).1
      have hview := (hb.cmlView (.base rfl rfl)).1
      have hwBase' : (bases ℓ).WellFormed D Δ.toBC := hwBase
      have hwl := hview.wellFormed (Δ := Δ.toBC) hD hwBase'
      refine ⟨hv.1, hv.2.1, subtypeSequence.replicate_of (hview.sound hD hwBase') τs.length,
        hwBase', ?_⟩
      intro σ hσ
      obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hσ
      exact hwl
  | box c =>
      exact c.cyclicSnapshot_wellFormed_of hidden hD hv
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl))) hallow
        (hs.mono (Value.sizeOf_childAt (e := .deref) rfl))
  | mutBorrow ℓ α₀ α τ_0 τ c =>
      have hbc := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .mutBorrow ℓ α₀ α τ_0 τ c) (e := .deref) rfl
      have hc := c.cyclicSnapshot_wellFormed_of hidden hD hv.2.2.2.1 hbc hallow (hs.mono hlt)
      have hr := c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.1 hc hbc (hs.mono hlt)
      exact ⟨hv.1, hr.compatType hD hv.2.2.2.1 hc hv.2.1, hv.2.2.1, hc, hv.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      have hbc := hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c)
        (e := .cycle) rfl
      have hc := c.cyclicSnapshot_wellFormed_of true hD hv.2.2.2.1 hbc (fun _ => rfl)
        (hs.mono hlt)
      have hr := c.cyclicSnapshot_repr_of true hD hv.2.2.2.1 hc hbc (hs.mono hlt)
      have ht : HasType D Δ bases.ctx ∅ (c.cyclicSnapshot bases true Α_c) τ_c :=
        (hr.toBC_subtype_empty (hs.child (e := .cycle) rfl hv.2.2.2.1 hbc true).1
          (hv.2.2.2.1.weak hD)).trans hv.2.2.1
      exact ⟨hv.1, hv.2.1, ht, hc, hv.2.2.2.2⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
      have hbc := hb.subread (Read.pinnedMutBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c)
        (e := .deref) rfl
      have hc := c.cyclicSnapshot_wellFormed_of true hD hv.2.2.2.1 hbc (fun _ => rfl)
        (hs.mono hlt)
      have hr := c.cyclicSnapshot_repr_of true hD hv.2.2.2.1 hc hbc (hs.mono hlt)
      have ht : HasType D Δ bases.ctx ∅
          (c.cyclicSnapshot bases true (BC.LftSet.filterLe bases.ctx (some α₀) Α)) τ_c :=
        (hr.toBC_subtype_empty (hs.child (e := .deref) rfl hv.2.2.2.1 hbc true).1
          (hv.2.2.2.1.weak hD)).trans hv.2.2.1
      exact ⟨hv.1, hv.2.1, ht, hc, hv.2.2.2.2⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      have hbc := hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .virtualMutLoan α₀ α c τ_f τs) (e := .loan) rfl
      have hc := c.cyclicSnapshot_wellFormed_of hidden hD hv.1 hbc hallow (hs.mono hlt)
      have hr := c.cyclicSnapshot_repr_of hidden hD hv.1 hc hbc (hs.mono hlt)
      have ho := (hs.child (e := .loan) rfl hv.1 hbc hidden).1
      have ht := hr.hasType_lower (BC.Ctx.Le.kill_self bases.ctx (some α₀)) ho (hv.1.weak hD)
        hv.2.2.1
      have hf : Forgettable D Δ bases.ctx Α true c :=
        hv.2.2.2.2.1.change_alpha_inside
      have hf' := hr.forgettable_lower hD ho hv.1 hc (hbc.snapshot_allValid hD _ _)
        (hbc.hiddenLive_cyclicSnapshot _ _) hf
      exact ⟨hc, hv.2.1, ht, hv.2.2.2.1,
        hf'.change_alpha_inside, hv.2.2.2.2.2⟩
  | fakeMutLoan α c =>
      exact c.cyclicSnapshot_wellFormed_of hidden hD hv
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hallow
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl))
  | shrLoan vis ℓ α c =>
      exact ⟨hv.1, c.cyclicSnapshot_wellFormed_of hidden hD hv.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl))) hallow
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl))⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hv
      | some c =>
          have hbc := hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl))
          have hlt := Value.sizeOf_childAt
            (v := .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)) (e := .bot) rfl
          have hwi := hv.2.2.2.2.2.2.2.2.2
          have hc := c.cyclicSnapshot_wellFormed_of hidden hD hwi hbc hallow (hs.mono hlt)
          have hr := c.cyclicSnapshot_repr_of hidden hD hwi hc hbc (hs.mono hlt)
          exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
            hv.2.2.2.2.2.2.1,
            hr.forgettable_lower hD (hs.child (e := .bot) rfl hwi hbc hidden).1
              hwi hc (hbc.snapshot_allValid hD _ _)
              (hbc.hiddenLive_cyclicSnapshot _ _) hv.2.2.2.2.2.2.2.1,
            hr.compatType hD hwi hc hv.2.2.2.2.2.2.2.2.1, hc⟩
  | deadShrBorrow α τ₀ τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hv
      | some c =>
          have hbc := hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl))
          have hlt := Value.sizeOf_childAt
            (v := .deadShrBorrow α τ₀ τ (some c)) (e := .bot) rfl
          have hwi := hv.2.2.2.2.2.2
          have hc := c.cyclicSnapshot_wellFormed_of hidden hD hwi hbc hallow (hs.mono hlt)
          have hr := c.cyclicSnapshot_repr_of hidden hD hwi hc hbc (hs.mono hlt)
          exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1,
            hr.forgettable_lower hD (hs.child (e := .bot) rfl hwi hbc hidden).1
              hwi hc (hbc.snapshot_allValid hD _ _)
              (hbc.hiddenLive_cyclicSnapshot _ _) hv.2.2.2.2.1,
            hr.compatType hD hwi hc hv.2.2.2.2.2.1, hc⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact hv
      | some c =>
          have hbc := hb.subread (Read.bot rfl rfl (.base rfl rfl))
          have hlt := Value.sizeOf_childAt (v := .bot (some c) τ) (e := .bot) rfl
          have hc := c.cyclicSnapshot_wellFormed_of hidden hD hv.2.2.1 hbc hallow (hs.mono hlt)
          have hr := c.cyclicSnapshot_repr_of hidden hD hv.2.2.1 hc hbc (hs.mono hlt)
          exact ⟨hr.forgettable_lower hD (hs.child (e := .bot) rfl hv.2.2.1 hbc hidden).1
              hv.2.2.1 hc (hbc.snapshot_allValid hD _ _) (hbc.hiddenLive_cyclicSnapshot _ _) hv.1,
            hr.compatType hD hv.2.2.1 hc hv.2.1, hc, hv.2.2.2⟩
  | tuple cs =>
      apply Values.snapshot_wellFormed
      intro i hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      exact cs[i].cyclicSnapshot_wellFormed_of hidden hD (Values.WellFormed.get hv i hi)
        (hb.subread_at
          (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
          (Value.alphaAt_fieldTuple hi)) hallow
        (hs.mono (Value.sizeOf_childAt (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi])))
  | adt T n cons αs τs cs ηs ζ φ =>
      dsimp only
      by_cases hsimple : ηs = [] ∧ ζ = none
      case neg =>
        have hlt : ∀ i (hi : i < cs.length),
            sizeOf cs[i] < sizeOf (Value.adt T n cons αs τs cs ηs ζ φ) :=
          fun i hi => Value.sizeOf_childAt (e := .field i)
            (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
        have hbcs : ∀ i (hi : i < cs.length), cs[i].SnapshotBounds D Δ bases.ctx Α bases :=
          fun i hi => hb.subread_at
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
            (Value.alphaAt_fieldAdt hi)
        have hcs := hv.adt_values
        have hnew : ∀ i (hi : i < cs.length),
            (cs[i].cyclicSnapshot bases hidden Α).WellFormed D Δ bases.ctx Α allow :=
          fun i hi => by
            have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            exact cs[i].cyclicSnapshot_wellFormed_of hidden hD (Values.WellFormed.get hcs i hi)
              (hbcs i hi) hallow (hs.mono (hlt i hi))
        exact Value.cyclicSnapshot_kept_wellFormed' hidden hD hsimple hv hnew
          (fun i hi => by
            have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            exact cs[i].cyclicSnapshot_repr_of hidden hD (Values.WellFormed.get hcs i hi)
              (hnew i hi) (hbcs i hi) (hs.mono (hlt i hi)))
          (fun i hi => (hs.child (e := .field i)
            (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
            (Values.WellFormed.get hcs i hi) (hbcs i hi) hidden).1)
      obtain ⟨rfl, rfl⟩ := hsimple
      simp only [List.isEmpty_nil, Bool.true_or, Bool.and_true]
      obtain ⟨T_d, hT, hshape, hα, hτ, hn, hcons, hnc, hrest⟩ := hv
      have hτfSrc : T_d.fieldTypesExists n
          (if cons = true then List.replicate T_d.lifetimes.length none
            else (αs.map Prod.fst).getD []) τs
          (if cons = true then List.replicate (T_d.ctorExists n).length none
            else ([] : List Lifetime).map some) =
          T_d.fieldTypes n ((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)) τs := by
        cases cons with
        | true =>
            have hnone : αs = none := hshape.mp rfl
            subst hnone
            simp only [↓reduceIte, Option.map_none, Option.getD_none]
            exact BC.TypeDecl.fieldTypesExists_replicate_none T_d n _ τs _
        | false =>
            obtain ⟨xs, rfl⟩ : ∃ xs, αs = some xs :=
              Option.ne_none_iff_exists'.mp (fun h => absurd (hshape.mpr h) (by simp))
            simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
              List.map_nil]
            exact BC.TypeDecl.fieldTypesExists_replicate_none T_d n _ τs 0
      obtain ⟨hlen₀, hcomp₀, htyped₀, hcs, hhead⟩ := hrest
      rw [hτfSrc] at hlen₀ hcomp₀ htyped₀
      have hfields : ∀ τf,
          T_d.fieldTypes n ((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)) τs = τf →
          cs.length = τf.length ∧
          (∀ k (hk : k < cs.length) (hk' : k < τf.length), CompatType D cs[k] τf[k]) ∧
          (cons = false → ∀ k (hk : k < cs.length) (hk' : k < τf.length),
            HasType D Δ bases.ctx Α cs[k] τf[k]) := by
        rintro τf rfl
        exact ⟨hlen₀, hcomp₀, htyped₀⟩
      have hlt : ∀ i (hi : i < cs.length), sizeOf cs[i] < sizeOf (Value.adt T n cons αs τs cs [] none φ) :=
        fun i hi => Value.sizeOf_childAt (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
      have hbcs : ∀ i (hi : i < cs.length), cs[i].SnapshotBounds D Δ bases.ctx Α bases :=
        fun i hi => hb.subread_at
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
          (Value.alphaAt_fieldAdt hi)
      have hnew : ∀ i (hi : i < cs.length),
          (cs[i].cyclicSnapshot bases hidden Α).WellFormed D Δ bases.ctx Α allow :=
        fun i hi => by
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          exact cs[i].cyclicSnapshot_wellFormed_of hidden hD (Values.WellFormed.get hcs i hi)
            (hbcs i hi) hallow (hs.mono (hlt i hi))
      have hrep : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ bases.ctx cs[i] (cs[i].cyclicSnapshot bases hidden Α) :=
        fun i hi => by
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          exact cs[i].cyclicSnapshot_repr_of hidden hD (Values.WellFormed.get hcs i hi)
            (hnew i hi) (hbcs i hi) (hs.mono (hlt i hi))
      have hshape' : (cons || hidden) = true ↔
          (if !cons && hidden then none else αs) = none := by
        cases cons with
        | true => simpa using hshape
        | false =>
            cases hidden with
            | false => simpa using hshape
            | true => simp
      have holdHeader :
          (BC.Ty.adt T (((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)).map
            BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
        BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by
          cases αs with
          | none => simp
          | some xs =>
              obtain ⟨xs, θ⟩ := xs
              simpa using (hα xs θ rfl).1.symm, hτ.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
      have hnewHeader :
          (BC.Ty.adt T ((((if !cons && hidden then none else αs).map Prod.fst).getD
            (List.replicate T_d.lifetimes.length none)).map BC.LftVar.ofOpt) τs).WellFormedL
            D Δ.toBC := by
        split
        · exact BC.Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by simp, hτ.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
        · exact holdHeader
      obtain ⟨hlen, hcomp, htyped⟩ := hfields _ rfl
      have hlenf :
          (T_d.fieldTypes n ((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)) τs).length =
          (T_d.fieldTypes n (((if !cons && hidden then none else αs).map Prod.fst).getD
            (List.replicate T_d.lifetimes.length none)) τs).length := by
        simp only [BC.TypeDecl.fieldTypes, List.length_map]
      /- The realized field `i`: well formed, and below the declared field type. -/
      have hreal : ∀ i (hi : i < cs.length),
          (bases.realizeAt hidden Α T n cons αs τs i
              (cs[i].cyclicSnapshot bases hidden Α)).WellFormed D Δ bases.ctx Α allow ∧
            BC.Compat D (bases.realizeAt hidden Α T n cons αs τs i
              (cs[i].cyclicSnapshot bases hidden Α)).toBC
              (T_d.fieldTypes n ((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)) τs)[i]! := by
        intro i hi
        have hi' : i < (T_d.fieldTypes n ((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none))
            τs).length := by omega
        rw [getElem!_pos _ i hi']
        have hwi := Values.WellFormed.get hcs i hi
        have hcompi := (hrep i hi).compatType hD hwi (hnew i hi) (hcomp i hi hi')
        cases cons with
        | true => exact ⟨hnew i hi, hcompi⟩
        | false =>
            cases hidden with
            | false => exact ⟨hnew i hi, hcompi⟩
            | true =>
                cases αs with
                | none => exact absurd (hshape.mpr rfl) (by simp)
                | some αs =>
                    have hallow' := hallow rfl
                    subst hallow'
                    simp only [SnapTable.realizeAt]
                    have ho := (hs.child (e := .field i)
                      (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
                      hwi (hbcs i hi) true)
                    have hlv := hb.live
                    obtain ⟨hle, hwr⟩ := hb.realizeLe hT
                      (List.getElem?_eq_getElem hi') (hnew i hi) (ho.2 rfl)
                      (fun η hη => (hbcs i hi).hiddenLive η
                        (by rwa [Value.hidden_cyclicSnapshot] at hη))
                      (((hrep i hi).toBC_subtype ho.1 (hwi.weak hD)).trans (htyped rfl i hi hi'))
                      (Value.toBC_LCv (hnew i hi))
                      (BC.TypeDecl.fieldTypes_LCv hD hT
                        (BC.Tys.LCv_iff.mpr fun τ h =>
                          BC.Ty.ClosedIn.toLCv (BC.Ty.WellFormed.closed _ (hhead τ h))) i hi')
                    exact ⟨hwr, hle.toCompatRec hD hwr.toBC⟩
      have hcons' : (cons || hidden) = true →
          ([] : List Lifetime) = [] ∧
            (if (!cons && hidden) = true then (none : Option Lifetime) else none) = none ∧
            (if (!cons && hidden) = true then false else φ) = false := by
        intro hor
        refine ⟨rfl, ite_self _, ?_⟩
        cases cons with
        | true => exact (hcons rfl).2.2
        | false =>
            cases hidden with
            | true => rfl
            | false => cases hor
      have hnc' : (cons || hidden) = false →
          ([] : List Lifetime).length = (T_d.ctorExists n).length ∧ ([] : List Lifetime).Nodup ∧
            ((if (!cons && hidden) = true then (none : Option Lifetime) else none) ≠ none →
              ([] : List Lifetime) ≠ []) := by
        intro hor
        obtain ⟨hlenη, hnd, -⟩ := hnc (Bool.or_eq_false_iff.mp hor).1
        exact ⟨hlenη, hnd, fun h => (h (ite_self _)).elim⟩
      have hτfNew : T_d.fieldTypesExists n
          (if (cons || hidden) = true then List.replicate T_d.lifetimes.length none
            else ((if (!cons && hidden) = true then none else αs).map Prod.fst).getD []) τs
          (if (cons || hidden) = true then List.replicate (T_d.ctorExists n).length none
            else ([] : List Lifetime).map some) =
          T_d.fieldTypes n (((if !cons && hidden then none else αs).map Prod.fst).getD
            (List.replicate T_d.lifetimes.length none)) τs := by
        cases cons with
        | true =>
            have hnone : αs = none := hshape.mp rfl
            subst hnone
            simp only [Bool.true_or, ↓reduceIte, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, Option.map_none, Option.getD_none]
            exact BC.TypeDecl.fieldTypesExists_replicate_none T_d n _ τs _
        | false =>
            cases hidden with
            | true =>
                simp only [Bool.or_true, ↓reduceIte, Bool.not_false, Bool.and_self,
                  Option.map_none, Option.getD_none]
                exact BC.TypeDecl.fieldTypesExists_replicate_none T_d n _ τs _
            | false =>
                obtain ⟨xs, rfl⟩ : ∃ xs, αs = some xs :=
                  Option.ne_none_iff_exists'.mp (fun h => absurd (hshape.mpr h) (by simp))
                simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  Bool.and_false, Option.map_some, Option.getD_some, List.map_nil]
                exact BC.TypeDecl.fieldTypesExists_replicate_none T_d n _ τs 0
      refine ⟨T_d, hT, hshape', fun xs θ hx => ?_, hτ, hn, hcons', hnc', ?_⟩
      · split at hx
        · cases hx
        · exact hα xs θ hx
      intro αs' γs' τf'
      have hτf' : τf' = T_d.fieldTypes n (((if !cons && hidden then none else αs).map Prod.fst).getD
          (List.replicate T_d.lifetimes.length none)) τs := hτfNew
      rw [hτf']
      refine ⟨?_, ?_, ?_, ?_, hhead⟩
      · simp only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length,
            hlen, hlenf]
      · intro i hi hi'
        have hi₀ : i < cs.length := by
          simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
        have hi₁ : i < (T_d.fieldTypes n ((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none))
            τs).length := by omega
        rw [SnapTable.realizeFields_getElem]
        rw [Values.cyclicSnapshot_get bases hidden _ cs i hi₀]
        have h := (hreal i hi₀).2
        rw [getElem!_pos _ i hi₁] at h
        exact BC.Compat.trans h
          (BC.TypeDecl.fieldTypes_compatRec hD hT holdHeader hnewHeader rfl
            (fun τ h => (hhead τ h).closed) (fun τ h => (hhead τ h).closed) i hi₁ hi')
      · intro hfalse
        obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
        subst hidden
        subst hcons
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, BC.LftCtx.killOpt]
        intro i hi hi'
        have hi₀ : i < cs.length := by
          simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
        rw [SnapTable.realizeFields_getElem]
        simp only [SnapTable.realizeAt]
        rw [Values.cyclicSnapshot_get bases false _ cs i hi₀]
        have hwi := Values.WellFormed.get hcs i hi₀
        exact (hrep i hi₀).hasType_lower (.refl _)
          (hs.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi₀])
            hwi (hbcs i hi₀) false).1
          (hwi.weak hD) (htyped rfl i hi₀ hi')
      · apply Values.WellFormed.of_forall_get
        intro i hi
        have hi₀ : i < cs.length := by
          simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
        rw [SnapTable.realizeFields_getElem]
        rw [Values.cyclicSnapshot_get bases hidden _ cs i hi₀]
        exact (hreal i hi₀).1
  | variants T n τs cs V =>
      dsimp only
      obtain ⟨hnone, ⟨T_d, hT, hn, hbcV, hfields⟩, hcs⟩ := hv
      have hlt : ∀ i (hi : i < cs.length), sizeOf cs[i] < sizeOf (Value.variants T n τs cs V) :=
        fun i hi => Value.sizeOf_childAt (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
      have hbcs : ∀ i (hi : i < cs.length), cs[i].SnapshotBounds D Δ bases.ctx Α bases :=
        fun i hi => hb.subread_at
          (Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
          (Value.alphaAt_fieldVariants hi)
      have hnew : ∀ i (hi : i < cs.length),
          (cs[i].cyclicSnapshot bases hidden Α).WellFormed D Δ bases.ctx Α allow :=
        fun i hi => by
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          exact cs[i].cyclicSnapshot_wellFormed_of hidden hD (Values.WellFormed.get hcs i hi)
            (hbcs i hi) hallow (hs.mono (hlt i hi))
      have hrep : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ bases.ctx cs[i] (cs[i].cyclicSnapshot bases hidden Α) :=
        fun i hi => by
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          exact cs[i].cyclicSnapshot_repr_of hidden hD (Values.WellFormed.get hcs i hi)
            (hnew i hi) (hbcs i hi) (hs.mono (hlt i hi))
      obtain ⟨hlen, hcomp⟩ := hfields _ rfl
      have hcomp' : ∀ i (hi : i < (Values.cyclicSnapshot bases hidden Α cs).length)
          (hi' : i < (T_d.fieldTypes n T_d.emptyLftArgs τs).length),
          CompatType D (Values.cyclicSnapshot bases hidden Α cs)[i]
            (T_d.fieldTypes n T_d.emptyLftArgs τs)[i] := by
        intro i hi hi'
        have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
        rw [Values.cyclicSnapshot_get bases hidden _ cs i hi₀]
        exact (hrep i hi₀).compatType hD (Values.WellFormed.get hcs i hi₀) (hnew i hi₀)
          (hcomp i hi₀ hi')
      have hlen' : (Values.cyclicSnapshot bases hidden Α cs).length =
          (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by
        simp only [Values.cyclicSnapshot_length, hlen]
      cases hidden with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨hnone, ⟨T_d, hT, hn, hbcV, ?_⟩, Values.snapshot_wellFormed cs hnew⟩
          rintro τf rfl
          exact ⟨hlen', hcomp'⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨-, ⟨T_d', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hbcV.toL
          obtain rfl := hT.unique hd'
          have hft : T_d.fieldTypesExists n (List.replicate T_d.lifetimes.length none) τs
              (List.replicate (T_d.ctorExists n).length none) =
                T_d.fieldTypes n T_d.emptyLftArgs τs :=
            BC.TypeDecl.fieldTypesExists_replicate_none T_d n _ τs _
          refine ⟨T_d, hT, by simp, by simp, hτlen.symm, hn, fun _ => ⟨rfl, rfl, rfl⟩, by simp, ?_,
            ?_, by simp, Values.snapshot_wellFormed cs hnew, fun t ht => hbcV.variants_inv.1 t ht⟩
          · simp only [↓reduceIte, hft]
            exact hlen'
          · simp only [↓reduceIte, hft]
            exact hcomp'

termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Recover representation from source bounds and the constructed local
    target WF. Whole-binding checks and same-target cyclic pairs remain separate. -/
theorem Value.cyclicSnapshot_repr_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool}
    {bases : SnapTable} (v : Value) (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hw : (v.cyclicSnapshot bases hidden Α).WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ Α bases) (hs : v.SnapSmaller D Δ Γ bases) :
    CyclicRepr D Δ Γ v (v.cyclicSnapshot bases hidden Α) := by
  have hctx := hb.ctx
  subst hctx
  rw [Value.cyclicSnapshot.eq_def] at hw ⊢
  cases v with
  | ifThenElse s b c τ_i_0 τ =>
      exact ⟨rfl, rfl, rfl, ⟨∅, .refl⟩, c.cyclicSnapshot_repr_of hidden hD hv.1 hw.1
        (hb.subread (.ifThenElse rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .ifThenElse) rfl))⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      exact ⟨rfl, ViewExt.refl, c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.1 hw.2.2.2.1
        (hb.subread (Read.resLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl))⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      cases hidden with
      | false => exact ⟨rfl, ts, List.forall₂_sharedSubtype_refl ts, ViewExt.refl⟩
      | true =>
          refine ⟨rfl, _, ?_, ViewExt.refl⟩
          have hview := (hb.rb (.base rfl rfl)).1.shared hD hv.2.2.2.2.2.2.2.1 bases.ctx
          have hbelow : ∀ τ ∈ ts, BC.SharedSubtype D Δ.toBC bases.ctx (bases.bview ℓ) τ :=
            fun τ hτ => BC.SubtypeM.trans hview
              ((hv.2.2.2.2.1.mem_subtype (.tail _ hτ)).toSharedRec)
          clear hv hw hb hview hs
          induction ts with
          | nil => exact .nil
          | cons τ ts ih =>
              exact .cons (hbelow τ (by simp))
                (ih (fun σ hσ => hbelow σ (by simp [hσ])))
  | activatedResLoan α p c β f v =>
      have hbc := hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .activatedResLoan α p c β f v) (e := .loan) rfl
      have hchild := v.cyclicSnapshot_repr_of hidden hD hv.2.2.1 hw.2.2.1 hbc (hs.mono hlt)
      refine ⟨rfl, ?_, hchild⟩
      cases hidden with
      | false => exact .inl rfl
      | true =>
          cases β with
          | none =>
              have hdec := hchild.toBC_subtype (Α := Α)
                (hs.child (e := .loan) rfl hv.2.2.1 hbc true).1 (hv.2.2.1.weak hD)
              have hf : BC.Subtype D Δ.toBC bases.ctx Α
                  (v.cyclicSnapshot bases true Α).toBC f :=
                BC.SubtypeM.trans (BC.SubtypeM.trans hdec hv.2.2.2) (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl)
                    (.refl))
              exact .inr (hb.eraseLe _ _ _ hf (hw.2.2.1.weak hD).toBCWF)
          | some β => exact .inl rfl
  | activatedResBorrow α p β f v =>
      have hbc := hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .activatedResBorrow α p β f v) (e := .loan) rfl
      have hchild := v.cyclicSnapshot_repr_of hidden hD hv.2.1 hw.2.1 hbc (hs.mono hlt)
      have h := Value.cyclicSnapshot_repr_arb hidden hD hv hw.2.1 hb hchild
        (hchild.toBC_subtype (hs.child (e := .loan) rfl hv.2.1 hbc hidden).1 (hv.2.1.weak hD))
      rw [Value.cyclicSnapshot] at h
      exact h
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      exact ⟨rfl, ViewExt.refl, c.cyclicSnapshot_repr_of true hD hv.2.2.2.1 hw.2.2.2.1
        (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl))⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      cases hidden with
      | false => exact ⟨rfl, .refl, ts, List.forall₂_sharedSubtype_refl ts, ViewExt.refl⟩
      | true =>
          refine ⟨rfl, .refl, _, ?_, ViewExt.refl⟩
          have hview := (hb.crb (.base rfl rfl)).1.shared hD hv.2.2.2.2.2.2.1 bases.ctx
          have hbelow : ∀ τ ∈ ts, BC.SharedSubtype D Δ.toBC bases.ctx (bases.bview ℓ) τ :=
            fun τ hτ => BC.SubtypeM.trans hview
              ((hv.2.2.2.2.1.mem_subtype (.tail _ hτ)).toSharedRec)
          clear hv hw hb hview hs
          induction ts with
          | nil => exact .nil
          | cons τ ts ih =>
              exact .cons (hbelow τ (by simp))
                (ih (fun σ hσ => hbelow σ (by simp [hσ])))
  | lit q lv => exact ⟨rfl, rfl⟩
  | fnPtr f αs τs τ_fn => exact ⟨rfl, rfl, rfl, rfl⟩
  | var x c =>
      obtain ⟨τ, hτ, hc, hrest⟩ := hv
      obtain ⟨τ', hτ', hc', hrest'⟩ := hw
      exact ⟨rfl, c.cyclicSnapshot_repr_of hidden hD hc hc'
        (hb.subread (Read.var rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .var) rfl))⟩
  | mutLoan vis ℓ α₀ α τ_f τs => exact ⟨rfl, rfl, rfl, rfl, rfl, ViewExt.refl⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact ⟨rfl, rfl, rfl, rfl, .refl⟩
      | true => exact ⟨rfl, rfl, rfl, rfl, hv.2.1⟩
  | box c =>
      exact c.cyclicSnapshot_repr_of hidden hD hv hw
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .deref) rfl))
  | mutBorrow ℓ α₀ α τ_0 τ c =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.1 hw.2.2.2.1
        (hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .deref) rfl))⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr_of true hD hv.2.2.2.1
        hw.2.2.2.1
        (hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .cycle) rfl))⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr_of true hD hv.2.2.2.1
        hw.2.2.2.1
        (hb.subread (Read.pinnedMutBorrow rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .deref) rfl))⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      exact ⟨rfl, rfl, rfl, ViewExt.refl, c.cyclicSnapshot_repr_of hidden hD hv.1 hw.1
        (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl))⟩
  | fakeMutLoan α c =>
      exact ⟨rfl, c.cyclicSnapshot_repr_of hidden hD hv hw
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl))⟩
  | shrLoan vis ℓ α c =>
      exact ⟨Or.inl rfl, rfl, rfl, c.cyclicSnapshot_repr_of hidden hD hv.2 hw.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl))⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c c =>
      dsimp only at hw ⊢
      rw [Value.cyclicSnapshotOpt.eq_def] at hw ⊢
      cases c with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      | some c =>
          exact ⟨rfl, rfl, rfl, rfl, rfl,
            c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.2.2.2.2.2.2 hw.2.2.2.2.2.2.2.2.2
              (hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl)))
              (hs.mono (Value.sizeOf_childAt
                (v := .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)) (e := .bot) rfl))⟩
  | deadShrBorrow α τ₀ τ c =>
      dsimp only at hw ⊢
      rw [Value.cyclicSnapshotOpt.eq_def] at hw ⊢
      cases c with
      | none => exact ⟨rfl, rfl, rfl, trivial⟩
      | some c =>
          exact ⟨rfl, rfl, rfl,
            c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.2.2.2 hw.2.2.2.2.2.2
              (hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl)))
              (hs.mono (Value.sizeOf_childAt
                (v := .deadShrBorrow α τ₀ τ (some c)) (e := .bot) rfl))⟩
  | bot c τ =>
      dsimp only at hw ⊢
      rw [Value.cyclicSnapshotOpt.eq_def] at hw ⊢
      cases c with
      | none => exact ⟨rfl, trivial⟩
      | some c =>
          exact ⟨rfl, c.cyclicSnapshot_repr_of hidden hD hv.2.2.1 hw.2.2.1
            (hb.subread (Read.bot rfl rfl (.base rfl rfl)))
            (hs.mono (Value.sizeOf_childAt (v := .bot (some c) τ) (e := .bot) rfl))⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨hwBase, hbase⟩ := hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      have hsh := hbase.toSharedRec
      have hview := (hb.cmlView (.base rfl rfl)).1.shared hD hwBase bases.ctx
      have hbelow : ∀ τ ∈ τs, BC.SharedSubtype D Δ.toBC bases.ctx (bases.lview ℓ) τ :=
        fun τ hτ => BC.SubtypeM.trans hview (BC.SubtypeM.trans hsh
          ((hv.2.2.1.mem_subtype (.tail _ hτ)).toSharedRec))
      refine ⟨rfl, rfl, rfl, rfl, hsh, _, ?_, ViewExt.refl⟩
      clear hv hw hb hview hsh hs
      induction τs with
      | nil => exact .nil
      | cons τ τs ih =>
          exact .cons (hbelow τ (by simp))
            (ih (fun σ hσ => hbelow σ (by simp [hσ])))
  | tuple cs =>
      have hall : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ bases.ctx cs[i] (cs[i].cyclicSnapshot bases hidden Α) := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have hi' : i < (Values.cyclicSnapshot bases hidden Α cs).length := by
          simpa only [Values.cyclicSnapshot_length] using hi
        have hwi := Values.WellFormed.get hw i hi'
        rw [Values.cyclicSnapshot_get bases hidden Α cs i hi] at hwi
        exact cs[i].cyclicSnapshot_repr_of hidden hD (Values.WellFormed.get hv i hi) hwi
          (hb.subread_at
            (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
            (Value.alphaAt_fieldTuple hi))
          (hs.mono (Value.sizeOf_childAt (e := .field i)
            (by simp only [Value.childAt, List.getElem?_eq_getElem hi])))
      exact CyclicReprList.of_getElem (by simp only [Values.cyclicSnapshot_length])
        fun i hi => by
          simpa only [Values.cyclicSnapshot_get bases hidden Α cs i hi] using hall i hi
  | adt T n cons αs τs cs ηs ζ φ =>
      have hall : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ bases.ctx cs[i]
            (bases.realizeAt (hidden && (ηs.isEmpty || αs.isNone)) Α T n cons αs τs i
              (cs[i].cyclicSnapshot bases hidden Α)) := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have hwi := Values.WellFormed.get hv.adt_values i hi
        have hbc := hb.subread_at
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
          (Value.alphaAt_fieldAdt hi)
        have hlt := Value.sizeOf_childAt (v := .adt T n cons αs τs cs ηs ζ φ) (c := cs[i])
          (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
        have hnew := cs[i].cyclicSnapshot_wellFormed_of hidden hD hwi.to_allowDead hbc
          (fun _ => rfl) (hs.mono hlt)
        have hrel := bases.realizeAt_realized (hidden && (ηs.isEmpty || αs.isNone)) Α T n cons
          αs τs i (cs[i].cyclicSnapshot bases hidden Α)
        rw [hb.decls] at hrel
        exact (cs[i].cyclicSnapshot_repr_of hidden hD hwi.to_allowDead hnew hbc
          (hs.mono hlt)).realized hrel (hnew.weak hD)
      dsimp only at hw ⊢
      generalize (hidden && (ηs.isEmpty || αs.isNone)) = e at hall hw ⊢
      refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩
      · cases e with
        | false => exact Or.inl ⟨by simp, by simp⟩
        | true =>
            cases cons with
            | false =>
                obtain ⟨T_d, hT, -, -, -, -, -, hnc, -⟩ := hv
                obtain ⟨-, -, -, -, -, -, hcons', -⟩ := hw
                have hηs : ηs = [] := (hcons' rfl).1
                subst hηs
                exact Or.inr ⟨rfl, rfl, rfl, T_d, hT,
                  List.eq_nil_of_length_eq_zero (hnc rfl).1.symm⟩
            | true => exact Or.inl ⟨rfl, rfl⟩
      · exact CyclicReprList.of_getElem
          (by simp only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length])
          fun i hi => by
            simpa only [SnapTable.realizeFields_getElem,
              Values.cyclicSnapshot_get bases hidden Α cs i hi] using hall i hi
      · intro hq
        obtain ⟨hcons, he⟩ := Bool.or_eq_false_iff.mp hq
        subst hcons
        subst he
        exact ⟨rfl, rfl⟩
  | variants T n τs cs V =>
      have hws : Values.WellFormed D Δ bases.ctx Α (Values.cyclicSnapshot bases hidden Α cs)
          allow := by
        cases hidden with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hw
            exact hw.2.2
        | true =>
            simp only [↓reduceIte] at hw
            exact hw.adt_values
      have hall : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ bases.ctx cs[i] (cs[i].cyclicSnapshot bases hidden Α) := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have hi' : i < (Values.cyclicSnapshot bases hidden Α cs).length := by
          simpa only [Values.cyclicSnapshot_length] using hi
        have hwi := Values.WellFormed.get hws i hi'
        rw [Values.cyclicSnapshot_get bases hidden Α cs i hi] at hwi
        exact cs[i].cyclicSnapshot_repr_of hidden hD (Values.WellFormed.get hv.2.2 i hi) hwi
          (hb.subread_at
            (Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
            (Value.alphaAt_fieldVariants hi))
          (hs.mono (Value.sizeOf_childAt (e := .field i)
            (by simp only [Value.childAt, List.getElem?_eq_getElem hi])))
      have hlist : CyclicReprList D Δ bases.ctx cs (Values.cyclicSnapshot bases hidden Α cs) :=
        CyclicReprList.of_getElem (by simp only [Values.cyclicSnapshot_length])
          fun i hi => by
            simpa only [Values.cyclicSnapshot_get bases hidden Α cs i hi] using hall i hi
      cases hidden with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, rfl, rfl, ⟨∅, .refl⟩, hlist⟩
      | true =>
          simp only [↓reduceIte]
          exact ⟨rfl, rfl, rfl, rfl, rfl, hlist, rfl, rfl, rfl⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end

/-- In hidden mode the pass exposes every ADT, including the realized fields. -/
theorem Value.cyclicSnapshot_exposed (bases : SnapTable) (A : BC.LftSet) (v : Value) :
    (v.cyclicSnapshot bases true A).Exposed := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | fnPtr =>
      simp only [Value.Exposed]
  | resBorrow | cyclicResBorrow =>
      simp only [Value.Exposed]
  | ifThenElse s b c τ_i_0 τ => exact c.cyclicSnapshot_exposed bases A
  | var x c => exact c.cyclicSnapshot_exposed bases A
  | box c => exact c.cyclicSnapshot_exposed bases A
  | mutBorrow ℓ α₀ α τ_0 τ c => exact c.cyclicSnapshot_exposed bases _
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c => exact c.cyclicSnapshot_exposed bases _
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c => exact c.cyclicSnapshot_exposed bases _
  | virtualMutLoan α₀ α c τ_f τs => exact c.cyclicSnapshot_exposed bases A
  | fakeMutLoan α c => exact c.cyclicSnapshot_exposed bases A
  | shrLoan vis ℓ α c => exact c.cyclicSnapshot_exposed bases _
  | resLoan res ℓ α₀ α p c vis β₀ β f ts => exact c.cyclicSnapshot_exposed bases _
  | activatedResLoan α p c β f u => exact u.cyclicSnapshot_exposed bases A
  | activatedResBorrow α p β f u => exact u.cyclicSnapshot_exposed bases A
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c => exact c.cyclicSnapshot_exposed bases _
  | deadMutBorrow | deadShrBorrow => simp only [Value.Exposed]
  | bot o τ =>
      cases o with
      | none => simp only [Value.cyclicSnapshotOpt, Value.Exposed]
      | some c =>
          simp only [Value.cyclicSnapshotOpt, Value.Exposed]
          exact c.cyclicSnapshot_exposed bases A
  | tuple cs =>
      refine Values.Exposed.of_get fun i hi => ?_
      have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      rw [Values.cyclicSnapshot_get bases true A cs i hi₀]
      exact cs[i].cyclicSnapshot_exposed bases A
  | adt T n cons αs τs cs ηs =>
      refine ⟨?_, Values.Exposed.of_get fun i hi => ?_⟩
      · by_cases h : ηs = []
        · simp [h]
        · exact Or.inr h
      have hi₀ : i < cs.length := by
        simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      rw [SnapTable.realizeFields_getElem]
      rw [Values.cyclicSnapshot_get bases true A cs i hi₀]
      exact (bases.realizeAt_realized _ A T n cons αs τs i _).exposed
        (cs[i].cyclicSnapshot_exposed bases A)
  | variants T n τs cs V =>
      simp only [↓reduceIte]
      refine ⟨.inl rfl, Values.Exposed.of_get fun i hi => ?_⟩
      have hi₀ : i < cs.length := by simpa only [Values.cyclicSnapshot_length] using hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      rw [Values.cyclicSnapshot_get bases true A cs i hi₀]
      exact cs[i].cyclicSnapshot_exposed bases A
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- The image facts and the exposure of the pass. -/
theorem Value.cyclicSnapshot_ordinaryBases
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ Γ Α allow) (hb : v.SnapshotBounds D Δ Γ Α bases) :
    CyclicRepr.OrdinaryBases D Δ Γ v (v.cyclicSnapshot bases hidden Α) ∧
      (hidden = true → (v.cyclicSnapshot bases hidden Α).Exposed) := by
  refine ⟨?_, fun h => by
    subst h
    exact v.cyclicSnapshot_exposed bases Α⟩
  have hs : v.SnapSmaller D Δ Γ bases := fun c _ hidden' hlt hc hbc =>
    c.cyclicSnapshot_ordinaryBases hidden' hD hc hbc
  have hctx := hb.ctx
  subst hctx
  refine CyclicRepr.OrdinaryBases.of_childAt ?cml ?rb ?crb ?adt ?child
  case cml =>
    intro vis ℓ Α_c α τ_f τs he
    subst he
    exact ⟨bases ℓ, _, by rw [Value.cyclicSnapshot],
      latestFuture_replicate_le (hb _ _ _ _ _ _ _ (.base rfl rfl)).2
        (hb.cmlView (.base rfl rfl)).2⟩
  case rb =>
    intro res ℓ α₀ α p ts β₀ β f₀ f he
    subst he
    cases hidden with
    | false =>
        exact ⟨ts, by simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte],
          .refl⟩
    | true =>
        exact ⟨_, by simp only [Value.cyclicSnapshot, ↓reduceIte],
          latestFuture_replicate_le (.refl) (hb.rb (.base rfl rfl)).2⟩
  case crb =>
    intro ℓ Α_c β₀ β f₀ f p ts he
    subst he
    cases hidden with
    | false =>
        exact ⟨p, ts, by simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte],
          .refl⟩
    | true =>
        exact ⟨p, _, by simp only [Value.cyclicSnapshot, ↓reduceIte],
          latestFuture_replicate_le (.refl) (hb.crb (.base rfl rfl)).2⟩
  case adt =>
    intro T n αs τs cs ηs ζ φ he
    subst he
    by_cases hsimple : ηs = [] ∧ ζ = none
    case neg =>
      obtain ⟨-, hne, xs, rfl⟩ := Value.WellFormed.adt_kept hv hsimple
      exact .reflOld (Value.cyclicSnapshot_adt_kept_toBC bases hidden Α hne)
    obtain ⟨rfl, rfl⟩ := hsimple
    obtain ⟨T_d, hT, hshape, hα, hτ, hn, -, hnc, hlen₀, -, htyped₀, hcs, hhead⟩ := hv
    cases hidden with
    | false =>
        rw [Value.cyclicSnapshot]
        cases αs with
        | none =>
            exact .reflOld (by simp only [Value.toBC, Bool.false_and, Bool.or_false,
              Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte])
        | some αs =>
            obtain ⟨αs, θ₀⟩ := αs
            exact .reflOld (by simp only [Value.toBC, Bool.false_and, Bool.or_false,
              Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte])
    | true =>
        cases αs with
        | none => exact absurd (hshape.mpr rfl) (by simp)
        | some αs =>
            obtain ⟨αs, θ₀⟩ := αs
            simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
              List.map_nil, BC.LftCtx.killOpt] at hlen₀ htyped₀
            have hl := hlen₀
            have htyped := htyped₀ trivial
            have hex : T_d.ctorExists n = [] := List.eq_nil_of_length_eq_zero (hnc rfl).1.symm
            simp only [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hl htyped
            rw [Value.cyclicSnapshot]
            simp only [List.isEmpty_nil, Bool.true_or, Bool.false_or, Bool.not_false,
              Bool.true_and, ↓reduceIte, Value.toBC]
            refine .consAdtOld rfl (by rw [coeLft_eq_map]) hT (by simpa using (hα αs θ₀ rfl).1) rfl
              (fun _ _ => .refl) hn rfl
              (by simp [SnapTable.realizeFields_length, Values.cyclicSnapshot_length, hl]) ?_ hτ hex
            intro i hi
            have hi₀ : i < cs.length := by
              simpa only [List.length_map, SnapTable.realizeFields_length,
                Values.cyclicSnapshot_length] using hi
            have hi' : i < (T_d.fieldTypes n αs τs).length := by omega
            have hwi := (Values.WellFormed.get hcs i hi₀).to_allowDead
            have hbc := hb.subread_at
              (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
              (Value.alphaAt_fieldAdt hi₀)
            have hci : (Value.adt T n false (some (αs, θ₀)) τs cs [] none φ).childAt (.field i) = some cs[i] := by
              simp only [Value.childAt, List.getElem?_eq_getElem hi₀]
            have hlt := Value.sizeOf_childAt hci
            have hnew := cs[i].cyclicSnapshot_wellFormed_of true hD hwi hbc (fun _ => rfl)
              (hs.mono hlt)
            have hrep := cs[i].cyclicSnapshot_repr_of true hD hwi hnew hbc (hs.mono hlt)
            have ho := hs.child hci hwi hbc true
            have hlv := hb.live
            obtain ⟨hle, -⟩ := hb.realizeLe hT (List.getElem?_eq_getElem hi') hnew (ho.2 rfl)
              (fun η hη => hbc.hiddenLive η (by rwa [Value.hidden_cyclicSnapshot] at hη))
              ((hrep.toBC_subtype ho.1 (hwi.weak hD)).trans (htyped i hi₀ hi'))
              (Value.toBC_LCv hnew)
              (BC.TypeDecl.fieldTypes_LCv hD hT
                (BC.Tys.LCv_iff.mpr fun τ h =>
                  BC.Ty.ClosedIn.toLCv (BC.Ty.WellFormed.closed _ (hhead τ h))) i hi')
            simpa only [List.getElem_map, SnapTable.realizeFields_getElem,
              Values.cyclicSnapshot_get bases true Α cs i hi₀, SnapTable.realizeAt] using hle
  case child =>
    intro e c hc
    obtain ⟨d, hd, hrel⟩ := Value.cyclicSnapshot_childAt hc bases hidden Α
    have hr : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
    have ho := (hs c _ (v.snapshotChildMode hidden) (Value.sizeOf_childAt hc)
      (hv.read_at hr) (hb.subread hr)).1
    have hsw := c.cyclicSnapshot_wellFormed_of (v.snapshotChildMode hidden) hD (hv.read_at hr)
      (hb.subread hr) (fun _ => rfl) (hs.mono (Value.sizeOf_childAt hc))
    rw [hb.decls] at hrel
    exact ⟨d, hd, ho.realized hrel (hsw.weak hD)⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    assumption

/-- Every local typing check of the snapshot is constructed from source W
    and the source table. The fields of an exposed abstract ADT are realized in
    permissive mode, hence the hidden mode requires it. -/
theorem Value.cyclicSnapshot_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ Γ Α allow) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hallow : hidden = true → allow = true) :
    (v.cyclicSnapshot bases hidden Α).WellFormed D Δ Γ Α allow :=
  v.cyclicSnapshot_wellFormed_of hidden hD hv hb hallow
    fun c _ hidden' _ hc hbc => c.cyclicSnapshot_ordinaryBases hidden' hD hc hbc

/-- Construct target WF before recovering the source-only representation witness. -/
theorem Value.cyclicSnapshot_repr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool}
    {bases : SnapTable} (v : Value) (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ Α bases) :
    CyclicRepr D Δ Γ v (v.cyclicSnapshot bases hidden Α) :=
  have hs : v.SnapSmaller D Δ Γ bases :=
    fun c _ hidden' _ hc hbc => c.cyclicSnapshot_ordinaryBases hidden' hD hc hbc
  v.cyclicSnapshot_repr_of hidden hD hv.to_allowDead
    (v.cyclicSnapshot_wellFormed_of hidden hD hv.to_allowDead hb (fun _ => rfl) hs) hb hs

private theorem snapshot_exposure_regression
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty}
    (bases : SnapTable) (hD : D.WellFormed)
    (hv : (Value.adt T n false (some (αs, θ₀)) τs [] [] none false).WellFormed D Δ Γ Α allow)
    (hb : (Value.adt T n false (some (αs, θ₀)) τs [] [] none false).SnapshotBounds D Δ Γ Α bases)
    (hallow : allow = true) :
    (Value.adt T n false (some (αs, θ₀)) τs [] [] none false).cyclicSnapshot bases true Α =
        .adt T n true none τs [] [] none false ∧
    Value.WellFormed D Δ Γ Α (.adt T n true none τs [] [] none false) allow ∧
    CyclicRepr D Δ Γ (.adt T n false (some (αs, θ₀)) τs [] [] none false) (.adt T n true none τs [] [] none false) := by
  have he : (Value.adt T n false (some (αs, θ₀)) τs [] [] none false).cyclicSnapshot bases true Α =
      .adt T n true none τs [] [] none false := by
    simp only [Value.cyclicSnapshot, Values.cyclicSnapshot, List.isEmpty_nil, Bool.true_or,
      Bool.false_or, Bool.not_false, Bool.true_and, ↓reduceIte, SnapTable.realizeFields,
      List.mapIdx_nil]
  exact ⟨he, he ▸ Value.cyclicSnapshot_wellFormed _ true hD hv hb (fun _ => hallow),
    he ▸ Value.cyclicSnapshot_repr _ true hD hv hb⟩

private theorem snapshot_unchanged_metadata_regression
    (bases : SnapTable) (T : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) :
    (Value.adt T n false αs τs [] [] none false).cyclicSnapshot bases false ∅ =
        .adt T n false αs τs [] [] none false ∧
    (Value.adt T n true αs τs [] [] none false).cyclicSnapshot bases true ∅ =
        .adt T n true αs τs [] [] none false := by
  simp only [Value.cyclicSnapshot, Values.cyclicSnapshot, Bool.false_or,
    Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.true_or,
    Bool.false_eq_true, ↓reduceIte, SnapTable.realizeFields, List.mapIdx_nil, and_self]

end BorrowCheck.LLBCA

end
