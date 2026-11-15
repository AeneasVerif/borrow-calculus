module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshot
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotValid
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem bcLCv_of_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Value}
    (h : τ.WellFormed D Δ) : τ.Closed :=
  BC.Value.WellFormed.closed _ h

/-- Materialize an empty-future activated loan from (an erasure of) the prepared
    payload's actual image, using a compatible annotation change. -/
theorem Value.materialize_activatedResLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    {α : Option Lifetime} {p c f f' : BC.Value} {v w : Value}
    (hD : D.WellFormed)
    (hv : (Value.activatedResLoan α p c none f v).WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow)
    (hf' : BC.Subtype D Δ.toBC Γ Α w.toBC f')
    (hle : BC.Subtype D Δ.toBC Γ ∅ f' f) :
    (Value.activatedResLoan α p c none f' w).WellFormed D Δ Γ Α allow := by
  have hw' : f'.WellFormedL D Δ.toBC := (hf'.wellFormedL_iff hD).mp hw.toBC
  have hcomp := hle.toCompatRec hD hw'
  have hhead := hv.2.1
  rw [BC.Value.WellFormed.resLoan_iff] at hhead
  have hw'' : f'.WellFormed D Δ.toBC := hf'.wf_fwd hD (hw.weak hD).toBCWF
  have hhead' : (BC.Value.resLoan α p c none f').WellFormed D Δ.toBC :=
    BC.Value.WellFormed.resLoan_iff.mpr
      ⟨hhead.1, hhead.2.1.trans hcomp.symm, hhead.2.2.1, hhead.2.2.2.1, hw'', hhead.2.2.2.2.2⟩
  exact ⟨hv.1, hhead', hw, .mutLoanSame rfl rfl hf'⟩

theorem CyclicRepr.hasType_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {v w : Value} {τ : BC.Value}
    (hΓ : BC.Ctx.Le Γ Γ') (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w) (hvw : v.WeakWellFormed D Δ)
    (ht : HasType D Δ Γ' Α v τ) (hD : D.WellFormed := by assumption) :
    HasType D Δ Γ' Α w τ := by
  exact BC.Subtype.trans ((h.toBC_subtype hb hvw).mono hΓ) ht

/-- A cyclic representation keeps the hidden lists. -/
theorem CyclicRepr.hiddenLists_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) : w.hiddenLists ⊆ v.hiddenLists := by
  intro η hη
  obtain ⟨P, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hs, hm⟩ := Value.mem_hiddenLists.mp hη
  obtain ⟨r, hr, hrs⟩ := h.read_back hs
  cases r with
  | adt T' n' cons' αs' τs' υs' ηs' τ' =>
      obtain ⟨-, -, -, hηs, -⟩ := hrs
      subst hηs
      exact Value.mem_hiddenLists.mpr ⟨P, T', n', cons', αs', τs', υs', _, τ', hr, hm⟩
  | _ => exact hrs.elim

theorem CyclicRepr.forgettable_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allow inside : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow) {Γv : BC.LftCtx} (hwv : w.AllValidLifetimes Γv)
    (hfree : v.ListsFree Γ.toLftCtx)
    (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w := by
  exact transportForgettableBackward_of_listsFree hD hw hwv (hfree.of_subset h.hiddenLists_subset)
    rfl
    (BC.Forgettable.of_subtypeRecCS (h.toBC_subtype hb (hv.weak hD))
      (hf.toBC hv))

/-- `CyclicRepr.forgettable_lower` at `inside = true`, where the forgettability
    index is inert: the values may be well formed at any index `Α_w`. -/
theorem CyclicRepr.forgettable_lower_inside
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α_w : BC.LftSet} {allow : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α_w allow)
    (hw : w.WellFormed D Δ Γ Α_w allow) {Γv : BC.LftCtx} (hwv : w.AllValidLifetimes Γv)
    (hfree : v.ListsFree Γ.toLftCtx)
    (hf : Forgettable D Δ Γ Α true v) :
    Forgettable D Δ Γ Α true w :=
  (transportForgettableBackward_of_listsFree hD hw hwv (hfree.of_subset h.hiddenLists_subset) rfl
    (BC.Forgettable.of_subtypeRecCS (Α := Α_w)
      (h.toBC_subtype hb (hv.weak hD)) (hf.toBC hv).change_alpha_inside)).change_alpha_inside

private theorem Values.FrozenIn.of_forall_get {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].FrozenIn Γ) : Values.FrozenIn Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

/-- Realization keeps a value frozen: appended views and replaced annotations are
    erasures of frozen annotations, and hidden shared loans are exempt. -/
theorem Value.Realized.frozen {D : BC.DeclCtx} {Γ : LftCtx} {Γ' : BC.LftCtx} {s d : Value}
    (hD : D.WellFormed) (h : Value.Realized D Γ s d) (hf : s.FrozenIn Γ') : d.FrozenIn Γ' := by
  have hstep : ∀ {b : BC.Value} {τs τs' : List BC.Value}, SuffixStep D Γ b τs τs' →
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
      exact Values.FrozenIn.of_forall_get fun i hi =>
        ih i (by omega) (Values.FrozenIn.get hf i (by omega))
  | adt hv hw hlen _ ih =>
      subst hv hw
      exact ⟨Values.FrozenIn.of_forall_get fun i hi =>
        ih i (by omega) (Values.FrozenIn.get hf.1 i (by omega)), hf.2⟩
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

set_option hygiene false in
/-- The image of a sub-value of the validated value `d` is closed outside its
    layout annotations. -/
local macro "lcv_d" : tactic => `(tactic| first
  | lcv_close
  | (have hdl := Value.toBC_LCv hD hwd hvd
     try simp only [Value.toBC] at hdl
     lcv_close))

/-- Realization keeps every ADT node with its hidden list (forward). -/
private theorem Value.Realized.adt_fwd {D : BC.DeclCtx} {Γ : LftCtx} {y : Value} {T : String}
    {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (h : Value.Realized D Γ (.adt T n cons αs? τs vs ηs τ_h_0?) y) :
    ∃ ws, y = .adt T n cons αs? τs ws ηs τ_h_0? := by
  cases h with
  | refl he => exact ⟨vs, he⟩
  | adt hv hw =>
      cases hv
      exact ⟨_, hw⟩
  | tuple hv hw | box hv hw | fakeMutLoan hv hw | mutBorrow hv hw | shrLoan hv hw
  | ifThenElse hv hw | mutLoan hv hw | virtualMutLoan hv hw | cyclicMutLoan hv hw
  | resLoan hv hw | cyclicResLoan hv hw | resBorrow hv hw | cyclicResBorrow hv hw
  | activatedResLoan hv hw | activatedResBorrow hv hw =>
      cases hv

/-- Realization keeps every ADT node with its hidden list (backward). -/
private theorem Value.Realized.adt_back {D : BC.DeclCtx} {Γ : LftCtx} {x : Value} {T : String}
    {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {ws : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (h : Value.Realized D Γ x (.adt T n cons αs? τs ws ηs τ_h_0?)) :
    ∃ vs, x = .adt T n cons αs? τs vs ηs τ_h_0? := by
  cases h with
  | refl he => exact ⟨ws, he.symm⟩
  | adt hv hw =>
      cases hw
      exact ⟨_, hv⟩
  | tuple hv hw | box hv hw | fakeMutLoan hv hw | mutBorrow hv hw | shrLoan hv hw
  | ifThenElse hv hw | mutLoan hv hw | virtualMutLoan hv hw | cyclicMutLoan hv hw
  | resLoan hv hw | cyclicResLoan hv hw | resBorrow hv hw | cyclicResBorrow hv hw
  | activatedResLoan hv hw | activatedResBorrow hv hw =>
      cases hw

/-- Realization keeps the hidden lists: `lists(d) = lists(s)`. -/
theorem Value.Realized.hiddenLists_eq {D : BC.DeclCtx} {Γ : LftCtx} {s d : Value}
    (h : Value.Realized D Γ s d) : d.hiddenLists = s.hiddenLists := by
  apply Value.hiddenLists_congr
  intro η
  constructor
  · rintro ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hη⟩
    obtain ⟨x, hx, hrel⟩ := h.read_back hr
    obtain ⟨υs₀, rfl⟩ := hrel.adt_back
    exact ⟨R, T, n, cons, αs?, τs, υs₀, ηs, τ_h_0?, hx, hη⟩
  · rintro ⟨R, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hη⟩
    obtain ⟨y, hy, hrel⟩ := h.read hr
    obtain ⟨ws, rfl⟩ := hrel.adt_fwd
    exact ⟨R, T, n, cons, αs?, τs, ws, ηs, τ_h_0?, hy, hη⟩

/-- Realization keeps a value forgettable: every replaced BC annotation lies below the
    old one, and BC forgettability is downward closed. -/
theorem Value.Realized.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {s d : Value} (hD : D.WellFormed) (h : Value.Realized D Γ s d) :
    ∀ {Γ' : LftCtx} {Α : BC.LftSet} {inside : Bool}, s.WeakWellFormed D Δ →
      Forgettable D Δ Γ' Α inside s → Forgettable D Δ Γ' Α inside d := by
  induction h with
  | refl he =>
      subst he
      exact fun _ hf => hf
  | tuple hv hw hlen _ ih =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | tuple he hall =>
          cases he
          exact .tuple rfl fun i hi =>
            ih i (by omega) (Values.WeakWellFormed.mem hws (List.getElem_mem _))
              (hall i (by omega))
  | adt hv hw hlen _ ih =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | mutBorrow he | ifThenElse he | fnPtr he =>
          cases he
      | adt he hT hshape hτ hn hl hfold hall =>
          cases he
          exact .adt rfl hT hshape hτ hn (by omega) hfold fun i hi =>
            ih i (by omega) (Values.WeakWellFormed.mem hws.2.1 (List.getElem_mem _))
              (hall i (by omega))
  | box hv hw _ ih =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | box he hc =>
          cases he
          exact .box rfl (ih hws hc)
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | fakeMutLoan he hi hc =>
          cases he
          exact .fakeMutLoan rfl hi (ih hws hc)
  | mutBorrow hv hw hr ih =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | mutBorrow he hnl hV hHl hloc hgv hpre hext hc =>
          cases he
          have hl := hr.hiddenLists_eq
          obtain ⟨V', H', hHV, hk'⟩ := KillStep.move (.realized hr hws.2.1 rfl rfl rfl rfl)
            (KillStep.intro hV hHl hloc hgv hpre hext)
          refine Forgettable.mutBorrow_of_killStep (Value.NotInHiddenLists.transport hnl hHV hl)
            hk' ?_
          rw [hHV]
          exact ih hws.2.1 hc
  | shrLoan hv hw hvis _ ih =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | mutBorrow he | adt he | ifThenElse he | fnPtr he =>
          cases he
      | shrLoan he hi hc =>
          cases he
          rcases hvis with rfl | rfl
          · exact .shrLoan rfl hi (ih hws hc)
          · exact .shrLoan rfl (fun h => by cases h)
              (ih hws (hc.of_shrLoan_alpha hi))
  | ifThenElse hv hw _ hτ ih =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | mutBorrow he | adt he | fnPtr he =>
          cases he
      | ifThenElse he hc =>
          cases he
          exact .ifThenElse rfl (ih hws.1 hc)
  | mutLoan hv hw hs =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | cyclicMutLoan he | cyclicMutBorrow he
      | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | mutLoan he hb =>
          cases he
          exact .mutLoan rfl (BC.Forgettable.of_subtype
            (.mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl)
              (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.1 hws.2) _ _)) hb)
  | virtualMutLoan hv hw hs =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | fakeMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | virtualMutLoan he hb hc =>
          cases he
          exact .virtualMutLoan rfl (BC.Forgettable.of_subtype
            (.mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl)
              (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.2.2.1 hws.2.2.2) _ _)) hb) hc
  | cyclicMutLoan hv hw hs =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutBorrow he
      | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | cyclicMutLoan he hb =>
          cases he
          exact .cyclicMutLoan rfl (BC.Forgettable.of_subtype
            (.mutLoan rfl rfl (.refl rfl)
              (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.1 hws.2) _ _)) hb)
  | resLoan hv hw hr hs ih =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | resLoan he hnl hV hHl hloc hgv hpre hext hc hb =>
          cases he
          have hl := hr.hiddenLists_eq
          obtain ⟨V', H', hHV, hk'⟩ := KillStep.move (.realized hr hws.1 rfl rfl rfl rfl)
            (KillStep.intro hV hHl hloc hgv hpre hext)
          refine Forgettable.resLoan_of_killStep (Value.NotInHiddenLists.transport hnl hHV hl)
            hk' (by rw [hHV]; exact ih hws.1 hc)
            (BC.Forgettable.of_subtype
              (.mutLoan rfl rfl (.refl rfl)
                (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.2.2.2.2.1 hws.2.2.2.2.2) _ _)) hb)
  | cyclicResLoan hv hw hs =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | box he | bot he | tuple he | mutBorrow he | adt he
      | ifThenElse he | fnPtr he =>
          cases he
      | cyclicResLoan he hb =>
          cases he
          exact .cyclicResLoan rfl (BC.Forgettable.of_subtype
            (.mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl)
              (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.2.1 hws.2.2) _ _)) hb)
  | @resBorrow v w res ℓ α₀ α β₀ β p f₀ f ts ts' hv hw hs =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | resBorrow he hb =>
          cases he
          exact .resBorrow rfl (BC.Forgettable.of_subtype
            (.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.2.1 hws.2.2.2.2.2) _ _)) hb)
  | cyclicResBorrow hv hw hs =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | cyclicResBorrow he hb =>
          cases he
          exact .cyclicResBorrow rfl (BC.Forgettable.of_subtype
            (.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
                (hs.le Δ.toBC hD (latestFuture_bcWellFormed_and hws.2.2.2.2.1 hws.2.2.2.2.2) _ _)) hb)
  | activatedResLoan hv hw hf' =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he | adt he
      | ifThenElse he | fnPtr he =>
          cases he
      | activatedResLoan he hb hc =>
          cases he
          exact .activatedResLoan rfl (BC.Forgettable.of_subtype
            (.mutLoan rfl rfl (.refl rfl)
              (hf'.le Δ.toBC hD (BC.Value.WellFormed.resLoan_iff.mp hws.1).2.2.2.2.1 _ _)) hb) hc
  | activatedResBorrow hv hw hp =>
      subst hv hw
      intro Γ' Α inside hws hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | activatedResBorrow he hb hc =>
          cases he
          exact .activatedResBorrow rfl (BC.Forgettable.of_subtype
            (.resBorrow rfl rfl (.refl rfl) (.refl rfl)
              (hp.le Δ.toBC hD (BC.Value.WellFormed.resBorrow_iff.mp hws.1).2.1 _ _) (.refl rfl))
              hb) hc

/-- The rollback views of the reserved borrows read in `v` are strongly frozen
    whenever the promise they roll back is. -/
def SnapTable.ViewsFrozen (Γ : BC.LftCtx) (bases : SnapTable) (v : Value) : Prop :=
  (∀ {P : PathElems} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Value}
    {ts : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Value},
    Read v P (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) →
    BCValueAllFrozenDeep Γ p → BCValueAllFrozenDeep Γ (bases.bview ℓ)) ∧
  (∀ {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value},
    Read v P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
    BCValueAllFrozenDeep Γ p → BCValueAllFrozenDeep Γ (bases.bview ℓ)) ∧
  (∀ F x y, BCValueAllFrozenDeep Γ x → BCValueAllFrozenDeep Γ (bases.erase F x y)) ∧
  (∀ A T n αs τs k s, Value.FrozenIn Γ s → (bases.realize A T n αs τs k s).FrozenIn Γ)

theorem SnapTable.ViewsFrozen.subread {Γ : BC.LftCtx} {bases : SnapTable}
    {v c : Value} {P : PathElems} (h : SnapTable.ViewsFrozen Γ bases v)
    (hr : Read v P c) : SnapTable.ViewsFrozen Γ bases c :=
  ⟨fun hc => h.1 (hr.append hc), fun hc => h.2.1 (hr.append hc), h.2.2.1, h.2.2.2⟩

theorem Value.SnapshotBounds.viewsFrozen
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Γ' : BC.LftCtx} {Α : BC.LftSet}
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
    (v : Value) (hb : SnapTable.ViewsFrozen Γ bases v) (hf : v.FrozenIn Γ) :
    (v.cyclicSnapshot bases hidden A).FrozenIn Γ := by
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
              hb.2.2.1 _ _ _ (BC.Value.borrowCurrent_frozen hchild.toBCDeep he)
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
  | deadMutBorrow => exact hf
  | deadShrBorrow => exact hf
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => trivial
      | some c =>
          exact c.cyclicSnapshot_frozen bases hidden _
            (hb.subread (Read.bot rfl rfl (.base rfl rfl))) hf
  | adt T n cons αs τs cs ηs τ_h_0? =>
      have hcs : ∀ c ∈ cs, SnapTable.ViewsFrozen Γ bases c := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        exact hb.subread (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
      refine ⟨?_, hf.2.1, ?_, ?_⟩
      · have hss := Values.cyclicSnapshot_frozen bases hidden A cs hcs hf.1
        refine Values.FrozenIn.of_forall_get fun i hi => ?_
        have hi₀ : i < (Values.cyclicSnapshot bases hidden A cs).length := by
          simpa only [SnapTable.realizeFields_length] using hi
        rw [SnapTable.realizeFields_getElem]
        have hfi := Values.FrozenIn.get hss i hi₀
        have hreal : ∀ c, Value.FrozenIn Γ (bases.realizeAt hidden A T n c αs τs i
            (Values.cyclicSnapshot bases hidden A cs)[i]) := by
          intro c
          cases c with
          | true => exact hfi
          | false =>
              cases hidden with
              | false => exact hfi
              | true =>
                  cases αs with
                  | none => exact hfi
                  | some αs => exact hb.2.2.2 _ _ _ _ _ _ _ hfi
        exact hreal _
      · intro hfalse
        obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
        subst hcons
        simp only [Bool.not_false, Bool.true_and, hhidden, Bool.false_eq_true, ↓reduceIte]
        exact hf.2.2.1 rfl
      · intro hfalse hne
        obtain ⟨hcons, -⟩ := Bool.or_eq_false_iff.mp hfalse
        exact hf.2.2.2 hcons hne
termination_by sizeOf v

theorem Values.cyclicSnapshot_frozen
    {Γ : BC.LftCtx} (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (vs : List Value) (hb : ∀ v ∈ vs, SnapTable.ViewsFrozen Γ bases v)
    (hf : Values.FrozenIn Γ vs) :
    Values.FrozenIn Γ (Values.cyclicSnapshot bases hidden A vs) := by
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : (v.cyclicSnapshot bases hidden Α).WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ Α bases) :
    (v.cyclicSnapshot bases hidden Α).toBC.shape = v.toBC.shape := by
  have hctx := hb.ctx
  subst hctx
  have mutShape {a : Option BC.LftVar} {p c c' : BC.Value}
      (h₀ : (BC.Value.mutBorrow a p c).WellFormedL D Δ.toBC)
      (h₁ : (BC.Value.mutBorrow a p c').WellFormedL D Δ.toBC) :
      (BC.Value.mutBorrow a p c').shape = (BC.Value.mutBorrow a p c).shape := by
    have he := (BC.Value.WellFormedL.mutBorrow_iff.mp h₁).1.toShape.symm.trans
      (BC.Value.WellFormedL.mutBorrow_iff.mp h₀).1.toShape
    simp only [BC.Value.shape, he]
  have resShape {a b : Option BC.LftVar} {p p' f : BC.Value}
      (h₀ : (BC.Value.resBorrow a p b f).WellFormedL D Δ.toBC)
      (h₁ : (BC.Value.resBorrow a p' b f).WellFormedL D Δ.toBC) :
      (BC.Value.resBorrow a p' b f).shape = (BC.Value.resBorrow a p b f).shape := by
    have he := (BC.Value.WellFormedL.resBorrow_iff.mp h₁).1.toShape.trans
      (BC.Value.WellFormedL.resBorrow_iff.mp h₀).1.toShape.symm
    simp only [BC.Value.shape, he]
  rw [Value.cyclicSnapshot.eq_def] at hw
  cases v with
  | lit | var | mutLoan | cyclicMutBorrow | activatedResLoan | fnPtr =>
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape]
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
          simp only [Value.cyclicSnapshot, if_true, Value.toBC, BC.Value.shape, hv.2.1.toShape]
  | ifThenElse s b child τ_i_0 τ =>
      have hw' : (child.cyclicSnapshot bases hidden Α).toBC.shape = τ.shape := by
        exact hw.2.2.1.toShape
      cases b with
      | false =>
          simp only [Value.cyclicSnapshot, Value.toBC, Bool.false_eq_true, if_false,
            BC.Value.shape]
      | true =>
          simpa only [Value.cyclicSnapshot, Value.toBC, if_true, BC.Value.shape] using
            hw'.trans hv.2.2.1.toShape.symm
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨hwBase, hbase⟩ := hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      have hle := latestFuture_replicate_le hbase (hb.cmlView (.base rfl rfl)).2
      have hwl : (latestFuture (bases ℓ)
          (List.replicate τs.length (bases.lview ℓ))).WellFormedL D Δ.toBC := by
        cases vis with
        | false | true => simpa only [Value.toBC, BC.Value.WellFormedL] using hw.toBC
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
          simpa only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape] using he.toShape
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false | true => simp only [Value.cyclicSnapshot, Value.toBC]
      | true =>
          have he := snapshot_shape_of_wellFormed c hidden hD hv.2.2.2.1 hw.2.2.2.1
            (hb.subread (.resLoan rfl rfl (.base rfl rfl)))
          simpa only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape] using he
  | box c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv hw
        (hb.subread (.derefBox rfl rfl (.base rfl rfl)))
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape, he]
  | mutBorrow ℓ a₀ α p₀ p c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv.2.2.2.1 hw.2.2.2.1
        (hb.subread (.derefMutBorrow rfl rfl (.base rfl rfl)))
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape, he]
  | fakeMutLoan α c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv hw
        (hb.subread (.fakeMutLoan rfl rfl (.base rfl rfl)))
      simpa only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape] using he
  | shrLoan vis ℓ α c =>
      have he := snapshot_shape_of_wellFormed c hidden hD hv.2 hw.2
        (hb.subread (.shrLoan rfl rfl (.base rfl rfl)))
      cases vis with
      | false | true => simpa only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape] using he
  | tuple vs =>
      simp only [Value.cyclicSnapshot, Value.toBC, BC.Value.shape, BC.Shape.tuple.injEq]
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
  | adt T n cons αs τs vs ηs τ_h_0? =>
      cases cons with
      | false =>
          cases hidden with
          | true =>
              cases hη : ηs.isEmpty with
              | true =>
                  cases αs with
                  | none | some => simp [Value.cyclicSnapshot, Value.toBC, BC.Value.shape, hη]
              | false =>
                  cases αs with
                  | none | some => simp [Value.cyclicSnapshot, Value.toBC, BC.Value.shape, hη]
          | false =>
              cases αs with
              | none | some => simp [Value.cyclicSnapshot, Value.toBC, BC.Value.shape]
      | true => simp [Value.cyclicSnapshot, Value.toBC, BC.Value.shape]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hiv)
      omega

theorem subtypeSequence.replicate_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {τ r : BC.Value} (h : BC.Subtype D Δ.toBC Γ Α τ r) (n : Nat) :
    subtypeSequence D Δ Γ Α τ (List.replicate n r) := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨h, subtypeSequence.repeat Α r n⟩

theorem latestFuture_replicate_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {τ r : BC.Value} {n : Nat} (hτ : τ.WellFormedL D Δ) (hr : r.WellFormedL D Δ) :
    (latestFuture τ (List.replicate n r)).WellFormedL D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ (List.replicate n r)) with he | hm
  · rw [he]
    exact hτ
  · rw [(List.mem_replicate.mp hm).2]
    exact hr

theorem latestFuture_replicate_closed {τ r : BC.Value} {n : Nat} (hτ : τ.Closed) (hr : r.Closed) :
    (latestFuture τ (List.replicate n r)).Closed := by
  rcases List.mem_cons.mp (latestFuture_mem τ (List.replicate n r)) with he | hm
  · rw [he]
    exact hτ
  · rw [(List.mem_replicate.mp hm).2]
    exact hr

/-- The image facts and the exposure of the pass, for every value smaller than `v`.
    They are established by `Value.cyclicSnapshot_ordinaryBases`, by induction on the
    size of the value; well-formedness and representation of the pass consume them. -/
def Value.SnapSmaller (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (bases : SnapTable)
    (v : Value) : Prop :=
  ∀ (c : Value) (A : BC.LftSet) (hidden : Bool), sizeOf c < sizeOf v →
    c.WellFormed D Δ Γ A true → c.SnapshotBounds D Δ Γ A bases →
    CyclicRepr.OrdinaryBases D Δ Γ c (c.cyclicSnapshot bases hidden A) ∧
      (hidden = true → (c.cyclicSnapshot bases hidden A).Exposed)

theorem Value.SnapSmaller.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {bases : SnapTable} {v c : Value} (hs : v.SnapSmaller D Δ Γ bases)
    (hlt : sizeOf c < sizeOf v) : c.SnapSmaller D Δ Γ bases :=
  fun d A hidden hd => hs d A hidden (Nat.lt_trans hd hlt)

theorem Value.SnapSmaller.child {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    {bases : SnapTable} {α β : Option Lifetime} {p f : BC.Value} {u : Value}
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
  | false => exact .refl rfl
  | true =>
      cases β with
      | none => exact .refl rfl
      | some β =>
          cases hc : (u.cyclicSnapshot bases true Α).toBC.borrowCurrent with
          | none =>
              simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, Option.map_none,
                Option.getD_none]
              exact .refl rfl
          | some c =>
              simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, Option.map_some,
                Option.getD_some]
              have hsub := hdec.trans hv.2.2
              have htf := hsub.toTransFreeRec hD (hw.weak hD).toBCWF hw.toBC_closed
                ((hsub.closed_iff hD).mp hw.toBC_closed)
              obtain ⟨hcur, -⟩ := htf.borrowCurrent_idx
                (hb.ready (.base rfl rfl)) hc (BC.Value.WellFormed.resBorrow_iff.mp hv.1).2.2.1
              have hhead := hv.1
              rw [BC.Value.WellFormed.resBorrow_iff] at hhead
              have hcl := (BC.Value.borrowCurrent_allValid (toBC_allLive (hw.weak hD)
                (u.cyclicSnapshot_allValid true Α hb.live.2.2.1
                  ((hb.lives hD).subread (Read.activatedResBorrow rfl rfl (.base rfl rfl)))) rfl)
                hc).toLCv
              exact hb.eraseLe _ _ _ hcur
                (BC.Value.borrowCurrent_wellFormed (hw.weak hD).toBCWF hc)

/-- The cyclic snapshot keeps the hidden lists: `lists(snap(v)) = lists(v)`. Every ADT
    node is kept with its list; only leaves, BC annotations and (by realization, which
    keeps the lists) the fields of an exposed abstract ADT change. -/
theorem Value.cyclicSnapshot_hiddenLists (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (v : Value) : (v.cyclicSnapshot bases hidden A).hiddenLists = v.hiddenLists := by
  cases v with
  | lit q lv => rw [Value.cyclicSnapshot]
  | fnPtr f τs τ_fn τ_fn_0 => rw [Value.cyclicSnapshot]
  | ifThenElse s b c τ_i_0 τ =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_ifThenElse, Value.hiddenLists_ifThenElse,
        c.cyclicSnapshot_hiddenLists]
  | var x c =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_var, Value.hiddenLists_var,
        c.cyclicSnapshot_hiddenLists]
  | tuple vs =>
      rw [Value.cyclicSnapshot]
      have hlen := Values.cyclicSnapshot_length bases hidden A vs
      apply Finset.Subset.antisymm
      · refine Value.hiddenLists_tuple_subset (fun i hi => ?_)
        have hi₀ : i < vs.length := by omega
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        rw [Values.cyclicSnapshot_get bases hidden A vs i hi₀,
          vs[i].cyclicSnapshot_hiddenLists]
        exact Value.hiddenLists_tuple_get i hi₀
      · refine Value.hiddenLists_tuple_subset (fun i hi => ?_)
        have hi' : i < (Values.cyclicSnapshot bases hidden A vs).length := by omega
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have h := Value.hiddenLists_tuple_get i hi'
        rw [Values.cyclicSnapshot_get bases hidden A vs i hi,
          vs[i].cyclicSnapshot_hiddenLists] at h
        exact h
  | box c =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_box, Value.hiddenLists_box,
        c.cyclicSnapshot_hiddenLists]
  | mutLoan vis ℓ α₀ α τ_f τs => rw [Value.cyclicSnapshot]
  | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_mutBorrow, Value.hiddenLists_mutBorrow,
        c.cyclicSnapshot_hiddenLists]
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => rw [Value.cyclicSnapshot]
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_cyclicMutBorrow,
        Value.hiddenLists_cyclicMutBorrow, c.cyclicSnapshot_hiddenLists]
  | virtualMutLoan α₀ α c τ_f τs =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_virtualMutLoan,
        Value.hiddenLists_virtualMutLoan, c.cyclicSnapshot_hiddenLists]
  | fakeMutLoan α c =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_fakeMutLoan, Value.hiddenLists_fakeMutLoan,
        c.cyclicSnapshot_hiddenLists]
  | shrLoan vis ℓ α c =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_shrLoan, Value.hiddenLists_shrLoan,
        c.cyclicSnapshot_hiddenLists]
  | shrBorrow ℓ α₀ τ₀ α τ =>
      rw [Value.cyclicSnapshot,
        Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))))),
        Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))))]
  | deadShrBorrow α τ₀ τ => rw [Value.cyclicSnapshot]
  | bot c τ =>
      cases c with
      | none => rw [Value.cyclicSnapshot, Value.cyclicSnapshotOpt]
      | some c =>
          rw [Value.cyclicSnapshot, Value.cyclicSnapshotOpt, Value.hiddenLists_botSome,
            Value.hiddenLists_botSome, c.cyclicSnapshot_hiddenLists]
  | adt T n cons αs τs vs ηs τ_h_0? =>
      rw [Value.cyclicSnapshot]
      have hlen := Values.cyclicSnapshot_length bases hidden A vs
      have hlenR := SnapTable.realizeFields_length bases hidden A T n (cons || !ηs.isEmpty) αs τs
        (Values.cyclicSnapshot bases hidden A vs)
      have hfield : ∀ i (hi : i < vs.length) (hi' : i < (bases.realizeFields hidden A T n
          (cons || !ηs.isEmpty) αs τs (Values.cyclicSnapshot bases hidden A vs)).length),
          (bases.realizeFields hidden A T n (cons || !ηs.isEmpty) αs τs
            (Values.cyclicSnapshot bases hidden A vs))[i].hiddenLists = vs[i].hiddenLists := by
        intro i hi hi'
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        rw [SnapTable.realizeFields_getElem, Values.cyclicSnapshot_get bases hidden A vs i hi,
          (bases.realizeAt_realized hidden A T n (cons || !ηs.isEmpty) αs τs i
            (vs[i].cyclicSnapshot bases hidden A)).hiddenLists_eq,
          vs[i].cyclicSnapshot_hiddenLists]
      apply Finset.Subset.antisymm
      · refine Value.hiddenLists_adt_subset (fun η hη => Value.mem_hiddenLists_adt hη)
          (fun i hi => ?_)
        have hi₀ : i < vs.length := by omega
        rw [hfield i hi₀ hi]
        exact Value.hiddenLists_adt_get i hi₀
      · refine Value.hiddenLists_adt_subset (fun η hη => Value.mem_hiddenLists_adt hη)
          (fun i hi => ?_)
        have hi' : i < (bases.realizeFields hidden A T n (cons || !ηs.isEmpty) αs τs
            (Values.cyclicSnapshot bases hidden A vs)).length := by omega
        have h := Value.hiddenLists_adt_get (T := T) (n := n)
          (cons := cons || (hidden && ηs.isEmpty))
          (αs? := if !cons && hidden && ηs.isEmpty then none else αs) (τs := τs) (ηs := ηs)
          (τ_h_0? := τ_h_0?) i hi'
        rw [hfield i hi hi'] at h
        exact h
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      rw [Value.cyclicSnapshot,
        Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl⟩)))),
        Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl⟩))))]
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_resLoan, Value.hiddenLists_resLoan,
        c.cyclicSnapshot_hiddenLists]
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      rw [Value.cyclicSnapshot,
        Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩))))))),
        Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩)))))))]
  | activatedResLoan α p c β f l =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_activatedResLoan,
        Value.hiddenLists_activatedResLoan, l.cyclicSnapshot_hiddenLists]
  | activatedResBorrow α p β f b =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_activatedResBorrow,
        Value.hiddenLists_activatedResBorrow, b.cyclicSnapshot_hiddenLists]
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      rw [Value.cyclicSnapshot, Value.hiddenLists_cyclicResLoan, Value.hiddenLists_cyclicResLoan,
        c.cyclicSnapshot_hiddenLists]
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      rw [Value.cyclicSnapshot,
        Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)))))))),
        Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))))))]
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    simp_wf <;> omega

mutual
/-- Frozen named regions keep their structural forget constraints even when
    the constraint's index differs from the region's local typing index. -/
theorem Value.cyclicSnapshot_frozen_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_f : LftCtx}
    {Α Α_f : BC.LftSet} {allow inside : Bool} {v : Value}
    {bases : SnapTable} (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hw : (v.cyclicSnapshot bases hidden Α).WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ Α bases) (hs : v.SnapSmaller D Δ Γ bases)
    (hfr : v.Frozen Γ) (hΓf : BC.Ctx.Le Γ Γ_f)
    (hf : Forgettable D Δ Γ_f Α_f inside v) :
    Forgettable D Δ Γ_f Α_f inside (v.cyclicSnapshot bases hidden Α) := by
  have hctx := hb.ctx
  subst hctx
  cases hf with
  | @ifThenElse _ Α_f inside source child s b τ_i_0 τ he hc =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .ifThenElse rfl
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.1 hw.1
          (hb.subread (.ifThenElse rfl rfl (.base rfl rfl)))
          (hs.mono (Value.sizeOf_childAt (e := .ifThenElse) rfl)) hfr.1 hΓf hc)
  | resLoan he hnl hV hHl hloc hgv hpre hsub hf hfuture =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      rename_i c res vis ℓ α₀ β₀ α β p κ_c τ_c f ts H V
      have hbc := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .resLoan res ℓ α₀ α p c vis β₀ β f ts)
        (e := .loan) rfl
      have hl := c.cyclicSnapshot_hiddenLists bases hidden
        (BC.LftSet.filterLe bases.ctx (some α₀) Α)
      have hr := c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.1 hw.2.2.2.1 hbc (hs.mono hlt)
      have ho := (hs.child (e := .loan) rfl hv.2.2.2.1 hbc hidden).1
      obtain ⟨V', H', hHV, hk'⟩ := KillStep.move (.cyclicRepr hr ho (hv.2.2.2.1.weak hD) rfl rfl rfl rfl)
        (KillStep.intro hV hHl hloc hgv hpre hsub)
      refine Forgettable.resLoan_of_killStep (Value.NotInHiddenLists.transport hnl hHV hl) hk' ?_
        hfuture
      rw [hHV]
      exact Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.2.2.1 hw.2.2.2.1 hbc
        (hs.mono hlt) hfr.2.2.2.2.1 (hΓf.trans (LftCtx.ctxLe_self_extendC Γ_f _)) hf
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
            .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              (latestFuture_replicate_le (.refl rfl) (hb.rb (.base rfl rfl)).2).of_empty_alpha
          have hwbc : (BC.Value.mutBorrow β f
              (latestFuture p (List.replicate ts.length (bases.bview ℓ)))).WellFormed
                D Δ.toBC :=
            BC.Value.WellFormed.mutBorrow_iff.mpr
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
            .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              (latestFuture_replicate_le (.refl rfl) (hb.crb (.base rfl rfl)).2).of_empty_alpha
          have hwbc : (BC.Value.mutBorrow β f
              (latestFuture p (List.replicate ts.length (bases.bview ℓ)))).WellFormed
                D Δ.toBC := by
            simpa only [Value.toBC] using (hw.weak hD).toBCWF
          exact BC.Forgettable.of_subtype (hsub.mono hΓf) hf
  | @activatedResLoan _ Α_f inside v l α β p c f he htype hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hfl := Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.2.1 hw.2.2.1
        (hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2.2.1 hΓf hf
      refine .activatedResLoan rfl ?_ hfl
      cases hidden with
      | false => exact htype
      | true =>
          cases β with
          | some β => exact htype
          | none =>
              have he := hb.erase Α (l.cyclicSnapshot bases true Α).toBC f
              have hlw := (hw.2.2.1.weak hD).toBCWF
              have hfe := BC.Forgettable.of_subtype
                (he.le hD hlw _ _) (hfl.toBC hw.2.2.1)
              exact .mutLoan rfl hfe (.inr .empty)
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
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.1 hw.2.1
          hbc (hs.mono hlt) hfr.2.2.1 hΓf hf)
      have hwbc := (hw.weak hD).toBCWF
      simp only [Value.toBC] at hwbc
      exact BC.Forgettable.of_subtype
        (.resBorrow rfl rfl (.refl rfl) (.refl rfl) (BC.Subtype.of_empty_alpha (hrep.2.1.mono hΓf))
          (.refl rfl)) htype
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
      exact Value.cyclicSnapshot_frozen_forgettable hidden hD (Values.WellFormed.get hv i hi₀)
        (by simpa only [Values.cyclicSnapshot_get bases hidden _ vs i hi₀] using
          Values.WellFormed.get hw i hi)
        (hb.subread_at
          (Read.fieldTuple rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
          (Value.alphaAt_fieldTuple hi₀))
        (hs.mono (Value.sizeOf_childAt (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi₀])))
        (Values.FrozenIn.get hfr i hi₀) hΓf (hf i hi₀)
  | @mutBorrow _ Α_f inside v c ℓ β₀ β τ_p_0 τ_p κ_c τ_c H V heq hnl hV hHl hloc hgv hpre hsub hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hbc := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .mutBorrow ℓ β₀ β τ_p_0 τ_p c) (e := .deref) rfl
      have hl := c.cyclicSnapshot_hiddenLists bases hidden
        (BC.LftSet.filterLe bases.ctx (some β₀) Α)
      have hr := c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.1 hw.2.2.2.1 hbc (hs.mono hlt)
      have ho := (hs.child (e := .deref) rfl hv.2.2.2.1 hbc hidden).1
      obtain ⟨V', H', hHV, hk'⟩ := KillStep.move (.cyclicRepr hr ho (hv.2.2.2.1.weak hD) rfl rfl rfl rfl)
        (KillStep.intro hV hHl hloc hgv hpre hsub)
      refine Forgettable.mutBorrow_of_killStep (Value.NotInHiddenLists.transport hnl hHV hl) hk' ?_
      rw [hHV]
      exact Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.2.2.1 hw.2.2.2.1 hbc
        (hs.mono hlt) hfr.2.2.2.2 (hΓf.trans (LftCtx.ctxLe_self_extendC Γ_f _)) hf
  | deadMutBorrow heq =>
      subst v
      exact .deadMutBorrow (by rw [Value.cyclicSnapshot])
  | mutLoan heq hf =>
      subst v
      exact .mutLoan (by rw [Value.cyclicSnapshot]) hf
  | cyclicMutLoan heq hf =>
      subst v
      exact hfr.elim
  | cyclicMutBorrow heq =>
      subst v
      exact .cyclicMutBorrow (by rw [Value.cyclicSnapshot])
  | virtualMutLoan heq hloan hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .virtualMutLoan rfl hloan (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.1
        hw.1 (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2.2.1 hΓf hf)
  | fakeMutLoan heq hi hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .fakeMutLoan rfl hi (Value.cyclicSnapshot_frozen_forgettable hidden hD hv hw
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2 hΓf hf)
  | shrLoan heq hi hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .shrLoan rfl hi (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2 hw.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2 hΓf hf)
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
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .deref) rfl)) hfr hΓf hf)
  | @adt _ Α_f inside v T T_d n cons αs τs vs ηs τ_h_0? heq hT hα hτ hc hlen hfold hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      obtain ⟨hwvals, -, Td, hd, hshape, -⟩ := hw
      refine .adt rfl hT hshape hτ hc
        (by simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length]
          using hlen) ?_ ?_
      · intro hfalse
        obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
        subst hcons
        simpa only [Bool.not_false, Bool.true_and, hhidden, Bool.false_eq_true, ↓reduceIte]
          using hfold rfl
      · intro i hi
        have hi₀ : i < vs.length := by
          simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        have hwi := Values.WellFormed.get hwvals i hi
        rw [SnapTable.realizeFields_getElem] at hwi ⊢
        rw [Values.cyclicSnapshot_get _ _ _ _ i hi₀] at hwi ⊢
        have hbc := hb.subread_at
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
          (Value.alphaAt_fieldAdt hi₀)
        have hlt := Value.sizeOf_childAt (v := .adt T n cons αs τs vs ηs τ_h_0?) (c := vs[i])
          (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi₀])
        have hvi := Values.WellFormed.get hv.1 i hi₀
        have hwi' := vs[i].cyclicSnapshot_wellFormed_of hidden hD hvi.to_allowDead hbc
          (fun _ => rfl) (hs.mono hlt)
        have hfi := Value.cyclicSnapshot_frozen_forgettable hidden hD hvi.to_allowDead hwi'
          hbc (hs.mono hlt) (Values.FrozenIn.get hfr.1 i hi₀) hΓf (hf i hi₀)
        have hrel := bases.realizeAt_realized hidden Α T n (cons || !ηs.isEmpty) αs τs i
          (vs[i].cyclicSnapshot bases hidden Α)
        rw [hb.decls] at hrel
        exact hrel.forgettable hD (hwi'.weak hD) hfi
  | bot heq =>
      subst v
      exact .bot (by rw [Value.cyclicSnapshot])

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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
        (hr.forgettable_lower hD ho hv.2.2.2.1 hc (hbc.snapshot_allValid hD _ _) hbc.listsFree
          (hf.change_alpha_inside)).change_alpha_inside⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      cases hidden with
      | false => exact hv
      | true =>
          have hview := hb.rb (.base rfl rfl)
          have hwr := hview.1.wellFormed (Δ := Δ.toBC) hD hv.2.2.2.2.2.2.2.1
          have hwl := latestFuture_replicate_wellFormed (n := ts.length)
            hv.2.2.2.2.2.2.2.1.toL hwr.toL
          have hp := (latestFuture_replicate_le (.refl rfl) hview.2).toCompatRec hD hwl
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
          have hp := (latestFuture_replicate_le (.refl rfl) hview.2).toCompatRec hD hwl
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
          hv.2.2.2.1 hc (hbc.snapshot_allValid hD _ _) hbc.listsFree hv.2.2.2.2.1, hv.2.2.2.2.2⟩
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
                .transRule (.transRule hdec hv.2.2.2) (.mutLoanDeadLeft rfl rfl (by decide) .empty
                    (.refl rfl))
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
                    (BC.Value.WellFormed.resBorrow_iff.mp hv.1).2.2.1
                  have he := hb.erase
                    ((b.cyclicSnapshot bases true Α).toBC.currentIdx bases.ctx Α) c p
                  have hhead := hv.toBC
                  simp only [Value.toBC, BC.Value.WellFormedL] at hhead
                  have hcW := BC.Value.borrowCurrent_wellFormed (hb'.weak hD).toBCWF hproj
                  have hpw := (he.wellFormed hD hcW).toL
                  have hcl := (BC.Value.borrowCurrent_allValid (toBC_allLive (hb'.weak hD)
                    (hbc.snapshot_allValid hD _ _) rfl) hproj).toLCv
                  have hpc := ((hb.eraseLe _ _ _ hcur hcW).toCompatRec
                    hD hpw (he.lc hD (by lcv_close))).trans hhead.1
                  simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, hproj,
                    Option.map_some, Option.getD_some]
                  refine ⟨?_, hb', hrep _ (he.sound hD hcW)⟩
                  have hh := BC.Value.WellFormed.resBorrow_iff.mp hv.1
                  have hpw' : BC.Value.WellFormed D Δ.toBC
                      (bases.erase ((b.cyclicSnapshot bases true Α).toBC.currentIdx bases.ctx Α)
                        c p) := by
                    exact hpc.wf_bwd hD hh.2.2.1
                  exact BC.Value.WellFormed.resBorrow_iff.mpr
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
        Value.FrozenValue.of_frozenIn
          (by rw [Value.cyclicSnapshot_hiddenLists]; exact hf.2.2.1)
          (c.cyclicSnapshot_frozen bases hidden _ (hbc.viewsFrozen hD) hf.2.2.2), hwτ, ?_, hcopy⟩
      intro hi
      exact Value.cyclicSnapshot_frozen_forgettable hidden hD hc hc' hbc (hs.mono hlt) hf.frozen
        (BC.Ctx.Le.refl _) (hforget hi)
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hv
      | true => exact ⟨hv.1, .refl rfl, hv.2.2.1, hv.2.2.1⟩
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
      have ht := hr.compatType hD hv.2.2.2.1 hc hv.2.2.1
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
      have hf' := hr.forgettable_lower hD ho hv.1 hc (hbc.snapshot_allValid hD _ _) hbc.listsFree hf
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
  | deadMutBorrow => exact hv
  | deadShrBorrow => exact hv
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
              hv.2.2.1 hc (hbc.snapshot_allValid hD _ _) hbc.listsFree hv.1, hr.compatType hD hv.2.2.1 hc hv.2.1, hc, hv.2.2.2⟩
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
  | adt T n cons αs τs cs ηs τ_h_0? =>
      dsimp only
      obtain ⟨hcs, hhead, hdecl⟩ := hv
      have hlt : ∀ i (hi : i < cs.length),
          sizeOf cs[i] < sizeOf (Value.adt T n cons αs τs cs ηs τ_h_0?) :=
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
      obtain ⟨T_d, hT, hshape, hc, hτ, hα, hηs, hfold, hlen, hcomp, htyped, hpin, hpinNone⟩ :=
        hdecl
      have hshape' : (cons || hidden && ηs.isEmpty) = true ↔
          (if (!cons && hidden && ηs.isEmpty) = true then none else αs) = none := by
        cases cons with
        | true => simpa using hshape
        | false =>
            cases hidden with
            | false => simpa using hshape
            | true =>
                cases hη : ηs.isEmpty with
                | false => simpa [hη] using hshape
                | true => simp
      have harity : ∀ xs, (if (!cons && hidden && ηs.isEmpty) = true then none else αs) = some xs →
          xs.length = T_d.lifetimes.length := by
        intro xs hx
        split at hx
        · cases hx
        · exact hα xs hx
      have holdHeader :
          (BC.Value.adt T ((αs.getD T_d.emptyLftArgs).map BC.LftVar.ofOpt) τs).WellFormedL
            D Δ.toBC :=
        BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by
          cases αs with
          | none => simp [BC.TypeDecl.emptyLftArgs]
          | some xs => simpa using (hα xs rfl).symm, hτ.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
      have hnewHeader :
          (BC.Value.adt T (((if (!cons && hidden && ηs.isEmpty) = true then none else αs).getD
            T_d.emptyLftArgs).map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC := by
        split
        · exact BC.Value.WellFormedL.adt_iff.mpr
            ⟨⟨T_d, hT, by simp [BC.TypeDecl.emptyLftArgs], hτ.symm⟩,
              (fun _x _hx => (hhead _x _hx).toL)⟩
        · exact holdHeader
      have hlenvs : cs.length =
          (T_d.fieldTypes n (αs.getD T_d.emptyLftArgs) τs (T_d.emptyExistsArgs n)).length :=
        length_eq_fieldTypes hlen _ _ _
      /- The realized field `i`: well formed, and compatible with the declared field type. -/
      have hreal : ∀ i (hi : i < cs.length),
          (bases.realizeAt hidden Α T n (cons || !ηs.isEmpty) αs τs i
              (cs[i].cyclicSnapshot bases hidden Α)).WellFormed D Δ bases.ctx Α allow ∧
            BC.Compat D (bases.realizeAt hidden Α T n (cons || !ηs.isEmpty) αs τs i
              (cs[i].cyclicSnapshot bases hidden Α)).toBC
              (T_d.fieldTypes n (αs.getD T_d.emptyLftArgs) τs (T_d.emptyExistsArgs n))[i]! := by
        intro i hi
        have hi' : i < (T_d.fieldTypes n (αs.getD T_d.emptyLftArgs) τs
            (T_d.emptyExistsArgs n)).length := by omega
        rw [getElem!_pos _ i hi']
        have hwi := Values.WellFormed.get hcs i hi
        have hcompi := (hrep i hi).compatType hD hwi (hnew i hi) (hcomp i hi hi')
        have hgen : ∀ c, c = (cons || !ηs.isEmpty) →
            (bases.realizeAt hidden Α T n c αs τs i
                (cs[i].cyclicSnapshot bases hidden Α)).WellFormed D Δ bases.ctx Α allow ∧
              BC.Compat D (bases.realizeAt hidden Α T n c αs τs i
                (cs[i].cyclicSnapshot bases hidden Α)).toBC
                (T_d.fieldTypes n (αs.getD T_d.emptyLftArgs) τs (T_d.emptyExistsArgs n))[i] := by
          intro c hcdef
          cases c with
          | true => exact ⟨hnew i hi, hcompi⟩
          | false =>
              cases hidden with
              | false => exact ⟨hnew i hi, hcompi⟩
              | true =>
                  cases αs with
                  | none => exact ⟨hnew i hi, hcompi⟩
                  | some αs =>
                      have hcons : cons = false := by
                        cases cons with
                        | false => rfl
                        | true => simp at hcdef
                      have hηnil : ηs = [] := by
                        cases ηs with
                        | nil => rfl
                        | cons η ηs' => simp [hcons] at hcdef
                      subst hcons hηnil
                      have hex : T_d.ctorExists n = [] := by
                        by_contra hne
                        exact hfold ⟨rfl, hne⟩ rfl
                      have hempty : T_d.emptyExistsArgs n = [] := by
                        simp [BC.TypeDecl.emptyExistsArgs, hex]
                      have hallow' := hallow rfl
                      subst hallow'
                      simp only [SnapTable.realizeAt]
                      have ho := (hs.child (e := .field i)
                        (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
                        hwi (hbcs i hi) true)
                      have hlv := hb.live
                      have hi'' : i < (T_d.fieldTypes n αs τs []).length := by
                        simpa [hempty] using hi'
                      have htypedi := htyped αs ⟨rfl, rfl⟩ i hi hi''
                      obtain ⟨hle, hwr⟩ := hb.realizeLe hT
                        (List.getElem?_eq_getElem hi'') (hnew i hi) (ho.2 rfl)
                        (((hrep i hi).toBC_subtype ho.1 (hwi.weak hD)).trans htypedi)
                        (Value.toBC_LCv hD (hnew i hi) ((hbcs i hi).snapshot_allValid hD _ _))
                        (BC.TypeDecl.fieldTypes_LCv hD hT
                          (BC.Values.LCv_iff.mpr fun τ h => (hlv.2.1 τ h).toLCv) i hi'')
                      refine ⟨hwr, ?_⟩
                      simpa [hempty] using hle.toCompatRec hD hwr.toBC
        exact hgen _ rfl
      refine ⟨?_, hhead, T_d, hT, hshape', hc, hτ, harity, hηs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply Values.WellFormed.of_forall_get
        intro i hi
        have hi₀ : i < cs.length := by
          simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
        rw [SnapTable.realizeFields_getElem]
        rw [Values.cyclicSnapshot_get bases hidden _ cs i hi₀]
        exact (hreal i hi₀).1
      · intro hfalse
        obtain ⟨hcons, -⟩ := Bool.or_eq_false_iff.mp hfalse.1
        exact hfold ⟨hcons, hfalse.2⟩
      · simp only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length, hlen]
      · dsimp only
        intro i hi hi'
        have hi₀ : i < cs.length := by
          simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
        have hi₁ : i < (T_d.fieldTypes n (αs.getD T_d.emptyLftArgs) τs
            (T_d.emptyExistsArgs n)).length := by omega
        rw [SnapTable.realizeFields_getElem]
        rw [Values.cyclicSnapshot_get bases hidden _ cs i hi₀]
        have h := (hreal i hi₀).2
        rw [getElem!_pos _ i hi₁] at h
        exact BC.Compat.trans h
          (BC.TypeDecl.fieldTypes_compatRec hD hT holdHeader hnewHeader rfl
            (fun τ h => (hhead τ h).closed) (fun τ h => (hhead τ h).closed) i hi₁ hi')
      · intro xs hxs
        obtain ⟨hxs, hfalse⟩ := hxs
        obtain ⟨hcons, hhid⟩ := Bool.or_eq_false_iff.mp hfalse
        subst hcons
        simp only [Bool.not_false, Bool.true_and, hhid, Bool.false_eq_true, ↓reduceIte] at hxs
        subst hxs
        dsimp only
        intro i hi hi'
        have hi₀ : i < cs.length := by
          simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
        rw [SnapTable.realizeFields_getElem]
        have hid : ∀ c, c = (false || !ηs.isEmpty) →
            bases.realizeAt hidden Α T n c (some xs) τs i (cs[i].cyclicSnapshot bases hidden Α) =
              cs[i].cyclicSnapshot bases hidden Α := by
          intro c hcdef
          cases c with
          | true => rfl
          | false =>
              cases hidden with
              | false => rfl
              | true =>
                  simp only [Bool.false_or] at hcdef
                  simp [hcdef] at hhid
        rw [Values.cyclicSnapshot_get bases hidden _ cs i hi₀, hid _ rfl]
        have hwi := Values.WellFormed.get hcs i hi₀
        exact (hrep i hi₀).hasType_lower (.refl _)
          (hs.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi₀])
            hwi (hbcs i hi₀) hidden).1
          (hwi.weak hD) (htyped xs ⟨rfl, rfl⟩ i hi₀ hi')
      · intro xs hxs
        obtain ⟨hxs, hfalse, hne⟩ := hxs
        obtain ⟨hcons, hhid⟩ := Bool.or_eq_false_iff.mp hfalse
        subst hcons
        simp only [Bool.not_false, Bool.true_and, hhid, Bool.false_eq_true, ↓reduceIte] at hxs
        exact hpin xs ⟨hxs, rfl, hne⟩
      · intro hor
        rcases hor with hc' | hnil
        · rcases Bool.or_eq_true_iff.mp hc' with hcons | hhid
          · exact hpinNone (Or.inl hcons)
          · have hη := (Bool.and_eq_true_iff.mp hhid).2
            exact hpinNone (Or.inr (List.isEmpty_iff.mp hη))
        · exact hpinNone (Or.inr hnil)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Recover representation from source bounds and the constructed local
    target WF. Whole-binding checks and same-target cyclic pairs remain separate. -/
theorem Value.cyclicSnapshot_repr_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
            fun τ hτ => .transRule hview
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
                .transRule (.transRule hdec hv.2.2.2) (.mutLoanDeadLeft rfl rfl (by decide) .empty
                    (.refl rfl))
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
      | false => exact ⟨rfl, .refl rfl, ts, List.forall₂_sharedSubtype_refl ts, ViewExt.refl⟩
      | true =>
          refine ⟨rfl, .refl rfl, _, ?_, ViewExt.refl⟩
          have hview := (hb.crb (.base rfl rfl)).1.shared hD hv.2.2.2.2.2.2.1 bases.ctx
          have hbelow : ∀ τ ∈ ts, BC.SharedSubtype D Δ.toBC bases.ctx (bases.bview ℓ) τ :=
            fun τ hτ => .transRule hview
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
      | false => exact ⟨rfl, rfl, rfl, rfl, .refl rfl⟩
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
  | deadMutBorrow => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | deadShrBorrow => exact ⟨rfl, rfl, rfl⟩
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
        fun τ hτ => .transRule hview (.transRule hsh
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
  | adt T n cons αs τs cs ηs τ_h_0? =>
      have hall : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ bases.ctx cs[i] (bases.realizeAt hidden Α T n (cons || !ηs.isEmpty) αs
            τs i (cs[i].cyclicSnapshot bases hidden Α)) := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have hwi := Values.WellFormed.get hv.1 i hi
        have hbc := hb.subread_at
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
          (Value.alphaAt_fieldAdt hi)
        have hlt := Value.sizeOf_childAt (v := .adt T n cons αs τs cs ηs τ_h_0?) (c := cs[i])
          (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
        have hnew := cs[i].cyclicSnapshot_wellFormed_of hidden hD hwi.to_allowDead hbc
          (fun _ => rfl) (hs.mono hlt)
        have hrel := bases.realizeAt_realized hidden Α T n (cons || !ηs.isEmpty) αs τs i
          (cs[i].cyclicSnapshot bases hidden Α)
        rw [hb.decls] at hrel
        exact (cs[i].cyclicSnapshot_repr_of hidden hD hwi.to_allowDead hnew hbc
          (hs.mono hlt)).realized hrel (hnew.weak hD)
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · cases hidden with
        | false => exact Or.inl ⟨by simp, by simp⟩
        | true =>
            cases cons with
            | true => exact Or.inl ⟨rfl, rfl⟩
            | false =>
                cases hη : ηs.isEmpty with
                | false => exact Or.inl ⟨by simp, by simp⟩
                | true =>
                    refine Or.inr ⟨rfl, by simp, by simp, ?_⟩
                    intro T_d hT
                    obtain ⟨-, -, T_d', hT', -, -, -, -, -, hfold, -⟩ := hv
                    obtain rfl := hT.unique hT'
                    by_contra hne
                    exact hfold ⟨rfl, hne⟩ (List.isEmpty_iff.mp hη)
      · exact CyclicReprList.of_getElem
          (by simp only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length])
          fun i hi => by
            simpa only [SnapTable.realizeFields_getElem,
              Values.cyclicSnapshot_get bases hidden Α cs i hi] using hall i hi
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end

/-- In hidden mode the pass exposes every ADT (except folded values with a non-empty
    hidden list), including the realized fields. -/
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
  | adt T n cons αs τs cs ηs τ_h_0? =>
      refine ⟨?_, Values.Exposed.of_get fun i hi => ?_⟩
      · cases hη : ηs.isEmpty with
        | true => exact Or.inl (by simp)
        | false => exact Or.inr (fun h => by simp [h] at hη)
      have hi₀ : i < cs.length := by
        simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      rw [SnapTable.realizeFields_getElem]
      rw [Values.cyclicSnapshot_get bases true A cs i hi₀]
      exact (bases.realizeAt_realized true A T n (cons || !ηs.isEmpty) αs τs i _).exposed
        (cs[i].cyclicSnapshot_exposed bases A)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- The image facts and the exposure of the pass. -/
theorem Value.cyclicSnapshot_ordinaryBases
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
          .refl rfl⟩
    | true =>
        exact ⟨_, by simp only [Value.cyclicSnapshot, ↓reduceIte],
          latestFuture_replicate_le (.refl rfl) (hb.rb (.base rfl rfl)).2⟩
  case crb =>
    intro ℓ Α_c β₀ β f₀ f p ts he
    subst he
    cases hidden with
    | false =>
        exact ⟨p, ts, by simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte],
          .refl rfl⟩
    | true =>
        exact ⟨p, _, by simp only [Value.cyclicSnapshot, ↓reduceIte],
          latestFuture_replicate_le (.refl rfl) (hb.crb (.base rfl rfl)).2⟩
  case adt =>
    intro T n αs τs cs ηs τ_h_0? he
    subst he
    obtain ⟨hcs, -, T_d, hT, hshape, hn, -, hα, -, hfold, hlen, -, htyped, -, -⟩ := hv
    cases hidden with
    | false =>
        rw [Value.cyclicSnapshot]
        cases αs with
        | none =>
            exact .refl (by simp only [Value.toBC, Bool.or_false, Bool.not_false,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
        | some αs =>
            exact .refl (by simp only [Value.toBC, Bool.or_false, Bool.not_false,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
    | true =>
        cases αs with
        | none => exact absurd (hshape.mpr rfl) (by simp)
        | some αs =>
            cases hη : ηs.isEmpty with
            | false =>
                rw [Value.cyclicSnapshot]
                exact .refl (by simp only [Value.toBC, Bool.false_or, Bool.not_false,
                  Bool.true_and, hη, Bool.false_eq_true, ↓reduceIte])
            | true =>
                have hηnil : ηs = [] := List.isEmpty_iff.mp hη
                subst hηnil
                have hex : T_d.ctorExists n = [] := by
                  by_contra hne
                  exact hfold ⟨rfl, hne⟩ rfl
                rw [Value.cyclicSnapshot]
                simp only [Bool.false_or, Bool.not_false, Bool.true_and, List.isEmpty_nil,
                  ↓reduceIte, Value.toBC]
                have hl := length_eq_fieldTypes hlen αs τs []
                refine .consAdt rfl (by rw [coeLft_eq_map]) hT (by simpa using hα αs rfl) rfl
                  (fun _ _ => .refl rfl) hn hex rfl
                  (by simp [SnapTable.realizeFields_length, Values.cyclicSnapshot_length, hl]) ?_
                intro i hi
                have hi₀ : i < cs.length := by
                  simpa only [List.length_map, SnapTable.realizeFields_length,
                    Values.cyclicSnapshot_length] using hi
                have hi' : i < (T_d.fieldTypes n αs τs []).length := by omega
                have hwi := (Values.WellFormed.get hcs i hi₀).to_allowDead
                have hbc := hb.subread_at
                  (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
                  (Value.alphaAt_fieldAdt hi₀)
                have hci : (Value.adt T n false (some αs) τs cs [] τ_h_0?).childAt (.field i) =
                    some cs[i] := by
                  simp only [Value.childAt, List.getElem?_eq_getElem hi₀]
                have hlt := Value.sizeOf_childAt hci
                have hnew := cs[i].cyclicSnapshot_wellFormed_of true hD hwi hbc (fun _ => rfl)
                  (hs.mono hlt)
                have hrep := cs[i].cyclicSnapshot_repr_of true hD hwi hnew hbc (hs.mono hlt)
                have ho := hs.child hci hwi hbc true
                have hlv := hb.live
                have htypedi := htyped αs ⟨rfl, rfl⟩ i hi₀ (by simpa using hi')
                obtain ⟨hle, -⟩ := hb.realizeLe hT (List.getElem?_eq_getElem hi') hnew (ho.2 rfl)
                  ((hrep.toBC_subtype ho.1 (hwi.weak hD)).trans htypedi)
                  (Value.toBC_LCv hD hnew (hbc.snapshot_allValid hD _ _))
                  (BC.TypeDecl.fieldTypes_LCv hD hT
                    (BC.Values.LCv_iff.mpr fun τ h => (hlv.2.1 τ h).toLCv) i hi')
                simpa only [List.getElem_map, SnapTable.realizeFields_getElem,
                  Values.cyclicSnapshot_get bases true Α cs i hi₀, SnapTable.realizeAt,
                  Bool.false_or, List.isEmpty_nil, Bool.not_true] using hle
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ Γ Α allow) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hallow : hidden = true → allow = true) :
    (v.cyclicSnapshot bases hidden Α).WellFormed D Δ Γ Α allow :=
  v.cyclicSnapshot_wellFormed_of hidden hD hv hb hallow
    fun c _ hidden' _ hc hbc => c.cyclicSnapshot_ordinaryBases hidden' hD hc hbc

/-- Construct target WF before recovering the source-only representation witness. -/
theorem Value.cyclicSnapshot_repr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (bases : SnapTable) (hD : D.WellFormed)
    (hv : (Value.adt T n false (some αs) τs [] [] none).WellFormed D Δ Γ Α allow)
    (hb : (Value.adt T n false (some αs) τs [] [] none).SnapshotBounds D Δ Γ Α bases)
    (hallow : allow = true) :
    (Value.adt T n false (some αs) τs [] [] none).cyclicSnapshot bases true Α =
        .adt T n true none τs [] [] none ∧
    Value.WellFormed D Δ Γ Α (.adt T n true none τs [] [] none) allow ∧
    CyclicRepr D Δ Γ (.adt T n false (some αs) τs [] [] none)
      (.adt T n true none τs [] [] none) := by
  have he : (Value.adt T n false (some αs) τs [] [] none).cyclicSnapshot bases true Α =
      .adt T n true none τs [] [] none := by
    simp only [Value.cyclicSnapshot, Values.cyclicSnapshot, Bool.false_or,
      Bool.not_false, Bool.true_and, List.isEmpty_nil, ↓reduceIte, SnapTable.realizeFields,
      List.mapIdx_nil]
  exact ⟨he, he ▸ Value.cyclicSnapshot_wellFormed _ true hD hv hb (fun _ => hallow),
    he ▸ Value.cyclicSnapshot_repr _ true hD hv hb⟩

private theorem snapshot_unchanged_metadata_regression
    (bases : SnapTable) (T : String) (n : Nat)
    (αs : Option (List (Option Lifetime))) (τs : List BC.Value) :
    (Value.adt T n false αs τs [] [] none).cyclicSnapshot bases false ∅ =
        .adt T n false αs τs [] [] none ∧
    (Value.adt T n true αs τs [] [] none).cyclicSnapshot bases true ∅ =
        .adt T n true αs τs [] [] none := by
  simp only [Value.cyclicSnapshot, Values.cyclicSnapshot, Bool.false_or,
    Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.true_or,
    Bool.false_eq_true, ↓reduceIte, SnapTable.realizeFields, List.mapIdx_nil, and_self]

end BorrowCheck.LLBCA

end
