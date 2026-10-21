module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshot
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotValid
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem bcLCv_of_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Value}
    (h : τ.WellFormed D Δ) : τ.Closed :=
  BC.Value.WellFormed.closed _ h

/-- Materialize an empty-future activated loan from (an erasure of) the prepared
    payload's actual image, using a compatible annotation change. -/
theorem Value.materialize_activatedResLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {α : Option Lifetime} {p c f f' : BC.Value} {v w : Value}
    (hD : D.WellFormed)
    (hv : (Value.activatedResLoan α p c none f v).WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow)
    (hf' : BC.Subtype D Δ.toBC Γ Α w.toBC f')
    (hle : SubtypeGhost D Δ Γ ∅ f' f) :
    (Value.activatedResLoan α p c none f' w).WellFormed D Δ Γ Α allow := by
  have hw' : f'.WellFormedL D Δ.toBC := (hf'.wellFormedL_iff hD).mp hw.toBC
  have hcomp := hle.toCompatRec hD hw'
  have hhead := hv.2.1
  rw [BC.Value.WellFormed.resLoan_iff] at hhead
  have hw'' : f'.WellFormed D Δ.toBC := hf'.wf_fwd hD (hw.weak hD).toBCWF
  have hhead' : (BC.Value.resLoan α p c none f').WellFormed D Δ.toBC :=
    BC.Value.WellFormed.resLoan_iff.mpr
      ⟨hhead.1, hhead.2.1.trans hcomp.symm, hhead.2.2.1, hhead.2.2.2.1, hw'', hhead.2.2.2.2.2⟩
  exact ⟨hv.1, hhead', hw, .mutLoanSame rfl rfl (SubtypeMixed.of_bc_le_any hf' (BC.Ctx.Le.refl _))⟩

/-- Mixed forgettability moves backwards along a BC subtyping (lifted by `of_bc`). -/
private theorem forgettableM_of_subtypeRecV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {Α : BC.LftSet} {inside : Bool} {a b : BC.Value}
    (hD : D.WellFormed) (hwa : a.WellFormedL D Δ.toBC) (hlc : a.Closed)
    (h : BC.Subtype D Δ.toBC Γ Α a b) (hb : ForgettableMixed D Δ Γ G .circ Α inside b) :
    ForgettableMixed D Δ Γ G .circ Α inside a :=
  SubtypeMixed.forgettable_leftRec hD hwa hlc (SubtypeMixed.of_bc h) hb

/-- `BC.SubtypeTF.borrowCurrent_idx` along `⊢_G`: a live borrow subtype compares the
    loan-spine current projection of its source with the borrow's current at the index of
    the projection, and any type above the projection at that index can replace the
    current. -/
private theorem SubtypeMixedTFP.borrowCurrent_idx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {G : Finset Lifetime} {ε : Polarity} {Γ : LftCtx} {Α : BC.LftSet}
    {source promise current selected : BC.Value} {β : Lifetime}
    (h : SubtypeMixedTFP D Δ G ε Γ Α source (.mutBorrow (some β) promise current))
    (hproj : source.borrowCurrent = some selected) :
    SubtypeMixed D Δ Γ G ε (source.currentIdx Γ.toLftCtx Α) selected current ∧
      ∀ c', SubtypeMixed D Δ Γ G ε (source.currentIdx Γ.toLftCtx Α) selected c' →
        SubtypeMixed D Δ Γ G ε Α source (.mutBorrow (some β) promise c') := by
  generalize ht : BC.Value.mutBorrow (some β) promise current = target at h
  induction h using SubtypeMixedTFP.rec (motive_2 := fun _ _ _ _ _ => True)
      generalizing β promise current selected with
  | adtVia _ _ _ _ _ _ _ _ hy =>
      subst ht
      exact absurd hy.toSubtype.pkill.toShape (by simp [BC.Value.shape])
  | literalValue hs ho =>
      have he := ht.trans ho
      simp [BC.Literal.Val.toType] at he
  | symbolicElim hs ho | symbolicSubtype hs ho | ifThenElse hs ho =>
      cases ht.trans ho
  | symbolicLeft hs hi ih =>
      subst hs
      cases hproj
  | refl he =>
      cases he
      cases ht
      cases Option.some.inj hproj
      exact ⟨.refl rfl, fun c' hc' => .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hc'⟩
  | mutBorrow hs ho hl hp hc ihp ihc =>
      subst hs
      have hx := ht.trans ho
      injection hx
      subst_free
      cases Option.some.inj hproj
      simp only [BC.Value.currentIdx, BC.LftVar.toFree?_monadLift]
      exact ⟨hc.toSubtype, fun c' hc' => .mutBorrow rfl rfl hl hp.toSubtype hc'⟩
  | resLoanLeft hs hpc hcf hcs hce hf hi ih =>
      subst hs
      obtain ⟨hcur, hrep⟩ := ih hproj ht
      refine ⟨hcur, fun c' hc' => .transRule ?_ (hrep c' hc')⟩
      exact (SubtypeMixedTFP.resLoanLeft rfl hpc hcf hcs hce hf (.refl rfl)).toSubtype
  | resBorrowLeft hs hd hi ih =>
      subst hs
      obtain ⟨hcur, hrep⟩ := ih hproj ht
      refine ⟨hcur, fun c' hc' => .transRule ?_ (hrep c' hc')⟩
      exact (SubtypeMixedTFP.resBorrowLeft rfl hd (.refl rfl)).toSubtype
  | mutLoanDeadLeft hs ho hd hi ih =>
      subst hs
      obtain ⟨hcur, hrep⟩ := ih hproj (ht.trans ho)
      refine ⟨hcur, fun c' hc' => .transRule ?_ (hrep c' hc')⟩
      exact (SubtypeMixedTFP.mutLoanDeadLeft rfl rfl hd (.refl rfl)).toSubtype
  | shrLoanDeadLeft hs ho hd hi ih =>
      subst hs
      obtain ⟨hcur, hrep⟩ := ih hproj (ht.trans ho)
      refine ⟨hcur, fun c' hc' => .transRule ?_ (hrep c' hc')⟩
      exact (SubtypeMixedTFP.shrLoanDeadLeft rfl rfl hd (.refl rfl)).toSubtype
  | shrLoanSubsumed hs ho hm hl hi ih =>
      subst hs
      obtain ⟨hcur, hrep⟩ := ih hproj (ht.trans ho)
      refine ⟨hcur, fun c' hc' => .transRule ?_ (hrep c' hc')⟩
      exact (SubtypeMixedTFP.shrLoanSubsumed rfl rfl hm hl (.refl rfl)).toSubtype
  | shrBorrow hs ho | mutLoan hs ho | shrLoan hs ho | resLoan hs ho | resBorrow hs ho
  | resLoanRight ho | resBorrowRight ho | box hs ho | tuple hs ho | bot hs ho
  | mutLoanRight hs ho | mutLoanSame hs ho | shrLoanRight hs ho
  | adt hs ho | cons hs ho | consAdt hs ho | adtStruct hs ho | adtStructAdt hs ho
  | fnPtr hs ho =>
      cases ht.trans ho
  | covariant hi ih | contravariant hi ih | invariant hi hi' ih ih' => trivial

theorem CyclicRepr.hasType_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {G : Finset Lifetime}
    {Α : BC.LftSet} {v w : Value} {τ : BC.Value}
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet Γ.ghosts) (Γ'.toLftCtx.killSet G))
    (h : CyclicRepr D Δ Γ v w) (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (ht : HasTypeMixed D Δ Γ' G .circ Α v τ) :
    HasTypeMixed D Δ Γ' G .circ Α w τ :=
  SubtypeMixed.transRule ((h.toBC_subtype hb).mono hΓ hK) ht

/-- The snapshot `w` of a value `v` (`CyclicRepr`) replaces `v` as the payload of a virtual
    mutable loan, of a cyclic pair or of an activated reservation, so the snapshot comparison
    `w ≤ v` is used in a link, read at `±Γ` (the protection context of the representation's own
    context `Γ`; every caller reads it there, in `Γ` itself or in `kill(Γ, α₀)`). It is
    `CyclicRepr.toBC_link_of`, from the `±Γ` facts of the pass (`CyclicRepr.LinkBases`,
    produced by `Value.cyclicSnapshot_ordinaryBases`). -/
theorem CyclicRepr.toBC_link
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {G : Finset Lifetime}
    {Α : BC.LftSet} {v w : Value}
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hG : G ⊆ Γ.ghosts)
    (h : CyclicRepr D Δ Γ v w) (hb : CyclicRepr.LinkBases D Δ Γ v w)
    (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts G := by dropDead_tac) :
    SubtypeMixed D Δ Γ' G (.pm Γ) Α w.toBC v.toBC :=
  h.toBC_link_of hΓ hG hb hd

/-- `CyclicRepr.hasType_lower` for a link (read at `±Γ`). -/
theorem CyclicRepr.hasType_lower_link
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {G : Finset Lifetime}
    {Α : BC.LftSet} {v w : Value} {τ : BC.Value}
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hG : G ⊆ Γ.ghosts)
    (h : CyclicRepr D Δ Γ v w) (hb : CyclicRepr.LinkBases D Δ Γ v w)
    (ht : HasTypeMixed D Δ Γ' G (.pm Γ) Α v τ)
    (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts G := by dropDead_tac) :
    HasTypeMixed D Δ Γ' G (.pm Γ) Α w τ :=
  SubtypeMixed.transRule (CyclicRepr.toBC_link hΓ hG h hb hd) ht

theorem CyclicRepr.forgettable_lower
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow inside : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow) {Γv : BC.LftCtx} (hwv : w.AllValidLifetimes Γv)
    (hf : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ Α inside w := by
  exact transportForgettableBackward hD hw hwv rfl
    (SubtypeMixed.forgettable_leftRec hD hw.toBC hw.toBC_closed
      (h.toBC_subtype hb) (hf.toBC hv))

/-- `CyclicRepr.forgettable_lower` at `inside = true`, where the forgettability
    index is inert: the values may be well formed at any index `Α_w`. -/
theorem CyclicRepr.forgettable_lower_inside
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α Α_w : BC.LftSet} {allow : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α_w allow)
    (hw : w.WellFormed D Δ Γ Α_w allow) {Γv : BC.LftCtx} (hwv : w.AllValidLifetimes Γv)
    (hf : Forgettable D Δ Γ Α true v) :
    Forgettable D Δ Γ Α true w :=
  (transportForgettableBackward hD hw hwv rfl
    (SubtypeMixed.forgettable_leftRec (Α := Α_w) hD hw.toBC hw.toBC_closed
      (h.toBC_subtype hb) (hf.toBC hv).change_alpha_inside)).change_alpha
    (fun _ _ => Or.inl rfl)

/-- `CyclicRepr.forgettable_lower` at `±Γ` (RC-16a), through the `±` link
    `CyclicRepr.toBC_link` (PN-TODO(PS-7-snapshot)). -/
theorem CyclicRepr.forgettable_lower_pm
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow inside : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.LinkBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow)
    (hw : w.WellFormed D Δ Γ Α allow) {Γv : BC.LftCtx} (hwv : w.AllValidLifetimes Γv)
    (hf : ForgettablePol D Δ Γ (.pm Γ) Α inside v) :
    ForgettablePol D Δ Γ (.pm Γ) Α inside w :=
  transportForgettableBackwardPol (Or.inr rfl) hD hw hwv rfl
    (ForgettableMixed.of_subtypeCP hD (Or.inr rfl) hw.toBC hw.toBC_closed
      (h.toBC_link (.refl _) subset_rfl hb) (hf.toBC hv))

/-- `CyclicRepr.forgettable_lower_inside` at `±Γ` (RC-16a). -/
theorem CyclicRepr.forgettable_lower_inside_pm
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α Α_w : BC.LftSet} {allow : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.LinkBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α_w allow)
    (hw : w.WellFormed D Δ Γ Α_w allow) {Γv : BC.LftCtx} (hwv : w.AllValidLifetimes Γv)
    (hf : ForgettablePol D Δ Γ (.pm Γ) Α true v) :
    ForgettablePol D Δ Γ (.pm Γ) Α true w :=
  (transportForgettableBackwardPol (Or.inr rfl) hD hw hwv rfl
    (ForgettableMixed.of_subtypeCP (Α := Α_w) hD (Or.inr rfl) hw.toBC hw.toBC_closed
      (h.toBC_link (.refl _) subset_rfl hb) (hf.toBC hv).change_alpha_inside)).change_alpha
    (fun _ _ => Or.inl rfl)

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

set_option hygiene false in
/-- The image of a sub-value of the validated value `d` is closed outside its
    layout annotations. -/
local macro "lcv_d" : tactic => `(tactic| first
  | lcv_close
  | (have hdl := Value.toBC_LCv hD hwd hvd
     try simp only [Value.toBC] at hdl
     lcv_close))

/-- Realization keeps a value forgettable: every replaced BC annotation lies below the
    old one, and BC forgettability is downward closed. -/
theorem Value.Realized.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Γ' : LLBCA.LftCtx}
    {s d : Value} (hD : D.WellFormed) (h : Value.Realized D Γ s d) :
    ∀ {Α Α' : BC.LftSet} {allow inside : Bool} {Γv : BC.LftCtx}, d.WellFormed D Δ Γ' Α' allow →
      d.AllValidLifetimes Γv →
      Forgettable D Δ Γ' Α inside s → Forgettable D Δ Γ' Α inside d := by
  induction h with
  | refl he =>
      subst he
      exact fun _ _ hf => hf
  | tuple hv hw hlen _ ih =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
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
            ih i (by omega) (Values.WellFormed.get hwd i hi) (Values.AllValidLifetimes.get hvd i hi)
              (hall i (by omega))
  | adt hv hw hlen _ ih =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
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
            ih i (by omega) (Values.WellFormed.get hwd.2.1 i hi)
              (Values.AllValidLifetimes.get hvd.adt_fields i hi) (hall i (by omega))
  | box hv hw _ ih =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | box he hc =>
          cases he
          exact .box rfl (ih hwd hvd hc)
  | fakeMutLoan hv hw _ ih =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | fakeMutLoan he hi hc =>
          cases he
          exact .fakeMutLoan rfl hi (ih hwd hvd.2 hc)
  | mutBorrow hv hw hr ih =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | mutBorrow he hsub hc =>
          cases he
          exact .mutBorrow rfl (SubtypeMixed.transRule (SubtypeMixed.of_bc (hr.toBC_le Δ.toBC _ ∅)) hsub) (ih hwd.2.2.2.1 hvd.2.2.2.2 hc)
  | shrLoan hv hw hvis _ ih =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | mutBorrow he | adt he | ifThenElse he | fnPtr he =>
          cases he
      | shrLoan he hi hc =>
          cases he
          refine .shrLoan rfl ?_ (ih hwd.2 hvd.2 hc)
          rcases hvis with rfl | rfl
          · exact hi
          · intro h
            cases h
  | ifThenElse hv hw _ hτ ih =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he
      | mutBorrow he | adt he | fnPtr he =>
          cases he
      | ifThenElse he hc ht =>
          cases he
          refine .ifThenElse rfl (ih hwd.1 hvd.1 hc)
            (forgettableM_of_subtypeRecV hD hwd.2.1.toL (bcLCv_of_wellFormed hwd.2.1)
              (hτ.le Δ.toBC _ _) ht)
  | mutLoan hv hw hs =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | cyclicMutLoan he | cyclicMutBorrow he
      | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | mutLoan he hb =>
          cases he
          have hl := BC.Value.WellFormedL.latestFuture hwd.2.2.2.1.toL (fun _x _hx => (hwd.2.2.2.2 _x _hx).toL)
          refine .mutLoan rfl (forgettableM_of_subtypeRecV hD (BC.Value.WellFormedL.mutLoan_iff.mpr hl) ?_
            (.mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl) (hs.le Δ.toBC _ _)) hb)
          exact bcLCv_of_wellFormed (BC.Value.WellFormed.mutLoan_iff.mpr
            ⟨latestFuture_bcWellFormed hwd.2.2.2.1 hwd.2.2.2.2, trivial⟩)
  | virtualMutLoan hv hw hs =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | fakeMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | virtualMutLoan he hb hc =>
          cases he
          have hl := BC.Value.WellFormedL.latestFuture hwd.2.2.2.2.2.1.toL (fun _x _hx => (hwd.2.2.2.2.2.2 _x _hx).toL)
          refine .virtualMutLoan rfl (forgettableM_of_subtypeRecV hD (BC.Value.WellFormedL.mutLoan_iff.mpr hl) ?_
            (.mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl) (hs.le Δ.toBC _ _)) hb) hc
          exact bcLCv_of_wellFormed (BC.Value.WellFormed.mutLoan_iff.mpr
            ⟨latestFuture_bcWellFormed hwd.2.2.2.2.2.1 hwd.2.2.2.2.2.2, trivial⟩)
  | cyclicMutLoan hv hw hs =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutBorrow he
      | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he | deadShrBorrow he
      | resBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | cyclicMutLoan he hb =>
          cases he
          have hl := BC.Value.WellFormedL.latestFuture hwd.2.2.2.1.toL (fun _x _hx => (hwd.2.2.2.2 _x _hx).toL)
          refine .cyclicMutLoan rfl (forgettableM_of_subtypeRecV hD (BC.Value.WellFormedL.mutLoan_iff.mpr hl) ?_
            (.mutLoan rfl rfl (.refl rfl) (hs.le Δ.toBC _ _)) hb)
          exact bcLCv_of_wellFormed (BC.Value.WellFormed.mutLoan_iff.mpr
            ⟨latestFuture_bcWellFormed hwd.2.2.2.1 hwd.2.2.2.2, lftVar_LC_bind _ _⟩)
  | resLoan hv hw hr hs ih =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | resLoan he hsub hc hb =>
          cases he
          obtain ⟨-, -, -, hcw, -, -, -, -, -, -, hfw, hτs⟩ := id hwd
          have hl := BC.Value.WellFormedL.latestFuture hfw.toL (fun _x _hx => (hτs _x _hx).toL)
          refine .resLoan rfl (SubtypeMixed.transRule (SubtypeMixed.of_bc (hr.toBC_le Δ.toBC _ ∅)) hsub) (ih hcw hvd.2.2.2.2.1 hc)
            (forgettableM_of_subtypeRecV hD (BC.Value.WellFormedL.mutLoan_iff.mpr hl) ?_
              (.mutLoan rfl rfl (.refl rfl) (hs.le Δ.toBC _ _)) hb)
          exact bcLCv_of_wellFormed (BC.Value.WellFormed.mutLoan_iff.mpr
            ⟨latestFuture_bcWellFormed hfw hτs, lftVar_LC_bind _ _⟩)
  | cyclicResLoan hv hw hs =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | activatedResLoan he | box he | bot he | tuple he | mutBorrow he | adt he
      | ifThenElse he | fnPtr he =>
          cases he
      | cyclicResLoan he hb =>
          cases he
          have hl := BC.Value.WellFormedL.latestFuture hwd.2.2.2.2.2.1.toL (fun _x _hx => (hwd.2.2.2.2.2.2 _x _hx).toL)
          refine .cyclicResLoan rfl (forgettableM_of_subtypeRecV hD (BC.Value.WellFormedL.mutLoan_iff.mpr hl) ?_
            (.mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl) (hs.le Δ.toBC _ _)) hb)
          exact bcLCv_of_wellFormed (BC.Value.WellFormed.mutLoan_iff.mpr
            ⟨latestFuture_bcWellFormed hwd.2.2.2.2.2.1 hwd.2.2.2.2.2.2, trivial⟩)
  | @resBorrow v w res ℓ α₀ α β₀ β p f₀ f ts ts' hv hw hs =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | activatedResBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | resBorrow he hb =>
          cases he
          have hwb := hwd.toBC
          refine .resBorrow rfl (forgettableM_of_subtypeRecV hD ?_ ?_
            (.mutBorrow rfl rfl (.refl rfl) (.refl rfl) (hs.le Δ.toBC _ _)) hb)
          · cases res with
            | false =>
                simp only [Value.toBC] at hwb
                exact hwb
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedL] at hwb ⊢
                exact ⟨hwb.1.symm, hwb.2.2, hwb.2.1⟩
          · exact ⟨lftVar_LC_bind _ _, bcLCv_of_wellFormed hwd.2.2.2.2.2.2.2.2.1,
              bcLCv_of_wellFormed
                (latestFuture_bcWellFormed hwd.2.2.2.2.2.2.2.1 hwd.2.2.2.2.2.2.2.2.2)⟩
  | cyclicResBorrow hv hw hs =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | cyclicResBorrow he hb =>
          cases he
          have hwb := hwd.toBC
          simp only [Value.toBC] at hwb
          refine .cyclicResBorrow rfl (forgettableM_of_subtypeRecV hD hwb ?_
            (.mutBorrow rfl rfl (.refl rfl) (.refl rfl) (hs.le Δ.toBC _ _)) hb)
          lcv_d
  | activatedResLoan hv hw hf' =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | activatedResBorrow he | cyclicResBorrow he
      | resLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he | adt he
      | ifThenElse he | fnPtr he =>
          cases he
      | activatedResLoan he hb hc =>
          cases he
          refine .activatedResLoan rfl (forgettableM_of_subtypeRecV hD hwd.2.1.toL ?_
            (.resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
              (hf'.le Δ.toBC _ _)) hb) hc
          lcv_d
  | activatedResBorrow hv hw hp =>
      subst hv hw
      intro Α Α' allow inside Γv hwd hvd hf
      cases hf with
      | var he | lit he | deadMutBorrow he | mutLoan he | cyclicMutLoan he
      | cyclicMutBorrow he | virtualMutLoan he | fakeMutLoan he | shrLoan he | shrBorrow he
      | deadShrBorrow he | resBorrow he | cyclicResBorrow he | resLoan he
      | activatedResLoan he | cyclicResLoan he | box he | bot he | tuple he | mutBorrow he
      | adt he | ifThenElse he | fnPtr he =>
          cases he
      | activatedResBorrow he hb hc =>
          cases he
          refine .activatedResBorrow rfl (forgettableM_of_subtypeRecV hD hwd.1.toL ?_
            (.resBorrow rfl rfl (.refl rfl) (.refl rfl) (hp.le Δ.toBC _ _) (.refl rfl)) hb) hc
          lcv_d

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
  (∀ A T n αs τs k s, Value.Frozen Γ s → (bases.realize A T n αs τs k s).Frozen Γ)

theorem SnapTable.ViewsFrozen.subread {Γ : BC.LftCtx} {bases : SnapTable}
    {v c : Value} {P : PathElems} (h : SnapTable.ViewsFrozen Γ bases v)
    (hr : Read v P c) : SnapTable.ViewsFrozen Γ bases c :=
  ⟨fun hc => h.1 (hr.append hc), fun hc => h.2.1 (hr.append hc), h.2.2.1, h.2.2.2⟩

theorem Value.SnapshotBounds.viewsFrozen
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Γ' : BC.LftCtx} {Α : BC.LftSet}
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
  | adt T n cons αs τs cs =>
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
        cases cons with
        | true => exact hfi
        | false =>
            cases hidden with
            | false => exact hfi
            | true =>
                cases αs with
                | none => exact hfi
                | some αs => exact hb.2.2.2 _ _ _ _ _ _ _ hfi
      intro hfalse
      obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
      simp only [hhidden, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hf.2 hcons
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {g : Finset Lifetime} {hg : g ⊆ Γ.live} {anc : Finset (Lifetime × Lifetime)} {hanc : ∀ p ∈ anc, p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow)
    (hw : (v.cyclicSnapshot bases hidden Α).WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow)
    (hb : v.SnapshotBounds D Δ ⟨Γ, g, hg, anc, hanc⟩ Α bases) :
    (v.cyclicSnapshot bases hidden Α).toBC.shape = v.toBC.shape := by
  have hctx := hb.ctx
  simp only at hctx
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
  | adt T n cons αs τs vs =>
      cases cons with
      | false =>
          cases hidden with
          | true =>
              cases αs with
              | none | some => simp [Value.cyclicSnapshot, Value.toBC, BC.Value.shape]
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
    {Α : BC.LftSet} {τ r : BC.Value} (h : SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) Α τ r) (n : Nat) :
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

/-- The image facts, the exposure and the `±Γ` facts of the pass, for every value smaller
    than `v`. They are established by `Value.cyclicSnapshot_ordinaryBases`, by induction on the
    size of the value; well-formedness and representation of the pass consume them. -/
def Value.SnapSmaller (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (bases : SnapTable)
    (v : Value) : Prop :=
  ∀ (c : Value) (A : BC.LftSet) (hidden : Bool), sizeOf c < sizeOf v →
    c.WellFormed D Δ Γ A true → c.SnapshotBounds D Δ Γ A bases →
    CyclicRepr.OrdinaryBases D Δ Γ c (c.cyclicSnapshot bases hidden A) ∧
      (hidden = true → (c.cyclicSnapshot bases hidden A).Exposed) ∧
      CyclicRepr.LinkBases D Δ Γ c (c.cyclicSnapshot bases hidden A)

theorem Value.SnapSmaller.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {bases : SnapTable} {v c : Value} (hs : v.SnapSmaller D Δ Γ bases)
    (hlt : sizeOf c < sizeOf v) : c.SnapSmaller D Δ Γ bases :=
  fun d A hidden hd => hs d A hidden (Nat.lt_trans hd hlt)

theorem Value.SnapSmaller.child {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {bases : SnapTable} {v c : Value} {e : PathElem} {A : BC.LftSet} {allow : Bool}
    (hs : v.SnapSmaller D Δ Γ bases) (hc : v.childAt e = some c)
    (hw : c.WellFormed D Δ Γ A allow) (hb : c.SnapshotBounds D Δ Γ A bases)
    (hidden : Bool) :
    CyclicRepr.OrdinaryBases D Δ Γ c (c.cyclicSnapshot bases hidden A) ∧
      (hidden = true → (c.cyclicSnapshot bases hidden A).Exposed) ∧
      CyclicRepr.LinkBases D Δ Γ c (c.cyclicSnapshot bases hidden A) :=
  hs c A hidden (Value.sizeOf_childAt hc) hw.to_allowDead hb

/-- The `±Γ` facts of the pass at a child (`Value.SnapSmaller.child`). -/
theorem Value.SnapSmaller.childLink {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {bases : SnapTable} {v c : Value} {e : PathElem} {A : BC.LftSet} {allow : Bool}
    (hs : v.SnapSmaller D Δ Γ bases) (hc : v.childAt e = some c)
    (hw : c.WellFormed D Δ Γ A allow) (hb : c.SnapshotBounds D Δ Γ A bases)
    (hidden : Bool) :
    CyclicRepr.LinkBases D Δ Γ c (c.cyclicSnapshot bases hidden A) :=
  (hs.child hc hw hb hidden).2.2

/-- The representation step of an activated reserved borrow, from the decrease of its
    payload. -/
theorem Value.cyclicSnapshot_repr_arb
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {g : Finset Lifetime} {hg : g ⊆ Γ.live} {anc : Finset (Lifetime × Lifetime)} {hanc : ∀ p ∈ anc, p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen} {Α : BC.LftSet} {allow : Bool}
    {bases : SnapTable} {α β : Option Lifetime} {p f : BC.Value} {u : Value}
    (hidden : Bool) (hD : D.WellFormed)
    (hv : (Value.activatedResBorrow α p β f u).WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow)
    (hw : (u.cyclicSnapshot bases hidden Α).WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow)
    (hb : (Value.activatedResBorrow α p β f u).SnapshotBounds D Δ ⟨Γ, g, hg, anc, hanc⟩ Α bases)
    (hchild : CyclicRepr D Δ ⟨Γ, g, hg, anc, hanc⟩ u (u.cyclicSnapshot bases hidden Α))
    (hdec : SubtypeMixed D Δ ⟨Γ, g, hg, anc, hanc⟩ g .circ Α (u.cyclicSnapshot bases hidden Α).toBC u.toBC) :
    CyclicRepr D Δ ⟨Γ, g, hg, anc, hanc⟩ (.activatedResBorrow α p β f u)
      ((Value.activatedResBorrow α p β f u).cyclicSnapshot bases hidden Α) := by
  have hctx := hb.ctx
  simp only at hctx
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
              have hsub := hdec.trans hv.2.2.pkill
              have htf := hsub.toTransFreeRec hD hw.toBC hw.toBC_closed
                ((hsub.closed_iff hD).mp hw.toBC_closed)
              obtain ⟨hcur, -⟩ := SubtypeMixedTFP.borrowCurrent_idx htf hc
              have hhead := hv.1
              rw [BC.Value.WellFormed.resBorrow_iff] at hhead
              have hcl := (BC.Value.borrowCurrent_allValid (toBC_allLive (hw.weak hD)
                (u.cyclicSnapshot_allValid true Α hb.live.2.2.1
                  ((hb.lives hD).subread (Read.activatedResBorrow rfl rfl (.base rfl rfl)))) rfl)
                hc).toLCv
              exact hb.eraseLe _ _ _ hcur ((hcur.wellFormedL_iff hD).mpr hhead.2.1.toL)
                (by lcv_close)

-- The `ghostsLive` proof threaded through the contexts `⟨Γ, g, hg, anc, hanc⟩` and the mixed
-- comparisons of `CyclicRepr` push this mutual block past the default heartbeat budget.
set_option maxHeartbeats 800000 in
mutual
/-- Frozen named regions keep their structural forget constraints even when
    the constraint's index differs from the region's local typing index. -/
theorem Value.cyclicSnapshot_frozen_forgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {g : Finset Lifetime} {hg : g ⊆ Γ.live} {anc : Finset (Lifetime × Lifetime)} {hanc : ∀ p ∈ anc, p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen}
    {Α Α_f : BC.LftSet} {allow inside : Bool} {v : Value}
    {bases : SnapTable} (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow)
    (hw : (v.cyclicSnapshot bases hidden Α).WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow)
    (hb : v.SnapshotBounds D Δ ⟨Γ, g, hg, anc, hanc⟩ Α bases) (hs : v.SnapSmaller D Δ ⟨Γ, g, hg, anc, hanc⟩ bases)
    (hfr : v.Frozen Γ)
    (hf : Forgettable D Δ ⟨Γ, g, hg, anc, hanc⟩ Α_f inside v) :
    Forgettable D Δ ⟨Γ, g, hg, anc, hanc⟩ Α_f inside (v.cyclicSnapshot bases hidden Α) := by
  have hctx := hb.ctx
  simp only at hctx
  subst hctx
  cases hf with
  | @ifThenElse _ _ Α_f inside source child s b τ_i_0 τ he hc ht =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .ifThenElse rfl
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.1 hw.1
          (hb.subread (.ifThenElse rfl rfl (.base rfl rfl)))
          (hs.mono (Value.sizeOf_childAt (e := .ifThenElse) rfl)) hfr.1 hc) ht
  | resLoan he hsub hf hfuture =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      rename_i c res vis ℓ α₀ β₀ α β p f ts
      have hbc := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .resLoan res ℓ α₀ α p c vis β₀ β f ts)
        (e := .loan) rfl
      have hrel := c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.1 hw.2.2.2.1 hbc (hs.mono hlt)
      have ho := (hs.child (e := .loan) rfl hv.2.2.2.1 hbc hidden).1
      have hsnap :=
        SubtypeMixed.transRule
          ((hrel.toBC_subtype_empty ho).monoM (BC.MLe.kill_self _ α)) hsub
      exact .resLoan rfl hsnap
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.2.2.1 hw.2.2.2.1
            hbc (hs.mono hlt) hfr.2.2.2.2.1 hf) hfuture
  | @resBorrow _ _ Α_f inside res_b v ℓ a₀ α b₀ β p f₀ f ts he hf =>
      subst v
      cases hidden with
      | false =>
          exact .resBorrow (res := res_b) (ℓ := ℓ) (α₀ := a₀) (α := α) (β₀ := b₀) (τ_f_0 := f₀)
            (by simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]) hf
      | true =>
          rw [Value.cyclicSnapshot] at hw ⊢
          refine .resBorrow rfl ?_
          simp only [↓reduceIte] at hw ⊢
          have hsub : SubtypeMixed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ g .circ Α_f
              (.mutBorrow β f (latestFuture p (List.replicate ts.length (bases.bview ℓ))))
              (.mutBorrow β f (latestFuture p ts)) :=
            .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              (latestFuture_replicate_le (.refl rfl) (hb.rb (.base rfl rfl)).2).of_empty_alpha
          have hwbc : (BC.Value.mutBorrow β f
              (latestFuture p (List.replicate ts.length (bases.bview ℓ)))).WellFormedL
                D Δ.toBC := by
            refine BC.Value.WellFormedL.mutBorrow_iff.mpr
              ⟨hw.2.2.2.2.2.1.symm, hw.2.2.2.2.2.2.2.2.1.toL, ?_⟩
            rcases List.mem_cons.mp (latestFuture_mem p
              (List.replicate ts.length (bases.bview ℓ))) with he | hm
            · rw [he]
              exact hw.2.2.2.2.2.2.2.1.toL
            · exact (hw.2.2.2.2.2.2.2.2.2 _ hm).toL
          have hal := hb.snapshot_allValid hD true Α
          rw [Value.cyclicSnapshot] at hal
          simp only [↓reduceIte] at hal
          exact SubtypeMixed.forgettable_leftRec hD hwbc
            ⟨lftVar_LC_bind _ _, bcLCv_of_wellFormed hw.2.2.2.2.2.2.2.2.1,
              bcLCv_of_wellFormed
                (latestFuture_bcWellFormed hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2)⟩ hsub hf
  | cyclicResLoan he hf =>
      subst v
      exact .cyclicResLoan (by rw [Value.cyclicSnapshot]) hf
  | @cyclicResBorrow _ _ Α_f inside v ℓ Α_c β₀ β f₀ f p ts he hf =>
      subst v
      cases hidden with
      | false =>
          exact .cyclicResBorrow (ℓ := ℓ) (Α_c := Α_c) (β₀ := β₀) (τ_f_0 := f₀)
            (by simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]) hf
      | true =>
          rw [Value.cyclicSnapshot] at hw ⊢
          refine .cyclicResBorrow rfl ?_
          simp only [↓reduceIte] at hw ⊢
          have hsub : SubtypeMixed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ g .circ Α_f
              (.mutBorrow β f (latestFuture p (List.replicate ts.length (bases.bview ℓ))))
              (.mutBorrow β f (latestFuture p ts)) :=
            .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
              (latestFuture_replicate_le (.refl rfl) (hb.crb (.base rfl rfl)).2).of_empty_alpha
          have hwbc : (BC.Value.mutBorrow β f
              (latestFuture p (List.replicate ts.length (bases.bview ℓ)))).WellFormedL
                D Δ.toBC := by
            simpa only [Value.toBC] using hw.toBC
          have hal := hb.snapshot_allValid hD true Α
          rw [Value.cyclicSnapshot] at hal
          simp only [↓reduceIte] at hal
          have hsl := hw.toBC_closed
          simp only [Value.toBC] at hsl
          exact SubtypeMixed.forgettable_leftRec hD hwbc hsl hsub hf
  | @activatedResLoan _ _ Α_f inside v l α β p c f he htype hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hfl := Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.2.1 hw.2.2.1
        (hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2.2.1 hf
      refine .activatedResLoan rfl ?_ hfl
      cases hidden with
      | false => exact htype
      | true =>
          cases β with
          | some β => exact htype
          | none =>
              cases htype with
              | resLoan he hc hf =>
                  injection he with hα hp hc' hβ hf'
                  rw [BC.LftVar.monadLift_inj] at hα hβ
                  subst hα hp hc' hβ hf'
                  have he := hb.erase Α (l.cyclicSnapshot bases true Α).toBC f
                  have hfe := forgettableM_of_subtypeRecV hD (he.wellFormedL hD hw.2.2.1.toBC)
                    (he.lc hD hw.2.2.1.toBC_closed)
                    (he.le (Δ := Δ.toBC) _ _) (hfl.toBC hw.2.2.1)
                  exact .resLoan rfl hc (.mutLoan rfl hfe (.inr .empty))
              | var he | lit he | box he | tuple he | mutBorrow he | shrBorrow he
              | mutLoan he | shrLoan he | resBorrow he | adt he | cons he | struct he
              | bot he | symbolic he | ifThenElse he | fnPtr he => cases he
  | activatedResBorrow he htype hf =>
      subst v
      rename_i u α β p f
      have hbc := hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .activatedResBorrow α p β f u) (e := .loan) rfl
      rw [Value.cyclicSnapshot] at hw
      have hchild := u.cyclicSnapshot_repr_of hidden hD hv.2.1 hw.2.1 hbc (hs.mono hlt)
      have hrep := Value.cyclicSnapshot_repr_arb hidden hD hv hw.2.1 hb hchild
        (hchild.toBC_subtype (hs.child (e := .loan) rfl hv.2.1 hbc hidden).1)
      rw [Value.cyclicSnapshot] at hrep ⊢
      refine .activatedResBorrow rfl ?_
        (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2.1 hw.2.1
          hbc (hs.mono hlt) hfr.2.2.1 hf)
      have hwbc := hw.toBC
      simp only [Value.toBC] at hwbc
      have hal := hb.snapshot_allValid hD hidden Α
      rw [Value.cyclicSnapshot] at hal
      have hsl := hw.toBC_closed
      simp only [Value.toBC] at hsl
      exact SubtypeMixed.forgettable_leftRec hD hwbc hsl
        (.resBorrow rfl rfl (.refl rfl) (.refl rfl) (SubtypeMixed.of_empty_alpha hrep.2.1)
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
  | @tuple _ _ Α_f inside v vs heq hf =>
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
        (Values.Frozen.get hfr i hi₀) (hf i hi₀)
  | @mutBorrow _ _ Α_f inside v c ℓ β₀ β τ_p_0 τ_p heq hsub hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      have hbc := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .mutBorrow ℓ β₀ β τ_p_0 τ_p c) (e := .deref) rfl
      have hrel := c.cyclicSnapshot_repr_of hidden hD hv.2.2.2.1 hw.2.2.2.1 hbc (hs.mono hlt)
      exact .mutBorrow rfl
        (SubtypeMixed.transRule
          ((hrel.toBC_subtype_empty (hs.child (e := .deref) rfl hv.2.2.2.1 hbc hidden).1).monoM
            (BC.MLe.kill_self _ β)) hsub)
        (Value.cyclicSnapshot_frozen_forgettable hidden hD
          hv.2.2.2.1 hw.2.2.2.1 hbc (hs.mono hlt) hfr.2.2.2.2 hf)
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
      exact .cyclicMutBorrow (by rw [Value.cyclicSnapshot]) hsub hf
  | virtualMutLoan heq hloan hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .virtualMutLoan rfl hloan (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.1
        hw.1 (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2.2.1 hf)
  | fakeMutLoan heq hi hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .fakeMutLoan rfl hi (Value.cyclicSnapshot_frozen_forgettable hidden hD hv hw
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2 hf)
  | shrLoan heq hi hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      exact .shrLoan rfl hi (Value.cyclicSnapshot_frozen_forgettable hidden hD hv.2 hw.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))
        (hs.mono (Value.sizeOf_childAt (e := .loan) rfl)) hfr.2 hf)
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
        (hs.mono (Value.sizeOf_childAt (e := .deref) rfl)) hfr hf)
  | @adt _ _ Α_f inside v T T_d n cons αs τs vs heq hT hα hτ hc hlen hfold hf =>
      subst v
      rw [Value.cyclicSnapshot] at hw ⊢
      obtain ⟨Td, hd, hshape, hrest⟩ := hw.1
      refine .adt rfl hT hshape hτ hc
        (by simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length]
          using hlen) ?_ ?_
      · intro hfalse
        obtain ⟨hcons, hhidden⟩ := Bool.or_eq_false_iff.mp hfalse
        simpa only [hhidden, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hfold hcons
      · intro i hi
        have hi₀ : i < vs.length := by
          simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
        have hwi := Values.WellFormed.get hw.2.1 i hi
        rw [SnapTable.realizeFields_getElem] at hwi ⊢
        rw [Values.cyclicSnapshot_get _ _ _ _ i hi₀] at hwi ⊢
        have hbc := hb.subread_at
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
          (Value.alphaAt_fieldAdt hi₀)
        have hlt := Value.sizeOf_childAt (v := .adt T n cons αs τs vs) (c := vs[i])
          (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi₀])
        have hvi := Values.WellFormed.get hv.2.1 i hi₀
        have hwi' := vs[i].cyclicSnapshot_wellFormed_of hidden hD hvi.to_allowDead hbc
          (fun _ => rfl) (hs.mono hlt)
        have hfi := Value.cyclicSnapshot_frozen_forgettable hidden hD hvi.to_allowDead hwi'
          hbc (hs.mono hlt) (Values.Frozen.get hfr.1 i hi₀) (hf i hi₀)
        have hrel := bases.realizeAt_realized hidden Α T n cons αs τs i
          (vs[i].cyclicSnapshot bases hidden Α)
        rw [hb.decls] at hrel
        exact hrel.forgettable hD hwi (hrel.allValid hD (hbc.snapshot_allValid hD _ _)) hfi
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {g : Finset Lifetime} {hg : g ⊆ Γ.live} {anc : Finset (Lifetime × Lifetime)} {hanc : ∀ p ∈ anc, p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow) (hb : v.SnapshotBounds D Δ ⟨Γ, g, hg, anc, hanc⟩ Α bases)
    (hallow : hidden = true → allow = true) (hs : v.SnapSmaller D Δ ⟨Γ, g, hg, anc, hanc⟩ bases) :
    (v.cyclicSnapshot bases hidden Α).WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow := by
  have hctx := hb.ctx
  simp only at hctx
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
      have hoL := hs.childLink (e := .loan) rfl hv.2.2.2.1 hbc hidden
      exact ⟨hd, SubtypeMixed.transRule (hr.toBC_link (.refl _) subset_rfl hoL) ht,
        (hr.forgettable_lower_pm hD hoL hv.2.2.2.1 hc (hbc.snapshot_allValid hD _ _)
          (hf.change_alpha (fun _ _ => Or.inl rfl))).change_alpha (fun _ _ => Or.inl rfl)⟩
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
            subtypeSequence.replicate_of
              (SubtypeMixed.of_bc_le_pm hview.1.sound (BC.Ctx.Le.refl _)) ts.length,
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
            subtypeSequence.replicate_of
              (SubtypeMixed.of_bc_le_pm hview.1.sound (BC.Ctx.Le.refl _)) ts.length,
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
        hr.forgettable_lower_inside_pm hD (hs.childLink (e := .loan) rfl hv.2.2.2.1 hbc true)
          hv.2.2.2.1 hc (hbc.snapshot_allValid hD _ _) hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  | activatedResLoan α p c β f l =>
      have hbc := hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .activatedResLoan α p c β f l) (e := .loan) rfl
      have hl := l.cyclicSnapshot_wellFormed_of hidden hD hv.2.2.1 hbc hallow (hs.mono hlt)
      have hr := l.cyclicSnapshot_repr_of hidden hD hv.2.2.1 hl hbc (hs.mono hlt)
      have ho := (hs.child (e := .loan) rfl hv.2.2.1 hbc hidden).1
      have hregular : (Value.activatedResLoan α p c β f
          (l.cyclicSnapshot bases hidden Α)).WellFormed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ Α allow :=
        ⟨hv.1, hv.2.1, hl, hr.hasType_lower_link (.refl _) subset_rfl
          (hs.childLink (e := .loan) rfl hv.2.2.1 hbc hidden) hv.2.2.2⟩
      cases hidden with
      | false => exact hregular
      | true =>
          cases β with
          | some β => exact hregular
          | none =>
              have hdec := hr.toBC_subtype (Α := Α) ho
              have hf : SubtypeMixed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ g .circ Α
                  (l.cyclicSnapshot bases true Α).toBC f :=
                .transRule (.transRule hdec hv.2.2.2.pkill) (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              exact Value.materialize_activatedResLoan hD hv hl
                ((hb.erase _ _ _).sound (Δ := Δ.toBC)) (hb.eraseLe _ _ _ hf hl.toBC
                  (hl.weak hD).toBC_closed)
  | activatedResBorrow α p β f b =>
      have hbc := hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .activatedResBorrow α p β f b) (e := .loan) rfl
      have hb' := b.cyclicSnapshot_wellFormed_of hidden hD hv.2.1 hbc hallow (hs.mono hlt)
      have hr := b.cyclicSnapshot_repr_of hidden hD hv.2.1 hb' hbc (hs.mono hlt)
      have hdec := hr.toBC_subtype (Α := Α) (hs.child (e := .loan) rfl hv.2.1 hbc hidden).1
      cases hidden with
      | false => exact ⟨hv.1, hb', (.transRule (hr.toBC_link (.refl _) subset_rfl
            (hs.childLink (e := .loan) rfl hv.2.1 hbc hidden)) hv.2.2)⟩
      | true =>
          cases β with
          | none => exact ⟨hv.1, hb', (.transRule (hr.toBC_link (.refl _) subset_rfl
            (hs.childLink (e := .loan) rfl hv.2.1 hbc hidden)) hv.2.2)⟩
          | some β =>
              cases hproj : (b.cyclicSnapshot bases true Α).toBC.borrowCurrent with
              | none =>
                  simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, hproj,
                    Option.map_none, Option.getD_none]
                  exact ⟨hv.1, hb', (.transRule (hr.toBC_link (.refl _) subset_rfl
            (hs.childLink (e := .loan) rfl hv.2.1 hbc hidden)) hv.2.2)⟩
              | some c =>
                  have hsub := hdec.trans hv.2.2.pkill
                  have htf := hsub.toTransFreeRec hD hb'.toBC hb'.toBC_closed
                    ((hsub.closed_iff hD).mp hb'.toBC_closed)
                  obtain ⟨hcur, hrep⟩ := SubtypeMixedTFP.borrowCurrent_idx htf hproj
                  have he := hb.erase
                    ((b.cyclicSnapshot bases true Α).toBC.currentIdx bases.ctx Α) c p
                  have hhead := hv.toBC
                  simp only [Value.toBC, BC.Value.WellFormedL] at hhead
                  have hcw := (hcur.wellFormedL_iff hD).mpr hhead.2.1
                  have hpw := he.wellFormedL (Δ := Δ.toBC) hD hcw
                  have hcl := (BC.Value.borrowCurrent_allValid (toBC_allLive (hb'.weak hD)
                    (hbc.snapshot_allValid hD _ _) rfl) hproj).toLCv
                  have hpc := ((hb.eraseLe _ _ _ hcur hcw (by lcv_close)).toCompatRec
                    hD hpw (he.lc hD (by lcv_close))).trans hhead.1
                  simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, hproj,
                    Option.map_some, Option.getD_some]
                  refine ⟨?_, hb', ?hlink⟩
                  case hlink =>
                    -- the erased-current snapshot comparison as a link (`±`): the snapshot link
                    -- (`CyclicRepr.toBC_link`) then the old link, read trans-free at `±`
                    have hsubPm : SubtypeMixed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ g (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) Α
                        (b.cyclicSnapshot bases true Α).toBC (.mutBorrow (some (.free β)) f p) :=
                      .transRule (hr.toBC_link (.refl _) subset_rfl
                        (hs.childLink (e := .loan) rfl hv.2.1 hbc true)) hv.2.2
                    have htfPm := hsubPm.toTransFreeRecPol hD hb'.toBC hb'.toBC_closed
                      ((hsub.closed_iff hD).mp hb'.toBC_closed)
                    obtain ⟨-, hrepPm⟩ := SubtypeMixedTFP.borrowCurrent_idx htfPm hproj
                    exact hrepPm _ (SubtypeMixed.of_bc_le_any he.sound (BC.Ctx.Le.refl _))
                  have hh := BC.Value.WellFormed.resBorrow_iff.mp hv.1
                  have hpw' : BC.Value.WellFormed D Δ.toBC
                      (bases.erase ((b.cyclicSnapshot bases true Α).toBC.currentIdx bases.ctx Α)
                        c p) := by
                    exact hpc.wf_bwd hD hh.2.2.1
                  exact BC.Value.WellFormed.resBorrow_iff.mpr
                    ⟨hpc, hpw', hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2⟩
  | lit l | mutLoan vis ℓ α₀ α τ_f τs | fnPtr => exact hv
  | var name c =>
      obtain ⟨τ, hτ, hc, ht, hf, hwτ, hforget⟩ := hv
      have hbc := hb.subread (Read.var rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .var name c) (e := .var) rfl
      have hc' := c.cyclicSnapshot_wellFormed_of hidden hD hc hbc (fun _ => rfl) (hs.mono hlt)
      have hr := c.cyclicSnapshot_repr_of hidden hD hc hc' hbc (hs.mono hlt)
      have ho := (hs.child (e := .var) rfl hc hbc hidden).1
      refine ⟨τ, hτ, hc', hr.hasType_lower (.refl _) (.refl _) ho ht,
        c.cyclicSnapshot_frozen bases hidden _ (hbc.viewsFrozen hD) hf, hwτ, ?_⟩
      intro hi
      exact Value.cyclicSnapshot_frozen_forgettable hidden hD hc hc' hbc (hs.mono hlt) hf
        (hforget hi)
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact hv
      | true => exact ⟨hv.1, .refl rfl, hv.2.2.1, hv.2.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      have hwBase := (hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)).1
      have hview := (hb.cmlView (.base rfl rfl)).1
      have hwBase' : (bases ℓ).WellFormed D Δ.toBC :=
        (hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)).2.wf_bwd hD hv.2.2.2.1
      have hwl := hview.wellFormed (Δ := Δ.toBC) hD hwBase'
      refine ⟨hv.1, hv.2.1, subtypeSequence.replicate_of
              (SubtypeMixed.of_bc_le_pm hview.sound (BC.Ctx.Le.refl _)) τs.length,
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
      have ht : HasTypeGhostPol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) ∅ (c.cyclicSnapshot bases true Α_c) τ_c :=
        .transRule
          (hr.toBC_link (.refl _) subset_rfl
            (hs.childLink (e := .cycle) rfl hv.2.2.2.1 hbc true))
          hv.2.2.1
      exact ⟨hv.1, hv.2.1, ht, hc, hv.2.2.2.2⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      have hbc := hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .virtualMutLoan α₀ α c τ_f τs) (e := .loan) rfl
      have hc := c.cyclicSnapshot_wellFormed_of hidden hD hv.1 hbc hallow (hs.mono hlt)
      have hr := c.cyclicSnapshot_repr_of hidden hD hv.1 hc hbc (hs.mono hlt)
      have ho := (hs.child (e := .loan) rfl hv.1 hbc hidden).1
      -- the payload of the snapshot `VML` is a `±` link: the snapshot comparison
      -- `snapshot(c) ≤ c` at `±Γ` (`CyclicRepr.toBC_link`, read in `kill(Γ, α₀)`), then the old
      -- payload link
      have ht := hr.hasType_lower_link (BC.Ctx.Le.kill_self bases.ctx (some α₀))
        Finset.inter_subset_left (hs.childLink (e := .loan) rfl hv.1 hbc hidden) hv.2.2.1
        (GhostsDropDead.kill_self ⟨bases.ctx, g, hg, anc, hanc⟩ (some α₀))
      have hf : ForgettablePol D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) Α true c :=
        hv.2.2.2.2.1.change_alpha (fun _ _ => Or.inl rfl)
      have hf' := hr.forgettable_lower_pm hD (hs.childLink (e := .loan) rfl hv.1 hbc hidden) hv.1 hc (hbc.snapshot_allValid hD _ _) hf
      exact ⟨hc, hv.2.1, ht, hv.2.2.2.1,
        hf'.change_alpha (fun _ _ => Or.inl rfl), hv.2.2.2.2.2⟩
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
          exact ⟨hr.forgettable_lower_pm hD (hs.childLink (e := .bot) rfl hv.2.2.1 hbc hidden)
              hv.2.2.1 hc (hbc.snapshot_allValid hD _ _) hv.1, hr.compatType hD hv.2.2.1 hc hv.2.1, hc, hv.2.2.2⟩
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
  | adt T n cons αs τs cs =>
      dsimp only
      obtain ⟨hdecl, hcs, hhead⟩ := hv
      have hlt : ∀ i (hi : i < cs.length), sizeOf cs[i] < sizeOf (Value.adt T n cons αs τs cs) :=
        fun i hi => Value.sizeOf_childAt (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
      have hbcs : ∀ i (hi : i < cs.length), cs[i].SnapshotBounds D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ Α bases :=
        fun i hi => hb.subread_at
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
          (Value.alphaAt_fieldAdt hi)
      have hnew : ∀ i (hi : i < cs.length),
          (cs[i].cyclicSnapshot bases hidden Α).WellFormed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ Α allow :=
        fun i hi => by
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          exact cs[i].cyclicSnapshot_wellFormed_of hidden hD (Values.WellFormed.get hcs i hi)
            (hbcs i hi) hallow (hs.mono (hlt i hi))
      have hrep : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ cs[i] (cs[i].cyclicSnapshot bases hidden Α) :=
        fun i hi => by
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          exact cs[i].cyclicSnapshot_repr_of hidden hD (Values.WellFormed.get hcs i hi)
            (hnew i hi) (hbcs i hi) (hs.mono (hlt i hi))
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
          (BC.Value.adt T ((αs.getD (List.replicate T_d.lifetimes.length none)).map
            BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
        BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by
          cases αs with
          | none => simp
          | some xs => simpa using (hα xs rfl).symm, hτ.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
      have hnewHeader :
          (BC.Value.adt T (((if !cons && hidden then none else αs).getD
            (List.replicate T_d.lifetimes.length none)).map BC.LftVar.ofOpt) τs).WellFormedL
            D Δ.toBC := by
        split
        · exact BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by simp, hτ.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
        · exact holdHeader
      obtain ⟨hlen, hcomp, htyped⟩ := hfields _ rfl
      have hlenf :
          (T_d.fieldTypes n (αs.getD (List.replicate T_d.lifetimes.length none)) τs).length =
          (T_d.fieldTypes n ((if !cons && hidden then none else αs).getD
            (List.replicate T_d.lifetimes.length none)) τs).length := by
        simp only [BC.TypeDecl.fieldTypes, List.length_map]
      /- The realized field `i`: well formed, and below the declared field type. -/
      have hreal : ∀ i (hi : i < cs.length),
          (bases.realizeAt hidden Α T n cons αs τs i
              (cs[i].cyclicSnapshot bases hidden Α)).WellFormed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ Α allow ∧
            BC.Compat D (bases.realizeAt hidden Α T n cons αs τs i
              (cs[i].cyclicSnapshot bases hidden Α)).toBC
              (T_d.fieldTypes n (αs.getD (List.replicate T_d.lifetimes.length none)) τs)[i]! := by
        intro i hi
        have hi' : i < (T_d.fieldTypes n (αs.getD (List.replicate T_d.lifetimes.length none))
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
                      (List.getElem?_eq_getElem hi') (hnew i hi) (ho.2.1 rfl)
                      (((hrep i hi).toBC_subtype ho.1).trans (htyped rfl i hi hi').pkill)
                      (Value.toBC_LCv hD (hnew i hi) ((hbcs i hi).snapshot_allValid hD _ _))
                      (BC.TypeDecl.fieldTypes_LCv hD hT
                        (BC.Values.LCv_iff.mpr fun τ h => (hlv.2.1 τ h).toLCv) i hi')
                    exact ⟨hwr, hle.toCompatRec hD hwr.toBC⟩
      refine ⟨⟨T_d, hT, hshape', harity, hτ, hc, ?_⟩, ?_, hhead⟩
      · dsimp only
        rintro τf rfl
        refine ⟨by simp only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length,
            hlen, hlenf], ?_, ?_⟩
        · intro i hi hi'
          have hi₀ : i < cs.length := by
            simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
          have hi₁ : i < (T_d.fieldTypes n (αs.getD (List.replicate T_d.lifetimes.length none))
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
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          intro i hi hi'
          have hi₀ : i < cs.length := by
            simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
          rw [SnapTable.realizeFields_getElem]
          simp only [SnapTable.realizeAt]
          rw [Values.cyclicSnapshot_get bases false _ cs i hi₀]
          have hwi := Values.WellFormed.get hcs i hi₀
          exact (hrep i hi₀).hasType_lower_link (.refl _) subset_rfl
            (hs.childLink (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi₀])
              hwi (hbcs i hi₀) false)
            (htyped rfl i hi₀ hi')
      · apply Values.WellFormed.of_forall_get
        intro i hi
        have hi₀ : i < cs.length := by
          simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
        rw [SnapTable.realizeFields_getElem]
        rw [Values.cyclicSnapshot_get bases hidden _ cs i hi₀]
        exact (hreal i hi₀).1

termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- Recover representation from source bounds and the constructed local
    target WF. Whole-binding checks and same-target cyclic pairs remain separate. -/
theorem Value.cyclicSnapshot_repr_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {g : Finset Lifetime} {hg : g ⊆ Γ.live} {anc : Finset (Lifetime × Lifetime)} {hanc : ∀ p ∈ anc, p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen}
    {Α : BC.LftSet} {allow : Bool}
    {bases : SnapTable} (v : Value) (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow)
    (hw : (v.cyclicSnapshot bases hidden Α).WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow)
    (hb : v.SnapshotBounds D Δ ⟨Γ, g, hg, anc, hanc⟩ Α bases) (hs : v.SnapSmaller D Δ ⟨Γ, g, hg, anc, hanc⟩ bases) :
    CyclicRepr D Δ ⟨Γ, g, hg, anc, hanc⟩ v (v.cyclicSnapshot bases hidden Α) := by
  have hctx := hb.ctx
  simp only at hctx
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
          have hview := ((hb.rb (.base rfl rfl)).1.shared (Δ := Δ.toBC)) bases.ctx
          have hbelow : ∀ τ ∈ ts, SharedSubtypeGhost D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (bases.bview ℓ) τ :=
            fun τ hτ => .transRule (SharedSubtypeMixed.of_bc hview)
              ((hv.2.2.2.2.1.mem_subtype (.tail _ hτ)).toSharedRec hD hv.2.2.2.2.2.2.2.1.toL)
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
                (hs.child (e := .loan) rfl hv.2.2.1 hbc true).1
              have hf : SubtypeMixed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ g .circ Α
                  (v.cyclicSnapshot bases true Α).toBC f :=
                .transRule (.transRule hdec hv.2.2.2.pkill) (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
              exact .inr (hb.eraseLe _ _ _ hf hw.2.2.1.toBC (hw.2.2.1.weak hD).toBC_closed)
          | some β => exact .inl rfl
  | activatedResBorrow α p β f v =>
      have hbc := hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))
      have hlt := Value.sizeOf_childAt (v := .activatedResBorrow α p β f v) (e := .loan) rfl
      have hchild := v.cyclicSnapshot_repr_of hidden hD hv.2.1 hw.2.1 hbc (hs.mono hlt)
      have h := Value.cyclicSnapshot_repr_arb hidden hD hv hw.2.1 hb hchild
        (hchild.toBC_subtype (hs.child (e := .loan) rfl hv.2.1 hbc hidden).1)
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
          have hview := ((hb.crb (.base rfl rfl)).1.shared (Δ := Δ.toBC)) bases.ctx
          have hbelow : ∀ τ ∈ ts, SharedSubtypeGhost D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (bases.bview ℓ) τ :=
            fun τ hτ => .transRule (SharedSubtypeMixed.of_bc hview)
              ((hv.2.2.2.2.1.mem_subtype (.tail _ hτ)).toSharedRec hD hv.2.2.2.2.2.2.1.toL)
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
      have hsh := hbase.toSharedRec hD hwBase
      have hview := ((hb.cmlView (.base rfl rfl)).1.shared (Δ := Δ.toBC)) bases.ctx
      have hbelow : ∀ τ ∈ τs, SharedSubtypeGhost D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ (bases.lview ℓ) τ :=
        fun τ hτ => .transRule (SharedSubtypeMixed.of_bc hview) (.transRule hsh
          ((hv.2.2.1.mem_subtype (.tail _ hτ)).toSharedRec hD hv.2.2.2.1.toL))
      refine ⟨rfl, rfl, rfl, rfl, hsh, _, ?_, ViewExt.refl⟩
      clear hv hw hb hview hsh hs
      induction τs with
      | nil => exact .nil
      | cons τ τs ih =>
          exact .cons (hbelow τ (by simp))
            (ih (fun σ hσ => hbelow σ (by simp [hσ])))
  | tuple cs =>
      have hall : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ cs[i] (cs[i].cyclicSnapshot bases hidden Α) := by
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
  | adt T n cons αs τs cs =>
      have hall : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ cs[i] (bases.realizeAt hidden Α T n cons αs τs i
            (cs[i].cyclicSnapshot bases hidden Α)) := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have hwi := Values.WellFormed.get hv.2.1 i hi
        have hbc := hb.subread_at
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
          (Value.alphaAt_fieldAdt hi)
        have hlt := Value.sizeOf_childAt (v := .adt T n cons αs τs cs) (c := cs[i])
          (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
        have hnew := cs[i].cyclicSnapshot_wellFormed_of hidden hD hwi.to_allowDead hbc
          (fun _ => rfl) (hs.mono hlt)
        have hrel := bases.realizeAt_realized hidden Α T n cons αs τs i
          (cs[i].cyclicSnapshot bases hidden Α)
        rw [hb.decls] at hrel
        exact (cs[i].cyclicSnapshot_repr_of hidden hD hwi.to_allowDead hnew hbc
          (hs.mono hlt)).realized hrel
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · cases hidden with
        | false => exact Or.inl ⟨by simp, by simp⟩
        | true =>
            cases cons with
            | false => exact Or.inr ⟨rfl, rfl, rfl⟩
            | true => exact Or.inl ⟨rfl, rfl⟩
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
  | adt T n cons αs τs cs =>
      refine ⟨by simp, Values.Exposed.of_get fun i hi => ?_⟩
      have hi₀ : i < cs.length := by
        simpa only [SnapTable.realizeFields_length, Values.cyclicSnapshot_length] using hi
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      rw [SnapTable.realizeFields_getElem]
      rw [Values.cyclicSnapshot_get bases true A cs i hi₀]
      exact (bases.realizeAt_realized true A T n cons αs τs i _).exposed
        (cs[i].cyclicSnapshot_exposed bases A)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- The `±Γ` facts of the pass (`CyclicRepr.LinkBases`), from the `±Γ` facts of the source
    (`Value.SnapshotBounds`) and those of the smaller values. -/
theorem Value.cyclicSnapshot_linkBases_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {g : Finset Lifetime} {hg : g ⊆ Γ.live}
    {anc : Finset (Lifetime × Lifetime)} {hanc : ∀ p ∈ anc, p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow)
    (hb : v.SnapshotBounds D Δ ⟨Γ, g, hg, anc, hanc⟩ Α bases)
    (hs : v.SnapSmaller D Δ ⟨Γ, g, hg, anc, hanc⟩ bases) :
    CyclicRepr.LinkBases D Δ ⟨Γ, g, hg, anc, hanc⟩ v (v.cyclicSnapshot bases hidden Α) := by
  have hctx := hb.ctx
  simp only at hctx
  subst hctx
  refine CyclicRepr.LinkBases.of_childAt ⟨?view, ?abs⟩ ?child
  case child =>
    intro e c hc
    obtain ⟨d, hd, hrel⟩ := Value.cyclicSnapshot_childAt hc bases hidden Α
    have hr : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
    have ho := (hs c _ (v.snapshotChildMode hidden) (Value.sizeOf_childAt hc)
      (hv.read_at hr) (hb.subread hr)).2.2
    rw [hb.decls] at hrel
    exact ⟨d, hd, ho.realized hrel⟩
  case abs =>
    intro T n αs τs cs he
    subst he
    obtain ⟨⟨T_d, hT, hshape, hα, hτ, hn, hfields⟩, hcs, hhead⟩ := hv
    cases hidden with
    | false =>
        rw [Value.cyclicSnapshot]
        cases αs with
        | none =>
            exact .refl (by simp only [Value.toBC, Bool.or_false, Bool.not_false,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte])
        | some αs =>
            exact .refl (by simp only [Value.toBC, Bool.or_false, Bool.not_false,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte])
    | true =>
        cases αs with
        | none => exact absurd (hshape.mpr rfl) (by simp)
        | some αs =>
            simp only [Option.getD_some] at hfields
            obtain ⟨hl, -, htyped⟩ := hfields (T_d.fieldTypes n αs τs) rfl
            rw [Value.cyclicSnapshot]
            simp only [Bool.false_or, Bool.not_false, Bool.true_and, ↓reduceIte, Value.toBC]
            refine .consAdt rfl (by rw [coeLft_eq_map]) hT (by simpa using hα αs rfl) rfl
              (fun _ _ => .refl rfl) hn rfl
              (by simp [SnapTable.realizeFields_length, Values.cyclicSnapshot_length, hl]) ?_
            intro i hi
            have hi₀ : i < cs.length := by
              simpa only [List.length_map, SnapTable.realizeFields_length,
                Values.cyclicSnapshot_length] using hi
            have hi' : i < (T_d.fieldTypes n αs τs).length := by omega
            have hwi := (Values.WellFormed.get hcs i hi₀).to_allowDead
            have hbc := hb.subread_at
              (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
              (Value.alphaAt_fieldAdt hi₀)
            have hci : (Value.adt T n false (some αs) τs cs).childAt (.field i) = some cs[i] := by
              simp only [Value.childAt, List.getElem?_eq_getElem hi₀]
            have hlt := Value.sizeOf_childAt hci
            have hnew := cs[i].cyclicSnapshot_wellFormed_of true hD hwi hbc (fun _ => rfl)
              (hs.mono hlt)
            have hrep := cs[i].cyclicSnapshot_repr_of true hD hwi hnew hbc (hs.mono hlt)
            have ho := hs.child hci hwi hbc true
            have hle := hb.realizeLePm hT (List.getElem?_eq_getElem hi') hnew (ho.2.1 rfl)
              ((hrep.toBC_link (.refl _) subset_rfl ho.2.2).transRule
                (htyped trivial i hi₀ hi'))
            simpa only [List.getElem_map, SnapTable.realizeFields_getElem,
              Values.cyclicSnapshot_get bases true Α cs i hi₀, SnapTable.realizeAt] using hle
  case view =>
    cases v with
    | lit | fnPtr | ifThenElse | var | tuple | box | mutBorrow | deadMutBorrow
    | cyclicMutBorrow | fakeMutLoan | shrLoan | deadShrBorrow | bot | adt =>
        rw [Value.cyclicSnapshot]
        trivial
    | mutLoan | virtualMutLoan | resLoan | cyclicResLoan =>
        rw [Value.cyclicSnapshot]
        dsimp only [CyclicRepr.NodeView]
        intros
        rename_i hx
        cases hx
        exact .refl rfl
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        rw [Value.cyclicSnapshot]
        dsimp only [CyclicRepr.NodeView]
        intros
        rename_i hx
        cases hx
        exact latestFuture_replicate_lePm (hb.cmlPm (.base rfl rfl))
          (hb.cmlViewPm (.base rfl rfl))
    | resBorrow res ℓ α₀ α p ts β₀ β f₀ f =>
        cases hidden with
        | false =>
            simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]
            dsimp only [CyclicRepr.NodeView]
            intros
            rename_i hx
            cases hx
            exact .refl rfl
        | true =>
            simp only [Value.cyclicSnapshot, ↓reduceIte]
            dsimp only [CyclicRepr.NodeView]
            intros
            rename_i hx
            cases hx
            exact latestFuture_replicate_lePm (.refl rfl) (hb.rbPm (.base rfl rfl))
    | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
        cases hidden with
        | false =>
            simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]
            dsimp only [CyclicRepr.NodeView]
            intros
            rename_i hx
            cases hx
            exact .refl rfl
        | true =>
            simp only [Value.cyclicSnapshot, ↓reduceIte]
            dsimp only [CyclicRepr.NodeView]
            intros
            rename_i hx
            cases hx
            exact latestFuture_replicate_lePm (.refl rfl) (hb.crbPm (.base rfl rfl))
    | shrBorrow ℓ α₀ τ₀ α τ =>
        cases hidden with
        | false =>
            simp only [Value.cyclicSnapshot, Bool.false_eq_true, ↓reduceIte]
            dsimp only [CyclicRepr.NodeView]
            intros
            rename_i hx
            cases hx
            exact .refl rfl
        | true =>
            simp only [Value.cyclicSnapshot, ↓reduceIte]
            dsimp only [CyclicRepr.NodeView]
            intros
            rename_i hx
            cases hx
            -- PN-TODO(PS-7-snapshot/RC-18): the hidden snapshot replaces the current view `τ`
            -- of a shared borrow by its initial view `τ₀`, so its link reading needs
            -- `τ₀ ≤ˢ τ` at `±Γ`; `wf_value` (shared borrow) gives `τ₀ ≤ˢ τ` at `∘` only
            -- (`hv.2.1`), and `∘ ⇒ ±` fails at function pointers (`-FnPtr-Neg-Kill` needs
            -- `pure_type`/`protected`). Closed by RC-18 (the shared-view conjuncts of
            -- `wf_value` read at `±Γ`), which is an owner decision (rule/invariant change).
            sorry
    | activatedResLoan α p c β f u =>
        cases hidden with
        | false =>
            simp only [Value.cyclicSnapshot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            dsimp only [CyclicRepr.NodeView]
            intros
            rename_i hx
            cases hx
            exact .refl rfl
        | true =>
            cases β with
            | some β =>
                simp only [Value.cyclicSnapshot, Bool.true_and, Option.isNone_some,
                  Bool.false_eq_true, ↓reduceIte]
                dsimp only [CyclicRepr.NodeView]
                intros
                rename_i hx
                cases hx
                exact .refl rfl
            | none =>
                have hbc := hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl))
                have hlt := Value.sizeOf_childAt (v := .activatedResLoan α p c none f u)
                  (e := .loan) rfl
                have hu := hv.2.2.1.to_allowDead
                have hl := u.cyclicSnapshot_wellFormed_of true hD hu hbc (fun _ => rfl)
                  (hs.mono hlt)
                have hr := u.cyclicSnapshot_repr_of true hD hu hl hbc (hs.mono hlt)
                have hdec : SubtypeMixed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ g
                    (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) Α (u.cyclicSnapshot bases true Α).toBC
                    u.toBC :=
                  hr.toBC_link (.refl _) subset_rfl
                    (hs.childLink (e := .loan) rfl hv.2.2.1 hbc true)
                have hf : SubtypeMixed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ g
                    (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) Α (u.cyclicSnapshot bases true Α).toBC f :=
                  .transRule (.transRule hdec hv.2.2.2) (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
                simp only [Value.cyclicSnapshot, Bool.true_and, Option.isNone_none, ↓reduceIte]
                dsimp only [CyclicRepr.NodeView]
                intros
                rename_i hx
                cases hx
                exact hb.eraseLePm _ _ _ hf hl.toBC (hl.weak hD).toBC_closed
    | activatedResBorrow α p β f u =>
        cases hidden with
        | false =>
            simp only [Value.cyclicSnapshot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            dsimp only [CyclicRepr.NodeView]
            intros
            rename_i hx
            cases hx
            exact .refl rfl
        | true =>
            cases β with
            | none =>
                simp only [Value.cyclicSnapshot, Bool.true_and, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte]
                dsimp only [CyclicRepr.NodeView]
                intros
                rename_i hx
                cases hx
                exact .refl rfl
            | some β =>
                have hbc := hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))
                have hlt := Value.sizeOf_childAt (v := .activatedResBorrow α p (some β) f u)
                  (e := .loan) rfl
                have hu := hv.2.1.to_allowDead
                have hb' := u.cyclicSnapshot_wellFormed_of true hD hu hbc (fun _ => rfl)
                  (hs.mono hlt)
                have hr := u.cyclicSnapshot_repr_of true hD hu hb' hbc (hs.mono hlt)
                cases hproj : (u.cyclicSnapshot bases true Α).toBC.borrowCurrent with
                | none =>
                    simp only [Value.cyclicSnapshot, Bool.true_and, Option.isSome_some, ↓reduceIte,
                      hproj, Option.map_none, Option.getD_none]
                    dsimp only [CyclicRepr.NodeView]
                    intros
                    rename_i hx
                    cases hx
                    exact .refl rfl
                | some c =>
                    have hsubPm : SubtypeMixed D Δ ⟨bases.ctx, g, hg, anc, hanc⟩ g
                        (.pm ⟨bases.ctx, g, hg, anc, hanc⟩) Α (u.cyclicSnapshot bases true Α).toBC
                        (.mutBorrow (some (.free β)) f p) :=
                      .transRule (hr.toBC_link (.refl _) subset_rfl
                        (hs.childLink (e := .loan) rfl hv.2.1 hbc true)) hv.2.2
                    have htfPm := hsubPm.toTransFreeRecPol hD hb'.toBC hb'.toBC_closed
                      ((hsubPm.pkill.closed_iff hD).mp hb'.toBC_closed)
                    obtain ⟨hcur, -⟩ := SubtypeMixedTFP.borrowCurrent_idx htfPm hproj
                    have hhead := hv.toBC
                    simp only [Value.toBC, BC.Value.WellFormedL] at hhead
                    have hcc : c.Closed := (hcur.pkill.closed_iff hD).mpr (by lcv_close)
                    have hcw := (hcur.pkill.wellFormedL_iff hD hcc).mpr hhead.2.1
                    simp only [Value.cyclicSnapshot, Bool.true_and, Option.isSome_some, ↓reduceIte,
                      hproj, Option.map_some, Option.getD_some]
                    dsimp only [CyclicRepr.NodeView]
                    intros
                    rename_i hx
                    cases hx
                    exact hb.eraseLePm _ _ _ hcur hcw hcc

/-- The image facts, the exposure and the `±Γ` facts of the pass. -/
theorem Value.cyclicSnapshot_ordinaryBases
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {g : Finset Lifetime} {hg : g ⊆ Γ.live} {anc : Finset (Lifetime × Lifetime)} {hanc : ∀ p ∈ anc, p.1 ∈ Γ.frozen ∧ p.2 ∈ Γ.frozen}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ ⟨Γ, g, hg, anc, hanc⟩ Α allow) (hb : v.SnapshotBounds D Δ ⟨Γ, g, hg, anc, hanc⟩ Α bases) :
    CyclicRepr.OrdinaryBases D Δ ⟨Γ, g, hg, anc, hanc⟩ v (v.cyclicSnapshot bases hidden Α) ∧
      (hidden = true → (v.cyclicSnapshot bases hidden Α).Exposed) ∧
      CyclicRepr.LinkBases D Δ ⟨Γ, g, hg, anc, hanc⟩ v (v.cyclicSnapshot bases hidden Α) := by
  have hs : v.SnapSmaller D Δ ⟨Γ, g, hg, anc, hanc⟩ bases := fun c _ hidden' hlt hc hbc =>
    c.cyclicSnapshot_ordinaryBases hidden' hD hc hbc
  refine ⟨?_, fun h => by
    subst h
    exact v.cyclicSnapshot_exposed bases Α, v.cyclicSnapshot_linkBases_of hidden hD hv hb hs⟩
  have hctx := hb.ctx
  simp only at hctx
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
    intro T n αs τs cs he
    subst he
    obtain ⟨⟨T_d, hT, hshape, hα, hτ, hn, hfields⟩, hcs, hhead⟩ := hv
    cases hidden with
    | false =>
        rw [Value.cyclicSnapshot]
        cases αs with
        | none =>
            exact .refl (by simp only [Value.toBC, Bool.or_false, Bool.not_false,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte])
        | some αs =>
            exact .refl (by simp only [Value.toBC, Bool.or_false, Bool.not_false,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte])
    | true =>
        cases αs with
        | none => exact absurd (hshape.mpr rfl) (by simp)
        | some αs =>
            simp only [Option.getD_some] at hfields
            obtain ⟨hl, -, htyped⟩ := hfields (T_d.fieldTypes n αs τs) rfl
            rw [Value.cyclicSnapshot]
            simp only [Bool.false_or, Bool.not_false, Bool.true_and, ↓reduceIte, Value.toBC]
            refine .consAdt rfl (by rw [coeLft_eq_map]) hT (by simpa using hα αs rfl) rfl
              (fun _ _ => .refl rfl) hn rfl
              (by simp [SnapTable.realizeFields_length, Values.cyclicSnapshot_length, hl]) ?_
            intro i hi
            have hi₀ : i < cs.length := by
              simpa only [List.length_map, SnapTable.realizeFields_length,
                Values.cyclicSnapshot_length] using hi
            have hi' : i < (T_d.fieldTypes n αs τs).length := by omega
            have hwi := (Values.WellFormed.get hcs i hi₀).to_allowDead
            have hbc := hb.subread_at
              (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
              (Value.alphaAt_fieldAdt hi₀)
            have hci : (Value.adt T n false (some αs) τs cs).childAt (.field i) = some cs[i] := by
              simp only [Value.childAt, List.getElem?_eq_getElem hi₀]
            have hlt := Value.sizeOf_childAt hci
            have hnew := cs[i].cyclicSnapshot_wellFormed_of true hD hwi hbc (fun _ => rfl)
              (hs.mono hlt)
            have hrep := cs[i].cyclicSnapshot_repr_of true hD hwi hnew hbc (hs.mono hlt)
            have ho := hs.child hci hwi hbc true
            have hlv := hb.live
            obtain ⟨hle, -⟩ := hb.realizeLe hT (List.getElem?_eq_getElem hi') hnew (ho.2.1 rfl)
              ((hrep.toBC_subtype ho.1).trans (htyped trivial i hi₀ hi').pkill)
              (Value.toBC_LCv hD hnew (hbc.snapshot_allValid hD _ _))
              (BC.TypeDecl.fieldTypes_LCv hD hT
                (BC.Values.LCv_iff.mpr fun τ h => (hlv.2.1 τ h).toLCv) i hi')
            simpa only [List.getElem_map, SnapTable.realizeFields_getElem,
              Values.cyclicSnapshot_get bases true Α cs i hi₀, SnapTable.realizeAt] using hle
  case child =>
    intro e c hc
    obtain ⟨d, hd, hrel⟩ := Value.cyclicSnapshot_childAt hc bases hidden Α
    have hr : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
    have ho := (hs c _ (v.snapshotChildMode hidden) (Value.sizeOf_childAt hc)
      (hv.read_at hr) (hb.subread hr)).1
    rw [hb.decls] at hrel
    exact ⟨d, hd, ho.realized hrel⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    assumption

/-- Every local typing check of the snapshot is constructed from source W
    and the source table. The fields of an exposed abstract ADT are realized in
    permissive mode, hence the hidden mode requires it. -/
theorem Value.cyclicSnapshot_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    (v : Value) (hidden : Bool) (hD : D.WellFormed)
    (hv : v.WellFormed D Δ Γ Α allow) (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hallow : hidden = true → allow = true) :
    (v.cyclicSnapshot bases hidden Α).WellFormed D Δ Γ Α allow :=
  v.cyclicSnapshot_wellFormed_of hidden hD hv hb hallow
    fun c _ hidden' _ hc hbc => c.cyclicSnapshot_ordinaryBases hidden' hD hc hbc

/-- Construct target WF before recovering the source-only representation witness. -/
theorem Value.cyclicSnapshot_repr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allow : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (bases : SnapTable) (hD : D.WellFormed)
    (hv : (Value.adt T n false (some αs) τs []).WellFormed D Δ Γ Α allow)
    (hb : (Value.adt T n false (some αs) τs []).SnapshotBounds D Δ Γ Α bases)
    (hallow : allow = true) :
    (Value.adt T n false (some αs) τs []).cyclicSnapshot bases true Α =
        .adt T n true none τs [] ∧
    Value.WellFormed D Δ Γ Α (.adt T n true none τs []) allow ∧
    CyclicRepr D Δ Γ (.adt T n false (some αs) τs []) (.adt T n true none τs []) := by
  have he : (Value.adt T n false (some αs) τs []).cyclicSnapshot bases true Α =
      .adt T n true none τs [] := by
    simp only [Value.cyclicSnapshot, Values.cyclicSnapshot, Bool.false_or,
      Bool.not_false, Bool.true_and, ↓reduceIte, SnapTable.realizeFields, List.mapIdx_nil]
  exact ⟨he, he ▸ Value.cyclicSnapshot_wellFormed _ true hD hv hb (fun _ => hallow),
    he ▸ Value.cyclicSnapshot_repr _ true hD hv hb⟩

private theorem snapshot_unchanged_metadata_regression
    (bases : SnapTable) (T : String) (n : Nat)
    (αs : Option (List (Option Lifetime))) (τs : List BC.Value) :
    (Value.adt T n false αs τs []).cyclicSnapshot bases false ∅ =
        .adt T n false αs τs [] ∧
    (Value.adt T n true αs τs []).cyclicSnapshot bases true ∅ =
        .adt T n true αs τs [] := by
  simp only [Value.cyclicSnapshot, Values.cyclicSnapshot, Bool.false_or,
    Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.true_or,
    Bool.false_eq_true, ↓reduceIte, SnapTable.realizeFields, List.mapIdx_nil, and_self]

end BorrowCheck.LLBCA

end
