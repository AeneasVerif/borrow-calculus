/-
  BorrowCheck.BC.Proofs.CompatClosed — compatibility and shared subtyping relate
  closed types to closed types: their rules only relate free lifetimes.
-/
module

public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-! ### Well-formedness along compatibility and subtyping

Compatibility and (shared) subtyping between a well-formed type and another type
relate closed types to closed types, so they preserve `Value.WellFormedLayout`
(closedness included), in both directions (`Compat.wfLayout_fwd`). -/

theorem Compat.wfLayout_fwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ.WellFormedLayout D Δ) : τ'.WellFormedLayout D Δ :=
  Value.WellFormedLayout.iff_closed_L.mpr
    ⟨(h.closed_iff hD).mp (hw.closed _), (Compat.wellFormedL_iff hD h (hw.closed _)).mp hw.toL⟩

theorem Compat.wfLayout_bwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ'.WellFormedLayout D Δ) : τ.WellFormedLayout D Δ :=
  h.symm.wfLayout_fwd hD hw

/-- Well-formedness along compatibility, given the `callable` part of the target:
    compatibility ignores `⊥` and loans, so it cannot carry `callable`
    (`Tests/GammaCompatCS.lean`, `compatWfCS_inconsistent`: `fn(u32)` is well formed and
    compatible with `fn(⊥ u32)`, which is not). -/
theorem Compat.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ) (hcs : τ'.WellFormedCS D Δ) :
    τ'.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.mpr
    ⟨(h.closed_iff hD).mp hw.closed, (Compat.wellFormedL_iff hD h).mp hw.toL, hcs⟩

theorem Compat.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ'.WellFormed D Δ) (hcs : τ.WellFormedCS D Δ) :
    τ.WellFormed D Δ :=
  h.symm.wf_fwd hD hw hcs

private theorem cs_of_list {D : DeclCtx} {Δ : TyVarCtx} {τs τs' : List Value}
    (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].WellFormed D Δ → (τs'[i]'(hlen ▸ hi)).WellFormedCS D Δ)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ) : ∀ τ ∈ τs', τ.WellFormedCS D Δ := by
  intro τ hτ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
  exact h i (by omega) (hw _ (List.getElem_mem _))

private theorem cs_of_wfs {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value}
    (h : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ) : ∀ τ ∈ τs, τ.WellFormedCS D Δ := by
  intro τ hτ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
  exact (h i hi).toCS

/-- (Shared) subtyping carries the `callable` part of well-formedness from a well-formed
    source to its target (left to right only: Subtype-Bot, the Cons/Cons-Adt source
    annotations and ReservedLoan-Activate leave parts of the source unconstrained). The owner's
    well-formedness/callability premises on the targets of Adt, Cons, Cons-Adt, Adt-Struct,
    ReservedLoan(-Dead-Right), MutableBorrow, ReservedBorrow, Bottom and FnPtr supply every
    new type; transitivity rebuilds the middle type's layout from compatibility. -/
theorem subtyping_wellFormedCS_fwd {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {τ τ' : Value}, SharedSubtype D Δ Γ τ τ' → τ.WellFormed D Δ →
      τ'.WellFormedCS D Δ) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {τ τ' : Value}, Subtype D Δ Γ Α τ τ' → τ.WellFormed D Δ →
      τ'.WellFormedCS D Δ) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.WellFormed D Δ → v₁.WellFormedCS D Δ)
      (fun _ _ _ _ _ => True)
      (fun _ _ v₀ v₁ _ => v₀.WellFormed D Δ → v₁.WellFormedCS D Δ)
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.WellFormed D Δ → v₁.WellFormedCS D Δ)
      (fun _ _ _ _ _ => True)
      (fun _ _ v₀ v₁ _ => v₀.WellFormed D Δ → v₁.WellFormedCS D Δ)
      (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  all_goals first
    | (intros; trivial)
    | skip
  -- SharedSubtype
  case sRefl => intros; rename_i heq hw; subst heq; exact hw.toCS
  case sTransRule =>
    intros; rename_i h₁ _ ih₁ ih₂ hw
    exact ih₂ (Value.WellFormed.iff_layout_CS.mpr
      ⟨(h₁.toCompatRec hD hw.toL hw.closed).wfLayout_fwd hD hw.toLayout, ih₁ hw⟩)
  case sLiteralValue => intros; subst_vars; simp [Literal.Val.toType]
  case sMutBorrow =>
    intros; rename_i ihc hw; subst_vars
    exact Value.WellFormedCS.mutBorrow_iff.mpr
      ⟨Value.WellFormed.toCS (by assumption), ihc (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1⟩
  case sShrBorrow =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.shrBorrow_iff.mpr (ih (Value.WellFormed.shrBorrow_iff.mp hw).1)
  case sMutLoan =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.mutLoan_iff.mpr (ih (Value.WellFormed.mutLoan_iff.mp hw).1)
  case sShrLoan =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.shrLoan_iff.mpr (ih (Value.WellFormed.shrLoan_iff.mp hw).1)
  case sResBorrow =>
    intros; rename_i ihp _ hw; subst_vars
    exact Value.WellFormedCS.resBorrow_iff.mpr
      ⟨ihp (Value.WellFormed.resBorrow_iff.mp hw).2.1, Value.WellFormed.toCS (by assumption)⟩
  case sResBorrowActivate =>
    intros; rename_i hw; subst_vars
    have h := Value.WellFormed.resBorrow_iff.mp hw
    exact Value.WellFormedCS.mutBorrow_iff.mpr ⟨h.2.2.1.toCS, h.2.1.toCS⟩
  case sResBorrowRight =>
    intros; rename_i hw; subst_vars
    have h := Value.WellFormed.mutBorrow_iff.mp hw
    exact Value.WellFormedCS.resBorrow_iff.mpr ⟨h.2.2.1.toCS, h.2.1.toCS⟩
  case sResLoan =>
    intros; rename_i ihc ihf hw; subst_vars
    have h := Value.WellFormed.resLoan_iff.mp hw
    exact Value.WellFormedCS.resLoan_iff.mpr
      ⟨Value.WellFormed.toCS (by assumption), ihc h.2.2.2.1, ihf h.2.2.2.2.1⟩
  case sResLoanActivate =>
    intros; rename_i hw; subst_vars
    exact Value.WellFormedCS.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1.toCS
  case sResLoanDeadRight =>
    intros; rename_i hwp hwc hw; subst_vars
    exact Value.WellFormedCS.resLoan_iff.mpr
      ⟨hwp.toCS, hwc.toCS, (Value.WellFormed.mutLoan_iff.mp hw).1.toCS⟩
  case sBox =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.box_iff.mpr (ih (Value.WellFormed.box_iff.mp hw))
  case sTuple =>
    intros; rename_i hlen _ ih hw; subst_vars
    exact Value.WellFormedCS.tuple_iff.mpr (cs_of_list hlen ih (Value.WellFormed.tuple_iff.mp hw))
  case sBot =>
    intros; rename_i hwb hw; subst_vars
    exact Value.WellFormedCS.bot_iff.mpr hwb.toCS
  case sMutLoanDeadLeft =>
    intros; rename_i ih hw; subst_vars
    exact ih (Value.WellFormed.mutLoan_iff.mp hw).1
  case sShrLoanLeft =>
    intros; rename_i ih hw; subst_vars
    exact ih (Value.WellFormed.shrLoan_iff.mp hw).1
  case sMutLoanRight =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.mutLoan_iff.mpr (ih hw)
  case sShrLoanRight =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.shrLoan_iff.mpr (ih hw)
  case sAdt =>
    intros; rename_i hd _ _ hlenτ _ hwτ' hcall _ hw; subst_vars
    refine Value.WellFormedCS.adt_iff.mpr ⟨fun T_d' hd' j hj hc => ?_, cs_of_wfs hwτ'⟩
    cases hd.unique hd'
    exact (hcall j (by omega) hc).2
  case sCons =>
    intros; rename_i hlenτ _ hwτ' hlenυ _ ih hw; subst_vars
    have h := Value.WellFormed.cons_iff.mp hw
    exact Value.WellFormedCS.cons_iff.mpr ⟨cs_of_wfs hwτ', cs_of_list hlenυ ih h.2.2⟩
  case sConsAdt =>
    intros; rename_i hd _ _ _ hcall hwτ' _ _ _ _ _ _; subst_vars
    refine Value.WellFormedCS.adt_iff.mpr ⟨fun T_d' hd' j hj hc => ?_, cs_of_wfs hwτ'⟩
    cases hd.unique hd'
    exact hcall j hj hc
  case sAdtStruct =>
    intros; rename_i hd _ _ _ _ _ _ hwτ' hτf hlenυ _ ih hw; subst_vars
    refine Value.WellFormedCS.cons_iff.mpr ⟨cs_of_wfs hwτ', ?_⟩
    intro υ hυ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
    exact ih k (by omega) (TypeDecl.fieldTypes_wellFormed hD hd hw k (by omega))
  case sFnPtr => intros; subst_vars; exact Value.WellFormed.toCS (by assumption)
  case sSymbolicElim => intros; subst_vars; simp
  case sSymbolicSubtype => intros; subst_vars; simp
  case sIfThenElse =>
    intros; rename_i ih₀ ih₁ hw; subst_vars
    have h := Value.WellFormed.ifThenElse_iff.mp hw
    exact Value.WellFormedCS.ifThenElse_iff.mpr ⟨ih₀ h.2.1, ih₁ h.2.2⟩
  -- Subtype
  case refl => intros; rename_i heq hw; subst heq; exact hw.toCS
  case transRule =>
    intros; rename_i h₁ _ ih₁ ih₂ hw
    exact ih₂ (Value.WellFormed.iff_layout_CS.mpr
      ⟨(h₁.toCompatRec hD hw.toL hw.closed).wfLayout_fwd hD hw.toLayout, ih₁ hw⟩)
  case literalValue => intros; subst_vars; simp [Literal.Val.toType]
  case mutBorrow =>
    intros; rename_i ihc hw; subst_vars
    exact Value.WellFormedCS.mutBorrow_iff.mpr
      ⟨Value.WellFormed.toCS (by assumption), ihc (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1⟩
  case shrBorrow =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.shrBorrow_iff.mpr (ih (Value.WellFormed.shrBorrow_iff.mp hw).1)
  case mutLoan =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.mutLoan_iff.mpr (ih (Value.WellFormed.mutLoan_iff.mp hw).1)
  case shrLoan =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.shrLoan_iff.mpr (ih (Value.WellFormed.shrLoan_iff.mp hw).1)
  case resBorrow =>
    intros; rename_i ihp _ hw; subst_vars
    exact Value.WellFormedCS.resBorrow_iff.mpr
      ⟨ihp (Value.WellFormed.resBorrow_iff.mp hw).2.1, Value.WellFormed.toCS (by assumption)⟩
  case resBorrowActivate =>
    intros; rename_i hw; subst_vars
    have h := Value.WellFormed.resBorrow_iff.mp hw
    exact Value.WellFormedCS.mutBorrow_iff.mpr ⟨h.2.2.1.toCS, h.2.1.toCS⟩
  case resBorrowRight =>
    intros; rename_i hw; subst_vars
    have h := Value.WellFormed.mutBorrow_iff.mp hw
    exact Value.WellFormedCS.resBorrow_iff.mpr ⟨h.2.2.1.toCS, h.2.1.toCS⟩
  case resLoan =>
    intros; rename_i ihc ihf hw; subst_vars
    have h := Value.WellFormed.resLoan_iff.mp hw
    exact Value.WellFormedCS.resLoan_iff.mpr
      ⟨Value.WellFormed.toCS (by assumption), ihc h.2.2.2.1, ihf h.2.2.2.2.1⟩
  case resLoanActivate =>
    intros; rename_i hw; subst_vars
    exact Value.WellFormedCS.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1.toCS
  case resLoanDeadRight =>
    intros; rename_i hwp hwc hw; subst_vars
    exact Value.WellFormedCS.resLoan_iff.mpr
      ⟨hwp.toCS, hwc.toCS, (Value.WellFormed.mutLoan_iff.mp hw).1.toCS⟩
  case shrLoanSubsumed =>
    intros; rename_i ih hw; subst_vars
    exact ih (Value.WellFormed.shrLoan_iff.mp hw).1
  case box =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.box_iff.mpr (ih (Value.WellFormed.box_iff.mp hw))
  case tuple =>
    intros; rename_i hlen _ ih hw; subst_vars
    exact Value.WellFormedCS.tuple_iff.mpr (cs_of_list hlen ih (Value.WellFormed.tuple_iff.mp hw))
  case bot =>
    intros; rename_i hwb _ hw; subst_vars
    exact Value.WellFormedCS.bot_iff.mpr hwb.toCS
  case mutLoanDeadLeft =>
    intros; rename_i ih hw; subst_vars
    exact ih (Value.WellFormed.mutLoan_iff.mp hw).1
  case shrLoanDeadLeft =>
    intros; rename_i ih hw; subst_vars
    exact ih (Value.WellFormed.shrLoan_iff.mp hw).1
  case mutLoanRight =>
    intros; rename_i ih _ hw; subst_vars
    exact Value.WellFormedCS.mutLoan_iff.mpr (ih hw)
  case mutLoanSame =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.mutLoan_iff.mpr (ih hw)
  case shrLoanRight =>
    intros; rename_i ih hw; subst_vars
    exact Value.WellFormedCS.shrLoan_iff.mpr (ih hw)
  case adt =>
    intros; rename_i hd _ _ hlenτ _ hwτ' hcall _ hw; subst_vars
    refine Value.WellFormedCS.adt_iff.mpr ⟨fun T_d' hd' j hj hc => ?_, cs_of_wfs hwτ'⟩
    cases hd.unique hd'
    exact (hcall j (by omega) hc).2
  case cons =>
    intros; rename_i hlenτ _ hwτ' hlenυ _ ih hw; subst_vars
    have h := Value.WellFormed.cons_iff.mp hw
    exact Value.WellFormedCS.cons_iff.mpr ⟨cs_of_wfs hwτ', cs_of_list hlenυ ih h.2.2⟩
  case consAdt =>
    intros; rename_i hd _ _ _ hcall hwτ' _ _ _ _ _ _; subst_vars
    refine Value.WellFormedCS.adt_iff.mpr ⟨fun T_d' hd' j hj hc => ?_, cs_of_wfs hwτ'⟩
    cases hd.unique hd'
    exact hcall j hj hc
  case adtStruct =>
    intros; rename_i hd _ _ _ _ _ _ hwτ' hτf hlenυ _ ih hw; subst_vars
    refine Value.WellFormedCS.cons_iff.mpr ⟨cs_of_wfs hwτ', ?_⟩
    intro υ hυ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
    exact ih k (by omega) (TypeDecl.fieldTypes_wellFormed hD hd hw k (by omega))
  case fnPtr => intros; subst_vars; exact Value.WellFormed.toCS (by assumption)
  case symbolicElim => intros; subst_vars; simp
  case symbolicSubtype => intros; subst_vars; simp
  case ifThenElse =>
    intros; rename_i ih₀ ih₁ hw; subst_vars
    have h := Value.WellFormed.ifThenElse_iff.mp hw
    exact Value.WellFormedCS.ifThenElse_iff.mpr ⟨ih₀ h.2.1, ih₁ h.2.2⟩

theorem Subtype.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  Value.WellFormed.iff_layout_CS.mpr
    ⟨(h.toCompatRec hD hw.toL).wfLayout_fwd hD hw.toLayout,
      (subtyping_wellFormedCS_fwd hD).2 h hw⟩

/-- Well-formedness of a subtyping source from its target, given the source's `callable`
    part (only the layout part transfers backwards). -/
theorem Subtype.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ'.WellFormed D Δ) (hcs : τ.WellFormedCS D Δ) : τ.WellFormed D Δ :=
  Value.WellFormed.iff_layout_CS.mpr
    ⟨(h.toCompatRec_target hD hw.toL).wfLayout_bwd hD hw.toLayout, hcs⟩

theorem Subtype.wf_compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : Compat D τ τ' :=
  h.toCompatRec hD hw.toL

theorem SharedSubtype.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  Value.WellFormed.iff_layout_CS.mpr
    ⟨(h.toCompatRec hD hw.toL).wfLayout_fwd hD hw.toLayout,
      (subtyping_wellFormedCS_fwd hD).1 h hw⟩

/-- `Subtype.wf_bwd` for shared subtyping. -/
theorem SharedSubtype.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ'.WellFormed D Δ) (hcs : τ.WellFormedCS D Δ) : τ.WellFormed D Δ :=
  Value.WellFormed.iff_layout_CS.mpr
    ⟨(h.toCompatRec_target hD hw.toL).wfLayout_bwd hD hw.toLayout, hcs⟩

theorem SharedSubtype.wf_compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : Compat D τ τ' :=
  h.toCompatRec hD hw.toL

end BorrowCheck.BC

end
