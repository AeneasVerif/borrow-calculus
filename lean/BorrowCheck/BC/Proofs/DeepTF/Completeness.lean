/-
  BorrowCheck.BC.Proofs.DeepTF.Completeness — completeness of the deep trans-free
  normal form (`DeepTF/Defs.lean`): every core regular or shared derivation from a
  well-formed source has a deep trans-free derivation.

  Structural recursion on the core derivation, mirroring `Subtype.toTransFree`
  (`TransFree.lean`): every rule maps to its deep trans-free twin (the reserved
  conversions to their focused forms with a reflexive continuation), and
  `Subtype-Trans` / `SharedSubtype-Trans` are discharged by cut elimination
  (`SubtypeDTF.trans`, `SharedDTF.trans`, `DeepTF/Cut.lean`). `Forgettable`
  premises are kept as they are.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Cut

@[expose] public section

namespace BorrowCheck.BC

/-- Layout-equivalent values are deep trans-free subtypes of each other in both
    directions, in any context, when they are closed outside their layout
    annotations. -/
theorem Value.LayoutEquivalent.subtypeDTF {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet},
      v.LCv [] → v.WellFormedRec D Δ → w.WellFormedRec D Δ →
      SubtypeDTF D Δ Γ Α v w ∧ SubtypeDTF D Δ Γ Α w v := by
  induction h with
  | refl he =>
      intro Δ Γ Α _ _ _
      subst he
      exact ⟨.refl rfl, .refl rfl⟩
  | @tuple v w vs ws he₀ he₁ hlen hs ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      rw [Value.WellFormedRec.tuple_iff] at hw hw'
      constructor
      · refine .tuple rfl rfl hlen fun i hi => ?_
        exact (ih i hi (Values.LCv_iff.mp hlc _ (List.getElem_mem hi))
          (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))).1
      · refine .tuple rfl rfl hlen.symm fun i hi => ?_
        exact (ih i (by omega) (Values.LCv_iff.mp hlc _ (List.getElem_mem (by omega)))
          (hw _ (List.getElem_mem (by omega))) (hw' _ (List.getElem_mem hi))).2
  | mutBorrow he₀ he₁ hp hc ihp ihc =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      rw [Value.WellFormedRec.mutBorrow_iff] at hw hw'
      have hp' := ihp (Γ := Γ) (Α := ∅) hlc.2.1 hw.2.1 hw'.2.1
      exact ⟨.mutBorrow rfl rfl (.refl rfl) hp'.2 (ihc hlc.2.2 hw.2.2 hw'.2.2).1,
        .mutBorrow rfl rfl (.refl rfl) hp'.1 (ihc hlc.2.2 hw.2.2 hw'.2.2).2⟩
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      rw [Value.WellFormedRec.shrBorrow_iff] at hw hw'
      have hh := ih (Γ := Γ) (Α := ∅) hlc.2 hw hw'
      exact ⟨.shrBorrow rfl rfl (.refl rfl) (hh.1.toShared hD hw hw'),
        .shrBorrow rfl rfl (.refl rfl) (hh.2.toShared hD hw' hw)⟩
  | mutLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      rw [Value.WellFormedRec.mutLoan_iff] at hw hw'
      have hh := ih (Γ := Γ) (Α := Α) hlc.2 hw hw'
      exact ⟨.mutLoan rfl rfl (.refl rfl) hh.1, .mutLoan rfl rfl (.refl rfl) hh.2⟩
  | shrLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      rw [Value.WellFormedRec.shrLoan_iff] at hw hw'
      exact ⟨.shrLoan rfl rfl (.refl rfl) (ih hlc.2 hw hw').1,
        .shrLoan rfl rfl (.refl rfl) (ih hlc.2 hw hw').2⟩
  | resBorrow he₀ he₁ _ _ ihp ihf =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      rw [Value.WellFormedRec.resBorrow_iff] at hw hw'
      have hf' := ihf (Γ := Γ) (Α := ∅) hlc.2.2.2 hw.2.2 hw'.2.2
      exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl) (ihp hlc.2.1 hw.2.1 hw'.2.1).1 hf'.2,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) (ihp hlc.2.1 hw.2.1 hw'.2.1).2 hf'.1⟩
  | resLoan he₀ he₁ _ _ _ ihp ihc ihf =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      rw [Value.WellFormedRec.resLoan_iff] at hw hw'
      have hp' := ihp (Γ := Γ) (Α := ∅) hlc.2.1 hw.2.2.1 hw'.2.2.1
      have hf' := ihf (Γ := Γ) (Α := Α) hlc.2.2.2.2 hw.2.2.2.2 hw'.2.2.2.2
      exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl) hp'.2
          (ihc hlc.2.2.1 hw.2.2.2.1 hw'.2.2.2.1).1 hf'.1,
        .resLoan rfl rfl (.refl rfl) (.refl rfl) hp'.1
          (ihc hlc.2.2.1 hw.2.2.2.1 hw'.2.2.2.1).2 hf'.2⟩
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      rw [Value.WellFormedRec.box_iff] at hw hw'
      have hh := ih (Γ := Γ) (Α := Α) hlc hw hw'
      exact ⟨.box rfl rfl hh.1, .box rfl rfl hh.2⟩
  | @adt v w T T_d αs vs ws he₀ he₁ hd hlen _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      have hwv := (Value.WellFormedRec.adt_iff.mp hw).2
      have hww := (Value.WellFormedRec.adt_iff.mp hw').2
      have hv : ∀ i (hi : i < vs.length), ∀ p, SubtypeVDTF D Δ Γ p vs[i] ws[i] := by
        intro i hi p
        have hh := ih i hi (Γ := Γ) (Α := ∅) (Values.LCv_iff.mp hlc.2 _ (List.getElem_mem hi))
          (hwv _ (List.getElem_mem hi)) (hww _ (List.getElem_mem (by omega)))
        cases p with
        | covariant => exact .covariant hh.1
        | contravariant => exact .contravariant hh.2
        | invariant => exact .invariant hh.1 hh.2
      have hl : ∀ p α, LftComp Γ p α α := by
        intro p α
        cases p with
        | covariant => exact .refl rfl
        | contravariant => exact .refl rfl
        | invariant => exact ⟨.refl rfl, .refl rfl⟩
      constructor
      · exact .adt rfl rfl hd rfl (fun i hi => hl _ _) hlen (fun i hi => hv i hi _)
      · refine .adt rfl rfl hd rfl (fun i hi => hl _ _) hlen.symm fun i hi => ?_
        have hh := ih i (by omega) (Γ := Γ) (Α := ∅)
          (Values.LCv_iff.mp hlc.2 _ (List.getElem_mem (by omega)))
          (hwv _ (List.getElem_mem (by omega))) (hww _ (List.getElem_mem hi))
        cases T_d.tyVarVariance i with
        | covariant => exact .covariant hh.2
        | contravariant => exact .contravariant hh.1
        | invariant => exact .invariant hh.2 hh.1
  | @cons v w T n ts us vs ws he₀ he₁ hlent ht hlenv _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      have hwv := (Value.WellFormedRec.cons_iff.mp hw).2.2
      have hww := (Value.WellFormedRec.cons_iff.mp hw').2.2
      constructor
      · refine .cons rfl rfl hlent ht hlenv fun i hi => ?_
        exact (ih i hi (Values.LCv_iff.mp hlc _ (List.getElem_mem hi))
          (hwv _ (List.getElem_mem hi)) (hww _ (List.getElem_mem (by omega)))).1
      · refine .cons rfl rfl hlent.symm (fun i hi => (ht i (by omega)).symm) hlenv.symm
          fun i hi => ?_
        exact (ih i (by omega) (Values.LCv_iff.mp hlc _ (List.getElem_mem (by omega)))
          (hwv _ (List.getElem_mem (by omega))) (hww _ (List.getElem_mem hi))).2
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro Δ Γ Α _ _ _
      exact ⟨.bot rfl rfl (.bot rfl) (.symm (.bot rfl hc)),
        .bot rfl rfl (.bot rfl) (.symm (.bot rfl hc.symm))⟩
  | fnPtr he₀ he₁ hlen hs hτ =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      have hh := (Value.LayoutEquivalent.fnPtr rfl rfl hlen hs hτ).subtypeRecV hD Δ Γ ∅ hlc hw hw'
      exact ⟨.fnPtr rfl rfl hh.1, .fnPtr rfl rfl hh.2⟩
  | ifThenElse he₀ he₁ _ _ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.LCv] at hlc
      rw [Value.WellFormedRec.ifThenElse_iff] at hw hw'
      have hh₀ := ih₀ (Γ := Γ) (Α := Α) hlc.1 hw.2.1 hw'.2.1
      have hh₁ := ih₁ (Γ := Γ) (Α := Α) hlc.2 hw.2.2 hw'.2.2
      exact ⟨.ifThenElse rfl rfl hh₀.1 hh₁.1, .ifThenElse rfl rfl hh₀.2 hh₁.2⟩

set_option maxHeartbeats 1000000 in
/-- Every shared and every regular subtyping derivation between well-formed
    values normalises to an enriched deep trans-free one between their sanitized
    forms. The induction runs on derivations between locally closed values
    (`subtypeBlock_closedRec`): every rule but `SharedSubtype-Trans` and
    `Subtype-Trans` maps to its deep trans-free twin, and the transitivity rules
    are the cut-elimination theorems `SharedDTF.trans` and `SubtypeDTF.trans`,
    whose endpoints are then locally closed. -/
private theorem subtypeBlock_toDeepTFSanitized {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value}, SharedSubtype D Δ Γ v₀ v₁ →
      v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ →
      SharedDTF D Δ Γ (v₀.sanitize []) (v₁.sanitize [])) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}, Subtype D Δ Γ Α v₀ v₁ →
      v₀.WellFormedRec D Δ → v₁.WellFormedRec D Δ →
      SubtypeDTF D Δ Γ (Α.image (LftVar.sanitize [])) (v₀.sanitize []) (v₁.sanitize [])) := by
  refine (fun hall => ⟨hall.1, hall.2.1⟩) (subtypeBlock_closedRec (Δ := Δ) hD
      (fun Γ v w => SharedDTF D Δ Γ v w) (fun Γ p v w => SharedVDTF D Δ Γ p v w)
      (fun Γ Α v w => SubtypeDTF D Δ Γ Α v w)
      (fun Γ p v w => SubtypeVDTF D Δ Γ p v w)
      (fun _ _ _ _ => True)
      (fun hΓ h => h.mono hΓ)
      (fun hΓ h => h.mono hΓ)
      (fun hΑ h => h.retarget_alpha (AlphaRetarget.of_mem_or_dead hΑ))
      (fun hu _ _ hlu _ hlw h₀ h₁ => SharedDTF.trans hD hu hlu.toLCv hlw.toLCv h₀ h₁)
      (fun hu _ _ hlu _ hlw h₀ h₁ => SubtypeDTF.trans hD hu hlu.toLCv hlw.toLCv h₀ h₁)
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse)
  case sRefl =>
      intros; intros; rename_i he₀ _ _ _ _
      exact .refl he₀
  case sLiteralValue => intros; intros; exact .literalValue (by assumption) (by assumption)
  case sSymbolicElim => intros; intros; exact .symbolicElim (by assumption) (by assumption)
  case sMutBorrow =>
      intros; intros; rename_i he₀ he₁ hle _ _ ihp ihc hw hw' hc hc'
      subst he₀; subst he₁
      obtain ⟨_, hwp, hwc⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw
      obtain ⟨_, hwp', hwc'⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw'
      exact .mutBorrow rfl rfl hle (ihp hwp' hwp (by lcv_close) (by lcv_close))
        (ihc hwc hwc' (by lcv_close) (by lcv_close))
  case sShrBorrow =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrBorrow rfl rfl hle (ih (Value.WellFormedRec.shrBorrow_iff.mp hw)
        (Value.WellFormedRec.shrBorrow_iff.mp hw') (by lcv_close) (by lcv_close))
  case sMutLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoan rfl rfl hle (ih (Value.WellFormedRec.mutLoan_iff.mp hw)
        (Value.WellFormedRec.mutLoan_iff.mp hw') (by lcv_close) (by lcv_close))
  case sShrLoan =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoan rfl rfl (ih (Value.WellFormedRec.shrLoan_iff.mp hw)
        (Value.WellFormedRec.shrLoan_iff.mp hw') (by lcv_close) (by lcv_close))
  case sResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf hw hw' hc hc'
      subst he₀; subst he₁
      have hr := Value.WellFormedRec.resBorrow_iff.mp hw
      have hr' := Value.WellFormedRec.resBorrow_iff.mp hw'
      exact .resBorrow rfl rfl hα hβ (ihp hr.2.1 hr'.2.1 (by lcv_close) (by lcv_close))
        (ihf hr'.2.2 hr.2.2 (by lcv_close) (by lcv_close))
  case sResBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd _ _ _ _
      subst he₁
      exact .resBorrowLeft he₀ hd (.refl rfl)
  case sResBorrowRight =>
      intros; intros; rename_i he₀ he₁ _ _ _ _
      subst he₀
      exact .resBorrowRightF he₁ (.refl rfl)
  case sResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf hw hw' hc hc'
      subst he₀; subst he₁
      have hr := Value.WellFormedRec.resLoan_iff.mp hw
      have hr' := Value.WellFormedRec.resLoan_iff.mp hw'
      exact .resLoan rfl rfl hα hβ hp
        (ihc hr.2.2.2.1 hr'.2.2.2.1 (by lcv_close) (by lcv_close))
        (ihf hr.2.2.2.2 hr'.2.2.2.2 (by lcv_close) (by lcv_close))
  case sResLoanActivate =>
      intros; intros; rename_i he₀ he₁ _ hpc hcf _ _ _ _
      subst he₁
      exact .resLoanLeft he₀ hpc hcf (.refl rfl)
  case sResLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf _ _ _ _
      subst he₀
      exact .resLoanRightF he₁ hd hpc hcf (.refl rfl)
  case sBox =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .box rfl rfl (ih (Value.WellFormedRec.box_iff.mp hw)
        (Value.WellFormedRec.box_iff.mp hw') (by lcv_close) (by lcv_close))
  case sTuple =>
      intros; intros; rename_i he₀ he₁ hlen _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .tuple rfl rfl hlen fun i hi => ih i hi
        (Value.WellFormedRec.tuple_iff.mp hw _ (List.getElem_mem hi))
        (Value.WellFormedRec.tuple_iff.mp hw' _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
  case sBot =>
      intros; intros; rename_i he₀ he₁ hcompat _ _ _ _
      exact .bot he₀ he₁ hcompat
  case sMutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoanDeadLeft rfl rfl hdead (ih (Value.WellFormedRec.mutLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close))
  case sShrLoanLeft =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoanLeft rfl rfl (ih (Value.WellFormedRec.shrLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close))
  case sMutLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (ih hw (Value.WellFormedRec.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close))
  case sShrLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (ih hw (Value.WellFormedRec.shrLoan_iff.mp hw')
        (by lcv_close) (by lcv_close))
  case sAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hα hlenτ _ ihτ hw hw' hc hc'
      subst he₀; subst he₁
      have hwτs := (Value.WellFormedRec.adt_iff.mp hw).2
      have hwτs' := (Value.WellFormedRec.adt_iff.mp hw').2
      simp only [Value.LC, Values.LC_iff] at hc hc'
      exact .adt rfl rfl hd hlenα hα hlenτ fun j hj => ihτ j hj
        (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hj)) (hc'.2 _ (List.getElem_mem (by omega)))
  case sCons =>
      intros; intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁
      exact .cons rfl rfl hlenτ hcompat hlenυ fun k hk => ihυ k hk
        ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        ((Value.WellFormedRec.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
  case sConsAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁; subst hτf
      simp only [Value.LC, Values.LC_iff] at hc'
      exact .consAdt rfl rfl hd hlenα hlenτ hcompat hn rfl hlenυ fun k hk => ihυ k hk
        ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        (TypeDecl.fieldTypes_wellFormedRec hD hd hw' k (by omega))
        (by lcv_close)
        (TypeDecl.fieldTypes_wellFormed hD hd ⟨⟨hc'.1, Values.LC_iff.mpr hc'.2⟩, hw'⟩ k
          (by omega)).toLC
  case sAdtStruct =>
      intros; intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁; subst hτf
      simp only [Value.LC, Values.LC_iff] at hc
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hcompat rfl hlenυ fun k hk => ihυ k hk
        (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk)
        ((Value.WellFormedRec.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (TypeDecl.fieldTypes_wellFormed hD hd ⟨⟨hc.1, Values.LC_iff.mpr hc.2⟩, hw⟩ k hk).toLC
        (by lcv_close)
  case sFnPtr =>
      intros; intros
      rename_i he₀ he₁ hlen L hsat hs ht _ _ _ _ _ _
      exact .fnPtr he₀ he₁ (.fnPtr he₀ he₁ hlen L hsat hs ht)
  case sSymbolicSubtype =>
      intros; intros; rename_i he₀ he₁ _ ih _ _ _ _
      exact .symbolicSubtype he₀ he₁ (ih (by simp) (by simp) (by simp [Value.LC])
        (by simp [Value.LC]))
  case sIfThenElse =>
      intros; intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc'
      subst he₀; subst he₁
      rw [Value.WellFormedRec.ifThenElse_iff] at hw hw'
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 (by lcv_close) (by lcv_close))
        (ih₁ hw.2.2 hw'.2.2 (by lcv_close) (by lcv_close))
  case sCovariant =>
      intros; intros; rename_i ih hw hw' hc hc'
      exact .covariant (ih hw hw' hc hc')
  case sContravariant =>
      intros; intros; rename_i ih hw hw' hc hc'
      exact .contravariant (ih hw' hw hc' hc)
  case sInvariant =>
      intros; intros; rename_i ih ih' hw hw' hc hc'
      exact .invariant (ih hw hw' hc hc') (ih' hw' hw hc' hc)
  case fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan
    | fResBorrow | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic
    | fIfThenElse =>
      intros; intros; trivial
  case refl =>
      intros; intros; rename_i he₀ _ _ _ _
      exact .refl he₀
  case literalValue => intros; intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; intros; exact .symbolicElim (by assumption) (by assumption)
  case fnPtr =>
      intros; intros
      rename_i he₀ he₁ hlen L hsat hs ht _ _ _ _ _ _
      exact .fnPtr he₀ he₁ (.fnPtr he₀ he₁ hlen L hsat hs ht)
  case symbolicSubtype =>
      intros; intros; rename_i he₀ he₁ _ ih _ _ _ _
      exact .symbolicSubtype he₀ he₁ (ih (by simp) (by simp) (by simp [Value.LC])
        (by simp [Value.LC]))
  case ifThenElse =>
      intros; intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc'
      subst he₀; subst he₁
      rw [Value.WellFormedRec.ifThenElse_iff] at hw hw'
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 (by lcv_close) (by lcv_close))
        (ih₁ hw.2.2 hw'.2.2 (by lcv_close) (by lcv_close))
  case resLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf hw hw' hc hc'
      subst he₀; subst he₁
      have hr := Value.WellFormedRec.resLoan_iff.mp hw
      have hr' := Value.WellFormedRec.resLoan_iff.mp hw'
      exact .resLoan rfl rfl hα hβ
        (ihp hr'.2.2.1 hr.2.2.1 (by lcv_close) (by lcv_close))
        (ihc hr.2.2.2.1 hr'.2.2.2.1 (by lcv_close) (by lcv_close))
        (ihf hr.2.2.2.2 hr'.2.2.2.2 (by lcv_close) (by lcv_close))
  case resBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf hw hw' hc hc'
      subst he₀; subst he₁
      have hr := Value.WellFormedRec.resBorrow_iff.mp hw
      have hr' := Value.WellFormedRec.resBorrow_iff.mp hw'
      exact .resBorrow rfl rfl hα hβ (ihp hr.2.1 hr'.2.1 (by lcv_close) (by lcv_close))
        (ihf hr'.2.2 hr.2.2 (by lcv_close) (by lcv_close))
  case resLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hcf hf _ hw _ hc _
      subst he₀; subst he₁
      have hr := Value.WellFormedRec.resLoan_iff.mp hw
      have hguard := Forgettable.of_subtypeRecLC hD
        (Value.WellFormedRec.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩)
        (by simp only [Value.LC] at hc ⊢; exact ⟨LftVar.LC_none [], hc.2.1, hc.2.2.1⟩)
        (Subtype.mutBorrow (α := none) rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)) hf
      exact .resLoanLeft rfl hr.1 hcf (.refl rfl) (Compat.refl rfl) hguard (.refl rfl)
  case resBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd _ _ _ _
      subst he₁
      exact .resBorrowLeft he₀ hd (.refl rfl)
  case resLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf _ _ _ _
      subst he₀
      exact .resLoanRight he₁ hd hpc hcf (.refl rfl)
  case resBorrowRight =>
      intros; intros; rename_i he₀ he₁ _ _ _ _
      subst he₀
      exact .resBorrowRight he₁ (.refl rfl)
  case mutBorrow =>
      intros; intros; rename_i he₀ he₁ hle hp _ ihp ihc hw hw' hc hc'
      subst he₀; subst he₁
      obtain ⟨_, hwp, hwc⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw
      obtain ⟨_, hwp', hwc'⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw'
      exact .mutBorrow rfl rfl hle (ihp hwp' hwp (by lcv_close) (by lcv_close))
        (ihc hwc hwc' (by lcv_close) (by lcv_close))
  case shrBorrow =>
      intros; intros; rename_i he₀ he₁ hle _ ihss hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrBorrow rfl rfl hle (ihss (Value.WellFormedRec.shrBorrow_iff.mp hw)
        (Value.WellFormedRec.shrBorrow_iff.mp hw') (by lcv_close) (by lcv_close))
  case mutLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoan rfl rfl hle (ih (Value.WellFormedRec.mutLoan_iff.mp hw)
        (Value.WellFormedRec.mutLoan_iff.mp hw') (by lcv_close) (by lcv_close))
  case shrLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoan rfl rfl hle (ih (Value.WellFormedRec.shrLoan_iff.mp hw)
        (Value.WellFormedRec.shrLoan_iff.mp hw') (by lcv_close) (by lcv_close))
  case shrLoanSubsumed =>
      intros; intros; rename_i he₀ he₁ hmem hle _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoanSubsumed rfl rfl hmem hle (ih (Value.WellFormedRec.shrLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close))
  case box =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .box rfl rfl (ih (Value.WellFormedRec.box_iff.mp hw)
        (Value.WellFormedRec.box_iff.mp hw') (by lcv_close) (by lcv_close))
  case tuple =>
      intros; intros; rename_i he₀ he₁ hlen _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .tuple rfl rfl hlen fun i hi => ih i hi
        (Value.WellFormedRec.tuple_iff.mp hw _ (List.getElem_mem hi))
        (Value.WellFormedRec.tuple_iff.mp hw' _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
  case bot =>
      intros; intros; rename_i he₀ he₁ hforget hcompat _ _ _ _ _
      subst he₀; subst he₁
      exact .bot rfl rfl hforget hcompat
  case mutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoanDeadLeft rfl rfl hdead (ih (Value.WellFormedRec.mutLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close))
  case shrLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoanDeadLeft rfl rfl hdead (ih (Value.WellFormedRec.shrLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close))
  case mutLoanRight =>
      intros; intros; rename_i he₀ he₁ _ hforget ih _ hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (ih hw (Value.WellFormedRec.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close)) hforget
  case mutLoanSame =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoanSame rfl rfl (ih hw (Value.WellFormedRec.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close))
  case shrLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (ih hw (Value.WellFormedRec.shrLoan_iff.mp hw')
        (by lcv_close) (by lcv_close))
  case adt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hα hlenτ _ ihτ hw hw' hc hc'
      subst he₀; subst he₁
      have hwτs := (Value.WellFormedRec.adt_iff.mp hw).2
      have hwτs' := (Value.WellFormedRec.adt_iff.mp hw').2
      simp only [Value.LC, Values.LC_iff] at hc hc'
      exact .adt rfl rfl hd hlenα hα hlenτ fun j hj => ihτ j hj
        (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hj)) (hc'.2 _ (List.getElem_mem (by omega)))
  case cons =>
      intros; intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁
      exact .cons rfl rfl hlenτ hcompat hlenυ fun k hk => ihυ k hk
        ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        ((Value.WellFormedRec.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
  case consAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁; subst hτf
      simp only [Value.LC, Values.LC_iff] at hc'
      exact .consAdt rfl rfl hd hlenα hlenτ hcompat hn rfl hlenυ fun k hk => ihυ k hk
        ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        (TypeDecl.fieldTypes_wellFormedRec hD hd hw' k (by omega))
        (by lcv_close)
        (TypeDecl.fieldTypes_wellFormed hD hd ⟨⟨hc'.1, Values.LC_iff.mpr hc'.2⟩, hw'⟩ k
          (by omega)).toLC
  case adtStruct =>
      intros; intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁; subst hτf
      simp only [Value.LC, Values.LC_iff] at hc
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hcompat rfl hlenυ fun k hk => ihυ k hk
        (TypeDecl.fieldTypes_wellFormedRec hD hd hw k hk)
        ((Value.WellFormedRec.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (TypeDecl.fieldTypes_wellFormed hD hd ⟨⟨hc.1, Values.LC_iff.mpr hc.2⟩, hw⟩ k hk).toLC
        (by lcv_close)
  case covariant =>
      intros; intros; rename_i ih hw hw' hc hc'
      exact .covariant (ih hw hw' hc hc')
  case contravariant =>
      intros; intros; rename_i ih hw hw' hc hc'
      exact .contravariant (ih hw' hw hc' hc)
  case invariant =>
      intros; intros; rename_i ih ih' hw hw' hc hc'
      exact .invariant (ih hw hw' hc hc') (ih' hw' hw hc' hc)

/-- Every subtyping between well-formed values closed outside their layout
    annotations normalises to an enriched deep trans-free one. The derivation between
    the sanitized endpoints (`subtypeBlock_toDeepTFSanitized`) is composed with
    the layout subtypings `v₀ ≤ v₀.sanitize []` and `v₁.sanitize [] ≤ v₁`. -/
theorem Subtype.toDeepTFRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hD : D.WellFormed) (hwf : v₀.WellFormedRec D Δ)
    (hl₀ : v₀.LCv []) (hl₁ : v₁.LCv [])
    (h : Subtype D Δ Γ Α v₀ v₁) : SubtypeDTF D Δ Γ Α v₀ v₁ := by
  have hw₁ := (h.wellFormedRec_iff hD).mp hwf
  have hws₀ := (Value.WellFormedRec.sanitize_iff hD v₀ []).mpr hwf
  have hws₁ := (Value.WellFormedRec.sanitize_iff hD v₁ []).mpr hw₁
  have hmid := ((subtypeBlock_toDeepTFSanitized hD).2 h hwf hw₁).retarget_alpha
    (AlphaRetarget.of_mem_or_dead (Γ := Γ) (Α' := Α) fun β hβ => by
      obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
      rcases β₀ with _ | ⟨x⟩ | b
      · exact Or.inl hβ₀
      · exact Or.inl hβ₀
      · rw [LftVar.sanitize_nil_bound]
        exact Or.inr .empty)
  have hleft := ((Value.layoutEquivalent_sanitize hD v₀ [] hl₀ hwf).subtypeDTF hD
    (Γ := Γ) (Α := Α) hl₀ hwf hws₀).1
  have hright := ((Value.layoutEquivalent_sanitize hD v₁ [] hl₁ hw₁).subtypeDTF hD
    (Γ := Γ) (Α := Α) hl₁ hw₁ hws₁).2
  exact SubtypeDTF.trans hD hwf hl₀ hl₁
    (SubtypeDTF.trans hD hwf hl₀ (Value.LC_sanitize v₁ []).toLCv hleft hmid) hright

/-- Every shared subtyping between well-formed values closed outside their
    layout annotations normalises to a deep trans-free one: the derivation
    between the sanitized endpoints is composed with the layout comparisons
    `v₀ ≤ v₀.sanitize []` and `v₁.sanitize [] ≤ v₁` (`Subtype.toDeepTFRec`). -/
theorem SharedSubtype.toDeepTFRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Value} (hD : D.WellFormed) (hwf : v₀.WellFormedRec D Δ)
    (hl₀ : v₀.LCv []) (hl₁ : v₁.LCv [])
    (h : SharedSubtype D Δ Γ v₀ v₁) : SharedDTF D Δ Γ v₀ v₁ := by
  have hw₁ := (h.wellFormedRec_iff hD).mp hwf
  have hws₀ := (Value.WellFormedRec.sanitize_iff hD v₀ []).mpr hwf
  have hws₁ := (Value.WellFormedRec.sanitize_iff hD v₁ []).mpr hw₁
  have hmid := (subtypeBlock_toDeepTFSanitized hD).1 h hwf hw₁
  have hleft := ((Value.layoutEquivalent_sanitize hD v₀ [] hl₀ hwf).subtypeDTF hD
    (Γ := Γ) (Α := ∅) hl₀ hwf hws₀).1.toShared hD hwf hws₀
  have hright := ((Value.layoutEquivalent_sanitize hD v₁ [] hl₁ hw₁).subtypeDTF hD
    (Γ := Γ) (Α := ∅) hl₁ hw₁ hws₁).2.toShared hD hws₁ hw₁
  exact SharedDTF.trans hD hwf hl₀ hl₁
    (SharedDTF.trans hD hwf hl₀ (Value.LC_sanitize v₁ []).toLCv hleft hmid) hright

/-- `SharedSubtype.toDeepTFRec` for a well-formed source. -/
theorem SharedSubtype.toDeepTF {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (hw : a.WellFormed D Δ) (hl : b.LCv [])
    (h : SharedSubtype D Δ Γ a b) : SharedDTF D Δ Γ a b :=
  SharedSubtype.toDeepTFRec hD hw.toRec hw.toLC.toLCv hl h

/-- `Subtype.toDeepTFRec` for a well-formed source. -/
theorem Subtype.toDeepTF {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {a b : Value} (hw : a.WellFormed D Δ) (hl : b.LCv [])
    (h : Subtype D Δ Γ Α a b) : SubtypeDTF D Δ Γ Α a b :=
  Subtype.toDeepTFRec hD hw.toRec hw.toLC.toLCv hl h

end BorrowCheck.BC

end
