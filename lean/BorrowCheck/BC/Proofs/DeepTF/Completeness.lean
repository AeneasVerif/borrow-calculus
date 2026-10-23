/-
  BorrowCheck.BC.Proofs.DeepTF.Completeness — completeness of the deep
  trans-free shared form: every core shared-subtyping derivation between closed,
  recursively well-formed values is a deep trans-free one (`SharedDTF`), with deep
  (cofinite) function-pointer premises. `SharedSubtype-Trans` is the cut
  elimination `SharedDTF.trans` (`DeepTF/Cut.lean`); the single opening of a core
  `SharedSubtype-FnPtr` premise is renamed to every fresh opening
  (`SharedDTF.renameU`).
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Cut

@[expose] public section

namespace BorrowCheck.BC

set_option maxHeartbeats 1000000 in
/-- **Completeness of the deep trans-free shared form**, between sanitized forms. -/
private theorem SharedSubtype.toSharedDTFSanitized {D : DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (hw₀ : v₀.WellFormedL D Δ) (hw₁ : v₁.WellFormedL D Δ)
    (hc₀ : v₀.Closed) (hc₁ : v₁.Closed) :
    (v₀.sanitize []).WellFormed D Δ → SharedDTF D Δ Γ (v₀.sanitize []) (v₁.sanitize []) := by
  refine (subtypeBlock_closedRec (Δ := Δ) hD
      (fun Γ v w => v.WellFormed D Δ → SharedDTF D Δ Γ v w)
      (fun Γ p v w => v.WellFormed D Δ → w.WellFormed D Δ → SharedVDTF D Δ Γ p v w)
      (fun _ _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ => True)
      (fun hu _ _ hlu _ hlw h₀ h₁ hW =>
        SharedDTF.trans hD hu hlu hlw (h₀ hW) (h₁ ((h₀ hW).toShared.wf_fwd hD hW)))
      (fun _ _ _ _ _ _ _ _ => trivial)
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoanDeadRight ?sBox ?sTuple ?sMutLoanDeadLeft
      ?sMutLoanSame ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sSharedShrLoanLeft ?sSharedBot ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan
      ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic
      ?fIfThenElse).1 h hw₀ hw₁ hc₀ hc₁
  case refl | literalValue | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
    | resBorrowActivate | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight
    | shrLoanSubsumed | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight
    | mutLoanSame | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant =>
      intros; intros; trivial
  case fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan
    | fResBorrow | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic
    | fIfThenElse =>
      intros; intros; trivial
  case sRefl =>
      intros; intros; rename_i he₀ _ _ _ _ _
      exact .refl he₀
  case sLiteralValue => intros; intros; exact .literalValue (by assumption) (by assumption)
  case sSymbolicElim => intros; intros; exact .symbolicElim (by assumption) (by assumption)
  case sSymbolicSubtype =>
      intros; intros; rename_i he₀ he₁ _ ih _ _ _ _ _
      exact .symbolicSubtype he₀ he₁ (ih (by simp) (by simp) (by simp [Value.ClosedIn])
        (by simp [Value.ClosedIn]) (by simp))
  case sIfThenElse =>
      intros; intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc' hW
      subst he₀; subst he₁
      rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
      rw [Value.WellFormed.ifThenElse_iff] at hW
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 (by lcv_close) (by lcv_close) hW.2.1)
        (ih₁ hw.2.2 hw'.2.2 (by lcv_close) (by lcv_close) hW.2.2)
  case sMutBorrow =>
      intros; intros; rename_i he₀ he₁ hle _ hwN _ ihp ihc hw hw' hc hc' hW
      subst he₀; subst he₁
      obtain ⟨_, hwp, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨_, hwp', hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hw'
      have hW' := Value.WellFormed.mutBorrow_iff.mp hW
      exact .mutBorrow rfl rfl hle (ihp hwp' hwp (by lcv_close) (by lcv_close) hwN)
        (ihc hwc hwc' (by lcv_close) (by lcv_close) hW'.2.2.1) hwN
  case sShrBorrow =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .shrBorrow rfl rfl hle (ih (Value.WellFormedL.shrBorrow_iff.mp hw)
        (Value.WellFormedL.shrBorrow_iff.mp hw') (by lcv_close) (by lcv_close)
        (Value.WellFormed.shrBorrow_iff.mp hW).1)
  case sMutLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .mutLoan rfl rfl hle (ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (Value.WellFormedL.mutLoan_iff.mp hw') (by lcv_close) (by lcv_close)
        (Value.WellFormed.mutLoan_iff.mp hW).1)
  case sShrLoan =>
      intros; intros; rename_i he₀ he₁ _ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .shrLoan rfl rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw)
        (Value.WellFormedL.shrLoan_iff.mp hw') (by lcv_close) (by lcv_close)
        (Value.WellFormed.shrLoan_iff.mp hW).1)
  case sResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ _ _ hwN ihp ihf hw hw' hc hc' hW
      subst he₀; subst he₁
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      have hr' := Value.WellFormedL.resBorrow_iff.mp hw'
      exact .resBorrow rfl rfl hα hβ (ihp hr.2.1 hr'.2.1 (by lcv_close) (by lcv_close)
        (Value.WellFormed.resBorrow_iff.mp hW).2.1)
        (ihf hr'.2.2 hr.2.2 (by lcv_close) (by lcv_close) hwN) hwN
  case sSharedResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hwN _ _ ihc ihf hw hw' hc hc' hW
      subst he₀; subst he₁
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hr' := Value.WellFormedL.resLoan_iff.mp hw'
      have hW' := Value.WellFormed.resLoan_iff.mp hW
      exact .resLoan rfl rfl hα hβ hp
        (ihc hr.2.2.2.1 hr'.2.2.2.1 (by lcv_close) (by lcv_close) hW'.2.2.2.1)
        (ihf hr.2.2.2.2 hr'.2.2.2.2 (by lcv_close) (by lcv_close) hW'.2.2.2.2.1) hwN
  case sResBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd _ _ _ _ _
      subst he₁
      exact .resBorrowLeft he₀ hd (.refl rfl)
  case sResBorrowRight =>
      intros; intros; rename_i he₀ he₁ _ _ _ _ _
      exact .resBorrowRightF he₁ (.refl he₀)
  case sSharedResLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf _ _ _ _ _
      subst he₁
      exact .resLoanLeft he₀ hpc hcf (.refl rfl) (.inl hd)
  case sResLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hwp hwc _ _ _ _ _
      subst he₀
      exact .resLoanRightF he₁ hd hpc hcf (.refl rfl) hwp hwc
  case sBox =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw)
        (Value.WellFormedL.box_iff.mp hw') (by lcv_close) (by lcv_close)
        (Value.WellFormed.box_iff.mp hW))
  case sTuple =>
      intros; intros; rename_i he₀ he₁ hlen _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .tuple rfl rfl hlen fun i hi => ih i hi
        (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi))
        (Value.WellFormedL.tuple_iff.mp hw' _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close) (Value.WellFormed.tuple_iff.mp hW _ (List.getElem_mem hi))
  case sSharedBot =>
      intros; intros; rename_i he₀ he₁ hcompat hwN _ _ _ _ _
      exact .bot he₀ he₁ hcompat hwN
  case sMutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .mutLoanDeadLeft rfl rfl hdead (ih (Value.WellFormedL.mutLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close) (Value.WellFormed.mutLoan_iff.mp hW).1)
  case sSharedShrLoanLeft =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .shrLoanLeft rfl rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close) (Value.WellFormed.shrLoan_iff.mp hW).1)
  case sSharedMutLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (ih hw (Value.WellFormedL.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close) hW)
  case sMutLoanSame =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl ((ih hw (Value.WellFormedL.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close) hW).mono (Ctx.Le.kill_self _ _))
  case sShrLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (ih hw (Value.WellFormedL.shrLoan_iff.mp hw')
        (by lcv_close) (by lcv_close) hW)
  case sAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hα hlenτ _ hwN' hcall ihτ hw hw' hc hc' hW
      subst he₀; subst he₁
      have hWτs := (Value.WellFormed.adt_iff.mp hW).2.1
      have hwτs := (Value.WellFormedL.adt_iff.mp hw).2
      have hwτs' := (Value.WellFormedL.adt_iff.mp hw').2
      simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
      exact .adt rfl rfl hd hlenα hα hlenτ (fun j hj => ihτ j hj
        (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hj)) (hc'.2 _ (List.getElem_mem (by omega)))
        (hWτs _ (List.getElem_mem hj)) (hwN' j (by omega))) hcall hwN'
        (fun j hj => hWτs _ (List.getElem_mem hj))
  case sCons =>
      intros; intros; rename_i he₀ he₁ hlenτ hcompat hwN' hlenυ _ ihυ hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .cons rfl rfl hlenτ hcompat hlenυ (fun k hk => ihυ k hk
        ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        ((Value.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
        ((Value.WellFormed.cons_iff.mp hW).2.2 _ (List.getElem_mem hk))) hwN'
  case sConsAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlenτ hcompat hcs hwf hn hτf hlenυ _ ihυ hw hw' hc hc' hW
      subst he₀; subst he₁; subst hτf
      have hwadt := hw'.toLayout hc'
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact .consAdt rfl rfl hd hlenα hlenτ hcompat hcs hwf hn rfl hlenυ fun k hk => ihυ k hk
        ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        (TypeDecl.fieldTypes_wellFormedL hD hd hw' k (by omega))
        (by lcv_close)
        ((TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k (by omega)).closed _)
        ((Value.WellFormed.cons_iff.mp hW).2.2 _ (List.getElem_mem hk))
  case sAdtStruct =>
      intros; intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hcN hwN hwN' hτf hlenυ _ ihυ hw hw' hc hc' hW
      subst he₀; subst he₁; subst hτf
      have hwadt := hw.toLayout hc
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hcompat rfl hlenυ (fun k hk => ihυ k hk
        (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
        ((Value.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        ((TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k hk).closed _)
        (by lcv_close) (TypeDecl.fieldTypes_wellFormed hD hd hW k hk)) hcN hwN hwN'
  case sFnPtr =>
      intros; intros
      rename_i Γ _ _ _ _ _ _ γ δ _ _ _ _ _ _ _ _ _ ιs hcs hcs' hwN hγ hΓ_fb hv₀ hv₁ hlen hfr hcl'
        hΓ' hδ hΓ₃ hιlen hιlive hcl hsat _ _ ihs iht hw hw' hc hc' hW
      subst hΓ_fb hΓ' hΓ₃
      obtain ⟨C₀, τs₀, τ₀, rfl, rfl, rfl, rfl⟩ := Value.mapOptLifetimes_eq_fnPtr hv₀
      obtain ⟨C₁, τs₁, τ₁, rfl, rfl, rfl, rfl⟩ := Value.mapOptLifetimes_eq_fnPtr hv₁
      obtain ⟨h₀s, h₀r⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hc hw hιlen
      obtain ⟨h₁s, h₁r⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hc' hw' hfr.1
      obtain ⟨-, H₀r⟩ := Value.fnPtr_mapOpt_open_WF hD (Γ.substDead γ) hW hιlen
      obtain ⟨H₁s, -⟩ := Value.fnPtr_mapOpt_open_WF hD (Γ.substDead γ) hwN hfr.1
      simp only [List.getElem_map] at ihs
      exact SharedDTF.fnPtr_of_at hcs hcs' hwN (by simpa using hlen) hγ hfr hδ
        ⟨hcl', hιlen, hιlive, hcl, hsat⟩
        (fun k hk => ihs k (by simpa using hk) (h₁s _ (List.getElem_mem _)).2
          (h₀s _ (List.getElem_mem hk)).2 (h₁s _ (List.getElem_mem _)).1
          (h₀s _ (List.getElem_mem hk)).1 (H₁s _ (List.getElem_mem _)))
        (iht h₀r.2 h₁r.2 h₀r.1 h₁r.1 H₀r)
  case sCovariant =>
      intros; intros; rename_i ih hw hw' hc hc' hW hW'
      exact .covariant (ih hw hw' hc hc' hW)
  case sContravariant =>
      intros; intros; rename_i ih hw hw' hc hc' hW hW'
      exact .contravariant (ih hw' hw hc' hc hW')
  case sInvariant =>
      intros; intros; rename_i ih ih' hw hw' hc hc' hW hW'
      exact .invariant (ih hw hw' hc hc' hW) (ih' hw' hw hc' hc hW')

/-- **Completeness of the deep trans-free shared form**: core shared subtyping
    between closed, recursively well-formed values is deep trans-free. -/
theorem SharedSubtype.toSharedDTF {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁)
    (hw₀ : v₀.WellFormed D Δ) (hc₁ : v₁.Closed) :
    SharedDTF D Δ Γ v₀ v₁ := by
  have hc₀ : v₀.Closed := hw₀.closed _
  have hw₁ := (h.wellFormedL_iff hD hc₀).mp hw₀.toL
  have hmid := SharedSubtype.toSharedDTFSanitized hD h hw₀.toL hw₁ hc₀ hc₁
  rw [Value.sanitize_of_LC v₀ [] hc₀, Value.sanitize_of_LC v₁ [] hc₁] at hmid
  exact hmid hw₀

end BorrowCheck.BC

end
