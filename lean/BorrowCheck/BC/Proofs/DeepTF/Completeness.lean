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

/-- Renaming the lifetimes of a deep trans-free shared derivation. -/
theorem SharedDTF.renameU {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (ρ : Equiv.Perm Lifetime) (h : SharedDTF D Δ Γ v w) :
    SharedDTF D Δ (Γ.substLifetimes ρ) (v.substLifetimes ρ) (w.substLifetimes ρ) :=
  have ⟨_, h⟩ := h.hasHeight
  (h.rename ρ).erase

/-- A shared function-pointer comparison at one opening gives the deep, cofinite
    rule: the premises are renamed to every other fresh opening. -/
theorem SharedDTF.fnPtr_of_at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hlen : τs.length = τs'.length)
    (hfr : Fresh m βs (Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪
      (Value.fnPtr m C' τs' τ').allLifetimes))
    (hcl' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (hsat : (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
      (LftVarConstraint.openFree (βs.map some) C))
    (hs : ∀ k (hk : k < τs.length), SharedDTF D Δ
      (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C'))
      (τs'[k].openBody (βs.map some)) (τs[k].openBody (βs.map some)))
    (ht : SharedDTF D Δ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C'))
      (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) :
    SharedDTF D Δ Γ (.fnPtr m C τs τ) (.fnPtr m C' τs' τ') := by
  obtain ⟨hC₀, hτs₀, hτ₀⟩ := Value.allLifetimes_fnPtr_components (n := m) (C := C)
    (τs := τs) (τ := τ)
  obtain ⟨hC₁, hτs₁, hτ₁⟩ := Value.allLifetimes_fnPtr_components (n := m) (C := C')
    (τs := τs') (τ := τ')
  have key : ∀ βs', Fresh m βs' (βs.toFinset ∪ Γ.lifetimes ∪
      (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m C' τs' τ').allLifetimes) →
      ∃ ρ : Equiv.Perm Lifetime, βs.map ρ = βs' ∧
        ∀ x ∈ Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪
          (Value.fnPtr m C' τs' τ').allLifetimes, ρ x = x := fun βs' hfr' =>
    hfr.exists_perm (hfr'.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
  have hfixΓ : ∀ {ρ : Equiv.Perm Lifetime}, (∀ x ∈ Γ.lifetimes ∪
      (Value.fnPtr m C τs τ).allLifetimes ∪ (Value.fnPtr m C' τs' τ').allLifetimes, ρ x = x) →
      Γ.substLifetimes ρ = Γ := fun hfix =>
    LftCtx.substLifetimes_eq_self _ fun x hx => hfix x (by simp [hx])
  have hfixC : ∀ {ρ : Equiv.Perm Lifetime} {C₀ : List LftVarConstraint},
      (∀ x ∈ Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪
        (Value.fnPtr m C' τs' τ').allLifetimes, ρ x = x) →
      (∀ x ∈ LftVarConstraint.lifetimes C₀, x ∈ (Value.fnPtr m C τs τ).allLifetimes ∨
        x ∈ (Value.fnPtr m C' τs' τ').allLifetimes) →
      LftVarConstraint.substLifetimes ρ C₀ = C₀ := fun hfix hC =>
    LftVarConstraint.substLifetimes_eq_self fun x hx => hfix x (by
      rcases hC x hx with h | h
      · simp [h]
      · simp [h])
  have hfixV : ∀ {ρ : Equiv.Perm Lifetime} {x : Value},
      (∀ x ∈ Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪
        (Value.fnPtr m C' τs' τ').allLifetimes, ρ x = x) →
      (∀ y ∈ x.allLifetimes, y ∈ (Value.fnPtr m C τs τ).allLifetimes ∨
        y ∈ (Value.fnPtr m C' τs' τ').allLifetimes) →
      x.substLifetimes ρ = x := fun hfix hx =>
    Value.substLifetimes_eq_self fun y hy => hfix y (by
      rcases hx y hy with h | h
      · simp [h]
      · simp [h])
  have hctx : ∀ {ρ : Equiv.Perm Lifetime} {βs' : List Lifetime}, βs.map ρ = βs' →
      (∀ x ∈ Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪
        (Value.fnPtr m C' τs' τ').allLifetimes, ρ x = x) →
      (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).substLifetimes ρ =
        Γ.extend βs' (LftVarConstraint.openFree (βs'.map some) C') := fun hmap hfix => by
    rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, hmap,
      hfixΓ hfix, hfixC hfix (fun x hx => Or.inr (hC₁ x hx))]
  have hopen : ∀ {ρ : Equiv.Perm Lifetime} {βs' : List Lifetime} {x : Value}, βs.map ρ = βs' →
      (∀ x ∈ Γ.lifetimes ∪ (Value.fnPtr m C τs τ).allLifetimes ∪
        (Value.fnPtr m C' τs' τ').allLifetimes, ρ x = x) →
      (∀ y ∈ x.allLifetimes, y ∈ (Value.fnPtr m C τs τ).allLifetimes ∨
        y ∈ (Value.fnPtr m C' τs' τ').allLifetimes) →
      (x.openBody (βs.map some)).substLifetimes ρ = x.openBody (βs'.map some) :=
    fun hmap hfix hx => by rw [Value.substLifetimes_openBody, hmap, hfixV hfix hx]
  refine .fnPtr rfl rfl hlen βs.toFinset (fun βs' hfr' => ?_) (fun βs' hfr' k hk => ?_)
    (fun βs' hfr' => ?_)
  · obtain ⟨ρ, hmap, hfix⟩ := key βs' hfr'
    have hclo : ∀ C₀ : List LftVarConstraint,
        (∀ x ∈ LftVarConstraint.lifetimes C₀, x ∈ (Value.fnPtr m C τs τ).allLifetimes ∨
          x ∈ (Value.fnPtr m C' τs' τ').allLifetimes) →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some) C₀) := by
      intro C₀ hC h
      rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
        LftVarConstraint.substLifetimes_openBody, hmap, hfixC hfix hC] at h
      exact h
    refine ⟨hclo C' (fun x hx => Or.inr (hC₁ x hx)) hcl',
      hclo C (fun x hx => Or.inl (hC₀ x hx)) hcl, ?_⟩
    intro c hc
    have hc' : c ∈ LftOptConstraint.substLifetimes ρ
        (LftVarConstraint.openFree (βs.map some) C) := by
      rw [LftVarConstraint.substLifetimes_openFree, hmap,
        hfixC hfix (fun x hx => Or.inl (hC₀ x hx))]
      exact hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc'
    rw [← hctx hmap hfix]
    exact LftLe.substLifetimes ρ (hsat c₀ hc₀)
  · obtain ⟨ρ, hmap, hfix⟩ := key βs' hfr'
    have h := (hs k hk).renameU ρ
    rw [hctx hmap hfix, hopen hmap hfix (fun y hy => Or.inr (hτs₁ _ (List.getElem_mem _) y hy)),
      hopen hmap hfix (fun y hy => Or.inl (hτs₀ _ (List.getElem_mem hk) y hy))] at h
    exact h
  · obtain ⟨ρ, hmap, hfix⟩ := key βs' hfr'
    have h := ht.renameU ρ
    rw [hctx hmap hfix, hopen hmap hfix (fun y hy => Or.inl (hτ₀ y hy)),
      hopen hmap hfix (fun y hy => Or.inr (hτ₁ y hy))] at h
    exact h

set_option maxHeartbeats 1000000 in
/-- **Completeness of the deep trans-free shared form**, between sanitized forms. -/
private theorem SharedSubtype.toSharedDTFSanitized {D : DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (hw₀ : v₀.WellFormedL D Δ) (hw₁ : v₁.WellFormedL D Δ)
    (hc₀ : v₀.Closed) (hc₁ : v₁.Closed) :
    SharedDTF D Δ Γ (v₀.sanitize []) (v₁.sanitize []) := by
  refine (subtypeBlock_closedRec (Δ := Δ) hD
      (fun Γ v w => SharedDTF D Δ Γ v w)
      (fun Γ p v w => SharedVDTF D Δ Γ p v w)
      (fun _ _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ => True)
      (fun hu _ _ hlu _ hlw h₀ h₁ => SharedDTF.trans hD hu hlu hlw h₀ h₁)
      (fun _ _ _ _ _ _ _ _ => trivial)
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
      ?fSymbolic ?fIfThenElse).1 h hw₀ hw₁ hc₀ hc₁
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
      intros; intros; rename_i he₀ _ _ _ _
      exact .refl he₀
  case sLiteralValue => intros; intros; exact .literalValue (by assumption) (by assumption)
  case sSymbolicElim => intros; intros; exact .symbolicElim (by assumption) (by assumption)
  case sSymbolicSubtype =>
      intros; intros; rename_i he₀ he₁ _ ih _ _ _ _
      exact .symbolicSubtype he₀ he₁ (ih (by simp) (by simp) (by simp [Value.ClosedIn])
        (by simp [Value.ClosedIn]))
  case sIfThenElse =>
      intros; intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc'
      subst he₀; subst he₁
      rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 (by lcv_close) (by lcv_close))
        (ih₁ hw.2.2 hw'.2.2 (by lcv_close) (by lcv_close))
  case sMutBorrow =>
      intros; intros; rename_i he₀ he₁ hle _ _ ihp ihc hw hw' hc hc'
      subst he₀; subst he₁
      obtain ⟨_, hwp, hwc⟩ := Value.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨_, hwp', hwc'⟩ := Value.WellFormedL.mutBorrow_iff.mp hw'
      exact .mutBorrow rfl rfl hle (ihp hwp' hwp (by lcv_close) (by lcv_close))
        (ihc hwc hwc' (by lcv_close) (by lcv_close))
  case sShrBorrow =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrBorrow rfl rfl hle (ih (Value.WellFormedL.shrBorrow_iff.mp hw)
        (Value.WellFormedL.shrBorrow_iff.mp hw') (by lcv_close) (by lcv_close))
  case sMutLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoan rfl rfl hle (ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (Value.WellFormedL.mutLoan_iff.mp hw') (by lcv_close) (by lcv_close))
  case sShrLoan =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoan rfl rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw)
        (Value.WellFormedL.shrLoan_iff.mp hw') (by lcv_close) (by lcv_close))
  case sResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf hw hw' hc hc'
      subst he₀; subst he₁
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      have hr' := Value.WellFormedL.resBorrow_iff.mp hw'
      exact .resBorrow rfl rfl hα hβ (ihp hr.2.1 hr'.2.1 (by lcv_close) (by lcv_close))
        (ihf hr'.2.2 hr.2.2 (by lcv_close) (by lcv_close))
  case sResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf hw hw' hc hc'
      subst he₀; subst he₁
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hr' := Value.WellFormedL.resLoan_iff.mp hw'
      exact .resLoan rfl rfl hα hβ hp
        (ihc hr.2.2.2.1 hr'.2.2.2.1 (by lcv_close) (by lcv_close))
        (ihf hr.2.2.2.2 hr'.2.2.2.2 (by lcv_close) (by lcv_close))
  case sResBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd _ _ _ _
      subst he₁
      exact .resBorrowLeft he₀ hd (.refl rfl)
  case sResBorrowRight =>
      intros; intros; rename_i he₀ he₁ _ _ _ _
      exact .resBorrowRightF he₁ (.refl he₀)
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
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw)
        (Value.WellFormedL.box_iff.mp hw') (by lcv_close) (by lcv_close))
  case sTuple =>
      intros; intros; rename_i he₀ he₁ hlen _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .tuple rfl rfl hlen fun i hi => ih i hi
        (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi))
        (Value.WellFormedL.tuple_iff.mp hw' _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
  case sBot =>
      intros; intros; rename_i he₀ he₁ hcompat _ _ _ _
      exact .bot he₀ he₁ hcompat
  case sMutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoanDeadLeft rfl rfl hdead (ih (Value.WellFormedL.mutLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close))
  case sShrLoanLeft =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoanLeft rfl rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close))
  case sMutLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (ih hw (Value.WellFormedL.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close))
  case sShrLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc'
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (ih hw (Value.WellFormedL.shrLoan_iff.mp hw')
        (by lcv_close) (by lcv_close))
  case sAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hα hlenτ _ ihτ hw hw' hc hc'
      subst he₀; subst he₁
      have hwτs := (Value.WellFormedL.adt_iff.mp hw).2
      have hwτs' := (Value.WellFormedL.adt_iff.mp hw').2
      simp only [Value.ClosedIn, Values.LC_iff] at hc hc'
      exact .adt rfl rfl hd hlenα hα hlenτ fun j hj => ihτ j hj
        (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hj)) (hc'.2 _ (List.getElem_mem (by omega)))
  case sCons =>
      intros; intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁
      exact .cons rfl rfl hlenτ hcompat hlenυ fun k hk => ihυ k hk
        ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        ((Value.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
  case sConsAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁; subst hτf
      have hwadt := hw'.toWF hc'
      simp only [Value.ClosedIn, Values.LC_iff] at hc'
      exact .consAdt rfl rfl hd hlenα hlenτ hcompat hn rfl hlenυ fun k hk => ihυ k hk
        ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        (TypeDecl.fieldTypes_wellFormedL hD hd hw' k (by omega))
        (by lcv_close)
        (TypeDecl.fieldTypes_wellFormed hD hd hwadt k (by omega)).closed
  case sAdtStruct =>
      intros; intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ hw hw' hc hc'
      subst he₀; subst he₁; subst hτf
      have hwadt := hw.toWF hc
      simp only [Value.ClosedIn, Values.LC_iff] at hc
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hcompat rfl hlenυ fun k hk => ihυ k hk
        (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
        ((Value.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (TypeDecl.fieldTypes_wellFormed hD hd hwadt k hk).closed
        (by lcv_close)
  case sFnPtr =>
      intros; intros
      rename_i he₀ he₁ hlen hfr hcl' hΓ' hcl hsat _ _ ihs iht hw hw' hc hc'
      subst he₀; subst he₁; subst hΓ'
      obtain ⟨hcs, hct⟩ := Value.fnPtr_openBody_closed hc hfr.1
      obtain ⟨hcs', hct'⟩ := Value.fnPtr_openBody_closed hc' hfr.1
      exact SharedDTF.fnPtr_of_at hlen hfr hcl' hcl hsat
        (fun k hk => ihs k hk
          ((Value.WellFormedL.fnPtr_open hD hw' hc' _ (by simp [hfr.1])).2.1 _
            (List.getElem_mem _))
          ((Value.WellFormedL.fnPtr_open hD hw hc _ (by simp [hfr.1])).2.1 _
            (List.getElem_mem hk))
          (hcs' _ (List.getElem_mem _)) (hcs _ (List.getElem_mem hk)))
        (iht (Value.WellFormedL.fnPtr_open hD hw hc _ (by simp [hfr.1])).2.2
          (Value.WellFormedL.fnPtr_open hD hw' hc' _ (by simp [hfr.1])).2.2 hct hct')
  case sCovariant =>
      intros; intros; rename_i ih hw hw' hc hc'
      exact .covariant (ih hw hw' hc hc')
  case sContravariant =>
      intros; intros; rename_i ih hw hw' hc hc'
      exact .contravariant (ih hw' hw hc' hc)
  case sInvariant =>
      intros; intros; rename_i ih ih' hw hw' hc hc'
      exact .invariant (ih hw hw' hc hc') (ih' hw' hw hc' hc)

/-- **Completeness of the deep trans-free shared form**: core shared subtyping
    between closed, recursively well-formed values is deep trans-free. -/
theorem SharedSubtype.toSharedDTF {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁)
    (hw₀ : v₀.WellFormedL D Δ) (hc₀ : v₀.Closed) (hc₁ : v₁.Closed) :
    SharedDTF D Δ Γ v₀ v₁ := by
  have hw₁ := (h.wellFormedL_iff hD hc₀).mp hw₀
  have hmid := SharedSubtype.toSharedDTFSanitized hD h hw₀ hw₁ hc₀ hc₁
  rwa [Value.sanitize_of_LC v₀ [] hc₀, Value.sanitize_of_LC v₁ [] hc₁] at hmid

end BorrowCheck.BC

end
