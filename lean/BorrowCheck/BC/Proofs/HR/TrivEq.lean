/-
  BorrowCheck.BC.Proofs.HR.TrivEq — an ending of a type without lifetimes of
  the ending context is a subtyping equivalent of it
  (`Value.EndLifetimes.subtype_of_noLifetime`, used by the pointer-call
  simulation, B18), through layout equivalence
  (`Value.LayoutEquivalent.of_endLifetimes_noLifetime`).
-/
module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.DeepTF.Defs

@[expose] public section

namespace BorrowCheck.BC

/-! ### Endings of types without dead lifetimes -/

/-- A lifetime both valid and dead is `∅`. -/
private theorem LftLiveOpt.eq_none_of_dead {Γ : LftCtx} {α : Option Lifetime}
    (h : LftLiveOpt Γ α) (hd : LftDead Γ α) : α = none := by
  have h₁ := LftCtx.endLft_eq_self h
  simp only [LftCtx.endLft, hd, if_true] at h₁
  exact h₁.symm

/-- **An ending of a closed type without lifetimes of the ending context is
    layout-equivalent to it**: ending such a type only changes layout annotations. -/
theorem Value.LayoutEquivalent.of_endLifetimes_noLifetime {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {τ τ' : Value} (hend : τ.EndLifetimes D Ξ τ') :
    τ.noLifetimeFor Ξ → τ.Closed → τ.WellFormedL D Δ → LayoutEquivalent D τ τ' := by
  induction hend with
  | lit h h' => intro _ _ _; subst h h'; exact .refl rfl
  | var h h' => intro _ _ _; subst h h'; exact .refl rfl
  | symbolic h h' => intro _ _ _; subst h h'; exact .refl rfl
  | bot h h' hcb => intro _ _ _; subst h h'; exact .bot rfl rfl hcb
  | tuple h h' hlen _ ih =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      cases hno with
      | tuple he hs =>
          injection he with he
          subst he
          exact .tuple rfl rfl hlen (fun i hi =>
            ih i hi (hs i hi) (hc _ (List.getElem_mem hi))
              (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi)))
      | _ => cases ‹_ = _›
  | @adt Γ _ _ T αs αs' τs τs' h h' hlenα hα hlen _ ih =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      have hwa := Value.WellFormedL.adt_iff.mp hw
      obtain ⟨T_d, hd, -⟩ := hwa.1
      cases hno with
      | adt he hl hs =>
          injection he with hT hαs hτs
          have hαs' := List.map_injective_iff.mpr (fun _ _ h => LftVar.ofOpt_inj.mp h) hαs
          subst hT hαs' hτs
          have hαe : αs' = αs := by
            refine List.ext_getElem hlenα.symm fun i hi' hi => ?_
            rw [hα i hi, LftCtx.endLft_eq_self (hl i hi)]
          subst hαe
          exact .adt rfl rfl hd hlen (fun i hi =>
            ih i hi (hs i hi) (hc.2 _ (List.getElem_mem hi)) (hwa.2 _ (List.getElem_mem hi)))
      | _ => cases ‹_ = _›
  | cons h h' hlenτ hcompat hlen _ ih =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      cases hno with
      | cons he hs =>
          injection he with hT hn hτs hυs
          subst hT hn hτs hυs
          exact .cons rfl rfl hlenτ hcompat hlen (fun i hi =>
            ih i hi (hs i hi) (hc.2 _ (List.getElem_mem hi))
              ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hi)))
      | _ => cases ‹_ = _›
  | mutBorrowDead h h' hd _ _ ihp ihc =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | mutBorrow he hl hnp hnc =>
          injection he with hα hp hc'
          rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
          subst hα hp hc'
          obtain rfl := hl.eq_none_of_dead hd
          exact .mutBorrow rfl rfl (ihp hnp hc.2.1 (Value.WellFormedL.mutBorrow_iff.mp hw).2.1)
            (ihc hnc hc.2.2 (Value.WellFormedL.mutBorrow_iff.mp hw).2.2)
      | _ => cases ‹_ = _›
  | mutBorrowLive h h' _ _ _ ihp ihc =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | mutBorrow he hl hnp hnc =>
          injection he with hα hp hc'
          subst hp hc'
          exact .mutBorrow rfl rfl (ihp hnp hc.2.1 (Value.WellFormedL.mutBorrow_iff.mp hw).2.1)
            (ihc hnc hc.2.2 (Value.WellFormedL.mutBorrow_iff.mp hw).2.2)
      | _ => cases ‹_ = _›
  | shrBorrowDead h h' hd _ ih =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | shrBorrow he hl hn =>
          injection he with hα hp
          rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
          subst hα hp
          obtain rfl := hl.eq_none_of_dead hd
          exact .shrBorrow rfl rfl (ih hn hc.2 (Value.WellFormedL.shrBorrow_iff.mp hw))
      | _ => cases ‹_ = _›
  | shrBorrowLive h h' _ _ ih =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | shrBorrow he hl hn =>
          injection he with hα hp
          subst hp
          exact .shrBorrow rfl rfl (ih hn hc.2 (Value.WellFormedL.shrBorrow_iff.mp hw))
      | _ => cases ‹_ = _›
  | mutLoanDead h h' hd _ ih =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | mutLoan he hl hn =>
          injection he with hα hp
          rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
          subst hα hp
          obtain rfl := hl.eq_none_of_dead hd
          exact .mutLoan rfl rfl (ih hn hc.2 (Value.WellFormedL.mutLoan_iff.mp hw))
      | _ => cases ‹_ = _›
  | mutLoanLive h h' _ _ ih =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | mutLoan he hl hn =>
          injection he with hα hp
          subst hp
          exact .mutLoan rfl rfl (ih hn hc.2 (Value.WellFormedL.mutLoan_iff.mp hw))
      | _ => cases ‹_ = _›
  | shrLoanDead h h' hd _ ih =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | shrLoan he hl hn =>
          injection he with hα hp
          rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
          subst hα hp
          obtain rfl := hl.eq_none_of_dead hd
          exact .shrLoan rfl rfl (ih hn hc.2 (Value.WellFormedL.shrLoan_iff.mp hw))
      | _ => cases ‹_ = _›
  | shrLoanLive h h' _ _ ih =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | shrLoan he hl hn =>
          injection he with hα hp
          subst hp
          exact .shrLoan rfl rfl (ih hn hc.2 (Value.WellFormedL.shrLoan_iff.mp hw))
      | _ => cases ‹_ = _›
  | resBorrow h h' hα hβ _ _ ihp ihf =>
      intro hno hc hw
      subst h h' hα hβ
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | resBorrow he hlα hlβ hnp hnf =>
          injection he with hα hp hβ hf
          rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα hβ
          subst hα hp hβ hf
          rw [LftCtx.endLft_eq_self hlα, LftCtx.endLft_eq_self hlβ]
          exact .resBorrow rfl rfl (ihp hnp hc.2.1 (Value.WellFormedL.resBorrow_iff.mp hw).2.1)
            (ihf hnf hc.2.2.2 (Value.WellFormedL.resBorrow_iff.mp hw).2.2)
      | _ => cases ‹_ = _›
  | resLoan h h' hα hβ _ _ _ ihp ihc ihf =>
      intro hno hc hw
      subst h h' hα hβ
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | resLoan he hlα hlβ hnp hnc hnf =>
          injection he with hα hp hc' hβ hf
          rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα hβ
          subst hα hp hc' hβ hf
          rw [LftCtx.endLft_eq_self hlα, LftCtx.endLft_eq_self hlβ]
          exact .resLoan rfl rfl (ihp hnp hc.2.1 (Value.WellFormedL.resLoan_iff.mp hw).2.2.1)
            (ihc hnc hc.2.2.1 (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.1)
            (ihf hnf hc.2.2.2.2 (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2)
      | _ => cases ‹_ = _›
  | box h h' _ ih =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | box he hn =>
          injection he with he
          subst he
          exact .box rfl rfl (ih hn hc (Value.WellFormedL.box_iff.mp hw))
      | _ => cases ‹_ = _›
  | @fnPtr Γ _ _ _ τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs h h' hfr hΓ' hlen hlen' hends hcl hend₀
      hcl₀ hC hC' ihs ih =>
      intro hno hc hw
      subst h h' hΓ' hcl₀ hC'
      have hnot : ∀ β ∈ βs, β ∉ (Value.fnPtr n C τs τ₀).allLifetimes := by
        intro β hβ hX
        have h₀ := hfr.2.2
        rw [Finset.eq_empty_iff_forall_notMem] at h₀
        exact h₀ β (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, Finset.mem_union_right _ hX⟩)
      have hτs' : τs' = τs''.map (Value.closeBody βs) :=
        List.ext_getElem (by simp; omega) fun k hk _ => by
          simp only [List.getElem_map]
          exact hcl k (by omega)
      obtain ⟨hCv, hτsn, hτn⟩ := hno.fnPtr_forall hfr
      obtain ⟨hτsc, hτc⟩ := Value.fnPtr_openBody_closed hc (βs := βs) hfr.1
      obtain ⟨-, hτsw, hτw⟩ := (Value.WellFormedL.fnPtr_iff_at hD βs hfr.1 hc).mp hw
      have hfr₂ : ∀ a ∈ βs, a ∉ (Value.fnPtr n C τs τ₀).allLifetimes ∪
          (Value.fnPtr n (LftOptConstraint.closeBody βs
            (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C)))
            τs' (τ''₀.closeBody βs)).allLifetimes := by
        intro a ha hu
        rcases Finset.mem_union.mp hu with hu | hu
        · exact hnot a ha hu
        · rw [hτs'] at hu
          exact Value.not_mem_allLifetimes_fnPtr_closeBody ha n _ τs'' τ''₀ hu
      have hCl : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C := by
        intro β hβ h'
        apply hnot β hβ
        simp only [Value.allLifetimes, Finset.mem_union]
        exact Or.inl (Or.inl h')
      have hCeq : LftOptConstraint.closeBody βs
          (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C)) = C := by
        rw [endConstraints_eq_self hCv.openFree,
          LftOptConstraint.closeBody_openFree hfr.2.1 hCl hCv.closed]
      have hfr₃ := hfr₂
      rw [hCeq] at hfr₃ ⊢
      refine Value.LayoutEquivalent.fnPtr_fresh hlen' βs hfr.1 hfr.2.1 hfr₃ (fun i hi => ?_) ?_
      · have hc'' := (hends i hi).closed hD (hτsc _ (List.getElem_mem hi))
        rw [hcl i hi, Value.openBody_closeBody βs hc'']
        exact ihs i hi (hτsn _ (List.getElem_mem hi)) (hτsc _ (List.getElem_mem hi))
          (hτsw _ (List.getElem_mem hi))
      · have hc'' := hend₀.closed hD hτc
        rw [Value.openBody_closeBody βs hc'']
        exact ih hτn hτc hτw
  | ifThenElse h h' _ _ ih₀ ih₁ =>
      intro hno hc hw
      subst h h'
      simp only [Value.Closed, Value.ClosedIn] at hc
      cases hno with
      | ifThenElse he h₀ h₁ =>
          injection he with hs he₀ he₁
          subst hs he₀ he₁
          exact .ifThenElse rfl rfl (ih₀ h₀ hc.1 (Value.WellFormedL.ifThenElse_iff.mp hw).2.1)
            (ih₁ h₁ hc.2 (Value.WellFormedL.ifThenElse_iff.mp hw).2.2)
      | _ => cases ‹_ = _›

/-- **An ending of a type without lifetimes of the ending context is a subtyping
    equivalent of it** (it only changes layout annotations). -/
theorem Value.EndLifetimes.subtype_of_noLifetime {D : DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Ξ : LftCtx} {τ τ' : Value} (hend : τ.EndLifetimes D Ξ τ')
    (hno : τ.noLifetimeFor Ξ) (hw : τ.WellFormedL D Δ) (Γ : LftCtx) (Α : LftSet)
    (hc : τ.Closed := by lcv_close) :
    Subtype D Δ Γ Α τ τ' ∧ Subtype D Δ Γ Α τ' τ :=
  (Value.LayoutEquivalent.of_endLifetimes_noLifetime hD hend hno hc hw).subtypeRec hD Δ Γ Α hc
    (hend.closed hD hc) hw ((hend.wellFormedL_iff hD hc).mp hw)

end BorrowCheck.BC

end
