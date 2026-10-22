/-
  BorrowCheck.BC.Proofs.StrongEnd.EndLayout — an ending is layout-equivalent to the
  canonical ending `τ.mapOptLifetimes Ξ.endLft`, and the function-pointer rules of
  (shared) subtyping are derivable between pointers whose dead-replaced forms are
  layout-equivalent. Proof-only support for the end-transport of `SharedSubtype-FnPtr`
  and `Subtype-FnPtr` (`StrongEnd.Transport`).
-/
module

public import BorrowCheck.BC.Proofs.SubtypingCollapse
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.EndCongr
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.Tactics.LCv

@[expose] public section

namespace BorrowCheck.BC

theorem LftCtx.endLft_addLives_of_not_mem (Ξ : LftCtx) {βs : List Lifetime} {x : Lifetime}
    (hx : x ∉ βs) : (Ξ.addLives βs).endLft (some x) = Ξ.endLft (some x) := by
  refine LftCtx.AgreeOn.endLft (S := {x}) (fun y hy => ?_) (fun y hy => by cases hy; simp)
  rw [Finset.mem_singleton] at hy
  subst hy
  rw [LftCtx.addLives_live]
  simp [hx]

theorem LftCtx.endLft_addLives_of_mem (Ξ : LftCtx) {βs : List Lifetime} {x : Lifetime}
    (hx : x ∈ βs) : (Ξ.addLives βs).endLft (some x) = some x := by
  refine LftCtx.endLft_eq_self ?_
  show x ∈ (Ξ.addLives βs).live
  rw [LftCtx.addLives_live]
  simp [hx]

/-- Opening commutes with the canonical ending, which keeps the opened lifetimes once
    they are made live. -/
theorem Value.mapOpt_endLft_openBody (Γ : LftCtx) {βs : List Lifetime} (τ : Value)
    (hτ : ∀ a ∈ βs, a ∉ τ.allLifetimes) :
    (τ.mapOptLifetimes Γ.endLft).openBody (βs.map some) =
      (τ.openBody (βs.map some)).mapOptLifetimes (Γ.addLives βs).endLft := by
  have hβ : (βs.map some).map (Γ.addLives βs).endLft = βs.map some := by
    rw [List.map_map]
    exact List.map_congr_left (fun a ha => Γ.endLft_addLives_of_mem ha)
  rw [Value.openBody, Value.openBody, Value.mapOptLifetimes_openLft, hβ,
    Value.mapOptLifetimes_congr (by simp) τ
      (fun x hx => Γ.endLft_addLives_of_not_mem (fun h => hτ x h hx))]

/-- Ending opened constraints is the opening of the canonically ended constraints. -/
theorem endConstraints_openFree_endLft (Γ : LftCtx) {βs : List Lifetime}
    (C : List LftVarConstraint) (hC : ∀ a ∈ βs, a ∉ LftVarConstraint.lifetimes C) :
    endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C) =
      LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree Γ.endLft C) := by
  have hβ : (βs.map some).map (Γ.addLives βs).endLft = βs.map some := by
    rw [List.map_map]
    exact List.map_congr_left (fun a ha => Γ.endLft_addLives_of_mem ha)
  rw [LftVarConstraint.mapFree_congr (f := Γ.endLft) (g := (Γ.addLives βs).endLft) (by simp) C
      (fun x hx => (Γ.endLft_addLives_of_not_mem (fun h => hC x h hx)).symm),
    LftMorph.openFree_mapFree (by simp) hβ C]
  rfl

theorem LftVar.bindFree_eq_ofOpt (a : Option Lifetime) :
    (do let x ← a; pure (LftVar.free x) : Option LftVar) = LftVar.ofOpt a := by
  rcases a with _ | a
  · rfl
  · rfl

/-- **An ending is layout-equivalent to the canonical ending**, which ends every
    lifetime of the (well-formed, locally closed) source, including in the layout
    annotations. -/
theorem Value.EndLifetimes.layoutEquivalent_mapOpt {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {τ τ' : Value} (h : τ.EndLifetimes D Δ Ξ τ') :
    τ.WellFormedL D Δ → τ.ClosedIn [] →
      Value.LayoutEquivalent D τ' (τ.mapOptLifetimes Ξ.endLft) := by
  induction h with
  | lit he₀ he₁ =>
      subst_vars
      intro _ _
      exact .refl (by simp only [Value.mapOptLifetimes])
  | var he₀ he₁ =>
      subst_vars
      intro _ _
      exact .refl (by simp only [Value.mapOptLifetimes])
  | @tuple Γ τ τ' τs τs' he₀ he₁ hlen _ ih =>
      subst_vars
      intro hw hl
      simp only [Value.mapOptLifetimes]
      exact .tuple rfl rfl (by simp only [List.length_map]; omega) (fun i hi' =>
        have hi : i < τs.length := by omega
        by
          simp only [List.getElem_map]
          exact ih i hi (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi))
            (by lcv_close))
  | @adt Γ τ τ' T αs αs' τs τs' he₀ he₁ hlenα hαs hlen _ ih =>
      subst_vars
      intro hw hl
      simp only [Value.mapOptLifetimes, List.map_map]
      obtain ⟨⟨T_d, hd, _, _⟩, hargs⟩ := Value.WellFormedL.adt_iff.mp hw
      have hαeq : List.map LftVar.ofOpt αs' =
          List.map (LftVar.mapFree Γ.endLft ∘ LftVar.ofOpt) αs :=
        List.ext_getElem (by simp only [List.length_map]; omega) (fun i hi hi' => by
          simp only [List.getElem_map, Function.comp_apply, LftVar.mapFree_ofOpt]
          rw [hαs i (by simp only [List.length_map] at hi'; exact hi')])
      rw [← hαeq]
      exact .adt rfl rfl hd (by simp only [List.length_map]; omega) (fun j hj' =>
        have hj : j < τs.length := by omega
        by
          simp only [List.getElem_map]
          exact ih j hj (hargs _ (List.getElem_mem hj)) (by lcv_close))
  | @cons Γ τ τ' T n τs τs' υs υs' he₀ he₁ hlenτ hcompat _ hlenυ _ ihυ =>
      subst_vars
      intro hw hl
      have hwc := Value.WellFormedL.cons_iff.mp hw
      simp only [Value.mapOptLifetimes]
      refine .cons rfl rfl (by simp only [List.length_map]; omega) (fun j hj => ?_)
        (by simp only [List.length_map]; omega) (fun k hk' => ?_)
      · have hj' : j < τs.length := by omega
        simp only [List.getElem_map]
        have hwj := hwc.1 _ (List.getElem_mem hj')
        have hlj : τs[j].ClosedIn [] := by lcv_close
        exact (hcompat j hj').symm.trans (Compat.ofShapeRec hwj
          ((Value.WellFormedL.mapOptLifetimes_iff hD _ _ hlj).mpr hwj) hlj
          ((Value.closedIn_mapOptLifetimes_iff _ _).mpr hlj)
          (by rw [Value.shape_mapOptLifetimes]))
      · have hk : k < υs.length := by omega
        simp only [List.getElem_map]
        exact ihυ k hk (hwc.2.2 _ (List.getElem_mem hk)) (by lcv_close)
  | mutBorrowDead he₀ he₁ hm hep _ ihp ihc =>
      subst_vars
      intro hw hl
      have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
      simp only [Value.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, if_pos hm]
      exact .mutBorrow rfl rfl (ihp hwb.2.1 (by lcv_close)) (ihc hwb.2.2 (by lcv_close))
  | mutBorrowLive he₀ he₁ hm hep _ ihp ihc =>
      subst_vars
      intro hw hl
      have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
      simp only [Value.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, if_neg hm.not_dead]
      exact .mutBorrow rfl rfl (ihp hwb.2.1 (by lcv_close)) (ihc hwb.2.2 (by lcv_close))
  | shrBorrowDead he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Value.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, if_pos hm]
      exact .shrBorrow rfl rfl (ih (Value.WellFormedL.shrBorrow_iff.mp hw) (by lcv_close))
  | shrBorrowLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Value.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, if_neg hm.not_dead]
      exact .shrBorrow rfl rfl (ih (Value.WellFormedL.shrBorrow_iff.mp hw) (by lcv_close))
  | mutLoanDead he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Value.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, if_pos hm]
      exact .mutLoan rfl rfl (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close))
  | mutLoanLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Value.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, if_neg hm.not_dead]
      exact .mutLoan rfl rfl (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close))
  | shrLoanDead he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Value.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, if_pos hm]
      exact .shrLoan rfl rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close))
  | shrLoanLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Value.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, if_neg hm.not_dead]
      exact .shrLoan rfl rfl (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close))
  | resBorrow he₀ he₁ hα hβ hp hf ihp ihf =>
      subst_vars
      intro hw hl
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      simp only [Value.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt]
      exact .resBorrow rfl rfl (ihp hr.2.1 (by lcv_close)) (ihf hr.2.2 (by lcv_close))
  | resLoan he₀ he₁ hα hβ hp hc hf ihp ihc ihf =>
      subst_vars
      intro hw hl
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      simp only [Value.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt]
      exact .resLoan rfl rfl (ihp hr.2.2.1 (by lcv_close)) (ihc hr.2.2.2.1 (by lcv_close))
        (ihf hr.2.2.2.2 (by lcv_close))
  | box he₀ he₁ _ ih =>
      subst_vars
      intro hw hl
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw) (by lcv_close))
  | @bot Γ τ τ' τ₀ τ'₀ he₀ he₁ hc _ =>
      subst_vars
      intro hw hl
      simp only [Value.mapOptLifetimes]
      have hw₀ := Value.WellFormedL.bot_iff.mp hw
      have hl₀ : τ₀.ClosedIn [] := by lcv_close
      exact .bot rfl rfl (hc.symm.trans (Compat.ofShapeRec hw₀
        ((Value.WellFormedL.mapOptLifetimes_iff hD _ _ hl₀).mpr hw₀) hl₀
        ((Value.closedIn_mapOptLifetimes_iff _ _).mpr hl₀)
        (by rw [Value.shape_mapOptLifetimes])))
  | @fnPtr Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs he₀ he₁ hfr₀ hΓ' hlen hlen' hends
      hτs' hend hτ'₀ hC hC' ihs ih₀ =>
      subst he₀ he₁ hΓ' hτ'₀ hC'
      intro hw hl
      have hwf : (Value.fnPtr n C τs τ₀).WellFormedLayout D Δ :=
        Value.WellFormedLayout.iff_closed_L.mpr ⟨hl, hw⟩
      obtain ⟨-, hwS, hwS₀⟩ := hwf.fnPtr_at hD hfr₀.1
      have hτs'eq : τs' = τs''.map (Value.closeBody βs) :=
        List.ext_getElem (by simp only [List.length_map]; omega) (fun k hk _ => by
          simp only [List.getElem_map]; exact hτs' k (by omega))
      subst hτs'eq
      have hfrS : ∀ a ∈ βs, a ∉ (Value.fnPtr n C τs τ₀).allLifetimes := fun a ha h =>
        hfr₀.not_mem ha (Finset.mem_union_right _ h)
      have hg : ∀ (o : Option Lifetime) (a : Lifetime), Γ.endLft o = some a → o = some a := by
        intro o a ho
        by_cases hd : LftDead Γ o
        · rw [LftCtx.endLft, if_pos hd] at ho
          cases ho
        · rwa [LftCtx.endLft, if_neg hd] at ho
      have hfrT : ∀ a ∈ βs,
          a ∉ ((Value.fnPtr n C τs τ₀).mapOptLifetimes Γ.endLft).allLifetimes :=
        fun a ha => Value.not_mem_allLifetimes_mapOpt (hg · a) _ (hfrS a ha)
      have hfrL : ∀ a ∈ βs, a ∉ (Value.fnPtr n (LftOptConstraint.closeBody βs
          (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C)))
          (τs''.map (Value.closeBody βs)) (τ''₀.closeBody βs)).allLifetimes :=
        fun a ha => Value.not_mem_allLifetimes_fnPtr_closeBody ha n _ _ _
      have hCβ : ∀ a ∈ βs, a ∉ LftVarConstraint.lifetimes (LftVarConstraint.mapFree Γ.endLft C) :=
        fun a ha h => hfrT a ha (by
          simp only [Value.mapOptLifetimes]
          exact Value.allLifetimes_fnPtr_components.1 a h)
      have hCeq : LftOptConstraint.closeBody βs
          (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C)) =
          LftVarConstraint.mapFree Γ.endLft C := by
        rw [endConstraints_openFree_endLft Γ C (fun a ha h => hfrS a ha
            (Value.allLifetimes_fnPtr_components.1 a h)),
          LftOptConstraint.closeBody_openFree hfr₀.2.1 hCβ
            ((LftVarConstraint.closed_openLft_mapFree _ 0 _ C).mpr hC)]
      simp only [Value.mapOptLifetimes] at hfrT ⊢
      rw [hCeq] at hfrL ⊢
      refine Value.LayoutEquivalent.fnPtr_fresh (by simp only [List.length_map]; omega) βs
        hfr₀.1 hfr₀.2.1 (fun a ha h => ?_) (fun k hk => ?_) ?_
      · simp only [Finset.mem_union] at h
        rcases h with h | h
        · exact hfrL a ha h
        · exact hfrT a ha h
      · have hk' : k < τs.length := by simp only [List.length_map] at hk; omega
        have hce : (τs''[k]'(hlen ▸ hk')).Closed :=
          (hends k hk').closed hD (hwS _ (List.getElem_mem hk')).closed
        simp only [List.getElem_map]
        rw [Value.openBody_closeBody βs hce, Value.mapOpt_endLft_openBody Γ _
          (fun a ha h => hfrS a ha (Value.allLifetimes_fnPtr_components.2.1 _
            (List.getElem_mem hk') a h))]
        exact ihs k hk' (hwS _ (List.getElem_mem hk')).toL (hwS _ (List.getElem_mem hk')).closed
      · have hce₀ : τ''₀.Closed := hend.closed hD hwS₀.closed
        rw [Value.openBody_closeBody βs hce₀, Value.mapOpt_endLft_openBody Γ _
          (fun a ha h => hfrS a ha (Value.allLifetimes_fnPtr_components.2.2 a h))]
        exact ih₀ hwS₀.toL hwS₀.closed
  | symbolic he₀ he₁ =>
      subst_vars
      intro _ _
      exact .refl (by simp only [Value.mapOptLifetimes])
  | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
      subst_vars
      intro hw hl
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      simp only [Value.mapOptLifetimes]
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by lcv_close)) (ih₁ hr.2.2 (by lcv_close))

/-- **Ending lifetimes preserves `callable`**: an ending is layout equivalent to a lifetime
    map of the source (`Value.EndLifetimes.layoutEquivalent_mapOpt`), and both preserve it. -/
theorem Value.EndLifetimes.callable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : τ.EndLifetimes D Δ Γ τ') (hD : D.WellFormed) (hw : τ.WellFormedL D Δ)
    (hl : τ.ClosedIn []) (hc : τ.Callable D Δ) : τ'.Callable D Δ :=
  (h.layoutEquivalent_mapOpt hD hw hl).callableShape.2 (hc.mapOpt _)

/-- The induction behind `Value.EndLifetimes.wellFormedCS`: End-Bottom and End-Cons
    choose well-formed annotations, and the ending of a callable type is callable. -/
private theorem Value.EndLifetimes.wellFormedCS_aux {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : τ.EndLifetimes D Δ Γ τ') (hD : D.WellFormed) :
    τ.WellFormed D Δ → τ'.WellFormedCS D Δ := by
  induction h with
  | lit hτ hτ' => subst hτ hτ'; exact fun _ => by simp
  | var hτ hτ' => subst hτ hτ'; exact fun _ => by simp
  | symbolic hτ hτ' => subst hτ hτ'; exact fun _ => by simp
  | tuple hτ hτ' hlen _ ih =>
      subst hτ hτ'
      intro hw
      refine Value.WellFormedCS.tuple_iff.mpr fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ih i (by omega) (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem _))
  | @adt _ _ _ T αs αs' τs τs' hτ hτ' _ _ hlen hends ih =>
      subst hτ hτ'
      intro hw
      have hadt := Value.WellFormed.adt_iff.mp hw
      obtain ⟨⟨T_d, hd, -, -, hcall⟩, hargs, -⟩ := hadt
      refine Value.WellFormedCS.adt_iff.mpr ⟨fun T_d' hd' j hj hc => ?_, fun x hx => ?_⟩
      · cases hd.unique hd'
        have hwj := hargs _ (List.getElem_mem (show j < τs.length by omega))
        exact (hends j (by omega)).callable hD hwj.toL hwj.closed (hcall j (by omega) hc)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        exact ih j (by omega) (hargs _ (List.getElem_mem _))
  | cons hτ hτ' hlenτ _ hwτ' hlenυ _ ih =>
      subst hτ hτ'
      intro hw
      refine Value.WellFormedCS.cons_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        exact (hwτ' j hj).toCS
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact ih k (by omega) ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem _))
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc | mutBorrowLive hτ hτ' _ _ _ ihp ihc =>
      subst hτ hτ'
      intro hw
      have h' := Value.WellFormed.mutBorrow_iff.mp hw
      exact Value.WellFormedCS.mutBorrow_iff.mpr ⟨ihp h'.2.1, ihc h'.2.2.1⟩
  | shrBorrowDead hτ hτ' _ _ ih | shrBorrowLive hτ hτ' _ _ ih =>
      subst hτ hτ'
      exact fun hw => Value.WellFormedCS.shrBorrow_iff.mpr
        (ih (Value.WellFormed.shrBorrow_iff.mp hw).1)
  | mutLoanDead hτ hτ' _ _ ih | mutLoanLive hτ hτ' _ _ ih =>
      subst hτ hτ'
      exact fun hw => Value.WellFormedCS.mutLoan_iff.mpr
        (ih (Value.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoanDead hτ hτ' _ _ ih | shrLoanLive hτ hτ' _ _ ih =>
      subst hτ hτ'
      exact fun hw => Value.WellFormedCS.shrLoan_iff.mpr
        (ih (Value.WellFormed.shrLoan_iff.mp hw).1)
  | resBorrow hτ hτ' _ _ _ _ ihp ihf =>
      subst hτ hτ'
      intro hw
      have h' := Value.WellFormed.resBorrow_iff.mp hw
      exact Value.WellFormedCS.resBorrow_iff.mpr ⟨ihp h'.2.1, ihf h'.2.2.1⟩
  | resLoan hτ hτ' _ _ _ _ _ ihp ihc ihf =>
      subst hτ hτ'
      intro hw
      have h' := Value.WellFormed.resLoan_iff.mp hw
      exact Value.WellFormedCS.resLoan_iff.mpr ⟨ihp h'.2.2.1, ihc h'.2.2.2.1, ihf h'.2.2.2.2.1⟩
  | box hτ hτ' _ ih =>
      subst hτ hτ'
      exact fun hw => Value.WellFormedCS.box_iff.mpr (ih (Value.WellFormed.box_iff.mp hw))
  | bot hτ hτ' _ hw' =>
      subst hτ hτ'
      exact fun _ => Value.WellFormedCS.bot_iff.mpr hw'.toCS
  | ifThenElse hτ hτ' _ _ ih₀ ih₁ =>
      subst hτ hτ'
      intro hw
      have h' := Value.WellFormed.ifThenElse_iff.mp hw
      exact Value.WellFormedCS.ifThenElse_iff.mpr ⟨ih₀ h'.2.1, ih₁ h'.2.2⟩
  | @fnPtr Γ₀ _ _ _ τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hτ hτ' hfr hΓ' hlen hlen' hends hcl hend hcl'
      hCc hC' ihs ih =>
      subst hτ'
      intro hw
      have hβ : βs.length = n := hfr.1
      have hcsrc := Value.WellFormedCS.fnPtr_iff.mp (hτ ▸ hw).toCS
      have hcl₀ : (Value.fnPtr n C τs τ₀).Closed := hτ ▸ hw.closed
      have hwL : (Value.fnPtr n C τs τ₀).WellFormedL D Δ := hτ ▸ hw.toL
      have hopen := (Value.WellFormedL.fnPtr_iff_at hD βs hβ hcl₀).mp hwL
      have hclo : Value.ClosedIn [] (.fnPtr n C τs τ₀) := hcl₀
      simp only [Value.ClosedIn] at hclo
      have hwk : ∀ k (hk : k < τs.length), (τs[k].openBody (βs.map some)).WellFormed D Δ :=
        fun k hk => Value.WellFormed.iff_closed_L.mpr
          ⟨(Value.closedIn_iff_openBody hβ _).mp (Values.LC_iff.mp hclo.2.1 _ (List.getElem_mem hk)),
            hopen.2.1 _ (List.getElem_mem hk), (hcsrc.2 βs hβ).1 _ (List.getElem_mem hk)⟩
      have hw₀ : (τ₀.openBody (βs.map some)).WellFormed D Δ :=
        Value.WellFormed.iff_closed_L.mpr ⟨(Value.closedIn_iff_openBody hβ _).mp hclo.2.2,
          hopen.2.2, (hcsrc.2 βs hβ).2⟩
      have hclk : ∀ k (hk : k < τs.length), τs''[k].Closed := fun k hk =>
        (hends k hk).closed hD (hwk k hk).closed
      have hcl₀' : τ''₀.Closed := hend.closed hD hw₀.closed
      have hend' : (Value.fnPtr n C τs τ₀).EndLifetimes D Δ Γ₀ (Value.fnPtr n C' τs' τ'₀) :=
        hτ ▸ Value.EndLifetimes.fnPtr hτ rfl hfr hΓ' hlen hlen' hends hcl hend hcl' hCc hC'
      refine Value.WellFormedCS.fnPtr_iff.mpr
        ⟨hend'.callable hD hwL hcl₀ hcsrc.1, fun βs' hβ' => ⟨fun x hx => ?_, ?_⟩⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        refine Value.WellFormedCS.reopen (βs₀ := βs) (by omega) ?_
        rw [hcl k (by omega), Value.openBody_closeBody βs (hclk k (by omega))]
        exact ihs k (by omega) (hwk k (by omega))
      · refine Value.WellFormedCS.reopen (βs₀ := βs) (by omega) ?_
        rw [hcl', Value.openBody_closeBody βs hcl₀']
        exact ih hw₀

/-- **Ending lifetimes preserves the `callable` part of well-formedness**: End-Bottom and
    End-Cons choose well-formed annotations, the other rules end the components. -/
theorem Value.EndLifetimes.wellFormedCS {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : τ.EndLifetimes D Δ Γ τ') (hD : D.WellFormed) (hw : τ.WellFormedL D Δ)
    (hl : τ.ClosedIn []) (hcs : τ.WellFormedCS D Δ) : τ'.WellFormedCS D Δ :=
  h.wellFormedCS_aux hD (hw.toWF hl hcs)

/-- **`Subtype-FnPtr` between pointers with layout-equivalent dead-replaced forms**, in
    both directions and at every `Α`: the premises of the rule are layout equivalences
    between the opened components, which give subtyping in any context
    (`Value.LayoutEquivalent.subtypeRecCS`). -/
theorem Value.LayoutEquivalent.fnPtr_subtype_replaced {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {γ : Lifetime}
    (hcs : (Value.fnPtr n C τs τ).Callable D Δ)
    (hcs' : (Value.fnPtr n' C' τs' τ').Callable D Δ)
    (hγ : γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes)
    (hlc : (Value.fnPtr n C τs τ).ClosedIn []) (hlc' : (Value.fnPtr n' C' τs' τ').ClosedIn [])
    (hw : (Value.fnPtr n C τs τ).WellFormedL D Δ)
    (hw' : (Value.fnPtr n' C' τs' τ').WellFormedL D Δ)
    (hws : (Value.fnPtr n C τs τ).WellFormedCS D Δ)
    (hws' : (Value.fnPtr n' C' τs' τ').WellFormedCS D Δ)
    (hLE : LayoutEquivalent D ((Value.fnPtr n C τs τ).mapOptLifetimes (Γ.substDead γ))
      ((Value.fnPtr n' C' τs' τ').mapOptLifetimes (Γ.substDead γ))) (Α : LftSet) :
    Subtype D Δ Γ Α (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ') ∧
      Subtype D Δ Γ Α (.fnPtr n' C' τs' τ') (.fnPtr n C τs τ) := by
  set g := Γ.substDead γ with hg
  simp only [Value.mapOptLifetimes] at hLE
  obtain ⟨hn, hCm⟩ : n = n' ∧ LftVarConstraint.mapFree g C = LftVarConstraint.mapFree g C' := by
    cases hLE with
    | refl he =>
        simp only [Value.fnPtr.injEq] at he
        exact ⟨he.1, he.2.1⟩
    | fnPtr he₀ he₁ =>
        simp only [Value.fnPtr.injEq] at he₀ he₁
        exact ⟨he₀.1.trans he₁.1.symm, he₀.2.1.trans he₁.2.1.symm⟩
    | _ => simp only [reduceCtorEq] at *
  subst hn
  rw [← hCm] at hLE
  obtain ⟨hlenm, hsm, hτm⟩ := Value.LayoutEquivalent.fnPtr_inv hLE
  have hwm := (Value.WellFormedL.mapOptLifetimes_iff hD _ g hlc).mpr hw
  have hwm' := (Value.WellFormedL.mapOptLifetimes_iff hD _ g hlc').mpr hw'
  have hlcm := (Value.closedIn_mapOptLifetimes_iff g _).mpr hlc
  have hlcm' := (Value.closedIn_mapOptLifetimes_iff g _).mpr hlc'
  have hcm := Value.WellFormedCS.mapOpt _ g hws
  have hcm' := Value.WellFormedCS.mapOpt _ g hws'
  simp only [Value.mapOptLifetimes] at hwm hwm' hlcm hlcm' hcm hcm'
  rw [← hCm] at hwm' hlcm' hcm'
  obtain ⟨βs, hlenβ, hnd, hfr⟩ := Lifetime.exists_fresh_list
    ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes) n
  have hmk : ∀ Y : Finset Lifetime, (∀ x ∈ Y, x ∈ (Γ.freshBelow γ).lifetimes ∪
      (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C' τs' τ').allLifetimes) →
      Fresh n βs Y := by
    intro Y hY
    refine ⟨hlenβ, hnd, ?_⟩
    ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    exact fun hx hxY => hfr x hx (hY x hxY)
  have hβ' : (βs.map some).length = n := by rw [List.length_map]; exact hlenβ
  have hwβ := (Value.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm).mp hwm
  have hwβ' := (Value.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm').mp hwm'
  have hsβ := (Value.WellFormedCS.fnPtr_iff.mp hcm).2 βs hlenβ
  have hsβ' := (Value.WellFormedCS.fnPtr_iff.mp hcm').2 βs hlenβ
  have hrec : ∀ a b : Value,
      LayoutEquivalent D (a.openBody (βs.map some)) (b.openBody (βs.map some)) →
      a.ClosedIn [n] → b.ClosedIn [n] →
      (a.openBody (βs.map some)).WellFormedL D Δ →
      (b.openBody (βs.map some)).WellFormedL D Δ →
      (a.openBody (βs.map some)).WellFormedCS D Δ →
      (b.openBody (βs.map some)).WellFormedCS D Δ → ∀ (Γ' : LftCtx) (Α' : LftSet),
      Subtype D Δ Γ' Α' (a.openBody (βs.map some)) (b.openBody (βs.map some)) ∧
        Subtype D Δ Γ' Α' (b.openBody (βs.map some)) (a.openBody (βs.map some)) :=
    fun a b hab hlca hlcb hwa hwb hsa hsb Γ' Α' =>
      hab.subtypeRecCS hD Δ Γ' Α' (Value.LC_openLft hβ' _ [] hlca) (Value.LC_openLft hβ' _ [] hlcb)
        hwa hwb hsa hsb
  simp only [Value.ClosedIn] at hlcm hlcm'
  have hlcs := Values.LC_iff.mp hlcm.2.1
  have hlcs' := Values.LC_iff.mp hlcm'.2.1
  have hsat := LftCtx.extend_satisfiesList_self (Γ.freshBelow γ) βs
    (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C))
  have hcomp : ∀ k (hk : k < (τs.map (Value.mapOptLifetimes g)).length),
      ∀ (Γ' : LftCtx) (Α' : LftSet),
      Subtype D Δ Γ' Α' ((τs.map (Value.mapOptLifetimes g))[k].openBody (βs.map some))
          ((τs'.map (Value.mapOptLifetimes g))[k].openBody (βs.map some)) ∧
        Subtype D Δ Γ' Α' ((τs'.map (Value.mapOptLifetimes g))[k].openBody (βs.map some))
          ((τs.map (Value.mapOptLifetimes g))[k].openBody (βs.map some)) :=
    fun k hk Γ' Α' =>
    hrec _ _ (hsm βs hlenβ k hk) (hlcs _ (List.getElem_mem hk))
      (hlcs' _ (List.getElem_mem (hlenm ▸ hk)))
      (hwβ.2.1 _ (List.getElem_mem hk)) (hwβ'.2.1 _ (List.getElem_mem (hlenm ▸ hk)))
      (hsβ.1 _ (List.getElem_mem hk)) (hsβ'.1 _ (List.getElem_mem (hlenm ▸ hk))) Γ' Α'
  have hret := hrec _ _ (hτm βs hlenβ) hlcm.2.2 hlcm'.2.2 hwβ.2.2 hwβ'.2.2 hsβ.2 hsβ'.2
  have hγ' : γ ∉ Γ.lifetimes ∪ (Value.fnPtr n C' τs' τ').allLifetimes ∪
      (Value.fnPtr n C τs τ).allLifetimes := by
    simp only [Finset.mem_union, not_or] at hγ ⊢
    exact ⟨⟨hγ.1.1, hγ.2⟩, hγ.1.2⟩
  have hr₀ : Value.replaceDead Γ γ (.fnPtr n C τs τ) = .fnPtr n (LftVarConstraint.mapFree g C)
      (τs.map (Value.mapOptLifetimes g)) (τ.mapOptLifetimes g) := by
    simp only [Value.replaceDead, Value.mapOptLifetimes, hg]
  have hr₁ : Value.replaceDead Γ γ (.fnPtr n C' τs' τ') = .fnPtr n (LftVarConstraint.mapFree g C)
      (τs'.map (Value.mapOptLifetimes g)) (τ'.mapOptLifetimes g) := by
    rw [Value.replaceDead, ← hg]
    simp only [Value.mapOptLifetimes, hCm]
  have hwfV : (Value.fnPtr n C τs τ).WellFormed D Δ := (hw.toLayout hlc).toWF hws
  have hwfW : (Value.fnPtr n C' τs' τ').WellFormed D Δ := (hw'.toLayout hlc').toWF hws'
  constructor
  · exact .fnPtr_same (βs := βs) hcs hcs' hwfW hγ rfl hr₀ hr₁ hlenm (hmk _ (fun x hx => hx)) hwβ.1 rfl
      hwβ.1 hsat (fun k hk => (hcomp k hk _ ∅).2) (hret _ ∅).1
  · refine .fnPtr_same (βs := βs) hcs' hcs hwfV hγ' rfl hr₁ hr₀ hlenm.symm (hmk _ (fun x hx => ?_)) hwβ.1 rfl
      hwβ.1 hsat (fun k hk => (hcomp k (hlenm ▸ hk) _ ∅).1) (hret _ ∅).2
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inr hx)

/-- A collapse `ρ` *for the ending at `Ξ` into `Γ'`* agrees with `Ξ.endLft`, except that
    it may send an ended lifetime to a lifetime dead in `Γ'` instead of `∅`. -/
def EndCollapse (ρ : Lifetime → Lifetime) (Γ' Ξ : LftCtx) : Prop :=
  ∀ o : Option Lifetime, Option.map ρ o = Ξ.endLft o ∨
    (Ξ.endLft o = none ∧ LftDead Γ' (Option.map ρ o))

/-- The collapse sending the lifetimes live in `Γ'` but ended in `Ξ` to `z`, dead in `Γ'`. -/
theorem EndCollapse.exists (Γ' Ξ : LftCtx) :
    ∃ ρ : Lifetime → Lifetime, EndCollapse ρ Γ' Ξ ∧
      ∃ S : Finset Lifetime, ∀ x, x ∉ S → LftMorph.FreshFor (Option.map ρ) x := by
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset Γ'.live
  refine ⟨fun x => if x ∈ Γ'.live ∧ x ∉ Ξ.live then z else x, fun o => ?_,
    insert z Γ'.live, fun x hx => ?_⟩
  · rcases o with _ | x
    · exact Or.inl (by simp)
    · by_cases hΞ : x ∈ Ξ.live
      · refine Or.inl ?_
        have hne : ¬ (x ∈ Γ'.live ∧ x ∉ Ξ.live) := fun h => h.2 hΞ
        rw [Option.map_some, if_neg hne, LftCtx.endLft_eq_self (α := some x) (show LftLiveOpt Ξ (some x) from hΞ)]
      · refine Or.inr ⟨by rw [LftCtx.endLft, if_pos (LftDead.mem hΞ)], ?_⟩
        rw [Option.map_some]
        by_cases hΓ : x ∈ Γ'.live
        · rw [if_pos ⟨hΓ, hΞ⟩]
          exact .mem hz
        · rw [if_neg (fun h => hΓ h.1)]
          exact .mem hΓ
  · simp only [Finset.mem_insert, not_or] at hx
    have hne : ¬ (x ∈ Γ'.live ∧ x ∉ Ξ.live) := fun h => hx.2 h.1
    refine ⟨by simp only [Option.map_some, if_neg hne], fun a ha => ?_⟩
    rcases a with _ | a
    · cases ha
    · simp only [Option.map_some, Option.some.injEq] at ha
      split at ha
      · exact absurd ha.symm hx.1
      · rw [ha]

/-- An end-collapse is a collapse morphism from the source context of an ending. -/
theorem LftMorph.ofEndCollapse {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {ρ : Lifetime → Lifetime} (hρ : EndCollapse ρ Γ' Ξ)
    (hcof : ∃ S : Finset Lifetime, ∀ x, x ∉ S → LftMorph.FreshFor (Option.map ρ) x) :
    LftMorph (Option.map ρ) Γ Γ' := by
  refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, hcof⟩
  · have hle := hctx.lftLe (LftLe.assum (Γ := Γ) (α := k.shorter) (β := k.longer) hk)
    rcases hρ (some k.shorter) with hs | ⟨_, hs⟩
    · rcases hρ (some k.longer) with hl | ⟨hl, -⟩
      · rw [hs, hl]
        exact hle
      · rw [hl] at hle
        rw [hs]
        exact .deadLe (LftDead.leDead .empty hle)
    · exact .deadLe hs
  · have hd := hctx.lftDead (LftDead.mem hx)
    rcases hρ (some x) with h | ⟨_, h⟩
    · rw [h]
      exact hd
    · exact h

/-- After replacing the dead lifetimes of `Γ'`, an end-collapse and the canonical ending
    agree. -/
theorem EndCollapse.replaced_eq {ρ : Lifetime → Lifetime} {Γ' Ξ : LftCtx}
    (hρ : EndCollapse ρ Γ' Ξ) (γ : Lifetime) (τ : Value) :
    (τ.mapOptLifetimes Ξ.endLft).mapOptLifetimes (Γ'.substDead γ) =
      (τ.substLifetimes ρ).mapOptLifetimes (Γ'.substDead γ) := by
  have hpt : ∀ o, Γ'.substDead γ (Ξ.endLft o) = Γ'.substDead γ (Option.map ρ o) := by
    intro o
    rcases hρ o with h | ⟨h, hd⟩
    · rw [h]
    · rw [h, LftCtx.substDead, if_pos LftDead.empty, LftCtx.substDead, if_pos hd]
  rw [Value.substLifetimes_eq_mapOpt, Value.mapOptLifetimes_comp, Value.mapOptLifetimes_comp]
  exact Value.mapOptLifetimes_congr (hpt none) τ (fun x _ => hpt (some x))

/-- **One side of the end-transport of a function pointer**: an ending of a closed,
    well-formed pointer is a subtype, both ways and at every `Α`, of its end-collapse. -/
theorem EndCollapse.subtype_fnPtr {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {ρ : Lifetime → Lifetime} {Γ' Ξ : LftCtx} (hρ : EndCollapse ρ Γ' Ξ)
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ₀ σ : Value}
    (hw : (Value.fnPtr n C τs τ₀).WellFormedL D Δ) (hl : (Value.fnPtr n C τs τ₀).ClosedIn [])
    (hcs : (Value.fnPtr n C τs τ₀).Callable D Δ)
    (hws : (Value.fnPtr n C τs τ₀).WellFormedCS D Δ)
    (h : (Value.fnPtr n C τs τ₀).EndLifetimes D Δ Ξ σ) (Α : LftSet) :
    Subtype D Δ Γ' Α σ ((Value.fnPtr n C τs τ₀).substLifetimes ρ) ∧
      Subtype D Δ Γ' Α ((Value.fnPtr n C τs τ₀).substLifetimes ρ) σ := by
  have hcsσ : σ.Callable D Δ :=
    ((h.layoutEquivalent_mapOpt hD hw hl).callableShape).2 (hcs.mapOpt _)
  have hcsρ := hcs.substLifetimesMap ρ
  have hwsσ : σ.WellFormedCS D Δ := h.wellFormedCS hD hw hl hws
  have hwsρ : ((Value.fnPtr n C τs τ₀).substLifetimes ρ).WellFormedCS D Δ := by
    rw [Value.substLifetimes_eq_mapOpt]; exact hws.mapOpt _ _
  obtain ⟨Cσ, τsσ, τσ, rfl, -⟩ := h.fnPtr_inv
  obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (Γ'.lifetimes ∪
    (Value.fnPtr n Cσ τsσ τσ).allLifetimes ∪
    ((Value.fnPtr n C τs τ₀).substLifetimes ρ).allLifetimes)
  have hlσ : (Value.fnPtr n Cσ τsσ τσ).ClosedIn [] := h.closed hD hl
  have hwσ : (Value.fnPtr n Cσ τsσ τσ).WellFormedL D Δ := (h.wellFormedL_iff hD hl).mp hw
  have hlc : ((Value.fnPtr n C τs τ₀).mapOptLifetimes Ξ.endLft).ClosedIn [] :=
    (Value.closedIn_mapOptLifetimes_iff _ _).mpr hl
  have hwc : ((Value.fnPtr n C τs τ₀).mapOptLifetimes Ξ.endLft).WellFormedL D Δ :=
    (Value.WellFormedL.mapOptLifetimes_iff hD _ _ hl).mpr hw
  have hLE := (h.layoutEquivalent_mapOpt hD hw hl).mapOptLifetimes hD (Γ'.substDead γ)
    hlσ hlc hwσ hwc
  rw [hρ.replaced_eq γ] at hLE
  have hlX := (Value.closedIn_mapOptLifetimes_iff (Option.map ρ) _).mpr hl
  have hwX := (Value.WellFormedL.mapOptLifetimes_iff hD _ (Option.map ρ) hl).mpr hw
  rw [← Value.substLifetimes_eq_mapOpt] at hlX hwX
  simp only [Value.substLifetimes] at hLE hlX hwX hγ ⊢
  simp only [Value.substLifetimes] at hcsρ hwsρ
  exact Value.LayoutEquivalent.fnPtr_subtype_replaced hD hcsσ hcsρ hγ hlσ hlX hwσ hwX hwsσ hwsρ
    hLE Α

/-- An end-collapse fixes the canonically ended lifetimes. -/
theorem EndCollapse.map_endLft {ρ : Lifetime → Lifetime} {Γ' Ξ : LftCtx}
    (hρ : EndCollapse ρ Γ' Ξ) (a : Option Lifetime) :
    Option.map ρ (Ξ.endLft a) = Ξ.endLft a := by
  by_cases hd : LftDead Ξ a
  · rw [LftCtx.endLft, if_pos hd]
    rfl
  · rw [LftCtx.endLft, if_neg hd]
    rcases hρ a with h | ⟨h, -⟩
    · rw [h, LftCtx.endLft, if_neg hd]
    · rw [LftCtx.endLft, if_neg hd] at h
      subst h
      rfl

/-- **End-transport of `Subtype-FnPtr`.** A function-pointer subtyping derivable at every
    `Α₀` in `Γ` transports to the endings at `Ξ`, in a context `Γ'` ending `Γ`: the source is
    collapsed along an end-collapse (`Subtype.collapse`), whose images are subtypes of the
    endings both ways (`EndCollapse.subtype_fnPtr`). -/
theorem Subtype.fnPtr_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' Ξ : LftCtx} {Α : LftSet} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ₀ τ'₀ σ₀ σ₁ : Value}
    (hsrc : ∀ Α₀ : LftSet, Subtype D Δ Γ Α₀ (.fnPtr n C τs τ₀) (.fnPtr n' C' τs' τ'₀))
    (hcs : (Value.fnPtr n C τs τ₀).Callable D Δ)
    (hcs' : (Value.fnPtr n' C' τs' τ'₀).Callable D Δ)
    (hctx : EndCtx Γ Γ' Ξ)
    (hw₀ : (Value.fnPtr n C τs τ₀).WellFormedL D Δ) (hl₀ : (Value.fnPtr n C τs τ₀).ClosedIn [])
    (hw₁ : (Value.fnPtr n' C' τs' τ'₀).WellFormedL D Δ)
    (hl₁ : (Value.fnPtr n' C' τs' τ'₀).ClosedIn [])
    (hws₀ : (Value.fnPtr n C τs τ₀).WellFormedCS D Δ)
    (hws₁ : (Value.fnPtr n' C' τs' τ'₀).WellFormedCS D Δ)
    (h₀ : (Value.fnPtr n C τs τ₀).EndLifetimes D Δ Ξ σ₀)
    (h₁ : (Value.fnPtr n' C' τs' τ'₀).EndLifetimes D Δ Ξ σ₁) :
    Subtype D Δ Γ' (Α.image Ξ.endLft) σ₀ σ₁ := by
  obtain ⟨ρ, hρ, hcof⟩ := EndCollapse.exists Γ' Ξ
  have hfix : (Α.image Ξ.endLft).image (Option.map ρ) = Α.image Ξ.endLft := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun a _ => hρ.map_endLft a)
  have hXY := (hsrc (Α.image Ξ.endLft)).collapse (LftMorph.ofEndCollapse hctx hρ hcof)
  rw [hfix] at hXY
  have hcs₀ := hcs
  have hcs₁ := hcs'
  exact .transRule (hρ.subtype_fnPtr hD hw₀ hl₀ hcs₀ hws₀ h₀ _).1
    (.transRule hXY (hρ.subtype_fnPtr hD hw₁ hl₁ hcs₁ hws₁ h₁ _).2)

/-- **End-transport of `SharedSubtype-FnPtr`** (cf. `Subtype.fnPtr_endTransport`). -/
theorem SharedSubtype.fnPtr_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' Ξ : LftCtx} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ₀ τ'₀ σ₀ σ₁ : Value}
    (hsrc : SharedSubtype D Δ Γ (.fnPtr n C τs τ₀) (.fnPtr n' C' τs' τ'₀))
    (hcs : (Value.fnPtr n C τs τ₀).Callable D Δ)
    (hcs' : (Value.fnPtr n' C' τs' τ'₀).Callable D Δ)
    (hctx : EndCtx Γ Γ' Ξ)
    (hw₀ : (Value.fnPtr n C τs τ₀).WellFormedL D Δ) (hl₀ : (Value.fnPtr n C τs τ₀).ClosedIn [])
    (hw₁ : (Value.fnPtr n' C' τs' τ'₀).WellFormedL D Δ)
    (hl₁ : (Value.fnPtr n' C' τs' τ'₀).ClosedIn [])
    (hws₀ : (Value.fnPtr n C τs τ₀).WellFormedCS D Δ)
    (hws₁ : (Value.fnPtr n' C' τs' τ'₀).WellFormedCS D Δ)
    (h₀ : (Value.fnPtr n C τs τ₀).EndLifetimes D Δ Ξ σ₀)
    (h₁ : (Value.fnPtr n' C' τs' τ'₀).EndLifetimes D Δ Ξ σ₁) :
    SharedSubtype D Δ Γ' σ₀ σ₁ := by
  obtain ⟨ρ, hρ, hcof⟩ := EndCollapse.exists Γ' Ξ
  have hXY := hsrc.collapse (LftMorph.ofEndCollapse hctx hρ hcof)
  have hlY : ((Value.fnPtr n' C' τs' τ'₀).substLifetimes ρ).ClosedIn [] := by
    rw [Value.substLifetimes_eq_mapOpt]
    exact (Value.closedIn_mapOptLifetimes_iff _ _).mpr hl₁
  have hwY : ((Value.fnPtr n' C' τs' τ'₀).substLifetimes ρ).WellFormedL D Δ := by
    rw [Value.substLifetimes_eq_mapOpt]
    exact (Value.WellFormedL.mapOptLifetimes_iff hD _ _ hl₁).mpr hw₁
  have hcs₀ := hcs
  have hcs₁ := hcs'
  exact .transRule ((hρ.subtype_fnPtr hD hw₀ hl₀ hcs₀ hws₀ h₀ ∅).1.toSharedRec hD
      ((h₀.wellFormedL_iff hD hl₀).mp hw₀) (h₀.closed hD hl₀))
    (.transRule hXY ((hρ.subtype_fnPtr hD hw₁ hl₁ hcs₁ hws₁ h₁ ∅).2.toSharedRec hD hwY hlY))

end BorrowCheck.BC

end
