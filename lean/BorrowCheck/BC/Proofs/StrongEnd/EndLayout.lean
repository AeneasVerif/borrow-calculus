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
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.EndCongr
public import BorrowCheck.BC.Proofs.EndReopen
public import BorrowCheck.BC.Proofs.LayoutEquivalent
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.Tactics.LCv
public import BorrowCheck.BC.Proofs.Basic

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
  refine LftCtx.endLft_eq_self (LftValid_some.mpr ?_)
  show x ∈ (Ξ.addLives βs).live
  rw [LftCtx.addLives_live]
  simp [hx]

/-- Opening commutes with the canonical ending, which keeps the opened lifetimes once
    they are made live. -/
theorem Ty.mapOpt_endLft_openBody (Γ : LftCtx) {βs : List Lifetime} (τ : Ty)
    (hτ : ∀ a ∈ βs, a ∉ τ.fullLifetimes) :
    (τ.mapOptLifetimes Γ.endLft).open (βs.map some) =
      (τ.open (βs.map some)).mapOptLifetimes (Γ.addLives βs).endLft := by
  have hβ : (βs.map some).map (Γ.addLives βs).endLft = βs.map some := by
    rw [List.map_map]
    exact List.map_congr_left (fun a ha => Γ.endLft_addLives_of_mem ha)
  rw [Ty.mapOptLifetimes_openLft, hβ,
    Ty.mapOptLifetimes_congr (by simp) τ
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
theorem Ty.EndLifetimes.layoutEquivalent_mapOpt {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {τ τ' : Ty} (h : τ.EndLifetimes D Ξ τ') :
    τ.WellFormedL D Δ → τ.ClosedIn [] →
      Ty.LayoutEquivalent D τ' (τ.mapOptLifetimes Ξ.endLft) := by
  induction h with
  | lit he₀ he₁ =>
      subst_vars
      intro _ _
      exact .refl (by simp only [Ty.mapOptLifetimes])
  | var he₀ he₁ =>
      subst_vars
      intro _ _
      exact .refl (by simp only [Ty.mapOptLifetimes])
  | @tuple Γ τ τ' τs τs' he₀ he₁ hlen _ ih =>
      subst_vars
      intro hw hl
      simp only [Ty.mapOptLifetimes]
      exact .tuple rfl rfl (by simp only [List.length_map]; omega) (fun i hi' =>
        have hi : i < τs.length := by omega
        by
          simp only [List.getElem_map]
          exact ih i hi (Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi))
            (by lcv_close))
  | @adt Γ τ τ' T αs αs' τs τs' he₀ he₁ hlenα hαs hlen _ ih =>
      subst_vars
      intro hw hl
      simp only [Ty.mapOptLifetimes, List.map_map]
      obtain ⟨⟨T_d, hd, _, _⟩, hargs⟩ := Ty.WellFormedL.adt_iff.mp hw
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
  | @cons Γ τ τ' T n τs τs' υs υs' he₀ he₁ hlenτ hcompat _ hlenυ ihυ =>
      subst_vars
      intro hw hl
      have hwc := Ty.WellFormedL.cons_iff.mp hw
      simp only [Ty.mapOptLifetimes]
      refine .cons rfl rfl (by simp only [List.length_map]; omega) (fun j hj => ?_)
        (by simp only [List.length_map]; omega) (fun k hk' => ?_)
      · have hj' : j < τs.length := by omega
        simp only [List.getElem_map]
        have hwj := hwc.1 _ (List.getElem_mem hj')
        have hlj : τs[j].ClosedIn [] := by lcv_close
        exact (hcompat j hj').symm.trans (Compat.ofShapeRec hwj
          ((Ty.WellFormedL.mapOptLifetimes_iff hD _ _ hlj).mpr hwj) hlj
          ((Ty.closedIn_mapOptLifetimes_iff _ _).mpr hlj)
          (by rw [Ty.shape_mapOptLifetimes]))
      · have hk : k < υs.length := by omega
        simp only [List.getElem_map]
        exact ihυ k hk (hwc.2.2 _ (List.getElem_mem hk)) (by lcv_close)
  | mutBorrowDead he₀ he₁ hm hep _ ihp ihc =>
      subst_vars
      intro hw hl
      have hwb := Ty.WellFormedL.mutBorrow_iff.mp hw
      simp only [Ty.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, ite_eq_left hm]
      exact .mutBorrow rfl rfl (ihp hwb.2.1 (by lcv_close)) (ihc hwb.2.2 (by lcv_close))
  | mutBorrowLive he₀ he₁ hm hep _ ihp ihc =>
      subst_vars
      intro hw hl
      have hwb := Ty.WellFormedL.mutBorrow_iff.mp hw
      simp only [Ty.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, ite_eq_right hm.not_dead]
      exact .mutBorrow rfl rfl (ihp hwb.2.1 (by lcv_close)) (ihc hwb.2.2 (by lcv_close))
  | shrBorrowDead he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Ty.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, ite_eq_left hm]
      exact .shrBorrow rfl rfl (ih (Ty.WellFormedL.shrBorrow_iff.mp hw) (by lcv_close))
  | shrBorrowLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Ty.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, ite_eq_right hm.not_dead]
      exact .shrBorrow rfl rfl (ih (Ty.WellFormedL.shrBorrow_iff.mp hw) (by lcv_close))
  | mutLoanDead he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Ty.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, ite_eq_left hm]
      exact .mutLoan rfl rfl (ih (Ty.WellFormedL.mutLoan_iff.mp hw) (by lcv_close))
  | mutLoanLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Ty.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, ite_eq_right hm.not_dead]
      exact .mutLoan rfl rfl (ih (Ty.WellFormedL.mutLoan_iff.mp hw) (by lcv_close))
  | shrLoanDead he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Ty.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, ite_eq_left hm]
      exact .shrLoan rfl rfl (ih (Ty.WellFormedL.shrLoan_iff.mp hw) (by lcv_close))
  | shrLoanLive he₀ he₁ hm _ ih =>
      subst_vars
      intro hw hl
      simp only [Ty.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt, LftCtx.endLft, ite_eq_right hm.not_dead]
      exact .shrLoan rfl rfl (ih (Ty.WellFormedL.shrLoan_iff.mp hw) (by lcv_close))
  | resBorrow he₀ he₁ hα hβ hp hf ihp ihf =>
      subst_vars
      intro hw hl
      have hr := Ty.WellFormedL.resBorrow_iff.mp hw
      simp only [Ty.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt]
      exact .resBorrow rfl rfl (ihp hr.2.1 (by lcv_close)) (ihf hr.2.2 (by lcv_close))
  | resLoan he₀ he₁ hα hβ hp hc hf ihp ihc ihf =>
      subst_vars
      intro hw hl
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      simp only [Ty.mapOptLifetimes, LftVar.bindFree_eq_ofOpt, LftVar.mapFree_ofOpt]
      exact .resLoan rfl rfl (ihp hr.2.2.1 (by lcv_close)) (ihc hr.2.2.2.1 (by lcv_close))
        (ihf hr.2.2.2.2 (by lcv_close))
  | box he₀ he₁ _ ih =>
      subst_vars
      intro hw hl
      simp only [Ty.mapOptLifetimes]
      exact .box rfl rfl (ih (Ty.WellFormedL.box_iff.mp hw) (by lcv_close))
  | @variants Γ τ τ' T τs τs' V V' he₀ he₁ hlenτ hcompat hV hnone hlenυ _ ih =>
      subst_vars
      intro hw hl
      have hwV := Ty.WellFormedL.variants_iff.mp hw
      rw [Ty.mapOptLifetimes_variants]
      simp only [Ty.ClosedIn] at hl
      have hcτ := Tys.LC_iff.mp hl.1
      have hcV := Variants.LC_iff.mp hl.2
      refine .variants rfl rfl (by simp only [List.length_map]; omega) (fun j hj => ?_)
        (by simp only [List.length_map]; omega) (fun n => ?_) (fun n υs' υs₂ h h₂ => ?_)
        (fun n υs' υs₂ h h₂ k hk hk₂ => ?_)
      · have hj' : j < τs.length := by omega
        simp only [List.getElem_map]
        have hwj := hwV.1 _ (List.getElem_mem hj')
        have hlj := hcτ _ (List.getElem_mem hj')
        exact (hcompat j hj').symm.trans (Compat.ofShapeRec hwj
          ((Ty.WellFormedL.mapOptLifetimes_iff hD _ _ hlj).mpr hwj) hlj
          ((Ty.closedIn_mapOptLifetimes_iff _ _).mpr hlj)
          (by rw [Ty.shape_mapOptLifetimes]))
      · rw [Variants.lookup_map_optMap_eq_none]
        exact (hnone n).symm
      · obtain ⟨υs, e, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
        rw [List.length_map]
        exact (hlenυ n υs υs' ⟨e, h⟩).symm
      · obtain ⟨υs, e, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
        have hl' := hlenυ n υs υs' ⟨e, h⟩
        have hk' : k < υs.length := by omega
        simp only [List.getElem_map]
        have hm := Variants.lookup_mem e
        exact ih n υs υs' ⟨e, h⟩ k hk' hk (hwV.2.2 υs hm _ (List.getElem_mem hk'))
          (hcV υs hm _ (List.getElem_mem hk'))
  | @bot Γ τ τ' τ₀ τ'₀ he₀ he₁ hc =>
      subst_vars
      intro hw hl
      simp only [Ty.mapOptLifetimes]
      have hw₀ := Ty.WellFormedL.bot_iff.mp hw
      have hl₀ : τ₀.ClosedIn [] := by lcv_close
      exact .bot rfl rfl (hc.symm.trans (Compat.ofShapeRec hw₀
        ((Ty.WellFormedL.mapOptLifetimes_iff hD _ _ hl₀).mpr hw₀) hl₀
        ((Ty.closedIn_mapOptLifetimes_iff _ _).mpr hl₀)
        (by rw [Ty.shape_mapOptLifetimes])))
  | @fnPtr Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs he₀ he₁ hfr₀ hΓ' hlen hlen' hends
      hτs' hend hτ'₀ hC hC' ihs ih₀ =>
      subst he₀ he₁ hΓ' hτ'₀ hC'
      intro hw hl
      have hwf : (Ty.fnPtr n C τs τ₀).WellFormedLayout D Δ :=
        Ty.WellFormedLayout.iff_closed_L.mpr ⟨hl, hw⟩
      obtain ⟨-, hwS, hwS₀⟩ := hwf.fnPtr_at hD hfr₀.1
      have hτs'eq : τs' = τs''.map (Ty.close βs) :=
        List.ext_getElem (by simp only [List.length_map]; omega) (fun k hk _ => by
          simp only [List.getElem_map]; exact hτs' k (by omega))
      subst hτs'eq
      have hg : ∀ (o : Option Lifetime) (a : Lifetime), Γ.endLft o = some a → o = some a := by
        intro o a ho
        by_cases hd : LftDead Γ o
        · rw [LftCtx.endLft, ite_eq_left hd] at ho
          cases ho
        · rwa [LftCtx.endLft, ite_eq_right hd] at ho
      -- the constraints: `β⃗` avoids the lifetimes of `C`
      have hfrC : ∀ a ∈ βs, a ∉ LftVarConstraint.lifetimes C := fun a ha h =>
        hfr₀.not_mem ha (Finset.mem_union_right _ (Ty.lifetimes_fnPtr_components.1 a h))
      have hCβ : ∀ a ∈ βs, a ∉ LftVarConstraint.lifetimes (LftVarConstraint.mapFree Γ.endLft C) := by
        intro a ha h
        have h₁ := Ty.not_mem_fullLifetimes_mapOpt (hg · a) (Ty.fnPtr n C [] (.tuple []))
          (by simpa [Ty.fullLifetimes] using hfrC a ha)
        exact h₁ (by simpa [Ty.mapOptLifetimes, Ty.fullLifetimes] using h)
      have hCeq : LftOptConstraint.close βs
          (endConstraints (Γ.addLives βs) (LftVarConstraint.openFree (βs.map some) C)) =
          LftVarConstraint.mapFree Γ.endLft C := by
        rw [endConstraints_openFree_endLft Γ C hfrC,
          LftOptConstraint.closeBody_openFree hfr₀.2.1 hCβ
            ((LftVarConstraint.closed_openLft_mapFree _ 0 _ C).mpr hC)]
      simp only [Ty.mapOptLifetimes]
      rw [hCeq]
      -- re-open at `γ⃗` fresh for everything, including the layout annotations: an opening
      -- lifetime of the rule may occur in the layout annotations of the pointer
      set P₁ := Ty.fnPtr n (LftVarConstraint.mapFree Γ.endLft C)
        (τs''.map (Ty.close βs)) (τ''₀.close βs) with hP₁
      obtain ⟨γs, hγ⟩ := Fresh.exists (P₁.fullLifetimes ∪
        (Ty.fnPtr n C τs τ₀).fullLifetimes ∪ βs.toFinset ∪ Γ.lifetimes) n
      have hγP : ∀ a ∈ γs, a ∉ P₁.fullLifetimes := fun a ha h =>
        hγ.not_mem ha (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl h)))
      have hγf : ∀ a ∈ γs, a ∉ (Ty.fnPtr n C τs τ₀).fullLifetimes := fun a ha h =>
        hγ.not_mem ha (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inr h)))
      have hγβ : ∀ a ∈ βs, a ∉ γs := fun a ha h =>
        hγ.not_mem h (by
          simp only [Finset.mem_union, List.mem_toFinset]; exact Or.inl (Or.inr ha))
      have hγΓ : ∀ a ∈ γs, a ∉ Γ.lifetimes := fun a ha h =>
        hγ.not_mem ha (Finset.mem_union_right _ h)
      set π := Lifetime.swapList βs γs with hπ
      have hπmap : βs.map π = γs :=
        Lifetime.swapList_map hfr₀.2.1 hγ.2.1 hγβ (by rw [hfr₀.1, hγ.1])
      have hπfix : ∀ x, x ∉ βs → x ∉ γs → π x = x := fun x h₁ h₂ => Lifetime.swapList_fix h₁ h₂
      have hπΓ : Γ.substLifetimes π = Γ := LftCtx.substLifetimes_eq_self π fun x hx =>
        hπfix x (fun hm => hfr₀.not_mem hm (Finset.mem_union_left _ hx))
          (fun hm => hγΓ x hm hx)
      have hπfn : ∀ x ∈ (Ty.fnPtr n C τs τ₀).lifetimes, π x = x := fun x hx =>
        hπfix x (fun hm => hfr₀.not_mem hm (Finset.mem_union_right _ hx))
          (fun hm => hγf x hm (Ty.lifetimes_subset_fullLifetimes _ hx))
      have hctx : (Γ.addLives βs).substLifetimes π = Γ.addLives γs := by
        rw [LftCtx.addLives_substLifetimes, hπΓ, hπmap]
      obtain ⟨hcomps, hcomp₀⟩ := Ty.LayoutEquivalent.fnPtr_rename_components hD hw hl hπfn hγ.1
      have hwπ : ((Ty.fnPtr n C τs τ₀).substLifetimes π).WellFormedLayout D Δ := by
        rw [Ty.substLifetimes_eq_mapOpt]
        exact hwf.mapOpt hD _
      rw [Ty.substLifetimes_fnPtr] at hwπ
      obtain ⟨-, hwγ, hwγ₀⟩ := hwf.fnPtr_at hD hγ.1
      obtain ⟨-, hwπγ, hwπγ₀⟩ := hwπ.fnPtr_at hD hγ.1
      -- a component: re-open the ending at `γ⃗` along `π`
      have key : ∀ (x y : Ty), y.Closed →
          Ty.LayoutEquivalent D y ((x.open (βs.map some)).mapOptLifetimes
            (Γ.addLives βs).endLft) →
          (∀ a ∈ γs, a ∉ x.fullLifetimes) → (∀ a ∈ γs, a ∉ (y.close βs).fullLifetimes) →
          (x.open (γs.map some)).WellFormedLayout D Δ →
          ((x.substLifetimes π).open (γs.map some)).WellFormedLayout D Δ →
          Ty.LayoutEquivalent D (x.open (γs.map some))
            ((x.substLifetimes π).open (γs.map some)) →
          Ty.LayoutEquivalent D ((y.close βs).open (γs.map some))
            ((x.mapOptLifetimes Γ.endLft).open (γs.map some)) := by
        intro x y hyc hih hγx hγy hwx hwxπ hLEx
        have hfixy : (y.close βs).substLifetimes π = y.close βs :=
          Ty.substLifetimes_eq_self fun z hz => hπfix z
            (fun hm => Ty.not_mem_fullLifetimes_closeLft hm y 0 hz)
            (fun hm => hγy z hm hz)
        rw [Ty.closeBody_substLifetimes (Equiv.injective π), hπmap] at hfixy
        have hyπc : (y.substLifetimes π).Closed := by
          rw [Ty.substLifetimes_eq_mapOpt]
          exact (Ty.closedIn_mapOptLifetimes_iff _ _).mpr hyc
        rw [← hfixy, Ty.openBody_closeBody γs hyπc,
          Ty.mapOpt_endLft_openBody Γ x hγx]
        have h₃ := hih.substLifetimes π
        rw [Ty.substLifetimes_mapOpt_endLft, hctx, Ty.substLifetimes_openBody,
          hπmap] at h₃
        have h₅ := (hLEx.mapOptLifetimes hD (Δ := Δ) (Γ.addLives γs).endLft
          hwx.closed hwxπ.closed hwx.toL hwxπ.toL).symm
        exact h₃.trans h₅
      refine Ty.LayoutEquivalent.fnPtr_fresh (by simp only [List.length_map]; omega) γs
        hγ.1 hγ.2.1 (fun a ha h => ?_) (fun k hk => ?_) ?_
      · rcases Finset.mem_union.mp h with h | h
        · exact hγP a ha h
        · exact Ty.not_mem_fullLifetimes_mapOpt (hg · a) (Ty.fnPtr n C τs τ₀) (hγf a ha)
            (by simpa only [Ty.mapOptLifetimes] using h)
      · have hk' : k < τs.length := by simp only [List.length_map] at hk; omega
        have hce : (τs''[k]'(hlen ▸ hk')).Closed :=
          (hends k hk').closed hD (hwS _ (List.getElem_mem hk')).closed
        simp only [List.getElem_map]
        exact key _ _ hce
          (ihs k hk' (hwS _ (List.getElem_mem hk')).toL (hwS _ (List.getElem_mem hk')).closed)
          (fun a ha h => hγf a ha (Ty.fullLifetimes_fnPtr_components.2.1 _
            (List.getElem_mem hk') a h))
          (fun a ha h => hγP a ha (Ty.fullLifetimes_fnPtr_components.2.1 _
            (List.mem_map_of_mem (List.getElem_mem (hlen ▸ hk'))) a h))
          (hwγ _ (List.getElem_mem hk'))
          (hwπγ _ (List.mem_map_of_mem (List.getElem_mem hk')))
          (hcomps k hk')
      · have hce₀ : τ''₀.Closed := hend.closed hD hwS₀.closed
        exact key _ _ hce₀ (ih₀ hwS₀.toL hwS₀.closed)
          (fun a ha h => hγf a ha (Ty.fullLifetimes_fnPtr_components.2.2 a h))
          (fun a ha h => hγP a ha (Ty.fullLifetimes_fnPtr_components.2.2 a h))
          hwγ₀ hwπγ₀ hcomp₀
  | symbolic he₀ he₁ =>
      subst_vars
      intro _ _
      exact .refl (by simp only [Ty.mapOptLifetimes])
  | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
      subst_vars
      intro hw hl
      have hr := Ty.WellFormedL.ifThenElse_iff.mp hw
      simp only [Ty.mapOptLifetimes]
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by lcv_close)) (ih₁ hr.2.2 (by lcv_close))

/-- **`Subtype-FnPtr` between pointers with layout-equivalent dead-replaced forms**, in
    both directions and at every `Α`: the premises of the rule are layout equivalences
    between the opened components, which give subtyping in any context
    (`Ty.LayoutEquivalent.subtypeRecCS`). -/
theorem Ty.LayoutEquivalent.fnPtr_subtype_replaced {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Ty} {τ τ' : Ty} {γ : Lifetime} {m : SubtypeMode}
    (hγ : γ ∉ Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).fullLifetimes ∪
      (Ty.fnPtr n' C' τs' τ').fullLifetimes)
    (hlc : (Ty.fnPtr n C τs τ).ClosedIn []) (hlc' : (Ty.fnPtr n' C' τs' τ').ClosedIn [])
    (hw : (Ty.fnPtr n C τs τ).WellFormedL D Δ)
    (hw' : (Ty.fnPtr n' C' τs' τ').WellFormedL D Δ)
    (hLE : LayoutEquivalent D ((Ty.fnPtr n C τs τ).mapOptLifetimes (Γ.replaceDead γ))
      ((Ty.fnPtr n' C' τs' τ').mapOptLifetimes (Γ.replaceDead γ))) (Α : LftSet) :
    SubtypeM D Δ Γ Α m (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ') ∧
      SubtypeM D Δ Γ Α m (.fnPtr n' C' τs' τ') (.fnPtr n C τs τ) := by
  set g := Γ.replaceDead γ with hg
  simp only [Ty.mapOptLifetimes] at hLE
  obtain ⟨hn, hCm⟩ : n = n' ∧ LftVarConstraint.mapFree g C = LftVarConstraint.mapFree g C' := by
    cases hLE with
    | refl he =>
        simp only [Ty.fnPtr.injEq] at he
        exact ⟨he.1, he.2.1⟩
    | fnPtr he₀ he₁ =>
        simp only [Ty.fnPtr.injEq] at he₀ he₁
        exact ⟨he₀.1.trans he₁.1.symm, he₀.2.1.trans he₁.2.1.symm⟩
    | _ => simp only [reduceCtorEq] at *
  subst hn
  rw [← hCm] at hLE
  obtain ⟨hlenm, hsm, hτm⟩ := Ty.LayoutEquivalent.fnPtr_inv hLE
  have hwm := (Ty.WellFormedL.mapOptLifetimes_iff hD _ g hlc).mpr hw
  have hwm' := (Ty.WellFormedL.mapOptLifetimes_iff hD _ g hlc').mpr hw'
  have hlcm := (Ty.closedIn_mapOptLifetimes_iff g _).mpr hlc
  have hlcm' := (Ty.closedIn_mapOptLifetimes_iff g _).mpr hlc'
  simp only [Ty.mapOptLifetimes] at hwm hwm' hlcm hlcm'
  rw [← hCm] at hwm' hlcm'
  obtain ⟨βs, hlenβ, hnd, hfr⟩ := Lifetime.exists_fresh_list
    ((Γ.freshBelow γ).lifetimes ∪ (Ty.fnPtr n C τs τ).fullLifetimes ∪
      (Ty.fnPtr n C' τs' τ').fullLifetimes) n
  have hmk : ∀ Y : Finset Lifetime, (∀ x ∈ Y, x ∈ (Γ.freshBelow γ).lifetimes ∪
      (Ty.fnPtr n C τs τ).fullLifetimes ∪ (Ty.fnPtr n C' τs' τ').fullLifetimes) →
      Fresh n βs Y := by
    intro Y hY
    refine ⟨hlenβ, hnd, ?_⟩
    ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    exact fun hx hxY => hfr x hx (hY x hxY)
  have hβ' : (βs.map some).length = n := by rw [List.length_map]; exact hlenβ
  have hwβ := (Ty.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm).mp hwm
  have hwβ' := (Ty.WellFormedL.fnPtr_iff_at hD βs hlenβ hlcm').mp hwm'
  have hrec : ∀ a b : Ty,
      LayoutEquivalent D (a.open (βs.map some)) (b.open (βs.map some)) →
      a.ClosedIn [n] → b.ClosedIn [n] →
      (a.open (βs.map some)).WellFormedL D Δ →
      (b.open (βs.map some)).WellFormedL D Δ → ∀ (Γ' : LftCtx) (Α' : LftSet),
      SubtypeM D Δ Γ' Α' .fnptr (a.open (βs.map some)) (b.open (βs.map some)) ∧
        SubtypeM D Δ Γ' Α' .fnptr (b.open (βs.map some)) (a.open (βs.map some)) :=
    fun a b hab hlca hlcb hwa hwb Γ' Α' =>
      hab.subtypeRecCS hD .fnptr Δ Γ' Α' (Ty.LC_openLft hβ' _ [] hlca)
        (Ty.LC_openLft hβ' _ [] hlcb) hwa hwb
  simp only [Ty.ClosedIn] at hlcm hlcm'
  have hlcs := Tys.LC_iff.mp hlcm.2.1
  have hlcs' := Tys.LC_iff.mp hlcm'.2.1
  have hsat := LftCtx.extend_satisfiesList_self (Γ.freshBelow γ) βs
    (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C))
  have hcomp : ∀ k (hk : k < (τs.map (Ty.mapOptLifetimes g)).length),
      ∀ (Γ' : LftCtx) (Α' : LftSet),
      SubtypeM D Δ Γ' Α' .fnptr
          ((τs.map (Ty.mapOptLifetimes g))[k].open (βs.map some))
          ((τs'.map (Ty.mapOptLifetimes g))[k].open (βs.map some)) ∧
        SubtypeM D Δ Γ' Α' .fnptr
          ((τs'.map (Ty.mapOptLifetimes g))[k].open (βs.map some))
          ((τs.map (Ty.mapOptLifetimes g))[k].open (βs.map some)) :=
    fun k hk Γ' Α' =>
    hrec _ _ (hsm βs hlenβ k hk) (hlcs _ (List.getElem_mem hk))
      (hlcs' _ (List.getElem_mem (hlenm ▸ hk)))
      (hwβ.2.1 _ (List.getElem_mem hk)) (hwβ'.2.1 _ (List.getElem_mem (hlenm ▸ hk))) Γ' Α'
  have hret := hrec _ _ (hτm βs hlenβ) hlcm.2.2 hlcm'.2.2 hwβ.2.2 hwβ'.2.2
  have hγ' : γ ∉ Γ.lifetimes ∪ (Ty.fnPtr n C' τs' τ').fullLifetimes ∪
      (Ty.fnPtr n C τs τ).fullLifetimes := by
    simp only [Finset.mem_union, not_or] at hγ ⊢
    exact ⟨⟨hγ.1.1, hγ.2⟩, hγ.1.2⟩
  have hr₀ : Ty.replaceDead Γ γ (.fnPtr n C τs τ) = .fnPtr n (LftVarConstraint.mapFree g C)
      (τs.map (Ty.mapOptLifetimes g)) (τ.mapOptLifetimes g) := by
    simp only [Ty.replaceDead, Ty.mapOptLifetimes, hg]
  have hr₁ : Ty.replaceDead Γ γ (.fnPtr n C' τs' τ') = .fnPtr n (LftVarConstraint.mapFree g C)
      (τs'.map (Ty.mapOptLifetimes g)) (τ'.mapOptLifetimes g) := by
    rw [Ty.replaceDead, ← hg]
    simp only [Ty.mapOptLifetimes, hCm]
  constructor
  · exact SubtypeM.fnPtr_same (βs := βs) hγ rfl hr₀ hr₁ hlenm (hmk _ (fun x hx => hx))
      hwβ.1 rfl
      hwβ.1 hsat (fun k hk => (hcomp k hk _ ∅).2) (hret _ ∅).1
  · refine SubtypeM.fnPtr_same (βs := βs) hγ' rfl hr₁ hr₀ hlenm.symm
      (hmk _ (fun x hx => ?_)) hwβ.1 rfl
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
        rw [Option.map_some, ite_eq_right hne, LftCtx.endLft_eq_self (α := some x) (LftValid_some.mpr hΞ)]
      · refine Or.inr ⟨by rw [LftCtx.endLft, ite_eq_left (LftDead.dead rfl hΞ)], ?_⟩
        rw [Option.map_some]
        by_cases hΓ : x ∈ Γ'.live
        · rw [ite_eq_left ⟨hΓ, hΞ⟩]
          exact .dead rfl hz
        · rw [ite_eq_right (fun h => hΓ h.1)]
          exact .dead rfl hΓ
  · simp only [Finset.mem_insert, not_or] at hx
    have hne : ¬ (x ∈ Γ'.live ∧ x ∉ Ξ.live) := fun h => hx.2 h.1
    refine ⟨by simp only [Option.map_some, ite_eq_right hne], fun a ha => ?_⟩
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
        exact .deadLe (LftDead.leDead (.emptyDead rfl) hle)
    · exact .deadLe hs
  · have hd := hctx.lftDead (LftDead.dead rfl hx)
    rcases hρ (some x) with h | ⟨_, h⟩
    · rw [h]
      exact hd
    · exact h

/-- After replacing the dead lifetimes of `Γ'`, an end-collapse and the canonical ending
    agree. -/
theorem EndCollapse.replaced_eq {ρ : Lifetime → Lifetime} {Γ' Ξ : LftCtx}
    (hρ : EndCollapse ρ Γ' Ξ) (γ : Lifetime) (τ : Ty) :
    (τ.mapOptLifetimes Ξ.endLft).mapOptLifetimes (Γ'.replaceDead γ) =
      (τ.substLifetimes ρ).mapOptLifetimes (Γ'.replaceDead γ) := by
  have hpt : ∀ o, Γ'.replaceDead γ (Ξ.endLft o) = Γ'.replaceDead γ (Option.map ρ o) := by
    intro o
    rcases hρ o with h | ⟨h, hd⟩
    · rw [h]
    · rw [h, LftCtx.replaceDead, ite_eq_left (LftDead.emptyDead rfl), LftCtx.replaceDead, ite_eq_left hd]
  rw [Ty.substLifetimes_eq_mapOpt, Ty.mapOptLifetimes_comp, Ty.mapOptLifetimes_comp]
  exact Ty.mapOptLifetimes_congr (hpt none) τ (fun x _ => hpt (some x))

/-- **One side of the end-transport of a function pointer**: an ending of a closed,
    well-formed pointer is a subtype, both ways and at every `Α`, of its end-collapse. -/
theorem EndCollapse.subtype_fnPtr {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {ρ : Lifetime → Lifetime} {Γ' Ξ : LftCtx} (hρ : EndCollapse ρ Γ' Ξ)
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ₀ σ : Ty}
    (hw : (Ty.fnPtr n C τs τ₀).WellFormedL D Δ) (hl : (Ty.fnPtr n C τs τ₀).ClosedIn [])
    (h : (Ty.fnPtr n C τs τ₀).EndLifetimes D Ξ σ) (Α : LftSet) (m : SubtypeMode) :
    SubtypeM D Δ Γ' Α m σ ((Ty.fnPtr n C τs τ₀).substLifetimes ρ) ∧
      SubtypeM D Δ Γ' Α m ((Ty.fnPtr n C τs τ₀).substLifetimes ρ) σ := by
  obtain ⟨Cσ, τsσ, τσ, rfl, -⟩ := h.fnPtr_inv
  obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (Γ'.lifetimes ∪
    (Ty.fnPtr n Cσ τsσ τσ).fullLifetimes ∪
    ((Ty.fnPtr n C τs τ₀).substLifetimes ρ).fullLifetimes)
  have hlσ : (Ty.fnPtr n Cσ τsσ τσ).ClosedIn [] := h.closed hD hl
  have hwσ : (Ty.fnPtr n Cσ τsσ τσ).WellFormedL D Δ := (h.wellFormedL_iff hD hl).mp hw
  have hlc : ((Ty.fnPtr n C τs τ₀).mapOptLifetimes Ξ.endLft).ClosedIn [] :=
    (Ty.closedIn_mapOptLifetimes_iff _ _).mpr hl
  have hwc : ((Ty.fnPtr n C τs τ₀).mapOptLifetimes Ξ.endLft).WellFormedL D Δ :=
    (Ty.WellFormedL.mapOptLifetimes_iff hD _ _ hl).mpr hw
  have hLE := (h.layoutEquivalent_mapOpt hD hw hl).mapOptLifetimes hD (Γ'.replaceDead γ)
    hlσ hlc hwσ hwc
  rw [hρ.replaced_eq γ] at hLE
  have hlX := (Ty.closedIn_mapOptLifetimes_iff (Option.map ρ) _).mpr hl
  have hwX := (Ty.WellFormedL.mapOptLifetimes_iff hD _ (Option.map ρ) hl).mpr hw
  rw [← Ty.substLifetimes_eq_mapOpt] at hlX hwX
  simp only [Ty.substLifetimes] at hLE hlX hwX hγ ⊢
  exact Ty.LayoutEquivalent.fnPtr_subtype_replaced hD hγ hlσ hlX hwσ hwX hLE Α

/-- An end-collapse fixes the canonically ended lifetimes. -/
theorem EndCollapse.map_endLft {ρ : Lifetime → Lifetime} {Γ' Ξ : LftCtx}
    (hρ : EndCollapse ρ Γ' Ξ) (a : Option Lifetime) :
    Option.map ρ (Ξ.endLft a) = Ξ.endLft a := by
  by_cases hd : LftDead Ξ a
  · rw [LftCtx.endLft, ite_eq_left hd]
    rfl
  · rw [LftCtx.endLft, ite_eq_right hd]
    rcases hρ a with h | ⟨h, -⟩
    · rw [h, LftCtx.endLft, ite_eq_right hd]
    · rw [LftCtx.endLft, ite_eq_right hd] at h
      subst h
      rfl

/-- **End-transport of `Subtype-FnPtr`.** A function-pointer subtyping derivable at every
    `Α₀` in `Γ` transports to the endings at `Ξ`, in a context `Γ'` ending `Γ`: the source is
    collapsed along an end-collapse (`Subtype.collapse`), whose images are subtypes of the
    endings both ways (`EndCollapse.subtype_fnPtr`). -/
theorem Subtype.fnPtr_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' Ξ : LftCtx} {Α : LftSet} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Ty} {τ₀ τ'₀ σ₀ σ₁ : Ty}
    (hsrc : ∀ Α₀ : LftSet, Subtype D Δ Γ Α₀ (.fnPtr n C τs τ₀) (.fnPtr n' C' τs' τ'₀))
    (hctx : EndCtx Γ Γ' Ξ)
    (hw₀ : (Ty.fnPtr n C τs τ₀).WellFormedL D Δ) (hl₀ : (Ty.fnPtr n C τs τ₀).ClosedIn [])
    (hw₁ : (Ty.fnPtr n' C' τs' τ'₀).WellFormedL D Δ)
    (hl₁ : (Ty.fnPtr n' C' τs' τ'₀).ClosedIn [])
    (h₀ : (Ty.fnPtr n C τs τ₀).EndLifetimes D Ξ σ₀)
    (h₁ : (Ty.fnPtr n' C' τs' τ'₀).EndLifetimes D Ξ σ₁) :
    Subtype D Δ Γ' (Α.image Ξ.endLft) σ₀ σ₁ := by
  obtain ⟨ρ, hρ, hcof⟩ := EndCollapse.exists Γ' Ξ
  have hfix : (Α.image Ξ.endLft).image (Option.map ρ) = Α.image Ξ.endLft := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun a _ => hρ.map_endLft a)
  have hXY := (hsrc (Α.image Ξ.endLft)).collapse (LftMorph.ofEndCollapse hctx hρ hcof)
  rw [hfix] at hXY
  exact SubtypeM.trans (hρ.subtype_fnPtr hD hw₀ hl₀ h₀ _ .regular).1
    (SubtypeM.trans hXY (hρ.subtype_fnPtr hD hw₁ hl₁ h₁ _ .regular).2)

/-- **End-transport of `SharedSubtype-FnPtr`** (cf. `Subtype.fnPtr_endTransport`). -/
theorem SharedSubtype.fnPtr_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' Ξ : LftCtx} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Ty} {τ₀ τ'₀ σ₀ σ₁ : Ty}
    (hsrc : SharedSubtype D Δ Γ (.fnPtr n C τs τ₀) (.fnPtr n' C' τs' τ'₀))
    (hctx : EndCtx Γ Γ' Ξ)
    (hw₀ : (Ty.fnPtr n C τs τ₀).WellFormedL D Δ) (hl₀ : (Ty.fnPtr n C τs τ₀).ClosedIn [])
    (hw₁ : (Ty.fnPtr n' C' τs' τ'₀).WellFormedL D Δ)
    (hl₁ : (Ty.fnPtr n' C' τs' τ'₀).ClosedIn [])
    (h₀ : (Ty.fnPtr n C τs τ₀).EndLifetimes D Ξ σ₀)
    (h₁ : (Ty.fnPtr n' C' τs' τ'₀).EndLifetimes D Ξ σ₁) :
    SharedSubtype D Δ Γ' σ₀ σ₁ := by
  obtain ⟨ρ, hρ, hcof⟩ := EndCollapse.exists Γ' Ξ
  have hXY := hsrc.collapse (LftMorph.ofEndCollapse hctx hρ hcof)
  have hlY : ((Ty.fnPtr n' C' τs' τ'₀).substLifetimes ρ).ClosedIn [] := by
    rw [Ty.substLifetimes_eq_mapOpt]
    exact (Ty.closedIn_mapOptLifetimes_iff _ _).mpr hl₁
  have hwY : ((Ty.fnPtr n' C' τs' τ'₀).substLifetimes ρ).WellFormedL D Δ := by
    rw [Ty.substLifetimes_eq_mapOpt]
    exact (Ty.WellFormedL.mapOptLifetimes_iff hD _ _ hl₁).mpr hw₁
  exact SubtypeM.trans (hρ.subtype_fnPtr hD hw₀ hl₀ h₀ ∅ .shared).1
    (SubtypeM.trans hXY (hρ.subtype_fnPtr hD hw₁ hl₁ h₁ ∅ .shared).2)

end BorrowCheck.BC

end
