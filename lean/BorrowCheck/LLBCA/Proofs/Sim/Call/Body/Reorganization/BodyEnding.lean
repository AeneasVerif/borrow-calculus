module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyEndable

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem noLifetimeFor_of_allValid {Γ : BC.LftCtx} :
    ∀ {τ : BC.Value} {A : List Nat}, τ.AllValidLifetimes Γ A → τ.noLifetimeFor Γ A := by
  intro τ
  induction τ using BC.Value.induct with
  | symbolic s l => intro _ h; simp only [BC.Value.noLifetimeFor]
  | ifThenElse s left right ihl ihr =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨ihl h.1, ihr h.2⟩
  | lit l => intro _ h; simp only [BC.Value.noLifetimeFor]
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      refine ⟨h.1, h.2.1, fun τ' hτ' => ?_, ih h.2.2.2⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ'
      exact ihs _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h.2.2.1 i hi)
  | var a => intro _ h; simp only [BC.Value.noLifetimeFor]
  | tuple τs ih =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact ih _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h i hi)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | shrBorrow α τ ih =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      exact ⟨h.1, ih h.2⟩
  | box τ ih => intro _ h; simpa only [BC.Value.noLifetimeFor] using ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      refine ⟨h.1, ?_⟩
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact ih _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h.2 i hi)
  | cons T n τs υs ihτ ihυ =>
      intro _ h
      simp only [BC.Value.noLifetimeFor]
      intro υ hυ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact ihυ _ (List.getElem_mem hi) (BC.Values.AllValidLifetimes.get h i hi)
  | bot τ ih => intro _ h; simp only [BC.Value.noLifetimeFor]

private theorem not_dead_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    {α : Option BC.LftVar} (h : ¬ BC.LftDead Ξ α) :
    ¬ BC.LftDead Γ (α.map (BC.LftVar.rename σ.lft)) := by
  match α with
  | none => exact (h .empty).elim
  | some (.bound _) => intro hd; cases hd
  | some (.free α) =>
      have hs : BC.LftLive Ξ α := by
        by_contra hn
        exact h (.mem hn)
      intro hd
      cases hd with
      | mem hn => exact hn (hlive α hs)

private theorem endLifetime_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hdead : ∀ {α : Option BC.LftVar}, BC.LftDead Ξ α →
      BC.LftDead Γ (α.map (BC.LftVar.rename σ.lft)))
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (α : Option BC.LftVar) :
    (if BC.LftDead Ξ α then none else α).map (BC.LftVar.rename σ.lft) =
      (if BC.LftDead Γ (α.map (BC.LftVar.rename σ.lft)) then none
        else α.map (BC.LftVar.rename σ.lft)) := by
  by_cases hd : BC.LftDead Ξ α
  · rw [if_pos hd, if_pos (hdead hd), Option.map_none]
  · rw [if_neg hd, if_neg (not_dead_subst hlive hd)]

theorem endLftArgs_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hdead : ∀ {α : Option BC.LftVar}, BC.LftDead Ξ α →
      BC.LftDead Γ (α.map (BC.LftVar.rename σ.lft)))
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (αs : List (Option BC.LftVar)) :
    BC.endLftArgs Γ (αs.map (fun α => α.map (BC.LftVar.rename σ.lft))) =
      (BC.endLftArgs Ξ αs).map (fun α => α.map (BC.LftVar.rename σ.lft)) := by
  simp only [BC.endLftArgs, List.map_map]
  apply List.map_congr_left
  intro α _
  exact (endLifetime_subst hdead hlive α).symm

private theorem endConstraints_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hdead : ∀ {α : Option BC.LftVar}, BC.LftDead Ξ α →
      BC.LftDead Γ (α.map (BC.LftVar.rename σ.lft)))
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (C : List BC.LftVarConstraint) :
    BC.endConstraints Γ (C.map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.lft),
        c.longer.map (BC.LftVar.rename σ.lft)⟩)) =
      (BC.endConstraints Ξ C).map (fun c => ⟨c.shorter.map (BC.LftVar.rename σ.lft),
        c.longer.map (BC.LftVar.rename σ.lft)⟩) := by
  simp only [BC.endConstraints, List.map_map]
  refine List.map_congr_left (fun c _ => ?_)
  simp only [Function.comp_apply, endLifetime_subst hdead hlive]

/-- Actual ending derivations commute with total substitution when substituted
type variables have no metadata left to end in the selected target context. -/
theorem endLifetimes_subst {D : BC.DeclCtx} {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hD : D.WellFormed)
    (hdead : ∀ {α : Option BC.LftVar}, BC.LftDead Ξ α →
      BC.LftDead Γ (α.map (BC.LftVar.rename σ.lft)))
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).AllValidLifetimes Γ)
    {τ τ' : BC.Value} (h : τ.EndLifetimes D Ξ τ') :
    τ.ArityOk D → (τ.subst σ).EndLifetimes D Γ (τ'.subst σ) := by
  induction h generalizing σ with
  | symbolic hs ht =>
      intro ha
      subst hs; subst ht
      simp only [BC.Value.subst]
      exact .symbolic rfl rfl
  | ifThenElse hs ht hl hr ihl ihr =>
      intro ha
      subst hs; subst ht
      simp only [BC.Value.subst]
      exact .ifThenElse rfl rfl (ihl hdead hlive hvars ha.1) (ihr hdead hlive hvars ha.2)
  | lit hτ hτ' =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact .lit rfl rfl
  | @fnPtr τ τ' τ₀ τ'₀ n C τs τs' hτ hτ' hlen hs hout ih ihout =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.ArityOk] at ha
      have hvars' : ∀ a, (σ.shift.applyTy a).AllValidLifetimes Γ := fun a =>
        allValid_shiftLft _ 0 (hvars a)
      simp only [BC.Value.subst]
      rw [← endConstraints_subst hdead hlive]
      refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen) ?_
        (ihout (σ := σ.shift) hdead hlive hvars' ha.2)
      intro i hi
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        ih (σ := σ.shift) i hi' hdead hlive hvars' (BC.Values.ArityOk.get ha.1 i hi')
  | @var τ τ' a hτ hτ' =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact BC.Value.EndLifetimes.refl_of_noLifetime (noLifetimeFor_of_allValid (hvars a))
  | @tuple τ τ' τs τs' hτ hτ' hlen hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using ih i hi' hdead hlive hvars (ha.get i hi')
  | @adt τ τ' T αs τs τs' hτ hτ' hlen hs ih =>
      intro ha
      subst hτ; subst hτ'
      obtain ⟨T_d, hd, hlenT, ha⟩ := ha
      simp only [BC.Value.subst]
      refine .adt (τs' := τs'.map (BC.Value.subst σ))
        rfl ?_ (by simpa only [List.length_map] using hlen) ?_
      · rw [endLftArgs_subst hdead hlive]
      · intro i hi
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using ih i hi' hdead hlive hvars (ha.get i hi')
  | @cons τ τ' T n τs τs' υs υs' hτ hτ' hlenτ hsτ hlenυ hsυ ihυ =>
      intro ha
      subst hτ; subst hτ'
      obtain ⟨T_d, hd, hlenT, haτ, haυ⟩ := ha
      simp only [BC.Value.subst]
      refine .cons (τs' := τs'.map (BC.Value.subst σ)) (υs' := υs'.map (BC.Value.subst σ))
        rfl rfl (by simpa only [List.length_map] using hlenτ) ?_
        (by simpa only [List.length_map] using hlenυ) ?_
      · intro i hi
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using compat_subst hD (haτ.get i hi') (hsτ i hi')
      · intro i hi
        have hi' : i < υs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using ihυ i hi' hdead hlive hvars (haυ.get i hi')
  | mutBorrowDead hτ hτ' hd hp hc ihp ihc =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, Option.map_none]
      exact .mutBorrowDead rfl rfl (hdead hd) (ihp hdead hlive hvars ha.1)
        (ihc hdead hlive hvars ha.2)
  | mutBorrowLive hτ hτ' hl hp hc ihp ihc =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact .mutBorrowLive rfl rfl (not_dead_subst hlive hl) (ihp hdead hlive hvars ha.1)
        (ihc hdead hlive hvars ha.2)
  | shrBorrowDead hτ hτ' hd hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, Option.map_none]
      exact .shrBorrowDead rfl rfl (hdead hd) (ih hdead hlive hvars ha)
  | shrBorrowLive hτ hτ' hl hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact .shrBorrowLive rfl rfl (not_dead_subst hlive hl) (ih hdead hlive hvars ha)
  | mutLoanDead hτ hτ' hd hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, Option.map_none]
      exact .mutLoanDead rfl rfl (hdead hd) (ih hdead hlive hvars ha)
  | mutLoanLive hτ hτ' hl hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact .mutLoanLive rfl rfl (not_dead_subst hlive hl) (ih hdead hlive hvars ha)
  | shrLoanDead hτ hτ' hd hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, Option.map_none]
      exact .shrLoanDead rfl rfl (hdead hd) (ih hdead hlive hvars ha)
  | shrLoanLive hτ hτ' hl hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact .shrLoanLive rfl rfl (not_dead_subst hlive hl) (ih hdead hlive hvars ha)
  | resLoan hτ hτ' hα hβ hp hc hf ihp ihc ihf =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact .resLoan rfl rfl
        ((congrArg (Option.map (BC.LftVar.rename σ.lft)) hα).trans
          (endLifetime_subst hdead hlive _))
        ((congrArg (Option.map (BC.LftVar.rename σ.lft)) hβ).trans
          (endLifetime_subst hdead hlive _))
        (ihp hdead hlive hvars ha.1) (ihc hdead hlive hvars ha.2.1) (ihf hdead hlive hvars ha.2.2)
  | resBorrow hτ hτ' hα hβ hp hf ihp ihf =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact .resBorrow rfl rfl
        ((congrArg (Option.map (BC.LftVar.rename σ.lft)) hα).trans
          (endLifetime_subst hdead hlive _))
        ((congrArg (Option.map (BC.LftVar.rename σ.lft)) hβ).trans
          (endLifetime_subst hdead hlive _))
        (ihp hdead hlive hvars ha.1) (ihf hdead hlive hvars ha.2)
  | box hτ hτ' hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact .box rfl rfl (ih hdead hlive hvars ha)
  | bot hτ hτ' hc =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact .bot rfl rfl (compat_subst hD ha hc)

private theorem mapFree_map_eq {σ : Lifetime → Lifetime} {α : Option BC.LftVar} :
    BC.LftVar.mapFree (Option.map σ) α = α.map (BC.LftVar.rename σ) := by
  match α with
  | none => rfl
  | some (.free _) => rfl
  | some (.bound _) => rfl

theorem callee_endLifetimes_subst {D : BC.DeclCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    {Alpha : Finset Lifetime} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hgroup : BC.EndableLifetimeCtx Ξ Alpha)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (ha : τ.ArityOk D) (h : τ.EndLifetimes D (Ξ.killSet Alpha) τ') :
    (τ.subst σ).EndLifetimes D
      ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft)) (τ'.subst σ) := by
  have hctx := liftContext_killSet hσlft hfresh hsig hgroup
  have hm : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (Ξ.killSet Alpha) ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft)) := by
    rw [hctx]
    exact liftContext_source_morphism hσlft hfresh
      (fun α ha => hgroup.frozen_live (hsig α ha))
  apply endLifetimes_subst hD (fun hd => mapFree_map_eq ▸ hm.dead hd) ?_ ?_ h ha
  · intro α ha
    rw [hctx]
    exact (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
  · intro a
    rw [hctx]
    exact BC.Value.AllValidLifetimes.monoLive
      (fun α ha => (liftContext_live _ _ _ α).mpr (Or.inl ha))
      (callee_type_variable_allValid hσty hfallback hl a)

end BorrowCheck.LLBCA.Call

end
