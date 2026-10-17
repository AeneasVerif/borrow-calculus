module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyEndable

@[expose] public section

namespace BorrowCheck.LLBCA.Call



private theorem not_dead_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    {α : Option Lifetime} (h : ¬ BC.LftDead Ξ α) :
    ¬ BC.LftDead Γ (α.map σ.lft) := by
  match α with
  | none => exact (h .empty).elim
  | some α =>
      have hs : BC.LftLive Ξ α := by
        by_contra hn
        exact h (.mem hn)
      intro hd
      cases hd with
      | mem hn => exact hn (hlive α hs)

private theorem endLifetime_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hdead : ∀ {α : Option Lifetime}, BC.LftDead Ξ α → BC.LftDead Γ (α.map σ.lft))
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (α : Option Lifetime) :
    (Ξ.endLft α).map σ.lft = Γ.endLft (α.map σ.lft) := by
  simp only [BC.LftCtx.endLft]
  by_cases hd : BC.LftDead Ξ α
  · rw [if_pos hd, if_pos (hdead hd), Option.map_none]
  · rw [if_neg hd, if_neg (not_dead_subst hlive hd)]

private theorem liveNonempty_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    {α : Option Lifetime} (h : BC.LftLiveNonempty Ξ α) :
    BC.LftLiveNonempty Γ (α.map σ.lft) := by
  match α, h with
  | some a, h => exact hlive a h

/-- Actual ending derivations commute with total substitution when substituted
type variables have no metadata left to end in the selected target context. -/
theorem endLifetimes_subst {D : BC.DeclCtx} {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hD : D.WellFormed)
    (hdead : ∀ {α : Option Lifetime}, BC.LftDead Ξ α → BC.LftDead Γ (α.map σ.lft))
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
  | fnPtr =>
    -- TODO(open-binders): `End-FnPtr` opens the binder at `β⃗` fresh for `Ξ` and the source
    -- type; the substituted derivation must open at `γ⃗` fresh for `Γ`, with the extended
    -- renaming `σ[β⃗ ↦ γ⃗]`. Its `hdead` premise is quantified over *all* lifetimes, so it
    -- cannot be re-established when `σ.lft` maps a lifetime dead in `Ξ` into `γ⃗`
    -- (`σ.lft` need not be injective nor have finite image); the statement would have to
    -- restrict `hdead` to the lifetimes of `τ`. Also needs `subst σ.shift` ∘ `open γ⃗` =
    -- `open` ∘ `subst σ[β⃗ ↦ γ⃗]` (`BC.Value.subst_openLft`, closed `σ.ty` only).
    sorry
  | var hτ hτ' =>
      rename_i a
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      exact BC.Value.EndLifetimes.refl_of_noLifetime (hvars a).noLifetimeFor
  | tuple hτ hτ' hlen hs ih =>
      rename_i τs τs'
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using ih i hi' hdead hlive hvars (ha.get i hi')
  | adt hτ hτ' hlenα hαs hlen hs ih =>
      rename_i T αs αs' τs τs'
      intro ha
      subst hτ; subst hτ'
      obtain ⟨T_d, hd, hlenT, ha⟩ := ha
      simp only [BC.Value.subst, map_ofOpt_rename]
      refine .adt rfl rfl (by simpa only [List.length_map] using hlenα) ?_
        (by simpa only [List.length_map] using hlen) ?_
      · intro i hi
        have hi' : i < αs.length := by simpa only [List.length_map] using hi
        simp only [List.getElem_map, hαs i hi']
        exact endLifetime_subst hdead hlive _
      · intro i hi
        have hi' : i < τs.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using ih i hi' hdead hlive hvars (ha.get i hi')
  | cons hτ hτ' hlenτ hsτ hlenυ hsυ ihυ =>
      rename_i T n τs τs' υs υs'
      intro ha
      subst hτ; subst hτ'
      obtain ⟨T_d, hd, hlenT, haτ, haυ⟩ := ha
      simp only [BC.Value.subst]
      refine .cons rfl rfl (by simpa only [List.length_map] using hlenτ) ?_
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
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind, Option.map_none]
      exact .mutBorrowDead rfl rfl (hdead hd) (ihp hdead hlive hvars ha.1)
        (ihc hdead hlive hvars ha.2)
  | mutBorrowLive hτ hτ' hl hp hc ihp ihc =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
      exact .mutBorrowLive rfl rfl (liveNonempty_subst hlive hl) (ihp hdead hlive hvars ha.1)
        (ihc hdead hlive hvars ha.2)
  | shrBorrowDead hτ hτ' hd hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind, Option.map_none]
      exact .shrBorrowDead rfl rfl (hdead hd) (ih hdead hlive hvars ha)
  | shrBorrowLive hτ hτ' hl hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
      exact .shrBorrowLive rfl rfl (liveNonempty_subst hlive hl) (ih hdead hlive hvars ha)
  | mutLoanDead hτ hτ' hd hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind, Option.map_none]
      exact .mutLoanDead rfl rfl (hdead hd) (ih hdead hlive hvars ha)
  | mutLoanLive hτ hτ' hl hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
      exact .mutLoanLive rfl rfl (liveNonempty_subst hlive hl) (ih hdead hlive hvars ha)
  | shrLoanDead hτ hτ' hd hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind, Option.map_none]
      exact .shrLoanDead rfl rfl (hdead hd) (ih hdead hlive hvars ha)
  | shrLoanLive hτ hτ' hl hs ih =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
      exact .shrLoanLive rfl rfl (liveNonempty_subst hlive hl) (ih hdead hlive hvars ha)
  | resLoan hτ hτ' hα hβ hp hc hf ihp ihc ihf =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
      exact .resLoan rfl rfl
        ((congrArg (Option.map σ.lft) hα).trans (endLifetime_subst hdead hlive _))
        ((congrArg (Option.map σ.lft) hβ).trans (endLifetime_subst hdead hlive _))
        (ihp hdead hlive hvars ha.1) (ihc hdead hlive hvars ha.2.1) (ihf hdead hlive hvars ha.2.2)
  | resBorrow hτ hτ' hα hβ hp hf ihp ihf =>
      intro ha
      subst hτ; subst hτ'
      simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
      exact .resBorrow rfl rfl
        ((congrArg (Option.map σ.lft) hα).trans (endLifetime_subst hdead hlive _))
        ((congrArg (Option.map σ.lft) hβ).trans (endLifetime_subst hdead hlive _))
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
  apply endLifetimes_subst hD (fun hd => hm.dead hd) ?_ ?_ h ha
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
