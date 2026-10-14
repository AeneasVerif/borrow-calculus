module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyTypeContext

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem pending_subst_back {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {αs : List (Option BC.LftVar)}
    (hback : ∀ {α : Option BC.LftVar}, BC.LftDead Γ (α.map (BC.LftVar.rename σ.lft)) →
      BC.LftDead Ξ α)
    (h : BC.AdtLftPending Γ (αs.map (fun α => α.map (BC.LftVar.rename σ.lft)))) :
    BC.AdtLftPending Ξ αs := by
  obtain ⟨i, hi, hd⟩ := h
  have hi' : i < αs.length := by simpa using hi
  rw [List.getElem_map] at hd
  exact ⟨i, hi', hback hd⟩

private theorem endable_all_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.Endable D Δ_d Ξ → (τ.subst σ).Endable D Δ Γ)
    (he : BC.Values.EndableAll D Δ_d Ξ τs) :
    BC.Values.EndableAll D Δ Γ (τs.map (BC.Value.subst σ)) := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (List.mem_cons_self ..) he.1,
        ih (fun υ hυ => h υ (List.mem_cons_of_mem _ hυ)) he.2⟩

private theorem endable_selected_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {τs : List BC.Value} {bs : List Bool}
    (h : ∀ τ ∈ τs, τ.Endable D Δ_d Ξ → (τ.subst σ).Endable D Δ Γ)
    (he : BC.Values.EndableSel D Δ_d Ξ τs bs) :
    BC.Values.EndableSel D Δ Γ (τs.map (BC.Value.subst σ)) bs := by
  induction τs generalizing bs with
  | nil => trivial
  | cons τ τs ih =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun hb => h τ (List.mem_cons_self ..) (he.1 hb),
            ih (fun υ hυ => h υ (List.mem_cons_of_mem _ hυ)) he.2⟩

/-- Total substitution of actual endability. Variable endability is supplied
at this ending set, not postulated at every context or seed set. -/
theorem endable_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {Alpha Beta : Finset Lifetime} {σ : BC.Subst}
    (hD : D.WellFormed) (B : Finset String)
    (hmk : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (Ξ.killSet Alpha) (Γ.killSet Beta))
    (hback : ∀ {α : Option BC.LftVar},
      BC.LftDead (Γ.killSet Beta) (α.map (BC.LftVar.rename σ.lft)) →
      BC.LftDead (Ξ.killSet Alpha) α)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hforget : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ (Γ.killSet Beta) ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hvars : ∀ x, (σ.applyTy x).Endable D Δ (Γ.killSet Beta)) :
    ∀ {τ : BC.Value}, τ.ArityOk D → τ.Endable D Δ_d (Ξ.killSet Alpha) →
      (τ.subst σ).Endable D Δ (Γ.killSet Beta) := by
  intro τ
  induction τ using BC.Value.induct with
  | symbolic s l => intro ha he; simp only [BC.Value.subst, BC.Value.Endable]
  | ifThenElse s left right ihl ihr =>
      intro ha he
      simp only [BC.Value.subst]
      exact ⟨ihl ha.1 he.1, ihr ha.2 he.2⟩
  | lit l => intro ha he; simp only [BC.Value.subst, BC.Value.Endable]
  | var a => intro ha he; simpa only [BC.Value.subst, BC.Subst.applyTy] using hvars a
  | tuple τs ih =>
      intro ha he
      simp only [BC.Value.subst]
      exact endable_all_subst (fun τ hτ => ih τ hτ (ha.mem hτ)) he
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro ha he
      simp only [BC.Value.subst]
      refine ⟨?_, ihc ha.2 he.2⟩
      intro hd
      simpa only [Finset.image_empty] using
        subtype_subst hD B hmk hbound hforget hwf ha.2 ha.1 (he.1 (hback hd))
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro ha he
      simp only [BC.Value.subst]
      refine ⟨ihc ha.2.1 he.1, ihf ha.2.2 he.2.1, ?_⟩
      intro hd
      have hmb : (BC.Value.mutBorrow α τ_p τ_c).ArityOk D := ⟨ha.1, ha.2.1⟩
      have hbot : (BC.Value.bot (.mutBorrow α τ_p τ_c)).ArityOk D := hmb
      simpa only [Finset.image_empty, BC.Value.subst] using
        subtype_subst hD B hmk hbound hforget hwf hmb hbot (he.2.2 (hback hd))
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro ha he
      simp only [BC.Value.subst]
      refine ⟨ihp ha.1 he.1, ?_⟩
      intro hd
      simpa only [Finset.image_empty] using
        subtype_subst hD B hmk hbound hforget hwf ha.1 ha.2 (he.2 (hback hd))
  | shrBorrow α τ ih => intro ha he; simp only [BC.Value.subst, BC.Value.Endable]
  | mutLoan α τ ih => simpa only [BC.Value.subst, BC.Value.Endable, BC.Value.ArityOk] using ih
  | shrLoan α τ ih => simpa only [BC.Value.subst, BC.Value.Endable, BC.Value.ArityOk] using ih
  | box τ ih => simpa only [BC.Value.subst, BC.Value.Endable, BC.Value.ArityOk] using ih
  | adt T αs τs ih =>
      intro ha he
      simp only [BC.Value.subst]
      obtain ⟨T_d, hd, he⟩ := he
      refine ⟨T_d, hd, ?_⟩
      by_cases hp : BC.AdtLftPending (Γ.killSet Beta)
          (αs.map (fun α => α.map (BC.LftVar.rename σ.lft)))
      · rw [if_pos hp]
        rw [if_pos (pending_subst_back hback hp)] at he
        simpa only [BC.Value.subst, Finset.image_empty] using
          forgettable_subst hD B hmk hbound hforget hwf ha he
      · rw [if_neg hp]
        have hp' : ¬ BC.AdtLftPending (Ξ.killSet Alpha) αs := by
          rintro ⟨i, hi, hd⟩
          apply hp
          refine ⟨i, by simpa using hi, ?_⟩
          rw [List.getElem_map]
          have hd' := hmk.dead hd
          rw [BC.LftVar.mapFree_map] at hd'
          exact hd'
        rw [if_neg hp'] at he
        obtain ⟨T_a, hTa, hlen, ha⟩ := ha
        exact endable_selected_subst (fun τ hτ => ih τ hτ (ha.mem hτ)) he
  | cons T n τs υs ihτ ihυ =>
      intro ha he
      simp only [BC.Value.subst]
      obtain ⟨T_d, hd, hlen, hτs, hυs⟩ := ha
      exact endable_all_subst (fun υ hυ => ihυ υ hυ (hυs.mem hυ)) he
  | bot τ ih => intro ha he; simp only [BC.Value.subst, BC.Value.Endable]
  | fnPtr n C τs τ ihs ih => intro ha he; simp only [BC.Value.subst, BC.Value.Endable]

/-- The caller-context argument check suffices for actual callee-local
ending. All morphism, variable and guard obligations come from the call site. -/
theorem callee_endable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {Ω : Env}
    {Alpha : Finset Lifetime} {τ : BC.Value}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs Ω)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hgroup : BC.EndableLifetimeCtx Ξ Alpha)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (ha : τ.ArityOk D) (he : τ.Endable D f_d.tyVarCtx (Ξ.killSet Alpha)) :
    (τ.subst σ).Endable D Δ ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft)) := by
  have hctx := liftContext_killSet hσlft hfresh hsig hgroup
  have hmk : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (Ξ.killSet Alpha) ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft)) := by
    rw [hctx]
    exact liftContext_source_morphism hσlft hfresh
      (fun α ha => hgroup.frozen_live (hsig α ha))
  have hback : ∀ {α : Option BC.LftVar},
      BC.LftDead ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
        (α.map (BC.LftVar.rename σ.lft)) → BC.LftDead (Ξ.killSet Alpha) α := by
    intro α hd
    rw [hctx] at hd
    rcases α with _ | (α | b)
    · exact .empty
    · exact .mem (fun hl => hd.not_live ((liftContext_live _ _ _ _).mpr
        (Or.inr ⟨α, hl, rfl⟩)))
    · cases hd
  have horder : ∀ c ∈ Γ.constraints,
      BC.LftLe ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
        (some c.shorter) (some c.longer) := by
    rw [hctx]
    exact fun _ hc => liftContext_caller_constraint hc
  apply endable_subst hD f_d.typeVars.toFinset
    hmk hback (type_variable_forget_support f_d)
    (callee_type_variable_forgettable hD hσty hw hl hf horder)
    (callee_type_variable_wellFormed hσty hw) ?_ ha he
  exact callee_type_variable_endable hσty hfallback (fun τ hτ =>
    type_argument_endable_lift hD (liftContext_endable hσlft hfresh hsig hgroup)
      (hw τ hτ) (hl τ hτ) (heargs τ hτ))

end BorrowCheck.LLBCA.Call

end
