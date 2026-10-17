module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyTypeContext

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem bindFree_map_rename (σ : Lifetime → Lifetime) (a : Option Lifetime) :
    (a >>= fun x => pure (BC.LftVar.free x)).map (BC.LftVar.rename σ) =
      (a.map σ >>= fun x => pure (BC.LftVar.free x)) := by
  cases a with
  | none => rfl
  | some a => rfl

theorem map_ofOpt_rename (σ : Lifetime → Lifetime) (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map (fun α => α.map (BC.LftVar.rename σ)) =
      (αs.map (Option.map σ)).map BC.LftVar.ofOpt := by
  simp only [List.map_map]
  exact List.map_congr_left fun a _ => BC.LftVar.map_rename_ofOpt σ a

private theorem pending_subst_back {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {αs : List (Option Lifetime)}
    (hback : ∀ {α : Option Lifetime}, BC.LftDead Γ (α.map σ.lft) → BC.LftDead Ξ α)
    (h : BC.AdtLftPending Γ (αs.map (Option.map σ.lft))) :
    BC.AdtLftPending Ξ αs := by
  obtain ⟨i, hi, hd⟩ := h
  have hi' : i < αs.length := by simpa using hi
  rw [List.getElem_map] at hd
  exact ⟨i, hi', hback hd⟩

private theorem pending_subst_forward {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {αs : List (Option Lifetime)}
    (hmk : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (h : BC.AdtLftPending Ξ αs) :
    BC.AdtLftPending Γ (αs.map (Option.map σ.lft)) := by
  obtain ⟨i, hi, hd⟩ := h
  refine ⟨i, by simpa using hi, ?_⟩
  rw [List.getElem_map]
  exact hmk.dead hd

/-- Total substitution of actual endability. Variable endability is supplied
at this ending set, not postulated at every context or seed set. -/
theorem endable_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {Alpha Beta : Finset Lifetime} {σ : BC.Subst}
    (hD : D.WellFormed) (B : Finset String)
    (hmk : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (Ξ.killSet Alpha) (Γ.killSet Beta))
    (hback : ∀ {α : Option Lifetime},
      BC.LftDead (Γ.killSet Beta) (α.map σ.lft) → BC.LftDead (Ξ.killSet Alpha) α)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hforget : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ (Γ.killSet Beta) ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hvars : ∀ x, (σ.applyTy x).Endable D Δ (Γ.killSet Beta)) :
    ∀ {τ : BC.Value}, τ.ArityOk D → τ.Endable D Δ_d (Ξ.killSet Alpha) →
      (τ.subst σ).Endable D Δ (Γ.killSet Beta) := by
  intro τ ha he
  revert ha
  induction he with
  | lit hv => intro _; subst hv; simp only [BC.Value.subst]; exact .lit rfl
  | var hv => intro _; subst hv; simpa only [BC.Value.subst, BC.Subst.applyTy] using hvars _
  | symbolic hv => intro _; subst hv; simp only [BC.Value.subst]; exact .symbolic rfl
  | bot hv => intro _; subst hv; simp only [BC.Value.subst]; exact .bot rfl
  | fnPtr hv => intro _; subst hv; simp only [BC.Value.subst]; exact .fnPtr rfl
  | shrBorrow hv =>
      intro _
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      exact .shrBorrow rfl
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro ha
      subst hv
      simp only [BC.Value.subst]
      exact .ifThenElse rfl (ih₀ ha.1) (ih₁ ha.2)
  | tuple hv _ ih =>
      intro ha
      subst hv
      simp only [BC.Value.subst]
      refine .tuple rfl (fun i hi => ?_)
      simpa only [List.getElem_map] using
        ih i (by simpa using hi) (ha.mem (List.getElem_mem (by simpa using hi)))
  | mutBorrow hv hsub _ ih =>
      intro ha
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      refine .mutBorrow rfl (fun hd => ?_) (ih ha.2)
      simpa only [Finset.image_empty] using
        subtype_subst hD B hmk hbound hforget hwf ha.2 ha.1 (hsub (hback hd))
  | mutLoan hv _ ih =>
      intro ha
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      exact .mutLoan rfl (ih ha)
  | shrLoan hv _ ih =>
      intro ha
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      exact .shrLoan rfl (ih ha)
  | box hv _ ih =>
      intro ha
      subst hv
      simp only [BC.Value.subst]
      exact .box rfl (ih ha)
  | resBorrow hv _ hsub ih =>
      intro ha
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      refine .resBorrow rfl (ih ha.1) (fun hd => ?_)
      simpa only [Finset.image_empty] using
        subtype_subst hD B hmk hbound hforget hwf ha.1 ha.2 (hsub (hback hd))
  | @resLoan _ α β τ_p τ_c τ_f hv _ _ hsub ihc ihf =>
      intro ha
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      refine .resLoan rfl (ihc ha.2.1) (ihf ha.2.2) (fun hd => ?_)
      have hmb : (BC.Value.mutBorrow (α >>= fun x => pure (BC.LftVar.free x)) τ_p τ_c).ArityOk D :=
        ⟨ha.1, ha.2.1⟩
      have hbot : (BC.Value.bot
          (.mutBorrow (α >>= fun x => pure (BC.LftVar.free x)) τ_p τ_c)).ArityOk D := hmb
      simpa only [Finset.image_empty, BC.Value.subst, bindFree_map_rename] using
        subtype_subst hD B hmk hbound hforget hwf hmb hbot (hsub (hback hd))
  | cons hv _ ih =>
      intro ha
      subst hv
      obtain ⟨T_d, hd, hlen, hτs, hυs⟩ := ha
      simp only [BC.Value.subst]
      refine .cons rfl (fun k hk => ?_)
      simpa only [List.getElem_map] using
        ih k (by simpa using hk) (hυs.mem (List.getElem_mem (by simpa using hk)))
  | adtPending hv hd hpend hforg =>
      intro ha
      subst hv
      simp only [BC.Value.subst, map_ofOpt_rename]
      refine .adtPending rfl hd (pending_subst_forward hmk hpend) ?_
      simpa only [BC.Value.subst, map_ofOpt_rename, Finset.image_empty] using
        forgettable_subst hD B hmk hbound hforget hwf ha hforg
  | adt hv hd hnp _ ih =>
      intro ha
      subst hv
      obtain ⟨T_a, hTa, hlen, hτs⟩ := ha
      simp only [BC.Value.subst, map_ofOpt_rename]
      refine .adt rfl hd (fun hp => hnp (pending_subst_back hback hp)) (fun j hj hf => ?_)
      simpa only [List.getElem_map] using
        ih j (by simpa using hj) (by simpa using hf) (hτs.mem (List.getElem_mem (by simpa using hj)))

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
  have hback : ∀ {α : Option Lifetime},
      BC.LftDead ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
        (α.map σ.lft) → BC.LftDead (Ξ.killSet Alpha) α := by
    intro α hd
    rw [hctx] at hd
    rcases α with _ | α
    · exact .empty
    · exact .mem (fun hl => hd.not_live ((liftContext_live _ _ _ _).mpr
        (Or.inr ⟨α, hl, rfl⟩)))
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
