module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyTypeContext

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem pending_subst_back {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {αs : List (Option Lifetime)}
    (hback : ∀ {α}, BC.LftDead Γ (α.map σ.applyLft) → BC.LftDead Ξ α)
    (h : BC.AdtLftPending Γ (αs.map (Option.map σ.applyLft))) :
    BC.AdtLftPending Ξ αs := by
  obtain ⟨i, hi, hd⟩ := h
  have hi' : i < αs.length := by simpa using hi
  rw [List.getElem_map] at hd
  exact ⟨i, hi', hback hd⟩

private theorem endable_all_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {Alpha Beta : Finset Lifetime} {σ : BC.Subst}
    {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.Endable D Δ_d Ξ Alpha → (τ.subst σ).Endable D Δ Γ Beta)
    (he : BC.Values.EndableAll D Δ_d Ξ Alpha τs) :
    BC.Values.EndableAll D Δ Γ Beta (τs.map (BC.Value.subst σ)) := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (List.mem_cons_self ..) he.1,
        ih (fun υ hυ => h υ (List.mem_cons_of_mem _ hυ)) he.2⟩

private theorem endable_selected_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {Alpha Beta : Finset Lifetime} {σ : BC.Subst}
    {τs : List BC.Value} {bs : List Bool}
    (h : ∀ τ ∈ τs, τ.Endable D Δ_d Ξ Alpha → (τ.subst σ).Endable D Δ Γ Beta)
    (he : BC.Values.EndableSel D Δ_d Ξ Alpha τs bs) :
    BC.Values.EndableSel D Δ Γ Beta (τs.map (BC.Value.subst σ)) bs := by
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
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hmk : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (Ξ.killSet Alpha) (Γ.killSet Beta))
    (hback : ∀ {α}, BC.LftDead (Γ.killSet Beta) (α.map σ.applyLft) →
      BC.LftDead (Ξ.killSet Alpha) α)
    (hbound : ∀ x inside, BC.TyVarForget Δ_d x inside → x ∈ B)
    (hforget : ∀ x inside, BC.TyVarForget Δ_d x inside →
      BC.Forgettable D Δ (Γ.killSet Beta) ∅ inside (σ.applyTy x))
    (hvars : ∀ x, (σ.applyTy x).Endable D Δ Γ Beta) :
    ∀ {τ : BC.Value}, τ.ArityOk D → τ.Endable D Δ_d Ξ Alpha →
      (τ.subst σ).Endable D Δ Γ Beta := by
  intro τ
  induction τ using BC.Value.induct with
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
        subtype_subst hD B hmk hbound hforget ha.2 ha.1 (he.1 (hback hd))
  | shrBorrow α τ ih => intro ha he; simp only [BC.Value.subst, BC.Value.Endable]
  | mutLoan α τ ih => simpa only [BC.Value.subst, BC.Value.Endable, BC.Value.ArityOk] using ih
  | shrLoan α τ ih => simpa only [BC.Value.subst, BC.Value.Endable, BC.Value.ArityOk] using ih
  | box τ ih => simpa only [BC.Value.subst, BC.Value.Endable, BC.Value.ArityOk] using ih
  | adt T αs τs ih =>
      intro ha he
      simp only [BC.Value.subst]
      obtain ⟨T_a, hTa, hlen, ha⟩ := ha
      obtain ⟨T_c, hc, hconstraints⟩ := he.1
      obtain ⟨T_d, hd, hselected, hforgotten⟩ := he.2
      refine ⟨⟨T_c, hc, ?_⟩, T_d, hd, ?_, ?_⟩
      · intro hp c hc
        have hs := hm.le (hconstraints (pending_subst_back hback hp) c hc)
        have hmap : αs.map (Option.map σ.applyLft) =
            αs.map (fun α => α.map σ.lft) := by congr 1
        simpa only [BC.TypeDecl.lftArg_map (f := Option.map σ.applyLft) rfl, hmap] using hs
      · exact endable_selected_subst (fun τ hτ => ih τ hτ (ha.mem hτ)) hselected
      · intro hp C hC j hj inside hvar
        have hj' : j < τs.length := by simpa using hj
        have hs := hforgotten (pending_subst_back hback hp) C hC j hj' inside hvar
        have ht := forgettable_subst hD B hmk hbound hforget (ha.get j hj') hs
        simpa only [List.getElem_map, Finset.image_empty] using ht
  | cons T n αs τs υs ihτ ihυ =>
      intro ha he
      simp only [BC.Value.subst]
      obtain ⟨T_d, hd, hlen, hτs, hυs⟩ := ha
      exact endable_all_subst (fun υ hυ => ihυ υ hυ (hυs.mem hυ)) he
  | bot τ ih => intro ha he; simp only [BC.Value.subst, BC.Value.Endable]

/-- The approved empty-seed argument check suffices for actual callee-local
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
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ ∅)
    (hf : ∀ j τ inside, τs[j]? = some τ → f_d.forgetClause j = some inside →
      BC.Forgettable D Δ Γ ∅ inside τ)
    (ha : τ.ArityOk D) (he : τ.Endable D f_d.tyVarCtx Ξ Alpha) :
    (τ.subst σ).Endable D Δ (liftContext Γ Ξ σ.applyLft) (Alpha.image σ.applyLft) := by
  have hctx := liftContext_killSet hσlft hfresh hsig hgroup
  have hmk : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (Ξ.killSet Alpha) ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft)) := by
    rw [hctx]
    exact liftContext_source_morphism hσlft hfresh
      (fun α ha => hgroup.frozen_live (hsig α ha))
  have hback : ∀ {α},
      BC.LftDead ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
        (α.map σ.applyLft) → BC.LftDead (Ξ.killSet Alpha) α := by
    intro α hd
    rw [hctx] at hd
    cases α with
    | none => exact .empty
    | some α =>
        exact .mem (fun hl => hd.not_live ((liftContext_live _ _ _ _).mpr
          (Or.inr ⟨α, hl, rfl⟩)))
  have horder : ∀ c ∈ Γ.constraints,
      BC.LftLe ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
        (some c.shorter) (some c.longer) := by
    rw [hctx]
    exact fun _ hc => liftContext_caller_constraint hc
  apply endable_subst hD f_d.typeVars.toFinset
    (liftContext_source_morphism hσlft hfresh (fun α ha => Ξ.frozenLive (hsig α ha)))
    hmk hback (type_variable_forget_support f_d)
    (callee_type_variable_forgettable hD hσty hw hl hf horder) ?_ ha he
  exact callee_type_variable_endable hσty hfallback (fun τ hτ =>
    type_argument_endable_lift hD (liftContext_endable hσlft hfresh hsig hgroup)
      (hw τ hτ) (hl τ hτ) (heargs τ hτ))

end BorrowCheck.LLBCA.Call

end
