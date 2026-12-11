module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyTypeContext
public import BorrowCheck.LLBCA.Proofs.RenSubst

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

private theorem pending_subst_back {Ξ Γ : BC.LftCtx} {σ : BC.RenSubst}
    {αs : List (Option Lifetime)}
    (hback : ∀ {α : Option Lifetime}, BC.LftDead Γ (α.map σ.lft) → BC.LftDead Ξ α)
    (h : BC.AdtLftPending Γ (αs.map (Option.map σ.lft))) :
    BC.AdtLftPending Ξ αs := by
  obtain ⟨i, hi, hd⟩ := h
  have hi' : i < αs.length := by simpa using hi
  rw [List.getElem_map] at hd
  exact ⟨i, hi', hback hd⟩

private theorem pending_subst_forward {Ξ Γ : BC.LftCtx} {σ : BC.RenSubst}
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
    {Ξ Γ : BC.LftCtx} {Alpha Beta : Finset Lifetime} {σ : BC.RenSubst}
    (hD : D.WellFormed) (B : Finset String)
    (hmk : FrozenForget.LftMorphism (Option.map σ.applyLft)
      (Ξ.kill Alpha) (Γ.kill Beta))
    (hback : ∀ {α : Option Lifetime},
      BC.LftDead (Γ.kill Beta) (α.map σ.lft) → BC.LftDead (Ξ.kill Alpha) α)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hforget : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ (Γ.kill Beta) ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (hvars : ∀ x, (σ.applyTy x).Endable D Δ (Γ.kill Beta)) :
    ∀ {τ : BC.Ty}, τ.WellFormedLayout D Δ_d →
      τ.Endable D Δ_d (Ξ.kill Alpha) → (τ.subst σ).Endable D Δ (Γ.kill Beta) := by
  intro τ ha he
  revert ha
  induction he with
  | lit hv => intro _; subst hv; simp only [BC.Ty.subst]; exact .lit rfl
  | var hv => intro _; subst hv; simpa only [BC.Ty.subst, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy] using hvars _
  | symbolic hv => intro _; subst hv; simp only [BC.Ty.subst]; exact .symbolic rfl
  | bot hv => intro _; subst hv; simp only [BC.Ty.subst]; exact .bot rfl
  | fnPtr hv => intro _; subst hv; simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq]; exact .fnPtr rfl
  | shrBorrow hv =>
      intro _
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, bindFree_map_rename]
      exact .shrBorrow rfl
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro ha
      subst hv
      obtain ⟨-, h₀, h₁⟩ := BC.Ty.WellFormedLayout.ifThenElse_iff.mp ha
      simp only [BC.Ty.subst]
      exact .ifThenElse rfl (ih₀ h₀) (ih₁ h₁)
  | tuple hv _ ih =>
      intro ha
      subst hv
      simp only [BC.Ty.subst]
      refine .tuple rfl (fun i hi => ?_)
      simpa only [List.getElem_map] using
        ih i (by simpa using hi)
          (BC.Ty.WellFormedLayout.tuple_iff.mp ha _ (List.getElem_mem (by simpa using hi)))
  | mutBorrow hv hsub _ ih =>
      intro ha
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, bindFree_map_rename]
      obtain ⟨-, -, hc, -⟩ := BC.Ty.WellFormedLayout.mutBorrow_iff.mp ha
      refine .mutBorrow rfl (fun hd => ?_) (ih hc)
      simpa only [Finset.image_empty] using
        subtype_subst hD B hmk hbound hnamesB hforget hwf hσ hc (hsub (hback hd))
  | mutLoan hv _ ih =>
      intro ha
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, bindFree_map_rename]
      exact .mutLoan rfl (ih (BC.Ty.WellFormedLayout.mutLoan_iff.mp ha).1)
  | shrLoan hv _ ih =>
      intro ha
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, bindFree_map_rename]
      exact .shrLoan rfl (ih (BC.Ty.WellFormedLayout.shrLoan_iff.mp ha).1)
  | box hv _ ih =>
      intro ha
      subst hv
      simp only [BC.Ty.subst]
      exact .box rfl (ih (BC.Ty.WellFormedLayout.box_iff.mp ha))
  | resBorrow hv _ hsub ih =>
      intro ha
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, bindFree_map_rename]
      obtain ⟨-, hp, -, -⟩ := BC.Ty.WellFormedLayout.resBorrow_iff.mp ha
      refine .resBorrow rfl (ih hp) (fun hd => ?_)
      simpa only [Finset.image_empty] using
        subtype_subst hD B hmk hbound hnamesB hforget hwf hσ hp (hsub (hback hd))
  | @resLoan _ α β τ_p τ_c τ_f hv _ _ hsub ihc ihf =>
      intro ha
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, bindFree_map_rename]
      obtain ⟨hpc, -, hp, hc, hf, hα, -⟩ := BC.Ty.WellFormedLayout.resLoan_iff.mp ha
      refine .resLoan rfl (ihc hc) (ihf hf) (fun hd => ?_)
      have hmb : (BC.Ty.mutBorrow (α >>= fun x => pure (BC.LftVar.free x)) τ_p τ_c).WellFormedLayout
          D Δ_d := BC.Ty.WellFormedLayout.mutBorrow_iff.mpr ⟨hpc, hp, hc, hα⟩
      simpa only [Finset.image_empty, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, bindFree_map_rename] using
        subtype_subst hD B hmk hbound hnamesB hforget hwf hσ hmb (hsub (hback hd))
  | cons hv _ ih =>
      intro ha
      subst hv
      obtain ⟨-, -, hυs⟩ := BC.Ty.WellFormedLayout.cons_iff.mp ha
      simp only [BC.Ty.subst]
      refine .cons rfl (fun k hk => ?_)
      simpa only [List.getElem_map] using
        ih k (by simpa using hk) (hυs _ (List.getElem_mem (by simpa using hk)))
  | variants hv _ ih =>
      intro ha
      subst hv
      obtain ⟨-, -, hυs⟩ := BC.Ty.WellFormedLayout.variants_iff.mp ha
      rw [BC.Ty.subst_variants]
      refine .variants rfl (fun n υs h k hk => ?_)
      obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h
      simpa only [List.getElem_map] using
        ih n υs₀ h₀ k (by simpa using hk)
          (hυs υs₀ (BC.Variants.lookup_mem h₀) _ (List.getElem_mem (by simpa using hk)))
  | adtPending hv hd hpend hforg =>
      intro ha
      subst hv
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, map_ofOpt_rename]
      refine .adtPending rfl hd (pending_subst_forward hmk hpend) ?_
      simpa only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, map_ofOpt_rename,
        Finset.image_empty] using
        forgettable_subst hD B hmk hbound hnamesB hforget hwf hσ ha hforg
  | adt hv hd hnp _ ih =>
      intro ha
      subst hv
      obtain ⟨-, hτs, -⟩ := BC.Ty.WellFormedLayout.adt_iff.mp ha
      simp only [BC.Ty.subst, BC.RenSubst.lftVar_subst_eq, map_ofOpt_rename]
      refine .adt rfl hd (fun hp => hnp (pending_subst_back hback hp)) (fun j hj hf => ?_)
      simpa only [List.getElem_map] using
        ih j (by simpa using hj) (by simpa using hf) (hτs _ (List.getElem_mem (by simpa using hj)))

end BorrowCheck.LLBCA.Call

end
