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
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hforget : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ (Γ.killSet Beta) ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (hcallv : ∀ x, BC.TyVarCallable Δ_d x →
      x ∈ Δ_d.names ∧ (σ.applyTy x).Callable D Δ)
    (hvars : ∀ x, (σ.applyTy x).Endable D Δ (Γ.killSet Beta)) :
    ∀ {τ : BC.Value}, τ.WellFormedLayout D Δ_d → τ.WellFormedCS D Δ_d →
      τ.Endable D Δ_d (Ξ.killSet Alpha) → (τ.subst σ).Endable D Δ (Γ.killSet Beta) := by
  intro τ ha hcs he
  revert ha hcs
  induction he with
  | lit hv => intro _ _; subst hv; simp only [BC.Value.subst]; exact .lit rfl
  | var hv => intro _ _; subst hv; simpa only [BC.Value.subst, BC.Subst.applyTy] using hvars _
  | symbolic hv => intro _ _; subst hv; simp only [BC.Value.subst]; exact .symbolic rfl
  | bot hv => intro _ _; subst hv; simp only [BC.Value.subst]; exact .bot rfl
  | fnPtr hv => intro _ _; subst hv; simp only [BC.Value.subst]; exact .fnPtr rfl
  | shrBorrow hv =>
      intro _ _
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      exact .shrBorrow rfl
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro ha hcs
      subst hv
      obtain ⟨-, h₀, h₁⟩ := BC.Value.WellFormedLayout.ifThenElse_iff.mp ha
      obtain ⟨c₀, c₁⟩ := BC.Value.WellFormedCS.ifThenElse_iff.mp hcs
      simp only [BC.Value.subst]
      exact .ifThenElse rfl (ih₀ h₀ c₀) (ih₁ h₁ c₁)
  | tuple hv _ ih =>
      intro ha hcs
      subst hv
      simp only [BC.Value.subst]
      refine .tuple rfl (fun i hi => ?_)
      simpa only [List.getElem_map] using
        ih i (by simpa using hi)
          (BC.Value.WellFormedLayout.tuple_iff.mp ha _ (List.getElem_mem (by simpa using hi)))
          (BC.Value.WellFormedCS.tuple_iff.mp hcs _ (List.getElem_mem (by simpa using hi)))
  | mutBorrow hv hsub _ ih =>
      intro ha hcs
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      obtain ⟨-, -, hc, -⟩ := BC.Value.WellFormedLayout.mutBorrow_iff.mp ha
      have hcc := (BC.Value.WellFormedCS.mutBorrow_iff.mp hcs).2
      refine .mutBorrow rfl (fun hd => ?_) (ih hc hcc)
      simpa only [Finset.image_empty] using
        subtype_subst hD B hmk hbound hnamesB hforget hwf hσ hcallv hc hcc (hsub (hback hd))
  | mutLoan hv _ ih =>
      intro ha hcs
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      exact .mutLoan rfl (ih (BC.Value.WellFormedLayout.mutLoan_iff.mp ha).1
        (BC.Value.WellFormedCS.mutLoan_iff.mp hcs))
  | shrLoan hv _ ih =>
      intro ha hcs
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      exact .shrLoan rfl (ih (BC.Value.WellFormedLayout.shrLoan_iff.mp ha).1
        (BC.Value.WellFormedCS.shrLoan_iff.mp hcs))
  | box hv _ ih =>
      intro ha hcs
      subst hv
      simp only [BC.Value.subst]
      exact .box rfl (ih (BC.Value.WellFormedLayout.box_iff.mp ha)
        (BC.Value.WellFormedCS.box_iff.mp hcs))
  | resBorrow hv _ hsub ih =>
      intro ha hcs
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      obtain ⟨-, hp, -, -⟩ := BC.Value.WellFormedLayout.resBorrow_iff.mp ha
      have hcp := (BC.Value.WellFormedCS.resBorrow_iff.mp hcs).1
      refine .resBorrow rfl (ih hp hcp) (fun hd => ?_)
      simpa only [Finset.image_empty] using
        subtype_subst hD B hmk hbound hnamesB hforget hwf hσ hcallv hp hcp (hsub (hback hd))
  | @resLoan _ α β τ_p τ_c τ_f hv _ _ hsub ihc ihf =>
      intro ha hcs
      subst hv
      simp only [BC.Value.subst, bindFree_map_rename]
      obtain ⟨hpc, -, hp, hc, hf, hα, -⟩ := BC.Value.WellFormedLayout.resLoan_iff.mp ha
      obtain ⟨cp, cc, cf⟩ := BC.Value.WellFormedCS.resLoan_iff.mp hcs
      refine .resLoan rfl (ihc hc cc) (ihf hf cf) (fun hd => ?_)
      have hmb : (BC.Value.mutBorrow (α >>= fun x => pure (BC.LftVar.free x)) τ_p τ_c).WellFormedLayout
          D Δ_d := BC.Value.WellFormedLayout.mutBorrow_iff.mpr ⟨hpc, hp, hc, hα⟩
      simpa only [Finset.image_empty, BC.Value.subst, bindFree_map_rename] using
        subtype_subst hD B hmk hbound hnamesB hforget hwf hσ hcallv hmb
          (BC.Value.WellFormedCS.mutBorrow_iff.mpr ⟨cp, cc⟩) (hsub (hback hd))
  | cons hv _ ih =>
      intro ha hcs
      subst hv
      obtain ⟨-, -, hυs⟩ := BC.Value.WellFormedLayout.cons_iff.mp ha
      simp only [BC.Value.subst]
      refine .cons rfl (fun k hk => ?_)
      simpa only [List.getElem_map] using
        ih k (by simpa using hk) (hυs _ (List.getElem_mem (by simpa using hk)))
          ((BC.Value.WellFormedCS.cons_iff.mp hcs).2 _ (List.getElem_mem (by simpa using hk)))
  | adtPending hv hd hpend hforg =>
      intro ha hcs
      subst hv
      simp only [BC.Value.subst, map_ofOpt_rename]
      refine .adtPending rfl hd (pending_subst_forward hmk hpend) ?_
      simpa only [BC.Value.subst, map_ofOpt_rename, Finset.image_empty] using
        forgettable_subst hD B hmk hbound hnamesB hforget hwf hσ hcallv ha hcs hforg
  | adt hv hd hnp _ ih =>
      intro ha hcs
      subst hv
      obtain ⟨-, hτs, -⟩ := BC.Value.WellFormedLayout.adt_iff.mp ha
      simp only [BC.Value.subst, map_ofOpt_rename]
      refine .adt rfl hd (fun hp => hnp (pending_subst_back hback hp)) (fun j hj hf => ?_)
      simpa only [List.getElem_map] using
        ih j (by simpa using hj) (by simpa using hf) (hτs _ (List.getElem_mem (by simpa using hj)))
          ((BC.Value.WellFormedCS.adt_iff.mp hcs).2 _ (List.getElem_mem (by simpa using hj)))

end BorrowCheck.LLBCA.Call

end
