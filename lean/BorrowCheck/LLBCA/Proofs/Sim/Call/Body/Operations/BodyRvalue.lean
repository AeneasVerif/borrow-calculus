module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyOperand

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem evalRv_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hvalid : ∀ υ : BC.Value, υ.AllValidLifetimes Ξ → (υ.subst σ).AllValidLifetimes Γ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (h : BC.EvalRv D Δ_d Ξ Ω rv τ Ω') (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_d) :
    BC.EvalRv D Δ Γ (substEnv σ Ω) (rv.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
      τ.WellFormed D Δ_d ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ_d := by
  have hL : σ.lft = σ.applyLft := by rfl
  cases h with
  | op he hop =>
      subst he
      obtain ⟨hop', hτ, hout⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      refine ⟨?_, hτ, hout⟩
      simp only [BC.Rvalue.subst]
      exact .op rfl hop'
  | mutBorrow he ha hc hvalidP hb hge hwrite hτ =>
      subst he; subst hτ
      have hwc := envAccess_wellFormed hw ha
      have hwp := (BC.Compat.wellFormed_iff hD hc).mpr hwc
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨?_, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.mutLoan rfl hc)⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        refine .mutBorrow rfl ha' (compat_subst hD hwp.arityOk hc)
          (hvalid _ hvalidP) (hlive _ hb) (hm.le hge) ?_ rfl
        simpa only [BC.Value.subst, Option.map_some, hL] using
          envWrite_subst (σ := σ) hwrite
      · simp only [BC.Value.WellFormed]
        exact ⟨hc, hwp, hwc⟩
  | resBorrow he hτ ha hα hβ hge hpc hpf hpLive hfLive hwrite =>
      subst he; subst hτ
      have hwc := envAccess_wellFormed hw ha
      have hwp := (BC.Compat.wellFormed_iff hD hpc).mpr hwc
      have hwf' := (BC.Compat.wellFormed_iff hD hpf).mp hwp
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨?_, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.resLoan rfl hpc (hpc.symm.trans hpf) (.refl rfl))⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        refine .resBorrow rfl rfl ha' (hlive _ hα) (hlive _ hβ) (hm.le hge)
          (compat_subst hD hwp.arityOk hpc) (compat_subst hD hwp.arityOk hpf)
          (hvalid _ hpLive) (hvalid _ hfLive) ?_
        simpa only [BC.Value.subst, Option.map_some, hL] using
          envWrite_subst (σ := σ) hwrite
      · exact BC.Value.WellFormed.resBorrow_iff.mpr ⟨hpf, hwp, hwf'⟩
  | shrBorrowFresh he ha hb hge hss hvalidC hwrite hτ =>
      subst he; subst hτ
      have hwa := envAccess_wellFormed hw ha
      have hc := hss.toCompat hD hwa
      have hwc := (BC.Compat.wellFormed_iff hD hc).mp hwa
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨?_, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.shrLoan rfl (.refl rfl))⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        refine .shrBorrowFresh rfl ha' (hlive _ hb) (hm.le hge)
          (sharedSubtype_subst hD hm hwa.arityOk hwc.arityOk hss) (hvalid _ hvalidC) ?_ rfl
        simpa only [BC.Value.subst, Option.map_some, hL] using
          envWrite_subst (σ := σ) hwrite
      · simpa only [BC.Value.WellFormed] using hwc
  | shrBorrowBorrow he ha hb hge hproj hss hvalidC hτ hout =>
      subst he; subst hτ; subst hout
      have hwl := envAccess_wellFormed hw ha
      simp only [BC.Value.WellFormed] at hwl
      have hwa := read_wellFormed (access_read hproj) hwl
      have hwc := (BC.Compat.wellFormed_iff hD (hss.toCompat hD hwa)).mp hwa
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa, BC.Value.subst, Option.map_some, hL] at ha'
      have hp' := access_subst hm hlive hproj
      simp only [substCapa] at hp'
      refine ⟨?_, ?_, hw⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        exact .shrBorrowBorrow rfl ha' (hlive _ hb) (hm.le hge) hp'
          (sharedSubtype_subst hD hm hwa.arityOk hwc.arityOk hss) (hvalid _ hvalidC) rfl rfl
      · simpa only [BC.Value.WellFormed] using hwc
  | shrBorrowLoan he ha hb hge hproj hss hvalidC hτ hout =>
      subst he; subst hτ; subst hout
      have hwl := envAccess_wellFormed hw ha
      simp only [BC.Value.WellFormed] at hwl
      have hwa := read_wellFormed (access_read hproj) hwl
      have hwc := (BC.Compat.wellFormed_iff hD (hss.toCompat hD hwa)).mp hwa
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa, BC.Value.subst, Option.map_some, hL] at ha'
      have hp' := access_subst hm hlive hproj
      simp only [substCapa] at hp'
      refine ⟨?_, ?_, hw⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        exact .shrBorrowLoan rfl ha' (hlive _ hb) (hm.le hge) hp'
          (sharedSubtype_subst hD hm hwa.arityOk hwc.arityOk hss) (hvalid _ hvalidC) rfl rfl
      · simpa only [BC.Value.WellFormed] using hwc
  | boolNeg he hop hτ =>
      subst he; subst hτ
      obtain ⟨hop', hτ, hout⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      refine ⟨?_, hτ, hout⟩
      simp only [BC.Rvalue.subst, BC.Value.subst]
      exact .boolNeg rfl (by simpa only [BC.Value.subst] using hop') rfl
  | u32Add he hop₀ hop₁ hτ =>
      subst he; subst hτ
      obtain ⟨hop₀', hτ₀, hw₀⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₀ hw
      obtain ⟨hop₁', hτ₁, hw₁⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₁ hw₀
      refine ⟨?_, hτ₁, hw₁⟩
      simp only [BC.Rvalue.subst, BC.Value.subst]
      exact .u32Add rfl (by simpa only [BC.Value.subst] using hop₀')
        (by simpa only [BC.Value.subst] using hop₁') rfl
  | new he hop hτ =>
      subst he; subst hτ
      obtain ⟨hop', hτ, hout⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      refine ⟨?_, ?_, hout⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst]
        exact .new rfl hop' rfl
      · simpa only [BC.Value.WellFormed] using hτ

end BorrowCheck.LLBCA.Call

end
