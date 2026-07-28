import BorrowCheck.LLBCA.Proofs.Retarget
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Copy

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

set_option maxHeartbeats 1000000 in
private theorem BC.Subtype.retargetValueAux {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ')
    (fuel : Nat) (hsize : sizeOf τ' < fuel) :
    ∀ {Λ : Finset LoanId} {v : Value},
      ToBC v τ →
      Value.AllLive Γ v →
      WellTyped Γ v →
      v.VmlLinked Γ →
      v.VmlTyped Γ →
      v.MutLoanLinked Γ →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.Retargets Γ Λ v τ' := by
  intro Λ v hto hal hwt hlink hvml hmut hvalid hal'
  cases hsub with
  | refl he =>
      subst he
      simpa [hto.toBC_eq] using
        (Value.RetargetResult.refl (Λ := Λ)
          hal hwt hlink hvml hmut).toRetargets
  | bot hv ht hforget hc =>
      subst hv; subst ht
      exact (Value.RetargetResult.toBot (Λ := Λ) hal hwt hlink hvml hmut
        ⟨_, hto, hforget⟩
        ⟨_, hto, BC.Subtype.bot rfl rfl hforget hc⟩).toRetargets
  | mutBorrowDeadRight ht hdead _ _ =>
      subst ht
      exact absurd hal'.1 (lftDead_not_live hΓ hdead)
  | shrBorrowDeadRight ht hdead _ _ =>
      subst ht
      exact absurd hal'.1 (lftDead_not_live hΓ hdead)
  | mutLoanDeadLeft hv ht hdead hinner =>
      subst hv
      rcases toBC_mutLoan_inv hto with ⟨_, _, _, hveq⟩ | ⟨_, hveq⟩
      · subst hveq
        exact absurd hal.2.1 (lftDead_not_live hΓ hdead)
      · rcases hveq with ⟨_, _, hveq⟩
        subst hveq
        exact absurd hal.2.1 (lftDead_not_live hΓ hdead)
  | shrLoanDeadLeft hv ht hdead hinner =>
      subst hv
      obtain ⟨_, _, hveq, _⟩ := toBC_shrLoan_inv hto
      subst hveq
      exact absurd hal.1 (lftDead_not_live hΓ hdead)
  | @mutLoanRight _ _ _ α τ τ' hv ht hinner =>
      subst hv; subst ht
      exact (Value.RetargetResult.mutLoanRightSame (Λ := Λ)
        hal hwt hlink hvml hmut hal'.1 hal'.2
        ⟨_, hto, hinner⟩).toRetargets
  | @shrBorrow _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, P, hveq⟩ := toBC_shrBorrow_inv hto
      subst hveq
      exact (Value.RetargetResult.shrBorrow (Λ := Λ)
        hle hinner hal'.1 hal'.2).toRetargets
  | @mutLoan _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α_s, τ_s, hveq⟩ | ⟨α_s, v_inner, τ_s, hveq⟩
      · subst hveq
        obtain ⟨hle_s, hreg, hshared⟩ := hmut (Read.base rfl rfl)
        obtain ⟨τ'_s, heq, htarget, hshared', hal_s', hfields_s'⟩ :=
          retargetSharedFuture hΓ.2 hinner hreg hshared
        exact (Value.RetargetResult.mutLoan (Λ := Λ)
          hle_s hle heq htarget hshared' hinner
          hal.1 hal'.1 (hal_s' hal.2.2.1 hal'.2) hal'.2).toRetargets
      · subst hveq
        obtain ⟨hle_s, hreg, hshared⟩ := hlink (Read.base rfl rfl)
        obtain ⟨τ'_s, heq, htarget, hshared', hal_s', hfields_s'⟩ :=
          retargetSharedFuture hΓ.2 hinner hreg hshared
        have hty : HasType Γ v_inner τ' := by
          obtain ⟨τ_v, hto_v, hsub_v⟩ := hvml (Read.base rfl rfl)
          exact ⟨τ_v, hto_v, BC.Subtype.trans hsub_v hinner⟩
        exact (Value.RetargetResult.virtualMutLoanSame (Λ := Λ)
          hal.2.2.1 (WellTyped.of_virtualMutLoan hwt)
          (Value.VmlLinked.of_virtualMutLoan hlink)
          (Value.VmlTyped.of_virtualMutLoan hvml)
          (by
            intro Q k γ_s γ σ_s σ_f hr
            exact hmut (Read.virtualMutLoan rfl rfl hr))
          hle_s hle heq htarget hshared' hinner
          hal.1 hal'.1 (hal_s' hal.2.2.2.1 hal'.2) hal'.2 hty).toRetargets
  | box hv ht hinner =>
      subst hv; subst ht
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.box.sizeOf_spec]; omega)
          hto_inner hal (WellTyped.of_box hwt)
          (Value.VmlLinked.of_box hlink)
          (Value.VmlTyped.of_box hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.derefBox rfl rfl hr))
          hvalid hal'
      exact (Value.RetargetResult.box
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellTyped := hwt_t, vmlLinked := hlink_t,
          vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }).toRetargets
  | @shrLoan _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, v_inner, hveq, hto_inner⟩ := toBC_shrLoan_inv hto
      subst hveq
      have hvalid_inner : v_inner.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_shrLoan]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.shrLoan.sizeOf_spec]; omega)
          hto_inner hal.2 (WellTyped.of_shrLoan hwt)
          (Value.VmlLinked.of_shrLoan hlink)
          (Value.VmlTyped.of_shrLoan hvml)
          (by
            intro Q k α_s γ τ_s τ_f hr
            exact hmut (Read.shrLoan rfl rfl hr))
          hvalid_inner hal'.2
      exact (Value.RetargetResult.shrLoan
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellTyped := hwt_t, vmlLinked := hlink_t,
          vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }
        hle hal'.1).toRetargets
  | pair hv ht h₁ h₂ =>
      subst hv; subst ht
      obtain ⟨v₁, v₂, hveq, hto₁, hto₂⟩ := toBC_pair_inv hto
      subst hveq
      obtain ⟨hwt₁, hwt₂⟩ := WellTyped.of_pair hwt
      have hvalid₁ : v₁.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hk))
      obtain ⟨target₁, hsub₁, hto_t₁, hal_t₁, hwt_t₁,
          hlink_t₁, hvml_t₁, hmut_t₁⟩ :=
        BC.Subtype.retargetValueAux hΓ h₁ (fuel - 1)
          (by simp_all [BC.Value.pair.sizeOf_spec]; omega)
          hto₁ hal.1 hwt₁ (Value.VmlLinked.of_pair_fst hlink)
          (Value.VmlTyped.of_pair_fst hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldFst rfl rfl hr))
          hvalid₁ hal'.1
      have hvalid₂ : v₂.loanSet ⊆ Λ ∪ target₁.loanSet := by
        intro k hk
        exact Finset.mem_union.mpr (Or.inl
          (hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hk))))
      obtain ⟨target₂, hsub₂, hto_t₂, hal_t₂, hwt_t₂,
          hlink_t₂, hvml_t₂, hmut_t₂⟩ :=
        BC.Subtype.retargetValueAux hΓ h₂ (fuel - 1)
          (by simp_all [BC.Value.pair.sizeOf_spec]; omega)
          hto₂ hal.2 hwt₂ (Value.VmlLinked.of_pair_snd hlink)
          (Value.VmlTyped.of_pair_snd hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldSnd rfl rfl hr))
          hvalid₂ hal'.2
      exact (Value.RetargetResult.pair
        { target := target₁, sub := hsub₁, toBC := hto_t₁,
          allLive := hal_t₁, wellTyped := hwt_t₁, vmlLinked := hlink_t₁,
          vmlTyped := hvml_t₁,
          mutLoanLinked := hmut_t₁ }
        { target := target₂, sub := hsub₂, toBC := hto_t₂,
          allLive := hal_t₂, wellTyped := hwt_t₂, vmlLinked := hlink_t₂,
          vmlTyped := hvml_t₂,
          mutLoanLinked := hmut_t₂ }).toRetargets
  | @shrLoanRight _ _ _ α τ τ' hv ht hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, hfresh⟩ := exists_freshLoanSet Λ
      have hvalid' : v.loanSet ⊆ insert ℓ Λ :=
        Finset.Subset.trans hvalid (Finset.subset_insert _ _)
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.shrLoan.sizeOf_spec]; omega)
          hto hal hwt hlink hvml hmut hvalid' hal'.2
      exact (Value.RetargetResult.shrLoanRight
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellTyped := hwt_t, vmlLinked := hlink_t,
          vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }
        hfresh hal'.1).toRetargets
  | @mutBorrow _ _ _ α β τ_p τ'_p τ_c τ'_c
      hv ht hle hpromise hcurrent =>
      subst hv; subst ht
      obtain ⟨ℓ, v_cur, hveq, hto_cur⟩ := toBC_mutBorrow_inv hto
      subst hveq
      obtain ⟨τ_wt, hty_cur, hcompat_cur, hwt_cur⟩ :=
        WellTyped.mutBorrow_info hwt
      obtain ⟨τ_actual, hto_actual, hsub_actual⟩ := hty_cur
      have hactual : τ_actual = τ_c := ToBC.det hto_actual hto_cur
      subst hactual
      have hvalid_cur : v_cur.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_mutBorrow]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hcurrent (fuel - 1)
          (by simp_all [BC.Value.mutBorrow.sizeOf_spec]; omega)
          hto_cur hal.2.2 hwt_cur
          (Value.VmlLinked.of_mutBorrow hlink)
          (Value.VmlTyped.of_mutBorrow hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.derefMutBorrow rfl rfl hr))
          hvalid_cur hal'.2.2
      have hcompat_target : BC.Compat τ'_c τ'_p := by
        exact BC.Compat.trans
          (BC.Compat.symm (BC.Subtype.toCompat hcurrent))
          (BC.Compat.trans (BC.Subtype.toCompat hsub_actual)
            (BC.Compat.trans hcompat_cur
              (BC.Compat.symm (BC.Subtype.toCompat hpromise))))
      exact (Value.RetargetResult.mutBorrow
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellTyped := hwt_t, vmlLinked := hlink_t,
          vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }
        hle hpromise hal'.1 hal'.2.1 hcompat_target).toRetargets
termination_by fuel
decreasing_by
  repeat' exact Nat.sub_lt_self (by decide) (Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt hsize))

theorem BC.Subtype.retargetValue {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ') :
    ∀ {Λ : Finset LoanId} {v : Value},
      ToBC v τ →
      Value.AllLive Γ v →
      WellTyped Γ v →
      v.VmlLinked Γ →
      v.VmlTyped Γ →
      v.MutLoanLinked Γ →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.Retargets Γ Λ v τ' :=
  BC.Subtype.retargetValueAux hΓ hsub (sizeOf τ' + 1)
    (Nat.lt_succ_self _)

set_option maxHeartbeats 1000000 in
/-- Liveness-free retargeting completeness for intermediate reorganization states. -/
private theorem BC.Subtype.retargetValueCoreAux {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ')
    (fuel : Nat) (hsize : sizeOf τ' < fuel) :
    ∀ {Λ : Finset LoanId} {v : Value},
      ToBC v τ →
      Value.FieldsLive Γ v →
      WellTyped Γ v →
      v.VmlLinked Γ →
      v.VmlTyped Γ →
      v.MutLoanLinked Γ →
      v.loanSet ⊆ Λ →
      BCValueFieldsLive Γ τ' →
      Value.CoreRetargets Γ Λ v τ' := by
  intro Λ v hto hal hwt hlink hvml hmut hvalid hal'
  cases hsub with
  | refl he =>
      subst he
      exact ⟨v, Subtype.refl rfl, hto, hal, hwt, hlink, hvml, hmut⟩
  | bot hv ht hforget hc =>
      subst hv; subst ht
      have hforget' : Forgettable Γ none v := ⟨_, hto, hforget⟩
      have hwt' : WellTyped Γ (.bot (some v) _) :=
        WellTyped.bot rfl (by
          intro w hw
          simp only [Option.mem_def] at hw
          injection hw with hw
          subst w
          exact hforget') (by
          intro w hw
          simp only [Option.mem_def] at hw
          injection hw with hw
          subst w
          exact ⟨_, hto, BC.Compat.symm hc⟩) (by
          intro w hw
          simp only [Option.mem_def] at hw
          injection hw with hw
          subst w
          exact hwt)
      exact ⟨.bot (some v) _, Subtype.bot rfl rfl
        (Subtype.refl rfl) hforget' hto (BC.Compat.symm hc),
        ToBC.bot rfl rfl, hal, hwt',
        Value.VmlLinked.bot hlink, Value.VmlTyped.bot hvml, by
          intro P ℓ α_s α τ_s τ_f hread
          cases hread with
          | bot hv _ hr =>
              injection hv with h _
              injection h with h
              subst h
              exact hmut hr
          | _ => simp_all⟩
  | mutBorrowDeadRight ht hdead _ _ =>
      subst ht
      exact absurd hal'.1 (lftDead_not_live hΓ hdead)
  | shrBorrowDeadRight ht hdead _ _ =>
      subst ht
      exact absurd hal' (lftDead_not_live hΓ hdead)
  | mutLoanDeadLeft hv ht hdead hinner =>
      subst hv
      rcases toBC_mutLoan_inv hto with ⟨_, _, _, hveq⟩ | ⟨_, hveq⟩
      · subst hveq
        exact absurd hal.2 (lftDead_not_live hΓ hdead)
      · rcases hveq with ⟨_, _, hveq⟩
        subst hveq
        exact absurd hal.2.1 (lftDead_not_live hΓ hdead)
  | shrLoanDeadLeft hv ht hdead hinner =>
      subst hv
      obtain ⟨_, _, hveq, _⟩ := toBC_shrLoan_inv hto
      subst hveq
      exact absurd hal.1 (lftDead_not_live hΓ hdead)
  | @mutLoanRight _ _ _ α τ τ' hv ht hinner =>
      subst hv; subst ht
      have hty : HasType Γ v τ' := ⟨_, hto, hinner⟩
      refine ⟨.virtualMutLoan α α v τ' τ', ?_,
        ToBC.virtualMutLoan rfl rfl,
        ⟨hal', hal', hal⟩,
        WellTyped.virtualMutLoan rfl hwt,
        Value.VmlLinked.virtualMutLoan hlink (BC.LftLe.refl rfl)
          (BC.Subtype.refl rfl) (BC.SharedSubtype.refl rfl),
        Value.VmlTyped.virtualMutLoan hvml hty, ?_⟩
      · exact Subtype.mutLoanRight rfl rfl (BC.LftLe.refl rfl)
          (BC.Subtype.refl rfl) (BC.SharedSubtype.refl rfl)
          (Subtype.refl rfl) hty
      · intro Q ℓ α_s β τ_s τ_f hread
        cases hread with
        | virtualMutLoan hv _ hr =>
            injection hv with _ _ ev _ _
            subst ev
            exact hmut hr
        | _ => simp_all
  | @shrBorrow _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, P, hveq⟩ := toBC_shrBorrow_inv hto
      subst hveq
      exact ⟨.shrBorrow ℓ P β τ', Subtype.shrBorrow rfl rfl hle hinner,
        ToBC.shrBorrow rfl rfl, hal', WellTyped.shrBorrow rfl,
        Value.VmlLinked.shrBorrow, Value.VmlTyped.shrBorrow, by
          intro Q k α_s α τ_s τ_f hread
          cases hread <;> simp_all⟩
  | @mutLoan _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α_s, τ_s, hveq⟩ | ⟨α_s, v_inner, τ_s, hveq⟩
      · subst hveq
        obtain ⟨hle_s, hreg, hshared⟩ := hmut (Read.base rfl rfl)
        obtain ⟨τ'_s, heq, htarget, hshared', _, _⟩ :=
          retargetSharedFuture hΓ.2 hinner hreg hshared
        refine ⟨.mutLoan ℓ α_s β τ'_s τ',
          Subtype.mutLoan rfl rfl hle heq htarget hinner,
          ToBC.mutLoan rfl rfl, ⟨hal.1, hal'⟩,
          WellTyped.mutLoan rfl, Value.VmlLinked.mutLoan,
          Value.VmlTyped.mutLoan, ?_⟩
        · intro Q k γ_s γ σ_s σ_f hread
          cases hread with
          | base hQ hv =>
              injection hv
              subst_vars
              exact ⟨BC.LftLe.trans hle_s hle, htarget, hshared'⟩
          | _ => simp_all
      · subst hveq
        obtain ⟨hle_s, hreg, hshared⟩ := hlink (Read.base rfl rfl)
        obtain ⟨τ'_s, heq, htarget, hshared', _, _⟩ :=
          retargetSharedFuture hΓ.2 hinner hreg hshared
        have hty : HasType Γ v_inner τ' := by
          obtain ⟨τ_v, hto_v, hsub_v⟩ := hvml (Read.base rfl rfl)
          exact ⟨τ_v, hto_v, BC.Subtype.trans hsub_v hinner⟩
        refine ⟨.virtualMutLoan α_s β v_inner τ'_s τ',
          Subtype.virtualMutLoan rfl rfl hle heq htarget hshared'
            hinner (Subtype.refl rfl) hty,
          ToBC.virtualMutLoan rfl rfl, ⟨hal.1, hal', hal.2.2⟩,
          WellTyped.virtualMutLoan rfl (WellTyped.of_virtualMutLoan hwt),
          Value.VmlLinked.virtualMutLoan
            (Value.VmlLinked.of_virtualMutLoan hlink)
            (BC.LftLe.trans hle_s hle) htarget hshared',
          Value.VmlTyped.virtualMutLoan
            (Value.VmlTyped.of_virtualMutLoan hvml) hty, ?_⟩
        · intro Q k γ_s γ σ_s σ_f hread
          cases hread with
          | virtualMutLoan hv _ hr =>
              injection hv with _ _ ev _ _
              subst ev
              exact hmut (Read.virtualMutLoan rfl rfl hr)
          | _ => simp_all
  | box hv ht hinner =>
      subst hv; subst ht
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t,
          hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.box.sizeOf_spec]; omega)
          hto_inner hal (WellTyped.of_box hwt)
          (Value.VmlLinked.of_box hlink)
          (Value.VmlTyped.of_box hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.derefBox rfl rfl hr))
          hvalid
          hal'
      exact ⟨.box target, Subtype.box rfl rfl hsub_t,
        ToBC.box rfl hto_t rfl, hal_t, WellTyped.box rfl hwt_t,
        Value.VmlLinked.box hlink_t, Value.VmlTyped.box hvml_t, by
          intro Q k α_s α τ_s τ_f hread
          cases hread with
          | derefBox hv _ hr =>
              injection hv with ev
              subst ev
              exact hmut_t hr
          | _ => simp_all⟩
  | @shrLoan _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, v_inner, hveq, hto_inner⟩ := toBC_shrLoan_inv hto
      subst hveq
      have hvalid_inner : v_inner.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_shrLoan]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t,
          hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.shrLoan.sizeOf_spec]; omega)
          hto_inner hal.2 (WellTyped.of_shrLoan hwt)
          (Value.VmlLinked.of_shrLoan hlink)
          (Value.VmlTyped.of_shrLoan hvml)
          (by
            intro Q k α_s γ τ_s τ_f hr
            exact hmut (Read.shrLoan rfl rfl hr))
          hvalid_inner
          hal'.2
      exact ⟨.shrLoan ℓ β target, Subtype.shrLoan rfl rfl hle hsub_t,
        ToBC.shrLoan rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
        WellTyped.shrLoan rfl hwt_t,
        Value.VmlLinked.shrLoan hlink_t, Value.VmlTyped.shrLoan hvml_t, by
          intro Q k α_s γ τ_s τ_f hread
          cases hread with
          | shrLoan hv _ hr =>
              injection hv with _ _ ev
              subst ev
              exact hmut_t hr
          | _ => simp_all⟩
  | pair hv ht h₁ h₂ =>
      subst hv; subst ht
      obtain ⟨v₁, v₂, hveq, hto₁, hto₂⟩ := toBC_pair_inv hto
      subst hveq
      obtain ⟨hwt₁, hwt₂⟩ := WellTyped.of_pair hwt
      have hvalid₁ : v₁.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hk))
      obtain ⟨target₁, hsub₁, hto_t₁, hal_t₁, hwt_t₁, hlink_t₁,
          hvml_t₁, hmut_t₁⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ h₁ (fuel - 1)
          (by simp_all [BC.Value.pair.sizeOf_spec]; omega)
          hto₁ hal.1 hwt₁ (Value.VmlLinked.of_pair_fst hlink)
          (Value.VmlTyped.of_pair_fst hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldFst rfl rfl hr))
          hvalid₁
          hal'.1
      have hvalid₂ : v₂.loanSet ⊆ Λ ∪ target₁.loanSet := by
        intro k hk
        exact Finset.mem_union.mpr (Or.inl
          (hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hk))))
      obtain ⟨target₂, hsub₂, hto_t₂, hal_t₂, hwt_t₂, hlink_t₂,
          hvml_t₂, hmut_t₂⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ h₂ (fuel - 1)
          (by simp_all [BC.Value.pair.sizeOf_spec]; omega)
          hto₂ hal.2 hwt₂ (Value.VmlLinked.of_pair_snd hlink)
          (Value.VmlTyped.of_pair_snd hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldSnd rfl rfl hr))
          hvalid₂
          hal'.2
      exact ⟨.pair target₁ target₂, Subtype.pair rfl rfl hsub₁ hsub₂,
        ToBC.pair rfl rfl hto_t₁ hto_t₂, ⟨hal_t₁, hal_t₂⟩,
        WellTyped.pair rfl hwt_t₁ hwt_t₂,
        Value.VmlLinked.pair hlink_t₁ hlink_t₂,
        Value.VmlTyped.pair hvml_t₁ hvml_t₂, by
          intro Q k α_s α τ_s τ_f hread
          cases hread with
          | fieldFst hv _ hr =>
              injection hv with ev₁ ev₂
              subst ev₁
              exact hmut_t₁ hr
          | fieldSnd hv _ hr =>
              injection hv with ev₁ ev₂
              subst ev₂
              exact hmut_t₂ hr
          | _ => simp_all⟩
  | @shrLoanRight _ _ _ α τ τ' hv ht hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, hfresh⟩ := exists_freshLoanSet Λ
      have hvalid' : v.loanSet ⊆ insert ℓ Λ :=
        Finset.Subset.trans hvalid (Finset.subset_insert _ _)
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t,
          hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.shrLoan.sizeOf_spec]; omega)
          hto hal hwt hlink hvml hmut hvalid' hal'.2
      exact ⟨.shrLoan ℓ α target,
        Subtype.shrLoanRight rfl rfl hfresh hsub_t,
        ToBC.shrLoan rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
        WellTyped.shrLoan rfl hwt_t,
        Value.VmlLinked.shrLoan hlink_t, Value.VmlTyped.shrLoan hvml_t, by
          intro Q k α_s β τ_s τ_f hread
          cases hread with
          | shrLoan hv _ hr =>
              injection hv with _ _ ev
              subst ev
              exact hmut_t hr
          | _ => simp_all⟩
  | @mutBorrow _ _ _ α β τ_p τ'_p τ_c τ'_c
      hv ht hle hpromise hcurrent =>
      subst hv; subst ht
      obtain ⟨ℓ, v_cur, hveq, hto_cur⟩ := toBC_mutBorrow_inv hto
      subst hveq
      obtain ⟨τ_wt, hty_cur, hcompat_cur, hwt_cur⟩ :=
        WellTyped.mutBorrow_info hwt
      obtain ⟨τ_actual, hto_actual, hsub_actual⟩ := hty_cur
      have hactual : τ_actual = τ_c := ToBC.det hto_actual hto_cur
      subst hactual
      have hvalid_cur : v_cur.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_mutBorrow]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t,
          hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ hcurrent (fuel - 1)
          (by simp_all [BC.Value.mutBorrow.sizeOf_spec]; omega)
          hto_cur hal.2 hwt_cur
          (Value.VmlLinked.of_mutBorrow hlink)
          (Value.VmlTyped.of_mutBorrow hvml)
          (by
            intro Q k α_s γ τ_s τ_f hr
            exact hmut (Read.derefMutBorrow rfl rfl hr))
          hvalid_cur
          hal'.2
      have hcompat_target : BC.Compat τ'_c τ'_p := by
        exact BC.Compat.trans
          (BC.Compat.symm (BC.Subtype.toCompat hcurrent))
          (BC.Compat.trans (BC.Subtype.toCompat hsub_actual)
            (BC.Compat.trans hcompat_cur
              (BC.Compat.symm (BC.Subtype.toCompat hpromise))))
      exact ⟨.mutBorrow ℓ β τ'_p target,
        Subtype.mutBorrow rfl rfl hle hpromise hsub_t,
        ToBC.mutBorrow rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
        WellTyped.mutBorrow rfl
          ⟨τ'_c, hto_t, BC.Subtype.refl rfl⟩
          hcompat_target
          hwt_t,
        Value.VmlLinked.mutBorrow hlink_t,
        Value.VmlTyped.mutBorrow hvml_t, by
          intro Q k α_s γ τ_s τ_f hread
          cases hread with
          | derefMutBorrow hv _ hr =>
              injection hv with _ _ _ ev
              subst ev
              exact hmut_t hr
          | _ => simp_all⟩

termination_by fuel
decreasing_by
  repeat' exact Nat.sub_lt_self (by decide) (Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt hsize))

/-- Liveness-free retargeting completeness for intermediate reorganization states. -/
theorem BC.Subtype.retargetValueCore {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ') :
    ∀ {Λ : Finset LoanId} {v : Value},
      ToBC v τ →
      Value.FieldsLive Γ v →
      WellTyped Γ v →
      v.VmlLinked Γ →
      v.VmlTyped Γ →
      v.MutLoanLinked Γ →
      v.loanSet ⊆ Λ →
      BCValueFieldsLive Γ τ' →
      Value.CoreRetargets Γ Λ v τ' :=
  BC.Subtype.retargetValueCoreAux hΓ hsub (sizeOf τ' + 1)
    (Nat.lt_succ_self _)

end BorrowCheck.LLBCA
