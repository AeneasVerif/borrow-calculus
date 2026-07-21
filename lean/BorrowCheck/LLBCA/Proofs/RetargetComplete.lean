import BorrowCheck.LLBCA.Proofs.Retarget
import BorrowCheck.LLBCA.Proofs.Sim.Operand.OpCopy

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem BC.Subtype.retargetValue {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ') :
    ∀ {Λ : Finset LoanId} {v : Value},
      ToBC v τ →
      Value.AllLive Γ v →
      WellTyped Γ v →
      v.VmlTyped Γ →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.Retargets Γ Λ v τ' := by
  intro Λ v hto hal hwt hvml hvalid hal'
  induction hsub generalizing Λ v with
  | refl he =>
      subst he
      simpa [hto.toBC_eq] using
        (Value.RetargetResult.refl (Λ := Λ) hal hwt hvml).toRetargets
  | boxBot hv ht hc hdrop =>
      subst hv; subst ht
      exact (Value.RetargetResult.toBot (Λ := Λ) hal hwt hvml
        ⟨_, hto, BC.Subtype.boxBot rfl rfl hc hdrop⟩).toRetargets
  | pairBot hv ht hc hdrop₁ hdrop₂ =>
      subst hv; subst ht
      exact (Value.RetargetResult.toBot (Λ := Λ) hal hwt hvml
        ⟨_, hto, BC.Subtype.pairBot rfl rfl hc hdrop₁ hdrop₂⟩).toRetargets
  | litBot hv ht hc =>
      subst hv; subst ht
      exact (Value.RetargetResult.toBot (Λ := Λ) hal hwt hvml
        ⟨_, hto, BC.Subtype.litBot rfl rfl hc⟩).toRetargets
  | mutBorrowBot hv ht hc hpromise hdrop =>
      subst hv; subst ht
      exact (Value.RetargetResult.toBot (Λ := Λ) hal hwt hvml
        ⟨_, hto, BC.Subtype.mutBorrowBot rfl rfl hc hpromise hdrop⟩).toRetargets
  | shrBorrowBot hv ht hc =>
      subst hv; subst ht
      exact (Value.RetargetResult.toBot (Λ := Λ) hal hwt hvml
        ⟨_, hto, BC.Subtype.shrBorrowBot rfl rfl hc⟩).toRetargets
  | botBot hv ht hc =>
      subst hv; subst ht
      exact (Value.RetargetResult.toBot (Λ := Λ) hal hwt hvml
        ⟨_, hto, BC.Subtype.botBot rfl rfl hc⟩).toRetargets
  | mutLoanDeadLeft hv ht hdead hinner ih =>
      subst hv
      rcases toBC_mutLoan_inv hto with ⟨_, hveq⟩ | ⟨_, hveq⟩
      · subst hveq
        exact absurd hal.1 (lftDead_not_live hΓ hdead)
      · subst hveq
        exact absurd hal.1 (lftDead_not_live hΓ hdead)
  | shrLoanDeadLeft hv ht hdead hinner ih =>
      subst hv
      obtain ⟨_, _, hveq, _⟩ := toBC_shrLoan_inv hto
      subst hveq
      exact absurd hal.1 (lftDead_not_live hΓ hdead)
  | mutLoanRight hv ht hinner ih =>
      subst hv; subst ht
      exact (Value.RetargetResult.mutLoanRightSame (Λ := Λ)
        hal hwt hvml hal'.1 hal'.2 ⟨_, hto, hinner⟩).toRetargets
  | shrBorrow hv ht hle hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, P, hveq⟩ := toBC_shrBorrow_inv hto
      subst hveq
      exact (Value.RetargetResult.shrBorrow (Λ := Λ)
        hle hinner hal'.1 hal'.2).toRetargets
  | @mutLoan _ _ _ α β τ τ' hv ht hle hinner =>
      subst hv; subst ht
      rcases toBC_mutLoan_inv hto with ⟨ℓ, hveq⟩ | ⟨v_inner, hveq⟩
      · subst hveq
        exact (Value.RetargetResult.mutLoan (Λ := Λ)
          hle hinner hal'.1 hal'.2).toRetargets
      · subst hveq
        have htyα := hvml (Read.base rfl rfl)
        obtain ⟨σ, hto_inner, hσ⟩ := htyα
        have hσ' :=
          BC.Subtype.trans (hσ.mono (BC.Ctx.Le.kill_le hle)) hinner
        exact (Value.RetargetResult.virtualMutLoanSame (Λ := Λ)
          hal.2.1 (WellTyped.of_virtualMutLoan hwt)
          (Value.VmlTyped.of_virtualMutLoan hvml)
          hle hinner hal'.1 hal'.2 ⟨σ, hto_inner, hσ'⟩).toRetargets
  | box hv ht hinner ih =>
      subst hv; subst ht
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hvml_t⟩ :=
        ih hΓ hto_inner hal (WellTyped.of_box hwt)
          (Value.VmlTyped.of_box hvml) hvalid hal'
      exact (Value.RetargetResult.box
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellTyped := hwt_t, vmlTyped := hvml_t }).toRetargets
  | @shrLoan _ _ _ α β τ τ' hv ht hle hinner ih =>
      subst hv; subst ht
      obtain ⟨ℓ, v_inner, hveq, hto_inner⟩ := toBC_shrLoan_inv hto
      subst hveq
      have hvalid_inner : v_inner.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_shrLoan]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hvml_t⟩ :=
        ih hΓ hto_inner hal.2 (WellTyped.of_shrLoan hwt)
          (Value.VmlTyped.of_shrLoan hvml) hvalid_inner hal'.2
      exact (Value.RetargetResult.shrLoan
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellTyped := hwt_t, vmlTyped := hvml_t }
        hle hal'.1).toRetargets
  | pair hv ht h₁ h₂ ih₁ ih₂ =>
      subst hv; subst ht
      obtain ⟨v₁, v₂, hveq, hto₁, hto₂⟩ := toBC_pair_inv hto
      subst hveq
      obtain ⟨hwt₁, hwt₂⟩ := WellTyped.of_pair hwt
      have hvalid₁ : v₁.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inl hk))
      obtain ⟨target₁, hsub₁, hto_t₁, hal_t₁, hwt_t₁, hvml_t₁⟩ :=
        ih₁ hΓ hto₁ hal.1 hwt₁ (Value.VmlTyped.of_pair_fst hvml)
          hvalid₁ hal'.1
      have hvalid₂ : v₂.loanSet ⊆ Λ ∪ target₁.loanSet := by
        intro k hk
        exact Finset.mem_union.mpr (Or.inl
          (hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hk))))
      obtain ⟨target₂, hsub₂, hto_t₂, hal_t₂, hwt_t₂, hvml_t₂⟩ :=
        ih₂ hΓ hto₂ hal.2 hwt₂ (Value.VmlTyped.of_pair_snd hvml)
          hvalid₂ hal'.2
      exact (Value.RetargetResult.pair
        { target := target₁, sub := hsub₁, toBC := hto_t₁,
          allLive := hal_t₁, wellTyped := hwt_t₁, vmlTyped := hvml_t₁ }
        { target := target₂, sub := hsub₂, toBC := hto_t₂,
          allLive := hal_t₂, wellTyped := hwt_t₂, vmlTyped := hvml_t₂ }).toRetargets
  | shrLoanRight hv ht hinner ih =>
      subst hv; subst ht
      obtain ⟨ℓ, hfresh⟩ := exists_freshLoanSet Λ
      have hvalid' : v.loanSet ⊆ insert ℓ Λ :=
        Finset.Subset.trans hvalid (Finset.subset_insert _ _)
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hvml_t⟩ :=
        ih hΓ hto hal hwt hvml hvalid' hal'.2
      exact (Value.RetargetResult.shrLoanRight
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellTyped := hwt_t, vmlTyped := hvml_t }
        hfresh hal'.1).toRetargets
  | @mutBorrow _ _ _ α β τ_p τ'_p τ_c τ'_c
      hv ht hle hpromise hcurrent ihPromise ihCurrent =>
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
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hvml_t⟩ :=
        ihCurrent hΓ hto_cur hal.2.2 hwt_cur (Value.VmlTyped.of_mutBorrow hvml)
          hvalid_cur hal'.2.2
      have hcompat_target : BC.Compat τ'_c τ'_p := by
        exact BC.Compat.trans
          (BC.Compat.symm (BC.Subtype.toCompat hcurrent))
          (BC.Compat.trans (BC.Subtype.toCompat hsub_actual)
            (BC.Compat.trans hcompat_cur
              (BC.Compat.symm (BC.Subtype.toCompat hpromise))))
      exact (Value.RetargetResult.mutBorrow
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellTyped := hwt_t, vmlTyped := hvml_t }
        hle hpromise hal'.1 hal'.2.1 hcompat_target).toRetargets

end BorrowCheck.LLBCA
