import BorrowCheck.LLBCA.Proofs.Retarget
import BorrowCheck.LLBCA.Proofs.PartialSubtyping
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Copy

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Value.sharedSubtypeVT_toBC {Γ : LftCtx} {Ω : Env}
    {v : Value}
    (hvml : v.VmlLinked Γ)
    (hmut : v.MutLoanLinked Γ)
    (hborrow : v.MutBorrowLinked Γ Ω)
    (hshared : v.SharedBorrowLinked Γ Ω) :
    SharedSubtypeVT Γ Ω v v.toBC := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases v with
    | lit lv =>
        exact .lit rfl rfl rfl
    | pair v₀ v₁ =>
        exact .pair rfl rfl
          (ih (sizeOf v₀) (by simp at hsize ⊢; omega)
            (Value.VmlLinked.of_pair_fst hvml)
            (by
              intro Q ℓ α_s α τ_s τ_f hread
              exact hmut (Read.fieldFst rfl rfl hread))
            (by
              intro Q ℓ β τ_p v_c hread
              exact hborrow (Read.fieldFst rfl rfl hread))
            (by
              intro Q ℓ P α τ hread
              exact hshared (Read.fieldFst rfl rfl hread))
            rfl)
          (ih (sizeOf v₁) (by simp at hsize ⊢; omega)
            (Value.VmlLinked.of_pair_snd hvml)
            (by
              intro Q ℓ α_s α τ_s τ_f hread
              exact hmut (Read.fieldSnd rfl rfl hread))
            (by
              intro Q ℓ β τ_p v_c hread
              exact hborrow (Read.fieldSnd rfl rfl hread))
            (by
              intro Q ℓ P α τ hread
              exact hshared (Read.fieldSnd rfl rfl hread))
            rfl)
    | mutLoan ℓ α_s α τ_s τ_f =>
        obtain ⟨hle, _, hrel⟩ := hmut (Read.base rfl rfl)
        exact .mutLoan rfl rfl hle hrel
    | mutBorrow ℓ β τ_p v_c =>
        obtain ⟨π_l, α_s, α, τ_s, τ_f, hloan, hle⟩ :=
          hborrow (Read.base rfl rfl)
        exact .mutBorrow rfl rfl hloan hle BC.Compat.refl
          (ih (sizeOf v_c) (by simp at hsize ⊢; omega)
            (Value.VmlLinked.of_mutBorrow hvml)
            (by
              intro Q ℓ α_s α τ_s τ_f hread
              exact hmut (Read.derefMutBorrow rfl rfl hread))
            (by
              intro Q ℓ β τ_p v_c hread
              exact hborrow (Read.derefMutBorrow rfl rfl hread))
            (by
              intro Q ℓ P α τ hread
              exact hshared (Read.derefMutBorrow rfl rfl hread))
            rfl)
    | virtualMutLoan α_s α v_inner τ_s τ_f =>
        obtain ⟨hle, _, hrel⟩ := hvml (Read.base rfl rfl)
        exact .virtualMutLoan rfl rfl hle hrel
    | shrLoan ℓ α v_inner =>
        exact .shrLoan rfl rfl (BC.LftLe.refl rfl)
          (ih (sizeOf v_inner) (by simp at hsize ⊢; omega)
            (Value.VmlLinked.of_shrLoan hvml)
            (by
              intro Q k α_s β τ_s τ_f hread
              exact hmut (Read.shrLoan rfl rfl hread))
            (by
              intro Q k β τ_p v_c hread
              exact hborrow (Read.shrLoan rfl rfl hread))
            (by
              intro Q k P β τ hread
              exact hshared (Read.shrLoan rfl rfl hread))
            rfl)
    | shrBorrow ℓ P α τ =>
        obtain ⟨π_l, π', β, v_l, v', hloan, hle, hpe, hrel⟩ :=
          hshared (Read.base rfl rfl)
        exact .shrBorrow rfl rfl hloan hpe hrel hle
    | box v_inner =>
        exact .box rfl rfl
          (ih (sizeOf v_inner) (by simp at hsize ⊢; omega)
            (Value.VmlLinked.of_box hvml)
            (by
              intro Q ℓ α_s α τ_s τ_f hread
              exact hmut (Read.derefBox rfl rfl hread))
            (by
              intro Q ℓ β τ_p v_c hread
              exact hborrow (Read.derefBox rfl rfl hread))
            (by
              intro Q ℓ P α τ hread
              exact hshared (Read.derefBox rfl rfl hread))
            rfl)
    | bot inner τ =>
        exact .botBot rfl rfl BC.Compat.refl

private theorem toBC_bot_inv {v : Value} {τ : BC.Value}
    (h : ToBC v (.bot τ)) :
    ∃ inner, v = .bot inner τ := by
  cases h with
  | bot hv hτ =>
      injection hτ
      subst_vars
      exact ⟨_, rfl⟩
  | _ => simp_all [BC.Literal.Val.toType]

private theorem BC.PartialForgettable.of_none
    {Γ : LftCtx} {τ : BC.Value}
    (h : BC.PartialForgettable Γ none τ) :
    ∀ track, BC.PartialForgettable Γ track τ := by
  -- TEMPORARY: outer-to-inner conversion now changes context under mutable
  -- loans.
  sorry
/-
  induction hsize : sizeOf τ using Nat.strong_induction_on generalizing τ with
  | h n ih =>
    intro track
    cases h with
    | box hτ hinner =>
        subst hτ
        exact .box rfl
          (ih _ (by simp at hsize ⊢; omega) hinner rfl track)
    | pair hτ h₀ h₁ =>
        subst hτ
        exact .pair rfl
          (ih _ (by simp at hsize ⊢; omega) h₀ rfl track)
          (ih _ (by simp at hsize ⊢; omega) h₁ rfl track)
    | lit hτ => exact .lit hτ
    | mutBorrow hτ hcur hinner =>
        exact .mutBorrow hτ hcur hinner
    | shrBorrow hτ => exact .shrBorrow hτ
    | mutLoanOuter hτ hinner hdead =>
        subst hτ
        cases track with
        | none => exact .mutLoanOuter rfl hinner hdead
        | some α =>
            exact .mutLoanInner rfl
              (ih _ (by simp at hsize ⊢; omega) hinner rfl (some α))
    | shrLoanOuter hτ hinner hdead =>
        subst hτ
        cases track with
        | none => exact .shrLoanOuter rfl hinner hdead
        | some α =>
            exact .shrLoanInner rfl
              (ih _ (by simp at hsize ⊢; omega) hinner rfl (some α))
    | bot hτ => exact .bot hτ
-/

private theorem Forgettable.of_none
    {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Forgettable Γ Ω none v) :
    ∀ track, Forgettable Γ Ω track v := by
  -- MIGRATION: conversion from outer to inner VML forgettability now changes
  -- the context to `Γ.kill α`.
  sorry
/-
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    intro track
    cases h with
    | lit hv => exact .lit hv
    | pair hv h₀ h₁ =>
        subst hv
        exact .pair rfl
          (ih _ (by simp at hsize ⊢; omega) h₀ rfl track)
          (ih _ (by simp at hsize ⊢; omega) h₁ rfl track)
    | mutLoan hv hforget =>
        exact .mutLoan hv
          (BC.PartialForgettable.of_none hforget track)
    | mutBorrow hv hloan hty hinner =>
        exact .mutBorrow hv hloan hty hinner
    | virtualMutLoan hv hforget hinner =>
        subst hv
        exact .virtualMutLoan rfl
          (BC.PartialForgettable.of_none hforget track)
          (ih _ (by simp at hsize ⊢; omega) hinner rfl track)
    | shrLoan hv hto hforget hinner =>
        subst hv
        exact .shrLoan rfl hto
          (BC.PartialForgettable.of_none hforget track)
          (ih _ (by simp at hsize ⊢; omega) hinner rfl track)
    | shrBorrow hv => exact .shrBorrow hv
    | box hv hinner =>
        subst hv
        exact .box rfl
          (ih _ (by simp at hsize ⊢; omega) hinner rfl track)
    | botNone hv => exact .botNone hv
    | botSome hv hinner =>
        subst hv
        exact .botSome rfl
          (ih _ (by simp at hsize ⊢; omega) hinner rfl track)
-/

set_option maxHeartbeats 1000000 in
private theorem Env.WellFormed.reachableForgettable
    {Γ : LftCtx} {Ω : Env} {ρ : BC.Path} {v : Value}
    {track : Option Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω ρ v)
    (hvml : v.VmlTyped Γ Ω)
    (hto : ToBC v τ) (hpartial : BC.PartialForgettable Γ track τ) :
    Forgettable Γ Ω track v := by
  -- TEMPORARY BLOCKER: the VML-inner case requires recursively establishing
  -- forgettability in `Γ.kill α`; the current helper fixes `Γ` and carries
  -- only outer-context reachability/well-formedness.
  sorry
/-
  cases hpartial with
  | box hτ hinner =>
      subst hτ
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      exact .box rfl
        (Env.WellFormed.reachableForgettable hwf
          (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_box (Γ := Γ) (Ω := Ω) hvml)
          hto_inner hinner)
  | pair hτ h₀ h₁ =>
      subst hτ
      obtain ⟨v₀, v₁, rfl, hto₀, hto₁⟩ := toBC_pair_inv hto
      exact .pair rfl
        (Env.WellFormed.reachableForgettable hwf (hread.append
          (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_pair_fst (Γ := Γ) (Ω := Ω) hvml)
          hto₀ h₀)
        (Env.WellFormed.reachableForgettable hwf (hread.append
          (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_pair_snd (Γ := Γ) (Ω := Ω) hvml)
          hto₁ h₁)
  | lit hτ =>
      subst hτ
      cases hto with
      | lit hv hty => exact .lit hv
      | _ => simp_all [BC.Literal.Val.toType]
  | @mutBorrow Γ track τ β τ_p τ_c hτ hcur hforget =>
      subst hτ
      obtain ⟨ℓ, v_c, rfl, hto_c⟩ := toBC_mutBorrow_inv hto
      obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c', hloan,
          hto_c', hdisj, hrel⟩ := hwf.mbToMl hread
      have hτc : τ_c' = τ_c := ToBC.det hto_c' hto_c
      subst hτc
      have hctx : BC.Ctx.Le (Γ.kill β) ((Γ.kill β).kill α) :=
        BC.Ctx.Le.kill_self (Γ.kill β) α
      have hctxΓ : BC.Ctx.Le Γ ((Γ.kill β).kill α) :=
        ⟨Set.Subset.rfl, fun δ hdead =>
          ((BC.LftDead.mem hdead).kill_mono β).kill_mono α⟩
      have hfuture :
          BC.PartialSubtype ((Γ.kill β).kill α) v_c.toBC τ_f := by
        rw [hto_c.toBC_eq]
        exact BC.PartialSubtype.trans
          (hcur.mono hctx)
          ((BC.Subtype.trans hrel.1 hrel.2.1).toPartial.mono hctxΓ)
      have hlinked :
          v_c.PartialMutBorrowLinked ((Γ.kill β).kill α) Ω := by
        intro Q k γ τ_q w hr
        obtain ⟨π_l', γ_s, γ_l, σ_s, σ_f, σ_c,
            hloan', hto', hdisj', hrel'⟩ :=
          hwf.mbToMl
            (hread.append
              (Read.derefMutBorrow rfl rfl hr))
        exact ⟨π_l', γ_s, γ_l, σ_s, σ_f, hloan',
          hctxΓ.lftLe hrel'.2.2.2.2.1⟩
      exact .mutBorrow rfl hloan ⟨hfuture, hlinked⟩
        (Env.WellFormed.reachableForgettable hwf (hread.append
          (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_mutBorrow (Γ := Γ) (Ω := Ω) hvml)
          hto_c hforget)
  | shrBorrow hτ =>
      subst hτ
      obtain ⟨ℓ, P, rfl⟩ := toBC_shrBorrow_inv hto
      exact .shrBorrow rfl
  | mutLoanOuter hτ hinner hdead =>
      subst hτ
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α_s, τ_s, rfl⟩ | ⟨α_s, v_inner, τ_s, rfl⟩
      · exact .mutLoan rfl (.mutLoanOuter rfl hinner hdead)
      · exact .virtualMutLoan rfl
          (.mutLoanOuter rfl hinner hdead)
          (Env.WellFormed.reachableForgettable hwf (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
            (Value.VmlTyped.of_virtualMutLoan (Γ := Γ) (Ω := Ω) hvml)
            (hvml (Read.base rfl rfl)) hinner)
  | mutLoanInner hτ hinner =>
      subst hτ
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α_s, τ_s, rfl⟩ | ⟨α_s, v_inner, τ_s, rfl⟩
      · exact .mutLoan rfl (.mutLoanInner rfl hinner)
      · exact .virtualMutLoan rfl
          (.mutLoanInner rfl hinner)
          (Env.WellFormed.reachableForgettable hwf (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
            (Value.VmlTyped.of_virtualMutLoan (Γ := Γ) (Ω := Ω) hvml)
            (hvml (Read.base rfl rfl)) hinner)
  | shrLoanOuter hτ hinner hdead =>
      subst hτ
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := toBC_shrLoan_inv hto
      exact .shrLoan rfl hto_inner
        (.shrLoanOuter rfl hinner hdead)
        (Env.WellFormed.reachableForgettable hwf (hread.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_shrLoan (Γ := Γ) (Ω := Ω) hvml)
          hto_inner hinner)
  | shrLoanInner hτ hinner =>
      subst hτ
      obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ := toBC_shrLoan_inv hto
      exact .shrLoan rfl hto_inner
        (.shrLoanInner rfl hinner)
        (Env.WellFormed.reachableForgettable hwf (hread.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          (Value.VmlTyped.of_shrLoan (Γ := Γ) (Ω := Ω) hvml)
          hto_inner hinner)
  | bot hτ =>
      subst hτ
      obtain ⟨v_inner, rfl⟩ := toBC_bot_inv hto
      cases v_inner with
      | none => exact .botNone rfl
      | some v_inner =>
          exact .botSome rfl
            ((hwf.virtualBottomForgettable hread).of_none track)
termination_by sizeOf v + sizeOf τ
decreasing_by
  all_goals simp_all
  all_goals omega
-/

set_option maxHeartbeats 1000000 in
private theorem BC.Subtype.retargetValueAux {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ')
    (fuel : Nat) (hsize : sizeOf τ' < fuel) :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormed Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllLive Γ v →
      WellTyped Γ Ω v →
      v.VmlLinked Γ →
      v.VmlTyped Γ Ω →
      v.MutLoanLinked Γ →
      v.MutBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.Retargets Γ Ω Λ v τ' := by
  -- TEMPORARY BLOCKER: mutable-loan branches recurse in `Γ.kill β`, but this helper
  -- fixes the outer `Γ` and its well-formedness/reachability evidence.
  -- Generalize the recursive state over the active lifetime context.
  sorry
/-
  intro Ω ρ Λ v hwf hread hto hal hwt hlink hvml hmut hborrow hvalid hal'
  cases hsub with
  | refl he =>
      subst he
      simpa [hto.toBC_eq] using
        (Value.RetargetResult.refl (Λ := Λ)
          hal hwt hlink hvml hmut).toRetargets
  | bot hv ht hforget hc =>
      subst hv; subst ht
      exact (Value.RetargetResult.toBot (Λ := Λ) hal hwt hlink hvml hmut
        (hwf.reachableForgettable hread hvml hto hforget.toPartial)
        hto hforget.toPartial (BC.Compat.symm hc)).toRetargets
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
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.mutLoan.sizeOf_spec]; omega)
          hwf hread hto hal hwt hlink hvml hmut hborrow
          hvalid hal'.2
      exact (Value.RetargetResult.mutLoanRight
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellTyped := hwt_t,
          vmlLinked := hlink_t, vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }
        hal'.1 hal'.2).toRetargets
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
        obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
            hlink_t, hvml_t, hmut_t⟩ :=
          BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
            (by simp_all [BC.Value.mutLoan.sizeOf_spec]; omega)
            hwf
            (hread.append
              (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
            (hvml (Read.base rfl rfl))
            hal.2.2.1 (WellTyped.of_virtualMutLoan hwt)
            (Value.VmlLinked.of_virtualMutLoan hlink)
            (Value.VmlTyped.of_virtualMutLoan (Γ := Γ) (Ω := Ω) hvml)
            (by
              intro Q k γ_s γ σ_s σ_f hr
              exact hmut (Read.virtualMutLoan rfl rfl hr))
            (by
              intro Q k β τ_p v_c hr
              exact hborrow (Read.virtualMutLoan rfl rfl hr))
            (by
              intro k hk
              exact hvalid (by
                rw [Value.loanSet_virtualMutLoan]
                exact hk))
            hal'.2
        exact (Value.RetargetResult.virtualMutLoan
          { target := target, sub := hsub_t, toBC := hto_t,
            allLive := hal_t, wellTyped := hwt_t,
            vmlLinked := hlink_t, vmlTyped := hvml_t,
            mutLoanLinked := hmut_t }
          hle_s hle heq htarget hshared' hinner
          hal.1 hal'.1 (hal_s' hal.2.2.2.1 hal'.2)
          hal'.2).toRetargets
  | box hv ht hinner =>
      subst hv; subst ht
      obtain ⟨v_inner, rfl, hto_inner⟩ := toBC_box_inv hto
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hinner (fuel - 1)
          (by simp_all [BC.Value.box.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.derefBox rfl rfl (Read.base rfl rfl)))
          hto_inner hal (WellTyped.of_box hwt)
          (Value.VmlLinked.of_box hlink)
          (Value.VmlTyped.of_box (Γ := Γ) (Ω := Ω) hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.derefBox rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.derefBox rfl rfl hr))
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
          hwf (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hto_inner hal.2 (WellTyped.of_shrLoan hwt)
          (Value.VmlLinked.of_shrLoan hlink)
          (Value.VmlTyped.of_shrLoan (Γ := Γ) (Ω := Ω) hvml)
          (by
            intro Q k α_s γ τ_s τ_f hr
            exact hmut (Read.shrLoan rfl rfl hr))
          (by
            intro Q k γ τ_p v_c hr
            exact hborrow (Read.shrLoan rfl rfl hr))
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
          hwf (hread.append
            (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          hto₁ hal.1 hwt₁ (Value.VmlLinked.of_pair_fst hlink)
          (Value.VmlTyped.of_pair_fst (Γ := Γ) (Ω := Ω) hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldFst rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.fieldFst rfl rfl hr))
          hvalid₁ hal'.1
      have hvalid₂ : v₂.loanSet ⊆ Λ ∪ target₁.loanSet := by
        intro k hk
        exact Finset.mem_union.mpr (Or.inl
          (hvalid (by rw [Value.loanSet_pair]; exact Finset.mem_union.mpr (Or.inr hk))))
      obtain ⟨target₂, hsub₂, hto_t₂, hal_t₂, hwt_t₂,
          hlink_t₂, hvml_t₂, hmut_t₂⟩ :=
        BC.Subtype.retargetValueAux hΓ h₂ (fuel - 1)
          (by simp_all [BC.Value.pair.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          hto₂ hal.2 hwt₂ (Value.VmlLinked.of_pair_snd hlink)
          (Value.VmlTyped.of_pair_snd (Γ := Γ) (Ω := Ω) hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldSnd rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.fieldSnd rfl rfl hr))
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
          hwf hread hto hal hwt hlink hvml hmut hborrow
          hvalid' hal'.2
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
      have hsub_actual : BC.PartialSubtype Γ τ_c τ_wt := by
        rw [← hto_cur.toBC_eq]
        exact hty_cur.toBCPartial
      obtain ⟨π_l, α_s, α_l, τ_s, τ_f, hloan, hborrow_lft⟩ :=
        hborrow (Read.base rfl rfl)
      have hvalid_cur : v_cur.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_mutBorrow]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
          hlink_t, hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueAux hΓ hcurrent (fuel - 1)
          (by simp_all [BC.Value.mutBorrow.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          hto_cur hal.2.2 hwt_cur
          (Value.VmlLinked.of_mutBorrow hlink)
          (Value.VmlTyped.of_mutBorrow (Γ := Γ) (Ω := Ω) hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.derefMutBorrow rfl rfl hr))
          (by
            intro Q k γ τ_p v_c hr
            exact hborrow (Read.derefMutBorrow rfl rfl hr))
          hvalid_cur hal'.2.2
      have hcompat_target : BC.Compat τ'_c τ'_p := by
        exact BC.Compat.trans
          (BC.Compat.symm (BC.Subtype.toCompat hcurrent))
          (BC.Compat.trans hsub_actual.toCompat
            (BC.Compat.trans hcompat_cur
              (BC.Compat.symm (BC.Subtype.toCompat hpromise))))
      exact (Value.RetargetResult.mutBorrow
        { target := target, sub := hsub_t, toBC := hto_t,
          allLive := hal_t, wellTyped := hwt_t, vmlLinked := hlink_t,
          vmlTyped := hvml_t,
          mutLoanLinked := hmut_t }
        hloan hle hpromise hal'.1 hal'.2.1 hcompat_target).toRetargets
termination_by fuel
decreasing_by
  repeat' exact Nat.sub_lt_self (by decide) (Nat.succ_le_iff.mpr (Nat.zero_lt_of_lt hsize))
-/

theorem BC.Subtype.retargetValue {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ') :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormed Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllLive Γ v →
      WellTyped Γ Ω v →
      v.VmlLinked Γ →
      v.VmlTyped Γ Ω →
      v.MutLoanLinked Γ →
      v.MutBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.Retargets Γ Ω Λ v τ' := by
  exact BC.Subtype.retargetValueAux hΓ hsub (sizeOf τ' + 1)
    (Nat.lt_succ_self _)

set_option maxHeartbeats 1000000 in
/-- Liveness-free retargeting completeness for intermediate reorganization states. -/
private theorem BC.Subtype.retargetValueCoreAux {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ')
    (fuel : Nat) (hsize : sizeOf τ' < fuel) :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormed Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllLive Γ v →
      WellTyped Γ Ω v →
      v.VmlLinked Γ →
      v.VmlTyped Γ Ω →
      v.MutLoanLinked Γ →
      v.MutBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.CoreRetargets Γ Ω Λ v τ' := by
  intro Ω ρ Λ v hwf hread hto hal hwt hlink hvml hmut hborrow hvalid hal'
  obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t,
      hlink_t, hvml_t, hmut_t⟩ :=
    BC.Subtype.retargetValue hΓ hsub hwf hread hto hal hwt
      hlink hvml hmut hborrow hvalid hal'
  exact ⟨target, hsub_t, hto_t, hal_t.fieldsLive,
    hwt_t, hlink_t, hvml_t, hmut_t⟩
/-
  intro Ω ρ Λ v hwf hread hto hal hwt hlink hvml hmut hborrow hvalid hal'
  cases hsub with
  | refl he =>
      subst he
      exact ⟨v, Subtype.refl rfl, hto, hal, hwt, hlink, hvml, hmut⟩
  | bot hv ht hforget hc =>
      subst hv; subst ht
      have hforget' : Forgettable Γ Ω none v :=
        hwf.reachableForgettable hread hvml hto hforget.toPartial
      have hwt' : WellTyped Γ Ω (.bot (some v) _) :=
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
        (Subtype.refl rfl) hforget' hto hforget.toPartial
        (BC.Compat.symm hc),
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
      have hty : HasType Γ Ω v τ' :=
        hwf.reachableHasType_trans hread
          (.intro (.refl rfl) hto) hinner
      exact ⟨.virtualMutLoan α α v τ' τ',
        Subtype.mutLoanRight rfl rfl (BC.LftLe.refl rfl)
          (BC.Subtype.refl rfl) (BC.SharedSubtype.refl rfl)
          (Subtype.refl rfl) hty,
        ToBC.virtualMutLoan rfl rfl,
        ⟨hal', hal', hal⟩,
        WellTyped.virtualMutLoan rfl hwt,
        Value.VmlLinked.virtualMutLoan hlink
          (BC.LftLe.refl rfl) (BC.Subtype.refl rfl)
          (BC.SharedSubtype.refl rfl),
        Value.VmlTyped.virtualMutLoan hvml hty, by
            intro Q ℓ α_s β τ_s τ_f hread
            cases hread with
            | virtualMutLoan hv _ hr =>
                injection hv with _ _ ev _ _
                subst ev
                exact hmut hr
            | _ => simp_all⟩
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
          Subtype.mutLoan rfl rfl hle heq
            htarget hinner,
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
        have hty : HasType Γ Ω v_inner τ' :=
          hwf.reachableHasType_trans
            (hread.append
              (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
            (hvml (Read.base rfl rfl)) hinner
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
          hwf (hread.append
            (Read.derefBox rfl rfl (Read.base rfl rfl)))
          hto_inner hal (WellTyped.of_box hwt)
          (Value.VmlLinked.of_box hlink)
          (Value.VmlTyped.of_box hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.derefBox rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.derefBox rfl rfl hr))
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
          hwf (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hto_inner hal.2 (WellTyped.of_shrLoan hwt)
          (Value.VmlLinked.of_shrLoan hlink)
          (Value.VmlTyped.of_shrLoan hvml)
          (by
            intro Q k α_s γ τ_s τ_f hr
            exact hmut (Read.shrLoan rfl rfl hr))
          (by
            intro Q k γ τ_p v_c hr
            exact hborrow (Read.shrLoan rfl rfl hr))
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
          hwf (hread.append
            (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          hto₁ hal.1 hwt₁ (Value.VmlLinked.of_pair_fst hlink)
          (Value.VmlTyped.of_pair_fst hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldFst rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.fieldFst rfl rfl hr))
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
          hwf (hread.append
            (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          hto₂ hal.2 hwt₂ (Value.VmlLinked.of_pair_snd hlink)
          (Value.VmlTyped.of_pair_snd hvml)
          (by
            intro Q k α_s α τ_s τ_f hr
            exact hmut (Read.fieldSnd rfl rfl hr))
          (by
            intro Q k β τ_p v_c hr
            exact hborrow (Read.fieldSnd rfl rfl hr))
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
          hwf hread hto hal hwt hlink hvml hmut hborrow
          hvalid' hal'.2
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
      have hsub_actual : BC.PartialSubtype Γ τ_c τ_wt := by
        rw [← hto_cur.toBC_eq]
        exact hty_cur.toBCPartial
      obtain ⟨π_l, α_s, α_l, τ_s, τ_f, hloan, hborrow_lft⟩ :=
        hborrow (Read.base rfl rfl)
      have hvalid_cur : v_cur.loanSet ⊆ Λ := by
        intro k hk
        exact hvalid (by
          rw [Value.loanSet_mutBorrow]
          exact Finset.mem_insert.mpr (Or.inr hk))
      obtain ⟨target, hsub_t, hto_t, hal_t, hwt_t, hlink_t,
          hvml_t, hmut_t⟩ :=
        BC.Subtype.retargetValueCoreAux hΓ hcurrent (fuel - 1)
          (by simp_all [BC.Value.mutBorrow.sizeOf_spec]; omega)
          hwf (hread.append
            (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          hto_cur hal.2 hwt_cur
          (Value.VmlLinked.of_mutBorrow hlink)
          (Value.VmlTyped.of_mutBorrow hvml)
          (by
            intro Q k α_s γ τ_s τ_f hr
            exact hmut (Read.derefMutBorrow rfl rfl hr))
          (by
            intro Q k γ τ_p v_c hr
            exact hborrow (Read.derefMutBorrow rfl rfl hr))
          hvalid_cur
          hal'.2
      have hcompat_target : BC.Compat τ'_c τ'_p := by
        exact BC.Compat.trans
          (BC.Compat.symm (BC.Subtype.toCompat hcurrent))
          (BC.Compat.trans hsub_actual.toCompat
            (BC.Compat.trans hcompat_cur
              (BC.Compat.symm (BC.Subtype.toCompat hpromise))))
      exact ⟨.mutBorrow ℓ β τ'_p target,
        Subtype.mutBorrow rfl rfl hloan hle
          hpromise hsub_t,
        ToBC.mutBorrow rfl hto_t rfl, ⟨hal'.1, hal_t⟩,
        WellTyped.mutBorrow rfl
          (.intro (.refl rfl) hto_t)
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
-/

/-- Liveness-free retargeting completeness for intermediate reorganization states. -/
theorem BC.Subtype.retargetValueCore {Γ : LftCtx} {τ τ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ) (hsub : BC.Subtype Γ τ τ') :
    ∀ {Ω : Env} {ρ : BC.Path} {Λ : Finset LoanId} {v : Value},
      Env.WellFormed Γ Ω →
      EnvRead Ω ρ v →
      ToBC v τ →
      Value.AllLive Γ v →
      WellTyped Γ Ω v →
      v.VmlLinked Γ →
      v.VmlTyped Γ Ω →
      v.MutLoanLinked Γ →
      v.MutBorrowLinked Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllLive Γ τ' →
      Value.CoreRetargets Γ Ω Λ v τ' := by
  exact BC.Subtype.retargetValueCoreAux hΓ hsub (sizeOf τ' + 1)
    (Nat.lt_succ_self _)

end BorrowCheck.LLBCA
