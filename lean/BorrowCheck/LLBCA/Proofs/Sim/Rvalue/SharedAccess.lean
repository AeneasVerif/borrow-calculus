import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

inductive Capa.Sim (k : BC.Capa) (k' : Capa) : Prop where
  | immut : k = .immut → k' = .immut → Capa.Sim k k'
  | deref (δ : Lifetime) :
      k = .deref δ → k' = .deref δ → Capa.Sim k k'

/-
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
mutual

theorem placeEval_shared_subtype {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω)
    (hvml : Env.VmlLinked Γ Ω)
    {σ₀ σ : BC.Value} {P : BC.Projs} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P .immut τ Pi)
    (hss : BC.SharedSubtype Γ σ₀ σ) (v : Value) :
    ∀ (pre ρ : BC.Path), ToBC v σ₀ →
      Value.AllLive Γ v → BC.Value.AllLive Γ σ → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧
      SharedSubtypeVT Γ v_a τ ∧ Value.AllLive Γ v_a := by
  intro pre ρ hto hal halσ hread
  have hwhole := hss
  cases hss with
  | refl he =>
      subst he
      exact placeEval_shared hwf hacc v _ rfl _ rfl rfl pre ρ hto hal hread
  | mutBorrow hv ht hle hcompat hcur =>
      subst hv; subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨v, pre, PlaceEval.base rfl rfl, ⟨_, hto,
            BC.SharedSubtype.mutBorrow rfl rfl hle hcompat hcur⟩, hal⟩
      | derefMutBorrow ha hP hPi hinner =>
          injection ha with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          subst hP; subst hPi
          obtain ⟨ℓ, v_cur, rfl, hto_cur⟩ := toBC_mutBorrow_inv hto
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            placeEval_shared_subtype hwf hinner hcur v_cur
              (pre ++ [BC.PathElem.deref])
              ⟨ρ.pos, ρ.projs ++ [BC.PathElem.deref]⟩
              hto_cur hal.2.2 halσ.2.2
              (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, π', PlaceEval.derefMutBorrow rfl rfl
            (Or.inr (Or.inl rfl)) hpe, hrel, hal_a⟩
      | _ => simp_all [BC.Literal.Val.toType]
  | shrBorrow hv ht hle hcur =>
      subst hv; subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨v, pre, PlaceEval.base rfl rfl, ⟨_, hto,
            BC.SharedSubtype.shrBorrow rfl rfl hle hcur⟩, hal⟩
      | derefSharedBorrow ha hP hPi hinner =>
          injection ha with e₁ e₂
          subst e₁; subst e₂
          subst hP; subst hPi
          obtain ⟨ℓ, P_b, rfl⟩ := toBC_shrBorrow_inv hto
          obtain ⟨π_l, π_a, γ, v_l, v_a, hEl, hd, hl, hpe_prefix, hrel⟩ :=
            hwf.sbToSl hread
          obtain ⟨σ_a, hto_a, hss_a⟩ := hrel.1
          have hss_a' := BC.SharedSubtype.trans hss_a hcur
          obtain ⟨ρ_a, hreal⟩ := hpe_prefix.envRead_output
            (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          obtain ⟨v_o, π', hpe, hrel_o, hal_o⟩ :=
            placeEval_shared_subtype hwf hinner hss_a' v_a
              π_a ρ_a hto_a
              (hwf.allLive_read hreal) halσ.2 hreal
          exact ⟨v_o, π',
            PlaceEval.derefShrBorrow rfl hEl rfl (hpe_prefix.then hpe),
            hrel_o, hal_o⟩
      | _ => simp_all
  | shrLoan hv ht hle hcur =>
      subst hv; subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨v, pre, PlaceEval.base rfl rfl, ⟨_, hto,
            BC.SharedSubtype.shrLoan rfl rfl hle hcur⟩, hal⟩
      | enterSharedLoan ha hk hP hPi hinner =>
          injection ha with e₁ e₂
          subst e₁; subst e₂
          subst hP; subst hPi
          obtain ⟨ℓ, v_i, rfl, hto_i⟩ := toBC_shrLoan_inv hto
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            placeEval_shared_subtype hwf hinner hcur v_i
              (pre ++ [BC.PathElem.loan])
              ⟨ρ.pos, ρ.projs ++ [BC.PathElem.loan]⟩
              hto_i hal.2 halσ.2
              (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, π', PlaceEval.enterSharedLoan rfl (by decide) hpe, hrel, hal_a⟩
      | _ => simp_all
  | shrLoanLeft hv ht hcur =>
      subst hv; subst ht
      obtain ⟨ℓ, v_i, rfl, hto_i⟩ := toBC_shrLoan_inv hto
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        placeEval_shared_subtype hwf hacc hcur v_i
          (pre ++ [BC.PathElem.loan])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.loan]⟩
          hto_i hal.2 halσ
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, π', PlaceEval.enterSharedLoan rfl (by decide) hpe, hrel, hal_a⟩
  | box hv ht hcur =>
      subst hv; subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨v, pre, PlaceEval.base rfl rfl, ⟨_, hto,
            BC.SharedSubtype.box rfl rfl hcur⟩, hal⟩
      | derefBox ha hP hPi hinner =>
          injection ha with e
          subst e
          subst hP; subst hPi
          obtain ⟨v_i, rfl, hto_i⟩ := toBC_box_inv hto
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            placeEval_shared_subtype hwf hinner hcur v_i
              (pre ++ [BC.PathElem.deref])
              ⟨ρ.pos, ρ.projs ++ [BC.PathElem.deref]⟩
              hto_i hal halσ
              (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, π', PlaceEval.derefBox rfl rfl hpe, hrel, hal_a⟩
      | _ => simp_all
  | pair hv ht h₁ h₂ =>
      subst hv; subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨v, pre, PlaceEval.base rfl rfl, ⟨_, hto,
            BC.SharedSubtype.pair rfl rfl h₁ h₂⟩, hal⟩
      | fieldFst ha hP hPi hinner =>
          injection ha with e₁ e₂
          subst e₁; subst e₂
          subst hP; subst hPi
          obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            placeEval_shared_subtype hwf hinner h₁ v₁
              (pre ++ [BC.PathElem.fst])
              ⟨ρ.pos, ρ.projs ++ [BC.PathElem.fst]⟩
              hto₁ hal.1 halσ.1
              (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, π', PlaceEval.fieldFst rfl rfl hpe, hrel, hal_a⟩
      | fieldSnd ha hP hPi hinner =>
          injection ha with e₁ e₂
          subst e₁; subst e₂
          subst hP; subst hPi
          obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            placeEval_shared_subtype hwf hinner h₂ v₂
              (pre ++ [BC.PathElem.snd])
              ⟨ρ.pos, ρ.projs ++ [BC.PathElem.snd]⟩
              hto₂ hal.2 halσ.2
              (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, π', PlaceEval.fieldSnd rfl rfl hpe, hrel, hal_a⟩
      | _ => simp_all
  | mutLoanDeadLeft hv ht hdead hcur =>
      subst hv
      rcases toBC_mutLoan_inv hto with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
  | shrLoanDeadRight hv ht hdead hcur =>
      subst hv; subst ht
      exact absurd halσ.1 (lftDead_not_live hwf.lftWf hdead)
  | _ =>
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨v, pre, PlaceEval.base rfl rfl, ⟨_, hto, hwhole⟩, hal⟩
      | _ => simp_all
termination_by (P.length, 2 * sizeOf σ₀ + 1)
decreasing_by
  all_goals subst_vars
  all_goals decreasing_tactic

theorem placeEval_shared {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω)
    (hvml : Env.VmlLinked Γ Ω)
    (hvml : Env.VmlLinked Γ Ω)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (v : Value)
    (P₀ : BC.Projs) (hP₀ : P = P₀) (τ₀ : BC.Value) (hτ₀ : τ = τ₀) :
    k = .immut → ∀ (pre ρ : BC.Path), ToBC v σ →
      Value.AllLive Γ v → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧
      SharedSubtypeVT Γ v_a τ ∧ Value.AllLive Γ v_a := by
  cases hacc with
  | base hP hτ hPi =>
      intro hk pre ρ hto hal hread
      subst hP; subst hτ; subst hPi
      exact ⟨v, pre, PlaceEval.base rfl rfl,
        ⟨_, hto, BC.SharedSubtype.refl rfl⟩, hal⟩
  | derefBox hv hP hPi hinner =>
      intro hk pre ρ hto hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨v_i, rfl, hto_i⟩ := toBC_box_inv hto
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        placeEval_shared hwf hinner v_i _ rfl τ₀ hτ₀ hk
          (pre ++ [BC.PathElem.deref])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.deref]⟩
          hto_i hal
          (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, π', PlaceEval.derefBox rfl rfl hpe, hrel, hal_a⟩
  | derefMutBorrow hv hP hPi hinner =>
      intro hk pre ρ hto hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨ℓ, v_i, rfl, hto_i⟩ := toBC_mutBorrow_inv hto
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        placeEval_shared hwf hinner v_i _ rfl τ₀ hτ₀ hk
          (pre ++ [BC.PathElem.deref])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.deref]⟩
          hto_i hal.2.2
          (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, π', PlaceEval.derefMutBorrow rfl rfl hpe, hrel, hal_a⟩
  | derefSharedBorrow hv hP hPi hinner =>
      intro hk pre ρ hto hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨ℓ, P_b, rfl⟩ := toBC_shrBorrow_inv hto
      obtain ⟨π_l, π_a, β, v_l, v_a, hEl, hd, hle, hpe_prefix, hrel⟩ :=
        hwf.sbToSl hread
      obtain ⟨σ_a, hto_a, hss_a⟩ := hrel.1
      obtain ⟨ρ_a, hreal⟩ := hpe_prefix.envRead_output
        (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      obtain ⟨v_o, π', hpe, hrel_o, hal_o⟩ :=
        placeEval_shared_subtype hwf hinner hss_a v_a
          π_a ρ_a hto_a
          (hwf.allLive_read hreal) hal.2 hreal
      exact ⟨v_o, π',
        PlaceEval.derefShrBorrow rfl hEl rfl (hpe_prefix.then hpe),
        hrel_o, hal_o⟩
  | enterSharedLoan hv hk hP hPi hinner =>
      intro hk' pre ρ hto hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨ℓ, v_i, rfl, hto_i⟩ := toBC_shrLoan_inv hto
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        placeEval_shared hwf hinner v_i _ rfl τ₀ hτ₀ hk'
          (pre ++ [BC.PathElem.loan])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.loan]⟩
          hto_i hal.2
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, π', PlaceEval.enterSharedLoan rfl (by decide) hpe, hrel, hal_a⟩
  | fieldFst hv hP hPi hinner =>
      intro hk pre ρ hto hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        placeEval_shared hwf hinner v₁ _ rfl τ₀ hτ₀ hk
          (pre ++ [BC.PathElem.fst])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.fst]⟩
          hto₁ hal.1
          (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, π', PlaceEval.fieldFst rfl rfl hpe, hrel, hal_a⟩
  | fieldSnd hv hP hPi hinner =>
      intro hk pre ρ hto hal hread
      subst hv; subst hP; subst hPi
      obtain ⟨v₁, v₂, rfl, hto₁, hto₂⟩ := toBC_pair_inv hto
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        placeEval_shared hwf hinner v₂ _ rfl τ₀ hτ₀ hk
          (pre ++ [BC.PathElem.snd])
          ⟨ρ.pos, ρ.projs ++ [BC.PathElem.snd]⟩
          hto₂ hal.2
          (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
      exact ⟨v_a, π', PlaceEval.fieldSnd rfl rfl hpe, hrel, hal_a⟩
termination_by (P₀.length, 2 * sizeOf σ)
decreasing_by
  all_goals subst_vars
  all_goals decreasing_tactic

end
-/

theorem Env.WellFormed.sharedSubtype_refl {Γ : LftCtx} {Ω : Env}
    {ρ : BC.Path} {v : Value} {τ : BC.Value}
    (hwf : Env.WellFormed Γ Ω) (hvml : Env.VmlLinked Γ Ω)
    (hread : EnvRead Ω ρ v)
    (hto : ToBC v τ) :
    SharedSubtypeVT Γ Ω v τ := by
  induction hto generalizing ρ with
  | lit hv hτ => exact .lit hv rfl hτ
  | pair hv hτ hto₁ hto₂ ih₁ ih₂ =>
      subst hv; subst hτ
      exact .pair rfl rfl
        (ih₁ (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl))))
        (ih₂ (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl))))
  | mutLoan hv hτ =>
      subst hv; subst hτ
      obtain ⟨π_b, β, τ_p, v_c, τ_c, hEb, hto, hd, hrel⟩ :=
        hwf.mlToMb hread
      exact .mutLoan rfl rfl hrel.2.2.2.2.2.1
        (hrel.2.2.1.mono (BC.Ctx.Le.kill_self Γ _))
  | @mutBorrow v₀ τ₀ ℓ β τ_p v_c τ_c₀ hv hto_c hτ ih =>
      subst hv; subst hτ
      obtain ⟨π_l, α_s, α_cur, τ_s, τ_f, τ_c, hEl, _, _, hrel⟩ :=
        hwf.mbToMl hread
      exact @SharedSubtypeVT.mutBorrow Γ Ω _ _ ℓ α_s α_cur β β
        τ_s τ_f τ_p τ_p τ_c₀ v_c π_l rfl rfl hEl
        hrel.2.2.2.2.1 BC.Compat.refl
        (ih (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))))
  | virtualMutLoan hv hτ =>
      subst hv; subst hτ
      obtain ⟨hle, hreg, hshared⟩ := hvml hread
      exact .virtualMutLoan rfl rfl hle
        (hshared.mono (BC.Ctx.Le.kill_self Γ _))
  | shrLoan hv hto_inner hτ ih =>
      subst hv; subst hτ
      exact .shrLoan rfl rfl (BC.LftLe.refl rfl)
        (ih (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))))
  | shrBorrow hv hτ =>
      subst hv; subst hτ
      obtain ⟨π_l, π', β, v_l, v_a, hEl, hd, hle, hpe, hrel⟩ :=
        hwf.sbToSl hread
      exact .shrBorrow rfl rfl hEl hpe hrel.1 hle
  | box hv hto_inner hτ ih =>
      subst hv; subst hτ
      exact .box rfl rfl
        (ih (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl))))
  | bot hv hτ =>
      subst hv; subst hτ
      exact .botBot rfl rfl BC.Compat.refl

theorem placeEval_shared_subtype {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVT Γ Ω v σ) :
    ∀ (pre ρ : BC.Path),
      Value.AllLive Γ v → BC.Value.AllLive Γ σ → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT Γ Ω v_a τ ∧ Value.AllLive Γ v_a := by
  intro pre ρ hal halσ hread
  have hwhole := hrel
  induction hrel generalizing P τ Pi pre ρ with
  | @lit _ _ _ _ lv _ hv hσ hty =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            SharedSubtypeVT.lit rfl rfl rfl, hal⟩
      | _ => simp_all [BC.Literal.Val.toType]
  | pair hv hσ h₁ h₂ ih₁ ih₂ =>
      subst hv; subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .pair rfl rfl h₁ h₂, hal⟩
      | fieldFst hv hP hPi hinner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            ih₁ hwf hinner (pre ++ [BC.PathElem.fst]) _
              hal.1 halσ.1
              (hread.append (Read.fieldFst rfl rfl (Read.base rfl rfl))) h₁
          exact ⟨v_a, π', PlaceEval.fieldFst rfl rfl hpe, hrel, hal_a⟩
      | fieldSnd hv hP hPi hinner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            ih₂ hwf hinner (pre ++ [BC.PathElem.snd]) _
              hal.2 halσ.2
              (hread.append (Read.fieldSnd rfl rfl (Read.base rfl rfl))) h₂
          exact ⟨v_a, π', PlaceEval.fieldSnd rfl rfl hpe, hrel, hal_a⟩
      | _ => simp_all
  | @mutBorrow Γ₀ Ω₀ _ _ ℓ α_s α β γ τ_s τ_f τ_p τ'_p τ'_c
      v_c π_l hv hσ hEl hge hc hcur ih =>
      subst hv; subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .mutBorrow rfl rfl hEl hge hc hcur, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            ih hwf hinner (pre ++ [BC.PathElem.deref]) _
              hal.2.2 halσ.2.2
              (hread.append
                (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
              hcur
          cases hcap with
          | immut hk hk' =>
              subst k; subst k'
              exact ⟨v_a, π', PlaceEval.derefMutBorrow rfl rfl
                (Or.inr (Or.inl rfl)) hpe, hrel, hal_a⟩
          | deref γ hk hk' =>
              subst k; subst k'
              rcases hallow with h | h | h | ⟨γ', hk, hleγ⟩
              · contradiction
              · contradiction
              · contradiction
              · injection hk with e
                subst e
                exact ⟨v_a, π',
                  PlaceEval.derefMutBorrowDerefCapa rfl rfl rfl hEl
                    (BC.LftLe.trans hleγ hge) hpe,
                  hrel, hal_a⟩
      | _ => simp_all
  | @shrBorrow Γ₀ Ω₀ _ _ ℓ P_b α α' β τ_b τ' π_l π_prefix v_l v'
      hv hσ hEl hpe hinner hle ih =>
      subst hv; subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrBorrow rfl rfl hEl hpe hinner hle, hal⟩
      | derefSharedBorrow hv hP hPi hallow hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨ρ_a, hreal⟩ := hpe.envRead_output
            (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          obtain ⟨v_a, π_out, hpe', hrel, hal_a⟩ :=
            ih hwf hacc_inner π_prefix ρ_a
              (hwf.allLive_read hreal) halσ.2 hreal hinner
          obtain ⟨hallow', hprefix⟩ :
              (k' = .immut ∨
                ∃ δ, k' = .deref δ ∧ BC.LftLe Γ₀ δ α') ∧
              PlaceEval Γ₀ Ω₀ π_l v_l P_b k' v' π_prefix := by
            cases hcap with
            | immut hk hk' =>
                subst k; subst k'
                exact ⟨Or.inl rfl, hpe.deref_to_immut⟩
            | deref δ hk hk' =>
                subst k; subst k'
                rcases hallow with h | ⟨δ', hk, hleδ⟩
                · contradiction
                · injection hk with e
                  subst e
                  exact ⟨Or.inr ⟨δ, rfl, BC.LftLe.trans hleδ hle⟩,
                    hpe.deref_mono hleδ⟩
          exact ⟨v_a, π_out,
            PlaceEval.derefShrBorrow rfl hEl rfl hallow'
              (hprefix.then hpe'),
            hrel, hal_a⟩
      | _ => simp_all
  | shrLoan hv hσ hle hinner ih =>
      subst hv; subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrLoan rfl rfl hle hinner, hal⟩
      | enterSharedLoan hv hk hP hPi hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            ih hwf hacc_inner (pre ++ [BC.PathElem.loan]) _
              hal.2 halσ.2
              (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hinner
          have hk' : k' ≠ .mut := by
            intro hk
            cases hcap with
            | immut h₁ h₂ => simp_all
            | deref δ h₁ h₂ => simp_all
          exact ⟨v_a, π', PlaceEval.enterSharedLoan rfl hk' hpe,
            hrel, hal_a⟩
      | _ => simp_all
  | box hv hσ hinner ih =>
      subst hv; subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, .box rfl rfl hinner, hal⟩
      | derefBox hv hP hPi hacc_inner =>
          injection hv with e
          subst e; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            ih hwf hacc_inner (pre ++ [BC.PathElem.deref]) _
              hal halσ
              (hread.append (Read.derefBox rfl rfl (Read.base rfl rfl))) hinner
          exact ⟨v_a, π', PlaceEval.derefBox rfl rfl hpe, hrel, hal_a⟩
      | _ => simp_all
  | botEnter hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf hacc (pre ++ [BC.PathElem.bot]) _ hal halσ
          (hread.append (Read.bot rfl rfl (Read.base rfl rfl))) hinner
      exact ⟨v_a, π', PlaceEval.enterVirtualBottom rfl hpe, hrel, hal_a⟩
  | shrLoanLeft hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf hacc (pre ++ [BC.PathElem.loan]) _ hal.2 halσ
          (hread.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hinner
      have hk' : k' ≠ .mut := by
        intro hk
        cases hcap with
        | immut h₁ h₂ => simp_all
        | deref δ h₁ h₂ => simp_all
      exact ⟨v_a, π', PlaceEval.enterSharedLoan rfl hk' hpe,
        hrel, hal_a⟩
  | mutLoanDeadLeft hv hd hs =>
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf.lftWf hd)
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf hacc (pre ++ [BC.PathElem.loan]) _
          hal.2.2.1 halσ
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          hinner
      have hallow' : k' = .immut ∨ ∃ δ, k' = .deref δ := by
        cases hcap with
        | immut hk hk' => exact Or.inl hk'
        | deref δ hk hk' => exact Or.inr ⟨δ, hk'⟩
      exact ⟨v_a, π', PlaceEval.enterVirtualMutLoan rfl hallow' hpe,
        hrel, hal_a⟩
  | virtualMutLoanDeadLeft hv hd hs =>
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf.lftWf hd)
  | mutBorrowDeadRight hσ hinner hd hc ih =>
      subst hσ
      exact absurd halσ.1 (lftDead_not_live hwf.lftWf hd)
  | shrBorrowDeadRight hσ hinner hd hc ih =>
      subst hσ
      exact absurd halσ.1 (lftDead_not_live hwf.lftWf hd)
  | shrLoanDeadRight hσ hd hinner ih =>
      subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrLoanDeadRight rfl hd hinner, hal⟩
      | enterSharedLoan hv hk hP hPi hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          exact ih hwf hacc_inner pre ρ hal halσ.2 hread hinner
      | _ => simp_all
  | _ =>
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, hwhole, hal⟩
      | _ => simp_all

theorem placeEval_shared {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω)
    (hvml : Env.VmlLinked Γ Ω)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (v : Value)
    (P₀ : BC.Projs) (_hP₀ : P = P₀) (τ₀ : BC.Value) (_hτ₀ : τ = τ₀) :
    k = .immut → ∀ (pre ρ : BC.Path), ToBC v σ →
      Value.AllLive Γ v → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧
      SharedSubtypeVT Γ Ω v_a τ ∧ Value.AllLive Γ v_a := by
  intro hk pre ρ hto hal hread
  subst k
  exact placeEval_shared_subtype hwf hacc (.immut rfl rfl) v
    (hwf.sharedSubtype_refl hvml hread hto) pre ρ hal
    (toBC_allLive hal hto) hread

theorem access_shared {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormed Γ Ω)
    (hvml : Env.VmlLinked Γ Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    ∃ v π' ρ',
      Place Γ Ω p .immut v π' ∧ SharedSubtypeVT Γ Ω v τ ∧
      EnvRead Ω ρ' v ∧ Value.AllLive Γ v := by
  cases hacc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      have hread : EnvRead Ω ⟨i_l, []⟩ v_bind :=
        EnvRead.base hl_l (Read.base rfl rfl)
      obtain ⟨v, π', hpe, hrel, hal_v⟩ :=
        placeEval_shared hwf hvml hacc v_bind _ rfl _ rfl rfl
          ⟨i_l, []⟩ ⟨i_l, []⟩ hto hal hread
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hread
      exact ⟨v, π', ρ', Place.base hf_l hl_l hpe, hrel, hread', hal_v⟩

theorem PlaceEval.then_empty {Ω : Env} {π π' π'' : BC.Path}
    {v v' out : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (hnext : PlaceEval Γ Ω π' v' [] k out π'') :
    PlaceEval Γ Ω π v P k out π'' := by
  induction h with
  | base hP hv =>
      subst hP; subst hv
      exact hnext
  | derefBox hv hP _ ih =>
      exact PlaceEval.derefBox hv hP (ih hnext)
  | derefMutBorrow hv hP hallow _ ih =>
      exact PlaceEval.derefMutBorrow hv hP hallow (ih hnext)
  | derefMutBorrowDerefCapa hv hP hk hread hle _ ih =>
      exact PlaceEval.derefMutBorrowDerefCapa hv hP hk hread hle (ih hnext)
  | derefShrBorrow hv hread hPk hallow _ ih =>
      exact PlaceEval.derefShrBorrow hv hread hPk hallow (ih hnext)
  | enterSharedLoan hv hk _ ih =>
      exact PlaceEval.enterSharedLoan hv hk (ih hnext)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact PlaceEval.enterVirtualMutLoan hv hallow (ih hnext)
  | enterVirtualBottom hv _ ih =>
      exact PlaceEval.enterVirtualBottom hv (ih hnext)
  | fieldFst hv hP _ ih =>
      exact PlaceEval.fieldFst hv hP (ih hnext)
  | fieldSnd hv hP _ ih =>
      exact PlaceEval.fieldSnd hv hP (ih hnext)

theorem PlaceEval.rebase {Ω : Env} {π π' : BC.Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') (ρ : BC.Path) :
    ∃ ρ', PlaceEval Γ Ω ρ v P k v' ρ' := by
  induction h generalizing ρ with
  | base hP hv =>
      exact ⟨ρ, PlaceEval.base hP hv⟩
  | derefBox hv hP _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.deref])
      exact ⟨ρ', PlaceEval.derefBox hv hP hpe⟩
  | derefMutBorrow hv hP hallow _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.deref])
      exact ⟨ρ', PlaceEval.derefMutBorrow hv hP hallow hpe⟩
  | derefMutBorrowDerefCapa hv hP hk hread hle _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.deref])
      exact ⟨ρ', PlaceEval.derefMutBorrowDerefCapa hv hP hk hread hle hpe⟩
  | derefShrBorrow hv hread hPk hallow hpe ih =>
      exact ⟨_, PlaceEval.derefShrBorrow hv hread hPk hallow hpe⟩
  | enterSharedLoan hv hk _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.loan])
      exact ⟨ρ', PlaceEval.enterSharedLoan hv hk hpe⟩
  | enterVirtualMutLoan hv hallow _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.loan])
      exact ⟨ρ', PlaceEval.enterVirtualMutLoan hv hallow hpe⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.bot])
      exact ⟨ρ', PlaceEval.enterVirtualBottom hv hpe⟩
  | fieldFst hv hP _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.fst])
      exact ⟨ρ', PlaceEval.fieldFst hv hP hpe⟩
  | fieldSnd hv hP _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.snd])
      exact ⟨ρ', PlaceEval.fieldSnd hv hP hpe⟩

theorem PlaceEval.enter_output_sharedLoan {Ω : Env} {π π' : BC.Path}
    {v v_l : Value} {P : Projs} {ℓ : LoanId} {α : Lifetime}
    (h : PlaceEval Γ Ω π v P .immut (.shrLoan ℓ α v_l) π') :
    PlaceEval Γ Ω π v P .immut v_l (π' ++ [BC.PathElem.loan]) :=
  h.then_empty (PlaceEval.enterSharedLoan rfl (by decide) (PlaceEval.base rfl rfl))

theorem Place.enter_output_sharedLoan {Ω : Env} {p : BC.Place} {π : BC.Path}
    {v_l : Value} {ℓ : LoanId} {α : Lifetime}
    (h : Place Γ Ω p .immut (.shrLoan ℓ α v_l) π) :
    Place Γ Ω p .immut v_l (π ++ [BC.PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook hpe.enter_output_sharedLoan

theorem Place.enter_output_virtualBottom {Ω : Env} {p : BC.Place} {π : BC.Path}
    {v : Value} {τ : BC.Value}
    (h : Place Γ Ω p .immut (.bot (some v) τ) π) :
    Place Γ Ω p .immut v (π ++ [BC.PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterVirtualBottom rfl (PlaceEval.base rfl rfl)))

theorem Place.enter_output_virtualMutLoan {Ω : Env} {p : BC.Place} {π : BC.Path}
    {v : Value} {α_s α : Lifetime} {τ_s τ_f : BC.Value}
    (h : Place Γ Ω p .immut (.virtualMutLoan α_s α v τ_s τ_f) π) :
    Place Γ Ω p .immut v (π ++ [BC.PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterVirtualMutLoan rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

/-
theorem Place.normalize_sharedBorrow {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : BC.Path} {β : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT Γ v (.shrBorrow β τ))
    (hal : Value.AllLive Γ v) :
    ∃ ℓ P α τ₀ π' ρ',
      Place Γ Ω p .immut (.shrBorrow ℓ P α τ₀) π' ∧
      BC.LftGe Γ α β ∧ BC.SharedSubtype Γ τ₀ τ ∧
      EnvRead Ω ρ' (.shrBorrow ℓ P α τ₀) := by
  obtain ⟨σ, hto, hss⟩ := hrel
  cases hss with
  | refl he =>
      subst he
      obtain ⟨ℓ, P, hv⟩ := toBC_shrBorrow_inv hto
      subst hv
      obtain ⟨ρ, hread⟩ := hpl.envRead
      exact ⟨ℓ, P, β, τ, π, ρ, hpl, BC.LftLe.refl rfl,
        BC.SharedSubtype.refl rfl, hread⟩
  | shrBorrow hv ht hle hinner =>
      subst hv
      injection ht with hβ hτ
      subst hβ; subst hτ
      obtain ⟨ℓ, P, hv⟩ := toBC_shrBorrow_inv hto
      subst hv
      obtain ⟨ρ, hread⟩ := hpl.envRead
      exact ⟨ℓ, P, _, _, π, ρ, hpl, hle, hinner, hread⟩
  | shrLoanLeft hv ht hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, v_l, hv, hto_l⟩ := toBC_shrLoan_inv hto
      subst hv
      exact Place.normalize_sharedBorrow hwf hpl.enter_output_sharedLoan
        ⟨_, hto_l, hinner⟩ hal.2
  | mutLoanDeadLeft hv ht hdead hinner =>
      subst hv
      rcases toBC_mutLoan_inv hto with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
  | _ => simp_all
termination_by sizeOf v
decreasing_by all_goals decreasing_tactic

theorem Place.normalize_sharedLoan {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : BC.Path} {β : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT Γ v (.shrLoan β τ))
    (hal : Value.AllLive Γ v)
    (halτ : BC.Value.AllLive Γ (.shrLoan β τ)) :
    ∃ ℓ α v_l τ₀ π' ρ',
      Place Γ Ω p .immut (.shrLoan ℓ α v_l) π' ∧
      BC.LftGe Γ α β ∧ ToBC v_l τ₀ ∧ BC.SharedSubtype Γ τ₀ τ ∧
      EnvRead Ω ρ' (.shrLoan ℓ α v_l) := by
  obtain ⟨σ, hto, hss⟩ := hrel
  cases hss with
  | refl he =>
      subst he
      obtain ⟨ℓ, v_l, hv, hto_l⟩ := toBC_shrLoan_inv hto
      subst hv
      obtain ⟨ρ, hread⟩ := hpl.envRead
      exact ⟨ℓ, β, v_l, τ, π, ρ, hpl, BC.LftLe.refl rfl, hto_l,
        BC.SharedSubtype.refl rfl, hread⟩
  | shrLoan hv ht hle hinner =>
      subst hv
      injection ht with hβ hτ
      subst hβ; subst hτ
      obtain ⟨ℓ, v_l, hv, hto_l⟩ := toBC_shrLoan_inv hto
      subst hv
      obtain ⟨ρ, hread⟩ := hpl.envRead
      exact ⟨ℓ, _, v_l, _, π, ρ, hpl, hle, hto_l, hinner, hread⟩
  | shrLoanLeft hv ht hinner =>
      subst hv; subst ht
      obtain ⟨ℓ, v_l, hv, hto_l⟩ := toBC_shrLoan_inv hto
      subst hv
      exact Place.normalize_sharedLoan hwf hpl.enter_output_sharedLoan
        ⟨_, hto_l, hinner⟩ hal.2 halτ
  | mutLoanDeadLeft hv ht hdead hinner =>
      subst hv
      rcases toBC_mutLoan_inv hto with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
  | shrLoanDeadRight hv ht hdead hinner =>
      subst hv
      injection ht with hβ hτ
      subst hβ; subst hτ
      exact absurd halτ.1 (lftDead_not_live hwf.lftWf hdead)
  | _ => simp_all
termination_by sizeOf v
decreasing_by all_goals decreasing_tactic
-/

theorem Place.normalize_sharedBorrow {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : BC.Path} {β : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT Γ Ω v (.shrBorrow β τ))
    (hal : Value.AllLive Γ v) (hβlive : BC.LftLive Γ β) :
    ∃ ℓ P α τ_b π_b ρ_b π_l π_a γ v_l v_a,
      Place Γ Ω p .immut (.shrBorrow ℓ P α τ_b) π_b ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ P α τ_b) ∧
      EnvRead Ω π_l (.shrLoan ℓ γ v_l) ∧
      BC.Path.Disjoint π_l ρ_b ∧ BC.LftGe Γ γ β ∧
      PlaceEval Γ Ω π_l v_l P (.deref β) v_a π_a ∧
      SharedSubtypeVT Γ Ω v_a τ := by
  generalize htarget : BC.Value.shrBorrow β τ = target at hrel
  induction hrel generalizing p π with
  | shrBorrow hv hτ hEl hpe hinner hle ih =>
      subst hv
      injection (htarget.trans hτ) with hβ hτ'
      subst hβ; subst hτ'
      obtain ⟨ρ_b, hread_b⟩ := hpl.envRead
      obtain ⟨π_l₀, π_a₀, γ₀, v_l₀, v_a₀, hEl₀, hd₀, hle₀,
          hpe₀, hrel₀⟩ := hwf.sbToSl hread_b
      have hpath := hwf.slUnique hEl₀ hEl
      subst hpath
      exact ⟨_, _, _, _, π, ρ_b, _, _, _, _, _, hpl, hread_b,
        hEl, hd₀, hle, hpe, hinner⟩
  | botEnter hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualBottom hal hβlive htarget
  | shrLoanLeft hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_sharedLoan hal.2 hβlive htarget
  | mutLoanDeadLeft hv hd hs =>
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf.lftWf hd)
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualMutLoan hal.2.2.1 hβlive htarget
  | virtualMutLoanDeadLeft hv hd hs =>
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf.lftWf hd)
  | shrBorrowDeadRight hτ hinner hd hc ih =>
      injection (htarget.trans hτ) with hβ hτ'
      subst hβ
      subst hτ'
      exact absurd hβlive (lftDead_not_live hwf.lftWf hd)
  | _ => simp_all [BC.Literal.Val.toType]

theorem Place.normalize_sharedLoan {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : BC.Path} {β : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT Γ Ω v (.shrLoan β τ))
    (hal : Value.AllLive Γ v)
    (halτ : BC.Value.AllLive Γ (.shrLoan β τ)) :
    ∃ ℓ α v_l π_l ρ_l,
      Place Γ Ω p .immut (.shrLoan ℓ α v_l) π_l ∧
      BC.LftGe Γ α β ∧ SharedSubtypeVT Γ Ω v_l τ ∧
      EnvRead Ω ρ_l (.shrLoan ℓ α v_l) := by
  generalize htarget : BC.Value.shrLoan β τ = target at hrel
  induction hrel generalizing p π with
  | shrLoan hv hτ hle hinner ih =>
      subst hv
      injection (htarget.trans hτ) with hβ hτ'
      subst hβ; subst hτ'
      obtain ⟨ρ_l, hread_l⟩ := hpl.envRead
      exact ⟨_, _, _, π, ρ_l, hpl, hle, hinner, hread_l⟩
  | botEnter hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualBottom hal halτ htarget
  | shrLoanLeft hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_sharedLoan hal.2 halτ htarget
  | mutLoanDeadLeft hv hd hs =>
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf.lftWf hd)
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualMutLoan hal.2.2.1 halτ htarget
  | virtualMutLoanDeadLeft hv hd hs =>
      subst hv
      exact absurd hal.1 (lftDead_not_live hwf.lftWf hd)
  | shrLoanDeadRight hτ hd hinner ih =>
      injection (htarget.trans hτ) with hβ hτ'
      subst hβ; subst hτ'
      exact absurd halτ.1 (lftDead_not_live hwf.lftWf hd)
  | _ => simp_all [BC.Literal.Val.toType]

end BorrowCheck.LLBCA
