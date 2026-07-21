import BorrowCheck.LLBCA.Proofs.Sim.Operand.Exact

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
mutual

theorem placeEval_shared_subtype_exact {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω)
    {σ₀ σ : BC.Value} {P : BC.Projs} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access σ P .immut τ Pi)
    (hss : BC.SharedSubtype Γ σ₀ σ) (v : Value) :
    ∀ (pre ρ : BC.Path), ToBC v σ₀ →
      Value.AllLive Γ v → BC.Value.AllLive Γ σ → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Ω pre v P .immut v_a π' ∧
      SharedSubtypeVT Γ v_a τ ∧ Value.AllLive Γ v_a := by
  intro pre ρ hto hal halσ hread
  have hwhole := hss
  cases hss with
  | refl he =>
      subst he
      exact placeEval_shared_exact hwf hacc v _ rfl _ rfl rfl pre ρ hto hal hread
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
            placeEval_shared_subtype_exact hwf hinner hcur v_cur
              (pre ++ [BC.PathElem.deref])
              ⟨ρ.pos, ρ.projs ++ [BC.PathElem.deref]⟩
              hto_cur hal.2.2 halσ.2.2
              (hread.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, π', PlaceEval.derefMutBorrow rfl rfl hpe, hrel, hal_a⟩
      | _ => simp_all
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
          obtain ⟨σ_a, hto_a, hss_a⟩ := hrel
          have hss_a' := BC.SharedSubtype.trans hss_a hcur
          obtain ⟨ρ_a, hreal⟩ := hpe_prefix.envRead_output
            (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          obtain ⟨v_o, π', hpe, hrel_o, hal_o⟩ :=
            placeEval_shared_subtype_exact hwf hinner hss_a' v_a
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
            placeEval_shared_subtype_exact hwf hinner hcur v_i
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
        placeEval_shared_subtype_exact hwf hacc hcur v_i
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
            placeEval_shared_subtype_exact hwf hinner hcur v_i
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
            placeEval_shared_subtype_exact hwf hinner h₁ v₁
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
            placeEval_shared_subtype_exact hwf hinner h₂ v₂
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

theorem placeEval_shared_exact {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed Γ Ω)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access σ P k τ Pi) (v : Value)
    (P₀ : BC.Projs) (hP₀ : P = P₀) (τ₀ : BC.Value) (hτ₀ : τ = τ₀) :
    k = .immut → ∀ (pre ρ : BC.Path), ToBC v σ →
      Value.AllLive Γ v → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Ω pre v P .immut v_a π' ∧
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
        placeEval_shared_exact hwf hinner v_i _ rfl τ₀ hτ₀ hk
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
        placeEval_shared_exact hwf hinner v_i _ rfl τ₀ hτ₀ hk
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
      obtain ⟨σ_a, hto_a, hss_a⟩ := hrel
      obtain ⟨ρ_a, hreal⟩ := hpe_prefix.envRead_output
        (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      obtain ⟨v_o, π', hpe, hrel_o, hal_o⟩ :=
        placeEval_shared_subtype_exact hwf hinner hss_a v_a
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
        placeEval_shared_exact hwf hinner v_i _ rfl τ₀ hτ₀ hk'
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
        placeEval_shared_exact hwf hinner v₁ _ rfl τ₀ hτ₀ hk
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
        placeEval_shared_exact hwf hinner v₂ _ rfl τ₀ hτ₀ hk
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

theorem access_shared_exact {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormed Γ Ω)
    (hacc : BC.EnvAccess Ω.toBC p .immut τ π) :
    ∃ v π' ρ',
      Place Ω p .immut v π' ∧ SharedSubtypeVT Γ v τ ∧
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
        placeEval_shared_exact hwf hacc v_bind _ rfl _ rfl rfl
          ⟨i_l, []⟩ ⟨i_l, []⟩ hto hal hread
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hread
      exact ⟨v, π', ρ', Place.base hf_l hl_l hpe, hrel, hread', hal_v⟩

theorem PlaceEval.then_empty {Ω : Env} {π π' π'' : BC.Path}
    {v v' out : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Ω π v P k v' π')
    (hnext : PlaceEval Ω π' v' [] k out π'') :
    PlaceEval Ω π v P k out π'' := by
  induction h with
  | base hP hv =>
      subst hP; subst hv
      exact hnext
  | derefBox hv hP _ ih =>
      exact PlaceEval.derefBox hv hP (ih hnext)
  | derefMutBorrow hv hP _ ih =>
      exact PlaceEval.derefMutBorrow hv hP (ih hnext)
  | derefShrBorrow hv hread hPk _ ih =>
      exact PlaceEval.derefShrBorrow hv hread hPk (ih hnext)
  | enterSharedLoan hv hk _ ih =>
      exact PlaceEval.enterSharedLoan hv hk (ih hnext)
  | enterVirtualBottom hv _ ih =>
      exact PlaceEval.enterVirtualBottom hv (ih hnext)
  | fieldFst hv hP _ ih =>
      exact PlaceEval.fieldFst hv hP (ih hnext)
  | fieldSnd hv hP _ ih =>
      exact PlaceEval.fieldSnd hv hP (ih hnext)

theorem PlaceEval.rebase {Ω : Env} {π π' : BC.Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Ω π v P k v' π') (ρ : BC.Path) :
    ∃ ρ', PlaceEval Ω ρ v P k v' ρ' := by
  induction h generalizing ρ with
  | base hP hv =>
      exact ⟨ρ, PlaceEval.base hP hv⟩
  | derefBox hv hP _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.deref])
      exact ⟨ρ', PlaceEval.derefBox hv hP hpe⟩
  | derefMutBorrow hv hP _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.deref])
      exact ⟨ρ', PlaceEval.derefMutBorrow hv hP hpe⟩
  | derefShrBorrow hv hread hPk hpe ih =>
      exact ⟨_, PlaceEval.derefShrBorrow hv hread hPk hpe⟩
  | enterSharedLoan hv hk _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.loan])
      exact ⟨ρ', PlaceEval.enterSharedLoan hv hk hpe⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.loan])
      exact ⟨ρ', PlaceEval.enterVirtualBottom hv hpe⟩
  | fieldFst hv hP _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.fst])
      exact ⟨ρ', PlaceEval.fieldFst hv hP hpe⟩
  | fieldSnd hv hP _ ih =>
      obtain ⟨ρ', hpe⟩ := ih (ρ ++ [BC.PathElem.snd])
      exact ⟨ρ', PlaceEval.fieldSnd hv hP hpe⟩

theorem PlaceEval.enter_output_sharedLoan {Ω : Env} {π π' : BC.Path}
    {v v_l : Value} {P : Projs} {ℓ : LoanId} {α : Lifetime}
    (h : PlaceEval Ω π v P .immut (.shrLoan ℓ α v_l) π') :
    PlaceEval Ω π v P .immut v_l (π' ++ [BC.PathElem.loan]) :=
  h.then_empty (PlaceEval.enterSharedLoan rfl (by decide) (PlaceEval.base rfl rfl))

theorem Place.enter_output_sharedLoan {Ω : Env} {p : BC.Place} {π : BC.Path}
    {v_l : Value} {ℓ : LoanId} {α : Lifetime}
    (h : Place Ω p .immut (.shrLoan ℓ α v_l) π) :
    Place Ω p .immut v_l (π ++ [BC.PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook hpe.enter_output_sharedLoan

theorem Place.normalize_sharedBorrow {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : BC.Path} {β : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormed Γ Ω)
    (hpl : Place Ω p .immut v π)
    (hrel : SharedSubtypeVT Γ v (.shrBorrow β τ))
    (hal : Value.AllLive Γ v) :
    ∃ ℓ P α τ₀ π' ρ',
      Place Ω p .immut (.shrBorrow ℓ P α τ₀) π' ∧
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
    (hpl : Place Ω p .immut v π)
    (hrel : SharedSubtypeVT Γ v (.shrLoan β τ))
    (hal : Value.AllLive Γ v)
    (halτ : BC.Value.AllLive Γ (.shrLoan β τ)) :
    ∃ ℓ α v_l τ₀ π' ρ',
      Place Ω p .immut (.shrLoan ℓ α v_l) π' ∧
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

end BorrowCheck.LLBCA
