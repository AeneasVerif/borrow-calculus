/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess — place-access simulation for
  `.noShrDeref` (used by Rv-SharedBorrow-Fresh).

  `.noShrDeref` never dereferences a shared borrow. `Subtype-SharedLoan-Right` is handled by
  recursively evaluating the same concrete value because the corresponding loan wrapper is
  virtual and consumes no LLBC^α place projection.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-- A `.noShrDeref` place evaluation corresponds to a structural `Read` on the same binding.
    Unlike `.mut`, the read path may contain `loan` elements (from `enterSharedLoan`). -/
theorem placeEval_shared_read {Ω : Env} {π π' : Path} {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Ω π v P k v' π') :
    k = .noShrDeref → ∃ Pi : PathElems, π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ Read v Pi v' := by
  induction h with
  | base hP hv => intro _; subst hv; exact ⟨[], by simp, Read.base rfl rfl⟩
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.deref :: Pi, by rw [hπ]; simp [List.append_assoc], Read.derefBox hv rfl hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α τ_p P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.deref :: Pi, by rw [hπ]; simp [List.append_assoc], Read.derefMutBorrow hv rfl hread⟩
  | derefShrBorrow _ _ _ _ _ =>
      intro hk
      simp at hk
  | @enterSharedLoan π π' v v₀ v' ℓ α P k hv hkne _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.loan :: Pi, by rw [hπ]; simp [List.append_assoc], Read.shrLoan hv rfl hread⟩
  | @enterVirtualBottom π π' v v₀ v' τ P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.loan :: Pi, by rw [hπ]; simp [List.append_assoc],
        Read.bot hv rfl hread⟩
  | @fieldFst π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.fst :: Pi, by rw [hπ]; simp [List.append_assoc], Read.fieldFst hv rfl hread⟩
  | @fieldSnd π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.snd :: Pi, by rw [hπ]; simp [List.append_assoc], Read.fieldSnd hv rfl hread⟩

/-- From a `.noShrDeref` `Place` reaching value `v` at path `⟨i, Pi⟩`, an `EnvWrite` of any new value
    exists at that path. -/
theorem writeExists_of_place_shared {Ω : Env} {p : BC.Place} {v : Value} {i : Nat} {Pi : PathElems}
    (h : Place Ω p .noShrDeref v ⟨i, Pi⟩) :
    ∀ nv, ∃ Ω', EnvWrite Ω ⟨i, Pi⟩ nv Ω' := by
  intro nv
  cases h with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hπ, hread⟩ := placeEval_shared_read hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨hpos, hPi⟩ := hπ
      subst hpos; subst hPi
      obtain ⟨out, hw⟩ := read_write_exists hread nv
      exact ⟨_, EnvWrite.base hlook hw rfl⟩

/-- Structural place-evaluation simulation for `.noShrDeref`. -/
theorem placeEval_sim_shared {Γ : LftCtx} {Ω_l : Env} (hwf : Env.WellFormed Γ Ω_l)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ' : BC.Value} {Pi : PathElems}
    (hbc : BC.Access σ P k τ' Pi) :
    k = .noShrDeref → ∀ (v : Value) (pre : Path), HasType Γ v σ → Value.AllLive Γ v →
      ∃ v' π', PlaceEval Ω_l pre v P (.noShrDeref : Capa) v' π' ∧
               HasType Γ v' τ' ∧ Value.AllLive Γ v' := by
  induction hbc with
  | base hp hτ hpi =>
      intro _ v pre hty hal; subst hp; subst hτ; subst hpi
      exact ⟨v, pre, PlaceEval.base rfl rfl, hty, hal⟩
  | derefBox hv0 hps hps' _ ih =>
      intro hk v pre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨v_i, hveq, hty_i, hal_i⟩ := hasType_box_inv hwf.lftWf hal hty
      subst hveq
      obtain ⟨v', π', hpe, hty', hal'⟩ := ih hk v_i (pre ++ [PathElem.deref]) hty_i hal_i
      exact ⟨v', π', PlaceEval.derefBox (Ω := Ω_l) (π := pre) rfl rfl hpe, hty', hal'⟩
  | derefMutBorrow hv0 hps hps' _ ih =>
      intro hk v pre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨ℓ, β, σ_p, v_cur, hveq, hty_c, hal_c⟩ := hasType_mutBorrow_inv hwf.lftWf hal hty
      subst hveq
      obtain ⟨v', π', hpe, hty', hal'⟩ := ih hk v_cur (pre ++ [PathElem.deref]) hty_c hal_c
      exact ⟨v', π', PlaceEval.derefMutBorrow (Ω := Ω_l) (π := pre) rfl rfl hpe, hty', hal'⟩
  | derefSharedBorrow _ _ _ _ _ =>
      intro hk
      simp at hk
  | enterSharedLoan hv0 hkne hps hps' _ ih =>
      intro hk v pre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨s, hto, hsub⟩ := hty
      rcases subtype_shrLoan_right_inv hsub with
        ⟨ρ', τ0, hσ, hs⟩ | hresid | ⟨ρ', τ0, hml, hdead⟩ | ⟨ρ', τ0, hsl, hdead⟩
      · subst hσ
        obtain ⟨ℓ, v_inner, hv, hto_inner⟩ := toBC_shrLoan_inv hto
        subst hv
        obtain ⟨v', π', hpe, hty', hal'⟩ :=
          ih hk v_inner (pre ++ [PathElem.loan]) ⟨τ0, hto_inner, hs⟩ hal.2
        exact ⟨v', π', PlaceEval.enterSharedLoan (Ω := Ω_l) (π := pre) rfl (by decide) hpe, hty', hal'⟩
      · -- `Subtype-SharedLoan-Right`: value subtypes the loan body but is not a loan
        exact ih hk v pre ⟨s, hto, hresid⟩ hal
      · rcases toBC_mutLoan_inv (hml ▸ hto) with ⟨_, hv⟩ | ⟨_, hv⟩
        · subst hv; exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
        · subst hv; exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
      · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv
        exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
  | fieldFst hv0 hps hps' _ ih =>
      intro hk v pre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨v₁, v₂, hveq, hty1, _, hal1, _⟩ := hasType_pair_inv hwf.lftWf hal hty
      subst hveq
      obtain ⟨v', π', hpe, hty', hal'⟩ := ih hk v₁ (pre ++ [PathElem.fst]) hty1 hal1
      exact ⟨v', π', PlaceEval.fieldFst (Ω := Ω_l) (π := pre) rfl rfl hpe, hty', hal'⟩
  | fieldSnd hv0 hps hps' _ ih =>
      intro hk v pre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨v₁, v₂, hveq, _, hty2, _, hal2⟩ := hasType_pair_inv hwf.lftWf hal hty
      subst hveq
      obtain ⟨v', π', hpe, hty', hal'⟩ := ih hk v₂ (pre ++ [PathElem.snd]) hty2 hal2
      exact ⟨v', π', PlaceEval.fieldSnd (Ω := Ω_l) (π := pre) rfl rfl hpe, hty', hal'⟩

/-- **Place-access simulation for `.noShrDeref`.** From a BC access, the invariant, and
    env-subtyping, there is a matching LLBC^α place evaluation whose accessed value subtypes the
    BC accessed type. -/
theorem access_sim_shared {Γ : LftCtx} {Ω_l : Env} {Ω_r : BC.Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hbc : BC.EnvAccess Ω_r p .noShrDeref τ ⟨i_r, Pi⟩) :
    ∃ v π', Place Ω_l p .noShrDeref v π' ∧ HasType Γ v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hty⟩ := bindingsSubtype_resolve hsub hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hmem : pr ∈ Ω_l.bindings := List.mem_of_getElem? hpr
      have hal : Value.AllLive Γ v_bind := hpr2 ▸ hwf.allLive pr hmem
      obtain ⟨v', π', hpe, hty', hal'⟩ :=
        placeEval_sim_shared hwf hacc rfl v_bind ⟨i_l, []⟩ hty hal
      exact ⟨v', π', Place.base hf_l hl_l hpe, hty', hal'⟩

end BorrowCheck.LLBCA
