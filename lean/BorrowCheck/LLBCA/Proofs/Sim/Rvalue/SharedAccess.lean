/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess — place-access simulation for the `.shared`
  capability (used by Rv-SharedBorrow-Fresh).

  Mirrors `placeEval_sim_read` (see `Operand/OpCopy.lean`) for the `.shared` capability. Unlike
  `.read`, the `.shared` capability never *dereferences* a shared borrow (BC's
  `derefSharedBorrow`/`select*` rules require `read`/`rshared`), so the shared-borrow environment
  jump is vacuous here. The only residual is the `Subtype-SharedLoan-Right` sub-case of shared-loan
  entry (a value subtyping a shared-loan type without being a shared loan), identical to the
  documented gap in `OpCopy`.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-- A `.shared` place evaluation corresponds to a structural `Read` on the same binding (the
    `.shared` capability never jumps to another binding: `derefShrBorrow`/`select*` require
    `read`/`rshared`). Unlike `.mut`, the read path may contain `loan` elements (from
    `enterSharedLoan`). -/
theorem placeEval_shared_read {Ω : Env} {π π' : Path} {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Ω π v P k v' π') :
    k = .shared → ∃ Pi : PathElems, π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ Read v Pi v' := by
  induction h with
  | base hP hv _ => intro _; subst hv; exact ⟨[], by simp, Read.base rfl rfl⟩
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.deref :: Pi, by rw [hπ]; simp [List.append_assoc], Read.derefBox hv rfl hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α τ_p P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.deref :: Pi, by rw [hπ]; simp [List.append_assoc], Read.derefMutBorrow hv rfl hread⟩
  | derefShrBorrow _ hk' _ _ _ _ =>
      intro hk; subst hk; rcases hk' with h | ⟨t, h⟩ <;> exact absurd h (by simp)
  | @enterSharedLoan π π' v v₀ v' ℓ α P k hv hkne _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.loan :: Pi, by rw [hπ]; simp [List.append_assoc], Read.shrLoan hv rfl hread⟩
  | selectSharedBorrow _ _ _ _ => intro hk; simp at hk
  | selectSharedLoan _ _ => intro hk; simp at hk
  | @fieldFst π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.fst :: Pi, by rw [hπ]; simp [List.append_assoc], Read.fieldFst hv rfl hread⟩
  | @fieldSnd π π' v v₁ v₂ v' P Q k hv hP _ ih =>
      intro hk; obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨PathElem.snd :: Pi, by rw [hπ]; simp [List.append_assoc], Read.fieldSnd hv rfl hread⟩

/-- From a `.shared` `Place` reaching value `v` at path `⟨i, Pi⟩`, an `EnvWrite` of any new value
    exists at that path. -/
theorem writeExists_of_place_shared {Ω : Env} {p : BC.Place} {v : Value} {i : Nat} {Pi : PathElems}
    (h : Place Ω p .shared v ⟨i, Pi⟩) :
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

/-- Structural place-evaluation simulation for the `.shared` capability. -/
theorem placeEval_sim_shared {Γ : LftCtx} {Ω_l : Env} (hwf : Env.WellFormed Γ Ω_l)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ' : BC.Value} {Pi : PathElems}
    (hbc : BC.Access σ P k τ' Pi) :
    k = .shared → ∀ (v : Value) (pre : Path), HasType Γ v σ → Value.AllLive Γ v →
      ∃ v' π', PlaceEval Ω_l pre v P (.shared : Capa) v' π' ∧
               HasType Γ v' τ' ∧ Value.AllLive Γ v' := by
  induction hbc with
  | base hp hτ hpi _ =>
      intro _ v pre hty hal; subst hp; subst hτ; subst hpi
      exact ⟨v, pre, PlaceEval.base rfl rfl (Or.inr (Or.inr (Or.inl rfl))), hty, hal⟩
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
  | derefSharedBorrow _ hcond _ _ _ =>
      intro hk; subst hk
      rcases hcond with h | ⟨β, h⟩ <;> simp at h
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
        sorry
      · obtain ⟨_, hv⟩ := toBC_mutLoan_inv (hml ▸ hto); subst hv
        exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
      · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv
        exact absurd hal.1 (lftDead_not_live hwf.lftWf hdead)
  | selectSharedBorrow _ _ _ _ => intro hk; simp at hk
  | selectSharedLoan _ _ _ => intro hk; simp at hk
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

/-- **Place-access simulation for `.shared`.** From a BC shared place access, the invariant, and
    env-subtyping, there is a matching LLBC^α place evaluation whose accessed value subtypes the
    BC accessed type. -/
theorem access_sim_shared {Γ : LftCtx} {Ω_l : Env} {Ω_r : BC.Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hbc : BC.EnvAccess Ω_r p .shared τ ⟨i_r, Pi⟩) :
    ∃ v π', Place Ω_l p .shared v π' ∧ HasType Γ v τ ∧ Value.AllLive Γ v := by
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
