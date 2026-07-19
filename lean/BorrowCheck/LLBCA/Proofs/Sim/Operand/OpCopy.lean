/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.OpCopy — Operand simulation: the copy case (Op-Copy).

  Given BC's `EnvAccess Ω_r p .read τ π` and `Copy τ τ'`, build the LLBC^α copy: access the place
  (`access_sim_read`), copy the accessed value (`copy_value_sim`), and conclude. The environment
  is unchanged.

  DOCUMENTED `sorry`s (all others proved):
  * `copy_value_sim`: two cases needing calculus changes — a mutable borrow typed at a
    shared-borrow type (`Subtype-MutableToSharedBorrow`); and a value subtyping a shared-loan type
    without being a shared loan (`Subtype-SharedLoan-Right`).
  * `placeEval_sim_read`: the shared-borrow dereference environment jump (needs the `sbToSl`
    invariant bridge), and the same `Subtype-SharedLoan-Right` residual for shared-loan entry.
  * `opCopy_sim`: `WellFormedVal Γ v' Ω_l` — prepending the copied value preserves the invariant;
    needs a Copy/read correspondence relating the copied value's shared borrows to loans in `Ω_l`.
-/
import BorrowCheck.LLBCA.Proofs.Sim.AccessSim
import BorrowCheck.LLBCA.Proofs.Sim.Statements
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-! ### ToBC / subtyping inversions for shared borrows and loans -/

theorem toBC_shrBorrow_inv {v : Value} {α : Lifetime} {τ_b : BC.Value}
    (h : ToBC v (.shrBorrow α τ_b)) :
    ∃ ℓ P, v = .shrBorrow ℓ P α τ_b := by
  cases h with
  | shrBorrow hv hτ => injection hτ with h1 h2; subst h1; subst h2; exact ⟨_, _, hv⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

/-- Inversion of subtyping into a shared-borrow type. Either the subtype is a shared borrow, a
    mutable borrow (via `Subtype-MutableToSharedBorrow`), or a loan under a dead lifetime. -/
theorem subtype_shrBorrow_right_inv {Γ : LftCtx} {σ : BC.Value} {β : Lifetime} {τ' : BC.Value}
    (h : BC.Subtype Γ σ (.shrBorrow β τ')) :
    (∃ α τ, σ = .shrBorrow α τ)
    ∨ (∃ α τ_p τ_c, σ = .mutBorrow α τ_p τ_c)
    ∨ (∃ α τ, σ = .mutLoan α τ ∧ BC.LftDead Γ α)
    ∨ (∃ α τ, σ = .shrLoan α τ ∧ BC.LftDead Γ α) := by
  cases h with
  | refl he => exact Or.inl ⟨_, _, he⟩
  | shrBorrow hv0 _ _ _ => exact Or.inl ⟨_, _, hv0⟩
  | mutToShrBorrow hv0 _ _ _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, hv0⟩)
  | mutBorrow _ hb _ _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | litBot _ hb _ => simp at hb
  | mutBorrowBot _ hb _ _ _ => simp at hb
  | shrBorrowBot _ hb _ => simp at hb
  | botBot _ hb _ => simp at hb
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hdead⟩))
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, hv0, hdead⟩))
  | mutLoanRight _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

/-- Inversion of subtyping into a shared-loan type. Either the subtype is a shared loan (`refl`
    or `Subtype-SharedLoan`), a value subtyping the loan body (`Subtype-SharedLoan-Right`), or a
    loan under a dead lifetime. -/
theorem subtype_shrLoan_right_inv {Γ : LftCtx} {σ : BC.Value} {β : Lifetime} {τ' : BC.Value}
    (h : BC.Subtype Γ σ (.shrLoan β τ')) :
    (∃ α τ, σ = .shrLoan α τ ∧ BC.Subtype Γ τ τ')
    ∨ (BC.Subtype Γ σ τ')
    ∨ (∃ α τ, σ = .mutLoan α τ ∧ BC.LftDead Γ α)
    ∨ (∃ α τ, σ = .shrLoan α τ ∧ BC.LftDead Γ α) := by
  cases h with
  | refl he => subst he; exact Or.inl ⟨_, _, rfl, BC.Subtype.refl rfl⟩
  | shrLoan hv0 hv1 _ hs => injection hv1 with hβ hτ; subst hβ; subst hτ; exact Or.inl ⟨_, _, hv0, hs⟩
  | shrLoanRight hv0 hv1 hs =>
      subst hv0; injection hv1 with _ hτ; subst hτ; exact Or.inr (Or.inl hs)
  | mutBorrow _ hb _ _ _ => simp at hb
  | mutToShrBorrow _ hb _ _ _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | litBot _ hb _ => simp at hb
  | mutBorrowBot _ hb _ _ _ => simp at hb
  | shrBorrowBot _ hb _ => simp at hb
  | botBot _ hb _ => simp at hb
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr (Or.inl ⟨_, _, hv0, hdead⟩))
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr (Or.inr ⟨_, _, hv0, hdead⟩))
  | mutLoanRight _ hb _ => simp at hb

/-- **Canonical forms for shared borrows.** Under the liveness invariant, a value of
    shared-borrow type is a shared borrow or (via `mutToShrBorrow`) a mutable borrow. -/
theorem canonical_forms_shrBorrow {Γ : LftCtx} {v : Value} {β : Lifetime} {τ_b : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (h : HasType Γ v (.shrBorrow β τ_b)) :
    (∃ ℓ P α τ, v = .shrBorrow ℓ P α τ) ∨ (∃ ℓ α τ_p v_c, v = .mutBorrow ℓ α τ_p v_c) := by
  obtain ⟨σ, hto, hsub⟩ := h
  rcases subtype_shrBorrow_right_inv hsub with
    ⟨α, τ, hσ⟩ | ⟨α, τ_p, τ_c, hσ⟩ | ⟨α, τ, hml, hdead⟩ | ⟨α, τ, hsl, hdead⟩
  · subst hσ; obtain ⟨ℓ, P, hv⟩ := toBC_shrBorrow_inv hto; exact Or.inl ⟨_, _, _, _, hv⟩
  · subst hσ; obtain ⟨ℓ, v_c, hv, _⟩ := toBC_mutBorrow_inv hto; exact Or.inr ⟨_, _, _, _, hv⟩
  · obtain ⟨_, hv⟩ := toBC_mutLoan_inv (hml ▸ hto); subst hv
    exact absurd hal.1 (lftDead_not_live hwf hdead)
  · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv
    exact absurd hal.1 (lftDead_not_live hwf hdead)

/-- Combining two typed components into a typed pair. -/
theorem hasType_pair {Γ : LftCtx} {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value}
    (h₁ : HasType Γ v₁ τ₁) (h₂ : HasType Γ v₂ τ₂) :
    HasType Γ (.pair v₁ v₂) (.pair τ₁ τ₂) := by
  obtain ⟨σ₁, hto1, hs1⟩ := h₁
  obtain ⟨σ₂, hto2, hs2⟩ := h₂
  exact ⟨.pair σ₁ σ₂, ToBC.pair rfl rfl hto1 hto2, BC.Subtype.pair rfl rfl hs1 hs2⟩

/-- **Copy value simulation.** Given a BC copy `Copy τ τ'` and an LLBC^α value `v` of type `τ`,
    there is a copied LLBC^α value `v'` with `Copy v v'` and `HasType v' τ'`.

    Two cases are left as `sorry` pending calculus changes:
    * `v` is a **mutable borrow** typed at a shared-borrow type (via `Subtype-MutableToSharedBorrow`)
      — LLBC^α `Copy` has no mutable-borrow rule.
    * `v` subtypes a shared-loan type without being a shared loan (via `Subtype-SharedLoan-Right`)
      — the BC copy peels a loan layer the LLBC^α value does not have. -/
theorem copy_value_sim {Γ : LftCtx} {v : Value} {τ τ' : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v)
    (hty : HasType Γ v τ) (hcp : BC.Copy τ τ') :
    ∃ v', Copy v v' ∧ HasType Γ v' τ' := by
  induction hcp generalizing v with
  | lit he he' =>
      subst he; subst he'
      obtain ⟨lv, hv, _⟩ := canonical_forms_lit hwf hal hty
      exact ⟨v, Copy.lit hv hv, hv ▸ hty⟩
  | shrBorrow he he' =>
      subst he; subst he'
      rcases canonical_forms_shrBorrow hwf hal hty with
        ⟨ℓ', P', α', τ', hv⟩ | ⟨ℓ', α', τ_p, v_c, hv⟩
      · exact ⟨v, Copy.shrBorrow hv hv, hty⟩
      · -- mutable borrow copied as a shared borrow: needs a calculus change
        sorry
  | pair he he' hcp1 hcp2 ih1 ih2 =>
      subst he; subst he'
      obtain ⟨v₁, v₂, hv, hty1, hty2, hal1, hal2⟩ := hasType_pair_inv hwf hal hty
      subst hv
      obtain ⟨v₁', hcv1, hty1'⟩ := ih1 hal1 hty1
      obtain ⟨v₂', hcv2, hty2'⟩ := ih2 hal2 hty2
      exact ⟨.pair v₁' v₂', Copy.pair rfl rfl hcv1 hcv2, hasType_pair hty1' hty2'⟩
  | shrLoan he hcp_inner ih =>
      subst he
      obtain ⟨σ, hto, hsub⟩ := hty
      rcases subtype_shrLoan_right_inv hsub with
        ⟨α', τ, hσ, hs⟩ | hresid | ⟨α', τ, hml, hdead⟩ | ⟨α', τ, hsl, hdead⟩
      · -- genuine shared loan: peel and recurse
        subst hσ
        obtain ⟨ℓ', v_inner, hv, hto_inner⟩ := toBC_shrLoan_inv hto
        subst hv
        obtain ⟨v', hcv, hty'⟩ := ih hal.2 ⟨τ, hto_inner, hs⟩
        exact ⟨v', Copy.shrLoan rfl hcv, hty'⟩
      · -- `Subtype-SharedLoan-Right`: value subtypes the loan body but is not a loan
        sorry
      · obtain ⟨_, hv⟩ := toBC_mutLoan_inv (hml ▸ hto); subst hv
        exact absurd hal.1 (lftDead_not_live hwf hdead)
      · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv
        exact absurd hal.1 (lftDead_not_live hwf hdead)

/-! ### `.read` place-access simulation

Mirrors `placeEval_sim_mut` for the `.read` capability. The purely-structural cases
(base / box / mutable-borrow deref / tuple field) and the *genuine* shared-loan entry are proved.
Two shared sub-cases are left as documented `sorry`s (they need the shared-borrow environment
jump / a calculus change; see below). Unlike `.mut`, the resulting path is not a suffix of the
starting path (a shared-borrow deref jumps elsewhere in the environment), so only existence of a
place evaluation is claimed. -/
theorem placeEval_sim_read {Γ : LftCtx} {Ω_l : Env} (hwf : Env.WellFormed Γ Ω_l)
    {σ : BC.Value} {P : Projs} {k : BC.Capa} {τ' : BC.Value} {Pi : PathElems}
    (hbc : BC.Access σ P k τ' Pi) :
    k = .read → ∀ (v : Value) (pre : Path), HasType Γ v σ → Value.AllLive Γ v →
      ∃ v' π', PlaceEval Ω_l pre v P (.read : Capa) v' π' ∧
               HasType Γ v' τ' ∧ Value.AllLive Γ v' := by
  induction hbc with
  | base hp hτ hpi _ =>
      intro _ v pre hty hal; subst hp; subst hτ; subst hpi
      exact ⟨v, pre, PlaceEval.base rfl rfl (Or.inr (Or.inl rfl)), hty, hal⟩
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
  | derefSharedBorrow hv0 _ hps hps' _ _ =>
      intro hk v pre hty hal
      -- Shared-borrow dereference requires the environment jump to the shared loan (invariant
      -- `sbToSl`) bridging BC's inline shared-borrow recursion to LLBC^α's `EnvRead`-based jump.
      sorry
  | enterSharedLoan hv0 hkne hps hps' _ ih =>
      intro hk v pre hty hal; subst hv0; subst hps; subst hps'
      -- σ = .shrLoan ρ τ. Invert `HasType v (.shrLoan ρ τ)`.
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

/-- **Place-access simulation for `.read`.** From a BC read place access, the invariant, and
    env-subtyping, there is a matching LLBC^α place evaluation whose accessed value subtypes the
    BC accessed type. -/
theorem access_sim_read {Γ : LftCtx} {Ω_l : Env} {Ω_r : BC.Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hbc : BC.EnvAccess Ω_r p .read τ ⟨i_r, Pi⟩) :
    ∃ v π', Place Ω_l p .read v π' ∧ HasType Γ v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hty⟩ := bindingsSubtype_resolve hsub hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hmem : pr ∈ Ω_l.bindings := List.mem_of_getElem? hpr
      have hal : Value.AllLive Γ v_bind := hpr2 ▸ hwf.allLive pr hmem
      obtain ⟨v', π', hpe, hty', hal'⟩ :=
        placeEval_sim_read hwf hacc rfl v_bind ⟨i_l, []⟩ hty hal
      exact ⟨v', π', Place.base hf_l hl_l hpe, hty', hal'⟩

/-- **Op-Copy simulation.** -/
theorem opCopy_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r : BC.Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : Path}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hacc : BC.EnvAccess Ω_r p .read τ π)
    (hcp : BC.Copy τ τ') :
    OpSim Γ Ω_l (.copy p) τ' Ω_r := by
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, π', hpl, hty, hal⟩ := access_sim_read hwf hsub hacc
  obtain ⟨v', hcv, hty'⟩ := copy_value_sim hwf.lftWf hal hty hcp
  refine ⟨Ω_l, v', EvalOp.copy rfl hpl hcv rfl, ?_, hsub, hty'⟩
  -- WellFormedVal Γ v' Ω_l: prepending the copied value preserves the invariant
  sorry

end BorrowCheck.LLBCA
