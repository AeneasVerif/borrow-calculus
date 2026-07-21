/-
  BorrowCheck.LLBCA.Proofs.Sim.AccessSim — Place-access simulation (BC ⇒ LLBC^α).

  The central obligation shared by the move/copy/borrow operand and rvalue cases: relate BC's
  type-level place access (`BC.EnvAccess` / `BC.Access`) to LLBC^α's value-level place evaluation
  (`Place` / `PlaceEval`), producing an accessed value that subtypes the accessed BC type.

  This file builds it bottom-up:
  1. subtyping/`HasType` value-shape inversions (under the liveness invariant, which rules out
     the dead-lifetime-loan subtyping counterexamples);
  2. the environment-subtyping *lookup correspondence* (Place-Base);
  3. the structural place-access simulation (box / mutable-borrow deref, tuple field), which is
     complete for the `.mut` capability (that capability never enters shared loans or dereferences
     shared borrows). The shared-borrow environment jump for `.immut` is handled separately.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Statements
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.LLBCA.Proofs.Sim.EnvSubtype
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems Proj Projs LftLive LftLe LftDead)

/-! ### Subtyping inversions into concrete shapes -/

/-- Inversion of `Subtype σ (.box τ)`. -/
theorem subtype_box_right_inv {Γ : LftCtx} {σ τ : BC.Value}
    (h : BC.Subtype Γ σ (.box τ)) :
    (∃ σ', σ = .box σ' ∧ BC.Subtype Γ σ' τ) ∨
    (∃ α τ0, σ = .mutLoan α τ0 ∧ LftDead Γ α) ∨
    (∃ α τ0, σ = .shrLoan α τ0 ∧ LftDead Γ α) := by
  cases h with
  | refl he => exact Or.inl ⟨τ, he, BC.Subtype.refl rfl⟩
  | box hv0 hv1 hs => injection hv1 with hτ; subst hτ; exact Or.inl ⟨_, hv0, hs⟩
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | boxBot _ hb _ _ => simp at hb
  | pairBot _ hb _ _ _ => simp at hb
  | litBot _ hb _ => simp at hb
  | mutBorrowBot _ hb _ _ _ => simp at hb
  | shrBorrowBot _ hb _ => simp at hb
  | botBot _ hb _ => simp at hb
  | mutLoanRight _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

/-- Inversion of `Subtype σ (.pair τ₁ τ₂)`. -/
theorem subtype_pair_right_inv {Γ : LftCtx} {σ τ₁ τ₂ : BC.Value}
    (h : BC.Subtype Γ σ (.pair τ₁ τ₂)) :
    (∃ σ₁ σ₂, σ = .pair σ₁ σ₂ ∧ BC.Subtype Γ σ₁ τ₁ ∧ BC.Subtype Γ σ₂ τ₂) ∨
    (∃ α τ0, σ = .mutLoan α τ0 ∧ LftDead Γ α) ∨
    (∃ α τ0, σ = .shrLoan α τ0 ∧ LftDead Γ α) := by
  cases h with
  | refl he => exact Or.inl ⟨τ₁, τ₂, he, BC.Subtype.refl rfl, BC.Subtype.refl rfl⟩
  | pair hv0 hv1 hs1 hs2 => injection hv1 with h1 h2; subst h1; subst h2; exact Or.inl ⟨_, _, hv0, hs1, hs2⟩
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | mutBorrow _ hb _ _ _ => simp at hb
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | boxBot _ hb _ _ => simp at hb
  | pairBot _ hb _ _ _ => simp at hb
  | litBot _ hb _ => simp at hb
  | mutBorrowBot _ hb _ _ _ => simp at hb
  | shrBorrowBot _ hb _ => simp at hb
  | botBot _ hb _ => simp at hb
  | mutLoanRight _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

/-- Inversion of `Subtype σ (.mutBorrow α τ_p τ_c)`: the only non-dead-loan possibility is a
    mutable borrow whose current type subtypes `τ_c`. -/
theorem subtype_mutBorrow_right_inv {Γ : LftCtx} {σ : BC.Value} {α : Lifetime} {τ_p τ_c : BC.Value}
    (h : BC.Subtype Γ σ (.mutBorrow α τ_p τ_c)) :
    (∃ β σ_p σ_c, σ = .mutBorrow β σ_p σ_c ∧ BC.Subtype Γ σ_c τ_c) ∨
    (∃ γ τ0, σ = .mutLoan γ τ0 ∧ LftDead Γ γ) ∨
    (∃ γ τ0, σ = .shrLoan γ τ0 ∧ LftDead Γ γ) := by
  cases h with
  | refl he => exact Or.inl ⟨α, τ_p, τ_c, he, BC.Subtype.refl rfl⟩
  | mutBorrow hv0 hv1 _ _ hsc => injection hv1 with _ _ h3; subst h3; exact Or.inl ⟨_, _, _, hv0, hsc⟩
  | mutLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inl ⟨_, _, hv0, hdead⟩)
  | shrLoanDeadLeft hv0 _ hdead _ => exact Or.inr (Or.inr ⟨_, _, hv0, hdead⟩)
  | shrBorrow _ hb _ _ => simp at hb
  | mutLoan _ hb _ _ => simp at hb
  | shrLoan _ hb _ _ => simp at hb
  | box _ hb _ => simp at hb
  | pair _ hb _ _ => simp at hb
  | boxBot _ hb _ _ => simp at hb
  | pairBot _ hb _ _ _ => simp at hb
  | litBot _ hb _ => simp at hb
  | mutBorrowBot _ hb _ _ _ => simp at hb
  | shrBorrowBot _ hb _ => simp at hb
  | botBot _ hb _ => simp at hb
  | mutLoanRight _ hb _ => simp at hb
  | shrLoanRight _ hb _ => simp at hb

/-! ### ToBC inversions (by target shape) -/

theorem toBC_box_inv {v : Value} {τ : BC.Value} (h : ToBC v (.box τ)) :
    ∃ v', v = .box v' ∧ ToBC v' τ := by
  cases h with
  | box hv hc hτ => injection hτ with hτ'; subst hτ'; exact ⟨_, hv, hc⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_pair_inv {v : Value} {τ₁ τ₂ : BC.Value} (h : ToBC v (.pair τ₁ τ₂)) :
    ∃ v₁ v₂, v = .pair v₁ v₂ ∧ ToBC v₁ τ₁ ∧ ToBC v₂ τ₂ := by
  cases h with
  | pair hv hτ hc1 hc2 => injection hτ with h1 h2; subst h1; subst h2; exact ⟨_, _, hv, hc1, hc2⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_mutBorrow_inv {v : Value} {α : Lifetime} {τ_p τ_c : BC.Value}
    (h : ToBC v (.mutBorrow α τ_p τ_c)) :
    ∃ ℓ v_cur, v = .mutBorrow ℓ α τ_p v_cur ∧ ToBC v_cur τ_c := by
  cases h with
  | mutBorrow hv hc hτ => injection hτ with h1 h2 h3; subst h1; subst h2; subst h3; exact ⟨_, _, hv, hc⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_mutLoan_inv {v : Value} {α : Lifetime} {τ : BC.Value} (h : ToBC v (.mutLoan α τ)) :
    (∃ ℓ, v = .mutLoan ℓ α τ) ∨ (∃ v_inner, v = .virtualMutLoan α v_inner τ) := by
  cases h with
  | mutLoan hv hτ =>
      injection hτ with h1 h2; subst h1; subst h2; exact Or.inl ⟨_, hv⟩
  | virtualMutLoan hv hτ =>
      injection hτ with h1 h2; subst h1; subst h2; exact Or.inr ⟨_, hv⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

theorem toBC_shrLoan_inv {v : Value} {α : Lifetime} {τ : BC.Value} (h : ToBC v (.shrLoan α τ)) :
    ∃ ℓ v_inner, v = .shrLoan ℓ α v_inner ∧ ToBC v_inner τ := by
  cases h with
  | shrLoan hv hc hτ => injection hτ with h1 h2; subst h1; subst h2; exact ⟨_, _, hv, hc⟩
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | pair _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ

/-! ### HasType value-shape inversions (under the liveness invariant) -/

/-- A live-lifetime value of box type is a box. -/
theorem hasType_box_inv {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v) (h : HasType Γ v (.box τ)) :
    ∃ v', v = .box v' ∧ HasType Γ v' τ ∧ Value.AllLive Γ v' := by
  obtain ⟨σ, hto, hsub⟩ := h
  rcases subtype_box_right_inv hsub with ⟨σ', hσ, hs'⟩ | ⟨γ, τ0, hml, hdead⟩ | ⟨γ, τ0, hsl, hdead⟩
  · subst hσ
    obtain ⟨v', hv, hc⟩ := toBC_box_inv hto
    subst hv
    exact ⟨v', rfl, ⟨σ', hc, hs'⟩, hal⟩
  · rcases toBC_mutLoan_inv (hml ▸ hto) with ⟨_, hv⟩ | ⟨_, hv⟩
    · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
    · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
  · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)

/-- A live-lifetime value of tuple type is a tuple. -/
theorem hasType_pair_inv {Γ : LftCtx} {v : Value} {τ₁ τ₂ : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v) (h : HasType Γ v (.pair τ₁ τ₂)) :
    ∃ v₁ v₂, v = .pair v₁ v₂ ∧ HasType Γ v₁ τ₁ ∧ HasType Γ v₂ τ₂ ∧
      Value.AllLive Γ v₁ ∧ Value.AllLive Γ v₂ := by
  obtain ⟨σ, hto, hsub⟩ := h
  rcases subtype_pair_right_inv hsub with ⟨σ₁, σ₂, hσ, hs1, hs2⟩ | ⟨γ, τ0, hml, hdead⟩ | ⟨γ, τ0, hsl, hdead⟩
  · subst hσ
    obtain ⟨v₁, v₂, hv, hc1, hc2⟩ := toBC_pair_inv hto
    subst hv
    exact ⟨v₁, v₂, rfl, ⟨σ₁, hc1, hs1⟩, ⟨σ₂, hc2, hs2⟩, hal.1, hal.2⟩
  · rcases toBC_mutLoan_inv (hml ▸ hto) with ⟨_, hv⟩ | ⟨_, hv⟩
    · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
    · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
  · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)

/-- A live-lifetime value of mutable-borrow type is a mutable borrow whose current value has the
    borrow's current type. -/
theorem hasType_mutBorrow_inv {Γ : LftCtx} {v : Value} {α : Lifetime} {τ_p τ_c : BC.Value}
    (hwf : LftCtxWellFormed Γ) (hal : Value.AllLive Γ v) (h : HasType Γ v (.mutBorrow α τ_p τ_c)) :
    ∃ ℓ β σ_p v_cur, v = .mutBorrow ℓ β σ_p v_cur ∧ HasType Γ v_cur τ_c ∧ Value.AllLive Γ v_cur := by
  obtain ⟨σ, hto, hsub⟩ := h
  rcases subtype_mutBorrow_right_inv hsub with ⟨δ, σ_p, σ_c, hσ, hsc⟩ | ⟨γ, τ0, hml, hdead⟩ | ⟨γ, τ0, hsl, hdead⟩
  · subst hσ
    obtain ⟨ℓ, v_cur, hv, hc⟩ := toBC_mutBorrow_inv hto
    subst hv
    exact ⟨ℓ, δ, σ_p, v_cur, rfl, ⟨σ_c, hc, hsc⟩, hal.2.2⟩
  · rcases toBC_mutLoan_inv (hml ▸ hto) with ⟨_, hv⟩ | ⟨_, hv⟩
    · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
    · subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)
  · obtain ⟨_, _, hv, _⟩ := toBC_shrLoan_inv (hsl ▸ hto); subst hv; exact absurd hal.1 (lftDead_not_live hwf hdead)

/-! ### Structural place-access simulation for the `.mut` capability

Under `.mut`, BC place access only traverses boxes, mutable-borrow dereferences, and tuple
fields (it never enters shared loans or dereferences shared borrows), so the LLBC^α value
mirrors the BC type step-for-step with no environment jump. -/

theorem placeEval_sim_mut {Γ : LftCtx} {Ω_l : Env} (hwf : LftCtxWellFormed Γ)
    {σ : BC.Value} {P : Projs} {k : BC.Capa} {τ' : BC.Value} {Pi : PathElems}
    (hbc : BC.Access σ P k τ' Pi) :
    k = .mut → ∀ (v : Value) (pre : Path), HasType Γ v σ → Value.AllLive Γ v →
      ∃ v', PlaceEval Ω_l pre v P (.mut : Capa) v' ⟨pre.pos, pre.projs ++ Pi⟩ ∧
            HasType Γ v' τ' ∧ Value.AllLive Γ v' := by
  induction hbc with
  | base hp hτ hpi =>
      intro hkmut v pre hty hal; subst hp; subst hτ; subst hpi
      refine ⟨v, ?_, hty, hal⟩
      obtain ⟨pos, projs⟩ := pre
      simpa using PlaceEval.base (Ω := Ω_l) (π := ⟨pos, projs⟩) (k := .mut) rfl rfl
  | derefBox hv0 hps hps' _ ih =>
      intro hkmut v pre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨v_i, hveq, hty_i, hal_i⟩ := hasType_box_inv hwf hal hty
      subst hveq
      obtain ⟨v', hpe, hty', hal'⟩ := ih hkmut v_i ⟨pre.pos, pre.projs ++ [PathElem.deref]⟩ hty_i hal_i
      refine ⟨v', ?_, hty', hal'⟩
      have hpe' := PlaceEval.derefBox (Ω := Ω_l) (π := pre) (v := .box v_i) rfl rfl hpe
      simpa [List.append_assoc] using hpe'
  | derefMutBorrow hv0 hps hps' _ ih =>
      intro hkmut v pre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨ℓ, β, σ_p, v_cur, hveq, hty_c, hal_c⟩ := hasType_mutBorrow_inv hwf hal hty
      subst hveq
      obtain ⟨v', hpe, hty', hal'⟩ := ih hkmut v_cur ⟨pre.pos, pre.projs ++ [PathElem.deref]⟩ hty_c hal_c
      refine ⟨v', ?_, hty', hal'⟩
      have hpe' := PlaceEval.derefMutBorrow (Ω := Ω_l) (π := pre)
        (v := .mutBorrow ℓ β σ_p v_cur) rfl rfl hpe
      simpa [List.append_assoc] using hpe'
  | derefSharedBorrow _ _ _ _ _ =>
      intro hkmut
      simp at hkmut
  | enterSharedLoan _ hkne _ _ _ =>
      intro hkmut v pre hty hal; subst hkmut; exact absurd rfl hkne
  | fieldFst hv0 hps hps' _ ih =>
      intro hkmut v pre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨v₁, v₂, hveq, hty1, _, hal1, _⟩ := hasType_pair_inv hwf hal hty
      subst hveq
      obtain ⟨v', hpe, hty', hal'⟩ := ih hkmut v₁ ⟨pre.pos, pre.projs ++ [PathElem.fst]⟩ hty1 hal1
      refine ⟨v', ?_, hty', hal'⟩
      have hpe' := PlaceEval.fieldFst (Ω := Ω_l) (π := pre) (v := .pair v₁ v₂) rfl rfl hpe
      simpa [List.append_assoc] using hpe'
  | fieldSnd hv0 hps hps' _ ih =>
      intro hkmut v pre hty hal; subst hv0; subst hps; subst hps'
      obtain ⟨v₁, v₂, hveq, _, hty2, _, hal2⟩ := hasType_pair_inv hwf hal hty
      subst hveq
      obtain ⟨v', hpe, hty', hal'⟩ := ih hkmut v₂ ⟨pre.pos, pre.projs ++ [PathElem.snd]⟩ hty2 hal2
      refine ⟨v', ?_, hty', hal'⟩
      have hpe' := PlaceEval.fieldSnd (Ω := Ω_l) (π := pre) (v := .pair v₁ v₂) rfl rfl hpe
      simpa [List.append_assoc] using hpe'

/-! ### Environment-subtyping lookup correspondence and the `.mut` place-access simulation -/

/-- Resolving a variable in subtyped environments: if the BC environment resolves `x` to type `τ`
    at some index, the LLBC^α environment resolves `x` to a value `v` with `v ≤ τ`. -/
theorem bindingsSubtype_resolve {Γ : LftCtx} {bl : List (TypedBinder × Value)}
    {br : List (String × BC.Value)} {x : String}
    (hsub : BindingsSubtype Γ bl br) :
    ∀ {j : Nat} {τ : BC.Value}, br.findIdx? (fun p => p.1 == x) = some j →
      (br[j]?).map Prod.snd = some τ →
      ∃ i v, bl.findIdx? (fun p => p.1.binder == .named x) = some i ∧
             (bl[i]?).map Prod.snd = some v ∧ HasType Γ v τ := by
  induction hsub with
  | nil _ hbr => intro j τ hfind _; subst hbr; simp at hfind
  | anon hbl hban _ _ ihrest =>
      intro j τ hfind hlook; subst hbl
      obtain ⟨i', v', hf', hl', hty'⟩ := ihrest hfind hlook
      exact ⟨i' + 1, v', by simp [List.findIdx?_cons, hban, hf'], by simpa using hl', hty'⟩
  | @named bl br b nm v τ_h rest restBC hbl hbr hbind hvty _ ihrest =>
      intro j τ hfind hlook; subst hbl; subst hbr
      by_cases hxy : nm = x
      · subst hxy
        simp only [List.findIdx?_cons, beq_self_eq_true, if_true, Option.some.injEq] at hfind
        subst hfind
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hlook
        subst hlook
        refine ⟨0, v, ?_, ?_, hvty⟩
        · simp [List.findIdx?_cons, hbind]
        · simp
      · have hne : (nm == x) = false := by simpa using hxy
        simp only [List.findIdx?_cons, hne] at hfind
        obtain ⟨j', hj', hje⟩ := Option.map_eq_some_iff.mp hfind
        subst hje
        simp only [List.getElem?_cons_succ] at hlook
        obtain ⟨i', v', hf', hl', hty'⟩ := ihrest hj' hlook
        refine ⟨i' + 1, v', ?_, by simpa using hl', hty'⟩
        have hbne : (b.binder == BC.Binder.named x) = false := by
          rw [hbind]; simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; exact hxy (by injection h)
        simp [List.findIdx?_cons, hbne, hf']

/-- **Place-access simulation for `.mut`.** From a BC mutable place access, the invariant, and
    env-subtyping, there is a matching LLBC^α place evaluation whose accessed value subtypes the
    BC accessed type, at the same path *suffix* (the position may differ due to anonymous
    bindings on the LLBC^α side). This is the access half of the move / mutable-borrow cases. -/
theorem access_sim_mut {Γ : LftCtx} {Ω_l : Env} {Ω_r : BC.Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hbc : BC.EnvAccess Ω_r p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Ω_l p .mut v ⟨i_l, Pi⟩ ∧ HasType Γ v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath; subst hPi
      obtain ⟨i_l, v_bind, hf_l, hl_l, hty⟩ := bindingsSubtype_resolve hsub hfind hlook
      -- the resolved binding value is all-live (it is a binding of the well-formed `Ω_l`)
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hmem : pr ∈ Ω_l.bindings := List.mem_of_getElem? hpr
      have hal : Value.AllLive Γ v_bind := hpr2 ▸ hwf.allLive pr hmem
      obtain ⟨v', hpe, hty', hal'⟩ :=
        placeEval_sim_mut hwf.lftWf hacc rfl v_bind ⟨i_l, []⟩ hty hal
      refine ⟨v', i_l, Place.base hf_l hl_l ?_, hty', hal'⟩
      simpa using hpe

end BorrowCheck.LLBCA
