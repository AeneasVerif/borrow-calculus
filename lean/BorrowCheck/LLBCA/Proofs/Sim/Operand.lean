/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand — Operand forward-simulation (combiner).

  `operand_sim` performs induction on the BC operand evaluation and dispatches to the per-case
  lemmas. The tuple case uses the *held-value stack*: intermediate operand results are held as
  anonymous bindings (`Env.consAnonList held Ω_base`) while later operands run, so the environment
  stays well-formed even when a component is a borrow. The held values are exempt from
  droppability, but the *base* `Ω_base` satisfies the full `EnvSubtype` (all base anonymous
  bindings remain droppable). See `Operand/HeldValues.lean` for the infrastructure.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand.OpLit
import BorrowCheck.LLBCA.Proofs.Sim.Operand.OpMove
import BorrowCheck.LLBCA.Proofs.Sim.Operand.OpCopy
import BorrowCheck.LLBCA.Proofs.Sim.Operand.OpTuple
import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldValues

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElems)

/-! ### Per-case operand simulations under a held prefix -/

/-- Op-Literal under a held prefix. -/
theorem opLit_held {Γ : LftCtx} {Ω_base : Env} {Ω_r : BC.Env} {lv : Literal} {held : List Value}
    (hwf : Env.WellFormed Γ (Env.consAnonList held Ω_base)) (hsub : EnvSubtype Γ Ω_base Ω_r) :
    ∃ (Ω_base' : Env) (v : Value),
      EvalOp Γ (Env.consAnonList held Ω_base) (.lit lv) v (Env.consAnonList held Ω_base') ∧
      WellFormedVal Γ v (Env.consAnonList held Ω_base') ∧ EnvSubtype Γ Ω_base' Ω_r ∧
      HasType Γ v lv.toType := by
  refine ⟨Ω_base, .lit lv, EvalOp.lit rfl rfl rfl, ?_, hsub,
    ⟨lv.toType, ToBC.lit rfl rfl, BC.Subtype.refl rfl⟩⟩
  exact wf_consAnon_loanFree hwf rfl (WellTyped.lit rfl) trivial

/-- Op-Move under a held prefix. -/
theorem opMove_held {Γ : LftCtx} {Ω_base : Env} {Ω_r Ω_r' : BC.Env} {p : BC.Place} {τ : BC.Value}
    {π : Path} {held : List Value}
    (hwf : Env.WellFormed Γ (Env.consAnonList held Ω_base)) (hsub : EnvSubtype Γ Ω_base Ω_r)
    (hacc : BC.EnvAccess Ω_r p .mut τ π)
    (hmv : τ.isMoveable = true)
    (hwr : BC.EnvWrite Ω_r π (.bot τ) Ω_r') :
    ∃ (Ω_base' : Env) (v : Value),
      EvalOp Γ (Env.consAnonList held Ω_base) (.move p) v (Env.consAnonList held Ω_base') ∧
      WellFormedVal Γ v (Env.consAnonList held Ω_base') ∧ EnvSubtype Γ Ω_base' Ω_r' ∧
      HasType Γ v τ := by
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, i_l, hpl_base, hty, hal⟩ := access_sim_mut_held hwf hsub hacc
  have hpl_full := place_mut_lift (held := held) hpl_base
  have hmv_v : v.isMoveable = true := moveable_transfer hwf.lftWf hal hty hmv
  obtain ⟨τ_v, hto, hsubt⟩ := hty
  obtain ⟨Ω_full', hwl_full⟩ := writeExists_of_place hpl_full (.bot none τ_v)
  obtain ⟨Ω_base', hΩeq, hwl_base⟩ := envWrite_consAnonList_inv hwl_full
  subst hΩeq
  have hallLive_base : Env.AllLive Γ Ω_base :=
    fun pr hmem => hwf.allLive pr (mem_consAnonList_of_mem hmem)
  refine ⟨Ω_base', v, EvalOp.move rfl hpl_full hmv_v hto hwl_full, ?_, ?_, ⟨τ_v, hto, hsubt⟩⟩
  · exact wf_move_relocate hwf hpl_full hto hwl_full
  · exact envSubtype_write' hwf.lftWf hallLive_base hsub hpl_base hacc hwl_base hwr
      (hasType_bot_bot hsubt)

/-- `.immut` place-access simulation under a held prefix (used by copy). -/
theorem access_sim_read_held {Γ : LftCtx} {Ω_base : Env} {Ω_r : BC.Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems} {held : List Value}
    (hwf : Env.WellFormed Γ (Env.consAnonList held Ω_base)) (hsub : EnvSubtype Γ Ω_base Ω_r)
    (hbc : BC.EnvAccess Ω_r p .immut τ ⟨i_r, Pi⟩) :
    ∃ v π', Place (Env.consAnonList held Ω_base) p .immut v π' ∧ HasType Γ v τ ∧
            Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_base, v_bind, hf_base, hl_base, hty⟩ := bindingsSubtype_resolve hsub hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_base
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (mem_consAnonList_of_mem (List.mem_of_getElem? hpr))
      obtain ⟨v', π', hpe, hty', hal'⟩ :=
        placeEval_sim_read hwf hacc rfl v_bind ⟨held.length + i_base, []⟩ hty hal
      exact ⟨v', π', Place.base (findVarPos_consAnonList held Ω_base p.var hf_base)
        ((lookup_consAnonList held Ω_base i_base).trans hl_base) hpe, hty', hal'⟩

/-- Op-Copy under a held prefix. The environment is unchanged. -/
theorem opCopy_held {Γ : LftCtx} {Ω_base : Env} {Ω_r : BC.Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : Path} {held : List Value}
    (hwf : Env.WellFormed Γ (Env.consAnonList held Ω_base)) (hsub : EnvSubtype Γ Ω_base Ω_r)
    (hacc : BC.EnvAccess Ω_r p .immut τ π)
    (hcp : BC.Copy τ τ') :
    ∃ (Ω_base' : Env) (v : Value),
      EvalOp Γ (Env.consAnonList held Ω_base) (.copy p) v (Env.consAnonList held Ω_base') ∧
      WellFormedVal Γ v (Env.consAnonList held Ω_base') ∧ EnvSubtype Γ Ω_base' Ω_r ∧
      HasType Γ v τ' := by
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, π', hpl, hty, hal⟩ := access_sim_read_held hwf hsub hacc
  obtain ⟨v', hcv, hty'⟩ := copy_value_sim hwf.lftWf hal hty hcp
  refine ⟨Ω_base, v', EvalOp.copy rfl hpl hcv (Subtype.refl rfl) rfl, ?_, hsub, hty'⟩
  -- WellFormedVal Γ v' (consAnonList held Ω_base): prepending the copied value preserves the
  -- invariant; needs a Copy/read correspondence (same open obligation as bare `opCopy_sim`).
  sorry

/-! ### Operand simulation with a held-value prefix -/

/-- Operand forward simulation, threading a held-value prefix. At `held = []` this is the ordinary
    operand simulation. -/
theorem operand_sim_held {Γ : LftCtx} {Ω_r : BC.Env} {op : BC.Operand} {τ : BC.Value}
    {Ω_r' : BC.Env} (hbc : BC.EvalOp Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω_base : Env},
      Env.WellFormed Γ (Env.consAnonList held Ω_base) → EnvSubtype Γ Ω_base Ω_r →
      ∃ (Ω_base' : Env) (v : Value),
        EvalOp Γ (Env.consAnonList held Ω_base) op v (Env.consAnonList held Ω_base') ∧
        WellFormedVal Γ v (Env.consAnonList held Ω_base') ∧ EnvSubtype Γ Ω_base' Ω_r' ∧
        HasType Γ v τ := by
  induction hbc with
  | move hop hacc hmv hwr =>
      intro held Ω_base hwf hsub; subst hop
      exact opMove_held hwf hsub hacc hmv hwr
  | copy hop hacc hcp hΩ =>
      intro held Ω_base hwf hsub; subst hop; subst hΩ
      exact opCopy_held hwf hsub hacc hcp
  | lit hop hτ hΩ =>
      intro held Ω_base hwf hsub; subst hop; subst hτ; subst hΩ
      exact opLit_held hwf hsub
  | pair hop hτ he₁ he₂ ih₁ ih₂ =>
      intro held Ω_base hwf hsub; subst hop
      obtain ⟨Ω_base1, v₁, he₁l, hwf₁, hsub₁, ht₁⟩ := ih₁ hwf hsub
      obtain ⟨Ω_base2, v₂, he₂l, hwf₂, hsub₂, ht₂⟩ :=
        ih₂ (held := v₁ :: held) (by simpa [WellFormedVal] using hwf₁) hsub₁
      refine ⟨Ω_base2, .pair v₁ v₂, ?_, ?_, hsub₂, hτ ▸ hasType_pair ht₁ ht₂⟩
      · exact EvalOp.pair rfl rfl he₁l (by simpa using he₂l)
      · exact wf_pair_of_stack (by simpa [WellFormedVal] using hwf₂)

/-- Operand forward simulation: every BC operand evaluation is matched by an LLBC^α one that
    preserves the invariant and env-subtyping and yields a value of the BC result type. -/
theorem operand_sim {Γ : LftCtx} {Ω_r : BC.Env} {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp Γ Ω_r op τ Ω_r') :
    ∀ {Ω_l : Env}, Env.WellFormed Γ Ω_l → EnvSubtype Γ Ω_l Ω_r → OpSim Γ Ω_l op τ Ω_r' := by
  intro Ω_l hwf hsub
  exact operand_sim_held hbc (held := []) hwf hsub

end BorrowCheck.LLBCA
