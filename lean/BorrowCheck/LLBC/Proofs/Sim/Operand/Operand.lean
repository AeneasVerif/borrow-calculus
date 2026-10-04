module

public import BorrowCheck.LLBC.Proofs.Sim.Operand.Copy
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Moveable
public import BorrowCheck.LLBC.Proofs.Sim.Operand.OperationalMove
public import BorrowCheck.LLBC.Proofs.Sim.Translation.Place
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RvalueBorrowGraph

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Literal operands preserve any related environment without WF assumptions. -/
theorem EvalOp.lit_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {lv : BC.Literal.Val} {v : Value}
    (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : EvalOp D Δ Γ Ω_r (.lit lv) v Ω'_r) :
    ∃ w, LLBC.EvalOp D Ω_l ((BC.Operand.lit lv).subst Δ.layoutSubst) w Ω_l ∧
      ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω'_r Ω_l := by
  cases he with
  | move hop => cases hop
  | copy hop => cases hop
  | lit hop hv hΩ | literalValue hop hv hΩ =>
      cases hop
      subst hv
      subst hΩ
      exact ⟨.lit lv, .lit (by simp [BC.Operand.subst]) rfl rfl, .lit rfl rfl, hEnv⟩
  | tuple hop => cases hop
  | cons hop => cases hop

/-- Primitive operand copying preserves the supplied target environment exactly. -/
theorem EvalOp.copy_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {p : BC.Place} {v : Value}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : EvalOp D Δ Γ Ω_r (.copy p) v Ω'_r) :
    ∃ w, LLBC.EvalOp D Ω_l ((BC.Operand.copy p).subst Δ.layoutSubst) w Ω_l ∧
      ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω'_r Ω_l := by
  cases he with
  | move hop => cases hop
  | copy hop hp hc hΩ =>
      cases hop
      subst hΩ
      obtain ⟨π_l, w₀, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
      obtain ⟨w, hc_l, hrel'⟩ := hinv.copy_toLLBC hp.read_at_output hc hrel
      refine ⟨w, .copy (p := p) (π := π_l) ?_ ?_ hc_l rfl, hrel', hEnv⟩
      · simp [BC.Operand.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | lit hop => cases hop
  | literalValue hop => cases hop
  | tuple hop => cases hop
  | cons hop => cases hop

/-- Primitive moving follows the actual mutable source place, with a related
    result and the target write at the same translated physical path. -/
theorem EvalOp.move_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {p : BC.Place} {v : Value}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : EvalOp D Δ Γ Ω_r (.move p) v Ω'_r) :
    ∃ Ω'_l w, LLBC.EvalOp D Ω_l ((BC.Operand.move p).subst Δ.layoutSubst) w Ω'_l ∧
      ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω'_r Ω'_l := by
  cases he with
  | move hop hp hm hc hw =>
      rename_i p' π τ_bot
      cases hop
      obtain ⟨π_l, w, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
      have hm_l := hm.toLLBC_mutable hinv hEnv hp hrel
      obtain ⟨τ_l, hLayout, hCompat⟩ := hinv.layout_toLLBC hp.read_at_output hrel
      have hwv := hinv.1.read hp.read_at_output
      have htransport := Call.compat_subst (σ := Δ.layoutSubst) hinv.1.declsWf hwv.toBC.arityOk hc
      have hcompatible : LLBC.Value.Compatible D w (τ_bot.subst Δ.layoutSubst) := by
        exact ⟨τ_l, hLayout, hCompat.trans htransport⟩
      have hbot : ToLLBC D Δ (.bot none τ_bot) (.bot (τ_bot.subst Δ.layoutSubst)) :=
        .botNone rfl (.refl rfl) rfl
      obtain ⟨π'_l, Ω'_l, hπ', hw_l, hEnv'⟩ := hw.toLLBC hEnv hbot
      have hpeq : π'_l = π_l := Option.some.inj (hπ'.symm.trans hπ)
      subst π'_l
      refine ⟨Ω'_l, w, .move (p := p) (π := π_l) ?_ hp_l hm_l hcompatible hw_l, hrel, hEnv'⟩
      simp [BC.Operand.subst]
  | copy hop => cases hop
  | lit hop => cases hop
  | literalValue hop => cases hop
  | tuple hop => cases hop
  | cons hop => cases hop

end BorrowCheck.LLBCA

end
