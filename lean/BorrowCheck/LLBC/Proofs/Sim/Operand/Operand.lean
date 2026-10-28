module

public import BorrowCheck.LLBCA.Proofs.Unghost
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Copy
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Moveable
public import BorrowCheck.LLBC.Proofs.Sim.Operand.OperationalMove
public import BorrowCheck.LLBC.Proofs.Sim.Translation.Place
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RvalueBorrowGraph

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Literal operands preserve any related environment without WF assumptions. -/
theorem EvalOp.lit_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
theorem EvalOp.copy_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {p : BC.Place} {v : Value}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : EvalOp D Δ Γ Ω_r (.copy p) v Ω'_r) :
    ∃ w, LLBC.EvalOp D Ω_l ((BC.Operand.copy p).subst Δ.layoutSubst) w Ω_l ∧
      ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω'_r Ω_l := by
  cases he with
  | move hop => cases hop
  | copy hop hp hc hshc hΩ =>
      cases hop
      subst hΩ
      obtain ⟨π_l, w₀, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
      obtain ⟨π', hr'⟩ := EnvRead.unghost hp.read_at_output
      obtain ⟨w, hc_l, hrel'⟩ := hinv.copy_toLLBC hr' hc hrel.unghost
      refine ⟨w, .copy (p := p) (π := π_l) ?_ ?_ hc_l rfl, hrel', hEnv⟩
      · simp [BC.Operand.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | lit hop => cases hop
  | literalValue hop => cases hop
  | tuple hop => cases hop
  | cons hop => cases hop

end BorrowCheck.LLBCA

end
