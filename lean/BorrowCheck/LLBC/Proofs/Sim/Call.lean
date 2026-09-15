module

public import BorrowCheck.LLBC.Proofs.Sim.Layout

@[expose] public section

namespace BorrowCheck.LLBC

theorem Value.Compatible.literal_shape {D : BC.DeclCtx} {lv : Literal} {τ : BC.Value}
    (h : (Value.lit lv).Compatible D τ) : τ.shape = lv.toType.shape := by
  obtain ⟨τ_l, hl, hc⟩ := h
  simp only [Value.HasLayout, Value.layout, Option.some.injEq] at hl
  subst τ_l
  exact hc.toShape.symm

theorem EvalOp.lit_inv {D : BC.DeclCtx} {Ω Ω' : Env} {lv : Literal} {v : Value}
    (h : EvalOp D Ω (.lit lv) v Ω') : v = .lit lv ∧ Ω' = Ω := by
  cases h with
  | lit hop hv he => cases hop; exact ⟨hv, he⟩
  | move hop => cases hop
  | copy hop => cases hop
  | tuple hop => cases hop
  | cons hop => cases hop

theorem EvalOps.singleton_lit_inv {D : BC.DeclCtx} {Ω Ω' : Env}
    {lv : Literal} {vs : List Value}
    (h : EvalOps D Ω [.lit lv] vs Ω') : vs = [.lit lv] ∧ Ω' = Ω := by
  cases h with
  | eval henvs hstart hfinish hvalues hsteps =>
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hvalues)
      have he : EvalOp D Ω (.lit lv) v Ω' := by
        rw [← hfinish]
        simpa [Env.consAnonList, hstart] using hsteps 0 (by simp)
      obtain ⟨rfl, henv⟩ := he.lit_inv
      exact ⟨rfl, henv⟩

end BorrowCheck.LLBC

end
