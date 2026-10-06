module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Layout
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

theorem EvalOps.singleton_inv {D : BC.DeclCtx} {Ω Ω' : Env}
    {op : BC.Operand} {vs : List Value} (h : EvalOps D Ω [op] vs Ω') :
    ∃ v, vs = [v] ∧ EvalOp D Ω op v Ω' := by
  cases h with
  | eval henvs hstart hfinish hvalues hsteps =>
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hvalues)
      refine ⟨v, rfl, ?_⟩
      rw [← hfinish]
      simpa [Env.consAnonList, hstart] using hsteps 0 (by simp)

theorem EvalOps.nil_inv {D : BC.DeclCtx} {Ω Ω' : Env} {vs : List Value}
    (h : EvalOps D Ω [] vs Ω') : vs = [] ∧ Ω' = Ω := by
  cases h with
  | eval henvs hstart hfinish hvalues hsteps =>
      have hv : vs = [] := List.eq_nil_of_length_eq_zero hvalues
      exact ⟨hv, hfinish.symm.trans hstart⟩

end BorrowCheck.LLBC

end
