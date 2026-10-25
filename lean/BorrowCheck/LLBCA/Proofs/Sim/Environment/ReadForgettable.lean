module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Forgettable.inside_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α_w : BC.LftSet} {inside allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (h : Forgettable₀ D Δ (.ext Γ) Α inside v)
    (hw : v.WellFormed D Δ Γ Α_w allowDead) {Γv : LftCtx} (hval : v.AllValidLifetimes Γv) :
    Forgettable₀ D Δ (.ext Γ) ∅ true v := by
  have hb : BC.ExtForgettable D Δ.toBC (.ext Γ) none Α true v.toBC := by
    cases inside with
    | false => exact (h.toBC hw).inside_true
    | true => exact h.toBC hw
  have hb' : BC.ExtForgettable D Δ.toBC (.ext Γ) none Α_w true v.toBC :=
    hb.change_alpha_inside
  exact (Forgettable.of_toBC hD hw hval rfl hb').change_alpha (fun _ _ => Or.inl rfl)

end BorrowCheck.LLBCA

end
