module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Forgettable.inside_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α_w : BC.LftSet} {inside allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (h : Forgettable D Δ Γ Α inside v)
    (hw : v.WellFormed D Δ Γ Α_w allowDead) {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hHL : v.HiddenLive Γ) (hanc : v.AnchorsDead Γ) :
    Forgettable D Δ Γ ∅ true v := by
  have hb : BC.Forgettable D Δ.toBC Γ Α true v.toBC := by
    cases inside with
    | false => exact (h.toBC hw).inside_true
    | true => exact h.toBC hw
  have hb' : BC.Forgettable D Δ.toBC Γ Α_w true v.toBC := hb.change_alpha_inside
  exact (Forgettable.of_toBC hD hw hval rfl hb' hHL hanc).change_alpha_inside

end BorrowCheck.LLBCA

end
