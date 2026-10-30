/- Accessors of `hidden_wf` (`doc/Proofs/llbca.typ`, § Lifetime contexts). -/
module

public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

namespace BorrowCheck.LLBCA

theorem HiddenWf.named {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} (h : HiddenWf D Γ Ω) :
    ∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅ :=
  h.2.2

end BorrowCheck.LLBCA

end
