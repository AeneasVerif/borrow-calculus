module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRoundTrip
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFStep490

@[expose] public section

/-! # R10.3 across the step classes of the call-time pass (round m490B, R10.3 round I)

Proof-only (`reports/bc3-wI-m488.md` cp. 1–3). A class step of `Env.RealStepClass_m75D` keeps the
hidden lifetimes and the anchors (`Env.RealRel_m68D`), hence `Γ^Ω`; with its R10.3 data
(`Env.StepFF_m490B`: a fold-field rewrite re-checked at `∅`, or a rewrite keeping the BC view) it
keeps R10.3 (`Env.RealStepClass_m75D.ffOf_m490B`). The data is what the fold-site descents seeded
at the chosen index (`Env.foldIdx_m490B`, `∅` under R10.3) produce. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **A class step keeps `Γ^Ω`** (its `Env.RealRel_m68D`). -/
theorem Env.RealStepClass_m75D.hctx_m490B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.RealStepClass_m75D D Δ Γ Ω Ω') :
    Env.hctx Γ Ω' = Env.hctx Γ Ω := by
  obtain ⟨-, -, hrel⟩ := h.realStep hs
  exact Env.hctx_congr (fun a => by rw [hrel.2.1]) (fun q => by rw [hrel.2.2.1]) hrel.2.2.2.2

/-- **R10.3 across a class step with its R10.3 data** (round m490B). -/
theorem Env.RealStepClass_m75D.ffOf_m490B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.RealStepClass_m75D D Δ Γ Ω Ω')
    (hd : Env.StepFF_m490B D Δ Γ Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' :=
  hd.ff hff (h.hctx_m490B hs)

end BorrowCheck.LLBCA

end
