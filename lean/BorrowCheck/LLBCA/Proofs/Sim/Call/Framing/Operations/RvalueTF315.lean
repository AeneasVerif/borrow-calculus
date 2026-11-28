module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeKit315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueCarry

/-!
# The tracked-free fact across an rvalue evaluation (round m315B)

The `Env.TrackedFree_m312A` twins of `EvalRv.trackedUnexposed_of_outFrames_m262B` and
`EvalRv.trackedUnexposed_shrBorrow_m262B` (`RvalueCarryN262.lean`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx}

/-- **The fact across an rvalue evaluation keeping the outer frames.** -/
theorem EvalRv.tf_of_outFrames_m315B {Ω Ω' : Env} {v : Value}
    (hout : Ω'.outFrames = Ω.outFrames) (L Φ : Nat → Finset Lifetime)
    (h : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D L Φ (Env.consAnon v Ω') :=
  h.of_outFrames_eq ((Env.outFrames_consAnonList [v] Ω').trans hout)

/-- **The fact across a shared borrow** (twin of `EvalRv.trackedUnexposed_shrBorrow_m262B`). -/
theorem EvalRv.tf_shrBorrow_m315B {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value} (hw : Env.WellFormed D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω (.shrBorrow p) v Ω') (L Φ : Nat → Finset Lifetime)
    (hP : Env.TrackedFree_m312A D L Φ Ω) :
    Env.TrackedFree_m312A D L Φ (Env.consAnon v Ω') := by
  cases h with
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      exact EvalRv.tf_of_outFrames_m315B
        (write_outFrames_current (noShrDeref_place_current hw hc hp) hwrite) L Φ hP
  | shrBorrowBorrow he hen hp hl hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hra := hpe.read_at_output (envRead_enterSharedLoan hl)
      exact EvalRv.tf_of_outFrames_m315B rfl L Φ
        ((hP.of_cyclicSetsEq_m315B (EnlargeCyclicSets.cyclicSetsEq hen)).hiddenWrap_m315B hra
          hwrite)
  | shrBorrowLoan he hen hp hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      have hra := hpe.read_at_output (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp))
      exact EvalRv.tf_of_outFrames_m315B rfl L Φ
        ((hP.of_cyclicSetsEq_m315B (EnlargeCyclicSets.cyclicSetsEq hen)).hiddenWrap_m315B hra
          hwrite)
  | op he | resBorrow he | mutBorrow he | boolNot he | binOpArith he | binOpCmp he
  | binOpBoolCmp he | intNot he | intNeg he | binOpBit he | binOpBoolBit he | binOpShift he
  | intCast he | boolCast he | new he | fnPtr he => cases he

end BorrowCheck.LLBCA.Call

end
