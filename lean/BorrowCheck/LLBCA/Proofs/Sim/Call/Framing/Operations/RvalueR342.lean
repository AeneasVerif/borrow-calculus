module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryOps297

/-!
# The reach-tracked carry across an rvalue (round m342B)

An rvalue keeping the frames below the current one keeps the folds (`EvalRv.folds_mem`) and adds
no hidden lifetime (`EvalRv.hidden_mem`), so its anchor pairs only shrink
(`Env.anchors_sub_of_folds_m262B`) and the reach-tracked forms are carried
(`Env.RCarryF_m297A.of_outFrames`); a shared borrow may also enlarge the cyclic sets and wrap a
reached value in a hidden shared loan in any frame (`Env.RCarryF_m297A.of_cyclicSetsEq_m297A`,
`.hiddenWrap_m297A`). The twins of `EvalRv.tf_of_outFrames_m315B` / `EvalRv.tf_shrBorrow_m315B`.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The reach-tracked carry of an rvalue keeping the frames below the current one.** -/
theorem EvalRv.rCarryF_of_outFrames_m342 {Γ : BC.LftCtx} {Ω Ω' : Env} {rv : BC.Rvalue}
    {v : Value} (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω rv v Ω')
    (hout : Ω'.outFrames = Ω.outFrames) (hnd : (Env.consAnonList [v] Ω').hidden.Nodup) :
    ∀ (L : Finset Lifetime) (Ξ : LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ (Env.consAnon v Ω') :=
  fun _ _ => Env.RCarryF_m297A.of_outFrames ((Env.outFrames_consAnonList [v] Ω').trans hout)
    (Env.anchors_sub_of_folds_m262B hnd (EvalRv.folds_mem hw hc h) (EvalRv.hidden_mem hw hc h))
    (EvalRv.hidden_mem hw hc h)
    (Env.hctx_le_of_anchors (EvalRv.hidden_mem hw hc h)
      (Env.anchors_mem_of_folds (EvalRv.folds_mem hw hc h)))

/-- **The reach-tracked carry of a step keeping the frames below the current one and the folds**
    (as sets; the assignment's write). -/
theorem EvalRv.rCarryF_folds_m342 {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hf : ∀ f, f ∈ Ω'.folds ↔ f ∈ Ω.folds) (L : Finset Lifetime) (Ξ : LftCtx) :
    Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω' :=
  Env.RCarryF_m297A.of_outFrames hout (Env.anchors_mem_of_folds fun f h => (hf f).mp h)
    (Env.hidden_mem_of_folds fun f h => (hf f).mp h)
    (Env.hctx_le_of_anchors (Env.hidden_mem_of_folds fun f h => (hf f).mp h)
      (Env.anchors_mem_of_folds fun f h => (hf f).mpr h))

/-- **The reach-tracked carry of a shared borrow**: the fresh loan is written in the current
    frame; a reborrow enlarges the cyclic sets and wraps the reached value in a hidden shared
    loan, in any frame. -/
theorem EvalRv.rCarryF_shrBorrow_m342 {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω (.shrBorrow p) v Ω')
    (hnd : (Env.consAnonList [v] Ω').hidden.Nodup) :
    ∀ (L : Finset Lifetime) (Ξ : LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ (Env.consAnon v Ω') := by
  intro L Ξ
  have hfin : ∀ {E : Env} {u : Value}, u.folds = [] →
      Env.RCarryF_m297A D Δ L Ξ E Ξ (Env.consAnon u E) := by
    intro E u hu
    have hf : ∀ f, f ∈ (Env.consAnon u E).folds ↔ f ∈ E.folds := fun f => by
      simp only [Env.folds_consAnon, hu, List.nil_append]
    exact Env.RCarryF_m297A.of_outFrames rfl
      (Env.anchors_mem_of_folds fun f h => (hf f).mp h)
      (Env.hidden_mem_of_folds fun f h => (hf f).mp h)
      (Env.hctx_le_of_anchors (Env.hidden_mem_of_folds fun f h => (hf f).mp h)
        (Env.anchors_mem_of_folds fun f h => (hf f).mpr h))
  cases h with
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      exact EvalRv.rCarryF_of_outFrames_m342 hw hc
        (.shrBorrowFresh he hp hl hge hsub hav hf hwrite hv)
        (write_outFrames_current (noShrDeref_place_current hw hc hp) hwrite) hnd L Ξ
  | shrBorrowBorrow he hen hp hl hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hra := hpe.read_at_output (envRead_enterSharedLoan hl)
      exact ((Env.RCarryF_m297A.of_cyclicSetsEq_m297A (EnlargeCyclicSets.cyclicSetsEq hen)).trans
        (Env.RCarryF_m297A.hiddenWrap_m297A hra hwrite)).trans (hfin rfl)
  | shrBorrowLoan he hen hp hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      have hra := hpe.read_at_output (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp))
      exact ((Env.RCarryF_m297A.of_cyclicSetsEq_m297A (EnlargeCyclicSets.cyclicSetsEq hen)).trans
        (Env.RCarryF_m297A.hiddenWrap_m297A hra hwrite)).trans (hfin rfl)
  | op he | resBorrow he | mutBorrow he | boolNot he | binOpArith he | binOpCmp he
  | binOpBoolCmp he | intNot he | intNeg he | binOpBit he | binOpBoolBit he | binOpShift he
  | intCast he | boolCast he | new he | fnPtr he => cases he

end BorrowCheck.LLBCA.Call

end
