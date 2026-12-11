module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposedWrite248

/-!
# P3-N across an rvalue evaluation (round m262B)

The P3-N twins of the P3-X rvalue carries (`EvalRv.trackedUncrossableX_of_outFrames_m58A`,
`EvalRv.trackedUncrossableX_shrBorrow_m58A`), for the N half of the caller carries: the
enlargement of the cyclic sets (`Env.TrackedUnexposed.of_cyclicSetsEq_m262B`, twin of
`Env.TrackedUncrossableX.of_cyclicSetsEq_m23`) and the hidden wrap of a shared reborrow
(`Env.TrackedUnexposed.hiddenWrap_m262B`, from `Env.TrackedUnexposed.slIns_m248B`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **P3-N across an enlargement of the cyclic sets** (twin of
    `Env.TrackedUncrossableX.of_cyclicSetsEq_m23`). -/
theorem Env.TrackedUnexposed.of_cyclicSetsEq_m262B {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hP3 : Env.TrackedUnexposed D L Φ Ω) (h : Env.CyclicSetsEq Ω Ω') :
    Env.TrackedUnexposed D L Φ Ω' := by
  intro d π x root' ℓ α₀ α τ_p_0 τ_p w' ho hb hr htr hx
  have hd := h.iterate_outFrames_tu d
  unfold Env.CyclicSetsEq at hd
  have hlen : ∀ Ω₀ : Env,
      Ω₀.eraseCyclicSets.curFrame.bindings.length = Ω₀.curFrame.bindings.length := by
    intro Ω₀
    rw [Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings, List.length_map]
  have ho' : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hlen, hd, hlen]
    exact ho
  have hb' := congrArg (fun E : Env => E.bindings[π.pos]?) hd
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hb, Option.map_some] at hb'
  obtain ⟨⟨b₀, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hre⟩ := he
  have hr' := hr.eraseCyclicSets
  rw [← hre] at hr'
  obtain ⟨r, hr₀, hre'⟩ := Read.of_eraseCyclicSets hr'
  cases r with
  | mutBorrow ℓ' α₀' α' τ₁ τ₂ w =>
      simp only [Value.eraseCyclicSets, Value.mutBorrow.injEq] at hre'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hre'
      exact hP3 d π x root ℓ α₀ α τ_p_0 τ_p w ho' hb₀ hr₀ htr
        (Value.ExposedMB.of_eraseCyclicSets_eq_m23 hre hx)
  | bot o τ => cases o with | none | some _ => simp [Value.eraseCyclicSets] at hre'
  | _ => simp [Value.eraseCyclicSets] at hre'

/-- **P3-N across the hidden wrap of a shared reborrow** (twin of
    `Env.TrackedUncrossableX.hiddenWrap_m23`). -/
theorem Env.TrackedUnexposed.hiddenWrap_m262B {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {v_a : Value} {ℓ : LoanId} {β : Option Lifetime}
    (hP3 : Env.TrackedUnexposed D L Φ Ω)
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
    Env.TrackedUnexposed D L Φ Ω' := by
  cases hw with
  | base hl hwr hΩ =>
      cases hr with
      | base hl' hrd =>
          rw [hl] at hl'
          cases hl'
          subst hΩ
          exact Env.TrackedUnexposed.slIns_m248B hP3 hl hrd hwr

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx}

/-- **P3-N across an rvalue evaluation keeping the outer frames.** -/
theorem EvalRv.trackedUnexposed_of_outFrames_m262B {Ω Ω' : Env} {v : Value}
    (hout : Ω'.outFrames = Ω.outFrames) (L Φ : Nat → Finset Lifetime)
    (h : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ (Env.consAnon v Ω') :=
  h.of_outFrames_eq ((Env.outFrames_consAnonList [v] Ω').trans hout)

/-- **P3-N across a shared borrow** (twin of `EvalRv.trackedUncrossableX_shrBorrow_m58A`). -/
theorem EvalRv.trackedUnexposed_shrBorrow_m262B {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value} (hw : Env.WellFormed D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω (.shrBorrow p) v Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) :
    Env.TrackedUnexposed D L Φ (Env.consAnon v Ω') := by
  cases h with
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      exact EvalRv.trackedUnexposed_of_outFrames_m262B
        (write_outFrames_current (noShrDeref_place_current hw hc hp) hwrite) L Φ hP3
  | shrBorrowBorrow he hen hp hl hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hra := hpe.read_at_output (envRead_enterSharedLoan hl)
      exact EvalRv.trackedUnexposed_of_outFrames_m262B rfl L Φ
        ((hP3.of_cyclicSetsEq_m262B (EnlargeCyclicSets.cyclicSetsEq hen)).hiddenWrap_m262B hra
          hwrite)
  | shrBorrowLoan he hen hp hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      have hra := hpe.read_at_output (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp))
      exact EvalRv.trackedUnexposed_of_outFrames_m262B rfl L Φ
        ((hP3.of_cyclicSetsEq_m262B (EnlargeCyclicSets.cyclicSetsEq hen)).hiddenWrap_m262B hra
          hwrite)
  | op he | resBorrow he | mutBorrow he | boolNot he | binOpArith he | binOpCmp he
  | binOpBoolCmp he | intNot he | intNeg he | binOpBit he | binOpBoolBit he | binOpShift he
  | intCast he | boolCast he | new he | fnPtr he => cases he

end BorrowCheck.LLBCA.Call

end
