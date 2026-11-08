module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.BorrowFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

/-!
# The kill-step carry across an rvalue

An rvalue changes the frames below the current one only through the hidden shared-loan wraps of
`Rv-SharedBorrow-Borrow` and `Rv-SharedBorrow-Loan` and the `EnlargeCyclicSets` before them; every
other write is at a place of the current frame. No step adds a hidden lifetime. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **The carry across a hidden shared-loan wrap** (`Rv-SharedBorrow-Borrow`,
    `Rv-SharedBorrow-Loan`), in any frame. -/
theorem Env.KillCarry.hiddenWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} {π : Path} {v_a : Value} {ℓ : LoanId} {β : Option Lifetime}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
    Env.KillCarry D Δ L Ξ Ω Ξ Ω' := by
  have hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden := fun a ha => by
    rcases EnvWrite.hidden_mem hw a ha with h | h
    · exact h
    · exact EnvRead.hidden_subset hr a h
  refine ⟨fun k F _ hk => ?_, fun k F _ hk => ?_⟩
  swap
  · have hle := BC.Ctx.Le.extend_nil_subset Ξ.thaw hhid
    rcases EnvWrite.iterate_outFrames hr hw k with heq | ⟨π', hr', hw'⟩
    · rw [heq]
      exact hk.mono hle (Finset.Subset.refl _)
    · refine (Env.RevealPayload.envWrite hr' hw' fun root root' hl hrd hwr =>
        hk.insert (e₀ := .loan) hl hrd hwr (fun e c hc => ?_) rfl
          (by simp [Value.IsContentContainer]) (by simp [Value.hardInitLfts])
          (by simp [Value.toBC])).mono hle (Finset.Subset.refl _)
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact ⟨rfl, hc.symm⟩
      | _ => simp [Value.childAt] at hc
  have hk' := hk.mono_hidden (Y := Ω'.hidden) hhid
  rcases EnvWrite.iterate_outFrames hr hw k with heq | ⟨π', hr', hw'⟩
  · rw [heq]
    exact hk'
  · refine hk'.wrap (e₀ := .loan) hr' hw' ?_ rfl (fun h => by cases h)
      (.inr (by simp [Value.toBC]))
    intro e c
    cases e with
    | loan => simp [Value.childAt, eq_comm]
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt]

/-- **An rvalue adds no hidden lifetime.** -/
theorem EvalRv.hidden_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {rv : BC.Rvalue} {v : Value} (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (h : EvalRv D Δ Γ Ω rv v Ω') : ∀ a ∈ (Env.consAnon v Ω').hidden, a ∈ Ω.hidden := by
  have hlit : ∀ {E E' : Env} {u : Value} {q : Option (SymbolId × Bool)}
      {lv : Literal} {o : BC.Operand},
      EvalOp D Δ Γ E o u E' → ∀ a ∈ (Env.consAnon (.lit q lv) E').hidden, a ∈ E.hidden := by
    intro E E' u q lv o ho a ha
    apply EvalOp.hidden_mem ho (fun _ h => h) a
    simp only [Env.hidden_consAnon, Value.hidden, List.nil_append] at ha
    simp only [Env.hidden_consAnon, List.mem_append]
    exact .inr ha
  have hlit₂ : ∀ {E E₁ E' : Env} {u₁ u₂ : Value} {q : Option (SymbolId × Bool)}
      {lv : Literal} {o₁ o₂ : BC.Operand},
      EvalOp D Δ Γ E o₁ u₁ E₁ → EvalOp D Δ Γ E₁ o₂ u₂ E' →
      ∀ a ∈ (Env.consAnon (.lit q lv) E').hidden, a ∈ E.hidden := by
    intro E E₁ E' u₁ u₂ q lv o₁ o₂ ho₁ ho₂ a ha
    exact hlit (q := q) (lv := lv) ho₁ a (by
      simp only [Env.hidden_consAnon, Value.hidden, List.nil_append] at ha ⊢
      exact hlit (q := q) (lv := lv) ho₂ a (by
        simpa only [Env.hidden_consAnon, Value.hidden, List.nil_append] using ha))
  cases h with
  | op _ ho => exact EvalOp.hidden_mem ho (fun _ h => h)
  | mutBorrow _ hp _ _ _ _ _ hwr hv =>
      subst hv
      intro a ha
      rw [Env.hidden_consAnon, List.mem_append] at ha
      rcases ha with ha | ha
      · exact EnvRead.hidden_subset (place_envRead hp) a ha
      · rcases EnvWrite.hidden_mem hwr a ha with h | h
        · exact h
        · simp [Value.hidden] at h
  | shrBorrowFresh _ hp _ _ _ _ _ hwr hv =>
      subst hv
      intro a ha
      simp only [Env.hidden_consAnon, Value.hidden, List.nil_append] at ha
      rcases EnvWrite.hidden_mem hwr a ha with h | h
      · exact h
      · exact EnvRead.hidden_subset (place_noShrDeref_envRead hc hp) a h
  | shrBorrowBorrow _ hen hp hl _ _ hpe _ _ _ hwr hv =>
      subst hv
      intro a ha
      simp only [Env.hidden_consAnon, Value.hidden, List.nil_append] at ha
      rw [← (EnlargeCyclicSets.cyclicSetsEq hen).hidden]
      rcases EnvWrite.hidden_mem hwr a ha with h | h
      · exact h
      · exact EnvRead.hidden_subset (hpe.read_at_output (envRead_enterSharedLoan hl)) a h
  | shrBorrowLoan _ hen hp _ _ hpe _ _ _ hwr hv =>
      subst hv
      intro a ha
      simp only [Env.hidden_consAnon, Value.hidden, List.nil_append] at ha
      rw [← (EnlargeCyclicSets.cyclicSetsEq hen).hidden]
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      rcases EnvWrite.hidden_mem hwr a ha with h | h
      · exact h
      · exact EnvRead.hidden_subset
          (hpe.read_at_output (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp))) a h
  | resBorrow _ hp _ _ _ _ _ _ _ _ hwr hv =>
      subst hv
      intro a ha
      simp only [Env.hidden_consAnon, Value.hidden, List.nil_append] at ha
      rcases EnvWrite.hidden_mem hwr a ha with h | h
      · exact h
      · exact EnvRead.hidden_subset (place_envRead hp) a h
  | boolNot _ ho _ hv => subst hv; exact hlit ho
  | binOpArith _ ho₁ _ ho₂ _ _ hv => subst hv; exact hlit₂ ho₁ ho₂
  | binOpCmp _ ho₁ _ ho₂ _ hv => subst hv; exact hlit₂ ho₁ ho₂
  | binOpBoolCmp _ ho₁ _ ho₂ _ hv => subst hv; exact hlit₂ ho₁ ho₂
  | intNot _ ho _ hv => subst hv; exact hlit ho
  | intNeg _ ho _ _ hv => subst hv; exact hlit ho
  | binOpBit _ ho₁ _ ho₂ _ hv => subst hv; exact hlit₂ ho₁ ho₂
  | binOpBoolBit _ ho₁ _ ho₂ _ hv => subst hv; exact hlit₂ ho₁ ho₂
  | binOpShift _ ho₁ _ ho₂ _ hv => subst hv; exact hlit₂ ho₁ ho₂
  | intCast _ ho _ hv => subst hv; exact hlit ho
  | boolCast _ ho _ hv => subst hv; exact hlit ho
  | new _ ho hv =>
      subst hv
      intro a ha
      exact EvalOp.hidden_mem ho (fun _ h => h) a (by
        simpa only [Env.hidden_consAnon, Value.hidden] using ha)
  | fnPtr =>
      rename_i hv hΩ
      subst hv hΩ
      intro a ha
      simpa only [Env.hidden_consAnon, Value.hidden, List.nil_append] using ha

/-- The carry of an rvalue keeping the outer frames. -/
theorem EvalRv.killCarry_of_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value} (hw : Env.WellFormed D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω rv v Ω') (hout : Ω'.outFrames = Ω.outFrames) :
    ∀ L Ξ, Env.KillCarry D Δ L Ξ Ω Ξ (Env.consAnon v Ω') :=
  fun _ _ => Env.KillCarry.of_outFrames_eq hout (EvalRv.hidden_mem hw hc h)

/-- **The carry of a shared borrow**: the fresh loan is written in the current frame, a reborrow
    wraps the reached value in a hidden shared loan, in any frame. -/
theorem EvalRv.killCarry_shrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {v : Value} (hw : Env.WellFormed D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω (.shrBorrow p) v Ω') :
    ∀ L Ξ, Env.KillCarry D Δ L Ξ Ω Ξ (Env.consAnon v Ω') := by
  intro L Ξ
  have hhid := EvalRv.hidden_mem hw hc h
  cases h with
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      have hout := write_outFrames_current (noShrDeref_place_current hw hc hp) hwrite
      exact Env.KillCarry.of_outFrames_eq hout hhid
  | shrBorrowBorrow he hen hp hl hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hk₁ : Env.KillCarry D Δ L Ξ Ω Ξ _ :=
        Env.KillCarry.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq hen)
      have hk₂ : Env.KillCarry D Δ L Ξ _ Ξ _ :=
        Env.KillCarry.hiddenWrap (hpe.read_at_output (envRead_enterSharedLoan hl)) hwrite
      refine (hk₁.trans hk₂).trans (Env.KillCarry.of_outFrames_eq rfl ?_)
      intro a ha
      simpa only [Env.hidden_consAnon, Value.hidden, List.nil_append] using ha
  | shrBorrowLoan he hen hp hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      have hk₁ : Env.KillCarry D Δ L Ξ Ω Ξ _ :=
        Env.KillCarry.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq hen)
      have hk₂ : Env.KillCarry D Δ L Ξ _ Ξ _ :=
        Env.KillCarry.hiddenWrap
          (hpe.read_at_output (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp))) hwrite
      refine (hk₁.trans hk₂).trans (Env.KillCarry.of_outFrames_eq rfl ?_)
      intro a ha
      simpa only [Env.hidden_consAnon, Value.hidden, List.nil_append] using ha
  | op he | resBorrow he | mutBorrow he | boolNot he | binOpArith he | binOpCmp he
  | binOpBoolCmp he | intNot he | intNeg he | binOpBit he | binOpBoolBit he | binOpShift he
  | intCast he | boolCast he | new he | fnPtr he => cases he

end BorrowCheck.LLBCA.Call
