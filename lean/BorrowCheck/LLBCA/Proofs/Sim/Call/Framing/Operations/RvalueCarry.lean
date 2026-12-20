module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.BorrowFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEval
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEval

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
theorem Env.KillCarry.hiddenWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} {π : Path} {v_a : Value} {ℓ : LoanId} {β : Option Lifetime}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω' := by
  have hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω :=
    id (EnvWrite.hctx_eq hw hr (by simp only [Value.folds]))
  have hold : Env.KillCarryOld D Δ L Φ Ξ Ω Ξ Ω' := by
    refine ⟨fun k F _ hk => ?_, fun k F _ hk => ?_,
      Env.FrzCarry.of_write hr hw (by simp [Value.initLfts])
        (hw.anchors_sub hr (by simp only [Value.anchorList, Value.folds]; exact List.Subperm.refl _)),
      .ofReal (Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk => ?_),
      Env.AnchCarryP_m155I.of_envWrite_m167B hr hw (fun _ root out _ hrd hwr =>
          Value.AnchRootStep_m167B.of_write hrd hwr
            (Write.toBC_lifetimes_mono hwr hrd (by simp [Value.toBC]))
            (by simp [Value.initLfts]) fun G _ h => h.shrWrap_m160A hrd hwr)
        (hw.anchors_sub hr (by simp only [Value.anchorList, Value.folds]; exact List.Subperm.refl _))⟩
    rotate_right
    · -- the outer-view kill-steps: the wrap keeps the borrows and their BC views
      have hk' := hk
      rw [← hW] at hk'
      rcases EnvWrite.iterate_outFrames hr hw k with heq | ⟨π', hr', hw'⟩
      · rw [heq]
        exact hk'
      · refine hk'.wrap (e₀ := .loan) hr' hw' ?_ rfl (fun h => by cases h)
          (.inr (by simp [Value.toBC]))
        intro e c
        cases e with
        | loan => simp [Value.childAt, eq_comm]
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt]
    swap
    · have hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ.thaw Ω') := hW ▸ BC.Ctx.Le.refl _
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
    have hk' := hk
    rw [← hW] at hk'
    rcases EnvWrite.iterate_outFrames hr hw k with heq | ⟨π', hr', hw'⟩
    · rw [heq]
      exact hk'
    · refine hk'.wrap (e₀ := .loan) hr' hw' ?_ rfl (fun h => by cases h)
        (.inr (by simp [Value.toBC]))
      intro e c
      cases e with
      | loan => simp [Value.childAt, eq_comm]
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt]
  exact Env.KillCarry.ofOld hold (Env.OuterFormsCarry.touch_TODO (.hiddenWrap hr hw))

/-- **An rvalue adds no hidden lifetime.** -/
theorem EvalRv.hidden_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {rv : BC.Rvalue} {v : Value} (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (h : EvalRv D Δ Γ Ω rv v Ω') : ∀ a ∈ (Env.consAnon v Ω').hidden, a ∈ Ω.hidden := by
  have hlit : ∀ {E E' : Env} {u : Value} {q : Option (SymbolicId × Bool)}
      {lv : Literal} {o : BC.Operand},
      EvalOp D Δ Γ E o u E' → ∀ a ∈ (Env.consAnon (.lit q lv) E').hidden, a ∈ E.hidden := by
    intro E E' u q lv o ho a ha
    apply EvalOp.hidden_mem ho (fun _ h => h) a
    simp only [Env.hidden_consAnon, Value.hidden, List.nil_append] at ha
    simp only [Env.hidden_consAnon, List.mem_append]
    exact .inr ha
  have hlit₂ : ∀ {E E₁ E' : Env} {u₁ u₂ : Value} {q : Option (SymbolicId × Bool)}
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

/-- **An rvalue keeps the folded values**: moved and borrowed values stay in the environment or
    in the result, and the literal operands of the arithmetic have none. -/
theorem EvalRv.folds_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {rv : BC.Rvalue} {v : Value} (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (h : EvalRv D Δ Γ Ω rv v Ω') : ∀ f ∈ Ω.folds, f ∈ (Env.consAnon v Ω').folds := by
  have hlit : ∀ {E E' : Env} {q : Option (SymbolicId × Bool)} {lv : Literal} {o : BC.Operand}
      {q' : Option (SymbolicId × Bool)} {lv' : Literal},
      EvalOp D Δ Γ E o (.lit q lv) E' → ∀ f ∈ E.folds, f ∈ (Env.consAnon (.lit q' lv') E').folds := by
    intro E E' q lv o q' lv' ho f hf
    have h' := EvalOp.folds_mem ho f hf
    simpa only [Env.folds_consAnon, Value.folds, List.nil_append] using h'
  have hlit₂ : ∀ {E E₁ E' : Env} {q₀ q₁ : Option (SymbolicId × Bool)} {l₀ l₁ : Literal}
      {o₁ o₂ : BC.Operand} {q' : Option (SymbolicId × Bool)} {lv' : Literal},
      EvalOp D Δ Γ E o₁ (.lit q₀ l₀) E₁ → EvalOp D Δ Γ E₁ o₂ (.lit q₁ l₁) E' →
      ∀ f ∈ E.folds, f ∈ (Env.consAnon (.lit q' lv') E').folds := by
    intro E E₁ E' q₀ q₁ l₀ l₁ o₁ o₂ q' lv' ho₁ ho₂ f hf
    have h₁ := hlit (q' := q') (lv' := lv') ho₁ f hf
    simp only [Env.folds_consAnon, Value.folds, List.nil_append] at h₁
    exact hlit ho₂ f h₁
  have hwrite : ∀ {E E' : Env} {π : Path} {old new : Value} {u : Value},
      EnvWrite E π new E' → EnvRead E π old → (∀ f ∈ old.folds, f ∈ new.folds ∨ f ∈ u.folds) →
      ∀ f ∈ E.folds, f ∈ (Env.consAnon u E').folds := by
    intro E E' π old new u hwr hrd hold f hf
    rw [Env.folds_consAnon, List.mem_append]
    rcases EnvWrite.folds_mem hwr hrd f hf with h | h
    · exact .inr h
    · rcases hold f h with h | h
      · exact .inr (EnvWrite.new_folds_mem hwr f h)
      · exact .inl h
  cases h with
  | op _ ho => exact EvalOp.folds_mem ho
  | mutBorrow _ hp _ _ _ _ _ hwr hv =>
      subst hv
      exact hwrite hwr (place_envRead hp) fun f h => .inr (by simpa only [Value.folds] using h)
  | shrBorrowFresh _ hp _ _ _ _ _ hwr hv =>
      subst hv
      exact hwrite hwr (place_noShrDeref_envRead hc hp) fun f h => .inl (by
        simpa only [Value.folds] using h)
  | shrBorrowBorrow _ hen hp hl _ _ hpe _ _ _ hwr hv =>
      subst hv
      intro f hf
      rw [← (EnlargeCyclicSets.cyclicSetsEq hen).folds] at hf
      exact hwrite hwr (hpe.read_at_output (envRead_enterSharedLoan hl)) (fun f h => .inl (by
        simpa only [Value.folds] using h)) f hf
  | shrBorrowLoan _ hen hp _ _ hpe _ _ _ hwr hv =>
      subst hv
      intro f hf
      rw [← (EnlargeCyclicSets.cyclicSetsEq hen).folds] at hf
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      exact hwrite hwr
        (hpe.read_at_output (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp)))
        (fun f h => .inl (by simpa only [Value.folds] using h)) f hf
  | resBorrow _ hp _ _ _ _ _ _ _ _ hwr hv =>
      subst hv
      exact hwrite hwr (place_envRead hp) fun f h => .inl (by simpa only [Value.folds] using h)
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
      intro f hf
      simpa only [Env.folds_consAnon, Value.folds] using EvalOp.folds_mem ho f hf
  | fnPtr =>
      rename_i hv hΩ
      subst hv hΩ
      intro f hf
      rw [Env.folds_consAnon]
      exact List.mem_append_right _ hf

private theorem evalOp_upConstraints_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω') :
    Ω'.upConstraints = Ω.upConstraints := by
  induction h with
  | move _ _ _ _ hw =>
      cases hw with | base _ _ hΩ => subst hΩ; rfl
  | copy _ _ _ hΩ | lit _ _ hΩ | literalValue _ _ hΩ =>
      exact congrArg Env.upConstraints hΩ
  | @tuple _ _ _ _ ops vs Ωs _ _ henvs h0 hlast _ _ ih =>
      subst h0 hlast
      have aux : ∀ k (hk : k < Ωs.length), Ωs[k].upConstraints = Ωs[0].upConstraints := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
            intro hk
            have hs := ih k (by omega)
            simp only [Env.upConstraints_consAnonList] at hs
            exact hs.trans (ihk (by omega))
      exact aux ops.length (by omega)
  | @cons _ _ _ _ _ _ _ ops _ Ωs _ _ _ _ henvs h0 _ _ _ _ _ _ _ _ _ hlast ih =>
      subst h0 hlast
      have aux : ∀ k (hk : k < Ωs.length), Ωs[k].upConstraints = Ωs[0].upConstraints := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
            intro hk
            have hs := ih k (by omega)
            simp only [Env.upConstraints_consAnonList] at hs
            exact hs.trans (ihk (by omega))
      exact aux ops.length (by omega)

private theorem evalRv_upConstraints_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value} (h : EvalRv D Δ Γ Ω rv v Ω') :
    Ω'.upConstraints = Ω.upConstraints := by
  cases h with
  | op _ hop | boolNot _ hop _ _ | intNot _ hop _ _ | intNeg _ hop _ _ _
  | intCast _ hop _ _ | boolCast _ hop _ _ | new _ hop _ =>
      exact evalOp_upConstraints_eq hop
  | binOpArith _ h1 _ h2 _ _ _ | binOpCmp _ h1 _ h2 _ _ | binOpBoolCmp _ h1 _ h2 _ _
  | binOpBit _ h1 _ h2 _ _ | binOpBoolBit _ h1 _ h2 _ _ | binOpShift _ h1 _ h2 _ _ =>
      exact (evalOp_upConstraints_eq h2).trans (evalOp_upConstraints_eq h1)
  | mutBorrow _ _ _ _ _ _ _ hw _ | resBorrow _ _ _ _ _ _ _ _ _ _ hw _
  | shrBorrowFresh _ _ _ _ _ _ _ hw _ =>
      cases hw with | base _ _ hΩ => subst hΩ; rfl
  | shrBorrowBorrow _ hc _ _ _ _ _ _ _ _ hw _ | shrBorrowLoan _ hc _ _ _ _ _ _ _ hw _ =>
      have h1 : _ = _ := hc.cyclicSetsEq.upConstraints
      cases hw with | base _ _ hΩ => subst hΩ; exact h1
  | fnPtr =>
      rename_i hΩ
      exact congrArg Env.upConstraints hΩ

/-- The carry of an rvalue keeping the outer frames. -/
theorem EvalRv.killCarry_of_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value} (hw : Env.WellFormed D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω rv v Ω') (hout : Ω'.outFrames = Ω.outFrames) :
    ∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ (Env.consAnon v Ω') :=
  fun _ _ _ => Env.KillCarry.of_outFrames_eq ((Env.outFrames_consAnonList [v] Ω').trans hout)
    (EvalRv.hidden_mem hw hc h)
    (Env.anchors_mem_of_folds (EvalRv.folds_mem hw hc h))
    (Env.hctx_up_of_sub (by simp [evalRv_upConstraints_eq h])
      (fun x hx => .inl (Env.hidden_mem_of_folds (EvalRv.folds_mem hw hc h) x hx))
      (fun _ _ hl hnh => ⟨hl, fun hm => hnh (EvalRv.hidden_mem hw hc h _ hm)⟩))

/-- **The carry of a shared borrow**: the fresh loan is written in the current frame, a reborrow
    wraps the reached value in a hidden shared loan, in any frame. -/
theorem EvalRv.killCarry_shrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {v : Value} (hw : Env.WellFormed D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω (.shrBorrow p) v Ω') :
    ∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ (Env.consAnon v Ω') := by
  intro L Φ Ξ
  have hhid := EvalRv.hidden_mem hw hc h
  have hup := evalRv_upConstraints_eq h
  cases h with
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      have hout := write_outFrames_current (noShrDeref_place_current hw hc hp) hwrite
      have hfolds := EvalRv.folds_mem hw hc (.shrBorrowFresh he hp hl hge hsub hav hf hwrite hv)
      exact Env.KillCarry.of_outFrames_eq ((Env.outFrames_consAnonList [v] Ω').trans hout) hhid
        (Env.anchors_mem_of_folds hfolds)
        (Env.hctx_up_of_sub (by simp [hup])
          (fun x hx => .inl (Env.hidden_mem_of_folds hfolds x hx))
          (fun _ _ hl' hnh => ⟨hl', fun hm => hnh (hhid _ hm)⟩))
  | shrBorrowBorrow he hen hp hl hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hk₁ : Env.KillCarry D Δ L Φ Ξ Ω Ξ _ :=
        Env.KillCarry.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq hen)
      have hra := hpe.read_at_output (envRead_enterSharedLoan hl)
      have hk₂ : Env.KillCarry D Δ L Φ Ξ _ Ξ _ :=
        Env.KillCarry.hiddenWrap hra hwrite
      exact (hk₁.trans hk₂).trans (Env.KillCarry.of_outFrames_folds rfl fun f => by
        simp only [Env.folds_consAnon, Value.folds, List.nil_append])
  | shrBorrowLoan he hen hp hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      have hk₁ : Env.KillCarry D Δ L Φ Ξ Ω Ξ _ :=
        Env.KillCarry.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq hen)
      have hra := hpe.read_at_output (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp))
      have hk₂ : Env.KillCarry D Δ L Φ Ξ _ Ξ _ :=
        Env.KillCarry.hiddenWrap hra hwrite
      exact (hk₁.trans hk₂).trans (Env.KillCarry.of_outFrames_folds rfl fun f => by
        simp only [Env.folds_consAnon, Value.folds, List.nil_append])
  | op he | resBorrow he | mutBorrow he | boolNot he | binOpArith he | binOpCmp he
  | binOpBoolCmp he | intNot he | intNeg he | binOpBit he | binOpBoolBit he | binOpShift he
  | intCast he | boolCast he | new he | fnPtr he => cases he

/-- **P3 across an rvalue evaluation keeping the outer frames** (the twin of
    `EvalRv.killCarry_of_outFrames`; round 19, `reports/bc3-w1-r19.md` part 3). -/
theorem EvalRv.trackedUncrossable_of_outFrames {D : BC.DeclCtx} {Ω Ω' : Env} {v : Value}
    (hout : Ω'.outFrames = Ω.outFrames) (L Φ : Nat → Finset Lifetime)
    (h : Env.TrackedUncrossable D L Φ Ω) :
    Env.TrackedUncrossable D L Φ (Env.consAnon v Ω') :=
  h.of_outFrames_eq ((Env.outFrames_consAnonList [v] Ω').trans hout)

/-- **P3 across a shared borrow** (the twin of `EvalRv.killCarry_shrBorrow`): a fresh shared
    loan is written in the current frame; a reborrow through a borrow or a loan enlarges the
    cyclic sets (`Env.TrackedUncrossable.of_cyclicSetsEq`) and inserts the hidden wrap
    (`Env.TrackedUncrossable.hiddenWrap`). -/
theorem EvalRv.trackedUncrossable_shrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {v : Value} (hw : Env.WellFormed D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω (.shrBorrow p) v Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossable D L Φ Ω) :
    Env.TrackedUncrossable D L Φ (Env.consAnon v Ω') := by
  cases h with
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      exact EvalRv.trackedUncrossable_of_outFrames
        (write_outFrames_current (noShrDeref_place_current hw hc hp) hwrite) L Φ hP3
  | shrBorrowBorrow he hen hp hl hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hra := hpe.read_at_output (envRead_enterSharedLoan hl)
      exact EvalRv.trackedUncrossable_of_outFrames rfl L Φ
        ((hP3.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq hen)).hiddenWrap hra hwrite)
  | shrBorrowLoan he hen hp hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      have hra := hpe.read_at_output (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp))
      exact EvalRv.trackedUncrossable_of_outFrames rfl L Φ
        ((hP3.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq hen)).hiddenWrap hra hwrite)
  | op he | resBorrow he | mutBorrow he | boolNot he | binOpArith he | binOpCmp he
  | binOpBoolCmp he | intNot he | intNeg he | binOpBit he | binOpBoolBit he | binOpShift he
  | intCast he | boolCast he | new he | fnPtr he => cases he

/-- **P3-X across an rvalue evaluation keeping the outer frames** (round m58A; the X twin of
    `EvalRv.trackedUncrossable_of_outFrames`). -/
theorem EvalRv.trackedUncrossableX_of_outFrames_m58A {D : BC.DeclCtx} {Ω Ω' : Env} {v : Value}
    (hout : Ω'.outFrames = Ω.outFrames) (L Φ : Nat → Finset Lifetime)
    (h : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D L Φ (Env.consAnon v Ω') :=
  h.of_outFrames_eq ((Env.outFrames_consAnonList [v] Ω').trans hout)

/-- **P3-X across a shared borrow** (round m58A; the X twin of
    `EvalRv.trackedUncrossable_shrBorrow`): a fresh shared loan is written in the current frame;
    a reborrow through a borrow or a loan enlarges the cyclic sets
    (`Env.TrackedUncrossableX.of_cyclicSetsEq_m23`) and inserts the hidden wrap
    (`Env.TrackedUncrossableX.hiddenWrap_m23`). -/
theorem EvalRv.trackedUncrossableX_shrBorrow_m58A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value} (hw : Env.WellFormed D Δ Γ Ω)
    (hc : Ω.ClosedCycles) (h : EvalRv D Δ Γ Ω (.shrBorrow p) v Ω') (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D L Φ (Env.consAnon v Ω') := by
  cases h with
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      exact EvalRv.trackedUncrossableX_of_outFrames_m58A
        (write_outFrames_current (noShrDeref_place_current hw hc hp) hwrite) L Φ hP3
  | shrBorrowBorrow he hen hp hl hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hra := hpe.read_at_output (envRead_enterSharedLoan hl)
      exact EvalRv.trackedUncrossableX_of_outFrames_m58A rfl L Φ
        ((hP3.of_cyclicSetsEq_m23 (EnlargeCyclicSets.cyclicSetsEq hen)).hiddenWrap_m23 hra hwrite)
  | shrBorrowLoan he hen hp hβ hge hpe hss hal hf hwrite hv =>
      subst hv
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets hen ⟨hw.weak, hc⟩).2
      have hra := hpe.read_at_output (envRead_enterSharedLoan (place_noShrDeref_envRead hc₁ hp))
      exact EvalRv.trackedUncrossableX_of_outFrames_m58A rfl L Φ
        ((hP3.of_cyclicSetsEq_m23 (EnlargeCyclicSets.cyclicSetsEq hen)).hiddenWrap_m23 hra hwrite)
  | op he | resBorrow he | mutBorrow he | boolNot he | binOpArith he | binOpCmp he
  | binOpBoolCmp he | intNot he | intNeg he | binOpBit he | binOpBoolBit he | binOpShift he
  | intCast he | boolCast he | new he | fnPtr he => cases he

end BorrowCheck.LLBCA.Call
