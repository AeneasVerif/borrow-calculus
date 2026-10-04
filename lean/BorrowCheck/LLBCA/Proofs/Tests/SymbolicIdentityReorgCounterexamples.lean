module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarPayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ClosedPayloads
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

@[expose] public section

namespace BorrowCheck.LLBCA

open private Read.symbols_subset EnvRead.symbols_subset
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
open private EnvRead.substLifetimes EnvRead.substLifetimes_inv
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

private inductive PreparationStage where
  | symbolic
  | conditional
  | plain

private def preparationHidden : PreparationStage → Value
  | .symbolic => .symbolic ⟨0⟩ ⟨true, .bool true⟩
  | .conditional => .ifThenElse ⟨0⟩ true (.lit ⟨true, .bool true⟩) (.lit .bool)
  | .plain => .lit ⟨false, .bool true⟩

private def preparationEnv (stage : PreparationStage) : Env :=
  ⟨[.binding (.named "x") (.lit ⟨true, .bool false⟩),
    .frame, .binding .anon (preparationHidden stage)]⟩

private theorem preparation_read {stage : PreparationStage} {π : Path} {v : Value}
    (hr : EnvRead (preparationEnv stage) π v) :
    v = .lit ⟨true, .bool false⟩ ∨ v = preparationHidden stage ∨
      v = .lit ⟨true, .bool true⟩ := by
  cases hr with
  | base hl hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      simp only [preparationEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hr with
        | base hP he => exact .inl he
        | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
        | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
        | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv
      · cases stage with
        | symbolic | plain =>
            cases hr with
            | base hP he => exact .inr (.inl he)
            | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
            | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
            | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
            | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv
        | conditional =>
            cases hr with
            | base hP he => exact .inr (.inl he)
            | ifThenElse hv hP hi =>
                cases hv
                cases hi with
                | base hQ he => exact .inr (.inr he)
                | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
                | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
                | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
                | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv
            | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
            | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
            | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
            | fieldTuple hv | fieldAdt hv => cases hv

private theorem preparation_invariant (stage : PreparationStage) :
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] (preparationEnv stage) := by
  have noLoans {π v} (hr : EnvRead (preparationEnv stage) π v) : v.loans = [] := by
    rcases preparation_read hr with rfl | rfl | rfl
    · rfl
    · cases stage with
      | symbolic | conditional | plain => rfl
    · rfl
  have symRaw {π s lv} (hr : EnvRead (preparationEnv stage) π (.symbolic s lv)) :
      lv.lit = .bool true := by
    rcases preparation_read hr with he | he | he
    · cases he
    · cases stage with
      | symbolic => cases he; rfl
      | conditional | plain => cases he
    · cases he
  have condBit {π s b v τ} (hr : EnvRead (preparationEnv stage) π (.ifThenElse s b v τ)) :
      b = true := by
    rcases preparation_read hr with he | he | he
    · cases he
    · cases stage with
      | conditional => cases he; rfl
      | symbolic | plain => cases he
    · cases he
  have hd : BC.DeclCtx.empty.WellFormed := by
    simp [BC.DeclCtx.WellFormed, BC.DeclCtx.empty, BC.DeclCtx.HasTypeDecl, BC.DeclCtx.HasFunDecl]
  have hh : (preparationHidden stage).WellFormed BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∅ := by
    cases stage with
    | symbolic | plain => simp [preparationHidden, Value.WellFormed]
    | conditional =>
        simp only [preparationHidden, Value.WellFormed, BC.Value.WellFormed.lit_iff]
        exact ⟨trivial, trivial, BC.Compat.literalValue (lit := .bool true)
          (by simp only [Value.toBC, Literal.toBC]) rfl⟩
  have hwf : Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
      (preparationEnv stage) := by
    refine {
      declsWf := hd
      tyVarsWf := TyVarCtx.WellFormed.empty _ _
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      symbolicAgreement := fun hr hr' => (symRaw hr).trans (symRaw hr').symm
      symbolicConditionalAgreement := ?_
      allLive := ?_ }
    · simpa [preparationEnv, Env.bindings, Value.WellFormed] using hh
    · intro π vis ℓ a₀ a f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ a₀ a p c hr
      simpa [Value.loans] using noLoans hr
    · intro π vis ℓ a f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ b p c v hr
      simpa [Value.loans] using noLoans hr
    · intro π res vis ℓ a₀ b₀ b a p f fs c hr
      simpa [Value.loans] using noLoans hr
    · intro π res ℓ a₀ a b₀ b p f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π vis ℓ b₀ b f fs c hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ b₀ b f p fs hr
      simpa [Value.loans] using noLoans hr
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases preparation_read hr with rfl | rfl | rfl
      · cases hi
      · cases stage with
        | symbolic | conditional | plain => cases hi
      · cases hi
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases preparation_read hr with rfl | rfl | rfl
      · cases hi
      · cases stage with
        | symbolic | conditional | plain => cases hi
      · cases hi
    · intro π ℓ P a₀ τ₀ a τ hr
      simpa [Value.loans] using noLoans hr
    · intro π π' s lv b v τ hr hr'
      rw [condBit hr']
      exact symRaw hr
    · cases stage with
      | symbolic | conditional | plain =>
          simp [preparationEnv, preparationHidden, Env.AllValidLifetimes,
            Env.bindings, Value.AllValidLifetimes, BC.Value.AllValidLifetimes]
  refine ⟨⟨hwf, ?_, ?_⟩, ?_, ?_⟩
  · intro b v hv hb
    simp [preparationEnv, Env.bindings] at hv
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hb
    · cases stage with
      | symbolic => exact .symbolic rfl
      | plain => exact .lit rfl
      | conditional => exact .ifThenElse rfl (.lit rfl) (.lit rfl)
  · cases stage with
    | symbolic | conditional | plain =>
        simp [Env.OuterFramesFrozen, preparationEnv, Env.outFrames, Env.bindings,
          preparationHidden, Value.FrozenLifetimes, Value.AllValidLifetimes,
          BC.Value.AllValidLifetimes]
  · apply Env.ClosedCycles.of_roots
    intro i v hl
    obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
    change (b, v) ∈ (preparationEnv stage).bindings at hb
    simp only [preparationEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .lit
    · cases stage with
      | symbolic => exact .symbolic
      | plain => exact .lit
      | conditional => exact .ifThenElse .lit
  · apply Env.BorrowBound.acyclic (R := fun _ _ => False)
    · intro i v hl
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      change (b, v) ∈ (preparationEnv stage).bindings at hb
      simp only [preparationEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · trivial
      · cases stage with
        | symbolic | conditional | plain => trivial
    · intro a b c h
      exact h.elim
    · intro ℓ h
      exact h

private theorem preparation_subtype (stage : PreparationStage) {Λ : Finset LoanId} :
    Subtype BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∅ Λ
      (preparationHidden stage) (preparationHidden .plain) := by
  cases stage with
  | symbolic => exact .transRule (.symbolicElim rfl rfl) (.literalValue rfl rfl)
  | conditional =>
      exact .ifThenElseElim rfl (.literalValue rfl rfl)
        (.refl (by simp only [preparationHidden, Value.toBC, Literal.toBC, BC.Literal.Val.ty]))
  | plain => exact .refl rfl

private theorem preparation_reorg (stage : PreparationStage) :
    Reorg BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
      (preparationEnv stage) BC.LftCtx.empty (preparationEnv .plain) := by
  apply Reorg.single
  apply DirectReorg.subtype rfl
  · exact ⟨rfl, .refl rfl, rfl, preparation_subtype stage, trivial⟩
  · exact (preparation_invariant .plain).core.wellFormedAndLive.allLive

private theorem preparation_view (stage : PreparationStage) :
    (preparationEnv stage).toBC =
      ⟨[("x", .lit (.val (.bool false)))]⟩ := by
  simp [preparationEnv, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
    Value.toBC, Literal.toBC]

/-- Actual preparation eliminates conflicting hidden annotations before using
the original ID, even when a hidden conditional selected the opposite boolean. -/
theorem hidden_collision_exact_identity_preparation (conditional : Bool) :
    ∃ (Ω Ω_p : Env) (target : BC.Env),
      Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] Ω ∧
      (⟨0⟩ : SymbolId) ∈ Ω.symbols ∧
      (⟨0⟩ : SymbolId) ∉ Ω.toBC.symbols ∧
      Reorg BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty Ω BC.LftCtx.empty Ω_p ∧
      Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] Ω_p ∧
      Ω_p.toBC = Ω.toBC ∧ (⟨0⟩ : SymbolId) ∉ Ω_p.symbols ∧
      BC.EnvAccess BC.LftCtx.empty Ω.toBC ⟨"x", []⟩ .mut (.lit (.val (.bool false))) ⟨0, []⟩ ∧
      BC.EnvWrite Ω.toBC ⟨0, []⟩ (.symbolic ⟨0⟩ (.val (.bool false))) target ∧
      ∃ Ω', Reorg BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty Ω BC.LftCtx.empty Ω' ∧
        Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] Ω' ∧
        Ω'.toBC = target := by
  let stage := if conditional then PreparationStage.conditional else .symbolic
  let target : BC.Env := ⟨[("x", .symbolic ⟨0⟩ (.val (.bool false)))]⟩
  have ha (st : PreparationStage) :
      BC.EnvAccess BC.LftCtx.empty (preparationEnv st).toBC ⟨"x", []⟩
        .mut (.lit (.val (.bool false))) ⟨0, []⟩ := by
    rw [preparation_view]
    exact .base (by simp [BC.Env.findVarPos]) rfl (.base rfl rfl rfl) rfl
  have hw (st : PreparationStage) : BC.EnvWrite (preparationEnv st).toBC ⟨0, []⟩
      (.symbolic ⟨0⟩ (.val (.bool false))) target := by
    rw [preparation_view]
    exact .base rfl (.base rfl rfl) rfl
  have hf : (⟨0⟩ : SymbolId) ∉ (preparationEnv .plain).symbols := by
    simp [preparationEnv, preparationHidden, Env.symbols, Value.symbols]
  obtain ⟨Ω', hr, hi, he⟩ := freshSymbolic_sim_of_runtime_fresh
    (preparation_invariant .plain) (ha .plain) hf (hw .plain)
  refine ⟨preparationEnv stage, preparationEnv .plain, target,
    preparation_invariant stage, ?_, ?_, preparation_reorg stage,
    preparation_invariant .plain, (preparation_view .plain).trans (preparation_view stage).symm,
    hf, ha stage, hw stage, Ω', (preparation_reorg stage).trans hr, hi, he⟩
  · cases conditional with
    | false | true => simp [stage, preparationEnv, preparationHidden, Env.symbols, Value.symbols]
  · rw [preparation_view]
    simp [BC.Env.symbols, BC.Value.symbols]

private def opaqueΔ : TyVarCtx := ⟨fun _ => some (.lit .bool), ∅⟩

private def opaqueEnv : Env :=
  ⟨[.binding (.named "x") (.lit ⟨true, .bool false⟩),
    .binding (.named "opaque") (.var "X" (.symbolic ⟨0⟩ ⟨true, .bool true⟩))]⟩

private theorem opaque_read {π : Path} {v : Value} (hr : EnvRead opaqueEnv π v) :
    v = .lit ⟨true, .bool false⟩ ∨ v = .var "X" (.symbolic ⟨0⟩ ⟨true, .bool true⟩) ∨
      v = .symbolic ⟨0⟩ ⟨true, .bool true⟩ := by
  cases hr with
  | base hl hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      simp only [opaqueEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hr with
        | base hP he => exact .inl he
        | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
        | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
        | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv
      · cases hr with
        | base hP he => exact .inr (.inl he)
        | var hv hP hi =>
            cases hv
            cases hi with
            | base hQ he => exact .inr (.inr he)
            | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
            | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
            | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
            | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv
        | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
        | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
        | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv

private theorem opaque_invariant :
    Env.SimInvariant BC.DeclCtx.empty opaqueΔ BC.LftCtx.empty [] opaqueEnv := by
  have hd : BC.DeclCtx.empty.WellFormed := by
    simp [BC.DeclCtx.WellFormed, BC.DeclCtx.empty, BC.DeclCtx.HasTypeDecl, BC.DeclCtx.HasFunDecl]
  have hΔ : TyVarCtx.WellFormed BC.DeclCtx.empty opaqueΔ BC.LftCtx.empty := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro name τ he; cases he; simp only [BC.Value.hasNoVariable]
    · intro name τ he; cases he; exact BC.Value.WellFormed.lit_iff.mpr trivial
    · intro name τ he; cases he; simp only [BC.Value.AllFrozen]
    · intro name h; cases h
    · intro name h; cases h
    · intro name h; cases h
  have hv : (Value.var "X" (.symbolic ⟨0⟩ ⟨true, .bool true⟩)).WellFormed
      BC.DeclCtx.empty opaqueΔ BC.LftCtx.empty ∅ := by
    simp only [Value.WellFormed]
    refine ⟨.lit .bool, rfl, trivial, ?_, trivial,
      BC.Value.WellFormed.lit_iff.mpr trivial, fun h => h.elim⟩
    exact .transRule (.symbolicElim (s := ⟨0⟩) (τ_lit := .val (.bool true))
      (by simp only [Value.toBC, Literal.toBC]) rfl)
      (.literalValue (lit := .bool true) rfl rfl)
  have noLoans {π v} (hr : EnvRead opaqueEnv π v) : v.loans = [] := by
    rcases opaque_read hr with rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
  have hw : Env.WellFormedAndLive BC.DeclCtx.empty opaqueΔ BC.LftCtx.empty opaqueEnv := by
    refine {
      declsWf := hd
      tyVarsWf := hΔ
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      symbolicAgreement := ?_
      symbolicConditionalAgreement := ?_
      allLive := ?_ }
    · simpa [opaqueEnv, Env.bindings, Value.WellFormed] using hv
    · intro π vis ℓ a₀ a f fs hr; simpa [Value.loans] using noLoans hr
    · intro π ℓ a₀ a p c hr; simpa [Value.loans] using noLoans hr
    · intro π vis ℓ a f fs hr; simpa [Value.loans] using noLoans hr
    · intro π ℓ b p c v hr; simpa [Value.loans] using noLoans hr
    · intro π res vis ℓ a₀ b₀ b a p f fs c hr; simpa [Value.loans] using noLoans hr
    · intro π res ℓ a₀ a b₀ b p f fs hr; simpa [Value.loans] using noLoans hr
    · intro π vis ℓ b₀ b f fs c hr; simpa [Value.loans] using noLoans hr
    · intro π ℓ b₀ b f p fs hr; simpa [Value.loans] using noLoans hr
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases opaque_read hr with rfl | rfl | rfl
      · cases hi
      · cases hi
      · cases hi
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases opaque_read hr with rfl | rfl | rfl
      · cases hi
      · cases hi
      · cases hi
    · intro π ℓ P a₀ τ₀ a τ hr; simpa [Value.loans] using noLoans hr
    · intro π π' s lv lv' hr hr'
      have get {π s lv} (hr : EnvRead opaqueEnv π (.symbolic s lv)) :
          lv = ⟨true, .bool true⟩ := by
        rcases opaque_read hr with he | he | he
        · cases he
        · cases he
        · exact (Value.symbolic.inj he).2
      rw [get hr, get hr']
    · intro π π' s lv b v τ hr hr'
      rcases opaque_read hr' with he | he | he
      · cases he
      · cases he
      · cases he
    · simp [opaqueEnv, Env.AllValidLifetimes, Env.bindings, Value.AllValidLifetimes]
  refine ⟨⟨hw, ?_, ?_⟩, ?_, ?_⟩
  · intro b v hv hb
    subst b
    simp [opaqueEnv, Env.bindings] at hv
  · simp [Env.OuterFramesFrozen, opaqueEnv, Env.outFrames]
  · apply Env.ClosedCycles.of_roots
    intro i v hl
    obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
    change (b, v) ∈ opaqueEnv.bindings at hb
    simp [opaqueEnv, Env.bindings] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .lit
    · apply Value.ClosedCycles.of_children (v := .var "X" (.symbolic ⟨0⟩ ⟨true, .bool true⟩)) trivial
      intro e c hc
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact .symbolic
      | deref | loan | cycle | bot | field | ifThenElse => cases hc
  · apply Env.BorrowBound.acyclic (R := fun _ _ => False)
    · intro i v hl
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      change (b, v) ∈ opaqueEnv.bindings at hb
      simp [opaqueEnv, Env.bindings] at hb
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · trivial
      · trivial
    · intro a b c h; exact h.elim
    · intro ℓ h; exact h

private def environmentPayloads (es : List EnvElem) : List Value :=
  es.flatMap fun e => match e with
    | .frame => []
    | .binding _ v => Call.varPayloads v

private theorem environmentPayloads_subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Λ : Finset LoanId} {es es' : List EnvElem} (h : EnvSubtypeAux D Δ Γ Λ S es es') :
    environmentPayloads es' = environmentPayloads es := by
  induction es generalizing Λ es' with
  | nil => cases es' with
    | nil => rfl
    | cons e es => cases h
  | cons e es ih =>
      cases es' with
      | nil => cases e with
        | frame | binding => cases h
      | cons e' es' =>
          cases e with
          | frame =>
              cases e' with
              | frame =>
                  change EnvSubtypeAux D Δ Γ Λ S es es' at h
                  simpa only [environmentPayloads, List.flatMap_cons, List.nil_append] using ih h
              | binding b v => cases h
          | binding b v =>
              cases e' with
              | frame => cases h
              | binding b' v' =>
                  obtain ⟨rfl, hs, ht⟩ := h
                  change Call.varPayloads v' ++ environmentPayloads es' =
                    Call.varPayloads v ++ environmentPayloads es
                  rw [Call.subtype_varPayloads hs, ih ht]

private theorem payload_symbol_mem {Ω : Env} {s : SymbolId} {lv : Literal}
    (h : Value.symbolic s lv ∈ environmentPayloads Ω.elems) : s ∈ Ω.symbols := by
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp h
  cases e with
  | frame => cases hv
  | binding b v =>
      obtain ⟨name, P, hr⟩ := Call.mem_payloads_read v hv
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem
        (show (b, v) ∈ Ω.bindings from by
          exact List.mem_filterMap.mpr ⟨.binding b v, he, rfl⟩)
      have hl : Ω.lookup i = some v := by
        simp only [Env.lookup, List.getElem?_eq_getElem hi, hget, Option.map_some]
      have hs : EnvRead Ω ⟨i, P ++ [.var]⟩ (.symbolic s lv) :=
        .base hl (hr.append (.var rfl rfl (.base rfl rfl)))
      exact hs.symbols_subset (by simp [Value.symbols])

/-- A subtype-only freshening strategy cannot clear a symbol stored in an
opaque variable payload. This is not a refutation of arbitrary Reorg. -/
theorem opaque_payload_blocks_subtype_only_preparation :
    ∃ (Δ : TyVarCtx) (Ω : Env) (target : BC.Env),
      Env.SimInvariant BC.DeclCtx.empty Δ BC.LftCtx.empty [] Ω ∧
      (⟨0⟩ : SymbolId) ∉ Ω.toBC.symbols ∧
      BC.EnvAccess BC.LftCtx.empty Ω.toBC ⟨"x", []⟩ .mut (.lit (.val (.bool false))) ⟨0, []⟩ ∧
      BC.EnvWrite Ω.toBC ⟨0, []⟩ (.symbolic ⟨0⟩ (.val (.bool false))) target ∧
      ∀ Ω', Relation.ReflTransGen (EnvSubtype BC.DeclCtx.empty Δ BC.LftCtx.empty) Ω Ω' →
        (⟨0⟩ : SymbolId) ∈ Ω'.symbols := by
  let target : BC.Env :=
    ⟨[("x", .symbolic ⟨0⟩ (.val (.bool false))), ("opaque", .var "X")]⟩
  have hview : opaqueEnv.toBC =
      ⟨[("x", .lit (.val (.bool false))), ("opaque", .var "X")]⟩ := by
    simp [opaqueEnv, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
      Value.toBC, Literal.toBC]
  refine ⟨opaqueΔ, opaqueEnv, target, opaque_invariant, ?_, ?_, ?_, ?_⟩
  · simp [opaqueEnv, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, Value.toBC,
      Literal.toBC, BC.Env.symbols, BC.Value.symbols]
  · exact .base (by simp [opaqueEnv, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
      Value.toBC, Literal.toBC, BC.Env.findVarPos, List.findIdx?_cons])
      (by simp [opaqueEnv, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
        Value.toBC, Literal.toBC, BC.Env.lookup]) (.base rfl rfl rfl) rfl
  · rw [hview]
    exact .base rfl (.base rfl rfl) rfl
  · intro Ω' hs
    apply payload_symbol_mem (lv := ⟨true, .bool true⟩)
    have he : environmentPayloads Ω'.elems = environmentPayloads opaqueEnv.elems := by
      induction hs with
      | refl => rfl
      | tail hpre hstep ih => exact (environmentPayloads_subtype hstep).trans ih
    rw [he]
    simp [environmentPayloads, opaqueEnv, Call.varPayloads]

private def recoveryMarker : Value := .symbolic ⟨0⟩ ⟨true, .bool true⟩

private theorem recoveryMarker_read {P : PathElems} {v : Value}
    (h : Read recoveryMarker P v) : v = recoveryMarker := by
  cases h with
  | base hp he => exact he
  | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
  | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv | ifThenElse hv => cases hv

private theorem recovery_no_var {Ω : Env} {π : Path} {v : Value}
    (hp : ∀ {ρ name payload}, EnvRead Ω ρ (.var name payload) → payload = recoveryMarker)
    (hr : EnvRead Ω π v) (hne : v ≠ recoveryMarker) : PathElem.var ∉ π.projs := by
  intro hm
  obtain ⟨ρ, name, payload, P, hv, hrp⟩ := hr.var_ancestor hm
  rw [hp hv] at hrp
  exact hne (recoveryMarker_read hrp)

/- These fixture-specific certificates replace, rather than assume,
intermediate well-formedness during the unrestricted Reorg induction. -/
private def recoveryPure (Ω : Env) : Prop :=
  ∀ {ρ name payload}, EnvRead Ω ρ (.var name payload) → payload = recoveryMarker

private def recoveryPresent (Ω : Env) : Prop :=
  ∃ p ∈ Ω.bindings, recoveryMarker ∈ Call.varPayloads p.2

private theorem recovery_written {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    (hm : recoveryMarker ∈ Call.varPayloads new) : recoveryPresent Ω' := by
  have hr : EnvRead Ω' π new := by
    have h := hw.read_append (π' := []) |>.mpr (Read.base rfl rfl)
    simpa only [List.append_nil] using h
  exact hr.varPayloads_mem hm

private theorem recovery_write {Ω Ω' : Env} {π : Path} {old new : Value}
    (hp : recoveryPure Ω) (hm : recoveryPresent Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hn : PathElem.var ∉ π.projs)
    (he : Call.varPayloads new = Call.varPayloads old) :
    recoveryPure Ω' ∧ recoveryPresent Ω' := by
  constructor
  · apply hw.var_payload_property hp hn
    intro payload hmem
    rw [he] at hmem
    exact hr.var_payload_property hp payload hmem
  · rcases hw.varPayloads_preserved_or_removed hr hn hm with hkeep | hremove
    · exact hkeep
    · exact recovery_written hw (he ▸ hremove)

private theorem recovery_move {Ω Ω₁ Ω' : Env} {π₁ π₂ : Path} {old₁ old₂ new₁ new₂ : Value}
    (hp : recoveryPure Ω) (hm : recoveryPresent Ω)
    (hr₁ : EnvRead Ω π₁ old₁) (hr₂ : EnvRead Ω π₂ old₂)
    (hw₁ : EnvWrite Ω π₁ new₁ Ω₁) (hw₂ : EnvWrite Ω₁ π₂ new₂ Ω')
    (hd : π₁.Disjoint π₂)
    (hn₁ : PathElem.var ∉ π₁.projs) (hn₂ : PathElem.var ∉ π₂.projs)
    (ho₂ : Call.varPayloads old₂ = []) (he₁ : Call.varPayloads new₁ = [])
    (he₂ : Call.varPayloads new₂ = Call.varPayloads old₁) :
    recoveryPure Ω' ∧ recoveryPresent Ω' := by
  have hp₁ : recoveryPure Ω₁ := by
    apply hw₁.var_payload_property hp hn₁
    intro payload hmem
    rw [he₁] at hmem
    cases hmem
  constructor
  · apply hw₂.var_payload_property hp₁ hn₂
    intro payload hmem
    rw [he₂] at hmem
    exact hr₁.var_payload_property hp payload hmem
  · rcases hw₁.varPayloads_preserved_or_removed hr₁ hn₁ hm with hkeep | hremove
    · have hr₂' := hw₁.read_disjoint hd |>.mpr hr₂
      rcases hw₂.varPayloads_preserved_or_removed hr₂' hn₂ hkeep with hkeep' | hremove'
      · exact hkeep'
      · rw [ho₂] at hremove'
        cases hremove'
    · exact recovery_written hw₂ (he₂ ▸ hremove)

private theorem recovery_inner_payloads {Ω : Env} {π : Path} {v out old new : Value}
    {P : PathElems} (hp : recoveryPure Ω) (hr : EnvRead Ω π v)
    (hi : Read v P old) (hw : Write v P new out) (hne : old ≠ recoveryMarker)
    (he : Call.varPayloads new = Call.varPayloads old) :
    Call.varPayloads out = Call.varPayloads v := by
  have hn := recovery_no_var hp (hr.append hi) hne
  exact hw.varPayloads_eq_of_no_var hi
    (fun hm => hn (List.mem_append_right _ hm)) he

private theorem recovery_directEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hp : recoveryPure Ω) (hm : recoveryPresent Ω)
    (h : DirectReorgEnd D Δ Γ S Ω Ω') :
    recoveryPure Ω' ∧ recoveryPresent Ω' := by
  have step : ∀ {π old new}, EnvRead Ω π old → EnvWrite Ω π new Ω' →
      old ≠ recoveryMarker → Call.varPayloads new = Call.varPayloads old →
      recoveryPure Ω' ∧ recoveryPresent Ω' := by
    intro π old new hr hw hn he
    exact recovery_write hp hm hr hw (recovery_no_var hp hr hn) he
  cases h with
  | @deadMutBorrow π α p c inner hr hw =>
      apply step hr hw (by intro he; cases he)
      cases inner with
      | none | some v => simp only [Call.varPayloads]
  | @deadShrBorrow π α τ inner hr hw =>
      apply step hr hw (by intro he; cases he)
      cases inner with
      | none | some v => simp only [Call.varPayloads]
  | shrBorrowKeep hr hd hl hw | mutBorrowKeep hr hd hl hw =>
      exact step hr hw (by intro he; cases he) (by simp only [Call.varPayloads])
  | shrBorrowKill hr hd hw | shrLoan hr hd hw | fakeMutLoan hr hd hw
  | cyclicMutLoan hr hd hw =>
      exact step hr hw (by intro he; cases he) (by simp only [Call.varPayloads])
  | cyclicMutBorrowKeep hr hw =>
      exact step hr hw (by intro he; cases he) (by simp only [Call.varPayloads])
  | resLoanKeep hr hd hl hw | resBorrowKeep hr hd hl hw
  | cyclicResBorrowKeep hr hd hl hw =>
      exact step hr hw (by intro he; cases he) (by simp only [Call.varPayloads])
  | activatedResLoan hr heα heβ hw | activatedResBorrow hr heα heβ hw =>
      exact step hr hw (by intro he; cases he) (by simp only [Call.varPayloads])
  | virtualMutLoan hr hd hstatus hs hos hseq hw =>
      apply step hr hw (by intro he; cases he)
      simpa only [Call.varPayloads] using Call.sequence_varPayloads hseq
  | mutBorrowKill hb hl hd hdead hstatus hwb hs hos hseq hwl =>
      apply recovery_move hp hm hb hl hwb hwl hd
        (recovery_no_var hp hb (by intro he; cases he))
        (recovery_no_var hp hl (by intro he; cases he))
        (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
      simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
      exact Call.sequence_varPayloads hseq
  | cyclicMutBorrow hb hl hd hwb hs hos hseq hwl =>
      apply recovery_move hp hm hb hl hwb hwl hd
        (recovery_no_var hp hb (by intro he; cases he))
        (recovery_no_var hp hl (by intro he; cases he))
        (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
      simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
      exact Call.sequence_varPayloads hseq
  | @mutBorrowCyclic π Q vis ℓ α₀ α_l α α'_l p f ts current current' hb hl hd hstatus hw hwb =>
      have hi : Read current Q (.mutLoan vis ℓ α₀ α_l f ts) := by
        obtain ⟨root, hroot, hinner⟩ := hl.split
        have he := hb.det hroot
        subst root
        exact hinner.after_child rfl
      have he := recovery_inner_payloads hp
        (hb.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
        hi hw (by intro he; cases he) (by simp only [Call.varPayloads])
      apply step hb hwb (by intro he; cases he)
      simpa only [Call.varPayloads] using he
  | resBorrowActivate hl hb hdead hd hseq he_base he₀ hβ hvis he₁ he_future he₂ hwl hwb =>
      subst_vars
      apply recovery_move hp hm hl hb hwl hwb hd
        (recovery_no_var hp hl (by intro he; cases he))
        (recovery_no_var hp hb (by intro he; cases he)) (by simp only [Call.varPayloads])
      · simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
      · simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
        exact Call.sequence_varPayloads hseq
  | resBorrowCyclic hl hb hd he_base he₀ hw hβ hvis he₁ he_future he₂ hwl =>
      subst_vars
      have he := recovery_inner_payloads hp
        (hl.append (.resLoan rfl rfl (.base rfl rfl))) hb hw
        (by intro he; cases he)
        (by simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self])
      apply step hl hwl (by intro he; cases he)
      simpa only [apply_ite Call.varPayloads, Call.varPayloads, ite_self] using he
  | cyclicResBorrowMutReturn hl hb hd hw hseq hr hos hseqf heβ hev hwl =>
      subst_vars
      have he := recovery_inner_payloads hp
        (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hb hw
        (by intro he; cases he) (by simp only [Call.varPayloads])
      apply step hl hwl (by intro he; cases he)
      simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
      exact (Call.sequence_varPayloads hseqf).trans ((Call.sequence_varPayloads hseq).trans he)
  | cyclicResBorrow hl hb hd hseq hwl hwb =>
      apply recovery_move hp hm hl hb hwl hwb hd
        (recovery_no_var hp hl (by intro he; cases he))
        (recovery_no_var hp hb (by intro he; cases he))
        (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
      simpa only [Call.varPayloads] using Call.sequence_varPayloads hseq

private theorem recovery_reorgEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hp : recoveryPure Ω) (hm : recoveryPresent Ω)
    (h : ReorgEnd D Δ Γ S Ω Ω') :
    recoveryPure Ω' ∧ recoveryPresent Ω' := by
  induction h with
  | refl => exact ⟨hp, hm⟩
  | tail hpre hstep ih => exact recovery_directEnd ih.1 ih.2 hstep

private theorem recoveryMarker_end {D : BC.DeclCtx} {Γ : BC.LftCtx} {v : Value}
    (h : Value.EndLifetimes D Γ recoveryMarker v) : v = recoveryMarker := by
  cases h with
  | symbolic hs ht => cases hs; exact ht
  | lit hs | var hs | mutLoan hs | cyclicMutLoan hs | fakeMutLoan hs | shrLoan hs
  | shrBorrow hs | deadShrBorrowNone hs | deadShrBorrowSome hs | resBorrow hs
  | activatedResBorrow hs | cyclicResBorrow hs | resLoan hs | activatedResLoan hs
  | cyclicResLoan hs | box hs | botNone hs | botSome hs | tuple hs | mutBorrow hs
  | deadMutBorrowNone hs | deadMutBorrowSome hs | cyclicMutBorrow hs | virtualMutLoan hs
  | adt hs | cons hs | ifThenElse hs => cases hs

private theorem recovery_flatMap_eq {vs vs' : List Value}
    (hl : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Call.varPayloads vs'[i] = Call.varPayloads vs[i]) :
    vs'.flatMap Call.varPayloads = vs.flatMap Call.varPayloads := by
  have hm : vs'.map Call.varPayloads = vs.map Call.varPayloads := by
    apply List.ext_getElem
    · simpa using hl.symm
    · intro i hi hi'
      simp only [List.getElem_map]
      exact h i (by simpa using hi')
  exact congrArg List.flatten hm

private theorem recovery_valueEnd {D : BC.DeclCtx} {Γ : BC.LftCtx} {v v' : Value}
    (h : Value.EndLifetimes D Γ v v')
    (hp : ∀ payload ∈ Call.varPayloads v, payload = recoveryMarker) :
    Call.varPayloads v' = Call.varPayloads v := by
  induction h with
  | var hs ht hi ih =>
      subst_vars
      have he := hp _ (by simp only [Call.varPayloads]; exact List.mem_cons_self ..)
      subst he
      rw [recoveryMarker_end hi]
  | lit hs ht | symbolic hs ht =>
      subst_vars
      rfl
  | mutLoan hs ht | cyclicMutLoan hs ht | shrBorrow hs ht | deadShrBorrowNone hs ht
  | resBorrow hs ht | cyclicResBorrow hs ht | botNone hs ht | deadMutBorrowNone hs ht =>
      subst_vars
      simp only [Call.varPayloads]
  | fakeMutLoan hs ht hi ih | shrLoan hs ht hi ih | box hs ht hi ih
  | botSome hs ht hi hc ih | deadShrBorrowSome hs ht hc hi ih
  | mutBorrow hs ht hc hi ih | deadMutBorrowSome hs ht hc hc' hi ih
  | cyclicMutBorrow hs ht hc hc' hi ih | virtualMutLoan hs ht hi hc hlen hcs ih
  | activatedResBorrow hs ht hc hc' hi ih | activatedResLoan hs ht hc hc' hc'' hi ih
  | cyclicResLoan hs ht hc hlen hcs hi ih | resLoan hs ht hc hi hc' hlen hcs ih
  | ifThenElse hs ht hi hc ih =>
      subst_vars
      simp only [Call.varPayloads] at hp ⊢
      exact ih hp
  | @tuple source target vs vs' hs ht hlen hi ih =>
      subst_vars
      simp only [Call.varPayloads] at hp ⊢
      apply recovery_flatMap_eq hlen
      intro i hi
      apply ih i hi
      intro payload hm
      exact hp payload (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hm⟩)
  | @adt source target T n αs τs ρs vs vs' hs ht hlenτ hτ hlen hi ih
  | @cons source target T n τs ρs vs vs' hs ht hlenτ hτ hlen hi ih =>
      subst_vars
      simp only [Call.varPayloads] at hp ⊢
      apply recovery_flatMap_eq hlen
      intro i hi
      apply ih i hi
      intro payload hm
      exact hp payload (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hm⟩)

private theorem recovery_pure_bindings {Ω : Env} (hp : recoveryPure Ω)
    {p : Binder × Value} (hb : p ∈ Ω.bindings) :
    ∀ payload ∈ Call.varPayloads p.2, payload = recoveryMarker := by
  intro payload hm
  obtain ⟨name, Q, hr⟩ := Call.mem_payloads_read p.2 hm
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hb
  exact hp (EnvRead.base (π := ⟨i, Q⟩)
    (by simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]) hr)

private theorem recovery_transport {Ω Ω' : Env}
    (hp : recoveryPure Ω) (hm : recoveryPresent Ω)
    (he : Ω'.bindings.flatMap (fun p => Call.varPayloads p.2) =
      Ω.bindings.flatMap (fun p => Call.varPayloads p.2)) :
    recoveryPure Ω' ∧ recoveryPresent Ω' := by
  constructor
  · intro π name payload hr
    obtain ⟨p, hb, hmem⟩ := hr.varPayloads_mem
      (by simp only [Call.varPayloads]; exact List.mem_cons_self ..)
    have hmem' : payload ∈ Ω'.bindings.flatMap (fun p => Call.varPayloads p.2) :=
      List.mem_flatMap.mpr ⟨p, hb, hmem⟩
    rw [he] at hmem'
    obtain ⟨p, hb, hmem⟩ := List.mem_flatMap.mp hmem'
    exact recovery_pure_bindings hp hb payload hmem
  · change ∃ p ∈ Ω'.bindings, recoveryMarker ∈ Call.varPayloads p.2
    apply List.mem_flatMap.mp
    rw [he]
    exact List.mem_flatMap.mpr hm

private theorem recovery_envEnd {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hp : recoveryPure Ω) (hm : recoveryPresent Ω)
    (h : Env.EndLifetimes D Γ Ω Ω') :
    recoveryPure Ω' ∧ recoveryPresent Ω' := by
  apply recovery_transport hp hm
  have hp' := fun p hb => recovery_pure_bindings hp hb (p := p)
  obtain ⟨hframes, hb⟩ := h
  generalize Ω.bindings = bs at hp' hb ⊢
  generalize Ω'.bindings = bs' at hb ⊢
  revert hp'
  induction hb with
  | nil => intro hp'; rfl
  | @cons p p' ps ps' hi hs ih =>
      intro hp'
      simp only [List.flatMap_cons]
      rw [recovery_valueEnd hi.2 (hp' p (List.mem_cons_self ..))]
      rw [ih (fun p hp => hp' p (List.mem_cons_of_mem _ hp))]

private theorem recovery_present_iff {Ω : Env} :
    recoveryPresent Ω ↔ ∃ π name, EnvRead Ω π (.var name recoveryMarker) := by
  constructor
  · rintro ⟨p, hp, hm⟩
    obtain ⟨name, Q, hr⟩ := Call.mem_payloads_read p.2 hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨i, Q⟩, name, .base
      (by simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]) hr⟩
  · rintro ⟨π, name, hr⟩
    exact hr.varPayloads_mem (by simp only [Call.varPayloads]; exact List.mem_cons_self ..)

private theorem recovery_subst_var {σ : Lifetime → Lifetime} {v : Value}
    {name : String} {payload : Value} (he : v.substLifetimes σ = .var name payload) :
    ∃ w, v = .var name w ∧ w.substLifetimes σ = payload := by
  cases v with
  | var n w =>
      simp only [Value.substLifetimes, Value.var.injEq] at he
      exact ⟨w, by rw [he.1], he.2⟩
  | deadMutBorrow α p c inner | deadShrBorrow α p inner | bot inner p =>
      cases inner with
      | none | some w => simp only [Value.substLifetimes, reduceCtorEq] at he
  | lit | symbolic | ifThenElse | resLoan | resBorrow | activatedResLoan
  | activatedResBorrow | cyclicResLoan | cyclicResBorrow | tuple | mutLoan | mutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | box | adt => simp only [Value.substLifetimes, reduceCtorEq] at he

private theorem recovery_subst (σ : Lifetime → Lifetime) {Ω : Env}
    (hp : recoveryPure Ω) (hm : recoveryPresent Ω) :
    recoveryPure (Ω.substLifetimes σ) ∧ recoveryPresent (Ω.substLifetimes σ) := by
  constructor
  · intro π name payload hr
    obtain ⟨v, hv, he⟩ := EnvRead.substLifetimes_inv σ hr
    obtain ⟨w, rfl, hpayload⟩ := recovery_subst_var he
    rw [hp hv] at hpayload
    simpa only [recoveryMarker, Value.substLifetimes] using hpayload.symm
  · obtain ⟨π, name, hr⟩ := recovery_present_iff.mp hm
    apply recovery_present_iff.mpr
    exact ⟨π, name, by simpa only [Value.substLifetimes, recoveryMarker] using
      EnvRead.substLifetimes σ hr⟩

private theorem recovery_envPayloads (es : List EnvElem) :
    environmentPayloads es = (Env.mk es).bindings.flatMap (fun p => Call.varPayloads p.2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame =>
          simpa only [environmentPayloads, Env.bindings, List.flatMap_cons,
            List.nil_append, List.filterMap_cons_none] using ih
      | binding b v =>
          simp only [environmentPayloads, Env.bindings, List.flatMap_cons]
          exact congrArg (Call.varPayloads v ++ ·) ih

private theorem recovery_subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hp : recoveryPure Ω) (hm : recoveryPresent Ω)
    (h : EnvSubtype D Δ Γ S Ω Ω') :
    recoveryPure Ω' ∧ recoveryPresent Ω' := by
  apply recovery_transport hp hm
  have he := environmentPayloads_subtype h
  simpa only [recovery_envPayloads] using he

private theorem recovery_no_var_append {π : Path} {e : PathElem}
    (hπ : PathElem.var ∉ π.projs) (he : e ≠ .var) : PathElem.var ∉ (π ++ [e]).projs := by
  change PathElem.var ∉ π.projs ++ [e]
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨hπ, Ne.symm he⟩

private theorem recovery_placeEval {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : BC.Projs} {k : Capa}
    (hp : recoveryPure Ω) (h : PlaceEval Γ Ω π v P k v' π')
    (hr : EnvRead Ω π v) (hn : PathElem.var ∉ π.projs) :
    PathElem.var ∉ π'.projs := by
  induction h with
  | base hP he => exact hn
  | derefBox hv hP hi ih =>
      subst_vars
      exact ih (hr.append (.derefBox rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | derefMutBorrow hv hP hk hi ih | derefMutBorrowDerefCapa hv hP hk hl hi ih =>
      subst_vars
      exact ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | derefShrBorrow hv hl hP hk hi ih =>
      subst_vars
      have hnl := recovery_no_var hp hl (by intro he; cases he)
      exact ih (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hnl (by decide))
  | enterDeadMutBorrow hv hk hi ih =>
      subst_vars
      exact ih (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | enterDeadShrBorrow hv hk hi ih =>
      subst_vars
      exact ih (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | enterSharedLoan hv hk hi ih =>
      subst_vars
      exact ih (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | enterVirtualMutLoan hv hk hi ih =>
      subst_vars
      exact ih (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | enterFakeMutLoan hv hi ih =>
      subst_vars
      exact ih (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | cyclicMutLoan hv hb hi ih =>
      subst_vars
      have hnb := recovery_no_var hp hb (by intro he; cases he)
      exact ih (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hnb (by decide))
  | enterVirtualBottom hv hi ih =>
      subst_vars
      exact ih (hr.append (.bot rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | enterActivatedResBorrow hv hi ih =>
      subst_vars
      exact ih (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | cyclicResBorrow hv hP hk hl hi ih =>
      subst_vars
      have hnl := recovery_no_var hp hl (by intro he; cases he)
      exact ih (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hnl (by decide))
  | enterReservedLoan hv hk hi ih =>
      subst_vars
      exact ih (hr.append (.resLoan rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | enterActivatedResLoan hv hi ih =>
      subst_vars
      exact ih (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by decide))
  | fieldTuple hv hg hP hi ih =>
      subst_vars
      exact ih (hr.append (.fieldTuple rfl hg rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by simp))
  | fieldAdt hv hg hP hi ih =>
      subst_vars
      exact ih (hr.append (.fieldAdt rfl hg rfl (.base rfl rfl)))
        (recovery_no_var_append hn (by simp))

private theorem recovery_place {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {π : Path} {v : Value} {k : Capa}
    (hp : recoveryPure Ω) (h : Place Γ Ω p k v π) :
    PathElem.var ∉ π.projs := by
  cases h with
  | base hf hl hi =>
      exact recovery_placeEval hp hi (.base hl (.base rfl rfl)) (by simp)

private theorem recovery_direct {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env} (hp : recoveryPure Ω) (hm : recoveryPresent Ω)
    (h : DirectReorg D Δ Γ S Ω Γ' S' Ω') :
    recoveryPure Ω' ∧ recoveryPresent Ω' := by
  cases h with
  | equiv hle hge he | freshLifetime hf hΓ he | addConstraint ha hb hΓ he =>
      subst Ω'
      exact ⟨hp, hm⟩
  | collapseLifetimes hmap heq hf hfixed hΓ he =>
      subst Ω'
      exact recovery_subst _ hp hm
  | substLifetimes hinj hfixed hΓ he =>
      subst Ω'
      exact recovery_subst _ hp hm
  | subtype hΓ hs hl => exact recovery_subtype hp hm hs
  | endLifetimes hctx he hΓ hr hn hc hend =>
      obtain ⟨hp', hm'⟩ := recovery_reorgEnd hp hm hr
      exact recovery_envEnd hp' hm' hend
  | freshSymbolic hf hplace hw hΓ =>
      have hr := match hplace with
        | .base hf hl hi => placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
      exact recovery_write hp hm hr hw (recovery_place hp hplace)
        (by simp only [Call.varPayloads])
  | addIfThenElseTrue hguard hplace hc hl hwf hw hΓ
  | addIfThenElseFalse hguard hplace hc hl hwf hw hΓ =>
      have hr := match hplace with
        | .base hf hl hi => placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
      exact recovery_write hp hm hr hw (recovery_place hp hplace)
        (by simp only [Call.varPayloads])

private theorem recovery_reorg {D : BC.DeclCtx} {Δ : TyVarCtx}
    {a b : BC.LftCtx × Env}
    (h : Relation.ReflTransGen
      (fun s t : BC.LftCtx × Env => DirectReorg D Δ s.1 S s.2 t.1 S' t.2) a b)
    (hp : recoveryPure a.2) (hm : recoveryPresent a.2) :
    recoveryPure b.2 ∧ recoveryPresent b.2 := by
  induction h with
  | refl => exact ⟨hp, hm⟩
  | tail hpre hstep ih => exact recovery_direct ih.1 ih.2 hstep

private theorem recovery_opaque_pure : recoveryPure opaqueEnv := by
  intro π name payload hr
  rcases opaque_read hr with he | he | he
  · cases he
  · exact (Value.var.inj he).2
  · cases he

private theorem recovery_opaque_present : recoveryPresent opaqueEnv := by
  apply recovery_present_iff.mpr
  exact ⟨⟨1, []⟩, "X", .base rfl (.base rfl rfl)⟩

private theorem recovery_opaque_reorg {Γ' : BC.LftCtx} {Ω' : Env}
    (h : Reorg BC.DeclCtx.empty opaqueΔ BC.LftCtx.empty opaqueEnv Γ' Ω') :
    ∃ π, EnvRead Ω' π recoveryMarker := by
  have hm := (recovery_reorg h recovery_opaque_pure recovery_opaque_present).2
  obtain ⟨π, name, hr⟩ := recovery_present_iff.mp hm
  exact ⟨π ++ [PathElem.var], hr.append (.var rfl rfl (.base rfl rfl))⟩

private theorem recovery_root_symbolic {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω : Env} {i : Nat} {v : Value}
    (hw : v.WellFormed D Δ BC.LftCtx.empty S ∅ false)
    (hl : v.AllValidLifetimes BC.LftCtx.empty)
    (hc : Ω.ClosedCycles) (hr : EnvRead Ω ⟨i, []⟩ v)
    (he : v.toBC = .symbolic ⟨0⟩ (.val (.bool false))) :
    v = .symbolic ⟨0⟩ ⟨true, .bool false⟩ := by
  cases v with
  | symbolic s lv =>
      obtain ⟨transparent, lit⟩ := lv
      cases transparent with
      | true =>
          simp only [Value.toBC, Literal.toBC, BC.Value.symbolic.injEq,
            BC.Literal.Ty.val.injEq] at he
          rcases he with ⟨rfl, rfl⟩
          rfl
      | false =>
          cases lit with
          | bool b | u32 n | i32 n =>
              simp only [Value.toBC, Literal.toBC, BC.Literal.Val.ty, BC.Value.symbolic.injEq,
                reduceCtorEq, and_false] at he
  | mutLoan | resLoan | cyclicResLoan =>
      simp [Value.AllValidLifetimes, BC.LftLive, BC.LftCtx.empty] at hl
  | cyclicMutLoan vis ℓ α f ts =>
      obtain ⟨π_b, β, p, c, current, hb, hpre⟩ := hc.1 hr
      have hlen := hpre.2.length_le
      change (π_b.projs ++ [PathElem.cycle]).length ≤ 0 at hlen
      simp at hlen
  | shrLoan vis ℓ α inner =>
      cases vis with
      | true => simp only [Value.toBC, reduceCtorEq] at he
      | false => simp [Value.WellFormed] at hw
  | resBorrow res ℓ α₀ α p ts β₀ β f =>
      cases res with
      | false | true => simp only [Value.toBC, reduceCtorEq] at he
  | adt T n cons αs τs vs =>
      cases cons with
      | true => simp only [Value.toBC, reduceCtorEq] at he
      | false =>
          cases αs with
          | none | some αs => simp only [Value.toBC, reduceCtorEq] at he
  | ifThenElse s b inner τ =>
      cases b with
      | false | true => simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at he
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrBorrow | deadShrBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | box | bot => simp only [Value.toBC, reduceCtorEq] at he

private theorem recovery_endpoint_symbol {Δ : TyVarCtx} {Ω : Env}
    (hi : Env.SimInvariant BC.DeclCtx.empty Δ BC.LftCtx.empty [] Ω)
    (he : Ω.toBC =
      ⟨[("x", .symbolic ⟨0⟩ (.val (.bool false))), ("opaque", .var "X")]⟩) :
    ∃ π, EnvRead Ω π (.symbolic ⟨0⟩ ⟨true, .bool false⟩) := by
  have hm : ("x", BC.Value.symbolic ⟨0⟩ (.val (.bool false))) ∈ Ω.toBC.bindings := by
    rw [he]
    exact List.mem_cons_self ..
  obtain ⟨⟨b, v⟩, hb, hv⟩ := List.mem_filterMap.mp hm
  cases b with
  | anon => cases hv
  | named name =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, hv⟩ := hv
      have hb' := Ω.curFrame_bindings_prefix.subset hb
      obtain ⟨i, hi', he'⟩ := List.mem_iff_getElem.mp hb'
      have hr : EnvRead Ω ⟨i, []⟩ v :=
        .base (by simp only [Env.lookup, List.getElem?_eq_getElem hi', he', Option.map_some])
          (.base rfl rfl)
      have hv' := recovery_root_symbolic
        (hi.core.wellFormedAndLive.bindingsWf _ hb')
        (hi.core.wellFormedAndLive.allLive _ hb') hi.closedCycles hr hv
      exact ⟨⟨i, []⟩, hv' ▸ hr⟩

private theorem recovery_opaque_impossible {Ω' : Env}
    (hr : Reorg BC.DeclCtx.empty opaqueΔ BC.LftCtx.empty opaqueEnv BC.LftCtx.empty Ω')
    (hi : Env.SimInvariant BC.DeclCtx.empty opaqueΔ BC.LftCtx.empty [] Ω')
    (he : Ω'.toBC =
      ⟨[("x", .symbolic ⟨0⟩ (.val (.bool false))), ("opaque", .var "X")]⟩) : False := by
  obtain ⟨π_t, ht⟩ := recovery_opaque_reorg hr
  obtain ⟨π_f, hf⟩ := recovery_endpoint_symbol hi he
  have h := hi.core.wellFormedAndLive.symbolicAgreement ht hf
  cases h

/-- Visible freshness does not suffice for exact-identity FreshSymbolic
simulation: every finite reorganization retains the opaque conflicting
occurrence, and every full-invariant exact-image endpoint would conflict
with it. Intermediate lifetime contexts and environments are unrestricted. -/
theorem opaque_payload_refutes_exact_identity_freshSymbolic :
    ∃ (Δ : TyVarCtx) (Ω : Env) (target : BC.Env),
      BC.DeclCtx.empty.WellFormed ∧
      Env.SimInvariant BC.DeclCtx.empty Δ BC.LftCtx.empty [] Ω ∧
      (⟨0⟩ : SymbolId) ∉ Ω.toBC.symbols ∧
      BC.EnvAccess BC.LftCtx.empty Ω.toBC ⟨"x", []⟩ .mut (.lit (.val (.bool false))) ⟨0, []⟩ ∧
      BC.EnvWrite Ω.toBC ⟨0, []⟩ (.symbolic ⟨0⟩ (.val (.bool false))) target ∧
      BC.DirectReorg BC.DeclCtx.empty Δ.toBC BC.LftCtx.empty Ω.toBC BC.LftCtx.empty target ∧
      (∀ Γ' Ω', Reorg BC.DeclCtx.empty Δ BC.LftCtx.empty Ω Γ' Ω' →
        ∃ π, EnvRead Ω' π (.symbolic ⟨0⟩ ⟨true, .bool true⟩)) ∧
      ¬ ∃ Ω', Reorg BC.DeclCtx.empty Δ BC.LftCtx.empty Ω BC.LftCtx.empty Ω' ∧
        Env.SimInvariant BC.DeclCtx.empty Δ BC.LftCtx.empty [] Ω' ∧
        Ω'.toBC = target := by
  let target : BC.Env :=
    ⟨[("x", .symbolic ⟨0⟩ (.val (.bool false))), ("opaque", .var "X")]⟩
  have hview : opaqueEnv.toBC =
      ⟨[("x", .lit (.val (.bool false))), ("opaque", .var "X")]⟩ := by
    simp [opaqueEnv, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
      Value.toBC, Literal.toBC]
  have hf : (⟨0⟩ : SymbolId) ∉ opaqueEnv.toBC.symbols := by
    rw [hview]
    simp [BC.Env.symbols, BC.Value.symbols]
  have ha : BC.EnvAccess BC.LftCtx.empty opaqueEnv.toBC ⟨"x", []⟩
      .mut (.lit (.val (.bool false))) ⟨0, []⟩ := by
    rw [hview]
    exact .base (by simp [BC.Env.findVarPos, List.findIdx?_cons]) rfl (.base rfl rfl rfl) rfl
  have hw : BC.EnvWrite opaqueEnv.toBC ⟨0, []⟩
      (.symbolic ⟨0⟩ (.val (.bool false))) target := by
    rw [hview]
    exact .base rfl (.base rfl rfl) rfl
  refine ⟨opaqueΔ, opaqueEnv, target, opaque_invariant.core.wellFormedAndLive.declsWf,
    opaque_invariant, hf, ha, hw, .freshSymbolic hf ha hw rfl, ?_, ?_⟩
  · intro Γ' Ω' hr
    exact recovery_opaque_reorg hr
  · rintro ⟨Ω', hr, hi, he⟩
    exact recovery_opaque_impossible hr hi he

end BorrowCheck.LLBCA

end
