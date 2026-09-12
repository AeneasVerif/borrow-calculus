module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return
public import BorrowCheck.LLBCA.Proofs.Sim.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Acyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FrameNormalize

@[expose] public section

namespace BorrowCheck.LLBCA.Call.FrameLayout

/- Binder-free framing retains the caller's nonlive bottom layout. It does not
   constrain that exempt layout as a separate binder annotation. -/

def declarations : BC.DeclCtx :=
  ⟨fun _ => none, fun _ => some (Return.declaration true)⟩

def tail : Env :=
  ⟨[.binding (.named "tmp")
    (.bot none (.shrBorrow (some ⟨"layout"⟩) (.lit .bool)))]⟩

def source : Env := Return.caller false tail

theorem declarations_wf : declarations.WellFormed := by
  constructor
  · intro T T_d h
    cases h
  · intro f f_d h
    have heq : Return.declaration true = f_d := Option.some.inj h
    subst f_d
    exact Return.declaration_wf declarations true

theorem declarations_borrowChecks :
    ∀ f f_d, declarations.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed declarations, f_d.BorrowChecks declarations hwf := by
  intro f f_d h hwf
  have heq : Return.declaration true = f_d := Option.some.inj h
  subst f_d
  exact Return.borrowChecks true hwf

private theorem source_read {π : Path} {v : Value}
    (h : EnvRead source π v) :
    v = .lit (.bool false) ∨
      v = .bot none (.shrBorrow (some ⟨"layout"⟩) (.lit .bool)) := by
  cases h with
  | @base root hlook hread =>
      have hroot : root = .lit (.bool false) ∨
          root = .bot none (.shrBorrow (some ⟨"layout"⟩) (.lit .bool)) := by
        cases hpos : π.pos with
        | zero => exact Or.inl (by simpa [Env.lookup, Env.bindings, source,
            Return.caller, tail, hpos] using hlook.symm)
        | succ i =>
            cases i with
            | zero => exact Or.inr (by simpa [Env.lookup, Env.bindings, source,
                Return.caller, tail, hpos] using hlook.symm)
            | succ i => simp [Env.lookup, Env.bindings, source, Return.caller,
                tail, hpos] at hlook
      rcases hroot with rfl | rfl
      · cases hread with
        | base hP hv => exact Or.inl hv
        | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
        | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | fieldTuple
        | fieldAdt | bot => simp_all only [reduceCtorEq]
      · cases hread with
        | base hP hv => exact Or.inr hv
        | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
        | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | fieldTuple
        | fieldAdt => simp_all only [reduceCtorEq]
        | bot heq hp hr => cases heq

theorem source_invariant :
    Env.SimInvariant declarations TyVarCtx.empty BC.LftCtx.empty [] source := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := declarations_wf
        tyVarsWf := TyVarCtx.WellFormed.empty _ _
        bindingsWf := ?_
        mlToMb := ?_
        mbToMl := ?_
        cmlToCmb := ?_
        cmbToCml := ?_
        loanUnique := ?_
        borrowUnique := ?_
        sbToSl := ?_
        allLive := ?_ }
    · intro p hp
      simp only [source, Return.caller, tail, Env.bindings, List.filterMap_cons,
        List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · trivial
      · simp [Value.WellFormed]
    · intro π vis ℓ α₀ α τ_f τs hr
      have h := source_read hr
      simp at h
    · intro π ℓ α₀ α τ_p v hr
      have h := source_read hr
      simp at h
    · intro π vis ℓ α τ_f τs hr
      have h := source_read hr
      simp at h
    · intro π ℓ α τ_p τ_c v hr
      have h := source_read hr
      simp at h
    · intro π π' ℓ v v' hr hr' hid hid'
      rcases source_read hr with rfl | rfl
      · cases hid
      · cases hid
    · intro π π' ℓ v v' hr hr' hid hid'
      rcases source_read hr with rfl | rfl
      · cases hid
      · cases hid
    · intro π ℓ P α₀ τ₀ α τ hr
      have h := source_read hr
      simp at h
    · intro p hp
      simp only [source, Return.caller, tail, Env.bindings, List.filterMap_cons,
        List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · trivial
      · trivial
  · intro b v hb ha
    simp only [source, Return.caller, tail, Env.bindings, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h
    · cases h
      cases ha
    · cases h
      cases ha
  · simp [source, Return.caller, tail, Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    have h := source_read hr
    simp at h

theorem source_acyclic : source.BorrowDepAcyclic := by
  have hdep : ∀ {ℓ ℓ' n}, BorrowDep source ℓ ℓ' n → False := by
    intro ℓ ℓ' n h
    induction h with
    | single h =>
        cases h with
        | borrow hr hb hi ht hn =>
            rcases source_read hr with rfl | rfl
            · cases hb
            · cases hb
        | loan hr hb hi ht hn =>
            rcases source_read hr with rfl | rfl
            · cases hb
            · cases hb
    | trans hn h₁ h₂ ih₁ ih₂ => exact ih₁
  intro ℓ n h
  exact (hdep h).elim

theorem entry_invariant :
    Env.SimInvariant declarations TyVarCtx.empty BC.LftCtx.empty.freeze []
      (Return.entry false tail) := by
  apply literal_bottom_invariant declarations_wf (TyVarCtx.WellFormed.empty _ _)
  · simp [Return.entry, Return.caller, tail, Env.bindings]
  · simp [Return.entry, Return.caller, tail, Env.bindings, Value.WellFormed]
  · simp [Env.OuterFramesFrozen, Return.entry, Return.caller, tail,
      Env.outFrames, Env.bindings, Value.FrozenLifetimes, Value.AllValidLifetimes]

theorem entry_layout_retained :
    ((.named "tmp", .bot none (.shrBorrow (some ⟨"layout"⟩) (.lit .bool))) :
      Binder × Value) ∈ (Return.entry false tail).outFrames.bindings ∧
    ¬ BC.LftLive BC.LftCtx.empty.freeze ⟨"layout"⟩ := by
  simp [Return.entry, Return.caller, tail, Env.outFrames, Env.bindings,
    BC.LftLive, BC.LftCtx.freeze, BC.LftCtx.empty]

theorem bc_call :
    BC.EvalStmt declarations TyVarCtx.empty.toBC BC.LftCtx.empty source.toBC
      (.call ⟨"x", []⟩ "f" [] [] [])
      {.abort, .state .unit BC.LftCtx.empty (Return.result true false tail).toBC} :=
  Return.typechecking BC.LftCtx.empty true false tail rfl

theorem call_evaluation (n : Nat) :
    EvalStmt declarations TyVarCtx.empty BC.LftCtx.empty source (n + 1)
      (.call ⟨"x", []⟩ "f" [] [] [])
      (.state .unit BC.LftCtx.empty (Return.result true false tail)) :=
  Return.evaluation BC.LftCtx.empty true false tail n rfl

/-- The concrete frame-free callee entry satisfies the full invariant without
    erasing the caller's nonlive runtime bottom layout. -/
theorem entry_framing_regression (n : Nat) :
    declarations.WellFormed ∧
    (∀ f f_d, declarations.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed declarations, f_d.BorrowChecks declarations hwf) ∧
    Env.SimInvariant declarations TyVarCtx.empty BC.LftCtx.empty [] source ∧
    source.BorrowDepAcyclic ∧
    BC.EvalStmt declarations TyVarCtx.empty.toBC BC.LftCtx.empty source.toBC
      (.call ⟨"x", []⟩ "f" [] [] [])
      {.abort, .state .unit BC.LftCtx.empty (Return.result true false tail).toBC} ∧
    EvalStmt declarations TyVarCtx.empty BC.LftCtx.empty source (n + 1)
      (.call ⟨"x", []⟩ "f" [] [] [])
      (.state .unit BC.LftCtx.empty (Return.result true false tail)) ∧
    Env.SimInvariant declarations TyVarCtx.empty BC.LftCtx.empty.freeze []
      (Return.entry false tail) :=
  ⟨declarations_wf, declarations_borrowChecks, source_invariant, source_acyclic,
    bc_call, call_evaluation n, entry_invariant⟩

theorem result_invariant :
    Env.SimInvariant declarations TyVarCtx.empty BC.LftCtx.empty []
      (Return.result true false tail) := by
  apply literal_bottom_invariant declarations_wf (TyVarCtx.WellFormed.empty _ _)
  · simp [Return.result, Return.written, Return.caller, tail, Env.pushAnon, Env.bindings]
  · simp [Return.result, Return.written, Return.caller, tail, Env.pushAnon,
      Env.bindings, Value.WellFormed]
  · simp [Return.result, Return.written, Return.caller, tail, Env.pushAnon,
      Env.OuterFramesFrozen, Env.outFrames, Env.bindings]

theorem call_outcome :
    Outcome.Sim declarations TyVarCtx.empty
      {.abort, .state .unit BC.LftCtx.empty (Return.result true false tail).toBC}
      (.state .unit BC.LftCtx.empty (Return.result true false tail)) := by
  refine ⟨result_invariant, ?_, ?_⟩
  · apply literal_bottom_acyclic
    simp [Return.result, Return.written, Return.caller, tail, Env.pushAnon, Env.bindings]
  · simp

end BorrowCheck.LLBCA.Call.FrameLayout

end
