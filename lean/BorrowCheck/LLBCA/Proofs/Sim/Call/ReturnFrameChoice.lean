module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.FrameLayout

@[expose] public section

namespace BorrowCheck.LLBCA.Call.ReturnFrameChoice

/- The existing simulation theorem is existential. This example does not
refute it: both a frame-preserving execution and a different legal execution
exist. Subtype-Bot-Bot-Empty and Reorg-Subtype (doc/Proofs/llbca.typ) permit
changing an exempt caller bottom layout. Thus a bare body execution, even
with the full invariant and correct current BC image, does not determine the
original caller's BC image after pop. -/

def changedTail : Env :=
  ⟨[.binding (.named "tmp") (.bot none (.shrBorrow none (.lit .bool)))]⟩

theorem entry_reorg (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Reorg D Δ Γ.freeze (Return.entry false FrameLayout.tail)
      Γ.freeze (Return.entry false changedTail) := by
  apply Relation.ReflTransGen.single
  refine DirectReorg.subtype rfl ?_ ?_
  · refine ⟨rfl, .refl rfl, rfl, .refl rfl, rfl, ?_, True.intro⟩
    exact .botBotEmpty rfl rfl (.shrBorrow rfl rfl (.refl rfl))
  · simp [Env.AllValidLifetimes, Return.entry, Return.caller, changedTail,
      Env.bindings, Value.AllValidLifetimes]

theorem body_execution (n : Nat) (σ : BC.Subst) :
    EvalBlock FrameLayout.declarations TyVarCtx.empty BC.LftCtx.empty.freeze
      (Return.entry false FrameLayout.tail) n
      (BC.Block.subst σ (Return.declaration true).body)
      (.state .return BC.LftCtx.empty.freeze (Return.returned true false changedTail)) :=
  (Return.body_evaluation BC.LftCtx.empty true false changedTail n σ).reorg_prefix
    (entry_reorg _ _ _)

theorem body_invariant :
    Env.SimInvariant FrameLayout.declarations TyVarCtx.empty BC.LftCtx.empty.freeze []
      (Return.returned true false changedTail) := by
  apply literal_bottom_invariant FrameLayout.declarations_wf (TyVarCtx.WellFormed.empty _ _)
  · simp [Return.returned, Return.caller, changedTail, Env.pushAnon, Env.bindings]
  · simp [Return.returned, Return.caller, changedTail, Env.pushAnon,
      Env.bindings, Value.WellFormed]
  · simp [Env.OuterFramesFrozen, Return.returned, Return.caller, changedTail,
      Env.pushAnon, Env.outFrames, Env.bindings,
      Value.FrozenLifetimes, Value.AllValidLifetimes]

theorem body_acyclic : (Return.returned true false changedTail).BorrowDepAcyclic := by
  apply literal_bottom_acyclic
  simp [Return.returned, Return.caller, changedTail, Env.pushAnon, Env.bindings]

theorem body_image :
    (Return.returned true false changedTail).toBC =
      (Return.returned true false FrameLayout.tail).toBC := by
  rfl

theorem body_sim_transfer {Out : Set BC.Outcome}
    (h : Outcome.Sim FrameLayout.declarations TyVarCtx.empty Out
      (.state .return BC.LftCtx.empty.freeze (Return.returned true false FrameLayout.tail))) :
    Outcome.Sim FrameLayout.declarations TyVarCtx.empty Out
      (.state .return BC.LftCtx.empty.freeze (Return.returned true false changedTail)) := by
  refine ⟨body_invariant, body_acyclic, ?_⟩
  rw [body_image]
  exact h.2.2

theorem caller_image_ne :
    (Return.caller false changedTail).toBC ≠ FrameLayout.source.toBC := by
  simp [FrameLayout.source, Return.caller, changedTail, FrameLayout.tail,
    Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, Value.toBC]

theorem body_outer_image_ne :
    (Return.returned true false changedTail).outFrames.toBC ≠ FrameLayout.source.toBC := by
  exact caller_image_ne

theorem changed_execution (n : Nat) :
    EvalStmt FrameLayout.declarations TyVarCtx.empty BC.LftCtx.empty
      FrameLayout.source (n + 1) (.call ⟨"x", []⟩ "f" [] [] [])
      (.state .unit BC.LftCtx.empty (Return.result true false changedTail)) :=
  Return.evaluation_after_entry_reorg BC.LftCtx.empty true false
    FrameLayout.tail changedTail n rfl (entry_reorg _ _ _)

theorem result_invariant :
    Env.SimInvariant FrameLayout.declarations TyVarCtx.empty BC.LftCtx.empty []
      (Return.result true false changedTail) := by
  apply literal_bottom_invariant FrameLayout.declarations_wf (TyVarCtx.WellFormed.empty _ _)
  · simp [Return.result, Return.written, Return.caller, changedTail, Env.pushAnon, Env.bindings]
  · simp [Return.result, Return.written, Return.caller, changedTail, Env.pushAnon,
      Env.bindings, Value.WellFormed]
  · simp [Return.result, Return.written, Return.caller, changedTail, Env.pushAnon,
      Env.OuterFramesFrozen, Env.outFrames, Env.bindings]

theorem result_acyclic : (Return.result true false changedTail).BorrowDepAcyclic := by
  apply literal_bottom_acyclic
  simp [Return.result, Return.written, Return.caller, changedTail, Env.pushAnon, Env.bindings]

theorem result_image_ne :
    (Return.result true false changedTail).toBC ≠
      (Return.result true false FrameLayout.tail).toBC := by
  rw [Return.result_toBC, Return.result_toBC]
  exact caller_image_ne

theorem changed_not_sim :
    ¬ Outcome.Sim FrameLayout.declarations TyVarCtx.empty
      {.abort, .state .unit BC.LftCtx.empty (Return.result true false FrameLayout.tail).toBC}
      (.state .unit BC.LftCtx.empty (Return.result true false changedTail)) := by
  intro h
  apply result_image_ne
  simpa using h.2.2

/-- The valid current call has a simulating execution. Another fully valid
runtime execution does not simulate it; no universal/no-execution claim follows. -/
theorem checked_execution_choice (n : Nat) :
    FrameLayout.declarations.WellFormed ∧
    (∀ f f_d, FrameLayout.declarations.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed FrameLayout.declarations,
        f_d.BorrowChecks FrameLayout.declarations hwf) ∧
    Env.SimInvariant FrameLayout.declarations TyVarCtx.empty BC.LftCtx.empty []
      FrameLayout.source ∧
    FrameLayout.source.BorrowDepAcyclic ∧
    BC.EvalStmt FrameLayout.declarations TyVarCtx.empty.toBC BC.LftCtx.empty
      FrameLayout.source.toBC (.call ⟨"x", []⟩ "f" [] [] [])
      {.abort, .state .unit BC.LftCtx.empty (Return.result true false FrameLayout.tail).toBC} ∧
    EvalStmt FrameLayout.declarations TyVarCtx.empty BC.LftCtx.empty FrameLayout.source (n + 1)
      (.call ⟨"x", []⟩ "f" [] [] [])
      (.state .unit BC.LftCtx.empty (Return.result true false FrameLayout.tail)) ∧
    Outcome.Sim FrameLayout.declarations TyVarCtx.empty
      {.abort, .state .unit BC.LftCtx.empty (Return.result true false FrameLayout.tail).toBC}
      (.state .unit BC.LftCtx.empty (Return.result true false FrameLayout.tail)) ∧
    EvalStmt FrameLayout.declarations TyVarCtx.empty BC.LftCtx.empty FrameLayout.source (n + 1)
      (.call ⟨"x", []⟩ "f" [] [] [])
      (.state .unit BC.LftCtx.empty (Return.result true false changedTail)) ∧
    Env.SimInvariant FrameLayout.declarations TyVarCtx.empty BC.LftCtx.empty []
      (Return.result true false changedTail) ∧
    (Return.result true false changedTail).BorrowDepAcyclic ∧
    ¬ Outcome.Sim FrameLayout.declarations TyVarCtx.empty
      {.abort, .state .unit BC.LftCtx.empty (Return.result true false FrameLayout.tail).toBC}
      (.state .unit BC.LftCtx.empty (Return.result true false changedTail)) :=
  ⟨FrameLayout.declarations_wf, FrameLayout.declarations_borrowChecks,
    FrameLayout.source_invariant, FrameLayout.source_acyclic, FrameLayout.bc_call,
    FrameLayout.call_evaluation n, FrameLayout.call_outcome, changed_execution n,
    result_invariant, result_acyclic, changed_not_sim⟩

end BorrowCheck.LLBCA.Call.ReturnFrameChoice

end
