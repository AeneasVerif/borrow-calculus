/-
  Loop-entry validity and historical missing-guard regressions. Contexts are
  intrinsically valid; the chosen environment must still satisfy its explicit
  lifetime-validity premise. UnguardedLoop below omits only that environment
  premise and is not current BC statement evaluation.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Contracts
public import BorrowCheck.LLBCA.Proofs.Sim.Access
public import BorrowCheck.LLBCA.Proofs.Sim.RetargetAcyclic
public import BorrowCheck.LLBCA.Proofs.Sim.FrozenForget
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A well-formed larger context cannot revive a source-dead lifetime:
    context inclusion preserves its constraint to the empty lifetime. -/
theorem LftCtxWellFormed.live_eq_of_le {Γ Γ' : BC.LftCtx}
    (hle : Γ.Le Γ') :
    Γ'.live = Γ.live := by
  apply Finset.Subset.antisymm
  · intro α hα
    by_contra hdead
    exact BC.LftLe.not_le_none hα (hle.2.2 _ _ (.deadLe (.mem hdead)))
  · exact hle.1

/-- The guarded BC entry has an actual checked LLBCα subtype realization at
    the source context, with the exact image and counted acyclicity. Context
    transport is separate: the operational subtype premise uses source Γ. -/
theorem Env.exists_loop_entry_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_f : BC.LftCtx}
    {Ω : Env} {Ω_f : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hle : Γ.Le Γ_f)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_f)
    (hall : BC.Env.AllValidLifetimes Γ_f Ω_f) :
    ∃ Ω₁,
      EnvSubtype D Δ Γ Ω Ω₁ ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧
      Ω₁.BorrowDepAcyclic ∧ Ω₁.toBC = Ω_f := by
  have hlive := LftCtxWellFormed.live_eq_of_le hle
  have hallSource : BC.Env.AllValidLifetimes Γ Ω_f := by
    intro p hp
    exact BC.Value.AllValidLifetimes.monoLive
      (fun α hα => by simpa only [BC.LftLive, hlive] using hα) (hall p hp)
  have hD := hinv.core.wellFormedAndLive.declsWf
  obtain ⟨Ω₁, hbindings, hstep, hinv₁, hto⟩ :=
    Env.exists_retargeted_subtype hinv hsub hallSource hD
  have hacyc₁ : Ω₁.BorrowDepAcyclic := hbindings.borrowDepAcyclic hD
    hinv.core.wellFormedAndLive.toWellFormed
    hinv₁.core.wellFormedAndLive.toWellFormed hacyc
  exact ⟨Ω₁, hstep, hinv₁, hacyc₁, hto⟩

/-- Lifting a non-continuing body outcome preserves its exact simulation
    state and places its BC image in the lifted outcome set. -/
theorem Outcome.Sim.lift
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Out : Set BC.Outcome}
    {o o' : Outcome} (h : o.Sim D Δ Out) (hlift : o.lift = some o') :
    o'.Sim D Δ {r | ∃ q ∈ Out, q.lift = some r} := by
  cases o with
  | outOfFuel =>
      simp only [Outcome.lift, Option.some.injEq] at hlift
      subst o'
      trivial
  | abort =>
      simp only [Outcome.lift, Option.some.injEq] at hlift
      subst o'
      exact ⟨.abort, h, rfl⟩
  | state r Γ Ω =>
      obtain ⟨hinv, hacyc, hmem⟩ := h
      cases r with
      | unit => cases hlift
      | «return» =>
          simp only [Outcome.lift, Option.some.injEq] at hlift
          subst o'
          exact ⟨hinv, hacyc, _, hmem, rfl⟩
      | «break» n =>
          cases n with
          | zero =>
              simp only [Outcome.lift, Option.some.injEq] at hlift
              subst o'
              exact ⟨hinv, hacyc, _, hmem, rfl⟩
          | succ n =>
              simp only [Outcome.lift, Option.some.injEq] at hlift
              subst o'
              exact ⟨hinv, hacyc, _, hmem, rfl⟩
      | «continue» n =>
          cases n with
          | zero => cases hlift
          | succ n =>
              simp only [Outcome.lift, Option.some.injEq] at hlift
              subst o'
              exact ⟨hinv, hacyc, _, hmem, rfl⟩

namespace LoopCounterexample

/-- Historical loop-entry fragment with environment validity omitted.
    Its examples use only the unchanged break/block rules for the body. -/
inductive UnguardedLoop (D : BC.DeclCtx) (Δ : BC.TyVarCtx)
    (Γ : BC.LftCtx) (Ω : BC.Env) (s : BC.Statement) (Out : Set BC.Outcome) : Prop where
  | loop : ∀ {b Γ_f Ω_f Out_b},
      s = .loop b →
      Γ.Le Γ_f →
      BC.EnvSubtype D Δ Γ Ω Ω_f →
      BC.EvalBlock D Δ Γ_f Ω_f b Out_b →
      (∀ o ∈ Out_b, ∀ r Γ' Ω', o = .state r Γ' Ω' → r ≠ .unit) →
      (∀ o ∈ Out_b, ∀ Γ' Ω', o = .state (.continue 0) Γ' Ω' →
        Γ'.Le Γ_f ∧ BC.EnvSubtype D Δ Γ' Ω' Ω_f) →
      Out = {o' | ∃ o ∈ Out_b, o.lift = some o'} →
      UnguardedLoop D Δ Γ Ω s Out

/-- The old source-loop admission cannot replace the guarded BC premise of
    StmtSim, even though the target evaluator now also enforces the guards. -/
def UnguardedLoopSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (n : Nat) (Ω : Env) (s : BC.Statement) : Prop :=
  Env.SimInvariant D Δ Γ [] Ω →
  Ω.BorrowDepAcyclic →
  ∀ Out, UnguardedLoop D Δ.toBC Γ Ω.toBC s Out →
    ∃ out, EvalStmt D Δ Γ Ω n s out ∧ Outcome.Sim D Δ Out out

/-- The historical malformed raw fields are finite, but cannot form a context. -/
theorem contexts_finite :
    (∅ : Set Lifetime).Finite ∧ ({⟨"a"⟩} : Set Lifetime).Finite ∧
      (∅ : Set BC.LftConstraint).Finite :=
  ⟨Set.finite_empty, Set.finite_singleton _, Set.finite_empty⟩

theorem frozenDeadContext_impossible :
    ¬ ∃ Γ : BC.LftCtx, Γ.live = ∅ ∧ Γ.frozen = {⟨"a"⟩} ∧
      Γ.constraints = ∅ := by
  rintro ⟨Γ, hlive, hfrozen, _⟩
  have hα : (⟨"a"⟩ : Lifetime) ∈ Γ.frozen := by simp [hfrozen]
  have hl := Γ.frozenLive hα
  simp [hlive] at hl

private theorem empty_decls_wellFormed : BC.DeclCtx.empty.WellFormed := by
  constructor
  · intro T T_d h
    cases h
  · intro f f_d h
    cases h

private theorem empty_borrowChecks :
    ∀ f f_d, BC.DeclCtx.empty.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed BC.DeclCtx.empty,
        f_d.BorrowChecks BC.DeclCtx.empty hwf := by
  intro f f_d h
  cases h

private theorem empty_read_false {π : Path} {v : Value}
    (h : EnvRead ⟨[]⟩ π v) : False := by
  cases h with
  | base hlook hread => simp [Env.lookup, Env.bindings] at hlook

theorem source_invariant :
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] ⟨[]⟩ := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := empty_decls_wellFormed
        tyVarsWf := TyVarCtx.WellFormed.empty _ _
        bindingsWf := ?_
        mlToMb := fun hr => (empty_read_false hr).elim
        mbToMl := fun hr => (empty_read_false hr).elim
        cmlToCmb := fun hr => (empty_read_false hr).elim
        cmbToCml := fun hr => (empty_read_false hr).elim
        loanUnique := fun hr _ _ _ => (empty_read_false hr).elim
        borrowUnique := fun hr _ _ _ => (empty_read_false hr).elim
        sbToSl := fun hr => (empty_read_false hr).elim
        allLive := ?_ }
    · intro p hp
      cases hp
    · intro p hp
      cases hp
  · intro b v hb
    cases hb
  · simp [Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    exact (empty_read_false hr).elim

theorem source_acyclic : (Env.mk []).BorrowDepAcyclic := by
  have hdep : ∀ {ℓ ℓ' n}, BorrowDep ⟨[]⟩ ℓ ℓ' n → False := by
    intro ℓ ℓ' n h
    induction h with
    | single h =>
        cases h with
        | borrow hr hb hi ht hn => exact empty_read_false hr
        | loan hr hb hi ht hn => exact empty_read_false hr
    | trans hn h₁ h₂ ih₁ ih₂ => exact ih₁
  intro ℓ n h
  exact (hdep h).elim

private theorem break_block {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (Γ : BC.LftCtx) (Ω : BC.Env) :
    BC.EvalBlock D Δ Γ Ω [.break 0] {.state (.break 0) Γ Ω} := by
  apply BC.EvalBlock.seq (cont := fun o => {o}) rfl
    Relation.ReflTransGen.refl (.break rfl rfl)
  · intro o ho Γ_o Ω_o heq
    have ho' : o = .state (.break 0) Γ Ω := ho
    rw [ho'] at heq
    cases heq
  · intro o ho hnot
    rfl
  · ext o
    simp

private theorem break_loop {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ_f : BC.LftCtx} {Ω Ω_f : BC.Env}
    (hΓ : Γ.Le Γ_f) (hΩ : BC.EnvSubtype D Δ Γ Ω Ω_f) :
    UnguardedLoop D Δ Γ Ω (.loop [.break 0]) {.state .unit Γ_f Ω_f} := by
  apply UnguardedLoop.loop rfl hΓ hΩ (break_block Γ_f Ω_f)
  · intro o ho r Γ' Ω' heq
    have ho' : o = .state (.break 0) Γ_f Ω_f := ho
    rw [ho'] at heq
    cases heq
    intro h
    cases h
  · intro o ho Γ' Ω' heq
    have ho' : o = .state (.break 0) Γ_f Ω_f := ho
    rw [ho'] at heq
    cases heq
  · ext o
    simp [BC.Outcome.lift]

private theorem break_result {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {n : Nat} {out : Outcome}
    (h : EvalStmt D Δ Γ Ω n (.break 0) out) :
    out = .state (.break 0) Γ Ω := by
  cases h with
  | «break» hs ho => cases hs; exact ho
  | abort | nop | «return» | «continue» | assign | free | switchBranch
  | switchFallback | matchCons | matchAdt | loopOutOfFuel | loopContinue
  | loopExit | callOutOfFuel | callBodyReturn | callBodyStop =>
      simp_all only [reduceCtorEq]

private theorem break_block_result {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {n : Nat} {out : Outcome}
    (h : EvalBlock D Δ Γ Ω n [.break 0] out) :
    ∃ Γ' Ω', out = .state (.break 0) Γ' Ω' := by
  cases h with
  | empty hb hr ho => cases hb
  | seqContinue hb hr hs ht =>
      cases hb
      have hbad := break_result hs
      cases hbad
  | seqExit hb hr hs hn =>
      cases hb
      exact ⟨_, _, break_result hs⟩

private theorem loop_result {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {n : Nat} {out : Outcome}
    (h : EvalStmt D Δ Γ Ω (n + 1) (.loop [.break 0]) out) :
    ∃ Γ' Ω', out = .state .unit Γ' Ω' := by
  cases h with
  | loopOutOfFuel hs hn ho => omega
  | loopContinue hs hn hΓ hΩ hlive hb hl =>
      cases hs
      obtain ⟨Γ', Ω', heq⟩ := break_block_result hb
      cases heq
  | loopExit hs hn hΓ hΩ hlive hb hl =>
      cases hs
      obtain ⟨Γ', Ω', heq⟩ := break_block_result hb
      rw [heq] at hl
      exact ⟨Γ', Ω', (Option.some.inj hl).symm⟩
  | abort | nop | «return» | «break» | «continue» | assign | free | switchBranch
  | switchFallback | matchCons | matchAdt | callOutOfFuel | callBodyReturn
  | callBodyStop => simp_all only [reduceCtorEq]

/-! The environment-validity omission is independent: here both contexts are
fully well formed, but ordinary subtyping introduces a named dead lifetime. -/

def literalSource : Env :=
  ⟨[.binding ⟨.named "x", .lit .bool⟩ (.lit (.bool false))]⟩

def invalidFutureEnv : BC.Env :=
  ⟨[("x", .mutLoan (some ⟨"a"⟩) (.lit .bool))]⟩

private theorem literal_read {π : Path} {v : Value}
    (h : EnvRead literalSource π v) : v = .lit (.bool false) := by
  cases h with
  | @base root hlook hread =>
      have hroot : root = .lit (.bool false) := by
        cases hpos : π.pos with
        | zero =>
            simpa [Env.lookup, Env.bindings, literalSource, hpos] using hlook.symm
        | succ i => simp [Env.lookup, Env.bindings, literalSource, hpos] at hlook
      subst root
      cases hread with
      | base hP hv => exact hv
      | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow
      | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | fieldTuple
      | fieldAdt | bot => simp_all only [reduceCtorEq]

theorem literal_source_invariant :
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] literalSource := by
  have hwf := source_invariant.core.wellFormedAndLive
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := hwf.declsWf
        tyVarsWf := hwf.tyVarsWf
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
      have heq : p = (⟨.named "x", .lit .bool⟩, .lit (.bool false)) := by
        simpa [literalSource, Env.bindings] using hp
      cases heq
      trivial
    · intro π vis ℓ α₀ α τ_f τs hr
      have h := literal_read hr
      cases h
    · intro π ℓ α₀ α τ_p v hr
      have h := literal_read hr
      cases h
    · intro π vis ℓ α τ_f τs hr
      have h := literal_read hr
      cases h
    · intro π ℓ α τ_p τ_c v hr
      have h := literal_read hr
      cases h
    · intro π π' ℓ v v' hr hr' hid hid'
      rw [literal_read hr] at hid
      cases hid
    · intro π π' ℓ v v' hr hr' hid hid'
      rw [literal_read hr] at hid
      cases hid
    · intro π ℓ P α₀ τ₀ α τ hr
      have h := literal_read hr
      cases h
    · intro p hp
      have heq : p = (⟨.named "x", .lit .bool⟩, .lit (.bool false)) := by
        simpa [literalSource, Env.bindings] using hp
      cases heq
      trivial
  · intro b v hb ha
    have heq : (b, v) = (⟨.named "x", .lit .bool⟩, .lit (.bool false)) := by
      simpa [literalSource, Env.bindings] using hb
    cases heq
    cases ha
  · simp [literalSource, Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    have h := literal_read hr
    cases h

theorem literal_source_acyclic : literalSource.BorrowDepAcyclic := by
  have hdep : ∀ {ℓ ℓ' n}, BorrowDep literalSource ℓ ℓ' n → False := by
    intro ℓ ℓ' n h
    induction h with
    | single h =>
        cases h with
        | borrow hr hb hi ht hn =>
            rw [literal_read hr] at hb
            cases hb
        | loan hr hb hi ht hn =>
            rw [literal_read hr] at hb
            cases hb
    | trans hn h₁ h₂ ih₁ ih₂ => exact ih₁
  intro ℓ n h
  exact (hdep h).elim

theorem invalid_future_subtype :
    BC.EnvSubtype BC.DeclCtx.empty TyVarCtx.empty.toBC BC.LftCtx.empty
      literalSource.toBC invalidFutureEnv := by
  change List.Forall₂ _ [("x", (Value.lit (.bool false)).toBC)]
    [("x", BC.Value.mutLoan (some ⟨"a"⟩) (.lit .bool))]
  simp only [Value.toBC, BC.Literal.Val.toType, BC.Literal.Val.ty]
  exact .cons ⟨rfl, .mutLoanRight rfl rfl (.refl rfl) (.lit rfl)⟩ .nil

theorem invalid_future_not_valid :
    ¬ BC.Env.AllValidLifetimes BC.LftCtx.empty invalidFutureEnv := by
  intro h
  have hvalid := h ("x", .mutLoan (some ⟨"a"⟩) (.lit .bool)) (by simp [invalidFutureEnv])
  exact Finset.notMem_empty _ hvalid.1

theorem invalid_future_evaluation :
    UnguardedLoop BC.DeclCtx.empty TyVarCtx.empty.toBC BC.LftCtx.empty literalSource.toBC
      (.loop [.break 0]) {.state .unit BC.LftCtx.empty invalidFutureEnv} :=
  break_loop ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩ invalid_future_subtype

theorem invalid_future_no_simulating_evaluation (n : Nat) :
    ¬ ∃ out, EvalStmt BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
      literalSource (n + 1) (.loop [.break 0]) out ∧
      Outcome.Sim BC.DeclCtx.empty TyVarCtx.empty
        {.state .unit BC.LftCtx.empty invalidFutureEnv} out := by
  rintro ⟨out, heval, hsim⟩
  obtain ⟨Γ', Ω', rfl⟩ := loop_result heval
  obtain ⟨hinv, hacyc, hmem⟩ := hsim
  have heq : BC.Outcome.state .unit Γ' Ω'.toBC =
      .state .unit BC.LftCtx.empty invalidFutureEnv := hmem
  have hΓ := (BC.Outcome.state.inj heq).2.1
  have hΩ := (BC.Outcome.state.inj heq).2.2
  subst Γ'
  have hwf : Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty Ω' := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hacc : BC.EnvAccess BC.LftCtx.empty Ω'.toBC ⟨"x", []⟩ .immut
      (.mutLoan (some ⟨"a"⟩) (.lit .bool)) ⟨0, []⟩ := by
    rw [hΩ]
    exact .base rfl rfl (.base rfl rfl rfl) rfl
  have hvalid := access_toBC_allLive hwf hacc
  exact Finset.notMem_empty _ hvalid.1

/-- Historical omission of target environment validity, independently of
    context validity. This is not a counterexample to the guarded rule. -/
theorem invalid_future_statement_counterexample (n : Nat) :
    BC.DeclCtx.empty.WellFormed ∧
    (∀ f f_d, BC.DeclCtx.empty.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed BC.DeclCtx.empty,
        f_d.BorrowChecks BC.DeclCtx.empty hwf) ∧
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] literalSource ∧
    literalSource.BorrowDepAcyclic ∧
    UnguardedLoop BC.DeclCtx.empty TyVarCtx.empty.toBC BC.LftCtx.empty literalSource.toBC
      (.loop [.break 0]) {.state .unit BC.LftCtx.empty invalidFutureEnv} ∧
    ¬ UnguardedLoopSim BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty (n + 1)
      literalSource (.loop [.break 0]) := by
  refine ⟨empty_decls_wellFormed, empty_borrowChecks,
    literal_source_invariant,
    literal_source_acyclic, invalid_future_evaluation, ?_⟩
  intro h
  exact invalid_future_no_simulating_evaluation n
    (h literal_source_invariant literal_source_acyclic _ invalid_future_evaluation)

end LoopCounterexample

end BorrowCheck.LLBCA

end
