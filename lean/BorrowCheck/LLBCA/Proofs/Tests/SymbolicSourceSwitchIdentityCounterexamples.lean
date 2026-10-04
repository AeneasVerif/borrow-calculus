module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
import all BorrowCheck.LLBCA.Proofs.Tests.SymbolicIdentityReorgCounterexamples
import all BorrowCheck.LLBCA.Proofs.Tests.SymbolicIdentityConditionalCounterexamples
import all BorrowCheck.LLBCA.Proofs.Tests.SymbolicSimulationReorgCounterexamples
import all BorrowCheck.LLBCA.Proofs.Tests.SymbolicSimulationAccessCounterexamples

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private opaqueΔ opaqueEnv opaque_invariant recovery_opaque_impossible
  from BorrowCheck.LLBCA.Proofs.Tests.SymbolicIdentityReorgCounterexamples
open private sealedContext sealedTypes sealedSource sealedPayload
  sealed_source_invariant sealed_impossible
  from BorrowCheck.LLBCA.Proofs.Tests.SymbolicIdentityConditionalCounterexamples
open private reflectedFlagBorrow
  from BorrowCheck.LLBCA.Proofs.Tests.SymbolicSimulationReorgCounterexamples
open private SharedAccessCounterexample.context SharedAccessCounterexample.env
  SharedAccessCounterexample.borrow SharedAccessCounterexample.loan
  SharedAccessCounterexample.payload SharedAccessCounterexample.invariant
  SharedAccessCounterexample.no_place SharedAccessCounterexample.reads
  from BorrowCheck.LLBCA.Proofs.Tests.SymbolicSimulationAccessCounterexamples

private def identitySubst : BC.Subst := ⟨id, BC.Value.var⟩

private def identitySignature (lifetimes : List Lifetime) (typeVars : List String) :
    BC.FunDecl :=
  ⟨lifetimes, typeVars, [], .lit .bool, [], [], [], [], ∅⟩

/-- The local-call counterexample with an empty type-variable signature is not
source well formed. Arity alone cannot instantiate SourceTransport.reorg. -/
private theorem empty_signature_excludes_opaque_source :
    ¬ (BC.Value.var "X").WellFormed BC.DeclCtx.empty
      (identitySignature [] []).tyVarCtx := by
  simp [identitySignature, BC.FunDecl.tyVarCtx]

private theorem identity_lift_empty :
    liftContext BC.LftCtx.empty BC.LftCtx.empty identitySubst.applyLft =
      BC.LftCtx.empty := by
  apply BC.LftCtx.ext
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.empty]
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.empty]
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.empty]

private theorem identity_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E : Env} (hi : Env.SimInvariant D Δ Γ S [] E) :
    ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ := by
  intro q hq P name w hr
  obtain ⟨Α, hw⟩ := (hi.core.wellFormedAndLive.bindingsWf q hq).read hr
  obtain ⟨τ, hτ, hw, hs, hf, ht, hforget⟩ := hw
  exact hf

/-- Binding the opaque marker makes the independent FreshSymbolic source
well formed, but makes the universal reorganization interface uninhabitable.
This does not assume or invoke any admitted producer of SourceTransport. -/
private theorem identity_bound_marker_excludes_sourceTransport :
    ¬ SourceTransport BC.DeclCtx.empty opaqueΔ BC.LftCtx.empty BC.LftCtx.empty
      (identitySignature [] ["X"]) identitySubst opaqueEnv.outFrames := by
  intro ht
  let source : BC.Env :=
    ⟨[("x", .lit (.val (.bool false))), ("opaque", .var "X")]⟩
  let target : BC.Env :=
    ⟨[("x", .symbolic ⟨0⟩ (.val (.bool false))), ("opaque", .var "X")]⟩
  have hsource : opaqueEnv.toBC = substEnv identitySubst source := by
    simp [opaqueEnv, source, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
      Value.toBC, Literal.toBC, substEnv, identitySubst, BC.Value.subst]
  have hw : ∀ q ∈ source.bindings,
      q.2.WellFormed BC.DeclCtx.empty (identitySignature [] ["X"]).tyVarCtx := by
    simp [source, identitySignature, BC.FunDecl.tyVarCtx]
  have hfresh : (⟨0⟩ : SymbolId) ∉ source.symbols := by
    simp [source, BC.Env.symbols, BC.Value.symbols]
  have ha : BC.EnvAccess BC.LftCtx.empty source ⟨"x", []⟩ .mut
      (.lit (.val (.bool false))) ⟨0, []⟩ :=
    .base rfl rfl (.base rfl rfl rfl) rfl
  have hwrt : BC.EnvWrite source ⟨0, []⟩
      (.symbolic ⟨0⟩ (.val (.bool false))) target :=
    .base rfl (.base rfl rfl) rfl
  have hr : BC.Reorg BC.DeclCtx.empty (identitySignature [] ["X"]).tyVarCtx
      BC.LftCtx.empty source BC.LftCtx.empty target :=
    .single (.freshSymbolic hfresh ha hwrt rfl)
  have hi : Env.SimInvariant BC.DeclCtx.empty opaqueΔ
      (liftContext BC.LftCtx.empty BC.LftCtx.empty identitySubst.applyLft) [] opaqueEnv := by
    rw [identity_lift_empty]
    exact opaque_invariant
  obtain ⟨⟨E', hr', hi', hb', hv', hf'⟩, hsig', hw'⟩ :=
    ht.reorg BC.LftCtx.empty BC.LftCtx.empty source target opaqueEnv
      (by simp [identitySignature]) hw hi hsource
      (identity_var_frozen opaque_invariant) (FrameTransport.refl _) hr
  rw [identity_lift_empty] at hr' hi'
  apply recovery_opaque_impossible hr' hi'
  simpa [substEnv, target, BC.Value.subst, identitySubst] using hb'

private theorem identity_lift_sealed :
    liftContext sealedContext sealedContext identitySubst.applyLft = sealedContext := by
  apply BC.LftCtx.ext
  · simp [liftContext, BC.LftCtx.substLifetimes, sealedContext,
      identitySubst, BC.Subst.applyLft]
  · simp [liftContext, BC.LftCtx.substLifetimes, sealedContext,
      identitySubst, BC.Subst.applyLft]
  · simp [liftContext, BC.LftCtx.substLifetimes, sealedContext,
      identitySubst, BC.Subst.applyLft]

/-- The frozen shared-view all-Reorg counterexample also meets genuine source
well-formedness once X is bound. The universal field then excludes this exact
identity configuration before source execution or fuel is considered. -/
private theorem identity_frozen_shared_marker_excludes_sourceTransport (b : Bool) :
    ¬ SourceTransport BC.DeclCtx.empty (sealedTypes b) sealedContext sealedContext
      (identitySignature [⟨"a"⟩] ["X"]) identitySubst (sealedSource b).outFrames := by
  intro ht
  let τ := (reflectedFlagBorrow b).toBC
  let source : BC.Env := ⟨[("r", τ), ("opaque", .var "X")]⟩
  let target : BC.Env := ⟨[("r", .ifThenElse ⟨1⟩ τ τ), ("opaque", .var "X")]⟩
  have hb : (sealedSource b).toBC = substEnv identitySubst source := by
    simp [sealedSource, source, Env.toBC, Env.curFrame, Env.bindings,
      bindingsToBC, Value.toBC, τ, reflectedFlagBorrow, substEnv,
      BC.Value.subst, identitySubst]
  have hw : ∀ q ∈ source.bindings,
      q.2.WellFormed BC.DeclCtx.empty (identitySignature [⟨"a"⟩] ["X"]).tyVarCtx := by
    simp [source, τ, reflectedFlagBorrow, Value.toBC, identitySignature, BC.FunDecl.tyVarCtx]
  have hflag : BC.EnvAccess sealedContext source ⟨"r", [.deref]⟩ .immut
      (.symbolic ⟨1⟩ (.val (.bool b))) ⟨0, [.deref]⟩ := by
    simp only [source, τ, reflectedFlagBorrow, Value.toBC]
    exact .base rfl rfl
      (.derefSharedBorrow rfl rfl rfl (Or.inl rfl) (.base rfl rfl rfl)) rfl
  have ha : BC.EnvAccess sealedContext source ⟨"r", []⟩ .mut τ ⟨0, []⟩ :=
    .base rfl rfl (.base rfl rfl rfl) rfl
  have hl : τ.AllValidLifetimes sealedContext := by
    simp [τ, reflectedFlagBorrow, Value.toBC, BC.Value.AllValidLifetimes,
      BC.LftLiveOpt, BC.LftLive, sealedContext]
  have hτ : τ.WellFormed BC.DeclCtx.empty
      (identitySignature [⟨"a"⟩] ["X"]).tyVarCtx := by
    simp [τ, reflectedFlagBorrow, Value.toBC]
  have hwrt : BC.EnvWrite source ⟨0, []⟩ (.ifThenElse ⟨1⟩ τ τ) target :=
    .base rfl (.base rfl rfl) rfl
  have hr : BC.Reorg BC.DeclCtx.empty (identitySignature [⟨"a"⟩] ["X"]).tyVarCtx
      sealedContext source sealedContext target := by
    cases b with
    | false => exact .single (.addIfThenElseFalse hflag ha (.refl rfl) hl hτ hwrt rfl)
    | true => exact .single (.addIfThenElseTrue hflag ha (.refl rfl) hl hτ hwrt rfl)
  have hi : Env.SimInvariant BC.DeclCtx.empty (sealedTypes b)
      (liftContext sealedContext sealedContext identitySubst.applyLft) [] (sealedSource b) := by
    rw [identity_lift_sealed]
    exact sealed_source_invariant b
  obtain ⟨⟨E', hr', hi', hb', hv', hf'⟩, hsig', hw'⟩ :=
    ht.reorg sealedContext sealedContext source target (sealedSource b)
      (by simp [identitySignature, sealedContext]) hw hi hb
      (identity_var_frozen (sealed_source_invariant b)) (FrameTransport.refl _) hr
  rw [identity_lift_sealed] at hr' hi'
  apply sealed_impossible b hr' hi'
  simpa [substEnv, target, τ, reflectedFlagBorrow, Value.toBC,
    BC.Value.subst, identitySubst] using hb'

private theorem empty_decl_callFrozenInductionStep (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) :
    CallFrozenInductionStep BC.DeclCtx.empty Δ Γ₀ := by
  intro n ih Γ E p f αs τs ops Out hty hf hc hi hv hbc
  cases hbc with
  | assign hs => cases hs
  | abort hs => cases hs
  | nop hs => cases hs
  | «return» hs => cases hs
  | «break» hs => cases hs
  | «continue» hs => cases hs
  | free hs => cases hs
  | switch hs => cases hs
  | switchSymbolic hs => cases hs
  | matchCons hs => cases hs
  | matchAdt hs => cases hs
  | loop hs => cases hs
  | call hs hfun => simp [BC.DeclCtx.HasFunDecl, BC.DeclCtx.empty] at hfun

private theorem zero_source_lower (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) :
    ∀ m, m < 0 → SourceStatementAt D Δ Γ₀ m ∧ SourceBlockAt D Δ Γ₀ m := by
  intro m hm
  exact (Nat.not_lt_zero m hm).elim

private theorem identity_lift_source (Ξ : BC.LftCtx) :
    liftContext BC.LftCtx.empty Ξ identitySubst.applyLft = Ξ := by
  have hl : identitySubst.applyLft = id := rfl
  have hc : BC.LftConstraint.substLifetimes id = id := by
    funext c
    cases c
    rfl
  apply BC.LftCtx.ext
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.empty, hl]
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.empty, hl]
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.empty, hl, hc]

private theorem empty_identity_morphism (Ξ : BC.LftCtx) :
    FrozenForget.LftMorphism (Option.map identitySubst.applyLft) Ξ
      (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft) := by
  rw [identity_lift_source]
  have he : Option.map identitySubst.applyLft = id := by
    funext α
    cases α with
    | none => rfl
    | some α => rfl
  rw [he]
  exact ⟨rfl, fun h => h, fun h => h⟩

private theorem empty_identity_operand
    (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (op : BC.Operand) (τ : BC.Value)
    (hw : ∀ p ∈ Ω.bindings,
      p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx)
    (he : BC.EvalOp BC.DeclCtx.empty (identitySignature [] []).tyVarCtx
      Ξ Ω op τ Ω') :
    BC.EvalOp BC.DeclCtx.empty TyVarCtx.empty.toBC
      (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft) (substEnv identitySubst Ω)
      (op.subst identitySubst) (τ.subst identitySubst) (substEnv identitySubst Ω') ∧
    τ.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx ∧
    ∀ p ∈ Ω'.bindings,
      p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx := by
  have hD := SharedAccessCounterexample.invariant.core.wellFormedAndLive.declsWf
  have hσty : ∀ (j : Nat) a, (identitySignature [] []).typeVars[j]? = some a →
      ([] : List BC.Value)[j]? = some (identitySubst.applyTy a) := by
    simp [identitySignature]
  have hwτ : ∀ τ ∈ ([] : List BC.Value),
      τ.WellFormed BC.DeclCtx.empty TyVarCtx.empty.toBC := by simp
  have hmτ : ∀ j τ, ([] : List BC.Value)[j]? = some τ →
      (identitySignature [] []).moveClause j = true →
      τ.isMoveable BC.DeclCtx.empty TyVarCtx.empty.toBC := by simp
  exact evalOp_subst hD (empty_identity_morphism Ξ)
    (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
    (fun υ hu => callee_wellFormed_subst hD (by simp [identitySignature])
      (by rfl) hσty hwτ hu)
    (fun υ hu => callee_moveable_subst hσty hmτ hu)
    (fun υ υ' hc => callee_copy_subst hc) he hw

private theorem identity_value_subst (τ : BC.Value) : τ.subst identitySubst = τ := by
  apply BC.Value.rec
    (motive_1 := fun τ => τ.subst identitySubst = τ)
    (motive_2 := fun τs => τs.map (BC.Value.subst identitySubst) = τs)
    (t := τ)
  case lit | var | symbolic =>
    intros
    simp [BC.Value.subst, identitySubst]
  case tuple =>
    intro τs ih
    simpa only [BC.Value.subst] using congrArg BC.Value.tuple ih
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [BC.Value.subst, ihp, ihc]
    simp [identitySubst]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih
    simp only [BC.Value.subst, ih]
    simp [identitySubst]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [BC.Value.subst, ihp, ihf]
    simp [identitySubst]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [BC.Value.subst, ihp, ihc, ihf]
    simp [identitySubst]
  case box | bot =>
    intro v ih
    simp only [BC.Value.subst, ih]
  case adt =>
    intro T αs τs ih
    simp only [BC.Value.subst, ih]
    simp [identitySubst]
  case cons =>
    intro T n τs υs iht ihυ
    simp only [BC.Value.subst, iht, ihυ]
  case ifThenElse =>
    intro s p c ihp ihc
    simp only [BC.Value.subst, ihp, ihc]
  case nil => rfl
  case cons =>
    intro τ τs ih iht
    simp only [List.map_cons, ih, iht]

private theorem identity_env_subst (Ω : BC.Env) : substEnv identitySubst Ω = Ω := by
  cases Ω with
  | mk bs =>
      simp [substEnv, identity_value_subst]

private theorem empty_identity_bc_reorg
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    (hw : ∀ p ∈ Ω.bindings,
      p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx)
    (he : BC.Reorg BC.DeclCtx.empty (identitySignature [] []).tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg BC.DeclCtx.empty TyVarCtx.empty.toBC
      (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft) (substEnv identitySubst Ω)
      (liftContext BC.LftCtx.empty Ξ' identitySubst.applyLft) (substEnv identitySubst Ω') ∧
    (∀ α ∈ (identitySignature [] []).lifetimes, α ∈ Ξ'.frozen) ∧
    ∀ p ∈ Ω'.bindings,
      p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx := by
  have hD := SharedAccessCounterexample.invariant.core.wellFormedAndLive.declsWf
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun a b : BC.LftCtx × BC.Env =>
        BC.DirectReorg BC.DeclCtx.empty (identitySignature [] []).tyVarCtx
          a.1 a.2 b.1 b.2) a b →
      (∀ p ∈ a.2.bindings,
        p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx) →
      ∀ p ∈ b.2.bindings,
        p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx := by
    intro a b hr
    induction hr with
    | refl => exact fun h => h
    | tail hpre hstep ih =>
        intro h
        exact directReorg_wellFormed hD hstep (ih h)
  refine ⟨?_, by simp [identitySignature], key he hw⟩
  rw [identity_lift_source, identity_lift_source, identity_env_subst, identity_env_subst]
  simpa [identitySignature, BC.FunDecl.tyVarCtx, TyVarCtx.empty, TyVarCtx.toBC,
    TyVarCtx.Contains] using he

private theorem empty_identity_statement
    (Ξ : BC.LftCtx) (Ω : BC.Env) (s : BC.Statement) (Out : Set BC.Outcome)
    (he : BC.EvalStmt BC.DeclCtx.empty (identitySignature [] []).tyVarCtx Ξ Ω s Out)
    (hw : ∀ p ∈ Ω.bindings,
      p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx) :
    ∃ Out', BC.EvalStmt BC.DeclCtx.empty TyVarCtx.empty.toBC
      (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft) (substEnv identitySubst Ω)
      (s.subst identitySubst) Out' ∧
      ∀ o ∈ Out', SourceOutcome BC.DeclCtx.empty (identitySignature [] [])
        BC.LftCtx.empty identitySubst Out o := by
  have hD := SharedAccessCounterexample.invariant.core.wellFormedAndLive.declsWf
  have hσty : ∀ (j : Nat) a, (identitySignature [] []).typeVars[j]? = some a →
      ([] : List BC.Value)[j]? = some (identitySubst.applyTy a) := by
    simp [identitySignature]
  have hfallback : ∀ a, a ∉ (identitySignature [] []).typeVars →
      identitySubst.applyTy a = .var a := by
    intro a ha
    rfl
  have hwτ : ∀ τ ∈ ([] : List BC.Value),
      τ.WellFormed BC.DeclCtx.empty TyVarCtx.empty.toBC := by simp
  have hlτ : ∀ τ ∈ ([] : List BC.Value), τ.AllValidLifetimes BC.LftCtx.empty := by simp
  have hmτ : ∀ j τ, ([] : List BC.Value)[j]? = some τ →
      (identitySignature [] []).moveClause j = true →
      τ.isMoveable BC.DeclCtx.empty TyVarCtx.empty.toBC := by simp
  have hfτ : ∀ j τ, ([] : List BC.Value)[j]? = some τ →
      (identitySignature [] []).forgetClause j = true →
      BC.Forgettable BC.DeclCtx.empty TyVarCtx.empty.toBC BC.LftCtx.empty ∅ false τ := by
    simp
  have hm (Ξ : BC.LftCtx)
      (hs : ∀ α ∈ (identitySignature [] []).lifetimes, α ∈ Ξ.frozen) :=
    empty_identity_morphism Ξ
  have hwv (τ : BC.Value)
      (hτ : τ.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx) :
      (τ.subst identitySubst).WellFormed BC.DeclCtx.empty TyVarCtx.empty.toBC :=
    callee_wellFormed_subst hD (by simp [identitySignature]) (by rfl) hσty hwτ hτ
  have hlv (Ξ : BC.LftCtx) (τ : BC.Value) (hτ : τ.AllValidLifetimes Ξ) :
      (τ.subst identitySubst).AllValidLifetimes
        (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft) :=
    callee_allValid_subst hσty hfallback hlτ hτ
  have hrv : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (rv : BC.Rvalue) (τ : BC.Value),
      (∀ α ∈ (identitySignature [] []).lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings,
        p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx) →
      BC.EvalRv BC.DeclCtx.empty (identitySignature [] []).tyVarCtx Ξ Ω rv τ Ω' →
      BC.EvalRv BC.DeclCtx.empty TyVarCtx.empty.toBC
        (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft) (substEnv identitySubst Ω)
        (rv.subst identitySubst) (τ.subst identitySubst) (substEnv identitySubst Ω') ∧
      τ.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx ∧
      ∀ p ∈ Ω'.bindings,
        p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx := by
    intro Ξ Ω Ω' rv τ hs hwΩ he
    exact evalRv_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
      hwv (hlv Ξ) (fun υ hu => callee_moveable_subst hσty hmτ hu)
      (fun υ υ' hc => callee_copy_subst hc) he hwΩ
  have hforget : ∀ (Ξ : BC.LftCtx) (τ : BC.Value) (inside : Bool),
      (∀ α ∈ (identitySignature [] []).lifetimes, α ∈ Ξ.frozen) →
      τ.ArityOk BC.DeclCtx.empty →
      BC.Forgettable BC.DeclCtx.empty (identitySignature [] []).tyVarCtx Ξ ∅ inside τ →
      BC.Forgettable BC.DeclCtx.empty TyVarCtx.empty.toBC
        (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft) ∅ inside
        (τ.subst identitySubst) := by
    intro Ξ τ inside hs ha hf
    simpa only [Finset.image_empty] using
      forgettable_subst hD (identitySignature [] []).typeVars.toFinset (hm Ξ hs)
        (type_variable_forget_support (identitySignature [] []))
        (callee_type_variable_forgettable hD hσty hwτ hlτ hfτ
          (fun _ hc => liftContext_caller_constraint hc)) ha hf
  have hcall : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (g : String)
      (βs : List Lifetime) (υs : List BC.Value) (ops : List BC.Operand) (Out : Set BC.Outcome),
      (∀ α ∈ (identitySignature [] []).lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings,
        p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx) →
      BC.EvalStmt BC.DeclCtx.empty (identitySignature [] []).tyVarCtx
        Ξ Ω (.call p g βs υs ops) Out →
      ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
        BC.EvalStmt BC.DeclCtx.empty TyVarCtx.empty.toBC
          (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft) (substEnv identitySubst Ω)
          (.call p g (βs.map identitySubst.applyLft) (υs.map (BC.Value.subst identitySubst))
            (ops.map (BC.Operand.subst identitySubst)))
          {.abort, .state .unit (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft)
            (substEnv identitySubst Ω')} ∧
        ∀ p ∈ Ω'.bindings,
          p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx := by
    intro Ξ Ω p g βs υs ops Out hs hwΩ hcall
    cases hcall with
    | assign he | abort he | nop he | «return» he | «break» he | «continue» he
    | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he =>
        cases he
    | call he hfun => simp [BC.DeclCtx.HasFunDecl, BC.DeclCtx.empty] at hfun
  have hsub : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env),
      (∀ α ∈ (identitySignature [] []).lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings,
        p.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx) →
      BC.EnvSubtype BC.DeclCtx.empty (identitySignature [] []).tyVarCtx Ξ Ω Ω' →
      BC.EnvSubtype BC.DeclCtx.empty TyVarCtx.empty.toBC
        (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft) (substEnv identitySubst Ω)
        (substEnv identitySubst Ω') := by
    intro Ξ Ω Ω' hs hwΩ hsub
    exact envSubtype_subst hD (identitySignature [] []).typeVars.toFinset (hm Ξ hs)
      (type_variable_forget_support (identitySignature [] []))
      (callee_type_variable_forgettable hD hσty hwτ hlτ hfτ
        (fun _ hc => liftContext_caller_constraint hc))
      (fun p hp => (hwΩ p hp).arityOk) hsub
  have hle : ∀ Ξ Ξ' : BC.LftCtx,
      (∀ α ∈ (identitySignature [] []).lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
      (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft).Le
        (liftContext BC.LftCtx.empty Ξ' identitySubst.applyLft) := by
    intro Ξ Ξ' hs hle
    rwa [identity_lift_source, identity_lift_source]
  have hvalid : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env), BC.Env.AllValidLifetimes Ξ Ω →
      BC.Env.AllValidLifetimes (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft)
        (substEnv identitySubst Ω) := by
    intro Ξ Ω hv p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hlv Ξ q.2 (hv q hq)
  exact callee_evalStmt_subst hD hm
    (fun Ξ Ω Ω' op τ hs hwΩ he => empty_identity_operand Ξ Ω Ω' op τ hwΩ he)
    hrv hcall hforget hsub hle hvalid
    (fun Ξ Ξ' Ω Ω' hs hwΩ he => empty_identity_bc_reorg hwΩ he)
    he (by simp [identitySignature]) hw

private theorem empty_identity_subtype
    {Ξ : BC.LftCtx} {Ω Ω' : BC.Env}
    (he : BC.EnvSubtype BC.DeclCtx.empty (identitySignature [] []).tyVarCtx Ξ Ω Ω') :
    BC.EnvSubtype BC.DeclCtx.empty TyVarCtx.empty.toBC
      (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft)
      (substEnv identitySubst Ω) (substEnv identitySubst Ω') := by
  rw [identity_lift_source, identity_env_subst, identity_env_subst]
  simpa [identitySignature, BC.FunDecl.tyVarCtx, TyVarCtx.empty, TyVarCtx.toBC,
    TyVarCtx.Contains] using he

private theorem empty_identity_valid
    {Ξ : BC.LftCtx} {Ω : BC.Env} (he : BC.Env.AllValidLifetimes Ξ Ω) :
    BC.Env.AllValidLifetimes (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft)
      (substEnv identitySubst Ω) := by
  rwa [identity_lift_source, identity_env_subst]

private theorem empty_types_var_frozen {Ξ : BC.LftCtx} {E : Env}
    (hi : Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty Ξ [] E) :
    ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen BC.LftCtx.empty := by
  intro q hq P name w hr
  obtain ⟨Α, hwell⟩ := (hi.core.wellFormedAndLive.bindingsWf q hq).read hr
  obtain ⟨τ, hτ, hw, hs, hf, ht, hforget⟩ := hwell
  simp [TyVarCtx.empty] at hτ

private theorem ordinary_saved_empty :
    SharedAccessCounterexample.env.outFrames = (⟨[]⟩ : Env) := by
  simp [SharedAccessCounterexample.env, Env.outFrames]

/-- All six BC-side fields of the exact empty-signature identity transport are
inhabited. The runtime reorganization field is deliberately absent. In particular,
the statement field includes source outcome typing, not merely reflexive evaluation. -/
theorem source_empty_identity_six_transport_fields :
    (∀ Ξ, (∀ α ∈ (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).lifetimes,
        α ∈ Ξ.frozen) →
      FrozenForget.LftMorphism (Option.map (⟨id, BC.Value.var⟩ : BC.Subst).applyLft) Ξ
        (liftContext BC.LftCtx.empty Ξ (⟨id, BC.Value.var⟩ : BC.Subst).applyLft)) ∧
    (∀ Ξ Ω Ω' op τ,
      (∀ α ∈ (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).lifetimes,
        α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormed BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx) →
      BC.EvalOp BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx Ξ Ω op τ Ω' →
      BC.EvalOp BC.DeclCtx.empty TyVarCtx.empty.toBC
        (liftContext BC.LftCtx.empty Ξ (⟨id, BC.Value.var⟩ : BC.Subst).applyLft)
        (substEnv ⟨id, BC.Value.var⟩ Ω) (op.subst ⟨id, BC.Value.var⟩)
        (τ.subst ⟨id, BC.Value.var⟩) (substEnv ⟨id, BC.Value.var⟩ Ω') ∧
      τ.WellFormed BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx ∧
      ∀ p ∈ Ω'.bindings, p.2.WellFormed BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx) ∧
    (∀ Ξ Ω s Out,
      BC.EvalStmt BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx Ξ Ω s Out →
      (∀ α ∈ (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).lifetimes,
        α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormed BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx) →
      ∃ Out', BC.EvalStmt BC.DeclCtx.empty TyVarCtx.empty.toBC
        (liftContext BC.LftCtx.empty Ξ (⟨id, BC.Value.var⟩ : BC.Subst).applyLft)
        (substEnv ⟨id, BC.Value.var⟩ Ω) (s.subst ⟨id, BC.Value.var⟩) Out' ∧
        ∀ o ∈ Out', SourceOutcome BC.DeclCtx.empty
          ⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ BC.LftCtx.empty
          ⟨id, BC.Value.var⟩ Out o) ∧
    (∀ Ξ Ω Ω',
      (∀ α ∈ (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).lifetimes,
        α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormed BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx) →
      BC.EnvSubtype BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx Ξ Ω Ω' →
      BC.EnvSubtype BC.DeclCtx.empty TyVarCtx.empty.toBC
        (liftContext BC.LftCtx.empty Ξ (⟨id, BC.Value.var⟩ : BC.Subst).applyLft)
        (substEnv ⟨id, BC.Value.var⟩ Ω) (substEnv ⟨id, BC.Value.var⟩ Ω')) ∧
    (∀ Ξ Ξ',
      (∀ α ∈ (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).lifetimes,
        α ∈ Ξ.frozen) → Ξ.Le Ξ' →
      (liftContext BC.LftCtx.empty Ξ (⟨id, BC.Value.var⟩ : BC.Subst).applyLft).Le
        (liftContext BC.LftCtx.empty Ξ' (⟨id, BC.Value.var⟩ : BC.Subst).applyLft)) ∧
    (∀ Ξ Ω, BC.Env.AllValidLifetimes Ξ Ω →
      BC.Env.AllValidLifetimes
        (liftContext BC.LftCtx.empty Ξ (⟨id, BC.Value.var⟩ : BC.Subst).applyLft)
        (substEnv ⟨id, BC.Value.var⟩ Ω)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Ξ hs
    exact empty_identity_morphism Ξ
  · intro Ξ Ω Ω' op τ hs hw he
    exact empty_identity_operand Ξ Ω Ω' op τ hw he
  · intro Ξ Ω s Out he hs hw
    exact empty_identity_statement Ξ Ω s Out he hw
  · intro Ξ Ω Ω' hs hw he
    exact empty_identity_subtype he
  · intro Ξ Ξ' hs he
    change (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft).Le
      (liftContext BC.LftCtx.empty Ξ' identitySubst.applyLft)
    rwa [identity_lift_source, identity_lift_source]
  · intro Ξ Ω he
    exact empty_identity_valid he

/-- An exact characterization, not an inhabitation claim: after the six proved
BC fields, the only remaining field is actual universal framed reorganization.
The right-hand side is intentionally neither proved nor assumed by production. -/
theorem source_empty_identity_transport_iff_framed_reorg (saved : Env) :
    SourceTransport BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty BC.LftCtx.empty
      ⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ ⟨id, BC.Value.var⟩ saved ↔
    ∀ (Ξ Ξ' : BC.LftCtx) (Ω Ω' : BC.Env) (E : Env),
      (∀ p ∈ Ω.bindings, p.2.WellFormed BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx) →
      Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty Ξ [] E →
      E.toBC = Ω →
      FrameTransport saved E.outFrames →
      BC.Reorg BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx
        Ξ Ω Ξ' Ω' →
      ReorgFrameResult BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty Ξ E Ξ' Ω' := by
  change SourceTransport BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty BC.LftCtx.empty
      (identitySignature [] []) identitySubst saved ↔ _
  constructor
  · intro ht Ξ Ξ' Ω Ω' E hw hi hb hf he
    have hi' : Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty
        (liftContext BC.LftCtx.empty Ξ identitySubst.applyLft) [] E := by
      rwa [identity_lift_source]
    have hb' : E.toBC = substEnv identitySubst Ω := by
      rwa [identity_env_subst]
    have hr := (ht.reorg Ξ Ξ' Ω Ω' E (by simp [identitySignature])
      hw hi' hb' (empty_types_var_frozen hi) hf he).1
    simpa only [identity_lift_source, identity_env_subst] using hr
  · intro h
    obtain ⟨hm, hop, hstmt, hsub, hctx, hvalid⟩ := source_empty_identity_six_transport_fields
    refine ⟨hm, hop, hstmt, hsub, hctx, hvalid, ?_⟩
    intro Ξ Ξ' Ω Ω' E hs hw hi hb hv hf he
    have hi' : Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty Ξ [] E := by
      simpa only [identity_lift_source] using hi
    have hb' : E.toBC = Ω := by
      simpa only [identity_env_subst] using hb
    have hr := h Ξ Ξ' Ω Ω' E hw hi' hb' hf he
    have hout := (empty_identity_bc_reorg hw he).2
    refine ⟨?_, hout⟩
    simpa only [identity_lift_source, identity_env_subst] using hr

/-- The ordinary shared-projection fixture meets every original source-step
premise except SourceTransport, whose inhabitation remains open here.
This is explicitly not a counterexample to the source-step theorem. -/
private theorem ordinary_identity_nontransport_premises :
    BC.DeclCtx.empty.WellFormed ∧
    CallFrozenInductionStep BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∧
    (∀ m, m < 0 → SourceStatementAt BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty m ∧
      SourceBlockAt BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty m) ∧
    TyVarCtx.WellFormed BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∧
    BC.LftCtx.empty.frozen ⊆ BC.LftCtx.empty.live ∧
    BC.LftCtx.empty.constraints ⊆ BC.LftCtx.empty.constraints ∧
    (∀ α ∈ (identitySignature [] []).lifetimes,
      α ∈ SharedAccessCounterexample.context.frozen) ∧
    (∀ q ∈ SharedAccessCounterexample.env.toBC.bindings,
      q.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx) ∧
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty
      (liftContext BC.LftCtx.empty SharedAccessCounterexample.context identitySubst.applyLft)
      [] SharedAccessCounterexample.env ∧
    SharedAccessCounterexample.env.toBC =
      substEnv identitySubst SharedAccessCounterexample.env.toBC ∧
    (∀ q ∈ SharedAccessCounterexample.env.bindings, ∀ {P name w},
      Read q.2 P (.var name w) → w.Frozen BC.LftCtx.empty) ∧
    FrameTransport SharedAccessCounterexample.env.outFrames
      SharedAccessCounterexample.env.outFrames ∧
    BC.EvalStmt BC.DeclCtx.empty (identitySignature [] []).tyVarCtx
      SharedAccessCounterexample.context SharedAccessCounterexample.env.toBC
      (.switch ⟨"r", [.deref, .field 0]⟩ [] (some []))
      {.state .unit SharedAccessCounterexample.context SharedAccessCounterexample.env.toBC} ∧
    ¬ ∃ v π, Place
      (liftContext BC.LftCtx.empty SharedAccessCounterexample.context identitySubst.applyLft)
      SharedAccessCounterexample.env ⟨"r", [.deref, .field 0]⟩ .immut v π := by
  have haccess : BC.EnvAccess SharedAccessCounterexample.context
      SharedAccessCounterexample.env.toBC ⟨"r", [.deref, .field 0]⟩ .immut
      (.lit .bool) ⟨0, [.deref, .field 0]⟩ := by
    have hl : SharedAccessCounterexample.env.toBC.lookup 0 =
        some (.shrBorrow (some ⟨"a"⟩) (.tuple [.lit .bool])) := by
      simp [SharedAccessCounterexample.env, SharedAccessCounterexample.borrow,
        Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, BC.Env.lookup, Value.toBC]
    exact .base rfl hl (.derefSharedBorrow rfl rfl rfl (Or.inl rfl)
      (.fieldTuple rfl rfl rfl rfl (.base rfl rfl rfl))) rfl
  have hw : ∀ q ∈ SharedAccessCounterexample.env.toBC.bindings,
      q.2.WellFormed BC.DeclCtx.empty (identitySignature [] []).tyVarCtx := by
    simp [SharedAccessCounterexample.env, SharedAccessCounterexample.borrow,
      SharedAccessCounterexample.loan, SharedAccessCounterexample.payload,
      Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, Value.toBC, Literal.toBC,
      identitySignature, BC.FunDecl.tyVarCtx]
    exact .refl rfl
  have hv : ∀ q ∈ SharedAccessCounterexample.env.bindings, ∀ {P name w},
      Read q.2 P (.var name w) → w.Frozen BC.LftCtx.empty := by
    intro q hq P name w hr
    simp only [SharedAccessCounterexample.env, Env.bindings, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have he : EnvRead SharedAccessCounterexample.env ⟨0, P⟩ (.var name w) :=
        .base rfl hr
      have hc := SharedAccessCounterexample.reads he
      simp [SharedAccessCounterexample.borrow, SharedAccessCounterexample.loan,
        SharedAccessCounterexample.payload] at hc
    · have he : EnvRead SharedAccessCounterexample.env ⟨1, P⟩ (.var name w) :=
        .base rfl hr
      have hc := SharedAccessCounterexample.reads he
      simp [SharedAccessCounterexample.borrow, SharedAccessCounterexample.loan,
        SharedAccessCounterexample.payload] at hc
  have hs : BC.EvalStmt BC.DeclCtx.empty (identitySignature [] []).tyVarCtx
      SharedAccessCounterexample.context SharedAccessCounterexample.env.toBC
      (.switch ⟨"r", [.deref, .field 0]⟩ [] (some []))
      {.state .unit SharedAccessCounterexample.context SharedAccessCounterexample.env.toBC} := by
    refine .switch (outs := fun _ => ∅)
      (out_other := {.state .unit SharedAccessCounterexample.context
        SharedAccessCounterexample.env.toBC}) rfl haccess trivial
      ?_ ?_ ?_ ?_ ?_
    · intro hnone
      cases hnone
    · intro i br hget
      simp at hget
    · intro i br hget
      simp at hget
    · intro b hb
      cases hb
      exact .empty rfl .refl rfl
    · intro b hb
      exact Set.Subset.refl _
  refine ⟨SharedAccessCounterexample.invariant.core.wellFormedAndLive.declsWf,
    empty_decl_callFrozenInductionStep _ _, zero_source_lower _ _ _,
    TyVarCtx.WellFormed.empty _ _, ?_, Set.Subset.refl _, ?_, hw, ?_, ?_,
    hv, FrameTransport.refl _, hs, ?_⟩
  · simp [BC.LftCtx.empty]
  · simp [identitySignature]
  · rw [identity_lift_source]
    exact SharedAccessCounterexample.invariant
  · simp [SharedAccessCounterexample.env, SharedAccessCounterexample.borrow,
      SharedAccessCounterexample.loan, SharedAccessCounterexample.payload,
      Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, Value.toBC, Literal.toBC,
      substEnv, identitySubst, BC.Value.subst]
  · rw [identity_lift_source]
    exact SharedAccessCounterexample.no_place

/-- Empty source signatures exclude the opaque marker used in the earlier
local-call arity fixtures. -/
theorem source_empty_signature_marker_not_wellFormed :
    ¬ (BC.Value.var "X").WellFormed BC.DeclCtx.empty
      (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx :=
  empty_signature_excludes_opaque_source

/-- Keeping the opaque binding in the exact BC image forces its substituted
type-variable image to remain X. A nonidentity type image cannot silently reuse
the same negative fixture. -/
theorem source_marker_exact_image_requires_fixed_variable {σ : BC.Subst} {τ : BC.Value}
    (hb : (⟨[("r", τ), ("opaque", .var "X")]⟩ : BC.Env) =
      substEnv σ ⟨[("r", τ), ("opaque", .var "X")]⟩) :
    σ.applyTy "X" = .var "X" := by
  have hlookup := congrArg (fun Ω : BC.Env => Ω.lookup 1) hb
  simpa [substEnv, BC.Env.lookup, BC.Value.subst, BC.Subst.applyTy] using hlookup.symm

/-- A genuine bound-marker identity configuration has a well-formed runtime
type context but no SourceTransport: its universal reorg field is inconsistent
with the independent all-finite-Reorg FreshSymbolic counterexample. -/
theorem source_identity_bound_marker_transport_uninhabited :
    ∃ (Δ : TyVarCtx) (saved : Env),
      TyVarCtx.WellFormed BC.DeclCtx.empty Δ BC.LftCtx.empty ∧
      ¬ SourceTransport BC.DeclCtx.empty Δ BC.LftCtx.empty BC.LftCtx.empty
        ⟨[], ["X"], [], .lit .bool, [], [], [], [], ∅⟩ ⟨id, BC.Value.var⟩ saved :=
  ⟨opaqueΔ, opaqueEnv.outFrames, opaque_invariant.core.wellFormedAndLive.tyVarsWf,
    identity_bound_marker_excludes_sourceTransport⟩

/-- Both frozen shared conditional fixtures exclude the universal reorg
interface even after repairing their source signature to bind X.
These are interface non-inhabitation results, not source-switch refutations. -/
theorem source_identity_frozen_shared_transport_uninhabited (b : Bool) :
    ∃ (Δ : TyVarCtx) (Γ : BC.LftCtx) (saved : Env),
      Γ.live = {⟨"a"⟩} ∧ Γ.frozen = {⟨"a"⟩} ∧
      TyVarCtx.WellFormed BC.DeclCtx.empty Δ Γ ∧
      ¬ SourceTransport BC.DeclCtx.empty Δ Γ Γ
        ⟨[⟨"a"⟩], ["X"], [], .lit .bool, [], [], [], [], ∅⟩ ⟨id, BC.Value.var⟩ saved :=
  ⟨sealedTypes b, sealedContext, (sealedSource b).outFrames, rfl, rfl,
    (sealed_source_invariant b).core.wellFormedAndLive.tyVarsWf,
    identity_frozen_shared_marker_excludes_sourceTransport b⟩

/-- All ordinary source-step premises other than SourceTransport hold at fuel
zero for this exact identity fixture. The absent transport premise is essential:
this statement deliberately does not refute source_statement_step. -/
theorem source_ordinary_identity_nontransport_fixture :
    ∃ (Ξ : BC.LftCtx) (E : Env) (Ω_s : BC.Env) (Out : Set BC.Outcome),
      BC.DeclCtx.empty.WellFormed ∧
      CallFrozenInductionStep BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∧
      (∀ m, m < 0 → SourceStatementAt BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty m ∧
        SourceBlockAt BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty m) ∧
      TyVarCtx.WellFormed BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∧
      BC.LftCtx.empty.frozen ⊆ BC.LftCtx.empty.live ∧
      BC.LftCtx.empty.constraints ⊆ BC.LftCtx.empty.constraints ∧
      (∀ α ∈ (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).lifetimes,
        α ∈ Ξ.frozen) ∧
      (∀ q ∈ Ω_s.bindings, q.2.WellFormed BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx) ∧
      Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty
        (liftContext BC.LftCtx.empty Ξ (⟨id, BC.Value.var⟩ : BC.Subst).applyLft) [] E ∧
      E.toBC = substEnv ⟨id, BC.Value.var⟩ Ω_s ∧
      (∀ q ∈ E.bindings, ∀ {P name w},
        Read q.2 P (.var name w) → w.Frozen BC.LftCtx.empty) ∧
      FrameTransport E.outFrames E.outFrames ∧
      BC.EvalStmt BC.DeclCtx.empty
        (⟨[], [], [], .lit .bool, [], [], [], [], ∅⟩ : BC.FunDecl).tyVarCtx Ξ Ω_s
        (.switch ⟨"r", [.deref, .field 0]⟩ [] (some [])) Out ∧
      ¬ ∃ v π, Place
        (liftContext BC.LftCtx.empty Ξ (⟨id, BC.Value.var⟩ : BC.Subst).applyLft)
        E ⟨"r", [.deref, .field 0]⟩ .immut v π :=
  ⟨SharedAccessCounterexample.context, SharedAccessCounterexample.env,
    SharedAccessCounterexample.env.toBC,
    ({BC.Outcome.state .unit SharedAccessCounterexample.context
      SharedAccessCounterexample.env.toBC} : Set BC.Outcome),
    ordinary_identity_nontransport_premises⟩

end BorrowCheck.LLBCA.Call

end
