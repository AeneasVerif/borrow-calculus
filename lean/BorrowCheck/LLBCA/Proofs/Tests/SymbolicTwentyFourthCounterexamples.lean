module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyReorgTransport
import all BorrowCheck.LLBCA.Proofs.Tests.SymbolicIdentityReorgCounterexamples
import all BorrowCheck.LLBCA.Proofs.Tests.SymbolicIdentityConditionalCounterexamples
import all BorrowCheck.LLBCA.Proofs.Tests.SymbolicSimulationReorgCounterexamples

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private opaqueΔ opaqueEnv opaque_invariant recovery_opaque_impossible
  from BorrowCheck.LLBCA.Proofs.Tests.SymbolicIdentityReorgCounterexamples
open private sealedContext sealedTypes sealedSource sealedPayload
  sealed_source_invariant sealed_impossible
  from BorrowCheck.LLBCA.Proofs.Tests.SymbolicIdentityConditionalCounterexamples
open private reflectedFlagBorrow
  from BorrowCheck.LLBCA.Proofs.Tests.SymbolicSimulationReorgCounterexamples

private def callIdentity : BC.Subst := ⟨id, BC.Value.var⟩

private def callSignature (lifetimes : List Lifetime) : BC.FunDecl :=
  ⟨lifetimes, [], [], .lit .bool, [], [], [], [], ∅⟩

private theorem call_lift_empty :
    liftContext BC.LftCtx.empty BC.LftCtx.empty callIdentity.applyLft = BC.LftCtx.empty := by
  apply BC.LftCtx.ext
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.empty]
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.empty]
  · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.empty]

private theorem call_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.SimInvariant D Δ Γ S [] Ω) :
    ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ := by
  intro b hb P name w hr
  obtain ⟨Α, hw⟩ := (h.core.wellFormedAndLive.bindingsWf b hb).read hr
  obtain ⟨τ, hτ, hw, hs, hf, ht, hforget⟩ := hw
  exact hf

/-- Every local call premise holds, yet FreshSymbolic has no framed endpoint:
the complete final invariant and exact identity image already contradict the
persistent opaque symbol. No universal transport premise is assumed. -/
theorem source_call_freshSymbolic_refutes_framed_realization :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ Ξ Ξ' : BC.LftCtx)
      (f_d : BC.FunDecl) (σ : BC.Subst) (αs : List Lifetime) (τs : List BC.Value)
      (saved Ω : Env) (Ω_s Ω_s' : BC.Env),
      D.WellFormed ∧
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α)) ∧
      (∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a)) ∧
      (∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a) ∧
      SubstFresh σ f_d Γ αs τs saved ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      (∀ τ ∈ τs, τ.WellFormed D Δ.toBC) ∧
      (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧
      (∀ τ ∈ τs, τ.Endable D Δ.toBC Γ) ∧
      (∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
        BC.Forgettable D Δ.toBC Γ ∅ false τ) ∧
      (∀ p ∈ Ω_s.bindings, p.2.ArityOk D) ∧
      Γ₀.frozen ⊆ Γ.live ∧
      Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) S [] Ω ∧
      Ω.toBC = substEnv σ Ω_s ∧
      (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport saved Ω.outFrames ∧
      BC.DirectReorg D f_d.tyVarCtx Ξ Ω_s Ξ' Ω_s' ∧
      ¬ ReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) Ω
        (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω_s') := by
  let source : BC.Env :=
    ⟨[("x", .lit (.val (.bool false))), ("opaque", .var "X")]⟩
  let target : BC.Env :=
    ⟨[("x", .symbolic ⟨0⟩ (.val (.bool false))), ("opaque", .var "X")]⟩
  have hsource : opaqueEnv.toBC = source := by
    simp [opaqueEnv, source, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
      Value.toBC, Literal.toBC]
  have hfresh : (⟨0⟩ : SymbolId) ∉ source.symbols := by
    simp [source, BC.Env.symbols, BC.Value.symbols]
  have haccess : BC.EnvAccess BC.LftCtx.empty source ⟨"x", []⟩ .mut
      (.lit (.val (.bool false))) ⟨0, []⟩ :=
    .base rfl rfl (.base rfl rfl rfl) rfl
  have hwrite : BC.EnvWrite source ⟨0, []⟩
      (.symbolic ⟨0⟩ (.val (.bool false))) target :=
    .base rfl (.base rfl rfl) rfl
  refine ⟨BC.DeclCtx.empty, opaqueΔ, BC.LftCtx.empty, BC.LftCtx.empty,
    BC.LftCtx.empty, BC.LftCtx.empty, callSignature [], callIdentity, [], [],
    opaqueEnv.outFrames, opaqueEnv, source, target,
    opaque_invariant.core.wellFormedAndLive.declsWf, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, call_var_frozen opaque_invariant,
    FrameTransport.refl _, .freshSymbolic hfresh haccess hwrite rfl, ?_⟩
  · simp [callSignature]
  · simp [callSignature]
  · intro a ha
    rfl
  · constructor
    · intro β β' hβ hβ' he
      exact he
    · simp [callSignature, BC.LftLive, BC.LftCtx.empty, opaqueEnv,
        Env.outFrames, Env.lifetimeSet, Env.bindings]
  · simp [callSignature]
  · simp
  · simp
  · simp
  · simp
  · simp [source, BC.Value.ArityOk]
  · simp [BC.LftCtx.empty]
  · rw [call_lift_empty]
    exact opaque_invariant
  · simpa [substEnv, source, BC.Value.subst, callIdentity] using hsource
  · rw [call_lift_empty]
    rintro ⟨Ω', hr, hi, he, hv, hframe⟩
    apply recovery_opaque_impossible hr hi
    simpa [substEnv, target, BC.Value.subst, callIdentity] using he

private theorem call_lift_sealed :
    liftContext sealedContext sealedContext callIdentity.applyLft = sealedContext := by
  apply BC.LftCtx.ext
  · simp [liftContext, BC.LftCtx.substLifetimes, sealedContext,
      callIdentity, BC.Subst.applyLft]
  · simp [liftContext, BC.LftCtx.substLifetimes, sealedContext,
      callIdentity, BC.Subst.applyLft]
  · simp [liftContext, BC.LftCtx.substLifetimes, sealedContext,
      callIdentity, BC.Subst.applyLft]

/-- Both conditional rules fail under every original local call premise.
The source signature binds the genuine frozen shared lifetime, so identity
substitution is fresh off the signature and the complete lifted context is exact. -/
theorem source_call_conditional_refutes_framed_realization (b : Bool) :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ Ξ Ξ' : BC.LftCtx)
      (f_d : BC.FunDecl) (σ : BC.Subst) (αs : List Lifetime) (τs : List BC.Value)
      (saved Ω : Env) (Ω_s Ω_s' : BC.Env),
      D.WellFormed ∧
      (∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α)) ∧
      (∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a)) ∧
      (∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a) ∧
      SubstFresh σ f_d Γ αs τs saved ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      (∀ τ ∈ τs, τ.WellFormed D Δ.toBC) ∧
      (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧
      (∀ τ ∈ τs, τ.Endable D Δ.toBC Γ) ∧
      (∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
        BC.Forgettable D Δ.toBC Γ ∅ false τ) ∧
      (∀ p ∈ Ω_s.bindings, p.2.ArityOk D) ∧
      Γ₀.frozen ⊆ Γ.live ∧
      Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) S [] Ω ∧
      Ω.toBC = substEnv σ Ω_s ∧
      (∀ p ∈ Ω.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport saved Ω.outFrames ∧
      BC.DirectReorg D f_d.tyVarCtx Ξ Ω_s Ξ' Ω_s' ∧
      BC.EnvAccess Ξ Ω_s ⟨"r", [.deref]⟩ .immut
        (.symbolic ⟨1⟩ (.val (.bool b))) ⟨0, [.deref]⟩ ∧
      ¬ ReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) Ω
        (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω_s') := by
  let τ := (reflectedFlagBorrow b).toBC
  let source : BC.Env := ⟨[("r", τ), ("opaque", .var "X")]⟩
  let target : BC.Env := ⟨[("r", .ifThenElse ⟨1⟩ τ τ), ("opaque", .var "X")]⟩
  have hsource : (sealedSource b).toBC = source := by
    simp [sealedSource, source, Env.toBC, Env.curFrame, Env.bindings,
      bindingsToBC, Value.toBC, τ]
  have hflag : BC.EnvAccess sealedContext source ⟨"r", [.deref]⟩ .immut
      (.symbolic ⟨1⟩ (.val (.bool b))) ⟨0, [.deref]⟩ := by
    simp only [source, τ, reflectedFlagBorrow, Value.toBC]
    exact .base rfl rfl
      (.derefSharedBorrow rfl rfl rfl (Or.inl rfl) (.base rfl rfl rfl)) rfl
  have haccess : BC.EnvAccess sealedContext source ⟨"r", []⟩ .mut τ ⟨0, []⟩ :=
    .base rfl rfl (.base rfl rfl rfl) rfl
  have hl : τ.AllValidLifetimes sealedContext := by
    simp [τ, reflectedFlagBorrow, Value.toBC, BC.Value.AllValidLifetimes,
      BC.LftLiveOpt, BC.LftLive, sealedContext]
  have hw : τ.WellFormed BC.DeclCtx.empty (callSignature [⟨"a"⟩]).tyVarCtx := by
    simp [τ, reflectedFlagBorrow, Value.toBC]
  have hwrite : BC.EnvWrite source ⟨0, []⟩ (.ifThenElse ⟨1⟩ τ τ) target :=
    .base rfl (.base rfl rfl) rfl
  have hstep : BC.DirectReorg BC.DeclCtx.empty (callSignature [⟨"a"⟩]).tyVarCtx
      sealedContext source sealedContext target := by
    cases b with
    | false => exact .addIfThenElseFalse hflag haccess (.refl rfl) hl hw hwrite rfl
    | true => exact .addIfThenElseTrue hflag haccess (.refl rfl) hl hw hwrite rfl
  refine ⟨BC.DeclCtx.empty, sealedTypes b, sealedContext, sealedContext,
    sealedContext, sealedContext, callSignature [⟨"a"⟩], callIdentity, [⟨"a"⟩], [],
    (sealedSource b).outFrames, sealedSource b, source, target,
    (sealed_source_invariant b).core.wellFormedAndLive.declsWf, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, call_var_frozen (sealed_source_invariant b),
    FrameTransport.refl _, hstep, hflag, ?_⟩
  · intro i α hi
    exact hi
  · simp [callSignature]
  · intro a ha
    rfl
  · constructor
    · intro β β' hβ hβ' he
      exact he
    · simp [callSignature, callIdentity, BC.Subst.applyLft, BC.LftLive, sealedContext,
        sealedSource, Env.outFrames, Env.lifetimeSet, Env.bindings]
  · simp [callSignature, sealedContext]
  · simp
  · simp
  · simp
  · simp
  · simp [source, τ, reflectedFlagBorrow, Value.toBC, BC.Value.ArityOk]
  · simp [sealedContext]
  · rw [call_lift_sealed]
    exact sealed_source_invariant b
  · simpa [substEnv, source, τ, reflectedFlagBorrow, Value.toBC, BC.Value.subst,
      callIdentity] using hsource
  · rw [call_lift_sealed]
    rintro ⟨Ω', hr, hi, he, hv, hframe⟩
    apply sealed_impossible b hr hi
    simpa [substEnv, target, τ, reflectedFlagBorrow, Value.toBC, BC.Value.subst,
      callIdentity] using he

end BorrowCheck.LLBCA.Call

end
