module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReorg
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proved interfaces to the existing source-body transports. The only
runtime interface selects actual reorganization executions, not body runs. -/
structure SourceTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ : BC.LftCtx)
    (f_d : BC.FunDecl) (σ : BC.Subst) (saved : Env) : Prop where
  morph : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft)
  operand : ∀ Ξ Ω Ω' op τ,
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EvalOp D f_d.tyVarCtx Ξ Ω op τ Ω' →
    BC.EvalOp D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (op.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
    τ.WellFormed D f_d.tyVarCtx ∧
    ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx
  statement : ∀ Ξ Ω s Out,
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    ∃ Out', BC.EvalStmt D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (s.subst σ) Out' ∧ ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o
  subtype : ∀ Ξ Ω Ω',
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' →
    BC.EnvSubtype D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) (substEnv σ Ω')
  context : ∀ Ξ Ξ',
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
    (liftContext Γ Ξ σ.applyLft).Le (liftContext Γ Ξ' σ.applyLft)
  valid : ∀ Ξ Ω, BC.Env.AllValidLifetimes Ξ Ω →
    BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
  reorg : ∀ Ξ Ξ' Ω_s Ω_s' E,
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E →
    E.toBC = substEnv σ Ω_s →
    (∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransport saved E.outFrames →
    BC.Reorg D f_d.tyVarCtx Ξ Ω_s Ξ' Ω_s' →
    ReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω_s') ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      ∀ p ∈ Ω_s'.bindings, p.2.WellFormed D f_d.tyVarCtx

/-- Build every interface from the actual CALL clauses and freshness.
No runtime statement/block witness is an input to this construction. -/
theorem callee_sourceTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env}
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hlenτ : f_d.typeVars.length = τs.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ ∅)
    (hmove : ∀ j τ, τs[j]? = some τ → f_d.moveClause j = true → τ.isMoveable D Δ.toBC)
    (hf : ∀ j τ inside, τs[j]? = some τ → f_d.forgetClause j = some inside →
      BC.Forgettable D Δ.toBC Γ ∅ inside τ)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hciSaved : ∀ p ∈ saved.bindings, p.2.ConsIndexed) :
    SourceTransport D Δ Γ₀ Γ f_d σ saved := by
  have hsourceLive (Ξ : BC.LftCtx)
      (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) :
      ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α :=
    fun α ha => Ξ.frozenLive (hs α ha)
  have hm (Ξ : BC.LftCtx) (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) :=
    liftContext_source_morphism hσlft hfresh (hsourceLive Ξ hs)
  have hwv (τ : BC.Value) (hτ : τ.WellFormed D f_d.tyVarCtx) :
      (τ.subst σ).WellFormed D Δ.toBC :=
    callee_wellFormed_subst hD hwf.2.1 hlenτ.symm hσty hw hτ
  have hlv (Ξ : BC.LftCtx) (τ : BC.Value) (hτ : τ.AllValidLifetimes Ξ) :
      (τ.subst σ).AllValidLifetimes (liftContext Γ Ξ σ.applyLft) :=
    callee_allValid_subst hσty hfallback hl hτ
  have hop : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (op : BC.Operand) (τ : BC.Value),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
      BC.EvalOp D f_d.tyVarCtx Ξ Ω op τ Ω' →
      BC.EvalOp D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (op.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
      τ.WellFormed D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx := by
    intro Ξ Ω Ω' op τ hs hwΩ he
    exact evalOp_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
      hwv (hlv Ξ) (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ υ' hc => callee_copy_subst hc) he hwΩ
  have hrv : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (rv : BC.Rvalue) (τ : BC.Value),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
      BC.EvalRv D f_d.tyVarCtx Ξ Ω rv τ Ω' →
      BC.EvalRv D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (rv.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
      τ.WellFormed D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx := by
    intro Ξ Ω Ω' rv τ hs hwΩ he
    exact evalRv_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
      hwv (hlv Ξ) (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ υ' hc => callee_copy_subst hc) he hwΩ
  have hforget : ∀ (Ξ : BC.LftCtx) (τ : BC.Value) (inside : Bool),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      τ.ArityOk D → BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside τ →
      BC.Forgettable D Δ.toBC (liftContext Γ Ξ σ.applyLft) ∅ inside (τ.subst σ) := by
    intro Ξ τ inside hs ha hf'
    simpa only [Finset.image_empty] using
      forgettable_subst hD f_d.typeVars.toFinset (hm Ξ hs) (type_variable_forget_support f_d)
        (callee_type_variable_forgettable hD hσty hw hl hf
          (fun _ hc => liftContext_caller_constraint hc)) ha hf'
  have hcall : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (g : String)
      (βs : List Lifetime) (υs : List BC.Value) (ops : List BC.Operand) (Out : Set BC.Outcome),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.call p g βs υs ops) Out →
      ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
        BC.EvalStmt D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
          (.call p g (βs.map σ.applyLft) (υs.map (BC.Value.subst σ))
            (ops.map (BC.Operand.subst σ)))
          {.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')} ∧
        ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx := by
    intro Ξ Ω p g βs υs ops Out hs hwΩ he
    apply evalCall_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
      hwv (hlv Ξ) (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ υ' hc => callee_copy_subst hc) ?_ ?_ ?_ he hwΩ
    · intro a b ha hb hsub
      simpa only [Finset.image_empty] using
        callee_subtype_subst hD hσlft hσty hfresh (hsourceLive Ξ hs)
          hw hl hf ha.arityOk hb.arityOk hsub
    · intro a inside ha hf'
      exact hforget Ξ a inside hs ha.arityOk hf'
    · intro a ha he
      simpa only [Finset.image_empty] using
        callee_endable_subst hD hσlft hσty hfallback hfresh hs (endable_empty Ξ)
          hw hl heargs hf ha.arityOk he
  have hsub : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
      BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' →
      BC.EnvSubtype D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) (substEnv σ Ω') := by
    intro Ξ Ω Ω' hs hwΩ he
    exact envSubtype_subst hD f_d.typeVars.toFinset (hm Ξ hs)
      (type_variable_forget_support f_d)
      (callee_type_variable_forgettable hD hσty hw hl hf
        (fun _ hc => liftContext_caller_constraint hc))
      (fun p hp => (hwΩ p hp).arityOk) he
  have hle : ∀ Ξ Ξ' : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
      (liftContext Γ Ξ σ.applyLft).Le (liftContext Γ Ξ' σ.applyLft) := by
    intro Ξ Ξ' hs he
    exact liftContext_le hσlft hfresh (fun α ha => Ξ'.frozenLive (he.2.1 α (hs α ha))) he
  have hvalid : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env), BC.Env.AllValidLifetimes Ξ Ω →
      BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) := by
    intro Ξ Ω hv p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hlv Ξ q.2 (hv q hq)
  refine ⟨hm, hop, ?_, hsub, hle, hvalid, ?_⟩
  · intro Ξ Ω s Out he hs hwΩ
    exact callee_evalStmt_subst hD hm hop hrv hcall hforget hsub hle hvalid
      (fun Ξ Ξ' Ω Ω' hs hwΩ he =>
        callee_reorg_preserving_source hD hσlft hσty hfallback hfresh hs hw hl heargs hf hwΩ he)
      he hs hwΩ
  · intro Ξ Ξ' Ω_s Ω_s' E hs hwΩ hi hb hv hframe he
    exact callee_reorg_realization hD hσlft hσty hfallback hfresh hs hw hl heargs hf
      hwΩ hΓ₀ hi hb hv hframe hciSaved he

end BorrowCheck.LLBCA.Call
