module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedRuntimeReorganization

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Source-body transport obligations. Checking maps are produced by transport;
    no runtime body execution is assumed. -/
structure SourceTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ : BC.LftCtx)
    (f_d : BC.FunDecl) (σ : BC.Subst) (saved : Env) : Prop where
  /-- Produced from the actual declaration's symbol-free initial environment/body. -/
  entry : ∀ (ν₀ : SymbolId → SymbolId) (runtimeEntry : Env)
      (callerContinuation : Finset SymbolId),
    PreparedSourceNamespace
      ((sourceEntryImportedSymbols f_d σ saved runtimeEntry callerContinuation).image ν₀)
      ((blockSymbols f_d.body ∪ f_d.output.symbols).image ν₀) f_d.env
  morph : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft)
  operand : ∀ (ν : SymbolId → SymbolId) (imported protectedSymbols : Finset SymbolId)
      Ξ Ω Ω' Ω_a op τ,
    Function.Injective ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    operandSymbols op ⊆ protectedSymbols.image ν →
    PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EvalOp D f_d.tyVarCtx Ξ Ω op τ Ω' →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ.toBC) →
    BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ Ω) →
    ∃ τ_a Ω_a',
    BC.EvalOp D Δ.toBC (liftContext Γ Ξ σ.applyLft) Ω_a
      (instantiateOperandWithSymbols ν σ op) τ_a Ω_a' ∧
    BC.Value.LayoutEquivalent D τ_a (instantiateValueWithSymbols ν σ τ) ∧
    BC.Env.LayoutEquivalent D Ω_a' (instantiateEnvWithSymbols ν σ Ω') ∧
    τ_a.WellFormedV D Δ.toBC ∧
    (∀ p ∈ Ω_a'.bindings, p.2.WellFormedV D Δ.toBC) ∧
    τ.WellFormedV D f_d.tyVarCtx ∧
    (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
    PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν ∪ τ.symbols) Ω'
  statement : ∀ (ν : SymbolId → SymbolId) (imported protectedSymbols : Finset SymbolId)
      Ξ Ω Ω_a s Out,
    Function.Injective ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    statementSymbols s ⊆ protectedSymbols.image ν →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ.toBC) →
    BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ Ω) →
    ∃ (ρ : SymbolId → SymbolId) (Out' : Set BC.Outcome),
      PreparedCheckingMap (imported.image ν) (Ω.symbols ∪ protectedSymbols.image ν) ρ ∧
      (∃ Out_r, BC.EvalStmt D f_d.tyVarCtx Ξ (Ω.substSymbols ρ)
        (statementWithSymbols ρ s) Out_r ∧
        ∀ o_r ∈ Out_r, ∃ o₀ ∈ Out,
          BC.Outcome.LayoutEquivalent D o_r (outcomeWithSymbols ρ o₀)) ∧
      BC.EvalStmt D Δ.toBC (liftContext Γ Ξ σ.applyLft)
        Ω_a
        (instantiateStatementWithSymbols ν σ (statementWithSymbols ρ s)) Out' ∧
      ∀ o ∈ Out',
        SourceOutcomeWithSymbols D f_d Γ σ ν ρ
          (imported.image ν) (protectedSymbols.image ν) Out o
  subtype : ∀ (ν : SymbolId → SymbolId) (imported protectedSymbols : Finset SymbolId) Ξ Ω Ω' Ω_a,
    Function.Injective ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' → (∀ p ∈ Ω'.bindings, p.2.LCv []) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ.toBC) →
    BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ Ω) →
    ∃ ρ : SymbolId → SymbolId,
      PreparedCheckingMap (imported.image ν) (Ω.symbols ∪ protectedSymbols.image ν) ρ ∧
      BC.EnvSubtype D f_d.tyVarCtx Ξ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) ∧
      BC.EnvSubtype D Δ.toBC (liftContext Γ Ξ σ.applyLft)
        Ω_a
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) ∧
      PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) (Ω'.substSymbols ρ)
  context : ∀ Ξ Ξ',
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
    (liftContext Γ Ξ σ.applyLft).Le (liftContext Γ Ξ' σ.applyLft)
  valid : ∀ ν Ξ Ω, Function.Injective ν → BC.Env.AllValidLifetimes Ξ Ω →
    BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft)
      (instantiateEnvWithSymbols ν σ Ω)
  /-- Runtime realization is needed only for symbol-free declaration syntax;
      fixed physical caller identities remain in the finite imported support. -/
  reorg : ∀ (ν₀ ν : SymbolId → SymbolId) (imported protectedSymbols : Finset SymbolId)
      Ξ Ξ' Ω_s Ω_s' E,
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    protectedSymbols = ∅ →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E →
    BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (instantiateEnvWithSymbols ν₀ σ Ω_s) →
    (∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransport saved E.outFrames →
    BC.Reorg D f_d.tyVarCtx Ξ Ω_s Ξ' Ω_s' →
    ∃ ρ : SymbolId → SymbolId,
      PreparedCheckingMap (imported.image ν₀) (Ω_s.symbols ∪ protectedSymbols.image ν₀) ρ ∧
      BC.Reorg D f_d.tyVarCtx Ξ (Ω_s.substSymbols ρ) Ξ' (Ω_s'.substSymbols ρ) ∧
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft)
        (instantiateEnvWithSymbols ν₀ σ (Ω_s.substSymbols ρ))
        (liftContext Γ Ξ' σ.applyLft)
        (instantiateEnvWithSymbols ν₀ σ (Ω_s'.substSymbols ρ)) ∧
      (∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
          (liftContext Γ Ξ' σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a'
          (instantiateEnvWithSymbols ν₀ σ (Ω_s'.substSymbols ρ)) ∧
        PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
          (liftContext Γ Ξ' σ.applyLft) Ω_a' ν₀ (imported ∪ protectedSymbols)) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω_s'.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀)
        (Ω_s'.substSymbols ρ)
  /-- The type arguments of the instantiation are symbol free (they come from
      symbol-free source code or from function-pointer values). -/
  argsSymbolFree : ∀ a, (σ.applyTy a).symbols = ∅
  /-- The type arguments of the instantiation are closed (they are well formed
      in the caller), so the instantiation commutes with opening binders. -/
  closed : ∀ a, (σ.ty a).ClosedIn []

private theorem operandSymbols_empty (op : BC.Operand) : operandSymbols op = ∅ := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandSymbols op = ∅)
    (motive_2 := fun ops => ops.foldl (fun acc op => acc ∪ operandSymbols op) ∅ = ∅)
  case move => intro p; simp only [operandSymbols]
  case copy => intro p; simp only [operandSymbols]
  case lit => intro lv; simp only [operandSymbols]
  case tuple => intro ops ih; simpa only [operandSymbols] using ih
  case cons => intro T n αs τs ops ih; simpa only [operandSymbols] using ih
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simpa only [List.foldl_cons, ih, Finset.union_empty] using ihs

private theorem rvalueSymbols_eq (rv : BC.Rvalue) : rvalueSymbols rv = rv.symbols := by
  cases rv with
  | op op | unOp u op | new op => exact operandSymbols_empty op
  | mutBorrow p | shrBorrow p | resBorrow p | fnPtr p => rfl
  | binOp o a b =>
      simp only [rvalueSymbols, operandSymbols_empty, Finset.union_empty, BC.Rvalue.symbols]

mutual
private theorem statementSymbols_eq (s : BC.Statement) :
    statementSymbols s = BC.Statement.symbols s := by
  cases s with
  | assign p rv => exact rvalueSymbols_eq rv
  | abort | free p | «return» | «break» n | «continue» n | nop => rfl
  | callPtr p op αs ops =>
      have hempty : ops.foldl (fun acc op => acc ∪ operandSymbols op) ∅ = ∅ := by
        induction ops with
        | nil => rfl
        | cons op ops ih =>
            simpa only [List.foldl_cons, operandSymbols_empty, Finset.union_empty] using ih
      rw [statementSymbols, BC.Statement.symbols, operandSymbols_empty, hempty,
        Finset.union_empty]
  | call p f αs τs ops =>
      have hempty : ops.foldl (fun acc op => acc ∪ operandSymbols op) ∅ = ∅ := by
        induction ops with
        | nil => rfl
        | cons op ops ih =>
            simpa only [List.foldl_cons, operandSymbols_empty, Finset.union_empty] using ih
      simp only [statementSymbols, BC.Statement.symbols, hempty, Finset.union_empty]
  | switch p bs fallback =>
      rw [statementSymbols, BC.Statement.symbols,
        literalBranchSymbols_eq bs, fallbackSymbols_eq fallback]
  | «match» p bs => exact constructorBranchSymbols_eq bs
  | loop b => exact blockSymbols_eq b
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

private theorem blockSymbols_eq (b : BC.Block) : blockSymbols b = BC.Block.symbols b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [blockSymbols, BC.Block.symbols, statementSymbols_eq s, blockSymbols_eq b]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem literalBranchSymbols_eq (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    literalBranchSymbols bs = BC.Statement.symbolsLitBranches bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchSymbols, BC.Statement.symbolsLitBranches]
      congr
      funext k
      exact blockSymbols_eq (get k.1 k.2)
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem constructorBranchSymbols_eq (bs : BC.PartialMap Nat BC.Block) :
    constructorBranchSymbols bs = BC.Statement.symbolsCtorBranches bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchSymbols, BC.Statement.symbolsCtorBranches]
      congr
      funext k
      exact blockSymbols_eq (get k.1 k.2)
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallbackSymbols_eq (fallback : Option BC.Block) :
    fallbackSymbols fallback = BC.Statement.symbolsFallback fallback := by
  cases fallback with
  | none => rfl
  | some b => exact blockSymbols_eq b
termination_by BC.Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

theorem callee_source_symbols_empty {D : BC.DeclCtx} {f_d : BC.FunDecl}
    (hwf : f_d.WellFormed D) : blockSymbols f_d.body ∪ f_d.output.symbols = ∅ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsignature, hbody⟩ := hwf
  rw [blockSymbols_eq, hbody,
    hsignature _ (List.mem_append_right _ (List.mem_singleton_self _)), Finset.union_empty]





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
    (hτsym : ∀ τ ∈ τs, τ.symbols = ∅)
    (hlLive : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ)
    (hmove : ∀ j τ, τs[j]? = some τ → f_d.moveClause j = true → τ.isMoveable D Δ.toBC)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hcallτ : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true →
      τ.Callable D Δ.toBC Γ)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live) :
    SourceTransport D Δ Γ₀ Γ f_d σ saved := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  -- Missing: the instantiation transports of the callee's evaluation (`evalRv_subst`,
  -- `evalStmt_subst`, `callee_allValid_subst`, `callee_callable_subst`, …; the old proof in
  -- commit 08131f3d, ≈370 lines, builds every field from them), deleted with the port and
  -- to be re-proved for the open-binders rules (in particular `Rv-FnPtr`/`Eval-CallPtr`).
  sorry

end BorrowCheck.LLBCA.Call
