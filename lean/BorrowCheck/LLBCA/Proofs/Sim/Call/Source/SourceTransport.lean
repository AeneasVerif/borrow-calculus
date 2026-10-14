module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReorg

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

private theorem substSymbols_allValid_iff (ν : SymbolId → SymbolId) (Ξ : BC.LftCtx)
    (τ : BC.Value) {A : List Nat} :
    (τ.substSymbols ν).AllValidLifetimes Ξ A ↔ τ.AllValidLifetimes Ξ A := by
  revert A
  apply BC.Value.rec
    (motive_1 := fun τ => ∀ A,
      (τ.substSymbols ν).AllValidLifetimes Ξ A ↔ τ.AllValidLifetimes Ξ A)
    (motive_2 := fun τs => ∀ A,
      BC.Values.AllValidLifetimes Ξ (τs.map (BC.Value.substSymbols ν)) A ↔
        BC.Values.AllValidLifetimes Ξ τs A)
  case lit | var | bot | symbolic =>
    intros; simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes]
  case tuple =>
    intro τs ih A
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ih A
  case fnPtr =>
    intro n cs τs τ ihs ih A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihs, ih]
  case mutBorrow =>
    intro α τp τc ihp ihc A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case resBorrow =>
    intro α τp β τf ihp ihf A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihf]
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihc, ihf]
  case box =>
    intro τ ih A
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ih A
  case adt =>
    intro T αs τs ih A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case cons =>
    intro T n τs υs iht ihv A
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ihv A
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih₀, ih₁]
  case nil => intro _; rfl
  case cons =>
    intro τ τs ih ihs A
    simp only [List.map_cons, BC.Values.AllValidLifetimes, ih, ihs]

private theorem instantiate_allValid_iff (ν : SymbolId → SymbolId) (σ : BC.Subst)
    (Ξ : BC.LftCtx) (τ : BC.Value) {A : List Nat} :
    (instantiateValueWithSymbols ν σ τ).AllValidLifetimes Ξ A ↔
      (τ.subst σ).AllValidLifetimes Ξ A := by
  have hlft : ∀ σ : BC.Subst, σ.applyLft = σ.lft := by
    intro σ
    funext α
    simp only [BC.Subst.applyLft]
  revert A
  revert σ
  apply BC.Value.rec
    (motive_1 := fun τ => ∀ (σ : BC.Subst) A,
      (instantiateValueWithSymbols ν σ τ).AllValidLifetimes Ξ A ↔
        (τ.subst σ).AllValidLifetimes Ξ A)
    (motive_2 := fun τs => ∀ (σ : BC.Subst) A,
      BC.Values.AllValidLifetimes Ξ (τs.map (instantiateValueWithSymbols ν σ)) A ↔
        BC.Values.AllValidLifetimes Ξ (τs.map (BC.Value.subst σ)) A)
  case lit | bot | symbolic =>
    intros; simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes]
  case var =>
    intro a σ A
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Subst.applyTy] using
      substSymbols_allValid_iff ν Ξ (σ.applyTy a) (A := A)
  case tuple =>
    intro τs ih σ A
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes] using
      ih σ A
  case fnPtr =>
    intro n cs τs τ ihs ih σ A
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ihs σ.shift, ih σ.shift]
  case mutBorrow =>
    intro α τp τc ihp ihc σ A
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ihp σ, ihc σ]
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih σ A
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ih σ]
  case resBorrow =>
    intro α τp β τf ihp ihf σ A
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ihp σ, ihf σ]
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf σ A
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ihp σ, ihc σ, ihf σ]
  case box =>
    intro τ ih σ A
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes] using
      ih σ A
  case adt =>
    intro T αs τs ih σ A
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ih σ]
  case cons =>
    intro T n τs υs iht ihv σ A
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes] using
      ihv σ A
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ σ A
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      ih₀ σ, ih₁ σ]
  case nil => intro _ _; rfl
  case cons =>
    intro τ τs ih ihs σ A
    simp only [List.map_cons, BC.Values.AllValidLifetimes, ih σ, ihs σ]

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
  have hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ := fun τ hτ => (hlLive τ hτ).allValid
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
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalOp D f_d.tyVarCtx Ξ Ω op τ Ω' →
      BC.EvalOp D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (op.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
      τ.WellFormedV D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro Ξ Ω Ω' op τ hs hwΩ he
    exact evalOp_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
      hwv (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ υ' hc => callee_copy_subst hc) he hwΩ
  have hforget : ∀ (Ξ : BC.LftCtx) (τ : BC.Value) (inside : Bool),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      τ.ArityOk D → BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside τ →
      BC.Forgettable D Δ.toBC (liftContext Γ Ξ σ.applyLft) ∅ inside (τ.subst σ) := by
    intro Ξ τ inside hs ha hf'
    simpa only [Finset.image_empty] using
      forgettable_subst hD f_d.typeVars.toFinset (hm Ξ hs) (type_variable_forget_support f_d)
        (callee_type_variable_forgettable hD hσty hw hl hf
          (fun _ hc => liftContext_caller_constraint hc))
        (callee_type_variable_wellFormed hσty hw) ha hf'
  have hcallHook : ∀ (Ξ : BC.LftCtx) (a : BC.Value), a.Callable D f_d.tyVarCtx Ξ →
      (a.subst σ).Callable D Δ.toBC (liftContext Γ Ξ σ.applyLft) := by
    intro Ξ a ha
    exact callee_callable_subst hσty hcallτ
      (fun α hα => (liftContext_live _ _ _ _).mpr (Or.inl hα))
      (fun α hα => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, hα, rfl⟩)) ha
  have hrv : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (rv : BC.Rvalue) (τ : BC.Value),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalRv D f_d.tyVarCtx Ξ Ω rv τ Ω' →
      BC.EvalRv D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (rv.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
      τ.WellFormedV D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro Ξ Ω Ω' rv τ hs hwΩ he
    exact evalRv_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
      hwv (hlv Ξ) (fun υ hu => callee_allLive_subst hσty hfallback hlLive hu)
      (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ υ' hc => callee_copy_subst hc)
      (fun υ υ' hu hu' hss =>
        sharedSubtype_subst hD f_d.typeVars.toFinset (hm Ξ hs)
          (type_variable_forget_support f_d)
          (callee_type_variable_forgettable hD hσty hw hl hf
            (fun _ hc => liftContext_caller_constraint hc))
          (callee_type_variable_wellFormed hσty hw) hu hu' hss)
      (fun a inside ha hf' => hforget Ξ a inside hs ha.arityOk hf')
      (fun a _ ha => hcallHook Ξ a ha) he hwΩ
  have hcall : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (g : String)
      (βs : List Lifetime) (υs : List BC.Value) (ops : List BC.Operand) (Out : Set BC.Outcome),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.call p g βs υs ops) Out →
      ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
        BC.EvalStmt D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
          (.call p g (βs.map σ.applyLft) (υs.map (BC.Value.subst σ))
            (ops.map (BC.Operand.subst σ)))
          {.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')} ∧
        ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro Ξ Ω p g βs υs ops Out hs hwΩ he
    apply evalCall_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
      hwv (fun υ hu => callee_allLive_subst hσty hfallback hlLive hu)
      (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ υ' hc => callee_copy_subst hc) ?_ ?_ ?_ he hwΩ
    · intro a b ha hb hsub
      simpa only [Finset.image_empty] using
        callee_subtype_subst hD hσlft hσty hfresh (hsourceLive Ξ hs)
          hw hl hf ha.arityOk hb.arityOk hsub
    · intro a inside ha hf'
      exact hforget Ξ a inside hs ha.arityOk hf'
    · intro a ha
      exact hcallHook Ξ a ha
  have hσlc : ∀ a, (σ.applyTy a).LC [] := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ha
      exact (hw _ (List.mem_of_getElem?
        (hσty j a (List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩)))).1
    · rw [hfallback a ha]
      trivial
  have hcallPtr : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (o : BC.Operand)
      (βs : List (Option Lifetime)) (ops : List BC.Operand) (Out : Set BC.Outcome),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.callPtr p o βs ops) Out →
      ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
        BC.EvalStmt D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
          (.callPtr p (o.subst σ) (βs.map (Option.map σ.applyLft))
            (ops.map (BC.Operand.subst σ)))
          {.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')} ∧
        ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro Ξ Ω p o βs ops Out hs hwΩ he
    apply evalCallPtr_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
      hwv (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ υ' hc => callee_copy_subst hc) ?_ ?_ ?_ hσlc he hwΩ
    · intro a b ha hb hsub
      simpa only [Finset.image_empty] using
        callee_subtype_subst hD hσlft hσty hfresh (hsourceLive Ξ hs)
          hw hl hf ha.arityOk hb.arityOk hsub
    · intro a inside ha hf'
      exact hforget Ξ a inside hs ha.arityOk hf'
    · intro a ha
      exact hcallHook Ξ a ha
  have hsub : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' →
      BC.EnvSubtype D Δ.toBC (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) (substEnv σ Ω') := by
    intro Ξ Ω Ω' hs hwΩ he
    exact envSubtype_subst hD f_d.typeVars.toFinset (hm Ξ hs)
      (type_variable_forget_support f_d)
      (callee_type_variable_forgettable hD hσty hw hl hf
        (fun _ hc => liftContext_caller_constraint hc))
      (callee_type_variable_wellFormed hσty hw)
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
  have hargsSym : ∀ a, (σ.applyTy a).symbols = ∅ := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ha
      exact hτsym _ (List.mem_of_getElem? (hσty j a (List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩)))
    · rw [hfallback a ha]
      simp only [BC.Value.symbols]
  refine ⟨?_, hm, ?_, ?_, ?_, hle, ?_, ?_, hargsSym⟩
  · intro ν₀ runtimeEntry callerContinuation
    obtain ⟨hinputs, hbody⟩ :
        (∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.symbols = ∅) ∧
        BC.Block.symbols f_d.body = ∅ := by
      exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hout : f_d.output.symbols = ∅ := hinputs _ (by simp)
    have henv : f_d.env.symbols = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain hs | ⟨p, hp, hs⟩ := (mem_foldl_union
        (fun p : String × BC.Value => p.2.symbols) f_d.env.bindings ∅ s).mp hs
      · exact Finset.notMem_empty s hs
      · simp only [BC.FunDecl.env, List.mem_append, List.mem_map,
          List.mem_reverse, List.mem_singleton] at hp
        rcases hp with (⟨q, hq, rfl⟩ | hp) | rfl
        · simp only [BC.Value.symbols, Finset.notMem_empty] at hs
        · have he := hinputs p.2 (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
          simp only [he, Finset.notMem_empty] at hs
        · simp only [BC.Value.symbols, Finset.notMem_empty] at hs
    simp only [PreparedSourceNamespace, henv, blockSymbols_eq, hbody, hout,
      Finset.union_empty, Finset.image_empty, Finset.disjoint_empty_left]
  · intro ν imported protectedSymbols Ξ Ω Ω' Ω_a op τ hν himport hprotected hprepared hs hwΩ he
      hwa hr
    obtain ⟨hraw, hτ, hwΩ'⟩ := hop Ξ Ω Ω' op τ hs hwΩ he
    obtain ⟨η, hη⟩ := exists_callerImage_permutation saved hν hfallback
    obtain ⟨τ_a, Ω_a', he', hτa, hΩa, hwτa, hwΩa⟩ :=
      evalOp_instantiateWithSymbols_layout ν σ η hη hD (hm Ξ hs)
        (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
        hwv (fun υ hu => callee_moveable_subst hσty hmove hu)
        (fun υ υ' hc => callee_copy_subst hc) he hwΩ Ω_a hwa hr
    exact ⟨τ_a, Ω_a', he', hτa, hΩa, hwτa, hwΩa, hτ, hwΩ',
      evalOp_prepared hprepared he⟩
  · intro ν imported protectedSymbols Ξ Ω Ω_a s Out hν himport hprotected hprotectedEmpty
      hprepared he hs hwΩ hwa hr
    have hsymS : statementSymbols s = ∅ := by
      subst hprotectedEmpty
      simpa only [Finset.image_empty, Finset.subset_empty] using hprotected
    have hrefl : BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω := by
      apply List.forall₂_same.mpr
      intro p hp
      exact ⟨rfl, BC.Subtype.refl' p.2⟩
    obtain ⟨ρ, hρ, hrename, hfix, hprepared₀⟩ :=
      envSubtype_prepare hD hprepared hwΩ (fun p hp => (hwΩ p hp).1) hrefl
    have hpreparedEnd (E : BC.Env) :
        PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν)
          (E.substSymbols ρ) := by
      apply Finset.disjoint_left.mpr
      intro a ha hf
      obtain ha | ha := Finset.mem_union.mp ha
      · rw [BC.Env.symbols_substSymbols] at ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        exact hρ.2.2 b hf
      · exact Finset.disjoint_left.mp hprepared (Finset.mem_union_right Ω.symbols ha) hf
    have hrρ : BC.Env.LayoutEquivalent D Ω_a
        (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ)) := by
      simpa only [hfix] using hr
    obtain ⟨η, hη⟩ := exists_callerImage_permutation saved hν hfallback
    have himages (a : String) : (σ.applyTy a).symbols ⊆ imported := by
      intro symbol hsymbol
      by_cases ha : a ∈ f_d.typeVars
      · apply himport
        apply Finset.mem_union_right
        exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ symbol).mpr
          (Or.inr ⟨a, ha, hsymbol⟩)
      · simp only [hfallback a ha, BC.Value.symbols, Finset.notMem_empty] at hsymbol
    have havoid : ∀ symbol a, ρ symbol ∉ ((σ.applyTy a).substSymbols ν).symbols := by
      intro symbol a hmem
      rw [BC.Value.symbols_substSymbols] at hmem
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
      exact hρ.2.2 symbol (heq ▸ Finset.mem_image.mpr ⟨t, himages a ht, rfl⟩)
    have hfixS : statementWithSymbols ρ s = s :=
      checking_statement_fixed ρ s
        (fun a ha => hρ.2.1 a (Finset.mem_union_right _ (hprotected ha)))
    have hrawCall (Ξ₀ : BC.LftCtx) (hs₀ : ∀ α ∈ f_d.lifetimes, α ∈ Ξ₀.frozen)
        {E E' p f αs τs ops}
        (hwE : ∀ q ∈ E.bindings, q.2.WellFormedV D f_d.tyVarCtx)
        (hE : BC.EvalStmt D f_d.tyVarCtx Ξ₀ E (.call p f αs τs ops)
          {.abort, .state .unit Ξ₀ E'}) :
        BC.EvalStmt D Δ.toBC (liftContext Γ Ξ₀ σ.applyLft) (substEnv σ E)
          (.call p f (αs.map σ.applyLft) (τs.map (BC.Value.subst σ))
            (ops.map (BC.Operand.subst σ)))
          {.abort, .state .unit (liftContext Γ Ξ₀ σ.applyLft) (substEnv σ E')} := by
      obtain ⟨E'', hOutE, htarget, hwE'⟩ := hcall Ξ₀ E p f αs τs ops _ hs₀ hwE hE
      have heq : E' = E'' := abort_state_pair_env_eq hOutE
      subst E''
      exact htarget
    have hrawCallPtr (Ξ₀ : BC.LftCtx) (hs₀ : ∀ α ∈ f_d.lifetimes, α ∈ Ξ₀.frozen)
        {E E' p o βs ops}
        (hwE : ∀ q ∈ E.bindings, q.2.WellFormedV D f_d.tyVarCtx)
        (hE : BC.EvalStmt D f_d.tyVarCtx Ξ₀ E (.callPtr p o βs ops)
          {.abort, .state .unit Ξ₀ E'}) :
        BC.EvalStmt D Δ.toBC (liftContext Γ Ξ₀ σ.applyLft) (substEnv σ E)
          (.callPtr p (o.subst σ) (βs.map (Option.map σ.applyLft))
            (ops.map (BC.Operand.subst σ)))
          {.abort, .state .unit (liftContext Γ Ξ₀ σ.applyLft) (substEnv σ E')} := by
      obtain ⟨E'', hOutE, htarget, hwE'⟩ := hcallPtr Ξ₀ E p o βs ops _ hs₀ hwE hE
      have heq : E' = E'' := abort_state_pair_env_eq hOutE
      subst E''
      exact htarget
    have hreorgMapped (Ξ₀ Ξ₁ : BC.LftCtx) (E E' : BC.Env)
        (hs₀ : ∀ α ∈ f_d.lifetimes, α ∈ Ξ₀.frozen)
        (hwE : ∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx)
        (hE : BC.Reorg D f_d.tyVarCtx Ξ₀ E Ξ₁ E') :
        BC.Reorg D Δ.toBC (liftContext Γ Ξ₀ σ.applyLft)
          (instantiateEnvWithSymbols ν σ (E.substSymbols ρ))
          (liftContext Γ Ξ₁ σ.applyLft)
          (instantiateEnvWithSymbols ν σ (E'.substSymbols ρ)) :=
      callee_reorg_instantiateRenamed ν ρ η hη hρ.1 havoid hD hwv
        hσlft hσty hfallback hfresh hs₀ hw hl heargs hf hwE hE
    have hsubMapped (Ξ₀ : BC.LftCtx) (E E' : BC.Env)
        (hs₀ : ∀ α ∈ f_d.lifetimes, α ∈ Ξ₀.frozen)
        (hwE : ∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx)
        (hE : BC.EnvSubtype D f_d.tyVarCtx Ξ₀ E E') (hc' : ∀ p ∈ E'.bindings, p.2.LCv []) :
        BC.EnvSubtype D Δ.toBC (liftContext Γ Ξ₀ σ.applyLft)
          (instantiateEnvWithSymbols ν σ (E.substSymbols ρ))
          (instantiateEnvWithSymbols ν σ (E'.substSymbols ρ)) :=
      envSubtype_instantiateRenamed ν ρ σ η hη hD hwv
        (fun F F' hwF hF => hsub Ξ₀ F F' hs₀ hwF hF) hwE hE hc'
    have hvalidMapped (Ξ₀ : BC.LftCtx) (E : BC.Env) (hv : BC.Env.AllValidLifetimes Ξ₀ E) :
        BC.Env.AllValidLifetimes (liftContext Γ Ξ₀ σ.applyLft)
          (instantiateEnvWithSymbols ν σ (E.substSymbols ρ)) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact (instantiate_allValid_iff ν σ _ _).mpr
        (hlv Ξ₀ _ ((allValidLifetimes_substSymbols ρ Ξ₀ r.2).mpr (hv r hr)))
    have M_a := instantiatedCheckingBodyMap (f_d := f_d)
      (fun Ξ₀ => liftContext Γ Ξ₀ σ.applyLft) ν ρ σ η hD hρ.1 hη havoid hargsSym hwv hm
      (fun Ξ₀ hs₀ α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
      (fun Ξ₀ hs₀ {E E' rv τ} hwE hE => (hrv Ξ₀ E E' rv τ hs₀ hwE hE).1)
      hrawCall hrawCallPtr
      (fun Ξ₀ hs₀ v inside hv hf' => hforget Ξ₀ v inside hs₀ hv.arityOk hf')
      hreorgMapped hsubMapped hle hvalidMapped
    have M_r := renamedCheckingBodyMap (f_d := f_d) ρ hD hρ.1
    obtain ⟨Out_r, hchecking, hCr⟩ := M_r.statement hD he hsymS hs hwΩ (Ω.substSymbols ρ)
      (env_wellFormed_substSymbols ρ hwΩ) (.refl _)
    obtain ⟨Out_a, htarget, hCa⟩ := M_a.statement hD he hsymS hs hwΩ Ω_a hwa hrρ
    rw [hfixS] at hchecking htarget
    refine ⟨ρ, Out_a, hρ, ⟨Out_r, ?_, ?_⟩, ?_, ?_⟩
    · simpa only [hfixS, id_eq] using hchecking
    · intro o ho
      obtain ⟨o_s, hm, hrel, hsource, hwactual⟩ := hCr o ho
      refine ⟨o_s, hm, ?_⟩
      cases o_s with
      | abort => exact hrel
      | state r Ξ' E =>
          simpa only [mappedCheckingOutcome, outcomeWithSymbols, id_eq] using hrel
    · simpa only [hfixS] using htarget
    · intro o ho
      obtain ⟨o_s, hm, hrel, hsource, hwactual⟩ := hCa o ho
      refine ⟨o_s, hm, ?_, ?_⟩
      · cases o_s with
        | abort => exact hrel
        | state r Ξ' E => exact hrel
      · intro r Ξ' E heq
        obtain ⟨hs', hwE⟩ := hsource r Ξ' E heq
        exact ⟨hs', hwE, hpreparedEnd E⟩
  · intro ν imported protectedSymbols Ξ Ω Ω' Ω_a hν himport hprepared hs hwΩ he hc' hwa hr
    obtain ⟨ρ, hρ, hchecking, hinst, hp⟩ :=
      callee_prepared_envSubtype hD hwf.2.1 hlenτ hσlft hσty hfallback hfresh
        hw hl hf hν hprepared hs hwΩ hc' he
    have hfix : Ω.substSymbols ρ = Ω := by
      calc
        Ω.substSymbols ρ = Ω.substSymbols id :=
          Ω.substSymbols_congr (fun s hs => hρ.2.1 s (Finset.mem_union_left _ hs))
        _ = Ω := BC.Env.substSymbols_id Ω
    rw [hfix] at hinst
    obtain ⟨η, hη⟩ := exists_callerImage_permutation saved hν hfallback
    refine ⟨ρ, hρ, hchecking, hr.subtype_leftV hD (fun p hp => (hwa p hp).toRec) ?_ hinst, hp⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact instantiateValueWithSymbols_wellFormed ν σ η hη hwv hD (hwΩ q hq)
  · intro ν Ξ Ω hν hv p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (instantiate_allValid_iff ν σ _ q.2).mpr (hlv Ξ q.2 (hv q hq))
  · intro ν₀ ν imported protectedSymbols Ξ Ξ' Ω_s Ω_s' E hν₀ hν hagree himport
      hprepared hprotectedEmpty hs hwΩ hi hb hv hframe he
    subst protectedSymbols
    simp only [Finset.union_empty] at hagree ⊢
    obtain ⟨ρ, hρ, hchecking, hinst, hfix, -, -, hprepared'⟩ :=
      callee_prepared_reorg hD hwf.2.1 hlenτ hσlft hσty hfallback hfresh hs
        hw hl heargs hf hν₀ himport hprepared hwΩ he
    have himages : ∀ a, (σ.applyTy a).symbols ⊆ imported := by
      intro a s hs
      by_cases ha : a ∈ f_d.typeVars
      · apply himport
        apply Finset.mem_union_right
        exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ s).mpr
          (.inr ⟨a, ha, hs⟩)
      · simp only [hfallback a ha, BC.Value.symbols, Finset.notMem_empty] at hs
    obtain ⟨η, hη⟩ := exists_namespace_permutation hν₀ imported
    have hηimages : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν₀ :=
      fun a => BC.Value.substSymbols_congr _ (fun s hs => hη s (himages a hs))
    let θ : SymbolId → SymbolId := η.symm ∘ ρ
    have hθ : Function.Injective θ := η.symm.injective.comp hρ.1
    have havoid : ∀ s, η (θ s) ∉ imported.image ν₀ := by
      intro s
      simpa only [θ, Function.comp_apply, Equiv.apply_symm_apply] using hρ.2.2 s
    have hconj (Ω : BC.Env) :
        runtimeSourceEnv η θ σ Ω = instantiateEnvWithSymbols ν₀ σ (Ω.substSymbols ρ) := by
      unfold runtimeSourceEnv θ
      rw [← BC.Env.substSymbols_comp]
      exact instantiateEnvWithSymbols_conjugate ν₀ σ η hηimages (Ω.substSymbols ρ)
    have hb' : BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν)
        (runtimeSourceEnv η θ σ Ω_s) := by
      rw [hconj, hfix]
      exact hb
    obtain ⟨⟨E_a, hactual, hlayout, hrt⟩, hs', hwΩ'⟩ :=
      callee_reorg_realization η θ hD hσlft hσty hfallback hfresh hs hw hl heargs hf
        hwv hΓ₀ hθ himages hη havoid hν hagree hwΩ hi hb' hv hframe he
    rw [hconj] at hlayout
    exact ⟨ρ, hρ, hchecking, hinst, ⟨E_a, hactual, hlayout, hrt⟩,
      hs', hwΩ', hprepared'⟩

end BorrowCheck.LLBCA.Call
