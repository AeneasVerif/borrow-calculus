module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedReorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReorg
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The original framed reorganization guarantees, with a selected result map
    retaining the imported and continuation namespace. -/
def PreparedReorgFrameResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ : BC.LftCtx)
    (Ω : Env) (Γ' : BC.LftCtx) (Ω_r' : BC.Env)
    (ν₀ : SymbolId → SymbolId) (support : Finset SymbolId) : Prop :=
  ∃ (Ω' : Env) (ν' : SymbolId → SymbolId),
    Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
    Function.Injective ν' ∧ NamespaceAgrees support ν₀ ν' ∧
    Ω'.toBCWithSymbols ν' = Ω_r' ∧
    (∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
    FrameTransport Ω.outFrames Ω'.outFrames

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
      Ξ Ω Ω' op τ,
    Function.Injective ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    operandSymbols op ⊆ protectedSymbols.image ν →
    PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EvalOp D f_d.tyVarCtx Ξ Ω op τ Ω' →
    BC.EvalOp D Δ.toBC (liftContext Γ Ξ σ.applyLft)
      (instantiateEnvWithSymbols ν σ Ω)
      (instantiateOperandWithSymbols ν σ op)
      (instantiateValueWithSymbols ν σ τ)
      (instantiateEnvWithSymbols ν σ Ω') ∧
    τ.WellFormed D f_d.tyVarCtx ∧
    (∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx) ∧
    PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν ∪ τ.symbols) Ω'
  statement : ∀ (ν : SymbolId → SymbolId) (imported protectedSymbols : Finset SymbolId)
      Ξ Ω s Out,
    Function.Injective ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    statementSymbols s ⊆ protectedSymbols.image ν →
    PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    ∃ (ρ : SymbolId → SymbolId) (Out' : Set BC.Outcome),
      PreparedCheckingMap (imported.image ν) (Ω.symbols ∪ protectedSymbols.image ν) ρ ∧
      BC.EvalStmt D f_d.tyVarCtx Ξ (Ω.substSymbols ρ) (statementWithSymbols ρ s)
        {o | ∃ o₀ ∈ Out, o = outcomeWithSymbols ρ o₀} ∧
      BC.EvalStmt D Δ.toBC (liftContext Γ Ξ σ.applyLft)
        (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
        (instantiateStatementWithSymbols ν σ (statementWithSymbols ρ s)) Out' ∧
      ∀ o ∈ Out',
        SourceOutcomeWithSymbols D f_d Γ σ ν ρ
          (imported.image ν) (protectedSymbols.image ν) Out o
  subtype : ∀ (ν : SymbolId → SymbolId) (imported protectedSymbols : Finset SymbolId) Ξ Ω Ω',
    Function.Injective ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' →
    ∃ ρ : SymbolId → SymbolId,
      PreparedCheckingMap (imported.image ν) (Ω.symbols ∪ protectedSymbols.image ν) ρ ∧
      BC.EnvSubtype D f_d.tyVarCtx Ξ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) ∧
      BC.EnvSubtype D Δ.toBC (liftContext Γ Ξ σ.applyLft)
        (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) ∧
      PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) (Ω'.substSymbols ρ)
  context : ∀ Ξ Ξ',
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
    (liftContext Γ Ξ σ.applyLft).Le (liftContext Γ Ξ' σ.applyLft)
  valid : ∀ ν Ξ Ω, Function.Injective ν → BC.Env.AllValidLifetimes Ξ Ω →
    BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft)
      (instantiateEnvWithSymbols ν σ Ω)
  reorg : ∀ (ν₀ ν : SymbolId → SymbolId) (imported protectedSymbols : Finset SymbolId)
      Ξ Ξ' Ω_s Ω_s' E,
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E →
    E.toBCWithSymbols ν = instantiateEnvWithSymbols ν₀ σ Ω_s →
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
      PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ Ξ' σ.applyLft)
        (instantiateEnvWithSymbols ν₀ σ (Ω_s'.substSymbols ρ)) ν₀ (imported ∪ protectedSymbols) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω_s'.bindings, p.2.WellFormed D f_d.tyVarCtx) ∧
      PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀)
        (Ω_s'.substSymbols ρ)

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

private theorem rvalueSymbols_empty (rv : BC.Rvalue) : rvalueSymbols rv = ∅ := by
  cases rv with
  | op op | unOp u op | new op => exact operandSymbols_empty op
  | mutBorrow p | shrBorrow p | resBorrow p => rfl
  | binOp o a b =>
      simp only [rvalueSymbols, operandSymbols_empty, Finset.union_empty]

mutual
private theorem statementSymbols_eq (s : BC.Statement) :
    statementSymbols s = BC.Statement.symbols s := by
  cases s with
  | assign p rv => exact rvalueSymbols_empty rv
  | abort | free p | «return» | «break» n | «continue» n | nop => rfl
  | call p f αs τs ops =>
      have hempty : ops.foldl (fun acc op => acc ∪ operandSymbols op) ∅ = ∅ := by
        induction ops with
        | nil => rfl
        | cons op ops ih =>
            simpa only [List.foldl_cons, operandSymbols_empty, Finset.union_empty] using ih
      simp only [statementSymbols, BC.Statement.symbols, hempty, Finset.union_empty]
  | switch p bs fallback =>
      simp only [statementSymbols, BC.Statement.symbols,
        literalBranchSymbols_eq, fallbackSymbols_eq]
  | «match» p bs => exact constructorBranchSymbols_eq bs
  | loop b => exact blockSymbols_eq b

private theorem blockSymbols_eq (b : BC.Block) : blockSymbols b = BC.Block.symbols b := by
  cases b with
  | nil => rfl
  | cons s b =>
      simp only [blockSymbols, BC.Block.symbols, statementSymbols_eq, blockSymbols_eq]

private theorem literalBranchSymbols_eq (bs : List (BC.Literal.Val × BC.Block)) :
    literalBranchSymbols bs = BC.Statement.symbolsLitBranches bs := by
  cases bs with
  | nil => rfl
  | cons branch bs =>
      rcases branch with ⟨lv, b⟩
      simp only [literalBranchSymbols, BC.Statement.symbolsLitBranches,
        blockSymbols_eq, literalBranchSymbols_eq]

private theorem constructorBranchSymbols_eq (bs : List (Nat × BC.Block)) :
    constructorBranchSymbols bs = BC.Statement.symbolsCtorBranches bs := by
  cases bs with
  | nil => rfl
  | cons branch bs =>
      rcases branch with ⟨n, b⟩
      simp only [constructorBranchSymbols, BC.Statement.symbolsCtorBranches,
        blockSymbols_eq, constructorBranchSymbols_eq]

private theorem fallbackSymbols_eq (fallback : Option BC.Block) :
    fallbackSymbols fallback = BC.Statement.symbolsFallback fallback := by
  cases fallback with
  | none => rfl
  | some b => exact blockSymbols_eq b
end

private theorem substSymbols_allValid_iff (ν : SymbolId → SymbolId) (Ξ : BC.LftCtx)
    (τ : BC.Value) : (τ.substSymbols ν).AllValidLifetimes Ξ ↔ τ.AllValidLifetimes Ξ := by
  apply BC.Value.rec
    (motive_1 := fun τ =>
      (τ.substSymbols ν).AllValidLifetimes Ξ ↔ τ.AllValidLifetimes Ξ)
    (motive_2 := fun τs =>
      BC.Values.AllValidLifetimes Ξ (τs.map (BC.Value.substSymbols ν)) ↔
        BC.Values.AllValidLifetimes Ξ τs)
  case lit | var | bot | symbolic =>
    intros; simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes]
  case tuple =>
    intro τs ih
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ih
  case mutBorrow =>
    intro α τp τc ihp ihc
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case resBorrow =>
    intro α τp β τf ihp ihf
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihf]
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihc, ihf]
  case box =>
    intro τ ih
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ih
  case adt =>
    intro T αs τs ih
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case cons =>
    intro T n τs υs iht ihv
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ihv
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih₀, ih₁]
  case nil => rfl
  case cons =>
    intro τ τs ih ihs
    simp only [List.map_cons, BC.Values.AllValidLifetimes, ih, ihs]

private theorem instantiate_allValid_iff (ν : SymbolId → SymbolId) (σ : BC.Subst)
    (Ξ : BC.LftCtx) (τ : BC.Value) :
    (instantiateValueWithSymbols ν σ τ).AllValidLifetimes Ξ ↔
      (τ.subst σ).AllValidLifetimes Ξ := by
  have hlft : σ.applyLft = σ.lft := by
    funext α
    simp only [BC.Subst.applyLft]
  apply BC.Value.rec
    (motive_1 := fun τ =>
      (instantiateValueWithSymbols ν σ τ).AllValidLifetimes Ξ ↔
        (τ.subst σ).AllValidLifetimes Ξ)
    (motive_2 := fun τs =>
      BC.Values.AllValidLifetimes Ξ (τs.map (instantiateValueWithSymbols ν σ)) ↔
        BC.Values.AllValidLifetimes Ξ (τs.map (BC.Value.subst σ)))
  case lit | bot | symbolic =>
    intros; simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes]
  case var =>
    intro a
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Subst.applyTy] using
      substSymbols_allValid_iff ν Ξ (σ.applyTy a)
  case tuple =>
    intro τs ih
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes] using ih
  case mutBorrow =>
    intro α τp τc ihp ihc
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ihp, ihc]
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ih]
  case resBorrow =>
    intro α τp β τf ihp ihf
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ihp, ihf]
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ihp, ihc, ihf]
  case box =>
    intro τ ih
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes] using ih
  case adt =>
    intro T αs τs ih
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes,
      hlft, ih]
  case cons =>
    intro T n τs υs iht ihv
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes] using ihv
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [instantiateValueWithSymbols, BC.Value.subst, BC.Value.AllValidLifetimes, ih₀, ih₁]
  case nil => rfl
  case cons =>
    intro τ τs ih ihs
    simp only [List.map_cons, BC.Values.AllValidLifetimes, ih, ihs]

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
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ)
    (hmove : ∀ j τ, τs[j]? = some τ → f_d.moveClause j = true → τ.isMoveable D Δ.toBC)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live) :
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
      hwv (fun υ hu => callee_moveable_subst hσty hmove hu)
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
      simpa only [Finset.image_empty, killSet_empty] using
        callee_endable_subst hD hσlft hσty hfallback hfresh hs (endable_empty Ξ)
          hw hl heargs hf ha.arityOk (by simpa only [killSet_empty] using he)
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
  refine ⟨?_, hm, ?_, ?_, ?_, hle, ?_, ?_⟩
  · intro ν₀ runtimeEntry callerContinuation
    obtain ⟨hinputs, hbody⟩ :
        (∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.symbols = ∅) ∧
        BC.Block.symbols f_d.body = ∅ := by
      exact hwf.2.2.2.2.2.2.2.2.2.2.2.2.2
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
  · intro ν imported protectedSymbols Ξ Ω Ω' op τ hν himport hprotected hprepared hs hwΩ he
    obtain ⟨hraw, hτ, hwΩ'⟩ := hop Ξ Ω Ω' op τ hs hwΩ he
    refine ⟨?_, hτ, hwΩ', ?_⟩
    /- MOVE requires writing `.bot (instantiateValueWithSymbols ν σ τ)`,
       whereas transport of its source write produces `.bot (τ.subst σ)`.
       The missing exact annotation agreement is not supplied by prepared
       semantic-support disjointness; subtyping conjugation alone does not
       transport this rule. The source/result WF postconditions remain proved. -/
    · sorry
    · exact evalOp_prepared hprepared he
  · intro ν imported protectedSymbols Ξ Ω s Out hν himport hprotected hprepared he hs hwΩ
    /- Missing prepared statement substitution: select a checking map fixing
       Ω.symbols and protected symbols and avoiding imported symbols, construct
       both renamed and instantiated derivations, and certify every outcome.
       The raw callee_evalStmt_subst interface does not supply these witnesses. -/
    sorry
  · intro ν imported protectedSymbols Ξ Ω Ω' hν himport hprepared hs hwΩ he
    exact callee_prepared_envSubtype hD hwf.2.1 hlenτ hσlft hσty hfallback hfresh
      hw hl hf hν hprepared hs hwΩ he
  · intro ν Ξ Ω hν hv p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (instantiate_allValid_iff ν σ _ q.2).mpr (hlv Ξ q.2 (hv q hq))
  · intro ν₀ ν imported protectedSymbols Ξ Ξ' Ω_s Ω_s' E hν₀ hν hagree himport
      hprepared hs hwΩ hi hb hv hframe he
    obtain ⟨ρ, hρ, hchecking, hinst, hfix, hs', hwΩ', hprepared'⟩ :=
      callee_prepared_reorg hD hwf.2.1 hlenτ hσlft hσty hfallback hfresh hs
        hw hl heargs hf hν₀ himport hprepared hwΩ he
    refine ⟨ρ, hρ, hchecking, hinst, ?_, hs', hwΩ', hprepared'⟩
    obtain ⟨η, hηinput, hηagree, hηavoid⟩ :=
      prepared_runtime_permutation E hν hagree hρ
    /- Both BC derivations, the range-avoiding checking map, signature freezing,
       source WF and prepared endpoint are proved. Remaining: realize hinst
       from the namespaced runtime input hb, preserving frozen variables and
       frames, with an injective physical output map agreeing with ν₀ on
       imported ∪ protectedSymbols. The permutation η retains this agreement
       and the input image, but FreshSymbolic still needs a physical fresh
       preimage: hηavoid excludes imported identities, not hidden E.symbols.
       The alternative fresh_namespace allocator fixes the support only with
       external freshness on its image; the protected-symbol case is not
       discharged by hρ. Neither weak output-map existence nor local WF gives
       the required agreement-preserving framed runtime construction. -/
    sorry

end BorrowCheck.LLBCA.Call
