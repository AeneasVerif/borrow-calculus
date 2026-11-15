module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReorg

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Source-body transport obligations. Checking maps are produced by transport;
    no runtime body execution is assumed. The runtime realization of reorganizations
    holds over every caller variant, so that the callee context may carry its own
    hidden lifetimes (`SourceTransport.variant`). -/
structure SourceTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ : LftCtx)
    (f_d : BC.FunDecl) (σ : BC.Subst) (saved : Env) : Prop where
  /-- Produced from the actual declaration's symbol-free initial environment/body. -/
  entry : ∀ (ν₀ : SymbolId → SymbolId) (runtimeEntry : Env)
      (callerContinuation : Finset SymbolId),
    PreparedSourceNamespace
      ((sourceEntryImportedSymbols f_d σ saved runtimeEntry callerContinuation).image ν₀)
      ((blockSymbols f_d.body ∪ f_d.output.symbols).image ν₀) f_d.env
  morph : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ.toBC Ξ σ.applyLft)
  statement : ∀ (ν : SymbolId → SymbolId) (imported protectedSymbols : Finset SymbolId)
      Ξ Ω Ω_a s Out,
    Function.Injective ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    compoundSourceStatement s = false →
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
      BC.EvalStmt D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft)
        Ω_a
        (instantiateStatementWithSymbols ν σ (statementWithSymbols ρ s)) Out' ∧
      ∀ o ∈ Out',
        SourceOutcomeWithSymbols D Δ.toBC f_d Γ.toBC σ ν ρ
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
      BC.EnvSubtype D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft)
        Ω_a
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) ∧
      PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) (Ω'.substSymbols ρ)
  context : ∀ Ξ Ξ',
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
    (liftContext Γ.toBC Ξ σ.applyLft).Le (liftContext Γ.toBC Ξ' σ.applyLft)
  valid : ∀ ν Ξ Ω, Function.Injective ν → BC.Env.AllValidLifetimes Ξ Ω →
    BC.Env.AllValidLifetimes (liftContext Γ.toBC Ξ σ.applyLft)
      (instantiateEnvWithSymbols ν σ Ω)
  /-- Runtime realization is needed only for symbol-free declaration syntax;
      fixed physical caller identities remain in the finite imported support. -/
  reorg : ∀ (Γ' : LftCtx) (ν₀ ν : SymbolId → SymbolId)
      (imported protectedSymbols : Finset SymbolId) Ξ Ξ' Ω_s Ω_s' E,
    CallerVariant Γ₀ Γ Γ' σ →
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbols f_d σ saved ⊆ imported →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    protectedSymbols = ∅ →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    Env.SimInvariant D Δ (Γ'.lift Ξ σ.applyLft) [] E →
    BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (instantiateEnvWithSymbols ν₀ σ Ω_s) →
    (∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀) →
    (∃ ρ : Equiv.Perm Lifetime, FrameTransport (saved.substLifetimes ρ) E.outFrames) →
    BC.Reorg D f_d.tyVarCtx Ξ Ω_s Ξ' Ω_s' →
    ∃ ρ : SymbolId → SymbolId,
      PreparedCheckingMap (imported.image ν₀) (Ω_s.symbols ∪ protectedSymbols.image ν₀) ρ ∧
      BC.Reorg D f_d.tyVarCtx Ξ (Ω_s.substSymbols ρ) Ξ' (Ω_s'.substSymbols ρ) ∧
      BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft)
        (instantiateEnvWithSymbols ν₀ σ (Ω_s.substSymbols ρ))
        (liftContext Γ.toBC Ξ' σ.applyLft)
        (instantiateEnvWithSymbols ν₀ σ (Ω_s'.substSymbols ρ)) ∧
      (∃ Γ'' : LftCtx, CallerVariant Γ₀ Γ' Γ'' σ ∧
        (∀ x ∈ Γ''.hidden, x ∈ Γ'.hidden ∨ x ∈ hidePool) ∧
      ∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
          (liftContext Γ.toBC Ξ' σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a'
          (instantiateEnvWithSymbols ν₀ σ (Ω_s'.substSymbols ρ)) ∧
        PreparedReorgFrameResult D Δ Γ₀ (Γ'.lift Ξ σ.applyLft) E
          (Γ''.lift Ξ' σ.applyLft) Ω_a' ν₀ (imported ∪ protectedSymbols)
          (Γ.toBC.live ∪ saved.lifetimeSet)) ∧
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
  /-- The hidden lifetimes of the caller are live (first point of `hidden_wf`). -/
  hiddenLive : Γ.hidden ⊆ Γ.live
  /-- The instantiation avoids the hidden lifetimes of the caller. -/
  substHidden : ∀ α, σ.applyLft α ∉ Γ.hidden
  /-- Off the signature, the instantiation avoids the lifetimes into which the callee renames
      the lifetimes it hides. -/
  substPool : ∀ β, β ∉ f_d.lifetimes → σ.applyLft β ∉ hidePool
  /-- Off the signature, the instantiation takes no other value, and avoids the visible
      lifetimes of the caller and the lifetimes of the saved caller frames. -/
  substFresh : ∀ β, β ∉ f_d.lifetimes → (∀ ξ, σ.applyLft ξ = σ.applyLft β → ξ = β) ∧
    σ.applyLft β ∉ Γ.toBC.live ∧ σ.applyLft β ∉ saved.lifetimeSet

private theorem operandSymbols_empty (op : BC.Operand) : operandSymbols op = ∅ := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandSymbols op = ∅)
    (motive_2 := fun ops => ops.foldl (fun acc op => acc ∪ operandSymbols op) ∅ = ∅)
  case move => intro p; simp only [operandSymbols]
  case copy => intro p; simp only [operandSymbols]
  case lit => intro lv; simp only [operandSymbols]
  case tuple => intro ops ih; simpa only [operandSymbols] using ih
  case cons => intro T n τs ops ih; simpa only [operandSymbols] using ih
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simpa only [List.foldl_cons, ih, Finset.union_empty] using ihs

private theorem rvalueSymbols_eq (rv : BC.Rvalue) : rvalueSymbols rv = rv.symbols := by
  cases rv with
  | op op | unOp u op | cast op τ | new op => exact operandSymbols_empty op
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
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
    (hlLive : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ.toBC)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ.toBC)
    (hmove : ∀ j τ, τs[j]? = some τ → f_d.moveClause j = true → τ.isMoveable D Δ.toBC)
    (hcopy : ∀ j τ, τs[j]? = some τ → f_d.copyClause j = true → BC.Copyable D Δ.toBC τ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ.toBC ∅ false τ)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.frozen) (hΓw : Γ.HiddenCtxWf)
    (hσhid : ∀ α, σ.applyLft α ∉ Γ.hidden)
    (hσpool : ∀ β, β ∉ f_d.lifetimes → σ.applyLft β ∉ hidePool) :
    SourceTransport D Δ Γ₀ Γ f_d σ saved := by
  have hΓh : Γ.hidden ⊆ Γ.live := hΓw.1
  have hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ.toBC := fun τ hτ => (hlLive τ hτ).allValid
  have hlR : ∀ τ ∈ τs, τ.AllValidLifetimes Γ := fun τ hτ => hΓw.allValid (hl τ hτ)
  have heargsR : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ :=
    BC.Values.AllLiveLifetimes.endable hw fun τ hτ =>
      BC.Value.AllLiveLifetimes.mono (fun _ ha => hΓw.live ha) (hlLive τ hτ)
  have hfR : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ := by
    intro j τ hj hc
    have hτ := List.mem_of_getElem? hj
    exact hΓw.forgettable hD (hf j τ hj hc) (hw τ hτ).toL (hw τ hτ).closed
      (hΓw.avoids_of_allValid (hl τ hτ)) BC.LftSet.lifetimes_empty
  have hcl : ∀ a, (σ.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))).closed
    · have : σ.ty a = .var a := hfallback a ha
      rw [this]
      trivial
  have hZτ : ∀ a, (σ.ty a).allLifetimes ⊆ BC.Values.allLifetimes τs := by
    intro a x hx
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_,
        List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)), hx⟩)
    · have : σ.ty a = .var a := hfallback a ha
      rw [this] at hx
      simp [BC.Value.allLifetimes] at hx
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ.toBC := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  have hσsym : ∀ a, (σ.applyTy a).symbols = ∅ := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact hτsym _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
    · rw [hfallback a ha]
      simp [BC.Value.symbols]
  have hsourceLive (Ξ : BC.LftCtx)
      (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) :
      ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α :=
    fun α ha => Ξ.frozenLive (hs α ha)
  have hm (Ξ : BC.LftCtx) (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) :
      FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ.toBC Ξ σ.applyLft) :=
    liftContext_source_morphism (Γ := LftCtx.ofBC Γ.toBC) hσlft hfresh.toBC (hsourceLive Ξ hs)
  have hwv (τ : BC.Value) (hτ : τ.WellFormed D f_d.tyVarCtx) :
      (τ.subst σ).WellFormed D Δ.toBC :=
    callee_wellFormed_subst hD hwf.2.1 hlenτ.symm hσty hw hτ
  have hlv (Ξ : BC.LftCtx) (τ : BC.Value) (hτ : τ.AllValidLifetimes Ξ) :
      (τ.subst σ).AllValidLifetimes (liftContext Γ.toBC Ξ σ.applyLft) :=
    callee_allValid_subst hσty hfallback hcl hl hτ
  have hcopyValid (Ξ : BC.LftCtx) :
      ∀ j τ, τs[j]? = some τ → f_d.copyClause j = true →
        τ.AllValidLifetimes (liftContext Γ.toBC Ξ σ.applyLft) := by
    intro j τ hj _
    have hjv : j < f_d.typeVars.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    have hτ := hσty j _ (List.getElem?_eq_getElem hjv)
    rw [hj] at hτ
    obtain rfl := Option.some.inj hτ
    simpa only [BC.Value.subst, BC.Subst.applyTy] using
      hlv Ξ (.var f_d.typeVars[j]) (BC.Value.AllValidLifetimes_var.mpr trivial)
  have hcopyA (Ξ : BC.LftCtx) {υ υ' : BC.Value} (hc : BC.Copy D f_d.tyVarCtx υ υ') :
      ∃ υ_a, BC.Copy D Δ.toBC (υ.subst σ) υ_a ∧
        CopyApprox D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) υ_a (υ'.subst σ) :=
    callee_copy_subst_approx hσty hcopy (hcopyValid Ξ) hc
  have hforget : ∀ (Ξ : BC.LftCtx) (τ : BC.Value) (inside : Bool),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      τ.WellFormedLayout D f_d.tyVarCtx →
      BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside τ →
      BC.Forgettable D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) ∅ inside (τ.subst σ) := by
    intro Ξ τ inside hs ha hf'
    simpa only [Finset.image_empty] using
      forgettable_subst hD f_d.typeVars.toFinset (hm Ξ hs) (type_variable_forget_support f_d)
        (type_variable_names_support f_d)
        (callee_type_variable_forgettable hD hσty hw hl hf
          (fun _ hc => liftContext_caller_constraint hc))
        (callee_type_variable_wellFormed hσty hw) htypes ha hf'
  have hrv : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (rv : BC.Rvalue) (τ : BC.Value),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalRv D f_d.tyVarCtx Ξ Ω rv τ Ω' →
      ∃ τ_a, BC.EvalRv D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (substEnv σ Ω)
        (rv.subst σ) τ_a (substEnv σ Ω') ∧
        CopyApprox D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) τ_a (τ.subst σ) := by
    intro Ξ Ω Ω' rv τ hs hwΩ he
    have hlift : ∀ α, BC.LftLive Ξ α → BC.LftLive (liftContext Γ.toBC Ξ σ.applyLft) (σ.applyLft α) :=
      fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
    refine evalRv_subst hD (hm Ξ hs) hlift hcl hwv (hlv Ξ)
      (fun υ hu => callee_allLive_subst hσty hfallback hcl hlLive hu)
      (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ hu => callee_copyable_subst hσty hcopy hu)
      (fun υ υ' hc => hcopyA Ξ hc)
      (fun υ υ' hu hss =>
        sharedSubtype_subst hD f_d.typeVars.toFinset (hm Ξ hs)
          (type_variable_forget_support f_d) (type_variable_names_support f_d)
          (callee_type_variable_forgettable hD hσty hw hl hf
            (fun _ hc => liftContext_caller_constraint hc))
          (callee_type_variable_wellFormed hσty hw) htypes hu hss)
      ((liftContext Γ.toBC Ξ σ.applyLft).live ∪ BC.Values.allLifetimes τs)
      (fun a => (hZτ a).trans Finset.subset_union_right) ?_
      (fun a ha => value_subst_symbols_empty hσsym ha) he hwΩ
    intro Ξ₁ βs C g a hβ hmor ha hfa
    have hvars : ∀ x, BC.TyVarForget f_d.tyVarCtx x →
        BC.Forgettable D Δ.toBC ((liftContext Γ.toBC Ξ σ.applyLft).extend βs C) ∅ false
          ((⟨g, σ.ty⟩ : BC.Subst).applyTy x) := by
      intro x hx
      refine (callee_type_variable_forgettable hD hσty hw hl hf
        (fun _ hc => liftContext_caller_constraint hc) x hx).weaken_extend ?_ C
      intro β hβm
      have hβZ := hβ β hβm
      simp only [Finset.mem_union, not_or] at hβZ
      refine ⟨hβZ.1, fun hm' => hβZ.2 (hZτ x hm'), ?_⟩
      simp
    simpa only [Finset.image_empty] using
      forgettable_subst (σ := ⟨g, σ.ty⟩) hD f_d.typeVars.toFinset hmor
        (type_variable_forget_support f_d) (type_variable_names_support f_d) hvars
        (callee_type_variable_wellFormed hσty hw) htypes ha.toLayout hfa
  have hcall : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (g : String)
      (βs : List Lifetime) (υs : List BC.Value) (ops : List BC.Operand) (Out : Set BC.Outcome),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.call p g βs υs ops) Out →
      ∃ Ω', Out = {.state .unit Ξ Ω'} ∧
        BC.EvalStmt D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (substEnv σ Ω)
          (.call p g (βs.map σ.applyLft) (υs.map (BC.Value.subst σ))
            (ops.map (BC.Operand.subst σ)))
          {.state .unit (liftContext Γ.toBC Ξ σ.applyLft) (substEnv σ Ω')} ∧
        ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro Ξ Ω p g βs υs ops Out hs hwΩ he
    apply evalCall_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)) hcl
      hwv (fun υ hu => callee_allLive_subst hσty hfallback hcl hlLive hu)
      (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ hu => callee_copyable_subst hσty hcopy hu)
      (fun υ υ' hc => hcopyA Ξ hc) ?_ ?_ he hwΩ
    · intro a b ha hb hsub
      simpa only [Finset.image_empty, LftCtx.ofBC_toLftCtx] using
        callee_subtype_subst (Γ := LftCtx.ofBC Γ.toBC) hD hσlft hσty hfresh.toBC (hsourceLive Ξ hs)
          hw hl hf ha.toLayout hsub
    · intro a inside ha hf'
      exact hforget Ξ a inside hs ha.toLayout hf'
  have hcallPtr : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (o : BC.Operand)
      (βs : List Lifetime) (ops : List BC.Operand) (Out : Set BC.Outcome),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.callPtr p o βs ops) Out →
      ∃ Ω', Out = {.state .unit Ξ Ω'} ∧
        BC.EvalStmt D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (substEnv σ Ω)
          (.callPtr p (o.subst σ) (βs.map σ.applyLft)
            (ops.map (BC.Operand.subst σ)))
          {.state .unit (liftContext Γ.toBC Ξ σ.applyLft) (substEnv σ Ω')} ∧
        ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro Ξ Ω p o βs ops Out hs hwΩ he
    apply evalCallPtr_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)) hcl
      hwv (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ υ' hc => hcopyA Ξ hc) ?_ ?_
      (fun υ hu => callee_allLive_subst hσty hfallback hcl hlLive hu) he hwΩ
    · intro a b ha hb hsub
      simpa only [Finset.image_empty, LftCtx.ofBC_toLftCtx] using
        callee_subtype_subst (Γ := LftCtx.ofBC Γ.toBC) hD hσlft hσty hfresh.toBC (hsourceLive Ξ hs)
          hw hl hf ha.toLayout hsub
    · intro a inside ha hf'
      exact hforget Ξ a inside hs ha.toLayout hf'
  have hle : ∀ Ξ Ξ' : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
      (liftContext Γ.toBC Ξ σ.applyLft).Le (liftContext Γ.toBC Ξ' σ.applyLft) := by
    intro Ξ Ξ' hs he
    exact liftContext_le (Γ := LftCtx.ofBC Γ.toBC) hσlft hfresh.toBC (fun α ha => Ξ'.frozenLive (he.2.1 α (hs α ha))) he
  have hargsSym : ∀ a, (σ.applyTy a).symbols = ∅ := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ha
      exact hτsym _ (List.mem_of_getElem? (hσty j a (List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩)))
    · rw [hfallback a ha]
      simp only [BC.Value.symbols]
  have hinstValid : ∀ (ν : SymbolId → SymbolId), Function.Injective ν → ∀ (Ξ : BC.LftCtx)
      (q : BC.Value), q.AllValidLifetimes Ξ →
      (instantiateValueWithSymbols ν σ q).AllValidLifetimes (liftContext Γ.toBC Ξ σ.applyLft) := by
    intro ν hν Ξ q hq
    obtain ⟨η, hη⟩ := exists_callerImage_permutation saved hν hfallback
    rw [← instantiateValueWithSymbols_conjugate ν σ η hη q, allValidLifetimes_substSymbols]
    exact hlv Ξ _ ((allValidLifetimes_substSymbols _ Ξ q).mpr hq)
  refine ⟨?_, hm, ?_, ?_, hle, ?_, ?_, hargsSym, hcl, hΓh, hσhid, hσpool,
    fun β hβ => ⟨fun ξ he => off_signature_subst_unique hσlft hfresh hβ he,
      fun h => (hfresh.2 β hβ).1 (LftCtx.toBC_live_subset Γ h), (hfresh.2 β hβ).2.2.2⟩⟩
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
  · intro ν imported protectedSymbols Ξ Ω Ω_a s Out hν himport hatomic hprotected
      hprotectedEmpty hprepared he hs hwΩ hwa hr
    have hsymS : statementSymbols s = ∅ := by
      subst hprotectedEmpty
      simpa only [Finset.image_empty, Finset.subset_empty] using hprotected
    have hrefl : BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω := by
      apply List.forall₂_same.mpr
      intro p hp
      exact ⟨rfl, BC.Subtype.refl' p.2⟩
    obtain ⟨ρ, hρ, hrename, hfix, hprepared₀⟩ :=
      envSubtype_prepare hD hprepared hwΩ hrefl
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
          {.state .unit Ξ₀ E'}) :
        BC.EvalStmt D Δ.toBC (liftContext Γ.toBC Ξ₀ σ.applyLft) (substEnv σ E)
          (.call p f (αs.map σ.applyLft) (τs.map (BC.Value.subst σ))
            (ops.map (BC.Operand.subst σ)))
          {.state .unit (liftContext Γ.toBC Ξ₀ σ.applyLft) (substEnv σ E')} := by
      obtain ⟨E'', hOutE, htarget, hwE'⟩ := hcall Ξ₀ E p f αs τs ops _ hs₀ hwE hE
      have heq : E' = E'' := state_singleton_env_eq hOutE
      subst E''
      exact htarget
    have hrawCallPtr (Ξ₀ : BC.LftCtx) (hs₀ : ∀ α ∈ f_d.lifetimes, α ∈ Ξ₀.frozen)
        {E E' p o βs ops}
        (hwE : ∀ q ∈ E.bindings, q.2.WellFormedV D f_d.tyVarCtx)
        (hE : BC.EvalStmt D f_d.tyVarCtx Ξ₀ E (.callPtr p o βs ops)
          {.state .unit Ξ₀ E'}) :
        BC.EvalStmt D Δ.toBC (liftContext Γ.toBC Ξ₀ σ.applyLft) (substEnv σ E)
          (.callPtr p (o.subst σ) (βs.map σ.applyLft)
            (ops.map (BC.Operand.subst σ)))
          {.state .unit (liftContext Γ.toBC Ξ₀ σ.applyLft) (substEnv σ E')} := by
      obtain ⟨E'', hOutE, htarget, hwE'⟩ := hcallPtr Ξ₀ E p o βs ops _ hs₀ hwE hE
      have heq : E' = E'' := state_singleton_env_eq hOutE
      subst E''
      exact htarget
    have M_r := renamedCheckingBodyMap (f_d := f_d) ρ hD hρ.1
    obtain ⟨Out_r, hchecking, hCr⟩ := M_r.statement hD he hsymS hs hwΩ (Ω.substSymbols ρ)
      (env_wellFormed_substSymbols ρ hwΩ) (.refl _)
    obtain ⟨Out_a, htarget, hCa⟩ := instantiated_atomic_statement (f_d := f_d)
      (fun Ξ₀ => liftContext Γ.toBC Ξ₀ σ.applyLft) ν ρ σ η hD hη hargsSym hwv hm
      (fun Ξ₀ hs₀ α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
      (fun Ξ₀ hs₀ {E E' rv τ} hwE hE => hrv Ξ₀ E E' rv τ hs₀ hwE hE)
      hrawCall hrawCallPtr
      (fun Ξ₀ hs₀ v inside hv hf' => hforget Ξ₀ v inside hs₀ hv.toLayout hf')
      hatomic hsymS he hs hwΩ hwa hrρ
    rw [hfixS] at hchecking htarget
    refine ⟨ρ, Out_a, hρ, ⟨Out_r, ?_, ?_⟩, ?_, ?_⟩
    · simpa only [hfixS, id_eq] using hchecking
    · intro o ho
      obtain ⟨o_s, hm, hrel, hsource, hwactual⟩ := hCr o ho
      refine ⟨o_s, hm, ?_⟩
      cases o_s with
      | state r Ξ' E =>
          simpa only [mappedCheckingOutcome, outcomeWithSymbols, id_eq] using hrel
    · simpa only [hfixS] using htarget
    · intro o ho
      obtain ⟨o_s, hm, hrel, hsource⟩ := hCa o ho
      refine ⟨o_s, hm, ?_, ?_⟩
      · cases o_s with
        | state r Ξ' E => exact hrel
      · intro r Ξ' E heq
        obtain ⟨hs', hwE⟩ := hsource r Ξ' E heq
        exact ⟨hs', hwE, hpreparedEnd E⟩
  · intro ν imported protectedSymbols Ξ Ω Ω' Ω_a hν himport hprepared hs hwΩ he hc' hwa hr
    obtain ⟨ρ, hρ, hchecking, hinst, hp⟩ :=
      callee_prepared_envSubtype (Γ := LftCtx.ofBC Γ.toBC) hD hwf.2.1 hlenτ hσlft hσty hfallback
        hfresh.toBC
        hw hl hf hν hprepared hs hwΩ he
    have hfix : Ω.substSymbols ρ = Ω := by
      calc
        Ω.substSymbols ρ = Ω.substSymbols id :=
          Ω.substSymbols_congr (fun s hs => hρ.2.1 s (Finset.mem_union_left _ hs))
        _ = Ω := BC.Env.substSymbols_id Ω
    rw [hfix] at hinst
    obtain ⟨η, hη⟩ := exists_callerImage_permutation saved hν hfallback
    refine ⟨ρ, hρ, hchecking, hr.subtype_leftV hD hwa ?_ hinst, hp⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact instantiateValueWithSymbols_wellFormed ν σ η hη hwv (hwΩ q hq)
  · intro ν Ξ Ω hν hv p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hinstValid ν hν Ξ q.2 (hv q hq)
  · intro Γ' ν₀ ν imported protectedSymbols Ξ Ξ' Ω_s Ω_s' E hvar hν₀ hν hagree himport
      hprepared hprotectedEmpty hs hwΩ hi hb hv hframe he
    subst protectedSymbols
    simp only [Finset.union_empty] at hagree ⊢
    obtain ⟨ρ, hρ, hchecking, hinst, hfix, -, -, hprepared'⟩ :=
      callee_prepared_reorg (Γ := LftCtx.ofBC Γ.toBC) hD hwf.2.1 hlenτ hσlft hσty hfallback
        hfresh.toBC hs
        hw hl heargs hf hν₀ himport hprepared hwΩ he
    have hΓ'w := hvar.hiddenCtxWf
    have hl' : ∀ τ ∈ τs, τ.AllValidLifetimes Γ'.toBC := by
      rw [hvar.toBC]
      exact hl
    have heargs' : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ'.toBC := by
      rw [hvar.toBC]
      exact heargs
    have hf' : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
        BC.Forgettable D Δ.toBC Γ'.toBC ∅ false τ := by
      rw [hvar.toBC]
      exact hf
    have hfresh' : SubstFresh σ f_d Γ' αs τs saved := by
      refine ⟨hfresh.1, fun β hβ => ⟨fun hlive => ?_, (hfresh.2 β hβ).2⟩⟩
      change σ.applyLft β ∈ Γ'.live at hlive
      by_cases hh : σ.applyLft β ∈ Γ'.hidden
      · exact hvar.substHidden β hh
      · have hm := LftCtx.mem_toBC_live hlive hh
        rw [hvar.toBC] at hm
        exact (hfresh.2 β hβ).1 (LftCtx.toBC_live_subset Γ hm)
    have hΓ₀' : Γ₀.frozen ⊆ Γ'.frozen := by
      rw [hvar.frozen_eq hΓw]
      exact hΓ₀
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
    obtain ⟨⟨Γ'', hvar'', hH'', E_a, hactual, hlayout, hrt⟩, hs', hwΩ'⟩ :=
      callee_reorg_realization η θ hD hσlft hσty hfallback hfresh' hs hw
        hl' heargs' hf' hwv hΓ₀' hΓ'w.1 hvar.substHidden hσpool hθ himages hη
        havoid hν hagree hwΩ hi hb' hv hframe he
    rw [hconj] at hlayout
    rw [hvar.toBC] at hactual hrt
    exact ⟨ρ, hρ, hchecking, hinst, ⟨Γ'', hvar'', hH'', E_a, hactual, hlayout, hrt⟩,
      hs', hwΩ', hprepared'⟩

/-- The source transport over a caller variant: only the BC view of the caller enters
    the transport obligations, and the runtime realization holds over every variant. -/
theorem SourceTransport.variant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {saved : Env}
    (ht : SourceTransport D Δ Γ₀ Γ f_d σ saved) (hvar : CallerVariant Γ₀ Γ Γ' σ) :
    SourceTransport D Δ Γ₀ Γ' f_d σ saved := by
  have hto := hvar.toBC
  refine ⟨ht.entry, ?_, ?_, ?_, ?_, ?_, ?_, ht.argsSymbolFree, ht.closed,
    hvar.hiddenCtxWf.1, hvar.substHidden, ht.substPool, by rw [hto]; exact ht.substFresh⟩
  · rw [hto]
    exact ht.morph
  · rw [hto]
    exact ht.statement
  · rw [hto]
    exact ht.subtype
  · rw [hto]
    exact ht.context
  · rw [hto]
    exact ht.valid
  · intro Γ'' ν₀ ν imported protectedSymbols Ξ Ξ' Ω_s Ω_s' E hvar'
    rw [hto]
    exact ht.reorg Γ'' ν₀ ν imported protectedSymbols Ξ Ξ' Ω_s Ω_s' E (hvar.trans hvar')

end BorrowCheck.LLBCA.Call
