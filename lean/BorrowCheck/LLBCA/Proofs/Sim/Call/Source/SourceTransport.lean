module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReorg
public import BorrowCheck.LLBCA.Proofs.RenSubst


@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Source-body transport obligations, decoupled into caller contexts `(Γ_bc, Γ_l)`.
    Checking maps are produced by transport; no runtime body execution is assumed. -/
structure SourceTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ_bc Γ_l : BC.LftCtx)
    (f_d : BC.FunDecl) (σ : BC.RenSubst) (saved : Env) : Prop where
  /-- Produced from the actual declaration's symbol-free initial environment/body. -/
  entry : ∀ (ν₀ : SymbolicId → SymbolicId) (runtimeEntry : Env)
      (callerContinuation : Finset SymbolicId),
    PreparedSourceNamespace
      ((sourceEntryImportedSymbolicIds f_d σ saved runtimeEntry callerContinuation).image ν₀)
      ((blockSymbolicIds f_d.body ∪ f_d.output.symbolicIds).image ν₀) f_d.env
  morph : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ_bc Ξ σ.applyLft)
  statement : ∀ (ν : SymbolicId → SymbolicId) (imported protectedSymbols : Finset SymbolicId)
      Ξ Ω Ω_a s Out,
    Function.Injective ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    compoundSourceStatement s = false →
    statementSymbolicIds s ⊆ protectedSymbols.image ν →
    protectedSymbols = ∅ →
    PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ.toBC) →
    BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ Ω) →
    ∃ (ρ : SymbolicId → SymbolicId) (Out' : Set BC.Outcome),
      PreparedCheckingMap (imported.image ν) (Ω.symbolicIds ∪ protectedSymbols.image ν) ρ ∧
      (∃ Out_r, BC.EvalStmt D f_d.tyVarCtx Ξ (Ω.substSymbolicIds ρ)
        (statementWithSymbolicIds ρ s) Out_r ∧
        ∀ o_r ∈ Out_r, ∃ o₀ ∈ Out,
          BC.Outcome.LayoutEquivalent D o_r (outcomeWithSymbolicIds ρ o₀)) ∧
      BC.EvalStmt D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft)
        Ω_a
        (instantiateStatementWithSymbolicIds ν σ (statementWithSymbolicIds ρ s)) Out' ∧
      ∀ o ∈ Out',
        SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ_bc σ ν ρ
          (imported.image ν) (protectedSymbols.image ν) Out o
  subtype : ∀ (ν : SymbolicId → SymbolicId) (imported protectedSymbols : Finset SymbolicId) Ξ Ω Ω' Ω_a,
    Function.Injective ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.Env.Subtype D f_d.tyVarCtx Ξ Ω Ω' → (∀ p ∈ Ω'.bindings, p.2.LCv []) →
    (∀ p ∈ Ω_a.bindings, p.2.WellFormedV D Δ.toBC) →
    BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ Ω) →
    ∃ ρ : SymbolicId → SymbolicId,
      PreparedCheckingMap (imported.image ν) (Ω.symbolicIds ∪ protectedSymbols.image ν) ρ ∧
      BC.Env.Subtype D f_d.tyVarCtx Ξ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) ∧
      BC.Env.Subtype D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft)
        Ω_a
        (instantiateEnvWithSymbolicIds ν σ (Ω'.substSymbolicIds ρ)) ∧
      PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) (Ω'.substSymbolicIds ρ)
  context : ∀ Ξ Ξ',
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
    (liftContext Γ_bc Ξ σ.applyLft).Le (liftContext Γ_bc Ξ' σ.applyLft)
  valid : ∀ ν Ξ Ω, Function.Injective ν → BC.Env.ValidLifetimes Ξ Ω →
    BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft)
      (instantiateEnvWithSymbolicIds ν σ Ω)
  /-- Every named binding in the saved caller frames has its BC-view lifetimes live in `Γ_bc`. -/
  savedValidBC : ∀ x v, (BC.Binder.named x, v) ∈ saved.bindings →
    ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live
  /-- Off-signature lifetimes avoid `Γ_l.live` (so `frozen_sdiff_liftContext_subset` applies
      across arbitrary callee transitions `Ξ ↦ Ξ'`). -/
  offSigAvoids : ∀ α, α ∉ f_d.lifetimes → σ.applyLft α ∉ Γ_l.live
  /-- Runtime realization is needed only for symbol-free declaration syntax;
      fixed physical caller identities remain in the finite imported support. -/
  reorg : ∀ {Φ : Nat → Finset Lifetime} (ν₀ ν : SymbolicId → SymbolicId)
      (imported protectedSymbols : Finset SymbolicId) Ξ Ξ' Ω_s Ω_s' (Γ_rt : BC.LftCtx) E,
    Function.Injective ν₀ →
    Function.Injective ν →
    NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν →
    sourceCallerSymbolicIds f_d σ saved ⊆ imported →
    PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀) Ω_s →
    protectedSymbols = ∅ →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
    BC.LftCtx.ConservativeExt (liftContext Γ_bc Ξ σ.applyLft) Γ_rt →
    Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen →
    Env.UpIsolated (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E →
    BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν) →
    Env.SimInvariant D Δ Γ_rt [] E →
    BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (instantiateEnvWithSymbolicIds ν₀ σ Ω_s) →
    (∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransportOn Γ_l.live saved E.outFrames →
    BC.Reorg D f_d.tyVarCtx Ξ Ω_s Ξ' Ω_s' →
    ∃ ρ : SymbolicId → SymbolicId,
      PreparedCheckingMap (imported.image ν₀) (Ω_s.symbolicIds ∪ protectedSymbols.image ν₀) ρ ∧
      (∃ Ω_r, BC.Reorg D f_d.tyVarCtx Ξ (Ω_s.substSymbolicIds ρ) Ξ' Ω_r ∧
        BC.Env.LayoutEquivalent D Ω_r (Ω_s'.substSymbolicIds ρ)) ∧
      (∃ Ω_i, BC.Reorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft)
        (instantiateEnvWithSymbolicIds ν₀ σ (Ω_s.substSymbolicIds ρ))
        (liftContext Γ_bc Ξ' σ.applyLft) Ω_i ∧
        BC.Env.LayoutEquivalent D Ω_i
          (instantiateEnvWithSymbolicIds ν₀ σ (Ω_s'.substSymbolicIds ρ))) ∧
      (∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
          (liftContext Γ_bc Ξ' σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a'
          (instantiateEnvWithSymbolicIds ν₀ σ (Ω_s'.substSymbolicIds ρ)) ∧
        PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E
          (liftContext Γ_bc Ξ' σ.applyLft) Ω_a' ν₀ (imported ∪ protectedSymbols)) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω_s'.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      PreparedSourceNamespace (imported.image ν₀) (protectedSymbols.image ν₀)
        (Ω_s'.substSymbolicIds ρ)
  /-- The type arguments of the instantiation are symbol free (they come from
      symbol-free source code or from function-pointer values). -/
  argsSymbolFree : ∀ a, (σ.applyTy a).symbolicIds = ∅
  /-- The type arguments of the instantiation are closed (they are well formed
      in the caller), so the instantiation commutes with opening binders. -/
  closed : ∀ a, (σ.ty a).ClosedIn []
  /-- Lifetimes fresh in the body context (the existential lifetimes Eval-Match-Adt reveals)
      have runtime images fresh in `liftContext Γ_bc Ξ σ.applyLft` and outside `Γ_l.live`. -/
  reveal : ∀ (Ξ : BC.LftCtx) (k : Nat) (γs : List Lifetime),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → BC.Fresh k γs Ξ.lifetimes →
    BC.Fresh k (γs.map σ.applyLft) (liftContext Γ_bc Ξ σ.applyLft).lifetimes ∧
      ∀ γ ∈ γs, σ.applyLft γ ∉ Γ_l.live

private theorem operandSymbolicIds_empty (op : BC.Operand) : operandSymbolicIds op = ∅ := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandSymbolicIds op = ∅)
    (motive_2 := fun ops => ops.foldl (fun acc op => acc ∪ operandSymbolicIds op) ∅ = ∅)
  case move => intro p; simp only [operandSymbolicIds]
  case copy => intro p; simp only [operandSymbolicIds]
  case lit => intro lv; simp only [operandSymbolicIds]
  case tuple => intro ops ih; simpa only [operandSymbolicIds] using ih
  case cons => intro T n τs ops ih; simpa only [operandSymbolicIds] using ih
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simpa only [List.foldl_cons, ih, Finset.union_empty] using ihs

private theorem rvalueSymbolicIds_eq (rv : BC.Rvalue) : rvalueSymbolicIds rv = rv.symbolicIds := by
  cases rv with
  | op op | unOp u op | cast op τ | new op => exact operandSymbolicIds_empty op
  | mutBorrow p | shrBorrow p | resBorrow p | fnPtr p => rfl
  | binOp o a b =>
      simp only [rvalueSymbolicIds, operandSymbolicIds_empty, Finset.union_empty, BC.Rvalue.symbolicIds]

mutual
private theorem statementSymbolicIds_eq (s : BC.Statement) :
    statementSymbolicIds s = BC.Statement.symbolicIds s := by
  cases s with
  | assign p rv => exact rvalueSymbolicIds_eq rv
  | abort | free p | «return» | «break» n | «continue» n | nop => rfl
  | callPtr p op αs ops =>
      have hempty : ops.foldl (fun acc op => acc ∪ operandSymbolicIds op) ∅ = ∅ := by
        induction ops with
        | nil => rfl
        | cons op ops ih =>
            simpa only [List.foldl_cons, operandSymbolicIds_empty, Finset.union_empty] using ih
      rw [statementSymbolicIds, BC.Statement.symbolicIds, operandSymbolicIds_empty, hempty,
        Finset.union_empty]
  | call p f αs τs ops =>
      have hempty : ops.foldl (fun acc op => acc ∪ operandSymbolicIds op) ∅ = ∅ := by
        induction ops with
        | nil => rfl
        | cons op ops ih =>
            simpa only [List.foldl_cons, operandSymbolicIds_empty, Finset.union_empty] using ih
      simp only [statementSymbolicIds, BC.Statement.symbolicIds, hempty, Finset.union_empty]
  | switch p bs fallback =>
      rw [statementSymbolicIds, BC.Statement.symbolicIds,
        literalBranchSymbolicIds_eq bs, fallbackSymbolicIds_eq fallback]
  | «match» p bs => exact constructorBranchSymbolicIds_eq bs
  | loop b => exact blockSymbolicIds_eq b
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

private theorem blockSymbolicIds_eq (b : BC.Block) : blockSymbolicIds b = BC.Block.symbolicIds b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [blockSymbolicIds, BC.Block.symbolicIds, statementSymbolicIds_eq s, blockSymbolicIds_eq b]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem literalBranchSymbolicIds_eq (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    literalBranchSymbolicIds bs = BC.Statement.symbolicIdsLitBranches bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchSymbolicIds, BC.Statement.symbolicIdsLitBranches]
      congr
      funext k
      exact blockSymbolicIds_eq (get k.1 k.2)
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem constructorBranchSymbolicIds_eq (bs : BC.PartialMap Nat BC.Block) :
    constructorBranchSymbolicIds bs = BC.Statement.symbolicIdsCtorBranches bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchSymbolicIds, BC.Statement.symbolicIdsCtorBranches]
      congr
      funext k
      exact blockSymbolicIds_eq (get k.1 k.2)
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallbackSymbolicIds_eq (fallback : Option BC.Block) :
    fallbackSymbolicIds fallback = BC.Statement.symbolicIdsFallback fallback := by
  cases fallback with
  | none => rfl
  | some b => exact blockSymbolicIds_eq b
termination_by BC.Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

theorem callee_source_symbolicIds_empty {D : BC.DeclCtx} {f_d : BC.FunDecl}
    (hwf : f_d.WellFormed D) : blockSymbolicIds f_d.body ∪ f_d.output.symbolicIds = ∅ := by
  obtain ⟨-, -, -, -, -, -, -, hsignature, hbody, -⟩ := hwf
  rw [blockSymbolicIds_eq, hbody,
    hsignature _ (List.mem_append_right _ (List.mem_singleton_self _)), Finset.union_empty]





/-- Build every interface from the actual CALL clauses and freshness.
No runtime statement/block witness is an input to this construction. -/
theorem callee_sourceTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_l : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env}
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hcons_caller : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hlenτ : f_d.typeVars.length = τs.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ_l αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hτsym : ∀ τ ∈ τs, τ.symbolicIds = ∅)
    (hlLive : ∀ τ ∈ τs, τ.LiveLifetimes Γ_bc)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ_bc)
    (hmove : ∀ j τ, τs[j]? = some τ → f_d.varIsMove j = true → τ.Moveable D Δ.toBC)
    (hcopy : ∀ j τ, τs[j]? = some τ → f_d.varIsCopy j = true → BC.Copyable D Δ.toBC τ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ_bc ∅ false τ)
    (hsavedValid : ∀ x v, (BC.Binder.named x, v) ∈ saved.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live)
    (hΓ₀ : Γ₀.frozen ⊆ Γ_l.live) :
    SourceTransport D Δ Γ₀ Γ_bc Γ_l f_d σ saved := by
  have hfresh_bc : SubstFresh σ.applyLft f_d Γ_bc αs τs saved :=
    ⟨hfresh.1, fun α hα => ⟨fun hm => (hfresh.2 α hα).1 (hcons_caller.live_sub hm),
      (hfresh.2 α hα).2⟩⟩
  have hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ_bc := fun τ hτ => (hlLive τ hτ).allValid
  have hcl : ∀ a, (σ.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))).closed
    · have : σ.ty a = .var a := hfallback a ha
      rw [this]
      trivial
  have hZτ : ∀ a, (σ.ty a).fullLifetimes ⊆ BC.Tys.fullLifetimes τs := by
    intro a x hx
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_,
        List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)), hx⟩)
    · have : σ.ty a = .var a := hfallback a ha
      rw [this] at hx
      simp [BC.Ty.fullLifetimes] at hx
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ.toBC := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  have hσsym : ∀ a, (σ.applyTy a).symbolicIds = ∅ := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact hτsym _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
    · rw [hfallback a ha]
      simp [BC.Ty.symbolicIds]
  have hsourceLive (Ξ : BC.LftCtx)
      (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) :
      ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α :=
    fun α ha => Ξ.frozenLive (hs α ha)
  have hm (Ξ : BC.LftCtx) (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) :=
    liftContext_source_morphism hσlft hfresh_bc (hsourceLive Ξ hs)
  have hwv (τ : BC.Ty) (hτ : τ.WellFormed D f_d.tyVarCtx) :
      (τ.subst σ).WellFormed D Δ.toBC :=
    callee_wellFormed_subst hD hwf.2.1 hlenτ.symm hσty hw hτ
  have hlv (Ξ : BC.LftCtx) (τ : BC.Ty) (hτ : τ.ValidLifetimes Ξ) :
      (τ.subst σ).ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) :=
    callee_allValid_subst hσty hfallback hcl hl hτ
  have hcopyValid (Ξ : BC.LftCtx) :
      ∀ j τ, τs[j]? = some τ → f_d.varIsCopy j = true →
        τ.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) := by
    intro j τ hj _
    have hjv : j < f_d.typeVars.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    have hτ := hσty j _ (List.getElem?_eq_getElem hjv)
    rw [hj] at hτ
    obtain rfl := Option.some.inj hτ
    simpa only [BC.Ty.subst, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy] using
      hlv Ξ (.var f_d.typeVars[j]) (BC.Ty.ValidLifetimes_var.mpr trivial)
  have hcopyA (Ξ : BC.LftCtx) {υ υ' : BC.Ty} (hc : BC.Copy D f_d.tyVarCtx υ υ') :
      ∃ υ_a, BC.Copy D Δ.toBC (υ.subst σ) υ_a ∧
        CopyApprox D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) υ_a (υ'.subst σ) :=
    callee_copy_subst_approx hσty hcopy (hcopyValid Ξ) hc
  have hforget : ∀ (Ξ : BC.LftCtx) (τ : BC.Ty) (inside : Bool),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      τ.WellFormedLayout D f_d.tyVarCtx →
      BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside τ →
      BC.Forgettable D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) ∅ inside (τ.subst σ) := by
    intro Ξ τ inside hs ha hf'
    simpa only [Finset.image_empty] using
      forgettable_subst hD f_d.typeVars.toFinset (hm Ξ hs) (type_variable_forget_support f_d)
        (type_variable_names_support f_d)
        (callee_type_variable_forgettable hD hσty hw hl hf
          (fun _ hc => liftContext_caller_constraint hc))
        (callee_type_variable_wellFormed hσty hw) htypes ha hf'
  have hrv : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (rv : BC.Rvalue) (τ : BC.Ty),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalRv D f_d.tyVarCtx Ξ Ω rv τ Ω' →
      ∃ τ_a, BC.EvalRv D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (substEnv σ Ω)
        (rv.subst σ) τ_a (substEnv σ Ω') ∧
        CopyApprox D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) τ_a (τ.subst σ) := by
    intro Ξ Ω Ω' rv τ hs hwΩ he
    have hlift : ∀ α, BC.LftLive Ξ α → BC.LftLive (liftContext Γ_bc Ξ σ.applyLft) (σ.applyLft α) :=
      fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
    refine evalRv_subst hD (hm Ξ hs) hlift hcl hwv (hlv Ξ)
      (fun υ hu => callee_allLive_subst hσty hfallback hcl hlLive hu)
      (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ hu => callee_copyable_subst hσty hcopy hu)
      (fun υ υ' hc => hcopyA Ξ hc)
      ((liftContext Γ_bc Ξ σ.applyLft).live ∪ BC.Tys.fullLifetimes τs)
      (fun a => (hZτ a).trans Finset.subset_union_right) ?_
      (fun a ha => value_subst_symbolicIds_empty hσsym ha) ?hoff he hwΩ
    case hoff =>
      intro y hy
      have hyf : y ∉ f_d.lifetimes := fun h =>
        hy (BC.LftCtx.live_sub_lifetimes _ _ (Ξ.frozenLive (hs y h)))
      have hF := hfresh_bc.2 y hyf
      have hinj : ∀ x, σ.applyLft x = σ.applyLft y → x = y := by
        intro x he
        by_cases hx : x ∈ f_d.lifetimes
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          have hm' := List.mem_of_getElem? (hσlft i _ (List.getElem?_eq_getElem hi))
          exact (hF.2.1 (he ▸ hm')).elim
        · exact hfresh_bc.1 x y hx hyf he
      have hnotlive : σ.applyLft y ∉ (liftContext Γ_bc Ξ σ.applyLft).live := by
        intro h
        rcases (liftContext_live _ _ _ _).mp h with h | ⟨β, hβ, he⟩
        · exact hF.1 h
        · exact hy (hinj β he ▸ BC.LftCtx.live_sub_lifetimes _ _ hβ)
      refine ⟨fun h => hnotlive (BC.LftCtx.lifetimes_sub_live _ _ h), fun h => ?_, hinj⟩
      rcases Finset.mem_union.mp h with h | h
      · exact hnotlive h
      · obtain h | ⟨v, hv, h⟩ := BC.Tys.mem_foldl_union_iff.mp h
        · simp at h
        · exact (hfull y hyf).1 v hv h
    intro Ξ₁ βs C g a hβ hmor ha hfa
    have hvars : ∀ x, BC.TyVarForget f_d.tyVarCtx x →
        BC.Forgettable D Δ.toBC ((liftContext Γ_bc Ξ σ.applyLft).extend βs C) ∅ false
          ((⟨g, σ.ty⟩ : BC.RenSubst).applyTy x) := by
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
      (βs : List Lifetime) (υs : List BC.Ty) (ops : List BC.Operand) (Out : Set BC.Outcome),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.call p g βs υs ops) Out →
      ∃ Ω', Out = {.state .unit Ξ Ω'} ∧
        BC.EvalStmt D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (substEnv σ Ω)
          (.call p g (βs.map σ.applyLft) (υs.map (BC.Ty.subst σ))
            (ops.map (BC.Operand.subst σ)))
          {.state .unit (liftContext Γ_bc Ξ σ.applyLft) (substEnv σ Ω')} ∧
        ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro Ξ Ω p g βs υs ops Out hs hwΩ he
    apply evalCall_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)) hcl
      hwv (fun υ hu => callee_allLive_subst hσty hfallback hcl hlLive hu)
      (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ hu => callee_copyable_subst hσty hcopy hu)
      (fun υ υ' hc => hcopyA Ξ hc) ?_ ?_ he hwΩ
    · intro a b ha hb hsub
      simpa only [Finset.image_empty] using
        callee_subtype_subst hD hσlft hσty hfresh_bc (hsourceLive Ξ hs)
          hw hl hf ha.toLayout hsub
    · intro a inside ha hf'
      exact hforget Ξ a inside hs ha.toLayout hf'
  have hcallPtr : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (o : BC.Operand)
      (βs : List Lifetime) (ops : List BC.Operand) (Out : Set BC.Outcome),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.callPtr p o βs ops) Out →
      ∃ Ω', Out = {.state .unit Ξ Ω'} ∧
        BC.EvalStmt D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (substEnv σ Ω)
          (.callPtr p (o.subst σ) (βs.map σ.applyLft)
            (ops.map (BC.Operand.subst σ)))
          {.state .unit (liftContext Γ_bc Ξ σ.applyLft) (substEnv σ Ω')} ∧
        ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro Ξ Ω p o βs ops Out hs hwΩ he
    apply evalCallPtr_subst hD (hm Ξ hs)
      (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)) hcl
      hwv (fun υ hu => callee_moveable_subst hσty hmove hu)
      (fun υ υ' hc => hcopyA Ξ hc) ?_ ?_
      (fun υ hu => callee_allLive_subst hσty hfallback hcl hlLive hu) he hwΩ
    · intro a b ha hb hsub
      simpa only [Finset.image_empty] using
        callee_subtype_subst hD hσlft hσty hfresh_bc (hsourceLive Ξ hs)
          hw hl hf ha.toLayout hsub
    · intro a inside ha hf'
      exact hforget Ξ a inside hs ha.toLayout hf'
  have hle : ∀ Ξ Ξ' : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
      (liftContext Γ_bc Ξ σ.applyLft).Le (liftContext Γ_bc Ξ' σ.applyLft) := by
    intro Ξ Ξ' hs he
    exact liftContext_le hσlft hfresh_bc (fun α ha => Ξ'.frozenLive (he.2.1 α (hs α ha))) he
  have hargsSym : ∀ a, (σ.applyTy a).symbolicIds = ∅ := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ha
      exact hτsym _ (List.mem_of_getElem? (hσty j a (List.getElem?_eq_some_iff.mpr ⟨hj, hget⟩)))
    · rw [hfallback a ha]
      simp only [BC.Ty.symbolicIds]
  have hinstValid : ∀ (ν : SymbolicId → SymbolicId), Function.Injective ν → ∀ (Ξ : BC.LftCtx)
      (q : BC.Ty), q.ValidLifetimes Ξ →
      (instantiateValueWithSymbolicIds ν σ q).ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) := by
    intro ν hν Ξ q hq
    obtain ⟨η, hη⟩ := exists_callerImage_permutation saved hν hfallback
    rw [← instantiateValueWithSymbolicIds_conjugate ν σ η hη q, allValidLifetimes_substSymbolicIds]
    exact hlv Ξ _ ((allValidLifetimes_substSymbolicIds _ Ξ q).mpr hq)
  have hreveal : ∀ (Ξ : BC.LftCtx) (k : Nat) (γs : List Lifetime),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → BC.Fresh k γs Ξ.lifetimes →
      BC.Fresh k (γs.map σ.applyLft) (liftContext Γ_bc Ξ σ.applyLft).lifetimes ∧
        ∀ γ ∈ γs, σ.applyLft γ ∉ Γ_l.live := by
    intro Ξ k γs hsig hfreshγ
    have hnotsig : ∀ γ ∈ γs, γ ∉ f_d.lifetimes := by
      intro γ hγ hs
      have hm' : γ ∈ γs.toFinset ∩ Ξ.lifetimes := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr hγ,
          (BC.LftCtx.mem_lifetimes_iff_live Ξ).mpr (hsourceLive Ξ hsig γ hs)⟩
      rw [hfreshγ.2.2] at hm'
      exact Finset.notMem_empty γ hm'
    refine ⟨⟨by rw [List.length_map, hfreshγ.1], ?_, ?_⟩,
      fun γ hγ => (hfresh.2 γ (hnotsig γ hγ)).1⟩
    · exact hfreshγ.2.1.map_on
        (fun x hx y hy he => hfresh_bc.1 x y (hnotsig x hx) (hnotsig y hy) he)
    · apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx₁)
      have hl' := (liftContext_source_live_iff hσlft hfresh_bc (hsourceLive Ξ hsig) γ).mp
        ((BC.LftCtx.mem_lifetimes_iff_live _).mp hx₂)
      have hm' : γ ∈ γs.toFinset ∩ Ξ.lifetimes := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr hγ, (BC.LftCtx.mem_lifetimes_iff_live Ξ).mpr hl'⟩
      rw [hfreshγ.2.2] at hm'
      exact Finset.notMem_empty γ hm'
  refine ⟨?_, hm, ?_, ?_, hle, ?_, hsavedValid, fun α hα => (hfresh.2 α hα).1, ?_,
    hargsSym, hcl, hreveal⟩
  · intro ν₀ runtimeEntry callerContinuation
    obtain ⟨hinputs, hbody⟩ :
        (∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.symbolicIds = ∅) ∧
        BC.Block.symbolicIds f_d.body = ∅ := by
      exact ⟨hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1⟩
    have hout : f_d.output.symbolicIds = ∅ := hinputs _ (by simp)
    have henv : f_d.env.symbolicIds = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain hs | ⟨p, hp, hs⟩ := (mem_foldl_union
        (fun p : String × BC.Ty => p.2.symbolicIds) f_d.env.bindings ∅ s).mp hs
      · exact Finset.notMem_empty s hs
      · simp only [BC.FunDecl.env, List.mem_append, List.mem_map,
          List.mem_reverse, List.mem_singleton] at hp
        rcases hp with (⟨q, hq, rfl⟩ | hp) | rfl
        · simp only [BC.Ty.symbolicIds, Finset.notMem_empty] at hs
        · have he := hinputs p.2 (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
          simp only [he, Finset.notMem_empty] at hs
        · simp only [BC.Ty.symbolicIds, Finset.notMem_empty] at hs
    simp only [PreparedSourceNamespace, henv, blockSymbolicIds_eq, hbody, hout,
      Finset.union_empty, Finset.image_empty, Finset.disjoint_empty_left]
  · intro ν imported protectedSymbols Ξ Ω Ω_a s Out hν himport hatomic hprotected
      hprotectedEmpty hprepared he hs hwΩ hwa hr
    have hsymS : statementSymbolicIds s = ∅ := by
      subst hprotectedEmpty
      simpa only [Finset.image_empty, Finset.subset_empty] using hprotected
    have hrefl : BC.Env.Subtype D f_d.tyVarCtx Ξ Ω Ω := by
      apply BC.Env.Subtype.iff_forall₂.mpr
      apply List.forall₂_same.mpr
      intro p hp
      exact ⟨rfl, BC.Subtype.refl' p.2⟩
    obtain ⟨ρ, hρ, hrename, hfix, hprepared₀⟩ :=
      envSubtype_prepare hD hprepared hwΩ hrefl
    have hpreparedEnd (E : BC.Env) :
        PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν)
          (E.substSymbolicIds ρ) := by
      apply Finset.disjoint_left.mpr
      intro a ha hf
      obtain ha | ha := Finset.mem_union.mp ha
      · rw [BC.Env.symbolicIds_substSymbolicIds] at ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        exact hρ.2.2 b hf
      · exact Finset.disjoint_left.mp hprepared (Finset.mem_union_right Ω.symbolicIds ha) hf
    have hrρ : BC.Env.LayoutEquivalent D Ω_a
        (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ)) := by
      simpa only [hfix] using hr
    obtain ⟨η, hη⟩ := exists_callerImage_permutation saved hν hfallback
    have himages (a : String) : (σ.applyTy a).symbolicIds ⊆ imported := by
      intro symbol hsymbol
      by_cases ha : a ∈ f_d.typeVars
      · apply himport
        apply Finset.mem_union_right
        exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ symbol).mpr
          (Or.inr ⟨a, ha, hsymbol⟩)
      · simp only [hfallback a ha, BC.Ty.symbolicIds, Finset.notMem_empty] at hsymbol
    have havoid : ∀ symbol a, ρ symbol ∉ ((σ.applyTy a).substSymbolicIds ν).symbolicIds := by
      intro symbol a hmem
      rw [BC.Ty.symbolicIds_substSymbolicIds] at hmem
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
      exact hρ.2.2 symbol (heq ▸ Finset.mem_image.mpr ⟨t, himages a ht, rfl⟩)
    have hfixS : statementWithSymbolicIds ρ s = s :=
      checking_statement_fixed ρ s
        (fun a ha => hρ.2.1 a (Finset.mem_union_right _ (hprotected ha)))
    have hrawCall (Ξ₀ : BC.LftCtx) (hs₀ : ∀ α ∈ f_d.lifetimes, α ∈ Ξ₀.frozen)
        {E E' p f αs τs ops}
        (hwE : ∀ q ∈ E.bindings, q.2.WellFormedV D f_d.tyVarCtx)
        (hE : BC.EvalStmt D f_d.tyVarCtx Ξ₀ E (.call p f αs τs ops)
          {.state .unit Ξ₀ E'}) :
        BC.EvalStmt D Δ.toBC (liftContext Γ_bc Ξ₀ σ.applyLft) (substEnv σ E)
          (.call p f (αs.map σ.applyLft) (τs.map (BC.Ty.subst σ))
            (ops.map (BC.Operand.subst σ)))
          {.state .unit (liftContext Γ_bc Ξ₀ σ.applyLft) (substEnv σ E')} := by
      obtain ⟨E'', hOutE, htarget, hwE'⟩ := hcall Ξ₀ E p f αs τs ops _ hs₀ hwE hE
      have heq : E' = E'' := state_singleton_env_eq hOutE
      subst E''
      exact htarget
    have hrawCallPtr (Ξ₀ : BC.LftCtx) (hs₀ : ∀ α ∈ f_d.lifetimes, α ∈ Ξ₀.frozen)
        {E E' p o βs ops}
        (hwE : ∀ q ∈ E.bindings, q.2.WellFormedV D f_d.tyVarCtx)
        (hE : BC.EvalStmt D f_d.tyVarCtx Ξ₀ E (.callPtr p o βs ops)
          {.state .unit Ξ₀ E'}) :
        BC.EvalStmt D Δ.toBC (liftContext Γ_bc Ξ₀ σ.applyLft) (substEnv σ E)
          (.callPtr p (o.subst σ) (βs.map σ.applyLft)
            (ops.map (BC.Operand.subst σ)))
          {.state .unit (liftContext Γ_bc Ξ₀ σ.applyLft) (substEnv σ E')} := by
      obtain ⟨E'', hOutE, htarget, hwE'⟩ := hcallPtr Ξ₀ E p o βs ops _ hs₀ hwE hE
      have heq : E' = E'' := state_singleton_env_eq hOutE
      subst E''
      exact htarget
    have M_r := renamedCheckingBodyMap (f_d := f_d) ρ hD hρ.1
    obtain ⟨Out_r, hchecking, hCr⟩ := M_r.statement hD he hsymS hs hwΩ (Ω.substSymbolicIds ρ)
      (env_wellFormed_substSymbolicIds ρ hwΩ) (.refl _)
    obtain ⟨Out_a, htarget, hCa⟩ := instantiated_atomic_statement (f_d := f_d)
      (fun Ξ₀ => liftContext Γ_bc Ξ₀ σ.applyLft) ν ρ σ η hD hη hargsSym hwv hm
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
          simpa only [mappedCheckingOutcome, outcomeWithSymbolicIds, id_eq] using hrel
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
      callee_prepared_envSubtype hD hwf.2.1 hlenτ hσlft hσty hfallback hfresh_bc
        hw hl hf hν hprepared hs hwΩ he
    have hfix : Ω.substSymbolicIds ρ = Ω := by
      calc
        Ω.substSymbolicIds ρ = Ω.substSymbolicIds id :=
          Ω.substSymbolicIds_congr (fun s hs => hρ.2.1 s (Finset.mem_union_left _ hs))
        _ = Ω := BC.Env.substSymbolicIds_id Ω
    rw [hfix] at hinst
    obtain ⟨η, hη⟩ := exists_callerImage_permutation saved hν hfallback
    refine ⟨ρ, hρ, hchecking, hr.subtype_leftV hD hwa ?_ hinst, hp⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact instantiateValueWithSymbolicIds_wellFormed ν σ η hη hwv (hwΩ q hq)
  · intro ν Ξ Ω hν hv x τ hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact hinstValid ν hν Ξ q.2 (hv q.1 q.2 hq)
  · intro Φ ν₀ ν imported protectedSymbols Ξ Ξ' Ω_s Ω_s' Γ_rt E hν₀ hν hagree himport
      hprepared hprotectedEmpty hs hwΩ hcons hfrz_rt hiso hvalid_bc hi hb hv hframe he
    subst protectedSymbols
    simp only [Finset.union_empty] at hagree ⊢
    obtain ⟨ρ, hρ, hchecking, hinst, hfix, -, -, hprepared'⟩ :=
      callee_prepared_reorg hD hwf.2.1 hlenτ hσlft hσty hfallback hfresh_bc hfull hs
        hw hl heargs hf hν₀ himport hprepared hwΩ he
    have himages : ∀ a, (σ.applyTy a).symbolicIds ⊆ imported := by
      intro a s hs
      by_cases ha : a ∈ f_d.typeVars
      · apply himport
        apply Finset.mem_union_right
        exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
          (.inr ⟨a, ha, hs⟩)
      · simp only [hfallback a ha, BC.Ty.symbolicIds, Finset.notMem_empty] at hs
    obtain ⟨η, hη⟩ := exists_namespace_permutation hν₀ imported
    have hηimages : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν₀ :=
      fun a => BC.Ty.substSymbolicIds_congr _ (fun s hs => hη s (himages a hs))
    let θ : SymbolicId → SymbolicId := η.symm ∘ ρ
    have hθ : Function.Injective θ := η.symm.injective.comp hρ.1
    have havoid : ∀ s, η (θ s) ∉ imported.image ν₀ := by
      intro s
      simpa only [θ, Function.comp_apply, Equiv.apply_symm_apply] using hρ.2.2 s
    have hconj (Ω : BC.Env) :
        runtimeSourceEnv η θ σ Ω = instantiateEnvWithSymbolicIds ν₀ σ (Ω.substSymbolicIds ρ) := by
      unfold runtimeSourceEnv θ
      rw [← BC.Env.substSymbolicIds_comp]
      exact instantiateEnvWithSymbolicIds_conjugate ν₀ σ η hηimages (Ω.substSymbolicIds ρ)
    have hb' : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν)
        (runtimeSourceEnv η θ σ Ω_s) := by
      rw [hconj, hfix]
      exact hb
    have houter : ∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
        ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live :=
      outer_validBC_of_frameTransportOn hframe hsavedValid
    obtain ⟨⟨E_a, hactual, hlayout, hrt⟩, hs', hwΩ'⟩ :=
      callee_reorg_realization η θ hD hcons_caller hσlft hσty hfallback hfresh hfull hs hw hl
        heargs hf hwv hΓ₀ hθ himages hη havoid hν hagree hwΩ hcons hfrz_rt hiso hvalid_bc houter
        hi hb' hv he
    rw [hconj] at hlayout
    exact ⟨ρ, hρ, hchecking, hinst, ⟨E_a, hactual, hlayout, hrt⟩,
      hs', hwΩ', hprepared'⟩

end BorrowCheck.LLBCA.Call
