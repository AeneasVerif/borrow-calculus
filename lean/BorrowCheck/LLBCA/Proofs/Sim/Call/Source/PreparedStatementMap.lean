module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementComposition
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementBranches

@[expose] public section

namespace BorrowCheck.LLBCA.Call


theorem instantiateValue_identity (v : BC.Value) :
    instantiateValueWithSymbols id ⟨id, BC.Value.var⟩ v = v := by
  have hη : ∀ a, ((BC.Subst.mk id BC.Value.var).applyTy a).substSymbols (Equiv.refl SymbolId) =
      ((BC.Subst.mk id BC.Value.var).applyTy a).substSymbols id := by
    intro a
    simp only [BC.Subst.applyTy, BC.Value.substSymbols]
  rw [← instantiateValueWithSymbols_conjugate id ⟨id, BC.Value.var⟩ (Equiv.refl SymbolId) hη v]
  change ((v.substSymbols id).subst ⟨id, BC.Value.var⟩).substSymbols id = v
  simp only [BC.Value.substSymbols_id, value_subst_identity]

theorem instantiateEnv_identity (Ω : BC.Env) :
    instantiateEnvWithSymbols id ⟨id, BC.Value.var⟩ Ω = Ω := by
  cases Ω with
  | mk ps =>
      simp [instantiateEnvWithSymbols, instantiateValue_identity]

theorem substEnv_identity (Ω : BC.Env) : substEnv ⟨id, BC.Value.var⟩ Ω = Ω := by
  cases Ω with
  | mk ps =>
      simp [substEnv, value_subst_identity]

theorem instantiateOperand_identity (op : BC.Operand) :
    instantiateOperandWithSymbols id ⟨id, BC.Value.var⟩ op = op := by
  have hl : (BC.Subst.mk id BC.Value.var).applyLft = id := by
    funext α
    simp only [BC.Subst.applyLft]
  have hv : BC.Value.subst ⟨id, BC.Value.var⟩ = id := funext value_subst_identity
  apply BC.Operand.rec
    (motive_1 := fun op => instantiateOperandWithSymbols id ⟨id, BC.Value.var⟩ op = op)
    (motive_2 := fun ops =>
      ops.map (instantiateOperandWithSymbols id ⟨id, BC.Value.var⟩) = ops)
    (t := op)
  case move | copy | lit =>
    intros
    simp only [instantiateOperandWithSymbols]
  case tuple =>
    intro ops ih
    simp only [instantiateOperandWithSymbols, ih]
  case cons =>
    intro T n αs ts ops ih
    simp only [instantiateOperandWithSymbols, ih, hl, hv, List.map_id]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem instantiateRvalue_identity (rv : BC.Rvalue) :
    instantiateRvalueWithSymbols id ⟨id, BC.Value.var⟩ rv = rv := by
  cases rv with
  | op op | unOp u op | new op =>
      simp only [instantiateRvalueWithSymbols, instantiateOperand_identity]
  | fnPtr f αs τs =>
      have hl : (BC.Subst.mk id BC.Value.var).applyLft = id := rfl
      have hv : BC.Value.subst ⟨id, BC.Value.var⟩ = id := funext value_subst_identity
      have hr : BC.LftVar.rename id = id := by
        funext v
        cases v with
        | free α => rfl
        | bound b => rfl
      simp only [instantiateRvalueWithSymbols, hl, hv, hr, List.map_id]
  | binOp o a b =>
      simp only [instantiateRvalueWithSymbols, instantiateOperand_identity]
  | mutBorrow p | shrBorrow p | resBorrow p => rfl

mutual
theorem instantiateStatement_identity (s : BC.Statement) :
    instantiateStatementWithSymbols id ⟨id, BC.Value.var⟩ s = s := by
  cases s with
  | assign p rv =>
      simp only [instantiateStatementWithSymbols, instantiateRvalue_identity]
  | abort | free p | «return» | «break» n | «continue» n | nop => rfl
  | call p f αs ts ops =>
      have hl : (BC.Subst.mk id BC.Value.var).applyLft = id := by
        funext α
        simp only [BC.Subst.applyLft]
      have hv : instantiateValueWithSymbols id ⟨id, BC.Value.var⟩ = id :=
        funext instantiateValue_identity
      have ho : instantiateOperandWithSymbols id ⟨id, BC.Value.var⟩ = id :=
        funext instantiateOperand_identity
      simp only [instantiateStatementWithSymbols, hl, hv, ho, List.map_id]
  | callPtr p op αs ops =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | switch p bs fallback =>
      rw [instantiateStatementWithSymbols, instantiateLiteralBranches_identity bs,
        instantiateFallback_identity fallback]
  | «match» p bs =>
      rw [instantiateStatementWithSymbols, instantiateConstructorBranches_identity bs]
  | loop b =>
      rw [instantiateStatementWithSymbols, instantiateBlock_identity b]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

theorem instantiateBlock_identity (b : BC.Block) :
    instantiateBlockWithSymbols id ⟨id, BC.Value.var⟩ b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [instantiateBlockWithSymbols, instantiateStatement_identity s, instantiateBlock_identity b]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem instantiateLiteralBranches_identity (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    instantiateLiteralBranchesWithSymbols id ⟨id, BC.Value.var⟩ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [instantiateLiteralBranchesWithSymbols]
      congr
      funext k h
      exact instantiateBlock_identity (get k h)
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem instantiateConstructorBranches_identity (bs : BC.PartialMap Nat BC.Block) :
    instantiateConstructorBranchesWithSymbols id ⟨id, BC.Value.var⟩ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [instantiateConstructorBranchesWithSymbols]
      congr
      funext k h
      exact instantiateBlock_identity (get k h)
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem instantiateFallback_identity (fallback : Option BC.Block) :
    instantiateFallbackWithSymbols id ⟨id, BC.Value.var⟩ fallback = fallback := by
  cases fallback with
  | none => rfl
  | some b =>
      rw [instantiateFallbackWithSymbols, instantiateBlock_identity b]
termination_by BC.Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

theorem renamedCheckingBodyMap
    {D : BC.DeclCtx} {f_d : BC.FunDecl}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed) (hρ : Function.Injective ρ) :
    CheckingBodyMap D f_d.tyVarCtx f_d id
      (fun Ω => Ω.substSymbols ρ) (statementWithSymbols ρ) (blockWithSymbols ρ) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem envSubtype_instantiateRenamed
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} (ν ρ : SymbolId → SymbolId) (σ : BC.Subst)
    (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ E E', (∀ p ∈ E.bindings, p.2.WellFormedV D Δ_s) →
      BC.EnvSubtype D Δ_s Ξ E E' → BC.EnvSubtype D Δ Γ (substEnv σ E) (substEnv σ E'))
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (he : BC.EnvSubtype D Δ_s Ξ Ω Ω') (hc' : ∀ p ∈ Ω'.bindings, p.2.LCv []) :
    BC.EnvSubtype D Δ Γ (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
      (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hwθ := env_wellFormed_substSymbols θ hw
  have hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s := fun q hq =>
    ⟨hc' q hq, envSubtype_wellFormed hD he (fun p hp => (hw p hp).2) q hq⟩
  have heθ := envSubtype_renameSymbols θ hD hw (fun p hp => (hw' p hp).1) he
  have heσ := hraw _ _ hwθ heθ
  have heη := envSubtype_renameSymbols η hD (env_wellFormed_subst hD hσ hwθ)
    (fun p hp => (env_wellFormed_subst hD hσ (env_wellFormed_substSymbols θ hw') p hp).1) heσ
  have hconj (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hη (E.substSymbols ρ)
  simpa only [hconj] using heη

theorem callee_reorg_instantiateRenamed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env}
    (ν ρ : SymbolId → SymbolId) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D f_d.tyVarCtx → (v.subst σ).WellFormed D Δ)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft)
      (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
      (liftContext Γ Ξ' σ.applyLft)
      (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hθ : Function.Injective θ := η.symm.injective.comp hρ
  have havoidθ : ∀ s a, θ s ∉ (σ.applyTy a).symbols := by
    intro s a hs
    have hmem : ρ s ∈ ((σ.applyTy a).substSymbols η).symbols := by
      rw [BC.Value.symbols_substSymbols]
      exact Finset.mem_image.mpr ⟨θ s, hs, η.apply_symm_apply (ρ s)⟩
    rw [hη a] at hmem
    exact havoid s a hmem
  have hraw := callee_reorg_checking hD hσlft hσty hfallback hfresh hsig
    hw hl heargs hf hθ havoidθ hwΩ he
  have hwraw := env_wellFormed_subst hD hσ (env_wellFormed_substSymbols θ hwΩ)
  have hinst := (reorg_renameSymbols η.injective hD hwraw hraw).1
  have hconj (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hη (E.substSymbols ρ)
  simpa only [hconj] using hinst

mutual
theorem checking_statement_fixed (ρ : SymbolId → SymbolId) (s : BC.Statement)
    (h : ∀ a ∈ statementSymbols s, ρ a = a) : statementWithSymbols ρ s = s := by
  cases s with
  | assign p rv =>
      simp only [statementWithSymbols, rvalueWithSymbols_eq_self]
  | abort | free p | «return» | «break» n | «continue» n | nop => rfl
  | call p f αs ts ops =>
      have hv : ∀ v ∈ ts, v.substSymbols ρ = v := by
        intro v hv
        calc
          v.substSymbols ρ = v.substSymbols id := v.substSymbols_congr (fun a ha => h a
            (Finset.mem_union_left _ ((mem_foldl_union BC.Value.symbols ts ∅ a).mpr
              (Or.inr ⟨v, hv, ha⟩))))
          _ = v := BC.Value.substSymbols_id v
      have hvs : ts.map (BC.Value.substSymbols ρ) = ts := by
        calc
          ts.map (BC.Value.substSymbols ρ) = ts.map id := List.map_congr_left hv
          _ = ts := List.map_id ts
      have ho : operandWithSymbols ρ = id := funext (operandWithSymbols_eq_self ρ)
      simp only [statementWithSymbols, hvs, ho, List.map_id]
  | callPtr p op αs ops =>
      have ho : operandWithSymbols ρ = id := funext (operandWithSymbols_eq_self ρ)
      simp only [statementWithSymbols, ho, List.map_id, id_eq]
  | switch p bs fallback =>
      have hb := checking_literalBranches_fixed ρ bs
        (fun a ha => h a (Finset.mem_union_left _ ha))
      have hf := checking_fallback_fixed ρ fallback
        (fun a ha => h a (Finset.mem_union_right _ ha))
      simp only [statementWithSymbols, hb, hf]
  | «match» p bs =>
      simp only [statementWithSymbols, checking_constructorBranches_fixed ρ bs h]
  | loop b => simp only [statementWithSymbols, checking_block_fixed ρ b h]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

theorem checking_block_fixed (ρ : SymbolId → SymbolId) (b : BC.Block)
    (h : ∀ a ∈ blockSymbols b, ρ a = a) : blockWithSymbols ρ b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      have hs := checking_statement_fixed ρ s (fun a ha => h a (Finset.mem_union_left _ ha))
      have hb := checking_block_fixed ρ b (fun a ha => h a (Finset.mem_union_right _ ha))
      simp only [blockWithSymbols, hs, hb]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem checking_literalBranches_fixed (ρ : SymbolId → SymbolId)
    (bs : BC.PartialMap BC.Literal.Val BC.Block)
    (h : ∀ a ∈ literalBranchSymbols bs, ρ a = a) : literalBranchesWithSymbols ρ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchSymbols] at h
      rw [literalBranchesWithSymbols]
      congr
      funext k hk
      exact checking_block_fixed ρ (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem checking_constructorBranches_fixed (ρ : SymbolId → SymbolId)
    (bs : BC.PartialMap Nat BC.Block)
    (h : ∀ a ∈ constructorBranchSymbols bs, ρ a = a) :
    constructorBranchesWithSymbols ρ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchSymbols] at h
      rw [constructorBranchesWithSymbols]
      congr
      funext k hk
      exact checking_block_fixed ρ (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem checking_fallback_fixed (ρ : SymbolId → SymbolId) (b : Option BC.Block)
    (h : ∀ a ∈ fallbackSymbols b, ρ a = a) : fallbackWithSymbols ρ b = b := by
  cases b with
  | none => rfl
  | some b => simp only [fallbackWithSymbols, checking_block_fixed ρ b h]
termination_by BC.Statement.fallbackRank b
decreasing_by statement_rank_decreasing
end

end BorrowCheck.LLBCA.Call
