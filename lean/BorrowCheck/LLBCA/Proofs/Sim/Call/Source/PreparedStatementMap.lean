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


theorem renamedCheckingBodyMap
    {D : BC.DeclCtx} {f_d : BC.FunDecl}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed) (hρ : Function.Injective ρ) :
    CheckingBodyMap D f_d.tyVarCtx f_d id
      (fun Ω => Ω.substSymbols ρ) (statementWithSymbols ρ) (blockWithSymbols ρ) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  -- Missing: the evaluation transports under symbol renaming
  -- (`eval{Rv,Assign,Free,Call,CallPtr}_renameSymbols_layout`) and
  -- `instantiatedCheckingBodyMap`, deleted with the function-pointer port (old versions in
  -- commit 73c9248f, `PreparedStatementMap.lean`/`PreparedStatements.lean`); they have to be
  -- re-proved for the open-binders `Eval-CallPtr`/`Rv-FnPtr` rules before this map exists.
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
  have hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s := envSubtype_wellFormed hD he hw
  have heθ := envSubtype_renameSymbols θ hD hw he
  have heσ := hraw _ _ hwθ heθ
  have heη := envSubtype_renameSymbols η hD (env_wellFormed_subst hD hσ hwθ) heσ
  have hconj (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hη (E.substSymbols ρ)
  simpa only [hconj] using heη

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
