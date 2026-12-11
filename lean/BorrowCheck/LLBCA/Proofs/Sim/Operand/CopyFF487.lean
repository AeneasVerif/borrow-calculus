module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFEnv487
public import BorrowCheck.BC.Proofs.FieldTypesExists

/-!
# R10.3 of a copied value (round m487A)

`reports/bc3-wA-m487.md`: a copy satisfies R10.3 by construction — LLBCα's Copy-Adt pins a folded
copy at a header whose field types its copied fields satisfy at `∅` (the rule's own premise), and
every other rule copies or drops a single child. So Op-Copy and the copy framing push values
satisfying R10.3, whatever the source.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A copy satisfies R10.3** in any weakening of the copy's context. -/
theorem Copy.ffar_m487A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' : Value}
    (h : Copy D Δ Γ v v') {Γ' : BC.LftCtx} (hle : BC.Ctx.Le Γ Γ') : v'.FFAR D Δ Γ' := by
  induction h with
  | var _ hv' _ _ ih => subst hv'; simpa only [Value.FFAR] using ih
  | lit _ hv' => subst hv'; simp only [Value.FFAR]
  | literalValue _ hv' _ => subst hv'; simp only [Value.FFAR]
  | shrBorrow _ hv' _ _ => subst hv'; simp only [Value.FFAR]
  | tuple _ hv' hlen _ ih =>
      subst hv'
      simp only [Value.FFAR]
      exact Values.FFAR.of_get fun k hk => ih k (by omega)
  | @adt v v' T T_d n cons cons' αs? αs'? τs τs' υs υs' φ φ' _ hv' hlen _ hT _ _ _ _ _
      hfold ih =>
      subst hv'
      refine ⟨fun αs θ₀ T_d' hc hhd hT' k hk hk' => ?_,
        Values.FFAR.of_get fun k hk => ih k (by omega)⟩
      obtain ⟨αs', hαs', -, -, -, hty⟩ := hfold hc
      rw [hhd] at hαs'
      simp only [Option.some.injEq, Prod.mk.injEq] at hαs'
      obtain ⟨rfl, -⟩ := hαs'
      cases hT.unique hT'
      have hk₁ : k < (T_d.ctor n).fields.length := by
        simpa only [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.types,
          List.length_map] using hk'
      have ht := hty _ rfl k hk hk₁
      have heq : (T_d.fieldTypesExists n αs τs' (([] : List Lifetime).map some))[k]'hk' =
          BC.Ty.subst (T_d.substParams αs τs') ((T_d.ctor n).fields[k]'hk₁).type := by
        have h0 := BC.TypeDecl.fieldTypesExists_replicate_none T_d n αs τs' 0
        simp only [List.replicate_zero] at h0
        simp only [List.map_nil, h0, BC.TypeDecl.fieldTypes, BC.Constructor.types,
          List.getElem_map]
      rw [heq]
      exact ht.mono (by simpa only [BC.LftCtx.killOpt] using hle)
  | adtVariants _ hv' hlen _ _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv'
      simp only [Value.FFAR]
      exact Values.FFAR.of_get fun k hk => ih k (by omega)
  | variantsSkip _ _ ih => exact ih
  | shrLoan _ _ ih => exact ih
  | virtualMutLoanSkip _ _ ih => exact ih
  | fakeMutLoanSkip _ _ ih => exact ih
  | activatedResBorrowSkip _ _ ih => exact ih
  | activatedResLoanSkip _ _ ih => exact ih
  | botSkip _ _ ih => exact ih
  | deadMutBorrowSkip _ _ ih => exact ih
  | deadShrBorrowSkip _ _ ih => exact ih
  | symbolicElim _ hv' _ _ => subst hv'; simp only [Value.FFAR]
  | ifThenElseSkip _ _ ih => exact ih
  | ifThenElse _ ht _ _ _ ih => subst ht; simpa only [Value.FFAR] using ih
  | fnPtr _ hv' _ _ _ => subst hv'; simp only [Value.FFAR]

end BorrowCheck.LLBCA

end
