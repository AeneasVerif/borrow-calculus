module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.StructAtDMaps
public import BorrowCheck.LLBCA.Proofs.Typing.FoldedFieldsRecRead

/-!
# R10.3 across a lifetime substitution (G1)

`reports/bc3-wA-m486.md`: a lifetime substitution (Reorg-SubstLifetimes, Reorg-CollapseLifetimes)
keeps R10.3 (`Value.FFAR`), in the substituted context: the folded fields' typings at `∅` are
substituted (`HasType.substLifetimes`, the empty index maps to itself), the declared field types
commute with the substitution (`BC.TypeDecl.fieldTypesExists_substLifetimes`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The node condition across a lifetime substitution. -/
theorem Value.FFRoot.substLifetimes (σ : Lifetime → Lifetime) {Γ : LftCtx}
    [hc : LftSubstCompat σ Γ] {v : Value} (h : v.FFRoot D Δ Γ) :
    (v.substLifetimes σ).FFRoot D Δ (BC.LftCtx.substLifetimesTight σ Γ) := by
  cases v with
  | adt T n cons hd τs vs ηs ζ φ =>
      simp only [Value.substLifetimes, Value.FFRoot]
      intro αs' θ' T_d hcf hhd hT k hk hk'
      cases hd with
      | none => simp at hhd
      | some p =>
          obtain ⟨αs, θ₀⟩ := p
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hhd
          obtain ⟨rfl, rfl⟩ := hhd
          have hcomm := BC.TypeDecl.fieldTypesExists_substLifetimes (σ := σ) (T_d := T_d) (n := n)
            (αs := αs) (τs := τs) (γs := ηs.map some) rfl
          have hγ : (ηs.map σ).map some = (ηs.map some).map (Option.map σ) := by
            simp [Function.comp_def]
          have hk₀ : k < vs.length := by simpa using hk
          have hk₁ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
            simpa only [BC.TypeDecl.length_fieldTypesExists, List.length_map] using hk'
          have ht := HasType.substLifetimes σ (h αs θ₀ T_d hcf rfl hT k hk₀ hk₁)
          rw [BC.LftCtx.substLifetimesTight_kill σ, Finset.image_empty] at ht
          have hαs : αs.map (fun α => α.map σ) = αs.map (Option.map σ) := rfl
          simp only [hγ, hαs, hcomm, List.getElem_map]
          exact ht
  | deadMutBorrow α p₀ p c₀ c o =>
      cases o with
      | none => simp [Value.FFRoot]
      | some w => simp [Value.FFRoot]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | fnPtr | ifThenElse | variants =>
      simp [Value.substLifetimes, Value.FFRoot]
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes, Value.FFRoot]
      | some w => simp [Value.substLifetimes, Value.FFRoot]
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none => simp [Value.FFRoot]
      | some w => simp [Value.FFRoot]

/-- **R10.3 across a lifetime substitution** (G1: Reorg-SubstLifetimes, Reorg-CollapseLifetimes). -/
theorem Value.FFAR.substLifetimes (σ : Lifetime → Lifetime) {Γ : LftCtx}
    [hc : LftSubstCompat σ Γ] {v : Value} (h : v.FFAR D Δ Γ) :
    (v.substLifetimes σ).FFAR D Δ (BC.LftCtx.substLifetimesTight σ Γ) :=
  Value.FFAR.map (Value.childAt_substLifetimes_tuD σ)
    (fun _ hr => hr.substLifetimes σ) h

end BorrowCheck.LLBCA

end
