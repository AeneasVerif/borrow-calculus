module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar

/-!
# `var_frozen` across the End phase

The producers of `Env.ReorgInvariant` carry `var_frozen` from the phase's entry state by the
V library (`Sim/Environment/VarFrozen.lean`), instead of reading it off the well-formedness
(`Env.VarPayloadsFrozen.of_wellFormed`, false under `Γ^Ω`). Body-independent.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `Env.ReorgInvariant.PreFlip.toReorg` with `var_frozen` supplied by its preservation. -/
theorem Env.ReorgInvariant.PreFlip.toReorgV {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω : Env}
    (h : Env.ReorgInvariant.PreFlip D Δ Γ Alpha Ω'_r Ω) (hvf : Env.VarPayloadsFrozen Γ Ω) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω :=
  ⟨h.group, h.endable, h.allValid, h.bcEnd, h.wellFormed, h.anonDroppable, h.cyclicResPairsUnderVar,
    h.borrowDepAcyclic, h.hiddenWf, h.pinnedLinks, hvf, h.anchorsAcyclic, h.upWf⟩

/-- A write outside the variable payloads that keeps the written value's payloads keeps
    `var_frozen` (the `var_frozen` twin of `Env.CyclicResPairsUnderVar.envWrite_no_var`). -/
theorem Env.VarPayloadsFrozen.write_samePayloads {Γ : LftCtx} {Ω Ω' : Env} {π : Path}
    {old new : Value} (h : Env.VarPayloadsFrozen Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hπ : PathElem.var ∉ π.projs)
    (hpay : Call.varPayloads new = Call.varPayloads old) : Env.VarPayloadsFrozen Γ Ω' :=
  h.write hw hπ fun w hw' => h.read hr w (hpay ▸ hw')

/-- Bindings with the same variable payloads, position by position, keep `var_frozen` (the
    `var_frozen` twin of `Env.CyclicResPairsUnderVar.of_lookup_varPayloads`). -/
theorem Env.VarPayloadsFrozen.of_lookup_varPayloads {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.VarPayloadsFrozen Γ Ω)
    (he : ∀ i, Option.Rel (fun v w => Call.varPayloads v = Call.varPayloads w)
      (Ω.lookup i) (Ω'.lookup i)) : Env.VarPayloadsFrozen Γ Ω' :=
  Env.VarPayloadsFrozen.of_read fun {π} _ _ hr => by
    cases hr with
    | base hl hi =>
        have hh := he π.pos
        rw [hl] at hh
        cases hget : Ω.lookup π.pos with
        | none => rw [hget] at hh; cases hh
        | some v =>
            rw [hget] at hh
            cases hh with
            | some hp =>
                have hm := Call.read_var_mem_payloads hi
                rw [← hp] at hm
                exact h.read (π := ⟨π.pos, []⟩) (.base hget (.base rfl rfl)) _ hm

/-- Payloads moved from the source keep `var_frozen` (the `var_frozen` twin of
    `Env.CyclicResPairsUnderVar.of_moved_varPayloads`). -/
theorem Env.VarPayloadsFrozen.of_moved_varPayloads {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.VarPayloadsFrozen Γ Ω)
    (hback : ∀ payload, (∃ p ∈ Ω'.bindings, payload ∈ Call.varPayloads p.2) →
      ∃ p ∈ Ω.bindings, payload ∈ Call.varPayloads p.2) : Env.VarPayloadsFrozen Γ Ω' :=
  h.transport subset_rfl fun p' hp' w hw => hback w ⟨p', hp', hw⟩

/-- Two writes outside the variable payloads, the first payload-free and the second moving the
    payloads of the first overwritten value, keep `var_frozen` (the `var_frozen` twin of
    `Env.CyclicResPairsUnderVar.transfer_two_writes`). -/
theorem Env.VarPayloadsFrozen.two_writes {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env} {π₀ π₁ : Path}
    {old₀ new₀ new₁ : Value} (h : Env.VarPayloadsFrozen Γ Ω)
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω₂)
    (hn₀ : PathElem.var ∉ π₀.projs) (hn₁ : PathElem.var ∉ π₁.projs)
    (hnew₀ : Call.varPayloads new₀ = [])
    (hmove : Call.varPayloads new₁ = Call.varPayloads old₀) : Env.VarPayloadsFrozen Γ Ω₂ :=
  (h.write hw₀ hn₀ (by simp [hnew₀])).write hw₁ hn₁ fun w hw => h.read hr₀ w (hmove ▸ hw)

end BorrowCheck.LLBCA

end
