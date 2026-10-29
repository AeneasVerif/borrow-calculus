/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewSatErase — the hidden constraints justified inside a
  value do not depend on the cyclic sets it stores (Lean-only).
-/
module

public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Typing.ViewSat
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBoundedDef

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Two values with the same erasure have the same reads up to erasure. -/
private theorem Read.of_eraseCyclicSets_eq {u v r : Value} {P : PathElems}
    (he : u.eraseCyclicSets = v.eraseCyclicSets) (h : Read v P r) :
    ∃ r', Read u P r' ∧ r'.eraseCyclicSets = r.eraseCyclicSets := by
  have h' := Read.eraseCyclicSets h
  rw [← he] at h'
  obtain ⟨r', hr', hr⟩ := Read.of_eraseCyclicSets h'
  exact ⟨r', hr', hr.symm⟩

private theorem Value.shcOpaque_eraseCyclicSets (v : Value) :
    v.eraseCyclicSets.ShcOpaque ↔ v.ShcOpaque := by
  cases v with
  | bot ow τ =>
      cases ow with
      | none => simp only [Value.eraseCyclicSets]
      | some w => simp only [Value.eraseCyclicSets, Value.ShcOpaque]
  | var | tuple | mutBorrow | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | shrLoan | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | ghost
  | cyclicResLoan | box | adt | ifThenElse | lit | mutLoan | shrBorrow | deadMutBorrow
  | deadShrBorrow | resBorrow | fnPtr => simp only [Value.eraseCyclicSets, Value.ShcOpaque]

/-- The hidden constraints justified inside a value below a lifetime do not depend on the cyclic
    sets it stores. -/
theorem Value.PlainSatBelow.of_eraseCyclicSets {Γ' : LftCtx} {ρ : Lifetime} {u v : Value}
    (he : u.eraseCyclicSets = v.eraseCyclicSets)
    (h : Value.PlainSatBelow Γ' ρ u) : Value.PlainSatBelow Γ' ρ v := by
  refine h.of_reads ?_ ?_ ?_ ?_
  · intro P T n cons αs? τs vs ηs hr
    obtain ⟨r', hr', hrr⟩ := Read.of_eraseCyclicSets_eq he hr
    simp only [Value.eraseCyclicSets] at hrr
    obtain ⟨vs', rfl, -⟩ := Value.eq_adt_of_eraseCyclicSets hrr
    exact ⟨T, n, cons, αs?, τs, vs', hr'⟩
  · intro P ℓ α₀ α τ_p_0 τ_p v_c hr
    obtain ⟨r', hr', hrr⟩ := Read.of_eraseCyclicSets_eq he.symm hr
    simp only [Value.eraseCyclicSets] at hrr
    obtain ⟨w', rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hrr
    exact ⟨ℓ, α, τ_p_0, τ_p, w', hr'⟩
  · intro P res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs hr
    obtain ⟨r', hr', hrr⟩ := Read.of_eraseCyclicSets_eq he.symm hr
    simp only [Value.eraseCyclicSets] at hrr
    obtain ⟨w', rfl, -⟩ := Value.eq_resLoan_of_eraseCyclicSets hrr
    exact ⟨res, ℓ, α, τ_p, w', vis, β₀, β, τ_f, τs, hr'⟩
  · intro P x hr hx
    obtain ⟨r', hr', hrr⟩ := Read.of_eraseCyclicSets_eq he.symm hr
    refine ⟨r', hr', ?_⟩
    rw [← Value.shcOpaque_eraseCyclicSets, hrr, Value.shcOpaque_eraseCyclicSets]
    exact hx

/-- The hidden constraints justified inside a value below the mode do not depend on the cyclic
    sets it stores. -/
theorem Value.SatBelow.of_eraseCyclicSets {Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} {u v : Value} (he : u.eraseCyclicSets = v.eraseCyclicSets)
    (h : Value.SatBelow Γ' H m u) : Value.SatBelow Γ' H m v :=
  fun α₀ ρ hm hρ hle => (h α₀ ρ hm hρ hle).of_eraseCyclicSets he

/-- The hidden constraints justified inside a value below its bounds do not depend on the cyclic
    sets it stores. -/
theorem Value.SatBelowBound.of_eraseCyclicSets {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {u v : Value} (he : u.eraseCyclicSets = v.eraseCyclicSets)
    (h : Value.SatBelowBound Γ' H U u) : Value.SatBelowBound Γ' H U v :=
  fun ρ hρ hU => (h ρ hρ hU).of_eraseCyclicSets he

end BorrowCheck.LLBCA

end
