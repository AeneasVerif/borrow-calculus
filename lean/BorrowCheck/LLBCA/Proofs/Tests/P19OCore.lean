module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

/-! Scratch (never imported, never committed): the core of #19 under option O.
With the restored CMB conjunct `has_type(D, Δ, Γk, ∅, v_c, τ_c)`, the evidence for the
retained value of a cyclic mutable borrow follows from the evidence *at the borrow*:
the borrow's BC image `&∅ mut (τ_p | τ_c)` gives an endable source of `τ_c`
(`BCValueEndableSource_mutBorrow_current`), and `Value.EndableEvidence.of_hasType` concludes. -/

namespace BorrowCheck.LLBCA

open private Value.EndableEvidence Value.EndableEvidence.of_hasType
  Value.EndableEvidence.toSource BCValueEndableSource BCValueEndableSource_mutBorrow_current
  BCValueEndableSource_of_endable BCValueEndableSource_of_forgettable
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

/-- The CMB case of `read_endableEvidence` under O (evidence at the borrow available). -/
private theorem P19O.cmb_evidence_of_hasType {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Α : BC.LftSet}
    (hD : D.WellFormed)
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hwf : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).WellFormed D Δ
      (Γ.killSet Alpha) Α true)
    (hvalid : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).AllValidLifetimes Γ)
    (hevidence :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).EndableEvidence D Δ Γ Alpha)
    -- the restored CMB conjunct (pre-G, `c1db62462`)
    (hty : HasType D Δ (Γ.killSet Alpha) ∅ v_c τ_c) :
    v_c.EndableEvidence D Δ Γ Alpha := by
  have hwhole := hevidence.toSource hD hwf hvalid
  have hsσ : BCValueEndableSource D Δ Γ Alpha τ_c :=
    BCValueEndableSource_mutBorrow_current hD
      (by simpa only [Value.toBC] using hwf.toBC)
      (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hD).toBC_closed)
      (by simpa only [Value.toBC] using hwhole)
  exact .of_hasType hty (.refl rfl) hsσ

/-- The same, case by case, without `toSource` (whose `forgettable` branch uses the #18 sorry
`Forgettable.toBC`). The `forgettable` branch takes, as a hypothesis, the BC premise that the
pre-G Forgettable-CyclicMutableBorrow carried (`c1db62462`: `forgettable(Γ, filter, true, τ_c)`). -/
private theorem P19O.cmb_evidence_cases {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Α : BC.LftSet}
    (hD : D.WellFormed)
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hwf : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).WellFormed D Δ
      (Γ.killSet Alpha) Α true)
    (hvalid : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).AllValidLifetimes Γ)
    (hevidence :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).EndableEvidence D Δ Γ Alpha)
    (hty : HasType D Δ (Γ.killSet Alpha) ∅ v_c τ_c)
    (hforgPremise : Forgettable D Δ (Γ.killSet Alpha) Α false
        (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ Α' inside, BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α' inside τ_c) :
    v_c.EndableEvidence D Δ Γ Alpha := by
  refine .of_hasType hty (.refl rfl) ?_
  cases hevidence with
  | endable heq hend =>
      cases heq
      simp only [Value.Endable] at hend
      cases hend with
      | mutBorrow hv _ hc =>
          injection hv with _ _ hτc
          subst hτc
          exact BCValueEndableSource_of_endable hc hvalid.2.2.2.2.2.1
      | _ => simp only [reduceCtorEq] at *
  | forgettable heq hf =>
      cases heq
      have ⟨Α', inside, h⟩ := hforgPremise (by
        cases hf with
        | cyclicMutBorrow hv => exact .cyclicMutBorrow rfl
        | _ => simp only [reduceCtorEq] at *)
      exact BCValueEndableSource_of_forgettable h
  | source heq hs =>
      cases heq
      exact BCValueEndableSource_mutBorrow_current hD
        (by simpa only [Value.toBC] using hwf.toBC)
        (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hD).toBC_closed)
        (by simpa only [Value.toBC] using hs)

end BorrowCheck.LLBCA

#print axioms BorrowCheck.LLBCA.P19O.cmb_evidence_cases
#print axioms BorrowCheck.LLBCA.P19O.cmb_evidence_of_hasType
