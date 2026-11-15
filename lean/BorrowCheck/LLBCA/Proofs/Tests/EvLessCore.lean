module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.EndableArguments
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

/-! Scratch (never imported, never committed): decisive facts of
`reports/evidence-less-reads.md`. -/

namespace BorrowCheck.LLBCA

open private Value.EndableEvidence Value.EndableEvidence.of_hasType
  Value.EndableEvidence.toSource Value.EndableEvidence.targetFact
  BCValueEndableSource BCValueEndableSource_mutBorrow_current
  BCValueEndableSource_of_endable EndableTargetFact EndableTargetShape
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

/-- (F1) **No evidence at a dying target whose give-back fails.** Whatever the read
    producing it, an `EndableEvidence` at a well-formed, valid mutable borrow with a dead
    current lifetime gives the give-back `has_type(Γk, ∅, v, τ_p)`. So when the give-back is
    false, no evidence exists: the evidence must be refuted, not found. -/
private theorem EvLess.no_evidence_of_bad_giveBack {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} (hD : D.WellFormed)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hwf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hvalid : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).AllValidLifetimes Γ)
    (hdead : BC.LftDead (Γ.killSet Alpha) α)
    (hbad : ¬ HasType D Δ (Γ.killSet Alpha) ∅ v τ_p) :
    ¬ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).EndableEvidence D Δ Γ Alpha := by
  intro he
  have hf := he.targetFact (ℓ := ℓ) hD hwf hvalid (Or.inl ⟨α₀, α, τ_p_0, τ_p, v, rfl⟩)
  rcases hf with ⟨_, _, _, _, _, heq, h⟩ | ⟨_, _, _, _, _, heq, -⟩
  · simp only [Value.mutBorrow.injEq] at heq
    obtain ⟨-, -, rfl, -, rfl, rfl⟩ := heq
    exact hbad (h hdead)
  · simp at heq

/-- (F2) **Option E at a CMB: the call-time endability of the CMB's BC image, transported
    into the ending context, gives evidence for its retained value, given O's conjunct.**
    `Γ₀` is the caller's context at the call (where Eval-Call would check `endable`),
    `Γ` the current one (the callee's, or the caller's after the return); the transport is
    `Call.type_argument_endable` (`Call/Instantiation/EndableArguments.lean:85`), whose
    hypotheses are the frame facts (caller constraints entailed, caller live lifetimes frozen,
    `NoOutliveFrozen`). -/
private theorem EvLess.cmb_evidence_of_callEndable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Α : BC.LftSet} (hD : D.WellFormed)
    {Γ₀ : BC.LftCtx}
    (horder : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ.toLftCtx (some c.shorter) (some c.longer))
    (hfrozen : Γ₀.live ⊆ Γ.toLftCtx.frozen) (hgroup : BC.NoOutliveFrozen Γ.toLftCtx Alpha)
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hwf : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).WellFormed D Δ
      (Γ.killSet Alpha) Α true)
    (hvalid₀ : (BC.Value.mutBorrow β τ_p τ_c).AllValidLifetimes Γ₀)
    (hvalid : (BC.Value.mutBorrow β τ_p τ_c).AllValidLifetimes Γ.toLftCtx)
    -- the framing-rule conjunct of option E, at this CMB
    (hend₀ : (BC.Value.mutBorrow β τ_p τ_c).Endable D Δ.toBC Γ₀)
    -- option O's restored CMB conjunct
    (hty : HasType D Δ (Γ.killSet Alpha) ∅ v_c τ_c) :
    v_c.EndableEvidence D Δ Γ Alpha := by
  have hwfBC : (BC.Value.mutBorrow β τ_p τ_c).WellFormed D Δ.toBC := by
    simpa only [Value.toBC] using (hwf.weak hD).toBCWF
  have hend : (BC.Value.mutBorrow β τ_p τ_c).Endable D Δ.toBC (Γ.toLftCtx.killSet Alpha) :=
    Call.type_argument_endable hD horder hfrozen hgroup hwfBC hvalid₀ hend₀
  have hwhole : BCValueEndableSource D Δ Γ.toLftCtx Alpha (.mutBorrow β τ_p τ_c) :=
    BCValueEndableSource_of_endable hend hvalid
  have hsσ : BCValueEndableSource D Δ Γ.toLftCtx Alpha τ_c :=
    BCValueEndableSource_mutBorrow_current hD
      (by simpa only [Value.toBC] using hwf.toBC)
      (by simpa only [Value.toBC, BC.Value.Closed] using (hwf.weak hD).toBC_closed)
      hwhole
  exact .of_hasType hty (.refl rfl) hsσ

end BorrowCheck.LLBCA

#print axioms BorrowCheck.LLBCA.EvLess.no_evidence_of_bad_giveBack
#print axioms BorrowCheck.LLBCA.EvLess.cmb_evidence_of_callEndable
