module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementPinned
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve

/-!
# `var_frozen` across checked refinement steps

The transports of `var_frozen(Γ, Ω)` (`Env.VarPayloadsFrozen`, in the stored `Γ`) for the root
rewrites of `DirectRefine`. Body-independent.

- A current-view refinement writes along a `CurrentViewSpine`, which never enters a type-variable
  payload (`CurrentViewSpine.var_not_mem`), so it keeps every payload.
- An initial-view refinement may write inside a payload; it keeps `var_frozen` when the new
  initial view is frozen-deep whenever the old one is (`Env.VarPayloadsFrozen.initialWrite`).
  `DirectRefine.initial` carries no such premise (see the P3 report, Round 18).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A type variable has no visible child. -/
theorem Value.visibleChildAt_var (v : Value) : v.visibleChildAt .var = none := by
  cases v <;> simp [Value.visibleChildAt]

/-- A current-view spine never enters a type-variable payload. -/
theorem CurrentViewSpine.var_not_mem {Γ : LftCtx} :
    ∀ {Pi : PathElems} {v w : Value}, CurrentViewSpine Γ v Pi w → PathElem.var ∉ Pi
  | [], _, _, _ => by simp
  | e :: P, _, _, h => by
      obtain ⟨c, hc, hs⟩ := CurrentViewSpine.cons_child h
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [Value.visibleChildAt_var] at hc
        cases hc
      · exact CurrentViewSpine.var_not_mem hs hm

/-- A physical write-read path never enters a type-variable payload. -/
theorem WriteRead.var_not_mem {v w : Value} {P : PathElems} (h : WriteRead v P w) :
    PathElem.var ∉ P := by
  induction h with
  | ifThenElse hv hp hr ih => simp [hp, ih]
  | base hp hv => simp [hp]
  | derefBox hv hp hr ih => simp [hp, ih]
  | derefMutBorrow hv hp hr ih => simp [hp, ih]
  | shrLoan hv hp hr ih => simp [hp, ih]
  | fakeMutLoan hv hp hr ih => simp [hp, ih]
  | virtualBottom hv hp hr ih => simp [hp, ih]
  | deadMutBorrow hv hp hr ih => simp [hp, ih]
  | deadShrBorrow hv hp hr ih => simp [hp, ih]
  | fieldTuple hv hg hp hr ih => simp [hp, ih]
  | fieldAdt hv hg hp hr ih => simp [hp, ih]
  | fieldVariants hv hg hp hr ih => simp [hp, ih]
  | resLoan hv hp hr ih => simp [hp, ih]
  | activatedResLoan hv hp hr ih => simp [hp, ih]
  | activatedResBorrow hv hp hr ih => simp [hp, ih]

/-- **A root rewrite outside the variable payloads** that keeps the rewritten node's payloads keeps
    `var_frozen`. -/
theorem Env.VarPayloadsFrozen.update_write_noVar {Γ : LftCtx} {Ω : Env} {i : Nat}
    {v v' old new : Value} {Pi : PathElems} (h : Env.VarPayloadsFrozen Γ Ω)
    (hl : Ω.lookup i = some v) (hr : Read v Pi old) (hw : Write v Pi new v')
    (hn : PathElem.var ∉ Pi) (he : Call.varPayloads new = Call.varPayloads old) :
    Env.VarPayloadsFrozen Γ (Ω.update i v') :=
  h.update hl fun w hw' => by rwa [Write.varPayloads_eq_of_no_var hr hw hn he] at hw'

/-- `var_frozen` across a current-view refinement. -/
theorem Env.VarPayloadsFrozen.currentWrite {Γ Γs : LftCtx} {Ω : Env} {i : Nat}
    {v v' : Value} {Pi : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ₀ τ τ' : BC.Ty} (h : Env.VarPayloadsFrozen Γ Ω) (hl : Ω.lookup i = some v)
    (hspine : CurrentViewSpine Γs v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v') :
    Env.VarPayloadsFrozen Γ (Ω.update i v') :=
  h.update_write_noVar hl hspine.read_target hw hspine.var_not_mem
    (by simp only [Call.varPayloads])

/-- `var_frozen` across an initial-view refinement whose new initial view is frozen-deep whenever
    the old one is (`hguard`). The write may lie inside a payload. -/
theorem Env.VarPayloadsFrozen.initialWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : LftCtx}
    {ad : Bool} {Ω : Env} {i : Nat} {v v' : Value} {Pi : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ'₀ τ : BC.Ty}
    (h : Env.VarPayloadsFrozen Γ Ω) (hwf : Env.WellFormed D Δ Γw Ω ad)
    (hl : Ω.lookup i = some v) (hr : Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v')
    (hguard : BCValueAllFrozenDeep Γ τ₀ → BCValueAllFrozenDeep Γ τ'₀) :
    Env.VarPayloadsFrozen Γ (Ω.update i v') :=
  h.write_stable hwf (π := ⟨i, Pi⟩) (.base hl hr) (.base hl hw rfl)
    (by simp only [Call.varPayloads])
    fun hf hrd hwr => hf.write hrd hwr fun ho => ⟨ho.1, hguard ho.2.1, ho.2.2⟩

end BorrowCheck.LLBCA

end
