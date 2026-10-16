module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.ReservedActivation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.ReservedReturn
@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.borrowId_loanSet {v : Value} {ℓ : LoanId}
    (hi : v.mutBorrowId = some ℓ) : ℓ ∈ v.loanSet := by
  rcases Value.mutBorrowId_eq_some_iff.mp hi with
    ⟨α₀, α, p₀, p, c, rfl⟩ | ⟨A, α, _, p, _, c, v, rfl⟩ |
    ⟨_, α₀, α, p, ts, β₀, β, f₀, f, rfl⟩ | ⟨A, β₀, β, f₀, f, p, ts, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

private def nestPath (cut source target : Path) : Prop :=
  (¬ cut.IsPrefix source ∧ target = shiftPath source) ∨
    ∃ Q : PathElems, source = cut ++ Q ∧ target = shiftPath (cut ++ (PathElem.loan :: Q))

private theorem nestPath_functional {cut source target target' : Path}
    (h : nestPath cut source target) (h' : nestPath cut source target') : target' = target := by
  rcases h with ⟨hn, rfl⟩ | ⟨Q, hs, rfl⟩
  · rcases h' with ⟨hn', rfl⟩ | ⟨Q, hs, rfl⟩
    · rfl
    · exact (hn (hs ▸ ⟨rfl, ⟨Q, rfl⟩⟩)).elim
  · rcases h' with ⟨hn', rfl⟩ | ⟨Q', hs', rfl⟩
    · exact (hn' (hs ▸ ⟨rfl, ⟨Q, rfl⟩⟩)).elim
    · have hQ := List.append_cancel_left (congrArg Path.projs (hs.symm.trans hs'))
      cases hQ
      rfl

theorem Env.freshReserved_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {v : Value} {p f : BC.Value} {ℓ : LoanId} {α β : Lifetime}
    {γ : Option Lifetime}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π v)
    (hfresh : ℓ ∉ Ω.loanSet) (hpc : BC.Compat D p v.toBC) (hpf : BC.Compat D p f)
    (hw : EnvWrite Ω π (.resLoan true ℓ α (some α) p v true β β f []) Ω') :
    (Env.consAnon (.resBorrow true ℓ α α p [] β γ f f) Ω').WeakWellFormed D Δ Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem Env.freshMutable_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {v : Value} {p : BC.Value} {ℓ : LoanId} {α : Lifetime} {β : Option Lifetime}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π v)
    (hfresh : ℓ ∉ Ω.loanSet) (hpc : BC.Compat D p v.toBC)
    (hw : EnvWrite Ω π (.mutLoan true ℓ α α p []) Ω') :
    (Env.consAnon (.mutBorrow ℓ α β p p v) Ω').WeakWellFormed D Δ Γ := by
  obtain ⟨Ωres, hres⟩ := hr.write_exists
    (new := .resLoan true ℓ α (some α) p v true α α p [])
  have hsRes := Env.freshReserved_weak (γ := β) hs hr hfresh hpc (.refl rfl) hres
  let rb : Value := .resBorrow true ℓ α α p [] α β p p
  let arl : Value := .activatedResLoan (some α) p v.toBC (some α) p (.mutLoan true ℓ α α p [])
  let arb : Value := .activatedResBorrow (some α) p β p (.mutBorrow ℓ α β p p v)
  obtain ⟨Ωarl, harl⟩ := hr.write_exists (new := arl)
  have hl : EnvRead (Env.consAnon rb Ωres) (shiftPath π)
      (.resLoan true ℓ α (some α) p v true α α p []) := consAnon_envRead_succ.mpr hres.readback
  have hb : EnvRead (Env.consAnon rb Ωres) ⟨0, []⟩ rb := .base rfl (.base rfl rfl)
  have hdisj : (shiftPath π).Disjoint ⟨0, []⟩ := by
    constructor
    · intro h
      have hi : π.pos + 1 = 0 := h.1
      omega
    · intro h
      have hi : 0 = π.pos + 1 := h.1
      omega
  have hwl : EnvWrite (Env.consAnon rb Ωres) (shiftPath π) arl (Env.consAnon rb Ωarl) := by
    simpa only [Env.consAnonList, List.length_singleton, Nat.add_comm, shiftPath] using
      (hres.replace harl).consAnonList (held := [rb])
  have hwb : EnvWrite (Env.consAnon rb Ωarl) ⟨0, []⟩ arb (Env.consAnon arb Ωarl) :=
    .base rfl (.base rfl rfl) rfl
  have hsActivated := Env.activateReserved_identity_weak hsRes hl hb hdisj
    hpc.symm hwl hwb
  have hloan : EnvRead (Env.consAnon arb Ωarl) (shiftPath π) arl :=
    consAnon_envRead_succ.mpr harl.readback
  have hwriteLoan : EnvWrite (Env.consAnon arb Ωarl) (shiftPath π) (.mutLoan true ℓ α α p [])
      (Env.consAnon arb Ω') := by
    simpa only [Env.consAnonList, List.length_singleton, Nat.add_comm, shiftPath] using
      (harl.replace hw).consAnonList (held := [arb])
  have hcLoan : BC.Compat D arl.toBC (Value.mutLoan true ℓ α α p []).toBC := by
    simp only [arl, Value.toBC, latestFuture]
    exact .resLoan rfl hpc hpc.symm (BC.Compat.mutLoan rfl hpc).symm
  have hsLoan := hwriteLoan.unwrap_loan_weak hsActivated hloan hcLoan
    (hsActivated.read hloan).2.1
    (by intro e; cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl) trivial
  have hborrow : EnvRead (Env.consAnon arb Ω') ⟨0, []⟩ arb := .base rfl (.base rfl rfl)
  have hwriteBorrow : EnvWrite (Env.consAnon arb Ω') ⟨0, []⟩ (.mutBorrow ℓ α β p p v)
      (Env.consAnon (.mutBorrow ℓ α β p p v) Ω') := .base rfl (.base rfl rfl) rfl
  have hcBorrow : BC.Compat D arb.toBC (Value.mutBorrow ℓ α β p p v).toBC := by
    simp only [arb, Value.toBC]
    exact .resBorrow rfl (.mutBorrow rfl rfl (.refl rfl) hpc)
  exact hwriteBorrow.unwrap_loan_weak hsLoan hborrow hcBorrow (hsLoan.read hborrow).2.1
    (by intro e; cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl) trivial

end BorrowCheck.LLBCA

end
