module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve

@[expose] public section

namespace BorrowCheck.LLBCA

theorem SequenceLinks.borrowEdgeOrigin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {allowDead : Bool}
    {source target : Value}
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hwfSource : source.WellFormed D Δ Γ Α allowDead) (hHL : source.HiddenLive Γ)
    (huniq : source.MutBorrowUnique)
    {ℓ ℓ' : LoanId}
    (hedge : target.BorrowEdge ℓ ℓ') :
    source.BorrowEdge ℓ ℓ' := by
  have htargetUnique : target.MutBorrowUnique := by
    intro Q Q' k α₀ α'₀ α α' τ_p_0 τ'_p_0 τ_p τ'_p
        current current' hread hread'
    obtain ⟨Q₀, β₀, β, σ_p, sourceCurrent,
        hsource, htrace⟩ :=
      hlinks.mutBorrowOrigins.read hread
    obtain ⟨Q₁, β'₀, β', σ'_p, sourceCurrent',
        hsource', htrace'⟩ :=
      hlinks.mutBorrowOrigins.read hread'
    have hsourceEq := huniq hsource hsource'
    have htraceEq :
        PathElems.borrowTrace Q' =
          PathElems.borrowTrace Q :=
      htrace'.symm.trans
        ((congrArg PathElems.borrowTrace hsourceEq).trans htrace)
    have hbranches :=
      PathElems.branches_eq_of_borrowTrace_eq htraceEq
    have hcomparable :=
      hread.comparable_of_branches_comparable hread'
        (Or.inl (by rw [hbranches]))
    exact Read.mutBorrow_paths_eq_of_comparable_trace
      hread hread' hcomparable htraceEq
  cases hedge with
  | @mutLoan Q R vis α₀ α τ_p_0 τ_p current
      β₀ β τ_f τs houter hinner =>
      obtain ⟨Q₀, γ₀, γ, σ_p, sourceCurrent,
          hsource, htrace⟩ :=
        hlinks.mutBorrowOrigins.read houter
      obtain ⟨Q₁, δ, σ'_p, targetCurrent,
          htarget, htraceTarget, hle,
          hpromise, hsteps⟩ :=
        hlinks.mutBorrowTargets.read hsource
      have hpath := htargetUnique htarget houter
      subst Q
      have hvalue := Read.det htarget houter
      injection hvalue
      subst_vars
      obtain ⟨Α_c, hwfCurrent⟩ := hwfSource.read hsource
      obtain ⟨R₀, vis₀, ε₀, ε, θ_f, θs, hsourceInner⟩ :=
        hsteps.mutLoanOrigin hD
          ⟨_, hwfCurrent.2.2.2.1⟩ (fun η hη => hHL η (hsource.hidden_subset η hη)) hinner
      exact .mutLoan hsource hsourceInner
  | @mutBorrow Q R α₀ β₀ α β τ_p_0 τ'_p_0 τ_p τ'_p
      current inner houter hinner =>
      obtain ⟨Q₀, γ₀, γ, σ_p, sourceCurrent,
          hsource, htrace⟩ :=
        hlinks.mutBorrowOrigins.read houter
      obtain ⟨Q₁, δ, σ'_p, targetCurrent,
          htarget, htraceTarget, hle,
          hpromise, hsteps⟩ :=
        hlinks.mutBorrowTargets.read hsource
      have hpath := htargetUnique htarget houter
      subst Q
      have hvalue := Read.det htarget houter
      injection hvalue
      subst_vars
      obtain ⟨R₀, ε₀, ε, θ_p, sourceInner, hsourceInner⟩ :=
        hsteps.mutBorrowOrigin hinner
      exact .mutBorrow hsource hsourceInner

end BorrowCheck.LLBCA

end
