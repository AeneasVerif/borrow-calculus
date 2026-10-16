module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.ReservedAccessCoherence

@[expose] public section

namespace BorrowCheck.BC

/-- Loan-only projection of a realizable live source is reversible. Coherence
    rules out skipping a still-observable reserved current. -/
theorem InitialLoanPath.reverse_of_coherent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source projected : Value}
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormed D Δ)
    (hl : source.AllValidLifetimes Γ) (hc : AccessCoherent D Δ Γ source) :
    SharedSubtype D Δ Γ projected source := by
  induction hp with
  | refl he =>
      subst he
      exact .refl rfl
  | mutLoan he hd hp ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrLoan he hp ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoan he hd hp ih =>
      subst he
      rename_i c projected α p current β
      have hh := Value.WellFormed.resLoan_iff.mp hw
      cases hd with
      | mem hn =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | empty =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry

theorem InitialLoanPath.project_coherent_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source projected target : Value}
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormed D Δ)
    (hl : source.AllValidLifetimes Γ) (hc : AccessCoherent D Δ Γ source)
    (hs : SharedSubtype D Δ Γ source target) :
    SharedSubtype D Δ Γ projected target :=
  .transRule (hp.reverse_of_coherent hw hl hc) hs

end BorrowCheck.BC

namespace BorrowCheck.LLBCA


theorem EnvRead.project_initial_loan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre : Path} {v : Value} {source projected target : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hv : SharedSubtypeVT D Δ Γ v source)
    (hl : source.AllValidLifetimes Γ) (hlc : source.ClosedIn [])
    (hp : BC.InitialLoanPath Γ source projected)
    (hs : BC.SharedSubtype D Δ.toBC Γ source target) :
    BC.SharedSubtype D Δ.toBC Γ projected target := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.LLBCA

end
