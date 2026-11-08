module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.ReservedAccessCoherence
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

/-- Loan-only projection of a realizable live source is reversible. Coherence
    rules out skipping a still-observable reserved current. -/
theorem InitialLoanPath.reverse_of_coherent
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source projected : Ty}
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormed D Δ)
    (hl : source.ValidLifetimes Γ) (hc : AccessCoherent D Δ Γ source) :
    SharedSubtype D Δ Γ projected source := by
  induction hp with
  | refl he =>
      subst he
      exact .refl
  | mutLoan he hd hp ih =>
      subst he
      have hchild : AccessCoherent D Δ Γ _ :=
        hc.mono (.mutLoanDeadLeftOld rfl rfl (by decide) hd .refl)
      exact .sharedMutLoanRightOld rfl rfl rfl
        ((ih (Ty.WellFormed.mutLoan_iff.mp hw).1 hl.unfoldStep.2 hchild).mono (Ctx.Le.kill_self Γ _))
  | shrLoan he hp ih =>
      subst he
      have hchild : AccessCoherent D Δ Γ _ :=
        hc.mono (.sharedShrLoanLeftOld rfl rfl rfl .refl)
      exact .shrLoanRightOld rfl rfl (ih (Ty.WellFormed.shrLoan_iff.mp hw).1 hl.unfoldStep.2
          hchild).of_empty_alpha
  | resLoan he hd hp ih =>
      subst he
      rename_i c projected p current α β
      have hh := Ty.WellFormed.resLoan_iff.mp hw
      cases hd with
      | dead hβ hn =>
          subst hβ
          exact (hn (LftValidV_free.mp hl.unfoldStep.2.1)).elim
      | emptyDead hβ =>
          subst hβ
          obtain rfl := AccessCoherent.resLoan_empty_observer hc hl
          have hforward : SharedSubtype D Δ Γ (.resLoan none p current none c) c :=
            SubtypeM.trans (.sharedResLoanActivate rfl rfl rfl (.emptyDead rfl) hh.1 (hh.1.symm.trans hh.2.1))
              (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl) .refl)
          have hback := ih hh.2.2.2.2.1 hl.unfoldStep.2.2.2.2 (hc.mono hforward)
          exact SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (hback.mono (Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight rfl rfl (by decide) (.emptyDead rfl) hh.1 (hh.1.symm.trans hh.2.1))

theorem InitialLoanPath.project_coherent_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source projected target : Ty}
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormed D Δ)
    (hl : source.ValidLifetimes Γ) (hc : AccessCoherent D Δ Γ source)
    (hs : SharedSubtype D Δ Γ source target) :
    SharedSubtype D Δ Γ projected target :=
  SubtypeM.trans (hp.reverse_of_coherent hw hl hc) hs

end BorrowCheck.BC

namespace BorrowCheck.LLBCA


theorem EnvRead.project_initial_loan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre : Path} {v : Value} {source projected target : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hv : SharedSubtypeVT D Δ Γ v source)
    (hl : source.ValidLifetimes Γ)
    (hp : BC.InitialLoanPath Γ source projected)
    (hs : BC.SharedSubtype D Δ.toBC Γ source target) :
    BC.SharedSubtype D Δ.toBC Γ projected target := by
  have hw : source.WellFormed D Δ.toBC :=
    hv.wellFormedWF hwf.declsWf (Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr)
  have hc : BC.AccessCoherent D Δ.toBC Γ source := hwf.accessCoherent hacyc hr hv
  exact hp.project_coherent_view hw hl hc hs

end BorrowCheck.LLBCA

end
