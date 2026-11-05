module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.ReservedAccessCoherence
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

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
      subst he
      have hchild : AccessCoherent D Δ Γ _ :=
        hc.mono (.mutLoanDeadLeft rfl rfl (by decide) hd (.refl rfl))
      exact .sharedMutLoanRight rfl rfl rfl
        ((ih (Value.WellFormed.mutLoan_iff.mp hw).1 hl.unfoldStep.2 hchild).mono (Ctx.Le.kill_self Γ _))
  | shrLoan he hp ih =>
      subst he
      have hchild : AccessCoherent D Δ Γ _ :=
        hc.mono (.sharedShrLoanLeft rfl rfl rfl (.refl rfl))
      exact .shrLoanRight rfl rfl (ih (Value.WellFormed.shrLoan_iff.mp hw).1 hl.unfoldStep.2
          hchild).of_empty_alpha
  | resLoan he hd hp ih =>
      subst he
      rename_i c projected p current α β
      have hh := Value.WellFormed.resLoan_iff.mp hw
      cases hd with
      | mem hn => exact (hn (LftLiveOptV_free.mp hl.unfoldStep.2.1)).elim
      | empty =>
          obtain rfl := AccessCoherent.resLoan_empty_observer hc hl
          have hforward : SharedSubtype D Δ Γ (.resLoan none p current none c) c :=
            .transRule (.sharedResLoanActivate rfl rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
              (.mutLoanDeadLeft rfl rfl (by decide) .empty (.refl rfl))
          have hback := ih hh.2.2.2.2.1 hl.unfoldStep.2.2.2.2 (hc.mono hforward)
          exact .transRule (.sharedMutLoanRight rfl rfl rfl (hback.mono (Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight rfl rfl (by decide) .empty hh.1 (hh.1.symm.trans hh.2.1))

theorem InitialLoanPath.project_coherent_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source projected target : Value}
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormed D Δ)
    (hl : source.AllValidLifetimes Γ) (hc : AccessCoherent D Δ Γ source)
    (hs : SharedSubtype D Δ Γ source target) :
    SharedSubtype D Δ Γ projected target :=
  .transRule (hp.reverse_of_coherent hw hl hc) hs

end BorrowCheck.BC


end
