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
        hc.mono (.mutLoanDeadLeft rfl rfl hd (.refl rfl))
      exact .mutLoanRight rfl rfl
        ((ih (Value.WellFormed.mutLoan_iff.mp hw).1 hl.unfoldStep.2 hchild).mono (Ctx.Le.kill_self Γ _))
  | shrLoan he hp ih =>
      subst he
      have hchild : AccessCoherent D Δ Γ _ :=
        hc.mono (.shrLoanLeft rfl rfl (.refl rfl))
      exact .shrLoanRight rfl rfl (ih (Value.WellFormed.shrLoan_iff.mp hw).1 hl.unfoldStep.2 hchild)
  | resLoan he hd hp ih =>
      subst he
      rename_i c projected α p current β
      have hh := Value.WellFormed.resLoan_iff.mp hw
      cases hd with
      | mem hn => exact (hn hl.unfoldStep.2.1).elim
      | empty =>
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists hh.2.2.2.2.2.1
          obtain rfl : a = none := by
            cases a with
            | some a => cases AccessCoherent.resLoan_empty_observer (α := some a) hc hl
            | none => rfl
          have hforward : SharedSubtype D Δ Γ (.resLoan none p current none c) c :=
            .transRule (.resLoanActivate rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
              (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
          have hback := ih hh.2.2.2.2.1 hl.unfoldStep.2.2.2.2 (hc.mono hforward)
          exact .transRule (.mutLoanRight rfl rfl (hback.mono (Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))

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
  have hw : source.WellFormed D Δ.toBC :=
    BC.Value.WellFormedL.toWF
      (hv.wellFormed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr)) hlc
  have hc : BC.AccessCoherent D Δ.toBC Γ source := hwf.accessCoherent hacyc hr hv
  exact hp.project_coherent_view hw hl hc hs

end BorrowCheck.LLBCA

end
