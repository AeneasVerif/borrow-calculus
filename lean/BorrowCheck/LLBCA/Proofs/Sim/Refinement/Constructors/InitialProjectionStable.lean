module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath

@[expose] public section

namespace BorrowCheck.BC

/-- Constructor information can be projected through an actual initial loan
    path when the projected source already supports the old annotation. -/
theorem ConstructorRefines.project_loan_path
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {initial target source projected : Value}
    (h : ConstructorRefines D initial target) (hD : D.WellFormed)
    (hi : initial.WellFormed D Δ) (hli : initial.AllValidLifetimes Γ)
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormed D Δ)
    (hold : SharedSubtype D Δ Γ projected initial)
    (hnew : SharedSubtype D Δ Γ source target) :
    SharedSubtype D Δ Γ projected target := by
  have hl := (h.initial_support hD hi).1 Γ hli
  have ht := (hnew.wellFormed_iff hD).mp hw
  unfold ConstructorRefines at h
  split at h
  case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
      exact hp.project_observation hw hnew hl trivial
  case h_4 =>
      have hc := h.project_loan_path hD (Value.WellFormed.mutLoan_iff.mp hi)
        hli.2 hp hw (.transRule hold (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
          (.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
      exact .mutLoanRight rfl rfl (hc.mono (Ctx.Le.kill_self Γ none))
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      have hc := h.project_loan_path hD (Value.WellFormed.shrLoan_iff.mp hi)
        hli.2 hp hw (.transRule hold (.shrLoanLeft rfl rfl (.refl rfl)))
          (.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl)))
      exact .shrLoanRight rfl rfl hc
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      rename_i old α p c new
      have hnewFuture : SharedSubtype D Δ Γ source new :=
        .transRule hnew ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared ht)
      cases α with
      | none =>
          have holdFuture : SharedSubtype D Δ Γ projected old :=
            .transRule hold ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toShared hi)
          have hc := h.project_loan_path hD (Value.WellFormed.resLoan_iff.mp hi).2.2.2.2
            hli.2.2.2.2 hp hw holdFuture hnewFuture
          have hh := Value.WellFormed.resLoan_iff.mp ht
          exact .transRule (.mutLoanRight rfl rfl (hc.mono (Ctx.Le.kill_self Γ none)))
            (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
      | some α =>
          obtain ⟨f, hf, hfold, rebuild⟩ := hold.resLoan_initial_lens (hp.wellFormed hw) hli.1
          have hc := h.project_loan_path hD (Value.WellFormed.resLoan_iff.mp hi).2.2.2.2
            hli.2.2.2.2 (hp.trans hf) hw hfold hnewFuture
          exact rebuild new hc
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨c, hc, hcurrent, rebuild⟩ := hold.resBorrow_initial_projection (hp.wellFormed hw) hli.2.1
      obtain ⟨c', hc', hnewCurrent, rebuild'⟩ := hnew.resBorrow_initial_projection hw hl.2.1
      have he : c = c' := Option.some.inj
        (hc.symm.trans (hp.borrowCurrent_eq.symm.trans hc'))
      subst c'
      exact rebuild _ hnewCurrent
  case h_11 =>
      subst target
      exact hold
termination_by sizeOf target
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end BorrowCheck.BC

end
