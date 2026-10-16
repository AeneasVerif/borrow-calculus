module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

/-- Constructor information can be projected through an actual initial loan
    path when the projected source already supports the old annotation. -/
theorem ConstructorRefines.project_loan_pathRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {initial target source projected : Value}
    (h : ConstructorRefines D initial target) (hD : D.WellFormed)
    (hi : initial.WellFormedV D Δ) (hli : initial.AllValidLifetimes Γ)
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormedL D Δ)
    (hold : SharedSubtype D Δ Γ projected initial)
    (hnew : SharedSubtype D Δ Γ source target) :
    SharedSubtype D Δ Γ projected target := by
  have hl := (h.initial_supportRec hD hi.2).1 Γ hli
  have ht := (hnew.wellFormedL_iff hD).mp hw
  unfold ConstructorRefines at h
  split at h
  case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
      exact hp.project_observationRec hw hnew hl trivial
  case h_4 =>
      have hc := h.project_loan_pathRec hD (Value.WellFormedV.mutLoan_iff.mp hi).1
        hli.unfoldStep.2 hp hw (.transRule hold (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
          (.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
      exact .mutLoanRight rfl rfl (hc.mono (Ctx.Le.kill_self Γ none))
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      have hc := h.project_loan_pathRec hD (Value.WellFormedV.shrLoan_iff.mp hi).1
        hli.unfoldStep.2 hp hw (.transRule hold (.shrLoanLeft rfl rfl (.refl rfl)))
          (.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl)))
      exact .shrLoanRight rfl rfl hc
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      rename_i old α p c new
      have hnewFuture : SharedSubtype D Δ Γ source new :=
        .transRule hnew ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toSharedRec ht)
      rcases α with _ | (α | b)
      · have holdFuture : SharedSubtype D Δ Γ projected old :=
          .transRule hold ((InitialLoanPath.resLoan rfl .empty (.refl rfl)).toSharedRec hi.2)
        have hc := h.project_loan_pathRec hD (Value.WellFormedV.resLoan_iff.mp hi).2.2.2.2.1
          hli.unfoldStep.2.2.2.2 hp hw holdFuture hnewFuture
        have hh := Value.WellFormedL.resLoan_iff.mp ht
        exact .transRule (.mutLoanRight rfl rfl (hc.mono (Ctx.Le.kill_self Γ none)))
          (.resLoanDeadRight rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
      · obtain ⟨f, hf, hfold, rebuild⟩ := hold.resLoan_initial_lensRec (hp.wellFormedL hw) hli.unfoldStep.1
        have hc := h.project_loan_pathRec hD (Value.WellFormedV.resLoan_iff.mp hi).2.2.2.2.1
          hli.unfoldStep.2.2.2.2 (hp.trans hf) hw hfold hnewFuture
        exact rebuild new hc
      · exact (LftVar.LC_nil_iff.mp
          (Value.WellFormedV.resLoan_iff.mp hi).2.2.2.2.2.1 b rfl).elim
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨b, hb⟩ := LftVar.LC_nil_exists (Value.WellFormedV.resBorrow_iff.mp hi).2.2.2.2
      cases b with
      | none => cases hb
      | some b =>
          cases hb
          obtain ⟨c, hc, hcurrent, rebuild⟩ :=
            hold.resBorrow_initial_projectionRec (hp.wellFormedL hw) hli.unfoldStep.2.1
          obtain ⟨c', hc', hnewCurrent, rebuild'⟩ := hnew.resBorrow_initial_projectionRec hw hl.unfoldStep.2.1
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

theorem ConstructorRefines.project_loan_path
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {initial target source projected : Value}
    (h : ConstructorRefines D initial target) (hD : D.WellFormed)
    (hi : initial.WellFormed D Δ) (hli : initial.AllValidLifetimes Γ)
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormed D Δ)
    (hold : SharedSubtype D Δ Γ projected initial)
    (hnew : SharedSubtype D Δ Γ source target) :
    SharedSubtype D Δ Γ projected target :=
  h.project_loan_pathRec hD hi.toV hli hp hw.toL hold hnew

end BorrowCheck.BC

end
