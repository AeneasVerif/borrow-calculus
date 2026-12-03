module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

/-- Constructor information can be projected through an actual initial loan
    path when the projected source already supports the old annotation. -/
theorem ConstructorRefines.project_loan_pathRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {initial target source projected : Ty}
    (h : ConstructorRefines D initial target) (hD : D.WellFormed)
    (hi : initial.WellFormed D Δ) (hli : initial.ValidLifetimes Γ)
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormed D Δ)
    (hold : SharedSubtype D Δ Γ projected initial)
    (hnew : SharedSubtype D Δ Γ source target) :
    SharedSubtype D Δ Γ projected target := by
  have hl := (h.initial_supportRec hD hi.toV).1 Γ hli
  have ht := hnew.wf_fwd hD hw
  unfold ConstructorRefines at h
  split at h
  case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 | h_11 =>
      exact hp.project_observation hw hnew hl ht.closed trivial
  case h_4 =>
      have hc := h.project_loan_pathRec hD (Ty.WellFormed.mutLoan_iff.mp hi).1
        hli.unfoldStep.2 hp hw (SubtypeM.trans hold (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl) .refl))
          (SubtypeM.trans hnew (.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl) (.refl)))
      exact .sharedMutLoanRightOld rfl rfl rfl (hc.mono (Ctx.Le.kill_self Γ none))
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨β, rfl⟩ := LftVar.exists_monadLift_of_closed (Ty.WellFormed.shrLoan_iff.mp hi).2
      have hc := h.project_loan_pathRec hD (Ty.WellFormed.shrLoan_iff.mp hi).1
        hli.unfoldStep.2 hp hw (SubtypeM.trans hold (.sharedShrLoanLeftOld rfl rfl rfl (.refl)))
          (SubtypeM.trans hnew (.sharedShrLoanLeftOld rfl rfl rfl (.refl)))
      exact .shrLoanRightOld rfl rfl hc.of_empty_alpha
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      rename_i old α p c new
      obtain ⟨α, rfl⟩ := LftVar.exists_monadLift_of_closed
        (Ty.WellFormed.resLoan_iff.mp hi).2.2.2.2.2.1
      have hnewFuture : SharedSubtype D Δ Γ source new :=
        SubtypeM.trans hnew ((InitialLoanPath.resLoan (α := α) (β := none) rfl (.emptyDead rfl)
          (.refl rfl)).toShared ht)
      rcases α with _ | α
      · have holdFuture : SharedSubtype D Δ Γ projected old :=
          SubtypeM.trans hold ((InitialLoanPath.resLoan (α := none) (β := none) rfl (.emptyDead rfl)
            (.refl rfl)).toShared hi)
        have hc := h.project_loan_pathRec hD (Ty.WellFormed.resLoan_iff.mp hi).2.2.2.2.1
          hli.unfoldStep.2.2.2.2 hp hw holdFuture hnewFuture
        have hh := Ty.WellFormed.resLoan_iff.mp ht
        exact SubtypeM.trans (.sharedMutLoanRightOld rfl (α := none) rfl rfl (hc.mono (Ctx.Le.kill_self Γ
            none)))
          (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) (.emptyDead rfl) hh.1
            (hh.1.symm.trans hh.2.1))
      · obtain ⟨f, hf, hfold, rebuild⟩ :=
          hold.resLoan_initial_lens (hp.wellFormed hw) (Ty.WellFormed.resLoan_iff.mp hi).2.2.1
            (LftValidV_free.mp hli.unfoldStep.1) hD
        have hc := h.project_loan_pathRec hD (Ty.WellFormed.resLoan_iff.mp hi).2.2.2.2.1
          hli.unfoldStep.2.2.2.2 (hp.trans hf) hw hfold hnewFuture
        exact rebuild new hc
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed
        (Ty.WellFormed.resBorrow_iff.mp hi).2.2.2.1
      obtain ⟨b, hb⟩ := LftVar.LC_nil_exists (Ty.WellFormed.resBorrow_iff.mp hi).2.2.2.2
      cases b with
      | none => cases hb
      | some b =>
          cases hb
          obtain ⟨c, hc, hcurrent, rebuild⟩ :=
            hold.resBorrow_initial_projectionRec hD (hp.wellFormed hw) (hp.wellFormed hw).toV.toLCv
              (LftValidV_free.mp hli.unfoldStep.2.1)
          obtain ⟨c', hc', hnewCurrent, rebuild'⟩ :=
            hnew.resBorrow_initial_projectionRec hD hw hw.toV.toLCv (LftValidV_free.mp hl.unfoldStep.2.1)
          have he : c = c' := Option.some.inj
            (hc.symm.trans (hp.borrowCurrent_eq.symm.trans hc'))
          subst c'
          exact rebuild _ hnewCurrent
  case h_12 =>
      subst target
      exact hold
termination_by sizeOf target
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

theorem ConstructorRefines.project_loan_path
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {initial target source projected : Ty}
    (h : ConstructorRefines D initial target) (hD : D.WellFormed)
    (hi : initial.WellFormed D Δ) (hli : initial.ValidLifetimes Γ)
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormed D Δ)
    (hold : SharedSubtype D Δ Γ projected initial)
    (hnew : SharedSubtype D Δ Γ source target) :
    SharedSubtype D Δ Γ projected target :=
  h.project_loan_pathRec hD hi hli hp hw hold hnew

end BorrowCheck.BC

end
