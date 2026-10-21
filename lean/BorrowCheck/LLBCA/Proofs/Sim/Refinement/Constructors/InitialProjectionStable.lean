module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedInitialLoan

@[expose] public section

namespace BorrowCheck.BC

private theorem InitialLoanPath.wellFormedV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : InitialLoanPath Γ v w) (hw : v.WellFormedV D Δ) : w.WellFormedV D Δ := by
  induction h with
  | refl he => subst he; exact hw
  | mutLoan he hd hi ih =>
      subst he
      exact ih (Value.WellFormedV.mutLoan_iff.mp hw).1
  | shrLoan he hi ih =>
      subst he
      exact ih (Value.WellFormedV.shrLoan_iff.mp hw).1
  | resLoan he hd hi ih =>
      subst he
      exact ih (Value.WellFormedV.resLoan_iff.mp hw).2.2.2.2.1

/-- Constructor information can be projected through an actual initial loan
    path when the projected source already supports the old annotation. -/
theorem ConstructorRefines.project_loan_pathRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {initial target source projected : Value}
    (h : ConstructorRefines D initial target) (hD : D.WellFormed)
    (hi : initial.WellFormedV D Δ) (hli : initial.AllValidLifetimes Γ)
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormedV D Δ)
    (hold : SharedSubtype D Δ Γ projected initial)
    (hnew : SharedSubtype D Δ Γ source target) :
    SharedSubtype D Δ Γ projected target := by
  have hl := (h.initial_supportRec hD hi).1 Γ hli
  have ht := (hnew.wellFormedL_iff hD).mp hw.toL
  unfold ConstructorRefines at h
  split at h
  case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
      exact hp.project_observationRec hw.toL hnew hl trivial
  case h_4 =>
      have hc := h.project_loan_pathRec hD (Value.WellFormedV.mutLoan_iff.mp hi).1
        hli.unfoldStep.2 hp hw (.transRule hold (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
          (.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
      exact .mutLoanRight rfl rfl (hc.mono (Ctx.Le.kill_self Γ none))
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨β, rfl⟩ := LftVar.exists_monadLift_of_closed (Value.WellFormedV.shrLoan_iff.mp hi).2
      have hc := h.project_loan_pathRec hD (Value.WellFormedV.shrLoan_iff.mp hi).1
        hli.unfoldStep.2 hp hw (.transRule hold (.shrLoanLeft rfl rfl (.refl rfl)))
          (.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl)))
      exact .shrLoanRight rfl rfl hc
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      rename_i old α p c new
      obtain ⟨α, rfl⟩ := LftVar.exists_monadLift_of_closed
        (Value.WellFormedV.resLoan_iff.mp hi).2.2.2.2.2.1
      have hnewFuture : SharedSubtype D Δ Γ source new :=
        .transRule hnew ((InitialLoanPath.resLoan (α := α) (β := none) rfl .empty
          (.refl rfl)).toSharedRec ht)
      rcases α with _ | α
      · have holdFuture : SharedSubtype D Δ Γ projected old :=
          .transRule hold ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
            (.refl rfl)).toSharedRec hi.2)
        have hc := h.project_loan_pathRec hD (Value.WellFormedV.resLoan_iff.mp hi).2.2.2.2.1
          hli.unfoldStep.2.2.2.2 hp hw holdFuture hnewFuture
        have hh := Value.WellFormedL.resLoan_iff.mp ht
        exact .transRule (.mutLoanRight (α := none) rfl rfl (hc.mono (Ctx.Le.kill_self Γ none)))
          (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
      · obtain ⟨f, hf, hfold, rebuild⟩ :=
          hold.resLoan_initial_lensRec (hp.wellFormedL hw.toL) (LftLiveOptV_free.mp hli.unfoldStep.1)
        have hc := h.project_loan_pathRec hD (Value.WellFormedV.resLoan_iff.mp hi).2.2.2.2.1
          hli.unfoldStep.2.2.2.2 (hp.trans hf) hw hfold hnewFuture
        exact rebuild new hc
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed
        (Value.WellFormedV.resBorrow_iff.mp hi).2.2.2.1
      obtain ⟨b, hb⟩ := LftVar.LC_nil_exists (Value.WellFormedV.resBorrow_iff.mp hi).2.2.2.2
      cases b with
      | none => cases hb
      | some b =>
          cases hb
          obtain ⟨c, hc, hcurrent, rebuild⟩ :=
            hold.resBorrow_initial_projectionRec (hp.wellFormedL hw.toL) (hp.wellFormedV hw).toLCv
              (LftLiveOptV_free.mp hli.unfoldStep.2.1)
          obtain ⟨c', hc', hnewCurrent, rebuild'⟩ :=
            hnew.resBorrow_initial_projectionRec hw.toL hw.toLCv (LftLiveOptV_free.mp hl.unfoldStep.2.1)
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

/-- `ConstructorRefines.project_loan_pathRec` under `⊢_G ≤ˢ`. -/
theorem ConstructorRefines.project_loan_pathM
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : LLBCA.Polarity}
    {initial target source projected : Value}
    (h : ConstructorRefines D initial target) (hD : D.WellFormed)
    (hi : initial.WellFormedV D Δ.toBC) (hli : initial.AllValidLifetimes Γ.toLftCtx)
    (hp : InitialLoanPath Γ.toLftCtx source projected) (hw : source.WellFormedV D Δ.toBC)
    (hold : LLBCA.SharedSubtypeMixed D Δ Γ G ε projected initial)
    (hnew : LLBCA.SharedSubtypeMixed D Δ Γ G ε source target)
    (hεp : ∀ Γ_b, ε ≠ .pos Γ_b := by intro _ h; nomatch h) :
    LLBCA.SharedSubtypeMixed D Δ Γ G ε projected target := by
  have hl := (h.initial_supportRec hD hi).1 Γ.toLftCtx hli
  have ht := (hnew.pkill.wellFormedL_iff hD hw.closed).mp hw.toL
  unfold ConstructorRefines at h
  split at h
  case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
      exact hp.project_observationM hw.toL hnew hl trivial
  case h_4 =>
      have hc := h.project_loan_pathM hD (Value.WellFormedV.mutLoan_iff.mp hi).1
        hli.unfoldStep.2 hp hw (.transRule hold (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
          (.transRule hnew (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))) hεp
      exact .mutLoanRight rfl rfl (by rw [LLBCA.LftCtx.kill_none]; exact hc)
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨β, rfl⟩ := LftVar.exists_monadLift_of_closed (Value.WellFormedV.shrLoan_iff.mp hi).2
      have hc := h.project_loan_pathM hD (Value.WellFormedV.shrLoan_iff.mp hi).1
        hli.unfoldStep.2 hp hw (.transRule hold (.shrLoanLeft rfl rfl (.refl rfl)))
          (.transRule hnew (.shrLoanLeft rfl rfl (.refl rfl))) hεp
      exact .shrLoanRight rfl rfl hc
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      rename_i old α p c new
      obtain ⟨α, rfl⟩ := LftVar.exists_monadLift_of_closed
        (Value.WellFormedV.resLoan_iff.mp hi).2.2.2.2.2.1
      have hnewFuture : LLBCA.SharedSubtypeMixed D Δ Γ G ε source new :=
        .transRule hnew (LLBCA.SharedSubtypeMixed.of_bc_le_pol hεp (hK := Ctx.Le.refl _)
          ((InitialLoanPath.resLoan (α := α) (β := none) rfl .empty (.refl rfl)).toSharedRec ht))
      rcases α with _ | α
      · have holdFuture : LLBCA.SharedSubtypeMixed D Δ Γ G ε projected old :=
          .transRule hold (LLBCA.SharedSubtypeMixed.of_bc_le_pol hεp (hK := Ctx.Le.refl _)
            ((InitialLoanPath.resLoan (α := none) (β := none) rfl .empty
              (.refl rfl)).toSharedRec hi.2))
        have hc := h.project_loan_pathM hD (Value.WellFormedV.resLoan_iff.mp hi).2.2.2.2.1
          hli.unfoldStep.2.2.2.2 hp hw holdFuture hnewFuture hεp
        have hh := Value.WellFormedL.resLoan_iff.mp ht
        exact .transRule (.mutLoanRight (α := none) rfl rfl
            (by rw [LLBCA.LftCtx.kill_none]; exact hc))
          (.resLoanDeadRight (α := none) (β := none) rfl rfl .empty hh.1 (hh.1.symm.trans hh.2.1))
      · obtain ⟨f, hf, hfold, rebuild⟩ :=
          hold.resLoan_initial_lensRecPol (hp.wellFormedL hw.toL)
            (LftLiveOptV_free.mp hli.unfoldStep.1) hεp
        have hc := h.project_loan_pathM hD (Value.WellFormedV.resLoan_iff.mp hi).2.2.2.2.1
          hli.unfoldStep.2.2.2.2 (hp.trans hf) hw hfold hnewFuture hεp
        exact rebuild new hc
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed
        (Value.WellFormedV.resBorrow_iff.mp hi).2.2.2.1
      obtain ⟨b, hb⟩ := LftVar.LC_nil_exists (Value.WellFormedV.resBorrow_iff.mp hi).2.2.2.2
      cases b with
      | none => cases hb
      | some b =>
          cases hb
          obtain ⟨c, hc, hcurrent, rebuild⟩ :=
            hold.resBorrow_initial_projectionRec (hp.wellFormedL hw.toL)
              (hp.wellFormedV hw).toLCv (LftLiveOptV_free.mp hli.unfoldStep.2.1)
          obtain ⟨c', hc', hnewCurrent, rebuild'⟩ :=
            hnew.resBorrow_initial_projectionRec hw.toL hw.toLCv
              (LftLiveOptV_free.mp hl.unfoldStep.2.1)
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
  h.project_loan_pathRec hD hi.toV hli hp hw.toV hold hnew

end BorrowCheck.BC

end
