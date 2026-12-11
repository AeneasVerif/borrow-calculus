module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorOrdinary
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SourceDepth
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

private theorem Ty.ObservationHead.accessHead_eq {v : Ty} (h : v.ObservationHead) :
    accessHead v = v := by
  cases v with
  | box | tuple | mutBorrow | shrBorrow | adt | cons | variants => rfl
  | lit | symbolic | ifThenElse | var | mutLoan | shrLoan | resLoan | resBorrow | bot | fnPtr =>
      cases h

private theorem Ty.ObservationHead.constructorHead {v : Ty} (h : v.ObservationHead) :
    v.ConstructorHead := by
  cases v with
  | box | tuple | mutBorrow | shrBorrow | adt | cons => exact h
  | variants => trivial
  | lit | symbolic | ifThenElse | var | mutLoan | shrLoan | resLoan | resBorrow | bot | fnPtr =>
      cases h

private theorem Ty.ObservationHead.not_dead_mutBorrow {Γ : LftCtx} {α : Option Lifetime}
    {τ_p τ_c : Ty} (hd : LftDead Γ α) (hl : (Ty.mutBorrow α τ_p τ_c).ValidLifetimes Γ)
    (ho : (Ty.mutBorrow α τ_p τ_c).ObservationHead) : False := by
  cases α with
  | none => simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_none, Ty.ObservationHead] at ho
  | some a => exact LftValidV.not_dead_toFree hl.unfoldStep.1 (fun h => by cases h) hd

private theorem Ty.ObservationHead.not_dead_shrBorrow {Γ : LftCtx} {α : Option Lifetime}
    {τ : Ty} (hd : LftDead Γ α) (hl : (Ty.shrBorrow α τ).ValidLifetimes Γ)
    (ho : (Ty.shrBorrow α τ).ObservationHead) : False := by
  cases α with
  | none => simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_none, Ty.ObservationHead] at ho
  | some a => exact LftValidV.not_dead_toFree hl.unfoldStep.1 (fun h => by cases h) hd

theorem SubtypeTF.normalize_observation
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {source target : Ty}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : source.ValidLifetimes Γ) (hlt : target.ValidLifetimes Γ)
    (hco : AccessCoherent D Δ Γ source)
    (ho : target.ObservationHead) (h : SubtypeTF D Δ Γ Α source target) :
    Subtype D Δ Γ Α source (accessHead source) ∧
      Subtype D Δ Γ Α (accessHead source) target ∧
      SharedSubtype D Δ Γ (accessHead source) source := by
  have original := h.toSubtype
  cases h with
  | refl he =>
      subst he
      rw [ho.accessHead_eq]
      exact ⟨.refl, .refl, .refl⟩
  | literalValue hs ht | symbolicElim hs ht | symbolicSubtype hs ht hi
  | ifThenElse hs ht h₀ h₁ | symbolicLeft hs hi =>
      subst hs
      exact ⟨.refl, original, .refl⟩
  | mutBorrow hs ht ha hp hc | shrBorrow hs ht ha hc | box hs ht hc
  | tuple hs ht hn hc | adt hs ht hd hnα ha hnτ hc
  | cons hs ht hnτ hc hn hf | consAdt _ hs ht | adtStruct _ hs ht
  | adtStructAdt _ hs ht | fnPtr hs ht | variantsAdt hs ht | variantsStruct hs ht
  | variantsCons hs ht | variants hs ht | consVariants hs ht | adtVariants hs ht =>
      subst hs
      simp only [accessHead]
      exact ⟨.refl, original, .refl⟩
  | mutLoan hs ht ha hc | shrLoan hs ht ha hc | resLoan hs ht ha hb hp hc hf
  | resBorrow hs ht ha hb hp hf | resLoanRight ht hd hp hf hi | resBorrowRight ht hi
  | bot hs ht hf hc | mutLoanRightForget hs ht hi hf | mutLoanRight hs ht hi
  | shrLoanRight hs ht hi =>
      subst ht
      cases ho
  | mutBorrowDeadRight ht hd _ _ _ =>
      subst ht
      exact (ho.not_dead_mutBorrow hd hlt).elim
  | shrBorrowDeadRight ht hd _ _ =>
      subst ht
      exact (ho.not_dead_shrBorrow hd hlt).elim
  | mutLoanDeadLeft hs ht hd hi =>
      subst hs; subst ht
      obtain ⟨hn, ht, hb⟩ := hi.normalize_observation hD (Ty.WellFormed.mutLoan_iff.mp hw).1
        hl.unfoldStep.2 hlt (hco.mono (.mutLoanDeadLeftOld rfl rfl (by decide) hd (.refl))) ho
      exact ⟨.mutLoanDeadLeftOld rfl rfl (by decide) hd hn, ht,
        .sharedMutLoanRightOld rfl rfl rfl (hb.mono (Ctx.Le.kill_self _ _))⟩
  | shrLoanDeadLeft hs ht hd hi =>
      subst hs; subst ht
      obtain ⟨hn, ht, hb⟩ := hi.normalize_observation hD (Ty.WellFormed.shrLoan_iff.mp hw).1
        hl.unfoldStep.2 hlt (hco.mono (.sharedShrLoanLeftOld rfl rfl rfl (.refl))) ho
      exact ⟨.shrLoanDeadLeftOld rfl rfl (by decide) hd hn, ht, .shrLoanRightOld rfl rfl
          hb.of_empty_alpha⟩
  | shrLoanSubsumed hs ht hm ha hi =>
      subst hs; subst ht
      obtain ⟨hn, ht, hb⟩ := hi.normalize_observation hD (Ty.WellFormed.shrLoan_iff.mp hw).1
        hl.unfoldStep.2 hlt (hco.mono (.sharedShrLoanLeftOld rfl rfl rfl (.refl))) ho
      exact ⟨.shrLoanSubsumedOld rfl rfl (by decide) hm ha hn, ht, .shrLoanRightOld rfl rfl
          hb.of_empty_alpha⟩
  | resLoanLeft hs hpc hcf hcs hce hf hi hwL =>
      subst hs
      rename_i a b p c f e
      have hpos : 0 < sizeOf (LftVar.ofOpt a) := by
        cases a with
        | none => simp [LftVar.ofOpt]
        | some a => simp only [LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec]; omega
      have hrl := Ty.WellFormed.resLoan_iff.mp hw
      have hfw := hrl.2.2.2.2.1
      have himage := hi.toSubtype.toShared
      have hd := himage.constructor_mutLoan_dead rfl hlt
        ((himage.closed_iff hD).mp ⟨hw.closed.2.2.2.1, hw.closed.2.2.2.2⟩) ho.constructorHead
      rw [LftVar.toFree?_monadLift] at hd
      cases b with
      | some b =>
        exact (LftValid.not_dead (BC.LftValid_some.mpr (LftValidV_free.mp hl.unfoldStep.2.1))
          hd).elim
      | none =>
          have hαn := hco.resLoan_empty_observer_var hl hrl.2.2.2.2.2.1
          cases a with
          | some a => simp at hαn
          | none =>
          have hstep : Subtype D Δ Γ Α (.resLoan none p c none f) (.mutLoan none f) :=
            SubtypeM.trans
              (.resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) hcs (.refl))
              (.resLoanActivate (β := none) rfl rfl (by decide) (.emptyDead rfl) (hce.symm.trans hcf) hf)
          have hsw : (Ty.mutLoan none f).WellFormed D Δ :=
            Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, LftVar.LC_none []⟩
          have hsl : (Ty.mutLoan none f).ValidLifetimes Γ := (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨LftValidV_none, hl.unfoldStep.2.2.2.2⟩)
          have hforward := hstep.toShared
          obtain ⟨hn, ht, hb⟩ := hi.normalize_observation hD hsw hsl hlt (hco.mono hforward) ho
          exact ⟨.trans hstep hn, ht,
            SubtypeM.trans hb (.resLoanDeadRight rfl rfl (by decide) (.emptyDead rfl) hpc hcf)⟩
  | resBorrowLeft hs hd hi =>
      subst hs
      rename_i a b p f
      have hpos : 0 < sizeOf (LftVar.ofOpt a) := by
        cases a with
        | none => simp [LftVar.ofOpt]
        | some a => simp only [LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec]; omega
      have hstep : Subtype D Δ Γ Α (.resBorrow a p b f) (.mutBorrow b f p) :=
        .resBorrowActivate rfl rfl (by decide) hd
      have hsw : (Ty.mutBorrow b f p).WellFormed D Δ := by
        have hh := Ty.WellFormed.resBorrow_iff.mp hw
        exact Ty.WellFormed.mutBorrow_iff.mpr ⟨hh.1.symm, hh.2.2.1, hh.2.1, hh.2.2.2.2⟩
      have hsl : (Ty.mutBorrow b f p).ValidLifetimes Γ := (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩)
      obtain ⟨hn, ht, hb⟩ := hi.normalize_observation hD hsw hsl hlt
        (hco.mono (hstep.toShared)) ho
      exact ⟨.trans hstep hn, ht, SubtypeM.trans hb (.resBorrowRight rfl rfl)⟩
termination_by sizeOf source
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

theorem Subtype.normalize_observation
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {source target : Ty}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : source.ValidLifetimes Γ) (hlt : target.ValidLifetimes Γ)
    (hco : AccessCoherent D Δ Γ source)
    (ho : target.ObservationHead) (h : Subtype D Δ Γ Α source target) :
    Subtype D Δ Γ Α source (accessHead source) ∧
      Subtype D Δ Γ Α (accessHead source) target ∧
      SharedSubtype D Δ Γ (accessHead source) source :=
  (h.toTransFree hD hw).normalize_observation hD hw hl hlt hco ho

end BorrowCheck.BC

end
