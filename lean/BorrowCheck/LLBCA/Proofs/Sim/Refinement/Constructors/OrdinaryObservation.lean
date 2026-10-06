module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorOrdinary
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SourceDepth

@[expose] public section

namespace BorrowCheck.BC

private theorem Value.ObservationHead.accessHead_eq {v : Value} (h : v.ObservationHead) :
    accessHead v = v := by
  cases v with
  | box | tuple | mutBorrow | shrBorrow | adt | cons => rfl
  | lit | symbolic | ifThenElse | var | mutLoan | shrLoan | resLoan | resBorrow | bot =>
      cases h

private theorem Value.ObservationHead.constructorHead {v : Value} (h : v.ObservationHead) :
    v.ConstructorHead := by
  cases v with
  | box | tuple | mutBorrow | shrBorrow | adt | cons => exact h
  | lit | symbolic | ifThenElse | var | mutLoan | shrLoan | resLoan | resBorrow | bot =>
      cases h

theorem SubtypeTF.normalize_observation
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {source target : Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : source.AllValidLifetimes Γ) (hlt : target.AllValidLifetimes Γ)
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
      exact ⟨.refl rfl, .refl rfl, .refl rfl⟩
  | literalValue hs ht | symbolicElim hs ht | symbolicSubtype hs ht hi
  | ifThenElse hs ht h₀ h₁ | symbolicLeft hs hi =>
      subst hs
      exact ⟨.refl rfl, original, .refl rfl⟩
  | mutBorrow hs ht ha hp hc | shrBorrow hs ht ha hc | box hs ht hc
  | tuple hs ht hn hc | adt hs ht hd hnα ha hnτ hc
  | cons hs ht hnτ hc hn hf | consAdt hs ht hd hnα hnτ hc hn he hlen hf
  | adtStruct hs ht hd hnα hn hnτ hc he hlen hf
  | adtStructAdt hs ht hd hn hnα hnα' hnτ hc hf =>
      subst hs
      simp only [accessHead]
      exact ⟨.refl rfl, original, .refl rfl⟩
  | mutLoan hs ht ha hc | shrLoan hs ht ha hc | resLoan hs ht ha hb hp hc hf
  | resBorrow hs ht ha hb hp hf | resLoanRight ht hd hp hf hi | resBorrowRight ht hi
  | bot hs ht hf hc | mutLoanRight hs ht hi hf | mutLoanSame hs ht hi | shrLoanRight hs ht hi =>
      subst ht
      cases ho
  | mutBorrowDeadRight ht hd hf hp hc =>
      subst ht
      rename_i a p c
      cases a with
      | none => cases ho
      | some a => exact (hd.not_live hlt.1).elim
  | shrBorrowDeadRight ht hd hf hc =>
      subst ht
      rename_i a c
      cases a with
      | none => cases ho
      | some a => exact (hd.not_live hlt.1).elim
  | mutLoanDeadLeft hs ht hd hi =>
      subst hs; subst ht
      obtain ⟨hn, ht, hb⟩ := hi.normalize_observation hD (Value.WellFormed.mutLoan_iff.mp hw)
        hl.2 hlt (hco.mono (.mutLoanDeadLeft rfl rfl hd (.refl rfl))) ho
      exact ⟨.mutLoanDeadLeft rfl rfl hd hn, ht,
        .mutLoanRight rfl rfl (hb.mono (Ctx.Le.kill_self _ _))⟩
  | shrLoanDeadLeft hs ht hd hi =>
      subst hs; subst ht
      obtain ⟨hn, ht, hb⟩ := hi.normalize_observation hD (Value.WellFormed.shrLoan_iff.mp hw)
        hl.2 hlt (hco.mono (.shrLoanLeft rfl rfl (.refl rfl))) ho
      exact ⟨.shrLoanDeadLeft rfl rfl hd hn, ht, .shrLoanRight rfl rfl hb⟩
  | shrLoanSubsumed hs ht hm ha hi =>
      subst hs; subst ht
      obtain ⟨hn, ht, hb⟩ := hi.normalize_observation hD (Value.WellFormed.shrLoan_iff.mp hw)
        hl.2 hlt (hco.mono (.shrLoanLeft rfl rfl (.refl rfl))) ho
      exact ⟨.shrLoanSubsumed rfl rfl hm ha hn, ht, .shrLoanRight rfl rfl hb⟩
  | resLoanLeft hs hpc hcf hcs hce hf hi =>
      subst hs
      rename_i a b p c f e
      have hpos : 0 < sizeOf a := by
        cases a with
        | none => simp
        | some a => simp; omega
      have hfw := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2
      have himage := hi.toSubtype.toShared hD (Value.WellFormed.mutLoan_iff.mpr hfw)
      have hd := himage.constructor_mutLoan_dead rfl hlt ho.constructorHead
      cases b with
      | some b => exact (hd.not_live hl.2.1).elim
      | none =>
          obtain rfl := hco.resLoan_empty_observer hl
          have hstep : Subtype D Δ Γ Α (.resLoan none p c none f) (.mutLoan none f) :=
            .transRule
              (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) hcs (.refl rfl))
              (.resLoanActivate rfl rfl .empty (hce.symm.trans hcf) hf)
          have hsw : (Value.mutLoan none f).WellFormed D Δ := Value.WellFormed.mutLoan_iff.mpr hfw
          have hsl : (Value.mutLoan none f).AllValidLifetimes Γ := ⟨trivial, hl.2.2.2.2⟩
          have hforward := hstep.toShared hD hw
          obtain ⟨hn, ht, hb⟩ := hi.normalize_observation hD hsw hsl hlt (hco.mono hforward) ho
          exact ⟨.trans hstep hn, ht,
            .transRule hb (.resLoanDeadRight rfl rfl .empty hpc hcf)⟩
  | resBorrowLeft hs hd hi =>
      subst hs
      rename_i a b p f
      have hpos : 0 < sizeOf a := by
        cases a with
        | none => simp
        | some a => simp; omega
      have hstep : Subtype D Δ Γ Α (.resBorrow a p b f) (.mutBorrow b f p) :=
        .resBorrowActivate rfl rfl hd
      have hsw := (hstep.wellFormed_iff hD).mp hw
      have hsl : (Value.mutBorrow b f p).AllValidLifetimes Γ := ⟨hl.2.1, hl.2.2.2, hl.2.2.1⟩
      obtain ⟨hn, ht, hb⟩ := hi.normalize_observation hD hsw hsl hlt
        (hco.mono (hstep.toShared hD hw)) ho
      exact ⟨.trans hstep hn, ht, .transRule hb (.resBorrowDeadRight rfl rfl hd)⟩
termination_by sizeOf source
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

theorem Subtype.normalize_observation
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {source target : Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : source.AllValidLifetimes Γ) (hlt : target.AllValidLifetimes Γ)
    (hco : AccessCoherent D Δ Γ source)
    (ho : target.ObservationHead) (h : Subtype D Δ Γ Α source target) :
    Subtype D Δ Γ Α source (accessHead source) ∧
      Subtype D Δ Γ Α (accessHead source) target ∧
      SharedSubtype D Δ Γ (accessHead source) source :=
  (h.toTransFree hD hw).normalize_observation hD hw hl hlt hco ho

end BorrowCheck.BC

end
