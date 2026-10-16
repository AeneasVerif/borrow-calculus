module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorOrdinary
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SourceDepth

@[expose] public section

namespace BorrowCheck.BC

private theorem Value.ObservationHead.accessHead_eq {v : Value} (h : v.ObservationHead) :
    accessHead v = v := by
  cases v with
  | box | tuple | mutBorrow | shrBorrow | adt | cons => rfl
  | lit | symbolic | ifThenElse | var | mutLoan | shrLoan | resLoan | resBorrow | bot | fnPtr =>
      cases h

private theorem Value.ObservationHead.constructorHead {v : Value} (h : v.ObservationHead) :
    v.ConstructorHead := by
  cases v with
  | box | tuple | mutBorrow | shrBorrow | adt | cons => exact h
  | lit | symbolic | ifThenElse | var | mutLoan | shrLoan | resLoan | resBorrow | bot | fnPtr =>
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
  | adtStructAdt hs ht hd hn hnα hnα' hnτ hc hf | fnPtr hs ht =>
      subst hs
      simp only [accessHead]
      exact ⟨.refl rfl, original, .refl rfl⟩
  | mutLoan hs ht ha hc | shrLoan hs ht ha hc | resLoan hs ht ha hb hp hc hf
  | resBorrow hs ht ha hb hp hf | resLoanRight ht hd hp hf hi | resBorrowRight ht hi
  | bot hs ht hf hc | mutLoanRight hs ht hi hf | mutLoanSame hs ht hi | shrLoanRight hs ht hi =>
      subst ht
      cases ho
  | mutLoanDeadLeft hs ht hd hi =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrLoanDeadLeft hs ht hd hi =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrLoanSubsumed hs ht hm ha hi =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resLoanLeft hs hpc hcf hcs hce hf hi =>
      subst hs
      rename_i a b p c f e
      have hpos : 0 < sizeOf a := by
        cases a with
        | none => simp
        | some a => simp; omega
      have hrl := Value.WellFormed.resLoan_iff.mp hw
      have hfw := hrl.2.2.2.2.1
      have himage := hi.toSubtype.toShared hD
        (Value.WellFormed.mutLoan_iff.mpr ⟨hfw, hrl.2.2.2.2.2.2⟩)
      have hd := himage.constructor_mutLoan_dead rfl hlt ho.constructorHead
      cases b with
      | some b =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      | none =>
        -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
  | resBorrowLeft hs hd hi =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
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
  (h.toTransFree hD hw hlt.toLCv).normalize_observation hD hw hl hlt hco ho

end BorrowCheck.BC

end
