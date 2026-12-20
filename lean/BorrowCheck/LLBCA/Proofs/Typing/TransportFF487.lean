module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward

/-!
# The realization transport's R10.3 output at its wrappers (round m487A)

`reports/bc3-wA-m486.md` "what part 2 needs" item 2: the core transport
`transportSubtypeBackwardCoreHKeptF` keeps R10.3 (`Value.FFKept`, the fifth component of
`Value.TransportKeptF`); its wrappers drop it. The `…FF_m487A` twins below keep it, so that the
consumers (activations / give-backs, cyclic restore, the reserved return, ACT-LIFT, the retarget
completion) can write the transported value with its R10.3.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- `transportSubtypeSequenceBackward` keeping R10.3 (`Value.FFKept`). -/
theorem transportSubtypeSequenceBackwardFF_m487A {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed) (hΛ₀ : Λ₀ ⊆ Λ) (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ') (hallτs : ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.ACKept v' ∧ v.FFKept D Δ Γ v' := by
  obtain ⟨v', hs, he, hw, hv, hc, hkept⟩ := (transportSubtypeBackwardCoreHKeptF (Γh := Γ') hD hΛ
    hwf (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto
    (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) hHL hAD).2 hΛ₀ hallτs hseq
  exact ⟨v', hs, he, hw, hv.valid, hc, hkept.2.2.1, hkept.2.2.2.2.1⟩

/-- `transportSubtypeBackwardCore`'s single-step half keeping R10.3 (`Value.FFKept`). -/
theorem transportSubtypeBackwardCoreFF_m487A {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ τ' : BC.Ty}
    (hD : D.WellFormed) (hΛ : v.loanSet ⊆ Λ) (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimes Γ') (hto : (v.toBC = τ))
    (hallτ' : BC.Ty.ValidLifetimes Γ' τ') (hsub : BC.Subtype D Δ.toBC Γ Α τ τ')
    (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) :
    ∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.FFKept D Δ Γ v' := by
  obtain ⟨v', hs, he, hw, hv, hc, hkept⟩ := (transportSubtypeBackwardCoreHKeptF (Γh := Γ') hD hΛ
    hwf (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto hallτ' hsub hHL hAD).1
  exact ⟨v', hs, he, hw, hv.valid, hc, hkept.2.2.2.2.1⟩

/-- `transportNoHardSubtypeSequenceBackwardResFfk` keeping R10.3 (`Value.FFKept`). -/
theorem transportNoHardSubtypeSequenceBackwardFF_m487A {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed) (hΛ₀ : Λ₀ ⊆ Λ) (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hnh : v.NoHardPendingIn Γ) (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ') (hallτs : ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.ResKept v' ∧ v.ACKept v' ∧ v.FoldFieldsKeptV v' ∧ v.FFKept D Δ Γ v' := by
  obtain ⟨v', hs, he, hw, hv, hc, hkept⟩ := (transportSubtypeBackwardCoreHKeptF (Γh := Γ') hD hΛ
    hwf (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto
    (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) hHL hAD).2 hΛ₀ hallτs hseq
  have hlive := Value.hardCountIn_eq_zero.mp (Value.hardCountIn_eq_zero_iff_noHard.mpr hnh)
  refine ⟨v', hs, he, hw, hv.valid, ?_, hkept.2.1, hkept.2.2.1, hkept.2.2.2.1, hkept.2.2.2.2.1⟩
  intro Alpha hdead
  have hz : v.hardCount Alpha = 0 := by
    rw [Value.hardCount_eq_countP, List.countP_eq_zero]
    intro a ha
    simp only [decide_eq_true_eq]
    intro hmem
    exact (hdead a hmem).not_live (hlive a ha)
  have hb := hc Alpha hdead
  rw [hz] at hb
  exact Nat.le_trans hb (Nat.zero_le _)

/-- `transportLiveSubtypeSequenceBackwardRes` keeping R10.3 (`Value.FFKept`). -/
theorem transportLiveSubtypeSequenceBackwardFF_m487A {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed) (hΛ₀ : Λ₀ ⊆ Λ) (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ) (hallτs : ∀ σ ∈ τs, BC.Ty.ValidLifetimes Γ σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ) (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.ResKept v' ∧ v.ACKept v' ∧ v.FoldFieldsKeptV v' ∧ v.FFKept D Δ Γ v' :=
  transportNoHardSubtypeSequenceBackwardFF_m487A hD hΛ₀ hΛ hwf hvalid.noHardPendingIn hto hvalid
    hallτs hseq hHL hAD

end BorrowCheck.LLBCA

end
