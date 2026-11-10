module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem transportSubtypeSequenceBackward {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      v.ACKept v' := by
  obtain ⟨v', hs, he, hw, hv, hc, hkept⟩ := (transportSubtypeBackwardCoreHKept (Γh := Γ') hD hΛ hwf
    (Value.AllValidLifetimesH.of_valid hvalid) (fun _ h => h) hto
    (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ) hHL hAD).2 hΛ₀ hallτs hseq
  exact ⟨v', hs, he, hw, hv.valid, hc, hkept.2.2⟩

/-- `transportSubtypeSequenceBackward`, additionally keeping frozen lifetimes
    under a condition `P` that makes the source frozen up to hidden shared
    loans and the target views frozen. Under `P` the transport runs with split
    validity: visible occurrences in `Γ.frozenOnly`, hidden ones in `Γ`. -/
theorem transportSubtypeSequenceBackwardFrozen {Δ : TyVarCtx}
    {Γk Γ Γf : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value} {P : Prop}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γk Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ)
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ σ)
    (hl : ∀ α, BC.LftLive Γf α → BC.LftLive Γ α)
    (hfrozen : P → v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γf ∧
      ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γf σ)
    (hseq : subtypeSequence D Δ Γk Α τ τs) (hHL : v.HiddenLive Γk)
    (hAD : v.AnchorsDead Γk) :
    ∃ v', subtypedValSequence D Δ Γk Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γk Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γk (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      (P → v'.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γf) := by
  by_cases hP : P
  · obtain ⟨hfv, hfτs⟩ := hfrozen hP
    have hH := Value.AllValidLifetimesH.of_erase hfv hvalid
    obtain ⟨v', hs, he, hw, hv, hc⟩ := (transportSubtypeBackwardCoreH hD hΛ hwf hH hl
      hto (toBC_allLiveH (hwf.weak hD) hH hto) (BC.Subtype.refl' τ) hHL hAD).2 hΛ₀ hfτs hseq
    exact ⟨v', hs, he, hw, hv.toValid hl, hc, fun _ => hv.eraseHidden⟩
  · obtain ⟨v', hs, he, hw, hv, hc, -⟩ :=
      transportSubtypeSequenceBackward hD hΛ₀ hΛ hwf hto hvalid hallτs hseq hHL hAD
    exact ⟨v', hs, he, hw, hv, hc, fun h => absurd h hP⟩

/-- The no-hard specialization of `transportSubtypeSequenceBackwardFrozen`:
    hard-count bounds at every dead lifetime set, exactly as in
    `transportNoHardSubtypeSequenceBackward`. -/
theorem transportNoHardSubtypeSequenceBackwardFrozen {Δ : TyVarCtx}
    {Γk Γ Γf : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value} {P : Prop}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γk Α allowDead)
    (hnh : v.NoHardPendingIn Γk)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ)
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ σ)
    (hl : ∀ α, BC.LftLive Γf α → BC.LftLive Γ α)
    (hfrozen : P → v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γf ∧
      ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γf σ)
    (hseq : subtypeSequence D Δ Γk Α τ τs) (hHL : v.HiddenLive Γk)
    (hAD : v.AnchorsDead Γk) :
    ∃ v', subtypedValSequence D Δ Γk Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γk Α true ∧
      v'.AllValidLifetimes Γ ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γk (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) ∧
      (P → v'.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γf) := by
  obtain ⟨v', hs, he, hw, hv, hc, hf⟩ :=
    transportSubtypeSequenceBackwardFrozen hD hΛ₀ hΛ hwf hto hvalid hallτs hl hfrozen hseq hHL hAD
  have hlive := Value.hardCountIn_eq_zero.mp (Value.hardCountIn_eq_zero_iff_noHard.mpr hnh)
  refine ⟨v', hs, he, hw, hv, ?_, hf⟩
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

theorem transportSubtypeSequenceBackwardIn {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : v.toBC = τ)
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      v'.toBC = latestFuture τ τs ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      v'.hardCountIn Γ ≤ v.hardCountIn Γ := by
  obtain ⟨v', hsub, hto', hwf', hvalid', hcount, -⟩ :=
    transportSubtypeSequenceBackward hD hΛ₀ hΛ hwf hto hvalid hallτs hseq hHL hAD
  exact ⟨v', hsub, hto', hwf', hvalid', Value.hardCountIn_le_of_forall hcount⟩

end BorrowCheck.LLBCA

end
