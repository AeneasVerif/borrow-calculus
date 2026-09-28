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

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem materializeReservedBorrowMutable {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {res allowDead : Bool}
    {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β β' : Option Lifetime}
    {p f p' f' : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resBorrow res ℓ α₀ α p ts β₀ β f).WellFormed D Δ Γ Α allowDead)
    (hv : (Value.resBorrow res ℓ α₀ α p ts β₀ β f).AllValidLifetimes Γ')
    (hd : BC.LftDead Γ (some α))
    (hb : BC.LftGe Γ β β')
    (hp : BC.Subtype D Δ.toBC Γ ∅ (latestFuture p ts) p')
    (hf : BC.Subtype D Δ.toBC Γ ∅ f' f)
    (htarget : BC.Value.AllValidLifetimes Γ' (.mutBorrow β' f' p')) :
    Subtype D Δ Γ Α Λ (.resBorrow res ℓ α₀ α p ts β₀ β f)
      (.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f') ∧
    (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f').toBC =
      .mutBorrow β' f' p' ∧
    (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f').WellFormed D Δ Γ Α true ∧
    (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f').AllValidLifetimes Γ' ∧
    (∀ Alpha : Finset Lifetime,
      (Value.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f').hardCount Alpha =
        (Value.resBorrow res ℓ α₀ α p ts β₀ β f).hardCount Alpha) := by
  have hs := hw.2.2.2.2.1.snoc hp
  have hstep : Subtype D Δ Γ Α Λ (.resBorrow res ℓ α₀ α p ts β₀ β f)
      (.resBorrow false ℓ α₀ α p (ts ++ [p']) β₀ β' f') :=
    .resBorrow rfl rfl (.refl rfl) hb (List.prefix_append _ _) hs hf (fun _ => hd)
  refine ⟨hstep, ?_, (hw.to_allowDead).subtype hD hstep, ?_, fun _ => rfl⟩
  · simp only [Value.toBC, latestFuture_append_one]
  · refine ⟨hv.1, hv.2.1, hv.2.2.1, htarget.1, hv.2.2.2.2.1, htarget.2.1, ?_⟩
    intro τ hτ
    rcases List.mem_append.mp hτ with hτ | hτ
    · exact hv.2.2.2.2.2.2 τ hτ
    · exact List.mem_singleton.mp hτ ▸ htarget.2.2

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
    (hseq : subtypeSequence D Δ Γ Α τ τs) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) := by
  /- TODO(pending-reserved-loan-empty-future): the RB mutable view fixes the
     pending-RB obstruction, but this unrestricted statement is still false.
     Take Γ empty, an original Γ' containing a, and Δ mapping "a" to the empty
     tuple with no forget constraint. The locally well-formed source
       RL true ℓ a none (var "a") (Var "a" (tuple [])) true a a (var "a") []
     has an ordinary BC step changing only its future observer from some a
     to none. No annotated subtype can realize that exact reserved-loan image:
     pending RL always has a some future observer; hiding it needs actual
     current Forget, absent for Var "a"; an activated wrapper would need an
     inner mutable-future typing that discards that same non-forgettable current.
     A standard-axiom-only singleton no-output certificate is archived in
     rb-res-flag-recovery-astra-20260928-materialization-obstruction.lean.
     The missing capability is representing that empty future observer while
     retaining a non-forgettable pending current, not RB activation or lifetime
     validity in the checking context. No rule or hypothesis is changed here. -/
  sorry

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
    (hseq : subtypeSequence D Δ Γ Α τ τs) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      v'.toBC = latestFuture τ τs ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      v'.hardCountIn Γ ≤ v.hardCountIn Γ := by
  obtain ⟨v', hsub, hto', hwf', hvalid', hcount⟩ :=
    transportSubtypeSequenceBackward hD hΛ₀ hΛ hwf hto hvalid hallτs hseq
  exact ⟨v', hsub, hto', hwf', hvalid', Value.hardCountIn_le_of_forall hcount⟩

end BorrowCheck.LLBCA

end
