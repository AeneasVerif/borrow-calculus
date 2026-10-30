/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedAdtInversion — inversions of shared views at ADT or
  constructor targets below loans, through SharedSubtype-Exists-Subsume and SharedSubtype-Lower.

  The statements are generalised from an ADT or constructor target to an ADT spine (dead loans
  above an ADT or constructor type, `BC.Value.AdtSpine`) or an ADT core (`BC.Value.AdtCore`): the
  BC steps absorbed by SharedSubtype-Exists-Subsume towards such a target start from a target of
  the same kind (`BC.ExtSubtype.adtSpine_back`, `BC.ExtSubtype.adtCore_back`), and the loan rules
  on the right peel its loans (a dead mutable loan does not change the context). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSpineInversion
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.BC.Proofs.ExtAdtSpine

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The child of a place-transparent wrapper (shared, fake or virtual mutable loan, ghost,
    activated reserved loan or borrow, virtual bottom). Proof-only. -/
def Value.transparentChild : Value → Option Value
  | .shrLoan _ _ _ v | .fakeMutLoan _ v | .virtualMutLoan _ _ v _ _ | .ghost v _ => some v
  | .activatedResLoan _ _ _ _ _ v _ | .activatedResBorrow _ _ _ _ v => some v
  | .bot v _ => v
  | _ => none

/-- **A place-transparent wrapper seen at an ADT spine is seen through**: its child is seen at
    the same spine, in a shared mode whose `shared-exists` lifetime is live. A virtual mutable
    loan is only seen at a spine through a dead loan (excluded by its live initial lifetime);
    the wrappers seen at the matching loan type are seen through by the loan rules on the right
    (the activated reserved loan by SharedSubtype-ReservedLoan-Dead-Right, whose compatibility
    premises come from the well-formedness of the target). -/
theorem SharedSubtypeVT.transparent_adtSpine {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γwf : LftCtx} {Αwf : BC.LftSet} {allow : Bool} (hD : D.WellFormed) :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ m v τ → v.WellFormed D Δ Γwf Αwf allow → m.IsShared →
      (∀ ρ, m = .sharedExists ρ → ¬ BC.LftDead Γ ρ) → v.AllValidLifetimes Γ →
      ∀ {child : Value}, v.transparentChild = some child → τ.AdtSpine Γ →
      SharedSubtypeVT D Δ Γ m child τ := by
  intro Γ m v τ h
  induction h with
  | virtualMutLoanSkip hv hs | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs
  | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs | ghost hv hs =>
      intro _ _ _ _ child hc _
      subst hv
      simp only [Value.transparentChild, Option.some.injEq] at hc
      subst child
      exact hs
  | virtualMutLoan hv hle _ hs =>
      intro _ _ hρ hal child _ hsp
      subst hv
      have hd := hs.adtSpine_back hρ hsp
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
      exact (not_dead_of_live_le hal.1 hle hd.1).elim
  | virtualMutLoanExists hv hm' hle _ hs =>
      intro _ _ hρ _ child _ hsp
      have hd := hs.adtSpine_back hρ hsp
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
      exact (hρ _ hm' (hd.1.leDead hle)).elim
  | existsSubsume hm' _ hs ih =>
      intro hw hm hρ hal child hc hsp
      exact .existsSubsume hm' (ih hw hm hρ hal hc (hs.adtSpine_back hρ hsp)) hs
  | lower hm' hle _ ih =>
      intro hw _ hρ hal child hc hsp
      exact .lower hm' hle (ih hw (BC.ExtSubtypeMode.isShared_sharedExists _)
        (fun _ h hd => by
          cases h
          exact hρ _ hm' (hd.leDead hle)) hal hc hsp)
  | mutLoanRight ht _ ih =>
      intro hw _ _ hal child hc hsp
      subst ht
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
      have e := LftCtx.kill_eq_of_dead hsp.1
      refine .mutLoanRight rfl ?_
      rw [e] at ih ⊢
      exact ih hw BC.ExtSubtypeMode.isShared_sharedStrict (fun _ h => by cases h) hal hc hsp.2
  | shrLoanRight ht _ ih =>
      intro hw hm hρ hal child hc hsp
      subst ht
      exact .shrLoanRight rfl (ih hw hm hρ hal hc hsp)
  | resLoanDeadRight ht hd hc₁ hc₂ _ ih =>
      intro hw hm hρ hal child hc hsp
      subst ht
      exact .resLoanDeadRight rfl hd hc₁ hc₂ (ih hw hm hρ hal hc hsp)
  | fakeMutLoan hv ht _ hi _ =>
      intro _ hm _ _ child hc hsp
      subst hv ht
      simp only [Value.transparentChild, Option.some.injEq] at hc
      subst child
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
      refine .mutLoanRight rfl ?_
      rw [LftCtx.kill_eq_of_dead hsp.1, ← hm.strict_eq]
      exact hi
  | fakeMutLoanExists hv ht _ _ hi _ =>
      intro _ _ _ _ child hc hsp
      subst hv ht
      simp only [Value.transparentChild, Option.some.injEq] at hc
      subst child
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
      refine .mutLoanRight rfl ?_
      rw [LftCtx.kill_eq_of_dead hsp.1]
      exact hi
  | shrLoan hv ht hi _ =>
      intro _ _ _ _ child hc _
      subst hv ht
      simp only [Value.transparentChild, Option.some.injEq] at hc
      subst child
      exact .shrLoanRight rfl hi
  | activatedResLoan hv ht hd hcp hs hi _ =>
      intro hw _ _ _ child hc _
      subst hv ht
      have hτw := (SharedSubtypeVT.activatedResLoan rfl rfl hd hcp hs hi).wellFormed hD hw
      rw [BC.Value.WellFormedL.resLoan_iff] at hτw
      simp only [Value.transparentChild, Option.some.injEq] at hc
      subst child
      exact .resLoanDeadRight rfl hd hτw.1 (hτw.1.symm.trans hτw.2.1) hi
  | bot ht _ | resBorrowRight ht _ _ | activatedResBorrow _ ht _ =>
      intro _ _ _ _ child _ hsp
      subst ht
      simp [BC.Value.AdtSpine] at hsp
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | cyclicMutLoan hv | resBorrow hv
  | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv | resLoan hv
  | resLoanExists hv | cyclicResLoan hv | cyclicResLoanExists hv | box hv | tuple hv
  | adt hv | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | fnPtr hv =>
      intro _ _ _ _ child hc _
      subst hv
      simp [Value.transparentChild] at hc
  | botBot _ ht _ =>
      intro _ _ _ _ child _ hsp
      subst ht
      simp [BC.Value.AdtSpine] at hsp

/-- **A conditional value is never seen at an ADT core**, in every context and mode: the
    conditional rules see it at a conditional type, and the BC steps absorbed by
    SharedSubtype-Exists-Subsume towards an ADT core start from an ADT core. -/
theorem SharedSubtypeVT.ite_not_adtCore {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ m v τ →
      ∀ {s : SymbolId} {b : Bool} {child : Value} {other₀ other : BC.Value},
        v = .ifThenElse s b child other₀ other → τ.AdtCore → False := by
  intro Γ m v τ h
  induction h with
  | existsSubsume _ _ hs ih =>
      intro s b child other₀ other hv hc
      exact ih hv (hs.adtCore_back hc)
  | lower _ _ _ ih =>
      intro s b child other₀ other hv hc
      exact ih hv hc
  | mutLoanRight ht _ ih | shrLoanRight ht _ ih =>
      intro s b child other₀ other hv hc
      subst ht
      exact ih hv hc
  | resLoanDeadRight ht _ _ _ _ ih =>
      intro s b child other₀ other hv hc
      subst ht
      exact ih hv hc
  | ifThenElseTrue _ ht _ _ _ | ifThenElseFalse _ ht _ _ _ | bot ht _ | resBorrowRight ht _ _ =>
      intro s b child other₀ other _ hc
      subst ht
      simp [BC.Value.AdtCore] at hc
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv | activatedResBorrow hv
  | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv | box hv | tuple hv
  | botBot hv | botEnter hv | shrLoanLeft hv | adt hv | adtView hv | cons hv | symbolicElim hv
  | symbolicSubtype hv | fnPtr hv | ghost hv =>
      intro s b child other₀ other hv'
      subst hv'
      cases hv

/-- **A reserved loan of live reservation lifetime is never seen at an ADT spine**, in a shared
    mode whose `shared-exists` lifetime is live: the BC steps of its rules would make that
    lifetime dead (`BC.ExtSubtype.adtSpine_back`). -/
theorem SharedSubtypeVT.resLoan_not_adtSpine {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ m v τ →
      ∀ {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β α : Option Lifetime}
        {p f : BC.Value} {ts : List BC.Value} {current : Value},
        v = .resLoan res ℓ α₀ α p current vis β₀ β f ts → BC.LftLive Γ β₀ →
        (∀ ρ, m = .sharedExists ρ → ¬ BC.LftDead Γ ρ) → τ.AdtSpine Γ → False := by
  intro Γ m v τ h
  induction h with
  | resLoan hv _ hb _ _ _ hs =>
      intro res vis ℓ α₀ β₀ β α p f ts current hv' hl hρ hsp
      rw [hv'] at hv
      injection hv with _ _ _ _ _ _ _ hβ₀
      subst hβ₀
      have hd := hs.adtSpine_back hρ hsp
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
      exact (hd.1.leDead hb).not_live hl
  | resLoanExists hv hmρ _ _ hb _ _ _ hs =>
      intro res vis ℓ α₀ β₀ β α p f ts current _ _ hρ hsp
      have hd := hs.adtSpine_back hρ hsp
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hd
      exact hρ _ hmρ (hd.1.leDead hb)
  | existsSubsume _ _ hs ih =>
      intro res vis ℓ α₀ β₀ β α p f ts current hv hl hρ hsp
      exact ih hv hl hρ (hs.adtSpine_back hρ hsp)
  | lower hm' hle _ ih =>
      intro res vis ℓ α₀ β₀ β α p f ts current hv hl hρ hsp
      exact ih hv hl (fun _ h hd => by
        cases h
        exact hρ _ hm' (hd.leDead hle)) hsp
  | mutLoanRight ht _ ih =>
      intro res vis ℓ α₀ β₀ β α p f ts current hv hl _ hsp
      subst ht
      simp only [BC.Value.AdtSpine, BC.LftVar.toFree?_monadLift] at hsp
      rw [LftCtx.kill_eq_of_dead hsp.1] at ih
      exact ih hv hl (fun _ h => by cases h) hsp.2
  | shrLoanRight ht _ ih =>
      intro res vis ℓ α₀ β₀ β α p f ts current hv hl hρ hsp
      subst ht
      exact ih hv hl hρ hsp
  | resLoanDeadRight ht _ _ _ _ ih =>
      intro res vis ℓ α₀ β₀ β α p f ts current hv hl hρ hsp
      subst ht
      exact ih hv hl hρ hsp
  | bot ht _ | resBorrowRight ht _ _ =>
      intro res vis ℓ α₀ β₀ β α p f ts current _ _ _ hsp
      subst ht
      simp [BC.Value.AdtSpine] at hsp
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv | activatedResBorrow hv
  | activatedResBorrowSkip hv | cyclicResLoan hv
  | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv | box hv | tuple hv
  | botBot hv | botEnter hv | shrLoanLeft hv | adt hv | adtView hv | cons hv | symbolicElim hv
  | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv | ghost hv =>
      intro res vis ℓ α₀ β₀ β α p f ts current hv'
      subst hv'
      cases hv

end BorrowCheck.LLBCA

end
