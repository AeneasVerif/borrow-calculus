/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSpineInversion — inversion of a shared view of a shared
  borrow at a shared-borrow spine, through SharedSubtype-Exists-Subsume and SharedSubtype-Lower.

  In a shared mode whose `shared-exists` lifetime is live, the BC steps absorbed by
  SharedSubtype-Exists-Subsume towards a shared-borrow spine are chains of ExtSubtype-SharedBorrow
  steps of the cores (`BC.ExtSubtype.shrCore_chain`), which do not depend on the mode: the view of
  a shared borrow at such a spine is a chain from the borrow's own type. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtShrSpine
public import BorrowCheck.BC.Proofs.ExtMutSpine
public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.BC

/-- A shared-borrow spine stays one in a weaker context. -/
theorem Value.ShrSpine.mono {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ') :
    ∀ {τ : Value}, τ.ShrSpine Γ → τ.ShrSpine Γ'
  | .shrBorrow _ _, _ => trivial
  | .mutLoan _ τ, hs => ⟨h.lftDead hs.1, Value.ShrSpine.mono h (τ := τ) hs.2⟩
  | .shrLoan _ τ, hs => Value.ShrSpine.mono h (τ := τ) hs
  | .resLoan _ _ _ _ τ, hs => ⟨h.lftDead hs.1, Value.ShrSpine.mono h (τ := τ) hs.2⟩
  | .lit _, hs | .var _, hs | .tuple _, hs | .box _, hs | .mutBorrow _ _ _, hs
  | .resBorrow _ _ _ _, hs | .bot _, hs | .fnPtr _ _ _ _, hs | .adt _ _ _, hs
  | .cons _ _ _ _, hs | .symbolic _ _, hs | .ifThenElse _ _ _, hs => hs

/-- A mutable-borrow spine stays one in a weaker context. -/
theorem Value.MutBorrowSpine.mono {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ') :
    ∀ {τ : Value}, τ.MutBorrowSpine Γ → τ.MutBorrowSpine Γ'
  | .mutBorrow _ _ _, _ => trivial
  | .resBorrow _ _ _ _, hs => h.lftDead hs
  | .mutLoan _ τ, hs => ⟨h.lftDead hs.1, Value.MutBorrowSpine.mono h (τ := τ) hs.2⟩
  | .shrLoan _ τ, hs => Value.MutBorrowSpine.mono h (τ := τ) hs
  | .resLoan _ _ _ _ τ, hs => ⟨h.lftDead hs.1, Value.MutBorrowSpine.mono h (τ := τ) hs.2⟩
  | .lit _, hs | .var _, hs | .tuple _, hs | .box _, hs | .shrBorrow _ _, hs
  | .bot _, hs | .fnPtr _ _ _ _, hs | .adt _ _ _, hs
  | .cons _ _ _ _, hs | .symbolic _ _, hs | .ifThenElse _ _ _, hs => hs

/-- A chain of shared-borrow steps transports to an equivalent context. -/
theorem ShrCoreChain.equiv {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    (hΓΓ' : Ctx.Le Γ Γ') (hΓ'Γ : Ctx.Le Γ' Γ) {a b : Value}
    (h : ShrCoreChain D Δ Γ a b) : ShrCoreChain D Δ Γ' a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
      obtain ⟨α, β, τ, τ', ha, hb, hge, hst⟩ := hs
      exact ih.tail ⟨α, β, τ, τ', ha, hb, hΓΓ'.lftLe hge, hst.equiv_ext hΓΓ' hΓ'Γ⟩

/-- A chain of shared-borrow steps is extended subtyping in every shared mode. -/
theorem ShrCoreChain.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : ExtSubtypeMode}
    (hm : m.IsShared) {a b : Value} (h : ShrCoreChain D Δ Γ a b) :
    ExtSubtype D Δ (.ext Γ) ∅ m a b := by
  induction h with
  | refl => exact .refl_ext _
  | tail _ hs ih =>
      obtain ⟨α, β, τ, τ', ha, hb, hge, hst⟩ := hs
      refine ih.trans_ext (.shrBorrow ha hb hge
        ⟨ExtLftCtx.notForbidden_ext _ _, ExtLftCtx.notForbidden_ext _ _⟩ ?_)
      rw [ExtLftCtx.seal_ext, ExtSubtypeMode.share, if_neg hm.ne_fnptr]
      exact hst

/-- The lifetimes at the two ends of a chain of shared-borrow steps are ordered. -/
theorem ShrCoreChain.lftGe {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (h : ShrCoreChain D Δ Γ a b) :
    ∀ {α β : Option Lifetime} {τ τ' : Value}, a = .shrBorrow α τ → b = .shrBorrow β τ' →
      LftGe Γ α β := by
  induction h with
  | refl =>
      intro α β τ τ' ha hb
      rw [ha] at hb
      injection hb with hαβ
      rw [LftVar.monadLift_inj] at hαβ
      subst hαβ
      exact LftLe.refl rfl
  | tail _ hs ih =>
      intro α β τ τ' ha hb
      obtain ⟨α₁, β₁, τ₁, τ₁', hb₁, hc, hge, -⟩ := hs
      rw [hb] at hc
      injection hc with hββ
      rw [LftVar.monadLift_inj] at hββ
      subst hββ
      exact LftLe.trans hge (ih ha hb₁)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

private theorem killSelf (Γ : LftCtx) (α : Option Lifetime) :
    BC.Ctx.Le Γ (Γ.kill α) := by
  rw [LftCtx.kill_toLftCtx]
  exact BC.Ctx.Le.kill_self _ α

private theorem killDead {Γ : LftCtx} {α : Option Lifetime} (h : LftDead Γ α) :
    BC.Ctx.Le (Γ.kill α) Γ := by
  rw [LftCtx.kill_toLftCtx]
  exact BC.Ctx.Le.kill_dead h

/-- **A shared view of a shared borrow at a shared-borrow spine** is a chain of
    ExtSubtype-SharedBorrow steps from the borrow's own type `&α₀ τ₀` to the core of the spine, in
    a shared mode whose `shared-exists` lifetime is live: SharedSubtype-Exists-Subsume steps
    towards the spine are such chains (`BC.ExtSubtype.shrCore_chain`), SharedSubtype-Lower keeps
    the mode live, and the loan rules on the right peel dead loans of the spine. -/
theorem SharedSubtypeVT.shrBorrow_spine {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ m v τ →
      ∀ {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ_b : BC.Value},
        v = .shrBorrow ℓ α₀ τ₀ α τ_b → m.IsShared →
        (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ ρ) → τ.ShrSpine Γ →
        BC.ShrCoreChain D Δ.toBC Γ (.shrBorrow (some α₀) τ₀) τ.shrCore := by
  intro Γ m v τ h
  induction h with
  | shrBorrow hv ht _ hs =>
      intro ℓ α₀ τ₀ α τ_b hv₀ hm hρ _
      subst hv₀ ht
      cases hv
      exact (hs.shrCore_chain ⟨rfl, rfl⟩ hρ hm.ne_fnptr trivial).2
  | existsSubsume _ _ hs ih =>
      intro ℓ α₀ τ₀ α τ_b hv₀ hm hρ hsp
      obtain ⟨hsp₁, hc⟩ := hs.shrCore_chain ⟨rfl, rfl⟩ hρ hm.ne_fnptr hsp
      exact (ih hv₀ hm hρ hsp₁).trans hc
  | lower hm' hle _ ih =>
      intro ℓ α₀ τ₀ α τ_b hv₀ _ hρ hsp
      exact ih hv₀ (BC.ExtSubtypeMode.isShared_sharedExists _)
        (fun _ h hd => by
          cases h
          exact hρ _ hm' (hd.leDead hle)) hsp
  | mutLoanRight hτ _ ih =>
      intro ℓ α₀ τ₀ α τ_b hv₀ _ _ hsp
      subst hτ
      simp only [BC.Value.ShrSpine, BC.LftVar.toFree?_monadLift] at hsp
      have hc := ih hv₀ BC.ExtSubtypeMode.isShared_sharedStrict (fun _ h => by cases h)
        (hsp.2.mono (killSelf _ _))
      exact hc.equiv (killDead hsp.1) (killSelf _ _)
  | shrLoanRight hτ _ ih =>
      intro ℓ α₀ τ₀ α τ_b hv₀ hm hρ hsp
      subst hτ
      exact ih hv₀ hm hρ hsp
  | resLoanDeadRight hτ _ _ _ _ ih =>
      intro ℓ α₀ τ₀ α τ_b hv₀ hm hρ hsp
      subst hτ
      exact ih hv₀ hm hρ hsp
  | bot hτ _ | resBorrowRight hτ _ =>
      intro ℓ α₀ τ₀ α τ_b _ _ _ hsp
      subst hτ
      exact hsp.elim
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | deadShrBorrow hv
  | mutLoan hv | mutLoanExists hv | virtualMutLoan hv | virtualMutLoanExists hv
  | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv | virtualMutLoanSkip hv
  | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv | cyclicResBorrow hv
  | cyclicResBorrowExists hv | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv
  | resLoanExists hv | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv
  | activatedResLoanSkip hv | box hv | tuple hv | botBot hv | botEnter hv | shrLoanLeft hv
  | adt hv | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | fnPtr hv | ghost hv =>
      intro ℓ α₀ τ₀ α τ_b hv₀
      subst hv₀
      cases hv

/-- **A pending reserved borrow is not seen at a mutable-borrow spine** in a shared mode whose
    `shared-exists` lifetime is live, when its initial lifetime `α₀` is live: the steps absorbed
    by SharedSubtype-Exists-Subsume towards a mutable-borrow spine start from a mutable-borrow
    spine (`BC.ExtSubtype.mutBorrowCore_chain`), and the reserved-borrow rules then make the
    reservation lifetime, which outlives `α₀`, dead. The views below SharedSubtype-MutableLoan-Right
    are in `kill(Γ, α^?)` with `α^?` dead, a context below the original one `Γ₀`. -/
theorem SharedSubtypeVT.resBorrow_not_mutBorrowSpine {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : LftCtx} {α₀ : Lifetime} (hα₀ : ¬ LftDead Γ₀ (some α₀)) :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ m v τ →
      ∀ {res : Bool} {ℓ : LoanId} {α : Lifetime} {p : BC.Value} {ts : List BC.Value}
        {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Value},
        v = .resBorrow res ℓ α₀ α p ts β₀ β f₀ f → BC.Ctx.Le Γ Γ₀ → m.IsShared →
        (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ ρ) → τ.MutBorrowSpine Γ → False := by
  intro Γ m v τ h
  induction h with
  | resBorrow he hα _ _ _ hs =>
      intro res ℓ α p ts β₀ β f₀ f hv₀ hle hm hρ hsp
      subst hv₀
      cases he
      have hd := (hs.mutBorrowCore_chain ⟨rfl, rfl⟩ hρ hm hsp).1
      simp only [BC.Value.MutBorrowSpine, BC.LftVar.toFree?_monadLift] at hd
      exact hα₀ (hle.lftDead (hd.leDead hα))
  | resBorrowExists he hmρ hα _ _ _ hs =>
      intro res ℓ α p ts β₀ β f₀ f hv₀ _ hm hρ hsp
      subst hv₀
      cases he
      have hd := (hs.mutBorrowCore_chain ⟨rfl, rfl⟩ hρ hm hsp).1
      simp only [BC.Value.MutBorrowSpine, BC.LftVar.toFree?_monadLift] at hd
      exact hρ _ hmρ (hd.leDead hα)
  | existsSubsume _ _ hs ih =>
      intro res ℓ α p ts β₀ β f₀ f hv₀ hle hm hρ hsp
      exact ih hv₀ hle hm hρ (hs.mutBorrowCore_chain ⟨rfl, rfl⟩ hρ hm hsp).1
  | lower hm' hle' _ ih =>
      intro res ℓ α p ts β₀ β f₀ f hv₀ hle _ hρ hsp
      exact ih hv₀ hle (BC.ExtSubtypeMode.isShared_sharedExists _)
        (fun _ h hd => by
          cases h
          exact hρ _ hm' (hd.leDead hle')) hsp
  | mutLoanRight hτ _ ih =>
      intro res ℓ α p ts β₀ β f₀ f hv₀ hle _ _ hsp
      subst hτ
      simp only [BC.Value.MutBorrowSpine, BC.LftVar.toFree?_monadLift] at hsp
      exact ih hv₀ ((killDead hsp.1).trans hle) BC.ExtSubtypeMode.isShared_sharedStrict
        (fun _ h => by cases h) (hsp.2.mono (killSelf _ _))
  | shrLoanRight hτ _ ih | resLoanDeadRight hτ _ _ _ _ ih =>
      intro res ℓ α p ts β₀ β f₀ f hv₀ hle hm hρ hsp
      subst hτ
      exact ih hv₀ hle hm hρ hsp
  | resBorrowRight hτ _ ih =>
      intro res ℓ α p ts β₀ β f₀ f hv₀ hle hm hρ _
      exact ih hv₀ hle hm hρ trivial
  | bot hτ _ =>
      intro res ℓ α p ts β₀ β f₀ f _ _ _ _ hsp
      subst hτ
      exact hsp.elim
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv
  | mutLoan hv | mutLoanExists hv | virtualMutLoan hv | virtualMutLoanExists hv
  | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv | virtualMutLoanSkip hv
  | fakeMutLoanSkip hv | shrLoan hv | cyclicResBorrow hv
  | cyclicResBorrowExists hv | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv
  | resLoanExists hv | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv
  | activatedResLoanSkip hv | box hv | tuple hv | botBot hv | botEnter hv | shrLoanLeft hv
  | adt hv | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | fnPtr hv | ghost hv =>
      intro res ℓ α p ts β₀ β f₀ f hv₀
      subst hv₀
      cases hv

end BorrowCheck.LLBCA

end
