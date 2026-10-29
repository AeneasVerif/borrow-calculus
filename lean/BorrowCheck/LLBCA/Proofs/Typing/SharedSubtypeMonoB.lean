/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMonoB — `SharedSubtypeVT.mono` for the bounded
  shared view `SharedSubtypeVTB U` (Lean-only proof device, see `SharedSubtypeBounded.lean`).

  The structure follows `SharedSubtypeVT.mono`. The extra hypothesis `hsatU` (the recorded hidden
  constraints at every mode lifetime bounded by `U`) closes the SharedSubtype-Lower and
  SharedSubtype-ReservedLoan-Exists cases, whose inner views are in a mode above the view's
  mode but below the bounds. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTransB

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

/-- A component recording the same constraints as `v` in every `shared-exists(λ)`. -/
theorem Value.SatBelowModes.child {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v w : Value}
    (heq : ∀ «λ» : Lifetime,
      Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v =
        Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) w)
    (h : Value.SatBelowModes Γ' H U v) : Value.SatBelowModes Γ' H U w :=
  h.sub (fun «λ» => (heq «λ»).symm.subset)

/-- The recorded constraints at a mode lifetime bounded by `U`, whether or not it is in `H`
    (the lifetimes below it which are not in `H` are themselves bounded by `U`). -/
theorem Value.SatBelowModes.atAny {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v : Value} {ρ : Option Lifetime}
    (h : Value.SatBelowModes Γ' H U v) (hρ : ∀ u ∈ U, LftLe Γ' ρ u) :
    Value.SatBelowMode Γ' H (.sharedExists ρ) v := by
  intro r hm «λ» hlam hle c hc
  have hr : ρ = some r := by
    injection hm
  subst hr
  exact h (some «λ») (fun u hu => hle.trans (hρ u hu))
    (fun r' hr' => by cases hr'; exact hlam) «λ» rfl «λ» hlam (LftLe.refl rfl) c hc

/-- `SharedSubtypeVT.mono_strict` for a bounded view in `shared-strict`. -/
theorem SharedSubtypeVTB.mono_sharedStrict {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hw : BC.Value.WellFormed D Δ.toBC τ)
    (h : SharedSubtypeVTB U D Δ Γ m v τ) (hm : m = .sharedStrict) :
    SharedSubtypeVTB U D Δ Γ' m v τ := by
  subst hm
  exact (h.toVT.mono_strict hD hΓΓ' hw).toVTB_strict rfl U

theorem SharedSubtypeVTB.mono {U : List (Option Lifetime)} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {m : BC.ExtSubtypeMode}
    {v : Value} {τ : BC.Value} (hD : D.WellFormed) (hsh : m.IsShared)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hnew : Γ.NewHiddenFacts Γ')
    (hw : BC.Value.WellFormed D Δ.toBC τ)
    (hsat : Value.SatBelowMode Γ' Γ.hidden m v)
    (hsatU : Value.SatBelowModes Γ' Γ.hidden U v)
    (h : SharedSubtypeVTB U D Δ Γ m v τ) :
    SharedSubtypeVTB U D Δ Γ' m v τ := by
  induction h generalizing Γ' with
  | lit hv hτ hs => exact .lit hv hτ (hs.mono_ext hD hΓΓ' (.lit rfl))
  | symbolicElim hv hτ hs ih =>
      exact .symbolicElim hv hτ (ih hD hsh hΓΓ' hnew (.lit rfl)
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | symbolicSubtype hv hτ hs ih =>
      exact .symbolicSubtype hv hτ (ih hD hsh hΓΓ' hnew (.lit rfl)
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | ifThenElseTrue hv hτ hs hc ih =>
      rw [hτ, BC.Value.WellFormed.ifThenElse_iff] at hw
      have hin := ih hD hsh hΓΓ' hnew hw.2.1
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
        (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
      rcases hsh with rfl | ⟨ρ, rfl⟩
      case inl =>
        exact .ifThenElseTrue hv hτ hin
          ((Pin.mono_sharedStrict hD hΓΓ' hw.2.2 hc.toPin).toPinB_of_ne (fun _ h => by cases h) _)
      case inr =>
        -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way
        -- weakening: `BC.ExtSubtype.mono_gen` carries a step binding `X` to `⟨Γ', X, ∅⟩` only
        -- when `ρ ∉ X` (`ModeOk`), which pins do not record. A step may bind `ρ`
        -- (ExtSubtype-Cons-Adt) while a nested `cross(Γ, m, β)` = `shared-strict` becomes
        -- `shared-exists(ρ)` in `Γ'`, whose `-Exists` steps need `ρ ∉ X`. Missing: the pin
        -- `pin(ext(Γ'), ∅, m, τ_c, τ'_c)`.
        exact .ifThenElseTrue hv hτ hin sorry
  | ifThenElseFalse hv hτ hc hs ih =>
      rw [hτ, BC.Value.WellFormed.ifThenElse_iff] at hw
      have hin := ih hD hsh hΓΓ' hnew hw.2.2
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
        (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
      rcases hsh with rfl | ⟨ρ, rfl⟩
      case inl =>
        exact .ifThenElseFalse hv hτ
          ((Pin.mono_sharedStrict hD hΓΓ' hw.2.1 hc.toPin).toPinB_of_ne (fun _ h => by cases h) _) hin
      case inr =>
        -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way
        -- weakening (see SharedSubtype-IfThenElse-True): `ModeOk` (`ρ ∉ X` for every step)
        -- is not recorded by pins. Missing: the pin `pin(ext(Γ'), ∅, m, τ_c, τ'_c)`.
        exact .ifThenElseFalse hv hτ sorry hin
  | var hv hτ hcontains => exact .var hv hτ hcontains
  | fnPtr hv hτ hs => exact .fnPtr hv hτ (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | tuple hv hτ hlen _ ih =>
      rw [hτ, BC.Value.WellFormed.tuple_iff] at hw
      exact .tuple hv hτ hlen (fun i hi => ih i hi hD hsh hΓΓ' hnew (hw _ (List.getElem_mem _))
        (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_tuple_subset i hi))
        (hsatU.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_tuple_subset i hi)))
  | mutBorrow hv hτ hα hp hc _ =>
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      exact .mutBorrow hv hτ (hΓΓ'.lftLe hα) (hp.mono_ext hD hΓΓ' hw.2.1)
        (hc.mono_sharedStrict hD hΓΓ' hw.2.2.1 hsh.strict_eq)
  | @mutBorrowExists U D Δ _ _ _ _ ρ _ α₀ _ γ _ _ _ _ τ''_c _ _ v_c hv hτ hm hγ hβ hc hcontent hs
      ih =>
      subst hm hv
      rw [hτ] at hw
      have hwsrc := hs.wf_bwd hD hw
      have hwc := (BC.Value.WellFormed.mutBorrow_iff.mp hwsrc).2.2.1
      have hγ' := hΓΓ'.lftLe hγ
      refine .mutBorrowExists rfl hτ rfl hγ' (hΓΓ'.lftLe hβ) hc ?_
        (hs.mono_ext hD hΓΓ' hwsrc)
      rcases cross_newHidden hΓΓ' hnew ρ γ with heq | ⟨hstrict, ρ₀, «λ», rfl, hcross, hlam, hlamρ, hlamγ⟩
      case inl =>
        rw [heq]
        refine ih hD ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hΓΓ' hnew hwc
          ?_ hsatU.crossMutBorrow
        rw [← heq]
        exact hsat.cross hγ' (fun «λ» hlam => shc_mutBorrow_eq «λ» hlam)
      case inr =>
        rw [hcross]
        have hstrictView : SharedSubtypeVTB (some α₀ :: U) D Δ Γ' .sharedStrict v_c τ''_c := by
          rw [hstrict] at hcontent
          exact hcontent.mono_sharedStrict hD hΓΓ' hwc rfl
        have hα : BC.LftLe Γ' (some «λ») (some α₀) := hlamγ.trans hγ'
        refine hstrictView.liftStrict Γ' (BC.ExtSubtypeMode.isShared_sharedExists _) ?_
        rw [← shc_mutBorrow_eq «λ» hα]
        exact hsat ρ₀ rfl «λ» hlam hlamρ
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      have hcur := Pin.mono_sharedStrict hD hΓΓ' hw.2.2.1 (hsh.strict_eq ▸ hcurrent)
      exact .cyclicMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono_ext hD hΓΓ' hw.2.1) (hsh.strict_eq ▸ hcur)
  | cyclicMutBorrowExists hv hτ hm hα hc hcurrent =>
      -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way weakening:
      -- `BC.ExtSubtype.mono_gen` carries each step binding `X` to `⟨Γ', X, ∅⟩` only when
      -- `ρ ∉ X` (`ModeOk`), which pins do not record (a stronger context may turn a `cross`
      -- result into `shared-exists(ρ)`). Missing: the pin
      -- `pin(ext(Γ'), ∅, m, &mut α τ_p,0 τ_c,0, &mut β τ'_p τ'_c)`.
      exact .cyclicMutBorrowExists hv hτ hm (hΓΓ'.lftLe hα) hc sorry
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      have hcur := Pin.mono_sharedStrict hD hΓΓ' hw.2.2.1 (hsh.strict_eq ▸ hcurrent)
      exact .deadMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono_ext hD hΓΓ' hw.2.1) (hsh.strict_eq ▸ hcur)
  | deadMutBorrowExists hv hτ hm hα hc hcurrent =>
      -- TODO(exadt-w3): a pinned view in `m = shared-exists(ρ)` under the one-way weakening
      -- (see SharedSubtype-CyclicMutableBorrow-Exists): `ModeOk` is not recorded by pins.
      -- Missing: the pin `pin(ext(Γ'), ∅, m, &mut α τ_p,0 τ_c,0, &mut β τ'_p τ'_c)`.
      exact .deadMutBorrowExists hv hτ hm (hΓΓ'.lftLe hα) hc sorry
  | shrBorrow hv hτ hα hshared =>
      rw [hτ] at hw
      exact .shrBorrow hv hτ (hΓΓ'.lftLe hα) (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | deadShrBorrow hv hτ hα hshared =>
      rw [hτ] at hw
      exact .deadShrBorrow hv hτ (hΓΓ'.lftLe hα)
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | mutLoan hv hα hmem hshared =>
      exact .mutLoan hv (hΓΓ'.lftLe hα) hmem (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | mutLoanExists hv hm hα hmem hshared =>
      exact .mutLoanExists hv hm (hΓΓ'.lftLe hα) hmem
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | virtualMutLoan hv hα hmem hshared =>
      exact .virtualMutLoan hv (hΓΓ'.lftLe hα) hmem
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | virtualMutLoanExists hv hm hα hmem hshared =>
      exact .virtualMutLoanExists hv hm (hΓΓ'.lftLe hα) hmem
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | @cyclicMutLoan U₀ D₀ Δ₀ Γ₀ m₀ v₀ τ₀ vis ℓ Α_c α β τ_f τ_view τ_seq hv hmem hshared =>
      rcases hsh with rfl | ⟨ρ, rfl⟩
      · exact .cyclicMutLoan hv hmem (Pin.mono_sharedStrict hD hΓΓ' hw hshared)
      · -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan uses the pinned relation; as in
        -- `SharedSubtypeVT.mono`, a pin in `shared-exists(ρ)` under the one-way weakening
        -- needs `ModeOk` for each step, which pins do not record. Missing:
        -- `pin(ext(Γ'), ∅, shared-exists(ρ), &mut_loan β τ_view, τ)`.
        exact .cyclicMutLoan (β := β) hv hmem sorry
  | fakeMutLoan hv hτ hα hi _ =>
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .fakeMutLoan hv hτ (hΓΓ'.lftLe hα) (hi.mono_sharedStrict hD hΓΓ' hw.1 hsh.strict_eq)
  | fakeMutLoanExists hv hτ hm hα hi _ =>
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .fakeMutLoanExists hv hτ hm (hΓΓ'.lftLe hα) (hi.mono_sharedStrict hD hΓΓ' hw.1 rfl)
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hD hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | fakeMutLoanSkip hv _ ih =>
      exact .fakeMutLoanSkip hv (ih hD hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | shrLoan hv hτ _ ih =>
      rw [hτ, BC.Value.WellFormed.shrLoan_iff] at hw
      exact .shrLoan hv hτ (ih hD hsh hΓΓ' hnew hw.1
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | resBorrow hv ha hb hmem hf hs =>
      have hrb := BC.Value.WellFormed.resBorrow_iff.mp (hs.wf_bwd hD hw)
      exact .resBorrow hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem (hf.mono_ext hD hΓΓ' hrb.2.2.1)
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | resBorrowExists hv hm ha hb hmem hf hs =>
      exact .resBorrowExists hv hm (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem hf
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | cyclicResBorrow hv ht hb hmem hf hc =>
      rw [ht, BC.Value.WellFormed.mutBorrow_iff] at hw
      exact .cyclicResBorrow hv ht (hΓΓ'.lftLe hb) hmem (hf.mono_ext hD hΓΓ' hw.2.1)
        (hc.mono_ext hD hΓΓ' (hc.wf_bwd hD hw.2.2.1))
  | cyclicResBorrowExists hv ht hm hb hmem hf hc =>
      -- TODO(exadt-w1): SharedSubtype-CyclicReservedBorrow-Exists now has a pinned premise in
      -- `m = shared-exists(ρ)`; as for SharedSubtype-CyclicMutableBorrow-Exists, carrying a
      -- step binding `X` to `⟨Γ', X, ∅⟩` by `BC.ExtSubtype.mono_gen` needs `ρ ∉ X`, which pins
      -- do not record. Missing: `pin(ext(Γ'), ∅, m, &β₀ mut (τ_f,0 | τ_view), τ)`.
      exact .cyclicResBorrowExists hv ht hm (hΓΓ'.lftLe hb) hmem hf sorry
  | activatedResBorrow hv ht hi ih =>
      rw [ht, BC.Value.WellFormed.resBorrow_iff] at hw
      exact .activatedResBorrow hv ht (ih hD hsh hΓΓ' hnew (BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩)
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | activatedResBorrowSkip hv hi ih =>
      exact .activatedResBorrowSkip hv (ih hD hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | resBorrowRight hτ hinner ih =>
      rw [hτ, BC.Value.WellFormed.resBorrow_iff] at hw
      exact .resBorrowRight hτ (ih hD hsh hΓΓ' hnew (BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩) hsat hsatU)
  | resLoan hv ha hb hp hi hmem hs _ =>
      have hrl := BC.Value.WellFormed.resLoan_iff.mp (hs.wf_bwd hD hw)
      exact .resLoan hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hp
        (hi.mono_sharedStrict hD hΓΓ' hrl.2.2.2.1 hsh.strict_eq) hmem
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | @resLoanExists U D Δ _ _ _ v_c _ _ _ _ τ'_c _ _ _ _ _ _ α₀ _ _ α' _ _ μ hv hm hμ hμU ha hb hp
      hcontent hmem hs ih =>
      subst hm hv
      have hwsrc := hs.wf_bwd hD hw
      have hwc := (BC.Value.WellFormed.resLoan_iff.mp hwsrc).2.2.2.1
      have hμU' : ∀ u ∈ U, LftLe Γ' μ u := fun u hu => hΓΓ'.lftLe (hμU u hu)
      have ha' := hΓΓ'.lftLe ha
      refine .resLoanExists rfl rfl (hΓΓ'.lftLe hμ) hμU' ha' (hΓΓ'.lftLe hb) hp ?_ hmem
        (hs.mono_ext hD hΓΓ' hwsrc)
      have hsatμ := hsatU.atAny hμU'
      rcases cross_newHidden hΓΓ' hnew μ α' with heq | ⟨hstrict, μ₀, «λ», rfl, hcross, hlam, hlamμ, hlamα⟩
      case inl =>
        rw [heq]
        refine ih hD ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hΓΓ' hnew hwc
          ?_ hsatU.crossResLoan
        rw [← heq]
        exact hsatμ.cross ha' (fun «λ» hlam => shc_resLoan_eq «λ» hlam)
      case inr =>
        rw [hcross]
        have hstrictView : SharedSubtypeVTB (some α₀ :: U) D Δ Γ' .sharedStrict v_c τ'_c := by
          rw [hstrict] at hcontent
          exact hcontent.mono_sharedStrict hD hΓΓ' hwc rfl
        have hα : BC.LftLe Γ' (some «λ») (some α₀) := hlamα.trans ha'
        refine hstrictView.liftStrict Γ' (BC.ExtSubtypeMode.isShared_sharedExists _) ?_
        rw [← shc_resLoan_eq «λ» hα]
        exact hsatμ μ₀ rfl «λ» hlam hlamμ
  | cyclicResLoan hv hb hmem hs =>
      exact .cyclicResLoan hv (hΓΓ'.lftLe hb) hmem (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | cyclicResLoanExists hv hm hb hmem hs =>
      exact .cyclicResLoanExists hv hm (hΓΓ'.lftLe hb) hmem
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | activatedResLoan hv ht hd hp hc hi ih =>
      rw [ht, BC.Value.WellFormed.resLoan_iff] at hw
      exact .activatedResLoan hv ht (hΓΓ'.lftDead hd) hp
        (hc.mono_ext hD hΓΓ' (hc.wf_bwd hD hw.2.2.2.1))
        (ih hD hsh hΓΓ' hnew (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩)
          (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | ghost hv hi ih =>
      exact .ghost hv (ih hD hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | activatedResLoanSkip hv hi ih =>
      exact .activatedResLoanSkip hv (ih hD hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      rw [hτ, BC.Value.WellFormed.resLoan_iff] at hw
      exact .resLoanDeadRight hτ (hΓΓ'.lftDead hdead) hpc hcf
        (ih hD hsh hΓΓ' hnew (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩)
          hsat hsatU)
  | box hv hτ _ ih =>
      rw [hτ, BC.Value.WellFormed.box_iff] at hw
      exact .box hv hτ (ih hD hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih =>
      exact .botEnter hv (ih hD hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih =>
      exact .shrLoanLeft hv (ih hD hsh hΓΓ' hnew hw
        (hsat.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints]))
          (hsatU.child (fun _ => by subst hv; simp [Value.sharedHiddenConstraints])))
  | mutLoanRight hτ hinner _ =>
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .mutLoanRight hτ (hinner.mono_sharedStrict hD (LftCtx.ctxLe_kill hΓΓ' _) hw.1 rfl)
  | shrLoanRight hτ _ ih =>
      rw [hτ, BC.Value.WellFormed.shrLoan_iff] at hw
      exact .shrLoanRight hτ (ih hD hsh hΓΓ' hnew hw.1 hsat hsatU)
  | mutLoanRightExists hτ hm _ hs ih =>
      rw [hτ] at hw
      exact .mutLoanRightExists hτ hm (ih hD hsh hΓΓ' hnew (hs.wf_bwd hD hw) hsat hsatU)
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | resBorrowRightExists hτ hm _ hs ih =>
      rw [hτ] at hw
      exact .resBorrowRightExists hτ hm (ih hD hsh hΓΓ' hnew (hs.wf_bwd hD hw) hsat hsatU)
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | @lower U _ _ _ _ _ _ ρ _ hm hle hU _ ih =>
      have hU' : ∀ u ∈ U, LftLe Γ' ρ u := fun u hu => hΓΓ'.lftLe (hU u hu)
      exact .lower hm (hΓΓ'.lftLe hle) hU'
        (ih hD (BC.ExtSubtypeMode.isShared_sharedExists _) hΓΓ' hnew hw (hsatU.atAny hU') hsatU)
  | adt hv hτ hd hlenα hlenτ hcompat hm hηs hηρ hfield hlen _ ih =>
      rw [hτ] at hw
      exact .adt hv hτ hd hlenα hlenτ hcompat hm hηs
        (fun ρ hmρ l hl => hΓΓ'.lftLe (hηρ ρ hmρ l hl)) hfield hlen
        (fun k hk hk' => ih k hk hk' hD hsh hΓΓ' hnew (by
          subst hfield
          exact BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hk')
          (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk))
          (hsatU.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk)))
  | adtView hv hτ hmρ hd hlenα hlenτ hcompat hm hfield hlen _ ih =>
      rw [hτ] at hw
      exact .adtView hv hτ hmρ hd hlenα hlenτ hcompat hm hfield hlen
        (fun k hk hk' => ih k hk hk' hD hsh hΓΓ' hnew (by
          subst hfield
          exact BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hk')
          (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk))
          (hsatU.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk)))
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      rw [hτ, BC.Value.WellFormed.cons_iff] at hw
      exact .cons hv hτ hlenτ hcompat hlen
        (fun k hk => ih k hk hD hsh hΓΓ' hnew (hw.2.2 _ (List.getElem_mem _))
          (hsat.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk))
          (hsatU.sub (fun _ => by subst hv; exact Value.sharedHiddenConstraints_adt_subset k hk)))



end BorrowCheck.LLBCA

end
