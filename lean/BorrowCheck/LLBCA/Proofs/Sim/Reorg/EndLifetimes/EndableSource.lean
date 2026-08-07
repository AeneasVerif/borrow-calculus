import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.RecAllEndable
import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward

namespace BorrowCheck.LLBCA

private def Value.EndableSource
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (v : Value) : Prop :=
  (∃ τ, ToBC v τ ∧ τ.recAllEndable Γ Alpha) ∨
  ∃ track inside,
    Forgettable (Γ.killSet Alpha) track inside v

theorem BC.Forgettable.mutLoan_inner
    {Γ : BC.LftCtx} {track : Option Lifetime}
    {inside : Bool} {α : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable Γ track inside (.mutLoan α τ)) :
    BC.Forgettable Γ track inside τ := by
  cases h with
  | mutLoan htarget hinner hallow =>
      injection htarget
      subst_vars
      exact hinner
  | box htarget hinner =>
      simp at htarget
  | pair htarget h₀ h₁ =>
      simp at htarget
  | lit htarget =>
      simp at htarget
  | mutBorrow htarget hsub hinner =>
      simp at htarget
  | shrBorrow htarget =>
      simp at htarget
  | shrLoan htarget hinner hallow =>
      simp at htarget
  | bot htarget =>
      simp at htarget

theorem Value.AllEndable.of_source
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v : Value}
    (hwf : v.WellFormed (Γ.killSet Alpha))
    (hvalid : v.AllValidLifetimes Γ)
    (hsource : v.EndableSource Γ Alpha)
    (hidden : Bool) :
    v.AllEndable Γ Alpha hidden := by
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v hidden with
  | h n ih =>
    cases v with
    | lit =>
        trivial
    | pair v₀ v₁ =>
        have hsources :
            v₀.EndableSource Γ Alpha ∧
            v₁.EndableSource Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | pair hv hτ hto₀ hto₁ =>
                injection hv
                subst τ
                subst_vars
                exact ⟨Or.inl ⟨_, hto₀, hrec.1⟩,
                  Or.inl ⟨_, hto₁, hrec.2⟩⟩
            | lit hv hτ => simp at hv
            | mutLoan hv hτ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | pair hv h₀ h₁ =>
                injection hv
                subst_vars
                exact ⟨Or.inr ⟨track, inside, h₀⟩,
                  Or.inr ⟨track, inside, h₁⟩⟩
            | lit hv => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        exact ⟨ih (sizeOf v₀) (by
              simp at hsize ⊢
              omega)
            hwf.1 hvalid.1 hsources.1 hidden rfl,
          ih (sizeOf v₁) (by
              simp at hsize ⊢
              omega)
            hwf.2 hvalid.2 hsources.2 hidden rfl⟩
    | mutLoan ℓ α₀ α τ_f τs =>
        have hlatest :
            (latestFuture τ_f τs).recAllEndable Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | mutLoan hv hτ =>
                injection hv
                subst τ
                subst_vars
                exact hrec
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | mutLoan hv hloan =>
                injection hv
                subst_vars
                exact BC.Value.recAllEndable_of_forgettable
                  (BC.Value.AllLive.latestFuture
                    hvalid.2.2.1 hvalid.2.2.2)
                  (BC.Forgettable.mutLoan_inner hloan)
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        have hfutures :=
          subtypeSequence.recAllEndable_all
            hΓ hgroup hwf.2 hvalid.2.2.1
            hvalid.2.2.2 hlatest
        intro _ τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact hfutures.1
        · exact hfutures.2 τ hτ
    | mutBorrow ℓ α₀ α τ_p v_c =>
        have hdata :
            ((α = none ∨ BC.LftMem α Alpha) →
              Forgettable (Γ.killSet Alpha) none false
                (.mutBorrow ℓ α₀ α τ_p v_c)) ∧
            v_c.EndableSource Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | mutBorrow hv htoInner hτ =>
                injection hv
                subst τ
                subst_vars
                exact ⟨fun hpending =>
                    transportForgettableBackward hwf
                      (.mutBorrow rfl htoInner rfl)
                      (hrec.1 hpending),
                  Or.inl ⟨_, htoInner, hrec.2⟩⟩
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutLoan hv hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | mutBorrow hv hto hsub hinner =>
                injection hv
                subst_vars
                exact ⟨fun hpending =>
                    .mutBorrow rfl hto hsub hinner,
                  Or.inr ⟨_, _, hinner⟩⟩
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        exact ⟨hdata.1,
          ih (sizeOf v_c) (by
              simp at hsize ⊢
              omega)
            hwf.2.2 hvalid.2.2.2 hdata.2 hidden rfl⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            trivial
        | some v =>
            exact ih (sizeOf v) (by
                simp at hsize ⊢
                omega)
              hwf.2.2.2.2 hvalid.2.2.2
              (Or.inr ⟨none, false, hwf.2.2.2.1⟩)
              true rfl
    | virtualMutLoan α₀ α v τ_f τs =>
        have hlatest :
            (latestFuture τ_f τs).recAllEndable Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | virtualMutLoan hv hτ =>
                injection hv
                subst τ
                subst_vars
                exact hrec
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutLoan hv hτ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | virtualMutLoan hv hloan hinner =>
                injection hv
                subst_vars
                exact BC.Value.recAllEndable_of_forgettable
                  (BC.Value.AllLive.latestFuture
                    hvalid.2.2.2.1 hvalid.2.2.2.2)
                  (BC.Forgettable.mutLoan_inner hloan)
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        have hfutures :=
          subtypeSequence.recAllEndable_all
            hΓ hgroup hwf.2.2.2.1
            hvalid.2.2.2.1 hvalid.2.2.2.2 hlatest
        exact ⟨ih (sizeOf v) (by
              simp at hsize ⊢
              omega)
            hwf.1 hvalid.2.2.1
            (Or.inr ⟨some α₀, true, hwf.2.2.2.2⟩)
            true rfl,
          by
            intro _ τ hτ
            rcases List.mem_cons.mp hτ with rfl | hτ
            · exact hfutures.1
            · exact hfutures.2 τ hτ⟩
    | fakeMutLoan α v =>
        have hinnerSource : v.EndableSource Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | fakeMutLoan hv htoInner hτ =>
                injection hv
                subst τ
                subst_vars
                exact Or.inl ⟨_, htoInner, hrec⟩
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutLoan hv hτ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | fakeMutLoan hv hallow hinner =>
                injection hv
                subst_vars
                exact Or.inr ⟨track, inside, hinner⟩
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        exact ih (sizeOf v) (by
            simp at hsize ⊢
            omega)
          (v := v) hwf hvalid.2 hinnerSource hidden rfl
    | shrLoan ℓ α v =>
        have hinnerSource : v.EndableSource Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | shrLoan hv htoInner hτ =>
                injection hv
                subst τ
                subst_vars
                exact Or.inl ⟨_, htoInner, hrec⟩
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutLoan hv hτ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | box hv hto hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | shrLoan hv hallow hinner =>
                injection hv
                subst_vars
                exact Or.inr ⟨track, inside, hinner⟩
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | box hv hinner => simp at hv
            | bot hv => simp at hv
        exact ih (sizeOf v) (by
            simp at hsize ⊢
            omega)
          (v := v) hwf hvalid.2 hinnerSource hidden rfl
    | shrBorrow =>
        trivial
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            trivial
        | some v =>
            exact ih (sizeOf v) (by
                simp at hsize ⊢
                omega)
              hwf.2.2.2 hvalid.2.2
              (Or.inr ⟨none, false, hwf.2.2.1⟩)
              true rfl
    | box v =>
        have hinnerSource : v.EndableSource Γ Alpha := by
          rcases hsource with
            ⟨τ, hto, hrec⟩ |
            ⟨track, inside, hforget⟩
          · cases hto with
            | box hv htoInner hτ =>
                injection hv
                subst τ
                subst_vars
                exact Or.inl ⟨_, htoInner, hrec⟩
            | lit hv hτ => simp at hv
            | pair hv hτ h₀ h₁ => simp at hv
            | mutLoan hv hτ => simp at hv
            | mutBorrow hv hto hτ => simp at hv
            | deadMutBorrow hv hτ => simp at hv
            | virtualMutLoan hv hτ => simp at hv
            | fakeMutLoan hv hto hτ => simp at hv
            | shrLoan hv hto hτ => simp at hv
            | shrBorrow hv hτ => simp at hv
            | deadShrBorrow hv hτ => simp at hv
            | bot hv hτ => simp at hv
          · cases hforget with
            | box hv hinner =>
                injection hv
                subst_vars
                exact Or.inr ⟨track, inside, hinner⟩
            | lit hv => simp at hv
            | pair hv h₀ h₁ => simp at hv
            | mutBorrow hv hto hsub hinner => simp at hv
            | deadMutBorrow hv hinner => simp at hv
            | mutLoan hv hinner => simp at hv
            | virtualMutLoan hv hloan hinner => simp at hv
            | fakeMutLoan hv hallow hinner => simp at hv
            | shrLoan hv hallow hinner => simp at hv
            | shrBorrow hv => simp at hv
            | deadShrBorrow hv => simp at hv
            | bot hv => simp at hv
        exact ih (sizeOf v) (by
            simp at hsize ⊢
            omega)
          (v := v) hwf hvalid hinnerSource hidden rfl
    | bot inner τ =>
        cases inner with
        | none =>
            trivial
        | some v =>
            exact ih (sizeOf v) (by
                simp at hsize ⊢
                omega)
              hwf.2.2 hvalid
              (Or.inr ⟨none, false, hwf.1⟩)
              true rfl

end BorrowCheck.LLBCA
