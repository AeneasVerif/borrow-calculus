import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrows
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBackSharedWrite
import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

namespace BorrowCheck.LLBCA

structure Value.EndHardShrResult
    (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (source : Value) : Prop where
  wellFormed :
    (source.endHardShrBorrows Alpha).WellFormed Γ
  subtypeBack :
    BC.Subtype Γ
      (source.endHardShrBorrows Alpha).toBC source.toBC
  shared :
    Value.SharedTransform Γ source
      (source.endHardShrBorrows Alpha)

theorem Value.endHardShrBorrows_result
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ (some α)) :
    ∀ {v : Value}, v.WellFormed Γ →
      Value.EndHardShrResult Γ Alpha v := by
  intro v hwf
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit lv =>
        exact ⟨trivial, .refl rfl,
          Value.SharedTransform.refl trivial⟩
    | pair left right =>
        have hleft := ih (sizeOf left) (by
          simp at hsize ⊢
          omega) hwf.1 rfl
        have hright := ih (sizeOf right) (by
          simp at hsize ⊢
          omega) hwf.2 rfl
        exact ⟨⟨hleft.wellFormed, hright.wellFormed⟩,
          .pair rfl rfl hleft.subtypeBack hright.subtypeBack,
          (hleft.shared.pairLeft hwf
            ⟨hleft.wellFormed, hwf.2⟩).trans
            (hright.shared.pairRight
              ⟨hleft.wellFormed, hwf.2⟩
              ⟨hleft.wellFormed, hright.wellFormed⟩)⟩
    | mutLoan ℓ α₀ α τ_f τs =>
        exact ⟨hwf, .refl rfl,
          Value.SharedTransform.refl hwf⟩
    | mutBorrow ℓ α₀ α τ_p current =>
        have hcurrent := ih (sizeOf current) (by
          simp at hsize ⊢
          omega) hwf.2.2 rfl
        have hcompat :=
          hcurrent.shared.compatType hwf.2.1
        have htargetWf :
            (Value.mutBorrow ℓ α₀ α τ_p
              (current.endHardShrBorrows Alpha)).WellFormed Γ :=
          ⟨hwf.1, hcompat, hcurrent.wellFormed⟩
        exact ⟨htargetWf,
          .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            hcurrent.subtypeBack,
          hcurrent.shared.mutBorrow ℓ α₀ α τ_p
            hwf htargetWf⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            exact ⟨hwf, .refl rfl,
              Value.SharedTransform.refl hwf⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.2.2 rfl
            have hcompat :=
              hinner.shared.compatType hwf.2.2.1
            have hforget :
                Forgettable Γ none false
                  (inner.endHardShrBorrows Alpha) :=
              transportForgettableBackward
                hinner.wellFormed (ToBC.total _)
                (hinner.subtypeBack.forgettable_left
                  hwf.2.2.2.1.toBC)
            have htargetWf :
                (Value.deadMutBorrow α τ_p τ_c
                  (some (inner.endHardShrBorrows Alpha))).WellFormed Γ :=
              ⟨hwf.1, hwf.2.1, hcompat,
                hforget, hinner.wellFormed⟩
            exact ⟨htargetWf, .refl rfl,
              hinner.shared.deadMutBorrow α τ_p τ_c
                hwf htargetWf⟩
    | virtualMutLoan α₀ α inner τ_f τs =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) hwf.1 rfl
        obtain ⟨τ_v, hto_v, htyped⟩ := hwf.2.2.1
        rw [← hto_v.toBC_eq] at htyped
        have htyped' :
            HasType (Γ.kill (some α₀))
              (inner.endHardShrBorrows Alpha) τ_f :=
          ⟨_, ToBC.total _,
            BC.Subtype.trans
              (hinner.subtypeBack.mono
                (BC.Ctx.Le.kill_self Γ _))
              htyped⟩
        have hforget :
            Forgettable Γ (some α₀) true
              (inner.endHardShrBorrows Alpha) :=
          transportForgettableBackward
            hinner.wellFormed (ToBC.total _)
            (hinner.subtypeBack.forgettable_left
              hwf.2.2.2.2.toBC)
        have htargetWf :
            (Value.virtualMutLoan α₀ α
              (inner.endHardShrBorrows Alpha) τ_f τs).WellFormed Γ :=
          ⟨hinner.wellFormed, hwf.2.1, htyped',
            hwf.2.2.2.1, hforget⟩
        exact ⟨htargetWf, .refl rfl,
          hinner.shared.virtualMutLoan α₀ α τ_f τs
            hwf htargetWf⟩
    | fakeMutLoan α inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf rfl
        exact ⟨hinner.wellFormed,
          .mutLoan rfl rfl (.refl rfl) hinner.subtypeBack,
          hinner.shared.fakeMutLoan α hwf hinner.wellFormed⟩
    | shrLoan ℓ α inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf rfl
        exact ⟨hinner.wellFormed,
          .shrLoan rfl rfl (.refl rfl) hinner.subtypeBack,
          hinner.shared.shrLoan ℓ α hwf hinner.wellFormed⟩
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hmem : α₀ ∈ Alpha
        · have hfixed := hdead α₀ hmem
          have hcurrent : BC.LftDead Γ α :=
            .leDead hfixed hwf.1
          have htargetWf :
              (Value.deadShrBorrow none τ none).WellFormed Γ :=
            .empty
          exact ⟨by
              simpa [Value.endHardShrBorrows, hmem] using htargetWf,
            by
              simp only [Value.endHardShrBorrows, hmem, ↓reduceIte,
                Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hcurrent) (.refl rfl),
            by
              simpa [Value.endHardShrBorrows, hmem] using
                Value.SharedTransform.killShrBorrow
                  hΓ hfixed hwf htargetWf⟩
        · exact ⟨by
              simpa [Value.endHardShrBorrows, hmem] using hwf,
            by
              simp only [Value.endHardShrBorrows, hmem, ↓reduceIte]
              exact .refl rfl,
            by simpa [Value.endHardShrBorrows, hmem] using
              Value.SharedTransform.refl hwf⟩
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            exact ⟨hwf, .refl rfl,
              Value.SharedTransform.refl hwf⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2.2 rfl
            have hcompat :=
              hinner.shared.compatType hwf.2.1
            have hforget :
                Forgettable Γ none false
                  (inner.endHardShrBorrows Alpha) :=
              transportForgettableBackward
                hinner.wellFormed (ToBC.total _)
                (hinner.subtypeBack.forgettable_left
                  hwf.2.2.1.toBC)
            have htargetWf :
                (Value.deadShrBorrow α τ
                  (some (inner.endHardShrBorrows Alpha))).WellFormed Γ :=
              ⟨hwf.1, hcompat, hforget, hinner.wellFormed⟩
            exact ⟨htargetWf, .refl rfl,
              hinner.shared.deadShrBorrow α τ hwf htargetWf⟩
    | box inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf rfl
        exact ⟨hinner.wellFormed,
          .box rfl rfl hinner.subtypeBack,
          hinner.shared.box hwf hinner.wellFormed⟩
    | bot inner τ =>
        cases inner with
        | none =>
            exact ⟨hwf, .refl rfl,
              Value.SharedTransform.refl hwf⟩
        | some inner =>
            have hinner := ih (sizeOf inner) (by
              simp at hsize ⊢
              omega) hwf.2.2 rfl
            have hcompat :=
              hinner.shared.compatType hwf.2.1
            have hforget :
                Forgettable Γ none false
                  (inner.endHardShrBorrows Alpha) :=
              transportForgettableBackward
                hinner.wellFormed (ToBC.total _)
                (hinner.subtypeBack.forgettable_left hwf.1.toBC)
            have htargetWf :
                (Value.bot
                  (some (inner.endHardShrBorrows Alpha)) τ).WellFormed Γ :=
              ⟨hforget, hcompat, hinner.wellFormed⟩
            exact ⟨htargetWf, .refl rfl,
              hinner.shared.bot τ hwf htargetWf⟩

end BorrowCheck.LLBCA
