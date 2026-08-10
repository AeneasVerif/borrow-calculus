import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrows
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBackSharedWrite

namespace BorrowCheck.LLBCA

variable {Ξ : TyVarCtx}

structure Value.EndHardShrResult
    (Ξ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (source : Value) : Prop where
  wellFormed :
    (source.endHardShrBorrows Alpha).WellFormed Ξ Γ
  subtypeBack :
    BC.Subtype Ξ.toBC Γ
      (source.endHardShrBorrows Alpha).toBC source.toBC
  shared :
    Value.SharedTransform Ξ Γ source
      (source.endHardShrBorrows Alpha)

private theorem Values.endHardShrBorrows_eq_map
    (Alpha : Finset Lifetime) (vs : List Value) :
    Values.endHardShrBorrows Alpha vs =
      vs.map (Value.endHardShrBorrows Alpha) := by
  induction vs with
  | nil => rfl
  | cons head tail ih =>
      simp only [Values.endHardShrBorrows, List.map_cons, ih]

private theorem Values.WellFormed.of_get
    {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      Value.WellFormed Ξ Γ vs[i]) :
    Values.WellFormed Ξ Γ vs := by
  induction vs with
  | nil => trivial
  | cons head tail ih =>
      constructor
      · exact h 0 (by simp)
      · exact ih (fun i hi => by
          have hsucc := h (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc)

theorem Value.endHardShrBorrows_result
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hdead : ∀ α ∈ Alpha, BC.LftDead Γ (some α)) :
    ∀ {v : Value}, v.WellFormed Ξ Γ →
      Value.EndHardShrResult Ξ Γ Alpha v := by
  intro v hwf
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit lv =>
        exact ⟨trivial, .refl rfl,
          Value.SharedTransform.refl trivial⟩
    | var name inner =>
        -- BLOCKER: `Var` well-formedness only types the opaque inner value; it does not make
        -- the inner value well-formed. Let `α₀` be dead and `β` live, and let the inner value
        -- be `shrBorrow ℓ [] α₀ τ₀ (some β) τ` with concretization `shrBorrow (some β) τ`.
        -- Ending `α₀` produces `shrBorrow none τ`, which need not subtype the concretization.
        sorry
    | tuple vs =>
        have hresults : ∀ i (hi : i < vs.length),
            Value.EndHardShrResult Ξ Γ Alpha vs[i] := by
          intro i hi
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) (Values.WellFormed.get hwf i hi) rfl
        have htargetWf :
            Values.WellFormed Ξ Γ
              (vs.map (Value.endHardShrBorrows Alpha)) :=
          Values.WellFormed.of_get (fun i hi => by
            have hiSource : i < vs.length := by simpa using hi
            simpa only [List.getElem_map] using
              (hresults i hiSource).wellFormed)
        exact {
          wellFormed := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map,
              Value.WellFormed] using htargetWf
          subtypeBack := by
            simp only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map, Value.toBC]
            exact .tuple rfl rfl (by simp) (fun i hi => by
              have hiSource : i < vs.length := by
                simpa using hi
              simpa only [List.getElem_map] using
                (hresults i hiSource).subtypeBack)
          shared := by
            simpa only [Value.endHardShrBorrows,
              Values.endHardShrBorrows_eq_map] using
              Value.SharedTransform.tuples
                (vs := vs)
                (vs' := vs.map (Value.endHardShrBorrows Alpha))
                (by simp)
                (fun i hi => by
                  simpa only [List.getElem_map] using
                    (hresults i hi).shared)
                hwf htargetWf
        }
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
              (current.endHardShrBorrows Alpha)).WellFormed Ξ Γ :=
          ⟨hwf.1, hcompat, hcurrent.wellFormed⟩
        exact ⟨htargetWf, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.Subtype.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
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
                Forgettable Ξ Γ none false
                  (inner.endHardShrBorrows Alpha) :=
              transportForgettableBackward
                hinner.wellFormed (ToBC.total _)
                (hinner.subtypeBack.forgettable_left
                  hwf.2.2.2.1.toBC)
            have htargetWf :
                (Value.deadMutBorrow α τ_p τ_c
                  (some (inner.endHardShrBorrows Alpha))).WellFormed Ξ Γ :=
              ⟨hwf.1, hwf.2.1, hcompat,
                hforget, hinner.wellFormed⟩
            exact ⟨htargetWf,
              .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
              hinner.shared.deadMutBorrow α τ_p τ_c
                hwf htargetWf⟩
    | virtualMutLoan α₀ α inner τ_f τs =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) hwf.1 rfl
        obtain ⟨τ_v, hto_v, htyped⟩ := hwf.2.2.1
        rw [← hto_v.toBC_eq] at htyped
        have htyped' :
            HasType Ξ (Γ.kill (some α₀))
              (inner.endHardShrBorrows Alpha) τ_f :=
          ⟨_, ToBC.total _,
            BC.Subtype.trans
              (hinner.subtypeBack.mono
                (BC.Ctx.Le.kill_self Γ _))
              htyped⟩
        have hforget :
            Forgettable Ξ Γ (some α₀) true
              (inner.endHardShrBorrows Alpha) :=
          transportForgettableBackward
            hinner.wellFormed (ToBC.total _)
            (hinner.subtypeBack.forgettable_left
              hwf.2.2.2.2.toBC)
        have htargetWf :
            (Value.virtualMutLoan α₀ α
              (inner.endHardShrBorrows Alpha) τ_f τs).WellFormed Ξ Γ :=
          ⟨hinner.wellFormed, hwf.2.1, htyped',
            hwf.2.2.2.1, hforget⟩
        exact ⟨htargetWf,
          .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
          hinner.shared.virtualMutLoan α₀ α τ_f τs
            hwf htargetWf⟩
    | fakeMutLoan α inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf rfl
        exact ⟨hinner.wellFormed, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.Subtype.mutLoan rfl rfl (.refl rfl)
              hinner.subtypeBack,
          hinner.shared.fakeMutLoan α hwf hinner.wellFormed⟩
    | shrLoan ℓ α inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf rfl
        exact ⟨hinner.wellFormed, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.Subtype.shrLoan rfl rfl (.refl rfl)
              hinner.subtypeBack,
          hinner.shared.shrLoan ℓ α hwf hinner.wellFormed⟩
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hmem : α₀ ∈ Alpha
        · have hfixed := hdead α₀ hmem
          have hcurrent : BC.LftDead Γ α :=
            .leDead hfixed hwf.1
          have htargetWf :
              (Value.deadShrBorrow none τ none).WellFormed Ξ Γ :=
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
                Forgettable Ξ Γ none false
                  (inner.endHardShrBorrows Alpha) :=
              transportForgettableBackward
                hinner.wellFormed (ToBC.total _)
                (hinner.subtypeBack.forgettable_left
                  hwf.2.2.1.toBC)
            have htargetWf :
                (Value.deadShrBorrow α τ
                  (some (inner.endHardShrBorrows Alpha))).WellFormed Ξ Γ :=
              ⟨hwf.1, hcompat, hforget, hinner.wellFormed⟩
            exact ⟨htargetWf,
              .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
              hinner.shared.deadShrBorrow α τ hwf htargetWf⟩
    | box inner =>
        have hinner := ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hwf rfl
        exact ⟨hinner.wellFormed, by
          simpa only [Value.endHardShrBorrows, Value.toBC] using
            BC.Subtype.box rfl rfl hinner.subtypeBack,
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
                Forgettable Ξ Γ none false
                  (inner.endHardShrBorrows Alpha) :=
              transportForgettableBackward
                hinner.wellFormed (ToBC.total _)
                (hinner.subtypeBack.forgettable_left hwf.1.toBC)
            have htargetWf :
                (Value.bot
                  (some (inner.endHardShrBorrows Alpha)) τ).WellFormed Ξ Γ :=
              ⟨hforget, hcompat, hinner.wellFormed⟩
            exact ⟨htargetWf,
              .refl (by simp [Value.endHardShrBorrows, Value.toBC]),
              hinner.shared.bot τ hwf htargetWf⟩

end BorrowCheck.LLBCA
