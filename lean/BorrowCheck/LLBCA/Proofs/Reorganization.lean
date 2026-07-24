import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.Proofs.Sim.Invariant

namespace BorrowCheck.BC

theorem Value.killLifetimes_idem (Alpha : Finset Lifetime) (τ : Value) :
    (τ.killLifetimes Alpha).killLifetimes Alpha = τ.killLifetimes Alpha := by
  induction τ with
  | lit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      simp [Value.killLifetimes, ih₀, ih₁]
  | mutBorrow α τ_p τ_c ihp ihc =>
      by_cases hα : α ∈ Alpha
      · simp [Value.killLifetimes, hα]
      · simp [Value.killLifetimes, hα, ihp, ihc]
  | shrBorrow α τ ih =>
      by_cases hα : α ∈ Alpha
      · simp [Value.killLifetimes, hα]
      · simp [Value.killLifetimes, hα, ih]
  | mutLoan α τ ih =>
      by_cases hα : α ∈ Alpha
      · simp [Value.killLifetimes, hα, ih]
      · simp [Value.killLifetimes, hα, ih]
  | shrLoan α τ ih =>
      by_cases hα : α ∈ Alpha
      · simp [Value.killLifetimes, hα, ih]
      · simp [Value.killLifetimes, hα, ih]
  | box τ ih => simp [Value.killLifetimes, ih]
  | bot => rfl

theorem Value.killLifetimes_eq_self {Alpha : Finset Lifetime} {τ : Value}
    (h : τ.noLifetimeFor Alpha) : τ.killLifetimes Alpha = τ := by
  induction τ with
  | lit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      exact congrArg₂ Value.pair (ih₀ h.1) (ih₁ h.2)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.noLifetimeFor] at h
      simp [Value.killLifetimes, h.1, ihp h.2.1, ihc h.2.2]
  | shrBorrow α τ ih =>
      simp only [Value.noLifetimeFor] at h
      simp [Value.killLifetimes, h.1, ih h.2]
  | mutLoan α τ ih =>
      simp only [Value.noLifetimeFor] at h
      simp [Value.killLifetimes, h.1, ih h.2]
  | shrLoan α τ ih =>
      simp only [Value.noLifetimeFor] at h
      simp [Value.killLifetimes, h.1, ih h.2]
  | box τ ih =>
      simp only [Value.noLifetimeFor] at h
      simp [Value.killLifetimes, ih h]
  | bot => rfl

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

@[simp] theorem BC.LftCtx.lftLive_killSet {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Lifetime} :
    BC.LftLive (Γ.killSet Alpha) α ↔
      BC.LftLive Γ α ∧ α ∉ Alpha := by
  simp [BC.LftLive, BC.LftCtx.killSet]

theorem LftCtxWellFormed.not_live_of_dead {Γ : BC.LftCtx}
    (hwf : LftCtxWellFormed Γ) {α : Lifetime}
    (hdead : BC.LftDead Γ α) :
    ¬ BC.LftLive Γ α := by
  induction hdead with
  | mem hnot => exact hnot
  | @leDead β α hdead hle ih =>
      intro hα
      exact ih (hwf.2 α β hα hle)

theorem BC.IsEndableLftGroup.killSet_wellFormed
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : LftCtxWellFormed Γ) :
    LftCtxWellFormed (Γ.killSet Alpha) := by
  constructor
  · intro α hα
    exact ⟨hwf.1 hα.1, hα.2⟩
  · intro α β hα hle
    induction hle with
    | refl heq =>
        simpa [heq] using hα
    | @assum a b hmem =>
        have hleΓ : BC.LftLe Γ a b := by
          exact BC.LftLe.assum hmem
        have hbΓ : BC.LftLive Γ b :=
          hwf.2 a b hα.1 hleΓ
        have hbAlpha : b ∉ Alpha := by
          intro hb
          rcases hgroup.2.2 b hb a hleΓ with hdead | haAlpha
          · exact (hwf.not_live_of_dead hdead) hα.1
          · exact hα.2 haAlpha
        exact ⟨hbΓ, hbAlpha⟩
    | @trans a b c hab hbc ihab ihbc =>
        exact ihbc (ihab hα)
    | deadLe hnot =>
        exact (hnot hα).elim

theorem BC.LftCtx.dead_killSet {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Lifetime} (hα : α ∈ Alpha) :
    BC.LftDead (Γ.killSet Alpha) α := by
  exact BC.LftDead.mem (by simp [hα])

theorem BC.IsEndableLftGroup.mem_of_dead_killSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : LftCtxWellFormed Γ)
    {α : Lifetime} (hα : BC.LftLive Γ α)
    (hdead : BC.LftDead (Γ.killSet Alpha) α) :
    α ∈ Alpha := by
  by_contra hmem
  have hα' : BC.LftLive (Γ.killSet Alpha) α := by
    simp [hα, hmem]
  exact (BC.IsEndableLftGroup.killSet_wellFormed hgroup hwf).not_live_of_dead
    hdead hα'

theorem ToBC.killLifetimes {Alpha : Finset Lifetime} {v : Value}
    {τ : BC.Value} (hto : ToBC v τ) (hnl : v.noLifetimeFor Alpha) :
    ToBC (v.killLifetimes Alpha) (τ.killLifetimes Alpha) := by
  induction hto with
  | lit hv hτ =>
      subst_vars
      exact .lit rfl rfl
  | pair hv hτ _ _ ih₀ ih₁ =>
      subst_vars
      exact .pair rfl rfl (ih₀ hnl.1) (ih₁ hnl.2)
  | mutLoan hv hτ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnl
      simp [Value.killLifetimes, BC.Value.killLifetimes, hnl.2]
      exact .mutLoan rfl rfl
  | mutBorrow hv _ hτ ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnl
      simp [Value.killLifetimes, BC.Value.killLifetimes, hnl.1]
      exact .mutBorrow rfl (ih hnl.2) rfl
  | virtualMutLoan hv hτ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnl
      simp [Value.killLifetimes, BC.Value.killLifetimes, hnl.2.1]
      exact .virtualMutLoan rfl rfl
  | shrLoan hv _ hτ ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnl
      simp [Value.killLifetimes, BC.Value.killLifetimes, hnl.1]
      exact .shrLoan rfl (ih hnl.2) rfl
  | shrBorrow hv hτ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnl
      simp [Value.killLifetimes, BC.Value.killLifetimes, hnl]
      exact .shrBorrow rfl rfl
  | box hv _ hτ ih =>
      subst_vars
      exact .box rfl (ih hnl) rfl
  | @bot v τ v_inner τ_inner hv hτ =>
      subst_vars
      cases v_inner with
      | none => exact .bot rfl rfl
      | some v => exact .bot rfl rfl

theorem Value.killLifetimes_toBC {Alpha : Finset Lifetime} {v : Value}
    (hnl : v.noLifetimeFor Alpha) :
    (v.killLifetimes Alpha).toBC = v.toBC.killLifetimes Alpha := by
  exact (ToBC.killLifetimes (ToBC.total v) hnl).toBC_eq

theorem Value.killLifetimes_idem (Alpha : Finset Lifetime) :
    ∀ v : Value,
      (v.killLifetimes Alpha).killLifetimes Alpha =
        v.killLifetimes Alpha
  | .lit _ => rfl
  | .pair v₀ v₁ => by
      simp [Value.killLifetimes, killLifetimes_idem Alpha v₀,
        killLifetimes_idem Alpha v₁]
  | .mutLoan .. => by
      simp [Value.killLifetimes, BC.Value.killLifetimes_idem]
  | .mutBorrow _ _ _ v => by
      simp [Value.killLifetimes, killLifetimes_idem Alpha v,
        BC.Value.killLifetimes_idem]
  | .virtualMutLoan _ _ v _ _ => by
      simp [Value.killLifetimes, killLifetimes_idem Alpha v,
        BC.Value.killLifetimes_idem]
  | .shrLoan _ _ v => by
      simp [Value.killLifetimes, killLifetimes_idem Alpha v]
  | .shrBorrow .. => by
      simp [Value.killLifetimes, BC.Value.killLifetimes_idem]
  | .box v => by
      simp [Value.killLifetimes, killLifetimes_idem Alpha v]
  | .bot none _ => rfl
  | .bot (some v) _ => by
      simp [Value.killLifetimes, killLifetimes_idem Alpha v]
termination_by v => sizeOf v

theorem Env.killLifetimes_idem (Alpha : Finset Lifetime) (Ω : Env) :
    (Ω.killLifetimes Alpha).killLifetimes Alpha =
      Ω.killLifetimes Alpha := by
  cases Ω with
  | mk bindings =>
      simp only [Env.killLifetimes, Env.mk.injEq]
      induction bindings with
      | nil => rfl
      | cons p ps ih =>
          obtain ⟨b, v⟩ := p
          simp [Value.killLifetimes_idem, BC.Value.killLifetimes_idem, ih]

theorem Env.killLifetimes_toBC {Alpha : Finset Lifetime} {Ω : Env}
    (hnl : Ω.noLifetimeFor Alpha) :
    (Ω.killLifetimes Alpha).toBC = Ω.toBC.killLifetimes Alpha := by
  cases Ω with
  | mk bindings =>
      unfold Env.noLifetimeFor at hnl
      simp only [Env.killLifetimes, Env.toBC, BC.Env.killLifetimes]
      congr 1
      induction bindings with
      | nil => rfl
      | cons p ps ih =>
          obtain ⟨b, v⟩ := p
          have hv : v.noLifetimeFor Alpha :=
            hnl (b, v) (by simp)
          have hps : ∀ p ∈ ps, p.2.noLifetimeFor Alpha := by
            intro p hp
            exact hnl p (by simp [hp])
          cases b with
          | mk binder ty =>
              cases binder with
              | anon =>
                  simpa [bindingsToBC] using ih hps
              | named x =>
                  simp only [List.map_cons, bindingsToBC,
                    List.filterMap_cons]
                  rw [Value.killLifetimes_toBC hv]
                  exact congrArg
                    (fun tail => (x, v.toBC.killLifetimes Alpha) :: tail)
                    (ih hps)

end BorrowCheck.LLBCA
