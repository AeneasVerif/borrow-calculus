import BorrowCheck.BC.Reorganization
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.BC

theorem Value.EndLifetimes.refl_of_noLifetime
    {Alpha : Finset Lifetime} :
    ∀ {τ : Value}, τ.noLifetimeFor Alpha →
      τ.EndLifetimes Alpha τ := by
  intro τ hnone
  induction τ with
  | lit l =>
      rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      exact ⟨τ₀, τ₁, rfl, ih₀ hnone.1, ih₁ hnone.2⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.EndLifetimes, hnone.1, ↓reduceIte]
      exact ⟨τ_p, τ_c, rfl, ihp hnone.2.1, ihc hnone.2.2⟩
  | shrBorrow α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.EndLifetimes, hnone.1, ↓reduceIte]
      exact ⟨τ, rfl, ih hnone.2⟩
  | mutLoan α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.EndLifetimes, hnone.1, ↓reduceIte]
      exact ⟨τ, rfl, ih hnone.2⟩
  | shrLoan α τ ih =>
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.EndLifetimes, hnone.1, ↓reduceIte]
      exact ⟨τ, rfl, ih hnone.2⟩
  | box τ ih =>
      exact ⟨τ, rfl, ih hnone⟩
  | bot τ =>
      rfl

theorem Value.EndLifetimes.noLifetimeFor_right
    {Alpha : Finset Lifetime} :
    ∀ {τ τ' : Value}, τ.EndLifetimes Alpha τ' →
      τ'.noLifetimeFor Alpha := by
  intro τ τ' hend
  induction τ generalizing τ' with
  | lit l =>
      simp only [Value.EndLifetimes] at hend
      subst τ'
      trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩ := hend
      exact ⟨ih₀ h₀, ih₁ h₁⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.EndLifetimes] at hend
      by_cases hα : LftMem α Alpha
      · simp only [hα, ↓reduceIte] at hend
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
        exact ⟨by simp [LftMem], ihp hp, ihc hc⟩
      · simp only [hα, ↓reduceIte] at hend
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := hend
        exact ⟨hα, ihp hp, ihc hc⟩
  | shrBorrow α τ ih =>
      simp only [Value.EndLifetimes] at hend
      by_cases hα : LftMem α Alpha
      · simp only [hα, ↓reduceIte] at hend
        obtain ⟨τ', rfl, hτ⟩ := hend
        exact ⟨by simp [LftMem], ih hτ⟩
      · simp only [hα, ↓reduceIte] at hend
        obtain ⟨τ', rfl, hτ⟩ := hend
        exact ⟨hα, ih hτ⟩
  | mutLoan α τ ih =>
      simp only [Value.EndLifetimes] at hend
      by_cases hα : LftMem α Alpha
      · simp only [hα, ↓reduceIte] at hend
        obtain ⟨τ', rfl, hτ⟩ := hend
        exact ⟨by simp [LftMem], ih hτ⟩
      · simp only [hα, ↓reduceIte] at hend
        obtain ⟨τ', rfl, hτ⟩ := hend
        exact ⟨hα, ih hτ⟩
  | shrLoan α τ ih =>
      simp only [Value.EndLifetimes] at hend
      by_cases hα : LftMem α Alpha
      · simp only [hα, ↓reduceIte] at hend
        obtain ⟨τ', rfl, hτ⟩ := hend
        exact ⟨by simp [LftMem], ih hτ⟩
      · simp only [hα, ↓reduceIte] at hend
        obtain ⟨τ', rfl, hτ⟩ := hend
        exact ⟨hα, ih hτ⟩
  | box τ ih =>
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ', rfl, hτ⟩ := hend
      change τ'.noLifetimeFor Alpha
      exact ih hτ
  | bot τ =>
      simp only [Value.EndLifetimes] at hend
      subst τ'
      trivial

def endLifetime (Alpha : Finset Lifetime) (α : Option Lifetime) :
    Option Lifetime :=
  if LftMem α Alpha then none else α

theorem LftLe.endLifetimes {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {α β : Option Lifetime} (h : LftLe Γ α β) :
    LftLe (Γ.killSet Alpha)
      (endLifetime Alpha α) (endLifetime Alpha β) := by
  cases α with
  | none =>
      exact LftLe.deadLe LftDead.empty
  | some α =>
      cases β with
      | none =>
          by_cases hα : α ∈ Alpha
          · simpa [endLifetime, LftMem, hα] using
              (LftLe.refl rfl :
                LftLe (Γ.killSet Alpha) none none)
          · simpa [endLifetime, LftMem, hα] using
              (Ctx.Le.killSet_self Γ Alpha).lftLe h
      | some β =>
          by_cases hα : α ∈ Alpha
          · by_cases hβ : β ∈ Alpha
            · simpa [endLifetime, LftMem, hα, hβ] using
                (LftLe.refl rfl :
                  LftLe (Γ.killSet Alpha) none none)
            · simpa [endLifetime, LftMem, hα, hβ] using
                (LftLe.deadLe LftDead.empty :
                  LftLe (Γ.killSet Alpha) none (some β))
          · by_cases hβ : β ∈ Alpha
            · have hdead : LftDead Γ (some α) :=
                (hgroup.2.2 β hβ α h).resolve_right hα
              simpa [endLifetime, LftMem, hα, hβ] using
                (LftLe.deadLe
                  ((Ctx.Le.killSet_self Γ Alpha).lftDead hdead) :
                  LftLe (Γ.killSet Alpha) (some α) none)
            · simpa [endLifetime, LftMem, hα, hβ] using
                (Ctx.Le.killSet_self Γ Alpha).lftLe h

theorem LftDead.endLifetimes {Γ : LftCtx}
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    (h : LftDead Γ α) :
    LftDead (Γ.killSet Alpha) (endLifetime Alpha α) := by
  cases α with
  | none => exact LftDead.empty
  | some α =>
      by_cases hα : α ∈ Alpha
      · simpa [endLifetime, LftMem, hα] using
          (LftDead.empty : LftDead (Γ.killSet Alpha) none)
      · simpa [endLifetime, LftMem, hα] using
          (Ctx.Le.killSet_self Γ Alpha).lftDead h

structure EndCtx (Γ Δ : LftCtx) (Alpha : Finset Lifetime) : Prop where
  lftLe : ∀ {α β}, LftLe Γ α β →
    LftLe Δ (endLifetime Alpha α) (endLifetime Alpha β)
  lftDead : ∀ {α}, LftDead Γ α →
    LftDead Δ (endLifetime Alpha α)

theorem EndCtx.of_group {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha) :
    EndCtx Γ (Γ.killSet Alpha) Alpha :=
  ⟨LftLe.endLifetimes hgroup, LftDead.endLifetimes⟩

private def ActiveLft (Γ : LftCtx) : Option Lifetime → Prop
  | none => False
  | some α => LftLive Γ α

private theorem LftCtx.WellFormed.active_of_lftLe
    {Γ : LftCtx} (hwf : Γ.WellFormed) :
    (∀ {α β}, LftLe Γ α β → ActiveLft Γ α → ActiveLft Γ β) ∧
    (∀ {α}, LftDead Γ α → ¬ ActiveLft Γ α) := by
  constructor
  · intro α β h
    exact LftLe.rec
      (motive_1 := fun α β _ => ActiveLft Γ α → ActiveLft Γ β)
      (motive_2 := fun α _ => ¬ ActiveLft Γ α)
      (fun heq hactive => by simpa [heq] using hactive)
      (fun hc _ => (hwf _ hc).2)
      (fun _ _ ih₀ ih₁ hactive => ih₁ (ih₀ hactive))
      (fun _ ihdead hactive => False.elim (ihdead hactive))
      (fun hnotLive hlive => hnotLive hlive)
      (by simp [ActiveLft])
      (fun _ _ ihdead ihle hactive => ihdead (ihle hactive))
      h
  · intro α h
    exact LftDead.rec
      (motive_1 := fun α β _ => ActiveLft Γ α → ActiveLft Γ β)
      (motive_2 := fun α _ => ¬ ActiveLft Γ α)
      (fun heq hactive => by simpa [heq] using hactive)
      (fun hc _ => (hwf _ hc).2)
      (fun _ _ ih₀ ih₁ hactive => ih₁ (ih₀ hactive))
      (fun _ ihdead hactive => False.elim (ihdead hactive))
      (fun hnotLive hlive => hnotLive hlive)
      (by simp [ActiveLft])
      (fun _ _ ihdead ihle hactive => ihdead (ihle hactive))
      h

theorem LftCtx.WellFormed.not_lftDead_of_live
    {Γ : LftCtx} (hwf : Γ.WellFormed) {α : Lifetime}
    (hlive : LftLive Γ α) :
    ¬ LftDead Γ (some α) := by
  intro hdead
  exact hwf.active_of_lftLe.2 hdead
    (by simpa [ActiveLft] using hlive)

theorem EndCtx.of_group_endLifetimes
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hwf : Γ.WellFormed)
    (hgroup : IsEndableLftGroup Γ Alpha) :
    EndCtx (Γ.killSet Alpha) (Γ.endLifetimes Alpha) Alpha := by
  let Δ := Γ.endLifetimes Alpha
  have hmapLe : ∀ {α β}, LftLe (Γ.killSet Alpha) α β →
      LftLe Δ (endLifetime Alpha α) (endLifetime Alpha β) := by
    intro α β h
    exact LftLe.rec
      (motive_1 := fun α β _ =>
        LftLe Δ (endLifetime Alpha α) (endLifetime Alpha β))
      (motive_2 := fun α _ =>
        LftDead Δ (endLifetime Alpha α))
      (fun heq => LftLe.refl (congrArg (endLifetime Alpha) heq))
      (fun {α β} hc => by
        have hcΓ : (⟨α, β⟩ : LftConstraint) ∈ Γ.constraints := by
          simpa [LftCtx.killSet] using hc
        by_cases hα : α ∈ Alpha
        · simp only [endLifetime, LftMem, hα, ↓reduceIte]
          exact LftLe.deadLe LftDead.empty
        · by_cases hβ : β ∈ Alpha
          · have hdeadOrMem :=
              hgroup.2.2 β hβ α (LftLe.assum hcΓ)
            have hdead : LftDead Γ (some α) :=
              hdeadOrMem.resolve_right hα
            exact False.elim
              (hwf.not_lftDead_of_live (hwf ⟨α, β⟩ hcΓ).1 hdead)
          · simp only [endLifetime, LftMem, hα, hβ, ↓reduceIte]
            apply LftLe.assum
            simp only [Δ, LftCtx.endLifetimes, Set.mem_sdiff,
              LftConstraint.mentions]
            exact ⟨hcΓ, by simp [hα, hβ]⟩)
      (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
      (fun _ ihdead => LftLe.deadLe ihdead)
      (fun {α} hnotLive => by
        by_cases hα : α ∈ Alpha
        · simpa [endLifetime, LftMem, hα] using
            (LftDead.empty : LftDead Δ none)
        · simp only [endLifetime, LftMem, hα, ↓reduceIte]
          apply LftDead.mem
          intro hlive
          exact hnotLive hlive)
      LftDead.empty
      (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
      h
  have hmapDead : ∀ {α}, LftDead (Γ.killSet Alpha) α →
      LftDead Δ (endLifetime Alpha α) := by
    intro α h
    exact LftDead.rec
      (motive_1 := fun α β _ =>
        LftLe Δ (endLifetime Alpha α) (endLifetime Alpha β))
      (motive_2 := fun α _ =>
        LftDead Δ (endLifetime Alpha α))
      (fun heq => LftLe.refl (congrArg (endLifetime Alpha) heq))
      (fun {α β} hc => by
        have hcΓ : (⟨α, β⟩ : LftConstraint) ∈ Γ.constraints := by
          simpa [LftCtx.killSet] using hc
        by_cases hα : α ∈ Alpha
        · simp only [endLifetime, LftMem, hα, ↓reduceIte]
          exact LftLe.deadLe LftDead.empty
        · by_cases hβ : β ∈ Alpha
          · have hdeadOrMem :=
              hgroup.2.2 β hβ α (LftLe.assum hcΓ)
            have hdead : LftDead Γ (some α) :=
              hdeadOrMem.resolve_right hα
            exact False.elim
              (hwf.not_lftDead_of_live (hwf ⟨α, β⟩ hcΓ).1 hdead)
          · simp only [endLifetime, LftMem, hα, hβ, ↓reduceIte]
            apply LftLe.assum
            simp only [Δ, LftCtx.endLifetimes, Set.mem_sdiff,
              LftConstraint.mentions]
            exact ⟨hcΓ, by simp [hα, hβ]⟩)
      (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
      (fun _ ihdead => LftLe.deadLe ihdead)
      (fun {α} hnotLive => by
        by_cases hα : α ∈ Alpha
        · simpa [endLifetime, LftMem, hα] using
            (LftDead.empty : LftDead Δ none)
        · simp only [endLifetime, LftMem, hα, ↓reduceIte]
          apply LftDead.mem
          intro hlive
          exact hnotLive hlive)
      LftDead.empty
      (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
      h
  exact ⟨hmapLe, hmapDead⟩

theorem EndCtx.kill {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Δ Alpha) (γ : Option Lifetime) :
    EndCtx (Γ.kill γ) (Δ.kill (endLifetime Alpha γ)) Alpha := by
  have hmem : ∀ {x : Lifetime},
      ¬ LftLive (Γ.kill γ) x →
      LftDead (Δ.kill (endLifetime Alpha γ))
        (endLifetime Alpha (some x)) := by
    intro x hx
    cases γ with
    | none =>
        exact (hctx.lftDead (LftDead.mem hx)).kill_mono _
    | some γ =>
        by_cases heq : x = γ
        · subst x
          by_cases hγ : γ ∈ Alpha
          · simpa [endLifetime, LftMem, hγ] using
              (LftDead.empty :
                LftDead (Δ.kill (endLifetime Alpha (some γ))) none)
          · simp only [endLifetime, LftMem, hγ, ↓reduceIte]
            exact LftDead.mem (by
              intro hlive
              exact hlive.2 rfl)
        · have hxΓ : ¬ LftLive Γ x :=
            fun hlive => hx ⟨hlive, heq⟩
          exact (hctx.lftDead (LftDead.mem hxΓ)).kill_mono _
  constructor
  · intro α β h
    exact LftLe.rec
      (motive_1 := fun α β _ =>
        LftLe (Δ.kill (endLifetime Alpha γ))
          (endLifetime Alpha α) (endLifetime Alpha β))
      (motive_2 := fun α _ =>
        LftDead (Δ.kill (endLifetime Alpha γ))
          (endLifetime Alpha α))
      (fun heq => LftLe.refl (congrArg (endLifetime Alpha) heq))
      (fun hc =>
        (hctx.lftLe (LftLe.assum (by
          simpa only [LftCtx.kill_constraints] using hc))).kill_mono _)
      (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
      (fun _ ih => LftLe.deadLe ih)
      (fun hx => hmem hx)
      LftDead.empty
      (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
      h
  · intro α h
    exact LftDead.rec
      (motive_1 := fun α β _ =>
        LftLe (Δ.kill (endLifetime Alpha γ))
          (endLifetime Alpha α) (endLifetime Alpha β))
      (motive_2 := fun α _ =>
        LftDead (Δ.kill (endLifetime Alpha γ))
          (endLifetime Alpha α))
      (fun heq => LftLe.refl (congrArg (endLifetime Alpha) heq))
      (fun hc =>
        (hctx.lftLe (LftLe.assum (by
          simpa only [LftCtx.kill_constraints] using hc))).kill_mono _)
      (fun _ _ ih₀ ih₁ => LftLe.trans ih₀ ih₁)
      (fun _ ih => LftLe.deadLe ih)
      (fun hx => hmem hx)
      LftDead.empty
      (fun _ _ ihdead ihle => LftDead.leDead ihdead ihle)
      h

theorem Value.EndLifetimes.shape {Alpha : Finset Lifetime}
    {τ τ' : Value} (h : τ.EndLifetimes Alpha τ') :
    τ'.shape = τ.shape := by
  induction τ generalizing τ' with
  | lit =>
      unfold Value.EndLifetimes at h
      subst τ'
      rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      unfold Value.EndLifetimes at h
      obtain ⟨τ'₀, τ'₁, rfl, h₀, h₁⟩ := h
      simp only [Value.shape, ih₀ h₀, ih₁ h₁]
  | mutBorrow α τ_p τ_c ihp ihc =>
      unfold Value.EndLifetimes at h
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := h
        simp only [Value.shape, ihp hp, ihc hc]
      · simp only [hm] at h
        obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := h
        simp only [Value.shape, ihp hp, ihc hc]
  | shrBorrow α τ ih =>
      unfold Value.EndLifetimes at h
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simp only [Value.shape, ih hinner]
      · simp only [hm] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simp only [Value.shape, ih hinner]
  | mutLoan α τ ih =>
      unfold Value.EndLifetimes at h
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simpa only [Value.shape] using ih hinner
      · simp only [hm] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simpa only [Value.shape] using ih hinner
  | shrLoan α τ ih =>
      unfold Value.EndLifetimes at h
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simpa only [Value.shape] using ih hinner
      · simp only [hm] at h
        obtain ⟨τ', rfl, hinner⟩ := h
        simpa only [Value.shape] using ih hinner
  | box τ ih =>
      unfold Value.EndLifetimes at h
      obtain ⟨τ', rfl, hinner⟩ := h
      simp only [Value.shape, ih hinner]
  | bot =>
      unfold Value.EndLifetimes at h
      subst τ'
      rfl

theorem Value.EndLifetimes.unique {Alpha : Finset Lifetime}
    {τ τ₀ τ₁ : Value}
    (h₀ : τ.EndLifetimes Alpha τ₀)
    (h₁ : τ.EndLifetimes Alpha τ₁) :
    τ₀ = τ₁ := by
  induction τ generalizing τ₀ τ₁ with
  | lit =>
      simp only [Value.EndLifetimes] at h₀ h₁
      subst_vars
      rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.EndLifetimes] at h₀ h₁
      obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := h₀
      obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := h₁
      rw [ih₀ ha₀ hb₀, ih₁ ha₁ hb₁]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h₀ h₁
        obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := h₀
        obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := h₁
        rw [ihp ha₀ hb₀, ihc ha₁ hb₁]
      · simp only [hm] at h₀ h₁
        obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := h₀
        obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := h₁
        rw [ihp ha₀ hb₀, ihc ha₁ hb₁]
  | shrBorrow α τ ih =>
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
      · simp only [hm] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
  | mutLoan α τ ih =>
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
      · simp only [hm] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
  | shrLoan α τ ih =>
      simp only [Value.EndLifetimes] at h₀ h₁
      by_cases hm : LftMem α Alpha
      · simp only [hm, if_pos] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
      · simp only [hm] at h₀ h₁
        obtain ⟨a, rfl, ha⟩ := h₀
        obtain ⟨b, rfl, hb⟩ := h₁
        rw [ih ha hb]
  | box τ ih =>
      simp only [Value.EndLifetimes] at h₀ h₁
      obtain ⟨a, rfl, ha⟩ := h₀
      obtain ⟨b, rfl, hb⟩ := h₁
      rw [ih ha hb]
  | bot =>
      simp only [Value.EndLifetimes] at h₀ h₁
      subst_vars
      rfl

theorem Value.EndLifetimes.mutBorrow_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c out : Value}
    (h : (Value.mutBorrow α τ_p τ_c).EndLifetimes Alpha out) :
    ∃ τ'_p τ'_c,
      out = .mutBorrow (endLifetime Alpha α) τ'_p τ'_c ∧
      τ_p.EndLifetimes Alpha τ'_p ∧
      τ_c.EndLifetimes Alpha τ'_c := by
  unfold Value.EndLifetimes at h
  split at h
  next hm =>
    obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := h
    refine ⟨τ'_p, τ'_c, ?_, hp, hc⟩
    unfold endLifetime
    split
    · rfl
    · contradiction
  next hm =>
    obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ := h
    refine ⟨τ'_p, τ'_c, ?_, hp, hc⟩
    unfold endLifetime
    split
    · contradiction
    · rfl

theorem Value.EndLifetimes.shrBorrow_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.shrBorrow α τ).EndLifetimes Alpha out) :
    ∃ τ', out = .shrBorrow (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes Alpha τ' := by
  unfold Value.EndLifetimes at h
  split at h
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · rfl
    · contradiction
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · contradiction
    · rfl

theorem Value.EndLifetimes.mutLoan_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.mutLoan α τ).EndLifetimes Alpha out) :
    ∃ τ', out = .mutLoan (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes Alpha τ' := by
  unfold Value.EndLifetimes at h
  split at h
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · rfl
    · contradiction
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · contradiction
    · rfl

theorem Value.EndLifetimes.shrLoan_inv {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ out : Value}
    (h : (Value.shrLoan α τ).EndLifetimes Alpha out) :
    ∃ τ', out = .shrLoan (endLifetime Alpha α) τ' ∧
      τ.EndLifetimes Alpha τ' := by
  unfold Value.EndLifetimes at h
  split at h
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · rfl
    · contradiction
  next hm =>
    obtain ⟨τ', rfl, hτ⟩ := h
    refine ⟨τ', ?_, hτ⟩
    unfold endLifetime
    split
    · contradiction
    · rfl

theorem Compat.endLifetimes {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    Compat τ'₀ τ'₁ :=
  Compat.ofShape (h₀.shape.trans (h.toShape.trans h₁.shape.symm))

theorem SharedSubtype.endLifetimes {Γ Δ : LftCtx}
    {Alpha : Finset Lifetime} (hctx : EndCtx Γ Δ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    SharedSubtype Δ τ'₀ τ'₁ := by
  induction h generalizing Δ τ'₀ τ'₁ with
  | refl heq =>
      subst heq
      exact .refl (h₀.unique h₁)
  | mutBorrow he₀ he₁ hle hc hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (hc.endLifetimes ha_p hb_p) (ih hctx ha_c hb_c)
  | shrBorrow he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  | mutLoan he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  | shrLoan he₀ he₁ hle hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrLoan rfl rfl (hctx.lftLe hle) (ih hctx ha hb)
  | box he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      simp only [Value.EndLifetimes] at h₀ h₁
      obtain ⟨a, rfl, ha⟩ := h₀
      obtain ⟨b, rfl, hb⟩ := h₁
      exact .box rfl rfl (ih hctx ha hb)
  | pair he₀ he₁ hleft hright ihleft ihright =>
      subst he₀
      subst he₁
      simp only [Value.EndLifetimes] at h₀ h₁
      obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := h₀
      obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := h₁
      exact .pair rfl rfl
        (ihleft hctx ha₀ hb₀) (ihright hctx ha₁ hb₁)
  | bot he₀ he₁ hc =>
      subst he₀
      subst he₁
      simp only [Value.EndLifetimes] at h₁
      subst τ'₁
      exact .bot rfl rfl
        (Compat.ofShape (h₀.shape.trans hc.toShape))
  | mutBorrowDeadRight he₁ hdead hc =>
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .mutBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (hc.endLifetimes h₀ (hout₁ ▸ h₁))
  | shrBorrowDeadRight he₁ hdead hc =>
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrBorrowDeadRight rfl
        (hctx.lftDead hdead)
        (hc.endLifetimes h₀ (hout₁ ▸ h₁))
  | mutLoanDeadLeft he₀ he₁ hdead hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl
        (hctx.lftDead hdead) (ih hctx ha h₁)
  | shrLoanLeft he₀ he₁ hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply SharedSubtype.shrLoanLeft
      · rfl
      · rfl
      · exact ih hctx ha h₁
  | mutLoanRight he₀ he₁ hinner ih =>
      rename_i v₀ v₁ α τ τ'
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      apply SharedSubtype.mutLoanRight
      · rfl
      · rfl
      · by_cases hm : LftMem α Alpha
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill h₀ hb
        · have hkill := hctx.kill α
          simp [endLifetime, hm] at hkill
          simpa [endLifetime, hm] using ih hkill h₀ hb
  | shrLoanDeadRight he₀ he₁ hdead hinner ih =>
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanDeadRight rfl rfl
        (hctx.lftDead hdead) (ih hctx h₀ hb)

private theorem endSubtypeForget : ∀ n,
    (∀ {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
      {τ₀ τ₁ τ'₀ τ'₁ : Value},
      EndCtx Γ Δ Alpha →
      Subtype Γ τ₀ τ₁ →
      τ₀.EndLifetimes Alpha τ'₀ →
      τ₁.EndLifetimes Alpha τ'₁ →
      sizeOf τ₀ + sizeOf τ₁ < n →
      Subtype Δ τ'₀ τ'₁) ∧
    (∀ {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
      {track : Option Lifetime} {inside : Bool} {τ τ' : Value},
      EndCtx Γ Δ Alpha →
      Forgettable Γ track inside τ →
      τ.EndLifetimes Alpha τ' →
      sizeOf τ < n →
      Forgettable Δ (endLifetime Alpha track) inside τ') := by
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ _ _ _ hsize => by omega,
        fun _ _ _ hsize => by omega⟩
  | succ n ih =>
      constructor
      · intro Γ Δ Alpha τ₀ τ₁ τ'₀ τ'₁ hctx hsub h₀ h₁ hsize
        cases hsub with
        | refl heq =>
            subst heq
            exact .refl (h₀.unique h₁)
        | mutBorrow he₀ he₁ hle hp hc =>
            subst he₀
            subst he₁
            obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
            obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .mutBorrow rfl rfl (hctx.lftLe hle)
              (ih.1 hctx hp hb_p ha_p (by simp_all; omega))
              (ih.1 hctx hc ha_c hb_c (by simp_all; omega))
        | shrBorrow he₀ he₁ hle hshared =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .shrBorrow rfl rfl (hctx.lftLe hle)
              (hshared.endLifetimes hctx ha hb)
        | mutLoan he₀ he₁ hle hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .mutLoan rfl rfl (hctx.lftLe hle)
              (ih.1 hctx hinner ha hb (by simp_all; omega))
        | shrLoan he₀ he₁ hle hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
            rw [hout₀, hout₁]
            exact .shrLoan rfl rfl (hctx.lftLe hle)
              (ih.1 hctx hinner ha hb (by simp_all; omega))
        | box he₀ he₁ hinner =>
            subst he₀
            subst he₁
            simp only [Value.EndLifetimes] at h₀ h₁
            obtain ⟨a, rfl, ha⟩ := h₀
            obtain ⟨b, rfl, hb⟩ := h₁
            exact .box rfl rfl
              (ih.1 hctx hinner ha hb (by simp_all; omega))
        | pair he₀ he₁ hleft hright =>
            subst he₀
            subst he₁
            simp only [Value.EndLifetimes] at h₀ h₁
            obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := h₀
            obtain ⟨b₀, b₁, rfl, hb₀, hb₁⟩ := h₁
            exact .pair rfl rfl
              (ih.1 hctx hleft ha₀ hb₀ (by simp_all; omega))
              (ih.1 hctx hright ha₁ hb₁ (by simp_all; omega))
        | bot he₀ he₁ hforget hc =>
            subst he₀
            subst he₁
            simp only [Value.EndLifetimes] at h₁
            subst τ'₁
            exact .bot rfl rfl
              (ih.2 hctx hforget h₀ (by simp_all; omega))
              (Compat.ofShape (hc.toShape.trans h₀.shape.symm))
        | mutBorrowDeadRight he₁ hdead hforget hpc hc =>
            subst he₁
            obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
            rw [hout₁]
            exact .mutBorrowDeadRight rfl
              (hctx.lftDead hdead)
              (ih.2 hctx hforget h₀ (by simp_all; omega))
              (hpc.endLifetimes hb_p hb_c)
              (hc.endLifetimes h₀ (hout₁ ▸ h₁))
        | shrBorrowDeadRight he₁ hdead hforget hc =>
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
            rw [hout₁]
            exact .shrBorrowDeadRight rfl
              (hctx.lftDead hdead)
              (ih.2 hctx hforget h₀ (by simp_all; omega))
              (hc.endLifetimes h₀ (hout₁ ▸ h₁))
        | mutLoanDeadLeft he₀ he₁ hdead hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
            rw [hout₀]
            exact .mutLoanDeadLeft rfl rfl
              (hctx.lftDead hdead)
              (ih.1 hctx hinner ha h₁ (by simp_all; omega))
        | shrLoanDeadLeft he₀ he₁ hdead hinner =>
            subst he₀
            subst he₁
            obtain ⟨a, hout₀, ha⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
            rw [hout₀]
            exact .shrLoanDeadLeft rfl rfl
              (hctx.lftDead hdead)
              (ih.1 hctx hinner ha h₁ (by simp_all; omega))
        | mutLoanRight he₀ he₁ hinner hforget =>
            subst he₀
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
            rw [hout₁]
            apply Subtype.mutLoanRight
            · rfl
            · rfl
            · exact ih.1 (hctx.kill _) hinner h₀ hb
                (by simp_all; omega)
            · exact ih.2 hctx hforget h₀ (by simp_all; omega)
        | mutLoanSame he₀ he₁ hinner =>
            subst he₀
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
            rw [hout₁]
            exact .mutLoanSame rfl rfl
              (ih.1 hctx hinner h₀ hb (by simp_all; omega))
        | shrLoanRight he₀ he₁ hinner =>
            subst he₀
            subst he₁
            obtain ⟨b, hout₁, hb⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
            rw [hout₁]
            apply Subtype.shrLoanRight
            · rfl
            · rfl
            · exact ih.1 hctx hinner h₀ hb (by simp_all; omega)
      · intro Γ Δ Alpha track inside τ τ' hctx hforget hend hsize
        cases hforget with
        | box hv hinner =>
            subst hv
            simp only [Value.EndLifetimes] at hend
            obtain ⟨out, rfl, hout⟩ := hend
            exact .box rfl
              (ih.2 hctx hinner hout (by simp_all; omega))
        | pair hv hleft hright =>
            subst hv
            simp only [Value.EndLifetimes] at hend
            obtain ⟨out₀, out₁, rfl, hout₀, hout₁⟩ := hend
            exact .pair rfl
              (ih.2 hctx hleft hout₀ (by simp_all; omega))
              (ih.2 hctx hright hout₁ (by simp_all; omega))
        | lit hv =>
            subst hv
            simp only [Value.EndLifetimes] at hend
            subst τ'
            exact .lit rfl
        | mutBorrow hv hsub hcurrent =>
            subst hv
            obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ') hend
            rw [hout]
            exact .mutBorrow rfl
              (ih.1 (hctx.kill _) hsub hc hp (by simp_all; omega))
              (ih.2 hctx hcurrent hc (by simp_all; omega))
        | mutBorrowEndable hv hsub =>
            subst hv
            obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
              Value.EndLifetimes.mutBorrow_inv (out := τ') hend
            rw [hout]
            exact .mutBorrowEndable rfl
              (ih.1 hctx hsub hc hp (by simp_all; omega))
        | shrBorrow hv =>
            subst hv
            obtain ⟨out, hout, hinner⟩ :=
              Value.EndLifetimes.shrBorrow_inv (out := τ') hend
            rw [hout]
            exact .shrBorrow rfl
        | mutLoan hv hinner hallow =>
            subst hv
            obtain ⟨out, hout, houtInner⟩ :=
              Value.EndLifetimes.mutLoan_inv (out := τ') hend
            rw [hout]
            exact .mutLoan rfl
              (ih.2 hctx hinner houtInner (by simp_all; omega))
              (hallow.imp_right hctx.lftDead)
        | shrLoan hv hinner hallow =>
            subst hv
            obtain ⟨out, hout, houtInner⟩ :=
              Value.EndLifetimes.shrLoan_inv (out := τ') hend
            rw [hout]
            exact .shrLoan rfl
              (ih.2 hctx hinner houtInner (by simp_all; omega))
              (hallow.imp_right hctx.lftDead)
        | bot hv =>
            subst hv
            simp only [Value.EndLifetimes] at hend
            subst τ'
            exact .bot rfl

theorem Subtype.endLifetimesCtx
    {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Δ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    Subtype Δ τ'₀ τ'₁ :=
  (endSubtypeForget (sizeOf τ₀ + sizeOf τ₁ + 1)).1
    hctx h h₀ h₁ (by omega)

theorem Forgettable.endLifetimesCtx
    {Γ Δ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndCtx Γ Δ Alpha)
    {track : Option Lifetime} {inside : Bool} {τ τ' : Value}
    (h : Forgettable Γ track inside τ)
    (hend : τ.EndLifetimes Alpha τ') :
    Forgettable Δ (endLifetime Alpha track) inside τ' :=
  (endSubtypeForget (sizeOf τ + 1)).2
    hctx h hend (by omega)

theorem Subtype.endLifetimes {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    Subtype (Γ.killSet Alpha) τ'₀ τ'₁ :=
  h.endLifetimesCtx (EndCtx.of_group hgroup) h₀ h₁

theorem SharedSubtype.endLifetimes_killSet
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype Γ τ₀ τ₁)
    (h₀ : τ₀.EndLifetimes Alpha τ'₀)
    (h₁ : τ₁.EndLifetimes Alpha τ'₁) :
    SharedSubtype (Γ.killSet Alpha) τ'₀ τ'₁ :=
  h.endLifetimes (EndCtx.of_group hgroup) h₀ h₁

theorem Forgettable.endLifetimes {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {track : Option Lifetime} {inside : Bool} {τ τ' : Value}
    (h : Forgettable Γ track inside τ)
    (hend : τ.EndLifetimes Alpha τ') :
    Forgettable (Γ.killSet Alpha)
      (endLifetime Alpha track) inside τ' :=
  h.endLifetimesCtx (EndCtx.of_group hgroup) hend

theorem Forgettable.endLifetimes_top {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ τ' : Value} (h : Forgettable Γ none false τ)
    (hend : τ.EndLifetimes Alpha τ') :
    Forgettable (Γ.killSet Alpha) none false τ' := by
  simpa [endLifetime, LftMem] using h.endLifetimes hgroup hend

private inductive EndingPolarity where
  | positive
  | negative

private def EndingPolarity.flip : EndingPolarity → EndingPolarity
  | .positive => .negative
  | .negative => .positive

private def EndingPolarity.toBool : EndingPolarity → Bool
  | .positive => true
  | .negative => false

private def EndingSubtype (polarity : EndingPolarity)
    (Γ : LftCtx) (regular strong : Value) : Prop :=
  match polarity with
  | .positive => Subtype Γ regular strong
  | .negative => Subtype Γ strong regular

private def EndingSharedSubtype (polarity : EndingPolarity)
    (Γ : LftCtx) (regular strong : Value) : Prop :=
  match polarity with
  | .positive => SharedSubtype Γ regular strong
  | .negative => SharedSubtype Γ strong regular

theorem Value.StrongEndLifetimes.shape
    {Alpha : Finset Lifetime} {τ τ' : Value}
    (h : τ.StrongEndLifetimes Alpha τ') :
    τ'.shape = τ.shape := by
  induction h with
  | lit hτ hτ' =>
      subst_vars
      rfl
  | pair hτ hτ' _ _ ih₀ ih₁ =>
      subst_vars
      simp only [Value.shape, ih₀, ih₁]
  | box hτ hτ' _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | mutBorrowDead hτ hτ' _ hcompat =>
      subst_vars
      simpa only [Value.shape] using hcompat.toShape
  | mutBorrowLive hτ hτ' _ _ _ _ ihp ihc =>
      subst_vars
      simp only [Value.shape, ihp, ihc]
  | shrBorrowDead hτ hτ' _ hcompat =>
      subst_vars
      simpa only [Value.shape] using hcompat.toShape
  | shrBorrowLive hτ hτ' _ _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | mutLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | mutLoanLive hτ hτ' _ _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | shrLoanDead hτ hτ' _ _ ih =>
      subst_vars
      simpa only [Value.shape] using ih
  | shrLoanLive hτ hτ' _ _ _ ih =>
      subst_vars
      simp only [Value.shape, ih]
  | bot hτ hτ' =>
      subst_vars
      rfl

private theorem LftCtx.kill_killSet_eq
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime}
    (h : α = none ∨ LftMem α Alpha) :
    (Γ.kill α).killSet Alpha = Γ.killSet Alpha := by
  rcases h with rfl | h
  · rfl
  · cases α with
    | none =>
        simp [LftMem] at h
    | some β =>
        simp only [LftMem] at h
        cases Γ with
        | mk live frozen constraints =>
            simp only [LftCtx.kill, LftCtx.killSet]
            have hβ : β ∈ (Alpha : Set Lifetime) := h
            congr 1
            · ext x
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨hx, hne⟩, hnot⟩
                exact ⟨hx, hnot⟩
              · rintro ⟨hx, hnot⟩
                exact ⟨⟨hx, fun heq => hnot (heq ▸ hβ)⟩, hnot⟩
            · ext x
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨hx, hne⟩, hnot⟩
                exact ⟨hx, hnot⟩
              · rintro ⟨hx, hnot⟩
                exact ⟨⟨hx, fun heq => hnot (heq ▸ hβ)⟩, hnot⟩

private theorem Value.endLifetimes_strongEnd_shared
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ τ_e τ_s : Value}
    (hend : τ.EndLifetimes Alpha τ_e)
    (hstrong : τ.StrongEndLifetimes Alpha τ_s)
    (polarity : EndingPolarity) :
    EndingSharedSubtype polarity (Γ.endLifetimes Alpha) τ_e τ_s := by
  induction hstrong generalizing τ_e polarity with
  | lit hτ hτs =>
      subst hτ
      subst hτs
      simp only [Value.EndLifetimes] at hend
      subst τ_e
      cases polarity
      · exact SharedSubtype.refl rfl
      · exact SharedSubtype.refl rfl
  | pair hτ hτs hstrong₀ hstrong₁ ih₀ ih₁ =>
      subst hτ
      subst hτs
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ_e₀, τ_e₁, rfl, hend₀, hend₁⟩ := hend
      cases polarity
      · exact .pair rfl rfl
          (ih₀ hend₀ .positive) (ih₁ hend₁ .positive)
      · exact .pair rfl rfl
          (ih₀ hend₀ .negative) (ih₁ hend₁ .negative)
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      simp only [Value.EndLifetimes] at hend
      obtain ⟨τ_e, rfl, hend⟩ := hend
      cases polarity
      · exact .box rfl rfl (ih hend .positive)
      · exact .box rfl rfl (ih hend .negative)
  | mutBorrowDead hτ hτs hdead hcompat =>
      rename_i τ_p τ_c τ_b α
      subst hτ
      subst hτs
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      have hcompat' :
          Compat τ_b (Value.mutBorrow none τ_ep τ_ec) := by
        exact Compat.ofShape
          (hcompat.toShape.trans (hout ▸ hend).shape.symm)
      cases polarity
      · exact .bot rfl rfl hcompat'.symm
      · exact .mutBorrowDeadRight rfl LftDead.empty
          (Compat.bot rfl hcompat')
  | mutBorrowLive hτ hτs hnone hmem hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      have hpcompat : Compat τ_ep τ'_p :=
        Compat.ofShape (hp.shape.trans hstrongp.shape.symm)
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          hpcompat (ihc hc .positive)
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          hpcompat.symm (ihc hc .negative)
  | shrBorrowDead hτ hτs hdead hcompat =>
      rename_i τ τ_b α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      have hcompat' : Compat τ_b (Value.shrBorrow none τ_ei) :=
        Compat.ofShape
          (hcompat.toShape.trans (hout ▸ hend).shape.symm)
      cases polarity
      · exact .bot rfl rfl hcompat'.symm
      · exact .shrBorrowDeadRight rfl LftDead.empty
          (Compat.bot rfl hcompat')
  | shrBorrowLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (ih hi .positive)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (ih hi .negative)
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive)
      · exact .mutLoanRight rfl rfl
          (by simpa [EndingSharedSubtype, LftCtx.kill] using
            ih hi .negative)
  | mutLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoanLeft rfl rfl (ih hi .positive)
      · exact .shrLoanDeadRight rfl rfl LftDead.empty
          (ih hi .negative)
  | shrLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive)
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative)
  | bot hτ hτs =>
      subst hτ
      subst hτs
      simp only [Value.EndLifetimes] at hend
      subst τ_e
      cases polarity
      · exact SharedSubtype.refl rfl
      · exact SharedSubtype.refl rfl

private theorem Value.endLifetimes_strongEnd
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hwf : Γ.WellFormed)
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ τ_e τ_s : Value}
    (hend : τ.EndLifetimes Alpha τ_e)
    (hstrong : τ.StrongEndLifetimes Alpha τ_s)
    (polarity : EndingPolarity)
    (hvalueWf : τ.WellFormed)
    (hendable : τ.StrongEndable Γ Alpha polarity.toBool) :
    EndingSubtype polarity (Γ.endLifetimes Alpha) τ_e τ_s := by
  induction hstrong generalizing τ_e polarity with
  | lit hτ hτs =>
      subst hτ
      subst hτs
      simp only [Value.EndLifetimes] at hend
      subst τ_e
      cases polarity
      · exact Subtype.refl rfl
      · exact Subtype.refl rfl
  | pair hτ hτs hstrong₀ hstrong₁ ih₀ ih₁ =>
      subst hτ
      subst hτs
      simp only [Value.EndLifetimes, Value.WellFormed,
        Value.StrongEndable] at hend hvalueWf hendable
      obtain ⟨τ_e₀, τ_e₁, rfl, hend₀, hend₁⟩ := hend
      cases polarity
      · exact .pair rfl rfl
          (ih₀ hend₀ .positive hvalueWf.1 hendable.1)
          (ih₁ hend₁ .positive hvalueWf.2 hendable.2)
      · exact .pair rfl rfl
          (ih₀ hend₀ .negative hvalueWf.1 hendable.1)
          (ih₁ hend₁ .negative hvalueWf.2 hendable.2)
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      simp only [Value.EndLifetimes, Value.WellFormed,
        Value.StrongEndable] at hend hvalueWf hendable
      obtain ⟨τ_e, rfl, hend⟩ := hend
      cases polarity
      · exact .box rfl rfl
          (ih hend .positive hvalueWf hendable)
      · exact .box rfl rfl
          (ih hend .negative hvalueWf hendable)
  | mutBorrowDead hτ hτs hdead hcompat =>
      rename_i τ_p τ_c τ_b α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      have hend' :
          Value.EndLifetimes Alpha (.mutBorrow α τ_p τ_c)
            (.mutBorrow none τ_ep τ_ec) := by
        simpa [hout, hα] using hend
      rw [hα]
      have hcompat' :
          Compat τ_b (Value.mutBorrow none τ_ep τ_ec) :=
        Compat.ofShape
          (hcompat.toShape.trans hend'.shape.symm)
      cases polarity
      · have hsub := hendable
        simp only [EndingPolarity.toBool, Value.StrongEndable,
          hdead, ↓reduceIte] at hsub
        have hsubKilled :
            Subtype (Γ.killSet Alpha) τ_c τ_p := by
          have hsub' := hsub.killSet_mono Alpha
          rw [LftCtx.kill_killSet_eq hdead] at hsub'
          exact hsub'
        have hsubEnded :
            Subtype (Γ.endLifetimes Alpha) τ_ec τ_ep :=
          hsubKilled.endLifetimesCtx
            (EndCtx.of_group_endLifetimes hwf hgroup) hc hp
        have hforget' :
            Forgettable (Γ.endLifetimes Alpha) none false
              (.mutBorrow none τ_ep τ_ec) :=
          .mutBorrowEndable rfl hsubEnded
        apply Subtype.bot rfl rfl
        · exact hforget'
        · exact hcompat'
      · have hpc : Compat τ_ep τ_ec :=
          hvalueWf.1.endLifetimes hp hc
        exact .mutBorrowDeadRight rfl LftDead.empty
          (.bot rfl) hpc (Compat.bot rfl hcompat')
  | mutBorrowLive hτ hτs hnone hmem hstrongp hstrongc ihp ihc =>
      rename_i τ_p τ_c τ'_p τ'_c α
      subst hτ
      subst hτs
      simp only [Value.WellFormed] at hvalueWf
      have hnotPending :
          ¬ (α = none ∨ LftMem α Alpha) :=
        fun h => h.elim hnone hmem
      simp only [Value.StrongEndable, hnotPending, ↓reduceIte,
        EndingPolarity.toBool] at hendable
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .negative hvalueWf.2.1 hendable.1)
          (ihc hc .positive hvalueWf.2.2 hendable.2)
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .positive hvalueWf.2.1 hendable.1)
          (ihc hc .negative hvalueWf.2.2 hendable.2)
  | shrBorrowDead hτ hτs hdead hcompat =>
      rename_i τ τ_b α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      have hcompat' : Compat τ_b (Value.shrBorrow none τ_ei) :=
        Compat.ofShape
          (hcompat.toShape.trans (hout ▸ hend).shape.symm)
      cases polarity
      · exact .bot rfl rfl (.shrBorrow rfl) hcompat'
      · exact .shrBorrowDeadRight rfl LftDead.empty
          (.bot rfl) (Compat.bot rfl hcompat')
  | shrBorrowLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hi hstrong .positive)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          (Value.endLifetimes_strongEnd_shared hi hstrong .negative)
  | mutLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable)
      · exact .mutLoanSame rfl rfl
          (ih hi .negative hvalueWf hendable)
  | mutLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable)
  | shrLoanDead hτ hτs hdead hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = none := by
        rcases hdead with hnone | hmem
        · subst_vars
          simp [endLifetime, LftMem]
        · simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoanDeadLeft rfl rfl LftDead.empty
          (ih hi .positive hvalueWf hendable)
      · exact .shrLoanRight rfl rfl
          (ih hi .negative hvalueWf hendable)
  | shrLoanLive hτ hτs hnone hmem hstrong ih =>
      rename_i τ τ' α
      subst hτ
      subst hτs
      simp only [Value.WellFormed, Value.StrongEndable] at hvalueWf hendable
      obtain ⟨τ_ei, hout, hi⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : endLifetime Alpha α = α := by
        simp [endLifetime, hmem]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable)
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable)
  | bot hτ hτs =>
      subst hτ
      subst hτs
      simp only [Value.EndLifetimes] at hend
      subst τ_e
      cases polarity
      · exact Subtype.refl rfl
      · exact Subtype.refl rfl

theorem Env.regularEndingBelowStrongEnding
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' Ω'' : Env}
    (hwf : Γ.WellFormed)
    (hgroup : IsEndableLftGroup Γ Alpha)
    (hΩwf : Ω.WellFormed)
    (hendable : Ω.StrongEndable Γ Alpha)
    (hend : Ω.EndLifetimes Alpha Ω')
    (hstrong : Ω.StrongEndLifetimes Alpha Ω'') :
    EnvSubtype (Γ.endLifetimes Alpha) Ω' Ω'' := by
  rcases Ω with ⟨bindings⟩
  rcases Ω' with ⟨bindings'⟩
  rcases Ω'' with ⟨bindings''⟩
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.EndLifetimes Alpha p.2 p'.2)
    bindings bindings' at hend
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.StrongEndLifetimes Alpha p.2 p'.2)
    bindings bindings'' at hstrong
  change bindings.Forall
    (fun p => p.2.StrongEndable Γ Alpha true) at hendable
  change bindings.Forall
    (fun p => p.2.WellFormed) at hΩwf
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Subtype (Γ.endLifetimes Alpha) p.2 p'.2)
    bindings' bindings''
  induction hend generalizing bindings'' with
  | nil =>
      cases hstrong
      exact .nil
  | cons hhead htail ih =>
      cases hstrong with
      | cons hstrongHead hstrongTail =>
          simp only [List.forall_cons] at hΩwf hendable
          exact .cons
            ⟨hhead.1.symm.trans hstrongHead.1,
              Value.endLifetimes_strongEnd hwf hgroup
                hhead.2 hstrongHead.2 .positive
                hΩwf.1 hendable.1⟩
            (ih _ hstrongTail hendable.2 hΩwf.2)

namespace Reorg

theorem refl {Γ : LftCtx} {Ω : Env} : Reorg Γ Ω Γ Ω :=
  Relation.ReflTransGen.refl

theorem trans {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env}
    (h₀ : Reorg Γ Ω Γ₁ Ω₁) (h₁ : Reorg Γ₁ Ω₁ Γ' Ω') :
    Reorg Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg Γ Ω Γ' Ω') : Reorg Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.single h

end Reorg

end BorrowCheck.BC
