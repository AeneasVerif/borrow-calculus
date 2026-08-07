import BorrowCheck.BC.Proofs.Reorganization
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Sim.Assign.Acyclic
import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes
import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeEndLifetimes

namespace BorrowCheck

namespace BC

/-- The premises and conclusion data of one BC `Reorg-EndLifetimes` step. -/
def reorgEndLifetimes (Γ : LftCtx) (Ω : Env)
    (Alpha : Finset Lifetime) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  IsEndableLftGroup Γ Alpha ∧
  AllEndable Γ Alpha Ω ∧
  Env.EndLifetimes Alpha Ω Ω' ∧
  Γ' = Γ.endLifetimes Alpha

end BC

namespace LLBCA

/-- The premises and conclusion data of one LLBCα `Reorg-EndLifetimes` step. -/
def reorgEndLifetimes (Γ : BC.LftCtx) (Ω : Env)
    (Alpha : Finset Lifetime) (Γ' : BC.LftCtx) (Ω' : Env) : Prop :=
  BC.IsEndableLftGroup Γ Alpha ∧
  AllEndable Γ Alpha Ω ∧
  Γ' = Γ.endLifetimes Alpha ∧
  ∃ Ωe,
    ReorgEnd (Γ.killSet Alpha) Alpha Ω Ωe ∧
    Ωe.noLifetimeFor Alpha ∧
    Env.EndLifetimes Alpha Ωe Ω'

theorem BC.IsEndableLftGroup.killSet_wellFormed
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : LftCtxWellFormed Γ) :
    LftCtxWellFormed (Γ.killSet Alpha) := by
  constructor
  · intro α hα
    exact ⟨hwf.1 hα.1, hα.2⟩
  · intro α β hα hle
    let Alive : Option Lifetime → Prop
      | none => False
      | some δ => BC.LftLive (Γ.killSet Alpha) δ
    let PLe := fun a b (_ : BC.LftLe (Γ.killSet Alpha) a b) =>
      Alive a → Alive b
    let PDead := fun a (_ : BC.LftDead (Γ.killSet Alpha) a) =>
      ¬ Alive a
    have hmain : PLe (some α) (some β) hle := BC.LftLe.rec
      (motive_1 := PLe) (motive_2 := PDead)
      (fun heq ha => by simpa [Alive, heq] using ha)
      (fun {a b} hmem ha => by
        simp only [Alive] at ha ⊢
        have hleΓ : BC.LftLe Γ (some a) (some b) :=
          .assum (by simpa [BC.LftCtx.killSet] using hmem)
        have hbΓ : BC.LftLive Γ b :=
          hwf.2 a b ha.1 hleΓ
        have hbAlpha : b ∉ Alpha := by
          intro hb
          rcases hgroup.2.2 b hb a hleΓ with hdead | haAlpha
          · exact (hwf.not_live_of_dead hdead) ha.1
          · exact ha.2 haAlpha
        exact ⟨hbΓ, hbAlpha⟩)
      (fun _ _ ih₀ ih₁ ha => ih₁ (ih₀ ha))
      (fun _ ihdead ha => (ihdead ha).elim)
      (fun hnot ha => hnot ha)
      (fun h => h)
      (fun _ _ ihdead ihle ha => ihdead (ihle ha))
      hle
    exact hmain hα

theorem BC.LftCtx.dead_killSet {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Lifetime} (hα : α ∈ Alpha) :
    BC.LftDead (Γ.killSet Alpha) α := by
  exact BC.LftDead.mem (fun hlive => hlive.2 hα)

theorem BC.IsEndableLftGroup.mem_of_dead_killSet
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hwf : LftCtxWellFormed Γ)
    {α : Lifetime} (hα : BC.LftLive Γ α)
    (hdead : BC.LftDead (Γ.killSet Alpha) α) :
    α ∈ Alpha := by
  by_contra hmem
  have hα' : BC.LftLive (Γ.killSet Alpha) α := by
    exact ⟨hα, hmem⟩
  exact (BC.IsEndableLftGroup.killSet_wellFormed hgroup hwf).not_live_of_dead
    hdead hα'

theorem LftCtxWellFormed.endLifetimesCtx
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hwf : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha) :
    BC.EndCtx (Γ.killSet Alpha)
      (Γ.endLifetimes Alpha) Alpha := by
  let Δ := Γ.endLifetimes Alpha
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed hgroup hwf
  have hmapLe : ∀ {a b},
      BC.LftLe (Γ.killSet Alpha) a b →
      BC.LftLe Δ (BC.endLifetime Alpha a)
        (BC.endLifetime Alpha b) := by
    intro a b hle
    exact BC.LftLe.rec
      (motive_1 := fun a b _ =>
        BC.LftLe Δ (BC.endLifetime Alpha a)
          (BC.endLifetime Alpha b))
      (motive_2 := fun a _ =>
        BC.LftDead Δ (BC.endLifetime Alpha a))
      (fun heq =>
        BC.LftLe.refl
          (congrArg (BC.endLifetime Alpha) heq))
      (fun {α β} hc => by
        have hcΓ : (⟨α, β⟩ : BC.LftConstraint) ∈
            Γ.constraints := by
          simpa [BC.LftCtx.killSet] using hc
        by_cases hα : α ∈ Alpha
        · simp only [BC.endLifetime, BC.LftMem,
            hα, ↓reduceIte]
          exact BC.LftLe.deadLe BC.LftDead.empty
        · by_cases hβ : β ∈ Alpha
          · have hnot : ¬ BC.LftLive (Γ.killSet Alpha) α := by
              intro hαlive
              have hβlive : BC.LftLive
                  (Γ.killSet Alpha) β :=
                hkillWf.2 α β hαlive (.assum hc)
              exact hβlive.2 hβ
            have hdead : BC.LftDead Δ (some α) := by
              apply BC.LftDead.mem
              intro hαlive
              exact hnot ⟨hαlive.1, hαlive.2⟩
            simpa [BC.endLifetime, BC.LftMem,
              hα, hβ] using
              (BC.LftLe.deadLe hdead :
                BC.LftLe Δ (some α) none)
          · simp only [BC.endLifetime, BC.LftMem,
              hα, hβ, ↓reduceIte]
            exact BC.LftLe.assum (by
              simp only [Δ, BC.LftCtx.endLifetimes,
                Set.mem_sdiff, BC.LftConstraint.mentions]
              exact ⟨hcΓ, by simp [hα, hβ]⟩))
      (fun _ _ ih₀ ih₁ => BC.LftLe.trans ih₀ ih₁)
      (fun _ ihdead => BC.LftLe.deadLe ihdead)
      (fun {α} hnot => by
        by_cases hα : α ∈ Alpha
        · simpa [BC.endLifetime, BC.LftMem, hα] using
            (BC.LftDead.empty : BC.LftDead Δ none)
        · simp only [BC.endLifetime, BC.LftMem,
            hα, ↓reduceIte]
          apply BC.LftDead.mem
          intro hlive
          exact hnot ⟨hlive.1, hlive.2⟩)
      BC.LftDead.empty
      (fun _ _ ihdead ihle =>
        BC.LftDead.leDead ihdead ihle)
      hle
  have hmapDead : ∀ {a},
      BC.LftDead (Γ.killSet Alpha) a →
      BC.LftDead Δ (BC.endLifetime Alpha a) := by
    intro a hdead
    exact BC.LftDead.rec
      (motive_1 := fun a b _ =>
        BC.LftLe Δ (BC.endLifetime Alpha a)
          (BC.endLifetime Alpha b))
      (motive_2 := fun a _ =>
        BC.LftDead Δ (BC.endLifetime Alpha a))
      (fun heq =>
        BC.LftLe.refl
          (congrArg (BC.endLifetime Alpha) heq))
      (fun {α β} hc => hmapLe (.assum hc))
      (fun _ _ ih₀ ih₁ => BC.LftLe.trans ih₀ ih₁)
      (fun _ ihdead => BC.LftLe.deadLe ihdead)
      (fun {α} hnot => by
        by_cases hα : α ∈ Alpha
        · simpa [BC.endLifetime, BC.LftMem, hα] using
            (BC.LftDead.empty : BC.LftDead Δ none)
        · simp only [BC.endLifetime, BC.LftMem,
            hα, ↓reduceIte]
          apply BC.LftDead.mem
          intro hlive
          exact hnot ⟨hlive.1, hlive.2⟩)
      BC.LftDead.empty
      (fun _ _ ihdead ihle =>
        BC.LftDead.leDead ihdead ihle)
      hdead
  exact ⟨hmapLe, hmapDead⟩

theorem EnvRead.write_exists
    {Ω : Env} {π : BC.Path} {old new : Value}
    (hread : EnvRead Ω π old) :
    ∃ Ω', EnvWrite Ω π new Ω' := by
  cases hread with
  | base hlook hread =>
      obtain ⟨out, hwrite⟩ := read_write_exists hread new
      exact ⟨Ω.update π.pos out, .base hlook hwrite rfl⟩

end LLBCA

end BorrowCheck
