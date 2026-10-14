module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.LLBCA.Env

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLe)

/-- If `β` is live and `α` outlives `β`, then `α` is live. -/
theorem LftCtxWellFormed.live_of_ge {Γ : LftCtx} {α β : BC.Lifetime}
    (hβ : LftLive Γ β)
    (hαβ : BorrowCheck.BC.LftGe Γ (some α) (some β)) :
    LftLive Γ α :=
  hαβ.live hβ

/-- A live lifetime cannot be below the absent lifetime. -/
theorem LftCtxWellFormed.not_le_none {Γ : LftCtx} {α : BC.Lifetime}
    (hlive : BC.LftLive Γ α) (hle : BC.LftLe Γ (some α) none) :
    False :=
  hle.not_le_none hlive

/-- A lifetime cannot be both live and dead. -/
theorem LftCtxWellFormed.not_live_of_dead {Γ : LftCtx} {α : BC.Lifetime}
    (hdead : BC.LftDead Γ (some α)) :
    ¬ BC.LftLive Γ α :=
  hdead.not_live

/-- Killing a lifetime that is already dead is reversible as a context
    weakening. -/
theorem BC.Ctx.Le.kill_dead_reverse {Γ : LftCtx} {α : BC.Lifetime}
    (hdead : BC.LftDead Γ (some α)) :
    BC.Ctx.Le (Γ.kill (some α)) Γ :=
  BC.Ctx.Le.kill_dead hdead

def UsableSharedLifetime (Γ : LftCtx)
    (α : Option Lifetime) : Prop :=
  ∃ α₀, BC.LftLive Γ α₀ ∧ BC.LftLe Γ (some α₀) α

private theorem UsableSharedLifetime.live_some
    {Γ : LftCtx} {α : Option Lifetime}
    (husable : UsableSharedLifetime Γ α) :
    ∃ β, α = some β ∧ BC.LftLive Γ β := by
  obtain ⟨α₀, hα₀, hle⟩ := husable
  cases α with
  | none => exact (hle.not_le_none hα₀).elim
  | some β => exact ⟨β, rfl, hle.live hα₀⟩

theorem UsableSharedLifetime.not_dead
    {Γ : LftCtx} {α : Option Lifetime}
    (husable : UsableSharedLifetime Γ α) :
    ¬ BC.LftDead Γ α := by
  obtain ⟨β, rfl, hβ⟩ := husable.live_some
  exact fun hdead => hdead.not_live hβ

/-- A lifetime above a live free lifetime is not dead. -/
theorem not_dead_of_live_le {Γ : LftCtx} {α₀ : Lifetime} {β : Option BC.LftVar}
    (hα₀ : BC.LftLive Γ α₀) (hle : BC.LftLe Γ (some (.free α₀)) β) :
    ¬ BC.LftDead Γ β := by
  obtain ⟨β', rfl, hl⟩ := hle.live_right α₀ rfl hα₀
  exact fun hdead => hdead.not_live hl

theorem UsableSharedLifetime.trans
    {Γ : LftCtx} {α β : Option Lifetime}
    (husable : UsableSharedLifetime Γ α)
    (hle : BC.LftLe Γ α β) :
    UsableSharedLifetime Γ β := by
  obtain ⟨α₀, hα₀, hle₀⟩ := husable
  exact ⟨α₀, hα₀, .trans hle₀ hle⟩

/-- `BC.LftLe.live_right` for a free upper bound given as an optional LLBCα lifetime. -/
theorem LftLe.live_right_coe {Γ : LftCtx} {a : Option BC.LftVar} {β : Option Lifetime}
    (h : LftLe Γ a (do let x ← β; pure (BC.LftVar.free x))) (α : Lifetime)
    (ha : a = some (.free α)) (hα : LftLive Γ α) :
    ∃ β', β = some β' ∧ LftLive Γ β' := by
  obtain ⟨β', hβ', hl⟩ := h.live_right α ha hα
  cases β with
  | none => cases hβ'
  | some b =>
      cases hβ'
      exact ⟨_, rfl, hl⟩

end BorrowCheck.LLBCA

end
