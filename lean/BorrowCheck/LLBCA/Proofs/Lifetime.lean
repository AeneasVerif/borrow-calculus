module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.LLBCA.Env
public import BorrowCheck.LLBCA.LftCtx
public import BorrowCheck.BC.Proofs.EndRename

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLe)

/-- If `β` is live and `α` outlives `β`, then `α` is live. -/
theorem LftCtxWellFormed.live_of_ge {Γ : BC.LftCtx} {α β : BC.Lifetime}
    (hβ : LftLive Γ β)
    (hαβ : BorrowCheck.BC.LftGe Γ (some α) (some β)) :
    LftLive Γ α :=
  hαβ.live hβ

/-- A live lifetime cannot be below the absent lifetime. -/
theorem LftCtxWellFormed.not_le_none {Γ : BC.LftCtx} {α : BC.Lifetime}
    (hlive : BC.LftLive Γ α) (hle : BC.LftLe Γ (some α) none) :
    False :=
  hle.not_le_none hlive

/-- A lifetime cannot be both live and dead. -/
theorem LftCtxWellFormed.not_live_of_dead {Γ : BC.LftCtx} {α : BC.Lifetime}
    (hdead : BC.LftDead Γ (some α)) :
    ¬ BC.LftLive Γ α :=
  hdead.not_live

/-- Killing a lifetime that is already dead is reversible as a context
    weakening. -/
theorem BC.Ctx.Le.kill_dead_reverse {Γ : BC.LftCtx} {α : BC.Lifetime}
    (hdead : BC.LftDead Γ (some α)) :
    BC.Ctx.Le (Γ.kill (some α)) Γ :=
  BC.Ctx.Le.kill_dead hdead

def UsableSharedLifetime (Γ : BC.LftCtx)
    (α : Option Lifetime) : Prop :=
  ∃ α₀, BC.LftLive Γ α₀ ∧ BC.LftLe Γ (some α₀) α

private theorem UsableSharedLifetime.live_some
    {Γ : BC.LftCtx} {α : Option Lifetime}
    (husable : UsableSharedLifetime Γ α) :
    ∃ β, α = some β ∧ BC.LftLive Γ β := by
  obtain ⟨α₀, hα₀, hle⟩ := husable
  cases α with
  | none => exact (hle.not_le_none hα₀).elim
  | some β => exact ⟨β, rfl, hle.live hα₀⟩

theorem UsableSharedLifetime.not_dead
    {Γ : BC.LftCtx} {α : Option Lifetime}
    (husable : UsableSharedLifetime Γ α) :
    ¬ BC.LftDead Γ α := by
  obtain ⟨β, rfl, hβ⟩ := husable.live_some
  exact fun hdead => hdead.not_live hβ

/-- A lifetime above a live free lifetime is not dead. -/
theorem not_dead_of_live_le {Γ : BC.LftCtx} {α₀ : Lifetime} {β : Option Lifetime}
    (hα₀ : BC.LftLive Γ α₀) (hle : BC.LftLe Γ (some α₀) β) :
    ¬ BC.LftDead Γ β := by
  obtain ⟨β', rfl, hl⟩ := hle.live_right α₀ rfl hα₀
  exact fun hdead => hdead.not_live hl

theorem UsableSharedLifetime.trans
    {Γ : BC.LftCtx} {α β : Option Lifetime}
    (husable : UsableSharedLifetime Γ α)
    (hle : BC.LftLe Γ α β) :
    UsableSharedLifetime Γ β := by
  obtain ⟨α₀, hα₀, hle₀⟩ := husable
  exact ⟨α₀, hα₀, .trans hle₀ hle⟩

/-- `BC.LftLe.live_right` for an upper bound given as an optional LLBCα lifetime. -/
theorem LftLe.live_right_coe {Γ : BC.LftCtx} {a β : Option Lifetime}
    (h : LftLe Γ a β) (α : Lifetime) (ha : a = some α) (hα : LftLive Γ α) :
    ∃ β', β = some β' ∧ LftLive Γ β' :=
  h.live_right α ha hα


/-! ### LLBCα lifetime-context operations seen as BC operations -/

@[simp] theorem LftCtx.toLftCtx_killSet (Γ : LftCtx) (A : Finset Lifetime) :
    (Γ.killSet A).toLftCtx = Γ.toLftCtx.killSet A := rfl

@[simp] theorem LftCtx.toLftCtx_kill (Γ : LftCtx) (α : Option Lifetime) :
    (Γ.kill α).toLftCtx = Γ.toLftCtx.kill α := by
  cases α with
  | none => rfl
  | some α => rfl

@[simp] theorem LftCtx.toLftCtx_extend (Γ : LftCtx) (βs : List Lifetime)
    (C : List BC.LftOptConstraint) :
    (Γ.extend βs C).toLftCtx = Γ.toLftCtx.extend βs C := rfl

@[simp] theorem LftCtx.toLftCtx_extendC (Γ : LftCtx) (C : List BC.LftOptConstraint) :
    (Γ.extendC C).toLftCtx = Γ.toLftCtx.extend [] C := rfl

/-- Weakening is preserved by killing the same lifetime on both LLBCα sides. -/
theorem LftCtx.ctxLe_kill {Γ Γ' : LftCtx} (h : BC.Ctx.Le Γ Γ') (α : Option Lifetime) :
    BC.Ctx.Le (Γ.kill α) (Γ'.kill α) := by
  rw [LftCtx.toLftCtx_kill, LftCtx.toLftCtx_kill]
  exact h.kill α

/-- Weakening is preserved by adding the same constraints on both LLBCα sides. -/
theorem LftCtx.ctxLe_extendC {Γ Γ' : LftCtx} (h : BC.Ctx.Le Γ Γ')
    (C : List BC.LftOptConstraint) :
    BC.Ctx.Le (Γ.extendC C) (Γ'.extendC C) :=
  BC.Ctx.Le.extend h (fun _ hβ => absurd hβ (List.not_mem_nil)) C


/-- Adding constraints to an LLBCα context weakens it. -/
theorem LftCtx.ctxLe_self_extendC (Γ : LftCtx) (C : List BC.LftOptConstraint) :
    BC.Ctx.Le Γ (Γ.extendC C) := by
  have he : ∀ Γ₀ : BC.LftCtx, Γ₀.extend [] [] = Γ₀ := by
    intro Γ₀
    cases Γ₀
    simp [BC.LftCtx.extend, BC.LftCtx.killSet]
  have h := BC.Ctx.Le.addLives_extend Γ.toLftCtx [] C
  rw [BC.LftCtx.addLives, he] at h
  exact h


/-- Killing a lifetime of an LLBCα context weakens it. -/
theorem LftCtx.ctxLe_kill_self (Γ : LftCtx) (α : Option Lifetime) :
    BC.Ctx.Le Γ (Γ.kill α) := by
  rw [LftCtx.toLftCtx_kill]
  exact BC.Ctx.Le.kill_self _ α

/-- `BC.Ctx.Le.kill_le` for LLBCα contexts. -/
theorem LftCtx.ctxLe_kill_le {Γ : LftCtx} {α β : Option Lifetime} (h : BC.LftLe Γ β α) :
    BC.Ctx.Le (Γ.kill β) (Γ.kill α) := by
  rw [LftCtx.toLftCtx_kill, LftCtx.toLftCtx_kill]
  exact BC.Ctx.Le.kill_le h

end BorrowCheck.LLBCA

end
