module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyEndable

@[expose] public section

namespace BorrowCheck.LLBCA.Call



private theorem not_dead_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    {α : Option Lifetime} (h : ¬ BC.LftDead Ξ α) :
    ¬ BC.LftDead Γ (α.map σ.lft) := by
  match α with
  | none => exact (h .empty).elim
  | some α =>
      have hs : BC.LftLive Ξ α := by
        by_contra hn
        exact h (.mem hn)
      intro hd
      cases hd with
      | mem hn => exact hn (hlive α hs)

private theorem endLifetime_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hdead : ∀ {α : Option Lifetime}, BC.LftDead Ξ α → BC.LftDead Γ (α.map σ.lft))
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (α : Option Lifetime) :
    (Ξ.endLft α).map σ.lft = Γ.endLft (α.map σ.lft) := by
  simp only [BC.LftCtx.endLft]
  by_cases hd : BC.LftDead Ξ α
  · rw [if_pos hd, if_pos (hdead hd), Option.map_none]
  · rw [if_neg hd, if_neg (not_dead_subst hlive hd)]

private theorem liveNonempty_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    {α : Option Lifetime} (h : BC.LftLiveNonempty Ξ α) :
    BC.LftLiveNonempty Γ (α.map σ.lft) := by
  match α, h with
  | some a, h => exact hlive a h

end BorrowCheck.LLBCA.Call

end
