module

public import BorrowCheck.BC.Proofs.Tactics.WP
public import BorrowCheck.BC.Proofs.Tactics.LftDecide

@[expose] public section

/-!
# Joins

A `switch`, `if` or `match` whose branches end in the same state: every branch
that terminates normally reorganizes its final state into the *join*
`(Γ_j, Ω_j)` (the reorganization of `Eval-Block-Empty`), so that the rest of the
block is evaluated once, from the join. Loop invariants are joins too.
-/

namespace BorrowCheck.BC.Tactics

open BorrowCheck.BC

/-- The postcondition of a branch rejoining `(Γ_j, Ω_j)`: a normal outcome is
    exactly the join, any other outcome satisfies `Q`. -/
def JoinPost (Γ_j : LftCtx) (Ω_j : Env) (Q : Outcome → Prop) : Outcome → Prop
  | .state r Γ Ω => if r = .unit then Γ = Γ_j ∧ Ω = Ω_j else Q (.state r Γ Ω)

theorem JoinPost.unit {Γ_j Γ : LftCtx} {Ω_j Ω : Env} {Q : Outcome → Prop}
    (hΓ : Γ = Γ_j) (hΩ : Ω = Ω_j) : JoinPost Γ_j Ω_j Q (.state .unit Γ Ω) := by
  simp only [JoinPost, if_pos]
  exact ⟨hΓ, hΩ⟩

theorem JoinPost.of_ne_unit {Γ_j Γ : LftCtx} {Ω_j Ω : Env} {Q : Outcome → Prop}
    {r : Result} (hr : r ≠ .unit) :
    JoinPost Γ_j Ω_j Q (.state r Γ Ω) = Q (.state r Γ Ω) := by
  simp [JoinPost, hr]

theorem wpStmt_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {s : Statement}
    {Q Q' : Outcome → Prop} (h : WPStmt D Δ Γ Ω s Q) (hQ : ∀ o, Q o → Q' o) :
    WPStmt D Δ Γ Ω s Q' := by
  obtain ⟨Out, hev, hall⟩ := h
  exact ⟨Out, hev, fun o ho => hQ o (hall o ho)⟩

/-- Evaluate the statement `s` with a join: its branches rejoin `(Γ_j, Ω_j)`, from
    which the rest of the block is evaluated once. -/
theorem wpBlock_join {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ_j : LftCtx} {Ω Ω_j : Env}
    {s : Statement} {b : Block} {Q : Outcome → Prop}
    (hs : WPStmt D Δ Γ Ω s (JoinPost Γ_j Ω_j Q))
    (hrest : WPBlock D Δ Γ_j Ω_j b Q) :
    WPBlock D Δ Γ Ω (s :: b) Q := by
  refine wpBlock_cons Relation.ReflTransGen.refl (wpStmt_mono hs ?_)
  intro o ho
  obtain ⟨r, Γ', Ω'⟩ := o
  by_cases hr : r = .unit
  · subst hr
    simp only [JoinPost, if_pos] at ho
    obtain ⟨hΓ, hΩ⟩ := ho
    subst hΓ hΩ
    rw [SeqPost.unit]
    exact hrest
  · rw [JoinPost.of_ne_unit hr] at ho
    rw [SeqPost.of_ne_unit hr]
    exact ho

/-! ### Inclusion of lifetime contexts, decided -/

/-- `Γ ≤ Γ'` when they have the same live lifetimes, `Γ'` has more frozen
    lifetimes, and every constraint of `Γ` holds in `Γ'`. -/
theorem lftCtx_le_of_lftLeB {Γ Γ' : LftCtx} (hlive : Γ.live = Γ'.live)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hcs : ∀ c ∈ Γ.constraints, lftLeB Γ' (some c.shorter) (some c.longer) = true) :
    Γ.Le Γ' := by
  refine ⟨fun α h => ?_, fun α h => hfrozen h, fun α β h => ?_⟩
  · simp only [LftLive] at h ⊢
    exact hlive ▸ h
  · induction h with
    | refl heq => exact LftLe.refl heq
    | assum hc => exact (lftLe_iff_lftLeB _ _ _).mpr (hcs _ hc)
    | trans _ _ ih₁ ih₂ => exact LftLe.trans ih₁ ih₂
    | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | mem hn => exact LftDead.mem (hlive ▸ hn)
      | empty => exact LftDead.empty

end BorrowCheck.BC.Tactics

end
