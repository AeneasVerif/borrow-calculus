module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport

/-!
# Revealable positions below a `⊥`

A revealable path (`Value.RevealableAlong`) enters no `⊥`: strictly below a `⊥` no position is
revealable. Used by the FKS v2 transport across Reorg-Forget-MutableBorrow (`forget_fks2`) and
across the post-phase ⊥-wrap (`Call.wrapAt_back'`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A revealable path stops at no `⊥`: the node it reads before its next element has a
    revealable child there. -/
theorem Value.RevealableAlong.child_of_read : ∀ {v u : Value} {P₁ P₂ : PathElems} {e : PathElem},
    v.RevealableAlong (P₁ ++ e :: P₂) → Read v P₁ u → ∃ c, u.revealableChildAt e = some c
  | v, u, [], P₂, e, hv, hr => by
      obtain rfl : u = v := (Read.det hr (.base rfl rfl))
      obtain ⟨c, hc, -⟩ := Value.revealableAlong_cons.mp hv
      exact ⟨c, hc⟩
  | v, u, e₁ :: P₁, P₂, e, hv, hr => by
      obtain ⟨c, hc, hcP⟩ := Value.revealableAlong_cons.mp hv
      obtain ⟨c', hc', hc'P⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_of_revealableChildAt hc] at hc'
      obtain rfl := Option.some.inj hc'
      exact Value.RevealableAlong.child_of_read hcP hc'P

/-- Strictly below a `⊥` no position is revealable. -/
theorem Env.not_revealablePath_below_bot {E : Env} {π : Path} {c : Value} {τ_b : BC.Value}
    (hr : EnvRead E π (.bot (some c) τ_b)) (e : PathElem) (T' : PathElems) :
    ¬ E.RevealablePath (π ++ (e :: T')) := by
  rintro ⟨x, v, hv, hrv⟩
  obtain ⟨hl, hrd⟩ := hr
  change E.bindings[π.pos]? = _ at hv
  have hl' : E.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨c', hc'⟩ := Value.RevealableAlong.child_of_read (P₂ := T') hrv hrd
  simp [Value.revealableChildAt, Value.upToFoldedChildAt] at hc'

end BorrowCheck.LLBCA

end
