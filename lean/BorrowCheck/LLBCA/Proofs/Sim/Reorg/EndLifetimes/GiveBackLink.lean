module

public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedPolarity

@[expose] public section

/-! The give-back links of the ending (spec § 4.3, obligation **E-1**): every give-back of the
    schedule is read at `±` from its producers, except the one isolated below. -/

namespace BorrowCheck.LLBCA

/-- **PN-TODO(E-1-forget)**: the give-back of a dead mutable borrow whose only evidence is its
    mixed forgettability at `∘` (`ForgettableMixed-MutableBorrow`, read in `kill(Γ, β)` at `∘`)
    as a link at `±Γ`, as `endable_dying` (RC-12 item 4) requires. The schedule obtains every
    other give-back payload at `±` (BC's `endable` premises by P-mono, the `±` typings of the
    hidden contents, the `±` links of the invariant); this one is reached only when the
    endable evidence of a dying head runs through a *forgettable* value: an anonymous binding
    (`anon_droppable`, LLBCα `Forgettable`), the content of a non-reserved reserved loan, of a
    cyclic reserved loan or of a virtual mutable loan (`wf_value`'s forgettability conjuncts).
    LLBCα's `Forgettable` reads its BC-type premises in `ForgettableGhost` (at `∘`) and
    `Forgettable-MutableBorrow` its give-back at `∘`, so only `τ_c ≤ τ_p` at `∘` follows, and
    `∘ ⇒ ±` is false in general (it is the protection of `-FnPtr-Neg-Kill`). Missing: a `±`
    reading of these forgettability premises (rule change, owner decision), or `±` producers
    for the borrows below forgettable values in the invariant. -/
theorem ForgettableMixed.giveBackPm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {β : Option BC.LftVar} {τ_p τ_c : BC.Value}
    (h : ForgettableGhost D Δ Γ Α inside (.mutBorrow β τ_p τ_c))
    (hd : BC.LftDead Γ.toLftCtx (BC.LftVar.toFree? β)) :
    SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_c τ_p := by
  -- PN-TODO(E-1-forget): see the docstring.
  sorry

end BorrowCheck.LLBCA

end
