module

public import BorrowCheck.LLBCA.ExtSubtyping
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Collapse
public import BorrowCheck.LLBCA.Proofs.HiddenLists

@[expose] public section

/-!
# Transport of extended subtyping (kill-steps of LLBCα forgettability)

The kill-steps of Forgettable-MutableBorrow, Forgettable-ReservedLoan and of the
MB/RL clauses of `endable_dying` are a plain step `toBC(v_c) ≤ τ_c` followed by an
extended-subtyping derivation `τ_c ≤_ext τ_p` in a hide-only context
`⟨kill(Γ, β^?), H, ∅, ∅⟩` with `H ⊆ lists(v_c)` (`doc/Proofs/llbca.typ`). The LLBCα proofs
transport the extended step along the same context changes as the plain kill-steps
(`selfref-llbca-design.md`, obligation O7).
-/

namespace BorrowCheck.LLBCA

/-- The extended step of a kill-step (Forgettable-MutableBorrow, -ReservedLoan) is
    monotone in the lifetime context, for the context weakening `Ctx.Le`, when the
    lists of the content are unconstrained in the target context and do not contain
    the killed lifetime `β^?` (`ExtSubtype.mono_of`). -/
theorem Value.ListsUnconstrained.extSubtype_kill_mono {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ' : BC.LftCtx} {v : Value} {β : Option Lifetime} {Α : BC.LftSet}
    {m : BC.SubtypeMode} {τ τ' : BC.Value} {H : Finset Lifetime}
    (hle : BC.Ctx.Le Γ Γ') (hU : v.ListsUnconstrained Γ') (hnl : Value.NotInHiddenLists β v)
    (hHl : H ⊆ v.hiddenLists)
    (h : ExtSubtype .permissive D Δ ⟨Γ.kill β, H, ∅, ∅⟩ Α m τ τ') :
    ExtSubtype .permissive D Δ ⟨Γ'.kill β, H, ∅, ∅⟩ Α m τ τ' := by
  refine ExtSubtype.mono_of (hle.kill β) (fun x hx => ?_) (fun x hx _ => ?_) h
  · rw [Finset.union_empty] at hx
    exact Finset.mem_union_left _ (hU.mem_kill_lifetimes hle hnl (hHl hx))
  · rw [Finset.union_empty] at hx
    exact hU.kill hnl x (hHl hx)

end BorrowCheck.LLBCA

end
