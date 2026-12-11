module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedWriteKit248

/-!
# `outer_unexposed` across a same-head rewrite at a binding of any frame (round m248B)

Below `Reorg/RetargetOne.lean` and the fold-pass files in the import graph (it imports
`Call/Frame/TrackedUncrossableXCore.lean`, not `TrackedNotExposed.lean`): the member twin of
`Env.TrackedUnexposed.mbNone_m243A` (the fold pass's NORM: a mutable borrow's view lowered to
`none`), for the field `outerUnexposed` of `Env.SimInvariant` at the fold pass's outer moves
(m238I's R3). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **`outer_unexposed` across NORM** (round m248B): the view of a mutable borrow lowered to
    `none` at a binding of any frame; same children, spine and walk head
    (`Value.ExposedMB.write_back_same_m23`); the normalised borrow is tracked by its initial
    lifetime only. -/
theorem Env.MembersUnexposed_m210C.mbNone_m248B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Env.MembersUnexposed_m210C D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out)
    (hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ (Ω.update i out) := by
  refine h.update_m248B hget (fun _ _ S ℓ' a₀ a τ₁ τ₂ w' hrr hx => ?_)
    (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA)
  obtain ⟨α₁, w₀, hr₀, hα⟩ := Write.mutBorrow_read_back_same hr hw
    (fun e => Value.childAt_mutBorrow_view e)
    (fun _ _ _ _ _ _ he => by
      simp only [Value.mutBorrow.injEq] at he
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := he
      exact ⟨α, rfl⟩) hrr
  refine ⟨S, α₁, τ₁, τ₂, w₀, hr₀, ?_, hx.write_back_same_m23 hr hw (fun Y hY => ?_)
    Value.walkHeadEq_mutBorrow_tuD
    (Value.AnchorHeadEqTuD.of_not_tuD (fun _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he))⟩
  · rcases hα with rfl | rfl
    · exact .inr rfl
    · have h₁ := Read.det hw.readback hrr
      simp only [Value.mutBorrow.injEq] at h₁
      obtain ⟨-, -, rfl, -⟩ := h₁
      exact .inl rfl
  · cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y =>
        cases e with
        | deref => simpa [Value.FoldedSpineAlong] using hY
        | _ => simp [Value.FoldedSpineAlong] at hY

end BorrowCheck.LLBCA

end
