module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.MovingKitM9

/-!
# Members below a forgettability source (round m20, origin (c))

A mutable borrow read in a well-formed value below a forgettability source (a `⊥` holding a value,
a dead borrow keeping its content, a virtual mutable loan, a cyclic reserved loan, a
no-longer-reserved loan), along forgettability steps from the source's content, has its kill-form
(`Value.forgetSourceMember_killForm_m20`): local well-formedness makes the content forgettable
(`Value.WellFormed.forgetSource`), forgettability descends along the steps
(`Forgettable.forgetAlong_m10`), and Forgettable-MutableBorrow is the kill-form. This is the
kill-form of the moving rest's new members of origin (c) (`Value.ForgetBlockedAlong` of the written
value), given the written value's well-formedness at the step target. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A member below a forgettability source has its kill-form** (m20). -/
theorem Value.forgetSourceMember_killForm_m20 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed) {root : Value} {Α : BC.LftSet} (hrwf : root.WellFormed D Δ Ξ Α true)
    (hlive : ∀ {P : PathElems} {c : Value}, Read root P c → ∀ η ∈ c.hidden, η ∈ Ξ.live)
    {Q : PathElems} {e : PathElem} {R : PathElems} {y c : Value} (hry : Read root Q y)
    (hsrc : y.forgetSourceAt e = some c) (hfa : c.ForgetAlong R) {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : Read root (Q ++ e :: R) (.mutBorrow ℓ β₀ β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  obtain ⟨y', hy', hyr⟩ := Read.split hr
  cases Read.det hry hy'
  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hyr
  rw [Value.childAt_of_forgetSourceAt hsrc] at hd
  cases hd
  have hywf := hrwf.read_at hry
  obtain ⟨Α', inside, hfc⟩ := hywf.forgetSource hsrc
  have hy1 : Read y [e] c :=
    Read.cons_iff.mpr ⟨c, Value.childAt_of_forgetSourceAt hsrc, .base rfl rfl⟩
  have hrc : Read root (Q ++ [e]) c := hry.append hy1
  obtain ⟨⟨Α'', inside', hf⟩, -⟩ :=
    Forgettable.forgetAlong_m10 hD hfc (hrwf.read_at hrc) (hlive hrc) hfa hdr
  cases hf with
  | mutBorrow hv hsub _ =>
      cases hv
      exact hsub
  | _ => simp_all

end BorrowCheck.LLBCA

end
