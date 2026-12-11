module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXExpand
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedBasic

/-!
# `outer_unexposed` across the symbolic expansion (round m248B)

The member twin of `Env.TrackedUncrossableX.expandFn_m23` (m238I's R2, "switch / expand"): an
exposed borrow of the expansion is the expansion of a borrow read at `Value.backProjs`, with the
same lifetimes, exposed before (`Value.ExposedMB.of_expandFn_m23`); the expansion keeps the anchor
pairs, hence the member lifetimes (`Env.prot_expandFn_m18`, `Env.frz_expandFn_m18`). Used by
`symbolic_switch_branch_state` (`Switch/SymbolicBranch.lean`) for the field `outerUnexposed` of
the producer `Env.SimInvariant.expandFn`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **`outer_unexposed` across a symbolic expansion** whose guards on `s` agree with `c`. -/
theorem Env.MembersUnexposed_m210C.expandFn_m248B {Γ : BC.LftCtx} {Ω : Env}
    (s : SymbolicId) (c : Bool) (hD : D.WellFormed) (hg : Ω.GuardsAgree s c)
    (h : Env.MembersUnexposed_m210C D Γ Ω) :
    Env.MembersUnexposed_m210C D Γ (Ω.expandFn s c) := by
  have hM : Env.memLfts_m210C Γ (Ω.expandFn s c) = Env.memLfts_m210C Γ Ω := by
    simp only [Env.memLfts_m210C, Env.prot_expandFn_m18, Env.frz_expandFn_m18]
  intro d π x root' ℓ α₀ α τ₁ τ₂ w' ho hb hr htr hx
  rw [hM] at htr
  rw [Call.Env.iterate_outFrames_expandFn] at ho hb
  have ho' : ∀ P, (Env.outFrames^[d] Ω).OutsideCurFrame ⟨π.pos, P⟩ := by
    intro P
    unfold Env.OutsideCurFrame at ho ⊢
    rw [Env.expand_curFrame, Env.expand_bindings, List.length_map] at ho
    exact ho
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b, root⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hgr : root.GuardsAgree s c := by
    intro P b' w τ_i_0 τ hite
    have hv' := hv
    rw [Env.iterate_outFrames_getElem?] at hv'
    have hl : Ω.lookup (Call.Env.outOffset d Ω + π.pos) = some root := by
      simp [Env.lookup, hv']
    exact hg (π := ⟨Call.Env.outOffset d Ω + π.pos, P⟩) (.base hl hite)
  obtain ⟨y, hy, hEy, hgy⟩ := Value.read_back_expandFn s c root π.projs hr
  obtain ⟨τ₁', τ₂', w, rfl, -⟩ := Value.mutBorrow_of_expandFn hgy hEy
  exact h d ⟨π.pos, root.backProjs s π.projs⟩ x root ℓ α₀ α τ₁' τ₂' w (ho' _) hv hy htr
    (hx.of_expandFn_m23 hD hr hgr)

end BorrowCheck.LLBCA

end
