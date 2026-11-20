module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreLanding
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedBasic

/-!
# `outer_unexposed` across a layout restore (round m258B)

The exposure twin of the landing transports of `LayoutRestoreLanding.lean` (round m227A): every
binding of the target is its relaid value (`Value.eraseTypes` equal, `Value.PathLE` from the
source), so an exposed mutable borrow of the target is one of the source at the same path, with
the same initial lifetime and view: the folded spines and the activated content transport across
the erasure (`Value.FoldedSpineAlong.eraseRel_m227A`, `Value.InArlArbContent.eraseRel_m227A`),
deep-below-`⊥` across the layout (`Value.BelowBotD.layout_m227A`, through the walk skeleton
`BC.Ty.walkSkel_m227A`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The exposure pulls back across a layout restore.** -/
theorem Value.ExposedMB.layout_m258B {v v' : Value} (hew : v'.eraseTypes = v.eraseTypes)
    (hpl : Value.PathLE D v v') {S : PathElems} (h : v'.ExposedMB D S) : v.ExposedMB D S := by
  have hrel : v.EraseRel v' := .inr hew.symm
  obtain ⟨hs, hb, ha⟩ := h
  exact ⟨Value.FoldedSpineAlong.eraseRel_m227A S hrel.symm hs,
    fun hb₀ => hb (hb₀.layout_m227A hew hpl), fun ha₀ => ha (ha₀.eraseRel_m227A hrel)⟩

/-- **`outer_unexposed` across a layout restore of every binding** (round m258B; the field of
    `Call.Env.restoreCallerLayout`'s target): the member lifetimes do not grow (`hM`), the frame
    offsets are kept (`hcur`), and every binding is its relaid value (`hlay`, as for
    `Env.LoansLandedOuter.layout_m227A`). -/
theorem Env.MembersUnexposed_m210C.layout_m258B {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hM : Env.memLfts_m210C Γ Ω' ⊆ Env.memLfts_m210C Γ Ω)
    (hlay : ∀ (i : Nat) (b : BC.Binder) (v' : Value), Ω'.bindings[i]? = some (b, v') →
      ∃ v, Ω.bindings[i]? = some (b, v) ∧ v'.eraseTypes = v.eraseTypes ∧ Value.PathLE D v v') :
    Env.MembersUnexposed_m210C D Γ Ω' := by
  intro k π x r ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx
  cases k with
  | succ k =>
      rcases htr with ⟨h₀, -⟩ | ⟨a, -, h₁, -⟩
      · simp [Env.famAt0_m210C] at h₀
      · simp [Env.famAt0_m210C] at h₁
  | zero =>
      have ho₀ : Ω.OutsideCurFrame π := by
        have h' : Ω'.curFrame.bindings.length ≤ π.pos := ho
        change Ω.curFrame.bindings.length ≤ π.pos
        rwa [hcur] at h'
      obtain ⟨v, hb₀, hew, hpl⟩ := hlay π.pos _ r hb
      obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes (.inr hew.symm : v.EraseRel r) hr
      obtain ⟨p₀', p', c', rfl, -⟩ : ∃ p₀' p' c', u = .mutBorrow ℓ α₀ α p₀' p' c' ∧
          c'.eraseTypes = w.eraseTypes := by
        rcases huu with rfl | he
        · exact ⟨τ_p_0, τ_p, w, rfl, rfl⟩
        · simp only [Value.eraseTypes] at he
          exact Value.eraseTypes_eq_mutBorrow_m227A he
      refine h 0 π x v ℓ α₀ α p₀' p' c' ho₀ hb₀ hu ?_ (hx.layout_m258B hew hpl)
      rcases htr with ⟨h₀, -⟩ | ⟨a, ha, h₁, -⟩
      · exact .inl ⟨by simpa [Env.famAt0_m210C] using hM (by simpa [Env.famAt0_m210C] using h₀),
          by simp⟩
      · exact .inr ⟨a, ha, by simpa [Env.famAt0_m210C] using hM (by
          simpa [Env.famAt0_m210C] using h₁), by simp⟩

end BorrowCheck.LLBCA

end
