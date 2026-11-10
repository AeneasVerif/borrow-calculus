module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.Ncd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.KillStepBound

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # EST below a typed container (v17.1 lemma 18)

The chain lemma (`reports/bc3-assess-typedcontainer.md` §2.3): in `Γ^Ω` the only constraints with
a hidden shorter side are anchor pairs, whose longer side is hidden, so a hidden lifetime below
`α₀` is `α₀` or lies in its anchor chain. -/

/-- Upward from a hidden lifetime, `Γ^Ω` only follows anchor pairs. -/
theorem Env.hctx_lftLe_hidden_up {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {u w : Option Lifetime}
    (h : BC.LftLe (Env.hctx Γ Ω) u w) :
    ∀ b, u = some b → b ∈ Ω.hidden →
      w = some b ∨ ∃ z, w = some z ∧ z ∈ Ω.hidden ∧ Relation.TransGen (Env.ChainStep Ω) b z := by
  induction h with
  | refl heq => intro b hb _; subst heq; exact .inl hb
  | @assum a c hc =>
      intro b hb hbh
      cases hb
      rcases Finset.mem_union.mp hc with hc | hc
      · exfalso
        have : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hbh, by
            simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
              Finset.mem_image]
            exact .inr (.inl ⟨_, hc, rfl⟩)⟩
        rw [hhw] at this; simp at this
      · obtain ⟨hc, -⟩ := Finset.mem_filter.mp hc
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
        obtain ⟨hpa, hη⟩ := List.mem_filter.mp hp
        have hη : p.2 ∈ Ω.hidden := of_decide_eq_true hη
        obtain ⟨p1, p2⟩ := p
        simp only [BC.LftConstraint.mk.injEq] at hpe
        obtain ⟨rfl, rfl⟩ := hpe
        exact .inr ⟨p2, rfl, hη, .single ⟨hpa, hbh⟩⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      intro b hb hbh
      rcases ih₁ b hb hbh with hm | ⟨z, hz, hzh, hbz⟩
      · exact ih₂ b hm hbh
      · rcases ih₂ z hz hzh with hw | ⟨z', hz', hz'h, hzz'⟩
        · exact .inr ⟨z, hw, hzh, hbz⟩
        · exact .inr ⟨z', hz', hz'h, hbz.trans hzz'⟩
  | deadLe hd =>
      intro b hb hbh
      subst hb
      exact absurd hd (Env.hctx_not_dead_of_hidden hbh)

open Classical in
/-- **The chain lemma** (v17.1 lemma 18): a hidden lifetime `b ≤ α₀` in `Γ^Ω` is `α₀` or lies in
    the anchor chain of `α₀`. -/
theorem Env.hctx_lftLe_hidden_chain {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {b α₀ : Lifetime}
    (h : BC.LftLe (Env.hctx Γ Ω) (some b) (some α₀)) (hb : b ∈ Ω.hidden) :
    b = α₀ ∨ b ∈ Env.chain Ω α₀ := by
  rcases Env.hctx_lftLe_hidden_up hhw h b rfl hb with h₁ | ⟨z, hz, -, hbz⟩
  · exact .inl (Option.some.inj h₁).symm
  · cases hz
    exact .inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, hbz⟩)

/-- **EST below a typed container (the container walk, v17.1 lemma 18).** A mutable borrow read
    at a visible path `R` of a node `x` whose BC view is below a bound `σ` (the container's stored
    type, or the BC typing of a binding) that satisfies (KS) at every component (`hdeep`: the
    "Hyp" of the evidence, E1 BC `endable`, E2 `endable_source(latest)`): the borrow has its
    kill-step at its current lifetime, or a live lifetime `b ≤ α` of the bound is above it
    (then Lemma P or the chain lemma), or the descent meets a cover (E3: a `⊥` /
    forgettable holder, then `Value.killStep_of_forgettableBound`). -/
theorem Env.estBelow {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : BC.LftCtx}
    {Α : BC.LftSet} {x : Value} {σ : BC.Value} {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hs : BC.SubtypeTF D Δ.toBC Γ Α x.toBC σ)
    (hdeep : ∀ σ', Relation.ReflTransGen (BC.Value.BoundStep D) σ' σ →
      BC.Value.KSDead D Δ.toBC Γ σ')
    (hr : Read x R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hv : x.VisibleAlong R)
    (hwM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC) :
    HasType D Δ (Γ.kill α) ∅ w τ_p ∨
      (∃ b : Option Lifetime, ¬ BC.LftDead Γ b ∧ BC.LftGe Γ α b) ∨
      ∃ R₁ y, Read x R₁ y ∧ Value.DescendCover D Δ.toBC Γ y := by
  rcases SubtypeTF.descendRead hs hr hv with ⟨Α', σ', hs', hstep⟩ | hcov
  · simp only [Value.toBC] at hs' hwM
    rcases BC.SubtypeTF.killStep_or_live hD hwM σ' hs' (hdeep σ' hstep) with hk | hl
    · exact .inl (by unfold HasType; exact hk)
    · exact .inr (.inl hl)
  · exact .inr (.inr hcov)

end BorrowCheck.LLBCA

end
