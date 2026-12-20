module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FrzPersistSteps

/-!
# `Env.PmbAnchorsHidden` along every reorganization step

Proof-only (`reports/bc3-hcs-design-v17.md` R27.7 §2.4 item 4, R27.9 §4). Assembles the per-step
lemmas of `PmbAnchorsHiddenSteps.lean` and `PmbAnchorsHiddenRename.lean`
(`DirectReorg.pmbAnchorsHidden`). Reorg-PinDeadMutableBorrow takes an explicit hypothesis: the
pinned path has no bottom (`hpin`; the simulation pins along `Value.PinAlong`,
`Value.PinAlong.bot_not_mem`).

Reorg-EndLifetimes is not discharged here: `hidden_wf_end` is kept only by the steps that keep the
contained fold anchors, which callers establish step by step along the trace actually taken, from
the invariant of the current state. The assembled lemma therefore returns an End step with its
trace exposed, and callers close it with `Env.PmbAnchorsHidden.reorgEndLifetimes` (each step of the
trace paired with `hidden_wf_end` at its source) or `.reorgEndLifetimes_contained` (steps drawn from
a relation keeping the contained anchors), whose single steps are
`Env.PmbAnchorsHidden.reorgEndStep`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

private theorem pmbAnchorsHidden_of_live_sub {Γ₁ Γ₂ : BC.LftCtx} {Ω₁ Ω₂ : Env}
    (h : Env.PmbAnchorsHidden Γ₁ Ω₁)
    (helems : Ω₂.elems = Ω₁.elems)
    (hlive : Γ₂.live ⊆ Γ₁.live) :
    Env.PmbAnchorsHidden Γ₂ Ω₂ := by
  have hhd : ∀ ζ : Option Lifetime,
      BC.LftDead (Env.hctx Γ₁ Ω₁) ζ → BC.LftDead (Env.hctx Γ₂ Ω₂) ζ := by
    intro ζ hd
    cases hd with
    | emptyDead he => exact .emptyDead he
    | dead he hn =>
        exact .dead he fun hl => hn (by
          rw [Env.hctx_live_mem_iff] at hl ⊢
          rcases hl with hl | hl
          · exact .inl (hlive hl)
          · exact .inr (by simpa only [Env.hidden, Env.bindings, helems] using hl))
  intro π ℓ α₀ β τ_p_0 τ_p τ_c v_c hr hnd
  have hr₁ : EnvRead Ω₁ π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) := by
    cases hr with
    | base hl hrd =>
        exact .base (by simpa only [Env.lookup, Env.bindings, helems] using hl) hrd
  have hnd₁ : ¬ BC.LftDead (Env.hctx Γ₁ Ω₁) (some α₀) := fun hd => hnd (hhd _ hd)
  exact Value.AnchorsDead.mono hhd (h π ℓ α₀ β τ_p_0 τ_p τ_c v_c hr₁ hnd₁)

/-- **Every reorganization step other than Reorg-EndLifetimes keeps `Env.PmbAnchorsHidden`**, under
    valid lifetimes and `hidden_wf`, given that a pin goes along a bottom-free path (`hpin`). A
    Reorg-EndLifetimes step is returned in the right disjunct with its `ReorgEnd` phase and closing
    judgement; the caller closes it with `Env.PmbAnchorsHidden.reorgEndLifetimes` (or
    `.reorgEndLifetimes_contained`) from containment along that trace. -/
theorem DirectReorg.pmbAnchorsHidden {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (hstep : DirectReorg D Δ Γ Ω Γ' Ω') (h : Env.PmbAnchorsHidden Γ Ω)
    (hval : Env.AllValidLifetimes Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hpin : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) →
      EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω' →
      PathElem.bot ∉ π.projs) :
    Env.PmbAnchorsHidden Γ' Ω' ∨
      ∃ (Α : Finset Lifetime) (Ω_e : Env), Γ' = Γ.kill Α ∧
        ReorgEnd D Δ (Env.hctx (Γ.kill Α) Ω) Ω Ω_e ∧
        Env.EndLifetimes D (Γ.kill Α) Ω_e Ω' := by
  cases hstep with
  | equiv _ _ hΩ => exact .inl (h.of_valid hval (by rw [hΩ]))
  | freshLifetime _ _ hΩ => exact .inl (h.of_valid hval (by rw [hΩ]))
  | addConstraint _ _ _ hΩ => exact .inl (h.of_valid hval (by rw [hΩ]))
  | @collapseLifetimes σ _ _ _ _ _ _ _ _ _ hΩ =>
      subst hΩ
      exact .inl <| h.substLifetimes σ hval
  | @substLifetimes σ _ _ _ hΩ =>
      subst hΩ
      exact .inl <| h.substLifetimes σ hval
  | subtype hΓ hs _ =>
      subst hΓ
      exact .inl <| h.envSubtype hs
  | enlargeCyclicSets he hΓ =>
      subst hΓ
      exact .inl <| h.enlargeCyclicSets he
  | endLifetimes _ _ hΓ hre _ _ hend => exact .inr ⟨_, _, hΓ, hre, hend⟩
  | freshSymbolic _ hp _ hw hΓ =>
      subst hΓ
      exact .inl <| h.freshSymbolic hp.read_at_output hw
  | addIfThenElseTrue _ hp' _ _ _ hw hΓ =>
      subst hΓ
      exact .inl <| h.addIfThenElse hp'.read_at_output hw
  | addIfThenElseFalse _ hp' _ _ _ hw hΓ =>
      subst hΓ
      exact .inl <| h.addIfThenElse hp'.read_at_output hw
  | fold hp hf hγ _ _ _ hw _ hΩ hΓ =>
      subst hΩ hΓ
      exact .inl <| pmbAnchorsHidden_of_live_sub (h.fold hp.read_at_output hf hγ hw) rfl subset_rfl
  | unfold hp _ _ _ _ hρ _ _ hw hΩ =>
      subst hρ hΩ
      exact .inl <| pmbAnchorsHidden_of_live_sub (h.unfold hval hp.read_at_output hw) rfl subset_rfl
  | forgetMutBorrow hp hlenPi hlenγ hH hlenv hlenu hlenu' h0 hsteps hne _ hlive _ _ _ _ hw _ hΩ hΓ =>
      subst hΓ hH hΩ
      refine .inl <| pmbAnchorsHidden_of_live_sub
        (h.forgetMutBorrow hp.read_at_output
          (ForgetSteps.of_rule hlenPi hlenγ hlenv hlenu hlenu' h0 hsteps hne) hlive hw)
        rfl ?_
      classical
      unfold BC.LftCtx.extendConstraints
      rw [BC.LftCtx.extend_eq_killSet]
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).1
      simpa [BC.LftCtx.extendPre] using hx'
  | @renameHidden ρ _ _ _ hΓ hΩ =>
      subst hΓ hΩ
      exact .inl <| h.rename ρ hval
  | endDeadShrBorrow hr hw hΓ =>
      subst hΓ
      exact .inl <| h.endDeadShrBorrow hr hw
  | pinDeadMutBorrow hr _ hw hΓ =>
      subst hΓ
      exact .inl <| h.pinDeadMutBorrow hhw hr hw (hpin hr hw)

end BorrowCheck.LLBCA

end
