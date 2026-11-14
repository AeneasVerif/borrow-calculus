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

/-- **Every reorganization step other than Reorg-EndLifetimes keeps `Env.PmbAnchorsHidden`**, under
    valid lifetimes and `hidden_wf`, given that a pin goes along a bottom-free path (`hpin`). A
    Reorg-EndLifetimes step is returned in the right disjunct with its `ReorgEnd` phase and closing
    judgement; the caller closes it with `Env.PmbAnchorsHidden.reorgEndLifetimes` (or
    `.reorgEndLifetimes_contained`) from containment along that trace. -/
theorem DirectReorg.pmbAnchorsHidden {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (hstep : DirectReorg D Δ Γ Ω Γ' Ω') (h : Env.PmbAnchorsHidden Γ Ω)
    (hval : Env.AllValidLifetimes Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hpin : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) →
      EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω' →
      PathElem.bot ∉ π.projs) :
    Env.PmbAnchorsHidden Γ' Ω' ∨
      ∃ (Α : Finset Lifetime) (Ω_e : Env), Γ' = Γ.killSet Α ∧
        ReorgEnd D Δ (Env.hctx (Γ.killSet Α) Ω) Ω Ω_e ∧
        Env.EndLifetimes D (Γ.killSet Α) Ω_e Ω' := by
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
  | fold hp hf hγ _ _ hw hΓ =>
      subst hΓ
      exact .inl <| h.fold hp.read_at_output hf hγ hw
  | unfold hp _ _ _ _ hρ _ hw =>
      subst hρ
      exact .inl <| h.unfold hval hp.read_at_output hw
  | forgetMutBorrow hp hlenPi hlenγ hH hlenv hlenu hlenu' h0 hsteps hne _ hlive _ _ _ hw hΓ =>
      subst hΓ hH
      exact .inl <| h.forgetMutBorrow hp.read_at_output
        (ForgetSteps.of_rule hlenPi hlenγ hlenv hlenu hlenu' h0 hsteps hne) hlive hw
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
