module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.NoHardShrBorrow
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Env.RootEndTransform.sbToSl {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ
      (Γ.killSet Alpha) Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    ∀ {π_b' : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α' : Option Lifetime} {τ' : BC.Value},
      EnvRead Ω' π_b'
        (.shrBorrow ℓ α₀ τ₀ α' τ') →
      ∃ (π_l' : Path) (vis' : Bool) (β' : Option Lifetime)
        (v_l' : Value),
        EnvRead Ω' π_l' (.shrLoan vis' ℓ β' v_l') ∧
        BC.LftLe (Γ.killSet Alpha) (some α₀) β' ∧
        ∃ U : List (Option Lifetime), (∀ u ∈ U, BC.LftLe (Γ.killSet Alpha) (some α₀) u) ∧
          Value.BoundAtLoan Ω' U (.shrLoan vis' ℓ β' v_l') ∧
          SharedSubtypeVTB.UpToSat U D Δ (Γ.killSet Alpha) (.sharedExists (some α₀)) v_l' τ₀ := by
  intro π_b' ℓ α₀ τ₀ α' τ' hborrow'
  obtain ⟨π_b, α, τ, hborrow, -, -, -, -⟩ :=
    h.sharedBorrowOrigin hborrow'
  obtain ⟨π_l, vis_l, β, v_l, hloan, hα₀β, U, hαU, hU, hup⟩ :=
    hwf.sbToSl hborrow
  have hα₀Live :
      BC.LftLive (Γ.killSet Alpha) α₀ :=
    hnosb hborrow
  have husable :
      UsableSharedLifetime (Γ.killSet Alpha) β :=
    ⟨α₀, hα₀Live, hα₀β⟩
  obtain ⟨π_l', vis_l', γ, v_l', hloan', -, -, hβγ, hvt, -⟩ :=
    h.sharedLoanTarget hloan husable
  have hup' := hvt.upToSat hαU hU.toBoundAt.boundsVisible hup
  obtain ⟨x, u₀, hu₀, hx, hU'⟩ : ∃ x u₀, u₀ ∈ U ∧ BC.LftLe (Γ.killSet Alpha) u₀ x ∧
      Value.BoundAtLoan Ω' (x :: U) (.shrLoan vis_l' ℓ γ v_l') := by
    -- TODO(exadt-w1): the bounds of a shared loan's content along a root end transform:
    -- `Value.BoundAt Ω U v_l` relocated to `Ω'` (the bounding shared loan, of a lifetime above
    -- `α₀` hence usable, is kept with a larger lifetime `x`, `sharedLoanTarget`, and the logical
    -- read from its content to `v_l` is transported along the transform to one to `v_l'`).
    sorry
  exact ⟨π_l', vis_l', γ, v_l', hloan', .trans hα₀β hβγ, x :: U,
    lftLe_bounds_cons hαU hu₀ hx, hU', hup'.addBound hu₀ hx⟩

/-- A root end-transform preserves well-formedness when its physical symbolic
    reads and conditional headers originate in the source environment.
    Symbolic-literal transparency may change; conditional payloads
    and alternatives may change. These premises exclude the independently
    refuted literal-to-conflicting-symbol transform without changing EndTransform. -/
theorem Env.RootEndTransform.wellFormed {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ
      (Γ.killSet Alpha) Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hsymbols : ∀ {π s vis lv}, EnvRead Ω' π (.lit (some (s, vis)) lv) →
      ∃ ρ vis₀ lv₀, EnvRead Ω ρ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit)
    (hconditionals : ∀ {π s b v τ_i_0 τ}, EnvRead Ω' π (.ifThenElse s b v τ_i_0 τ) →
      ∃ ρ v₀ τ₀_i_0 τ₀, EnvRead Ω ρ (.ifThenElse s b v₀ τ₀_i_0 τ₀)) :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true := by
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMb := h.mlToMb hwf
    mbToMl := h.mbToMl hwf
    cmlToCmb := h.cmlToCmb hwf
    cmbToCml := h.cmbToCml hwf
    rlToRb := h.rlToRb hwf
    rbToRl := h.rbToRl hwf
    crlToCrb := h.crlToCrb hwf
    crbToCrl := h.crbToCrl hwf
    cmbContent := h.cmbContent hwf
    crlContent := h.crlContent hwf
    loanUnique := h.loanUnique hwf
    borrowUnique := h.borrowUnique hwf
    sbToSl := h.sbToSl hwf hnosb
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_
    conditionalAgreement := ?_ }
  · intro p hp
    rw [h.output] at hp
    rcases Env.mem_bindings_update Ω changed target p hp with hp | ⟨he, old, hm, hl⟩
    · exact hwf.bindingsWf p hp
    · rw [he]
      exact h.transform.targetWf
  · intro π π' s vis vis' lv lv' hr hr'
    obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := hsymbols hr
    obtain ⟨ρ', vis₁, lv₁, hs', he'⟩ := hsymbols hr'
    exact he.trans ((hwf.symbolicAgreement hs hs').trans he'.symm)
  · intro π π' s vis lv b v τ_i_0 τ hr hr'
    obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := hsymbols hr
    obtain ⟨ρ', v₀, τ₀_i_0, τ₀, hs'⟩ := hconditionals hr'
    exact he.trans (hwf.symbolicConditionalAgreement hs hs')
  · intro π π' s b b' v v' τ_i_0 τ τ'_i_0 τ' hr hr'
    obtain ⟨ρ, v₀, τ₀_i_0, τ₀, hs⟩ := hconditionals hr
    obtain ⟨ρ', v₁, τ₁_i_0, τ₁, hs'⟩ := hconditionals hr'
    exact hwf.conditionalAgreement hs hs'

private theorem Env.RootEndTransform.sourceRootMutBorrowUnique {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω) :
    source.MutBorrowUnique := by
  intro Q Q' ℓ α₀ α'₀ α α' τ_p_0 τ'_p_0 τ_p τ'_p
      current current' hread hread'
  have hpath :=
    hwf.mbUnique
      (EnvRead.base
        (π := ⟨changed, Q⟩)
        h.sourceLookup hread)
      (EnvRead.base
        (π := ⟨changed, Q'⟩)
        h.sourceLookup hread')
  injection hpath

theorem Env.RootEndTransform.noHardShrBorrow {Δ : TyVarCtx}
    {Γ Γ' : LftCtx}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hnosb : Ω.NoHardShrBorrow Γ') :
    Ω'.NoHardShrBorrow Γ' := by
  intro π ℓ α₀ τ₀ α τ hread
  obtain ⟨π₀, β, σ, hsource, hpos,
      hbranches, hle, hsub⟩ :=
    h.sharedBorrowOrigin hread
  exact hnosb hsource

end BorrowCheck.LLBCA

end
