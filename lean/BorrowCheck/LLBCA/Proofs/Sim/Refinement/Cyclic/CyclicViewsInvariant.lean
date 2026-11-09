module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsTyping
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ReadForgettable

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Source containment and uniqueness localize the existing typed cyclic
    partner to the same complete binding. No reverse target guard is assumed. -/
theorem Env.WellFormed.cyclicPairs_of_closed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {v : Value}
    (hwf : Env.WellFormed D Δ Γ Ω) (hclosed : Env.ClosedCycles Ω)
    (hlook : Ω.lookup i = some v) : CyclicPairs D Δ (Env.hctx Γ Ω) v := by
  constructor
  · intro Pi vis ℓ Α_c α τ_f τs hr
    have hl : EnvRead Ω ⟨i, Pi⟩ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) := .base hlook hr
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, ht⟩ := hwf.cmlToCmbH hl
    obtain ⟨π_c, β', τ_p_0', τ_p', τ_c_0', τ_c', c', hc, hprefix⟩ := hclosed.1 hl
    have heq : π_c = π_b := hwf.borrowUnique hb hc rfl rfl
    subst π_c
    have hpos : π_b.pos = i := hprefix.1
    obtain ⟨j, Pb⟩ := π_b
    change j = i at hpos
    subst j
    cases hb with
    | base hblook hread =>
        have heq := Option.some.inj (hlook.symm.trans hblook)
        subst_vars
        exact ⟨Pb, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hread, ht⟩
  · intro Pi vis ℓ Α_c b₀ β f ts c hr
    have hl : EnvRead Ω ⟨i, Pi⟩ (.cyclicResLoan vis ℓ Α_c b₀ β f ts c) := .base hlook hr
    obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrbH hl
    obtain ⟨π_l, vis', β_l, f_l, ts_l, c', hl', hprefix⟩ := hclosed.2 hb
    have heq : π_l = ⟨i, Pi⟩ := hwf.loanUnique hl hl' rfl rfl
    rw [heq] at hprefix
    obtain ⟨j, Pb⟩ := π_b
    have hj : j = i := hprefix.1.symm
    subst j
    cases hb with
    | base hblook hread =>
        have heq := Option.some.inj (hlook.symm.trans hblook)
        subst_vars
        exact ⟨Pb, β_b, f_b_0, f_b, p, ts_b, hread, ht, hf⟩

private theorem pairs_envRead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hpairs : ∀ p ∈ Ω.bindings, CyclicPairs D Δ Γ p.2)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (c : Value),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧
      HasType D Δ Γ ∅ c τ_f := by
  cases hl with
  | base hlook hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
      obtain ⟨Pb, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hread, ht⟩ := (hpairs (b, _) hb).1 hr
      exact ⟨⟨π_l.pos, Pb⟩, β, τ_p_0, τ_p, τ_c_0, τ_c, c, .base hlook hread, ht⟩

private theorem pairs_reserved_envRead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hpairs : ∀ p ∈ Ω.bindings, CyclicPairs D Δ Γ p.2)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β f ts c)) :
    ∃ π_b β_b f_b_0 f_b p ts_b,
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c b₀ β_b f_b_0 f_b p ts_b) ∧
      HasType D Δ Γ ∅ c p ∧ BC.Subtype D Δ.toBC Γ ∅ f_b f := by
  cases hl with
  | base hlook hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
      obtain ⟨Pb, β_b, f_b_0, f_b, p, ts_b, hread, ht, hf⟩ := (hpairs (b, _) hb).2 hr
      exact ⟨⟨π_l.pos, Pb⟩, β_b, f_b_0, f_b, p, ts_b, .base hlook hread, ht, hf⟩

/-- Cyclic linkage preservation from target local WF, including retained-current
    forgettability, and target-local forward pair checks. -/
theorem Env.CyclicRepr.wellFormed_of_currentForget
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CyclicRepr D Δ Γ_s Ω Ω') (hΓs : BC.Ctx.Le Γ_s (Env.hctx Γ Ω))
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hbindings : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ false)
    (hpairs : ∀ p ∈ Ω'.bindings, CyclicPairs D Δ (Env.hctx Γ Ω) p.2) :
    Env.WellFormed D Δ Γ Ω' := by
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := by simp only [hW]; exact hbindings
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := by simp only [hW]; exact pairs_envRead hpairs
    cmbToCmlH := ?_
    rlToRbH := ?_
    rbToRlH := ?_
    crlToCrbH := by simp only [hW]; exact pairs_reserved_envRead hpairs
    crbToCrlH := ?_
    loanUnique := hΩ.loanUnique hwf
    borrowUnique := hΩ.borrowUnique hwf
    symbolicAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      rw [hrel.invert_back] at ho
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      rw [hrel'.invert_back] at ho'
      exact hwf.symbolicAgreement ho ho'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      rw [hrel.invert_back] at ho
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      obtain ⟨child, τ₀, he, -, hc⟩ := hrel'.invert_back
      rw [he] at ho'
      exact hwf.symbolicConditionalAgreement ho ho'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨child, τ₀, he, -, hc⟩ := hrel.invert_back
      rw [he] at ho
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      obtain ⟨child', τ₀', he', -, hc'⟩ := hrel'.invert_back
      rw [he'] at ho'
      exact hwf.conditionalAgreement ho ho'
    sbToSlH := ?_ }
  · simp only [hW]
    intro π vis ℓ α₀ α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    obtain ⟨τs₀, he, -⟩ := hrel.invert_back
    rw [he] at hl₀
    obtain ⟨π_b, β₀, β, τ_p_0, τ_p, c, hb, hpair⟩ := hwf.mlToMbH hl₀
    rcases hb with hb | ⟨τ_c, hb⟩
    · obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
      obtain ⟨d, rfl, hd⟩ := hborrow.invert
      exact ⟨π_b, β₀, β, τ_p_0, τ_p, d, Or.inl hb', hpair⟩
    · obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
      obtain ⟨d, rfl, hd⟩ := hborrow.invert
      exact ⟨π_b, β₀, β, τ_p_0, τ_p, d, Or.inr ⟨τ_c, hb'⟩, hpair⟩
  · simp only [hW]
    intro π ℓ α₀ α τ_p_0 τ_p c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨d, rfl, hd⟩ := hrel.invert_back
    obtain ⟨π_l, vis, β₀, β, τ_f, τs, hl, hpair⟩ := hwf.mbToMlH hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨τs', he, -⟩ := hloan.invert
    rw [he] at hl'
    exact ⟨π_l, vis, β₀, β, τ_f, τs', hl', hpair⟩
  · simp only [hW]
    intro π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨d, rfl, hd⟩ := hrel.invert_back
    obtain ⟨π_l, vis, α, τ_f, τs, hl, htOld⟩ := hwf.cmbToCmlH hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨σ_f, σs, rfl, hbase, hseq⟩ := hloan.invert
    obtain ⟨π_b, β', τ_p_0', τ_p', τ_c_0', τ_c', c', hb', ht⟩ := pairs_envRead hpairs hl'
    have heq : π_b = π := hΩ.borrowUnique hwf hb hb' rfl rfl
    subst π_b
    have hvalue := hb.det hb'
    cases hvalue
    exact ⟨π_l, vis, α, σ_f, σs, hl', ht⟩
  · simp only [hW]
    intro π res vis ℓ a₀ b₀ β α p f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    obtain ⟨c₀, ts₀, rfl, -, hc⟩ := hrel.invert_back
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRbH hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨ts_b', rfl, hviews⟩ := hborrow.invert
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b', hb', hp, hf⟩
  · simp only [hW]
    intro π res_b ℓ a₀ α b₀ β p f₀ f ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨ts₀, rfl, hviews⟩ := hrel.invert_back
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRlH hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', ts', rfl, -, hc⟩ := hloan.invert
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts', c', hl', hp, hf⟩
  · simp only [hW]
    intro π ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨p₀, ts₀, rfl, hbase, hviews⟩ := hrel.invert_back
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrlH hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', ts', rfl, -, hc⟩ := hloan.invert
    obtain ⟨π_b, β_b, f_b_0, f_b, p_b, ts_b, hb', ht', hf'⟩ := pairs_reserved_envRead hpairs hl'
    have heq : π_b = π := hΩ.borrowUnique hwf hb hb' rfl rfl
    subst π_b
    have he := hb.det hb'
    cases he
    exact ⟨π_l, vis, β_l, f_l, ts', c', hl', ht', hf'⟩
  · simp only [hW]
    intro π ℓ α₀ τ₀ α τ hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert_back
    obtain ⟨π_l, vis, β, c, hl, hle, ht⟩ := hwf.sbToSlH hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨vis', d, rfl, -, hd⟩ := hloan.invert
    have hwout₀ := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf
      (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
    have hwout₁ := Env.wellFormed_read_at (hD := hwf.declsWf) hbindings
      (hl'.append (.shrLoan rfl rfl (.base rfl rfl)))
    exact ⟨π_l, vis', β, d, hl', hle,
      hd.sharedSubtype hwf.declsWf hΓs hwout₀ hwout₁ ht⟩

/-- Cyclic pair checks move to a context that derives more constraints. -/
theorem CyclicPairs.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {v : Value}
    (hle : BC.Ctx.Le Γ Γ') (h : CyclicPairs D Δ Γ v) : CyclicPairs D Δ Γ' v := by
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨Pb, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hread, ht⟩ := h.1 hr
    exact ⟨Pb, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hread, ht.mono hle⟩
  · obtain ⟨Pb, β_b, f_b_0, f_b, p, ts_b, hread, ht, hf⟩ := h.2 hr
    exact ⟨Pb, β_b, f_b_0, f_b, p, ts_b, hread, ht.mono hle, hf.mono hle⟩

/-- Target local WF already supplies every retained CRL current's Forget fact. -/
theorem Env.CyclicRepr.wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CyclicRepr D Δ Γ_s Ω Ω') (hΓs : BC.Ctx.Le Γ_s (Env.hctx Γ Ω))
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hbindings : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ false)
    (hpairs : ∀ p ∈ Ω'.bindings, CyclicPairs D Δ (Env.hctx Γ Ω) p.2) :
    Env.WellFormed D Δ Γ Ω' := by
  exact hΩ.wellFormed_of_currentForget hΓs hwf hW hbindings hpairs

/-- A checked cyclic root replacement supplies pair checks for the changed
    binding; source closed-cycle containment supplies them for every other one. -/
theorem CyclicPairs.update_bindings
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {b : Binder} {v w : Value}
    (hwf : Env.WellFormed D Δ Γ Ω) (hc : Env.ClosedCycles Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hp : CyclicPairs D Δ (Env.hctx Γ Ω) w) :
    ∀ p ∈ (Ω.update i w).bindings, CyclicPairs D Δ (Env.hctx Γ Ω) p.2 := by
  intro p hmem
  rw [Env.bindings_update Ω i w hget] at hmem
  rcases List.mem_or_eq_of_mem_set hmem with hmem | rfl
  · obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
    have hlook : Ω.lookup j = some p.2 := by
      simp only [Env.lookup, List.getElem?_eq_getElem hj, heq, Option.map_some]
    exact hwf.cyclicPairs_of_closed hc hlook
  · exact hp

end BorrowCheck.LLBCA

end
