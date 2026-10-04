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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Ω : Env}
    {i : Nat} {v : Value}
    (hwf : Env.WellFormed D Δ Γ S Ω) (hclosed : Env.ClosedCycles Ω)
    (hlook : Ω.lookup i = some v) : CyclicPairs D Δ Γ v := by
  constructor
  · intro Pi vis ℓ α τ_f τs hr
    have hl : EnvRead Ω ⟨i, Pi⟩ (.cyclicMutLoan vis ℓ α τ_f τs) := .base hlook hr
    obtain ⟨π_b, β, τ_p, τ_c, c, hb, ht⟩ := hwf.cmlToCmb hl
    obtain ⟨π_c, β', τ_p', τ_c', c', hc, hprefix⟩ := hclosed.1 hl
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
        exact ⟨Pb, β, τ_p, τ_c, c, hread, ht⟩
  · intro Pi vis ℓ b₀ β f ts c hr
    have hl : EnvRead Ω ⟨i, Pi⟩ (.cyclicResLoan vis ℓ b₀ β f ts c) := .base hlook hr
    obtain ⟨π_b, β_b, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrb hl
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
        exact ⟨Pb, β_b, f_b, p, ts_b, hread, ht, hf⟩

private theorem pairs_envRead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hpairs : ∀ p ∈ Ω.bindings, CyclicPairs D Δ Γ p.2)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs)) :
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p τ_c : BC.Value) (c : Value),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c c) ∧
      HasType D Δ Γ ∅ c τ_f := by
  cases hl with
  | base hlook hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
      obtain ⟨Pb, β, τ_p, τ_c, c, hread, ht⟩ := (hpairs (b, _) hb).1 hr
      exact ⟨⟨π_l.pos, Pb⟩, β, τ_p, τ_c, c, .base hlook hread, ht⟩

private theorem pairs_reserved_envRead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hpairs : ∀ p ∈ Ω.bindings, CyclicPairs D Δ Γ p.2)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ b₀ β f ts c)) :
    ∃ π_b β_b f_b p ts_b, EnvRead Ω π_b (.cyclicResBorrow ℓ b₀ β_b f_b p ts_b) ∧
      HasType D Δ Γ ∅ c p ∧ BC.Subtype D Δ.toBC Γ ∅ f_b f := by
  cases hl with
  | base hlook hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
      obtain ⟨Pb, β_b, f_b, p, ts_b, hread, ht, hf⟩ := (hpairs (b, _) hb).2 hr
      exact ⟨⟨π_l.pos, Pb⟩, β_b, f_b, p, ts_b, .base hlook hread, ht, hf⟩

/-- Cyclic linkage preservation from target local WF, including retained-current
    forgettability, and target-local forward pair checks. -/
theorem Env.CyclicRepr.wellFormed_of_currentForget
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Ω Ω' : Env}
    (hΩ : Env.CyclicRepr D Δ Γ Ω Ω') (hwf : Env.WellFormed D Δ Γ S Ω)
    (hbindings : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ S ∅ false)
    (hpairs : ∀ p ∈ Ω'.bindings, CyclicPairs D Δ Γ p.2) :
    Env.WellFormed D Δ Γ S Ω' := by
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := pairs_envRead hpairs
    cmbToCml := ?_
    rlToRb := ?_
    rbToRl := ?_
    crlToCrb := pairs_reserved_envRead hpairs
    crbToCrl := ?_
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
      obtain ⟨child, he, hc⟩ := hrel'.invert_back
      rw [he] at ho'
      exact hwf.symbolicConditionalAgreement ho ho'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨child, he, hc⟩ := hrel.invert_back
      rw [he] at ho
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      obtain ⟨child', he', hc'⟩ := hrel'.invert_back
      rw [he'] at ho'
      exact hwf.conditionalAgreement ho ho'
    symbolFacts := fun hr => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      rw [hrel.invert_back] at ho
      exact hwf.symbolFacts ho
    guardFacts := fun hr => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨child, he, hc⟩ := hrel.invert_back
      rw [he] at ho
      exact hwf.guardFacts ho
    sbToSl := ?_ }
  · intro π vis ℓ α₀ α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    rw [hrel.invert_back] at hl₀
    obtain ⟨π_b, β₀, β, τ_p, c, hb, hpair⟩ := hwf.mlToMb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨d, rfl, hd⟩ := hborrow.invert
    exact ⟨π_b, β₀, β, τ_p, d, hb', hpair⟩
  · intro π ℓ α₀ α τ_p c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨d, rfl, hd⟩ := hrel.invert_back
    obtain ⟨π_l, vis, β₀, β, τ_f, τs, hl, hpair⟩ := hwf.mbToMl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    rw [hloan.invert] at hl'
    exact ⟨π_l, vis, β₀, β, τ_f, τs, hl', hpair⟩
  · intro π ℓ β τ_p τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨d, rfl, hd⟩ := hrel.invert_back
    obtain ⟨π_l, vis, α, τ_f, τs, hl, htOld⟩ := hwf.cmbToCml hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨σ_f, σs, rfl, hbase, hseq⟩ := hloan.invert
    obtain ⟨π_b, β', τ_p', τ_c', c', hb', ht⟩ := pairs_envRead hpairs hl'
    have heq : π_b = π := hΩ.borrowUnique hwf hb hb' rfl rfl
    subst π_b
    have hvalue := hb.det hb'
    cases hvalue
    exact ⟨π_l, vis, α, σ_f, σs, hl', ht⟩
  · intro π res vis ℓ a₀ b₀ β α p f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    obtain ⟨c₀, rfl, hc⟩ := hrel.invert_back
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨ts_b', rfl, hts, hviews⟩ := hborrow.invert
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b, ts_b', hb', hp, hf⟩
  · intro π res_b ℓ a₀ α b₀ β p f ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨ts₀, rfl, hts, hviews⟩ := hrel.invert_back
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', rfl, hc⟩ := hloan.invert
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c', hl', hp, hf⟩
  · intro π ℓ b₀ β f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨p₀, ts₀, rfl, hbase, hts, hviews⟩ := hrel.invert_back
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', rfl, hc⟩ := hloan.invert
    obtain ⟨π_b, β_b, f_b, p_b, ts_b, hb', ht', hf'⟩ := pairs_reserved_envRead hpairs hl'
    have heq : π_b = π := hΩ.borrowUnique hwf hb hb' rfl rfl
    subst π_b
    have he := hb.det hb'
    cases he
    exact ⟨π_l, vis, β_l, f_l, ts_l, c', hl', ht', hf'⟩
  · intro π ℓ P α₀ τ₀ α τ hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert_back
    obtain ⟨π_l, π', vis, β, c, out, hl, hle, hp, ht⟩ := hwf.sbToSl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨d, rfl, hd⟩ := hloan.invert
    obtain ⟨out', hp', hout⟩ := hΩ.placeEval hd hp
    obtain ⟨ρ₀, hread₀⟩ :=
      hp.outputEnvRead (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
    obtain ⟨ρ₁, hread₁⟩ :=
      hp'.outputEnvRead (hl'.append (.shrLoan rfl rfl (.base rfl rfl)))
    have hwout₀ := Env.wellFormed_read_at hwf.bindingsWf hread₀
    have hwout₁ := Env.wellFormed_read_at hbindings hread₁
    exact ⟨π_l, π', vis, β, d, out', hl', hle, hp',
      hout.sharedSubtype hwf.declsWf (BC.Ctx.Le.refl Γ) hwout₀ hwout₁ ht⟩

/-- Target local WF already supplies every retained CRL current's Forget fact. -/
theorem Env.CyclicRepr.wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Ω Ω' : Env}
    (hΩ : Env.CyclicRepr D Δ Γ Ω Ω') (hwf : Env.WellFormed D Δ Γ S Ω)
    (hbindings : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ S ∅ false)
    (hpairs : ∀ p ∈ Ω'.bindings, CyclicPairs D Δ Γ p.2) :
    Env.WellFormed D Δ Γ S Ω' := by
  exact hΩ.wellFormed_of_currentForget hwf hbindings hpairs

/-- A checked cyclic root replacement supplies pair checks for the changed
    binding; source closed-cycle containment supplies them for every other one. -/
theorem CyclicPairs.update_bindings
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {Ω : Env}
    {i : Nat} {b : Binder} {v w : Value}
    (hwf : Env.WellFormed D Δ Γ S Ω) (hc : Env.ClosedCycles Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hp : CyclicPairs D Δ Γ w) :
    ∀ p ∈ (Ω.update i w).bindings, CyclicPairs D Δ Γ p.2 := by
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
