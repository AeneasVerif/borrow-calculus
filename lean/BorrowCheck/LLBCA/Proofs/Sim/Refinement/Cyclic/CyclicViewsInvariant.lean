module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViewSat
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsTyping
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableNative

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Source containment and uniqueness localize the existing typed cyclic
    partner to the same complete binding. No reverse target guard is assumed. -/
theorem Env.WellFormed.cyclicPairs_of_closed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {i : Nat} {v : Value}
    (hwf : Env.WellFormed D Δ Γ Ω) (hclosed : Env.ClosedCycles Ω)
    (hlook : Ω.lookup i = some v) : CyclicPairs D Δ Γ v := by
  constructor
  · intro Pi vis ℓ Α_c α τ_f τs hr
    have hl : EnvRead Ω ⟨i, Pi⟩ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) := .base hlook hr
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, ht⟩ := hwf.cmlToCmb hl
    have hcontent := hwf.cmbContent_hasType hl hb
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
        exact ⟨Pb, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hread, ht, hcontent⟩
  · intro Pi vis ℓ Α_c b₀ β f ts c hr
    have hl : EnvRead Ω ⟨i, Pi⟩ (.cyclicResLoan vis ℓ Α_c b₀ β f ts c) := .base hlook hr
    obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrb hl
    have hcontent := hwf.crlContent_hasType hl hb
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
        exact ⟨Pb, β_b, f_b_0, f_b, p, ts_b, hread, ht, hf, hcontent⟩

private theorem pairs_envRead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hpairs : ∀ p ∈ Ω.bindings, CyclicPairs D Δ Γ p.2)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (c : Value),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧
      BC.Compat D τ_c τ_f ∧ HasType D Δ Γ ∅ c τ_f := by
  cases hl with
  | base hlook hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
      obtain ⟨Pb, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hread, ht⟩ := (hpairs (b, _) hb).1 hr
      exact ⟨⟨π_l.pos, Pb⟩, β, τ_p_0, τ_p, τ_c_0, τ_c, c, .base hlook hread, ht⟩

private theorem pairs_reserved_envRead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hpairs : ∀ p ∈ Ω.bindings, CyclicPairs D Δ Γ p.2)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β f ts c)) :
    ∃ π_b β_b f_b_0 f_b p ts_b,
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c b₀ β_b f_b_0 f_b p ts_b) ∧
      (∃ τ_c, HasType D Δ Γ ∅ c τ_c ∧ BC.Compat D τ_c p) ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f_b f ∧ HasType D Δ Γ ∅ c p := by
  cases hl with
  | base hlook hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
      obtain ⟨Pb, β_b, f_b_0, f_b, p, ts_b, hread, ht, hf⟩ := (hpairs (b, _) hb).2 hr
      exact ⟨⟨π_l.pos, Pb⟩, β_b, f_b_0, f_b, p, ts_b, .base hlook hread, ht, hf⟩

/-- A logical read transports along a cyclic-view refinement, to a related value. -/
theorem HiddenLogicalRead.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γs : LftCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (henv : Env.CyclicRepr D Δ Γs Ω Ω') {«λ» : Lifetime}
    {a a' r : Value} (h : HiddenLogicalRead Γ Ω «λ» a r) (ha : CyclicRepr D Δ Γs a a') :
    ∃ r', HiddenLogicalRead Γ Ω' «λ» a' r' ∧ CyclicRepr D Δ Γs r r' := by
  have hseg : ∀ {a a' r : Value} {P : PathElems}, CyclicRepr D Δ Γs a a' → Read a P r →
      HiddenPathConds Γ «λ» a P →
      ∃ P' r', Read a' P' r' ∧ HiddenPathConds Γ «λ» a' P' ∧ CyclicRepr D Δ Γs r r' := by
    intro a a' r P hR hread hP
    obtain ⟨hcmb, hcrl, hmb, hrl⟩ := hP
    obtain ⟨u, hu, hrel_u⟩ := hR.read hread
    refine ⟨P, u, hu, ⟨?_, ?_, ?_, ?_⟩, hrel_u⟩
    case refine_1 =>
      intro P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hP hb
      obtain ⟨b, hb₀, hrel_b⟩ := hR.read_back hb
      obtain ⟨c', rfl, -⟩ := hrel_b.invert_back
      exact hcmb P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c c' hP hb₀
    case refine_2 =>
      intro P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs' v_c hP hb
      obtain ⟨b, hb₀, hrel_b⟩ := hR.read_back hb
      obtain ⟨c', ts₀, rfl, -, -⟩ := hrel_b.invert_back
      exact hcrl P₁ P₂ vis' ℓ' Α_c β₀ β τ_f ts₀ c' hP hb₀
    case refine_3 =>
      intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hb
      obtain ⟨b, hb₀, hrel_b⟩ := hR.read_back hb
      obtain ⟨c', rfl, -⟩ := hrel_b.invert_back
      exact hmb P₁ P₂ ℓ' α₀ α τ_p_0 τ_p c' hP hb₀
    case refine_4 =>
      intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs' hP hb
      obtain ⟨b, hb₀, hrel_b⟩ := hR.read_back hb
      obtain ⟨c', ts₀, rfl, -, -⟩ := hrel_b.invert_back
      exact hrl P₁ P₂ res ℓ' α₀ α τ_p c' vis' β₀ β τ_f ts₀ hP hb₀
  have hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {w' : Value},
      CyclicRepr D Δ Γs (.cyclicMutLoan vis ℓ Α α τ_f τs) w' →
      ∃ vis' Α' α' τ_f' τs', w' = .cyclicMutLoan vis' ℓ Α' α' τ_f' τs' := by
    intro vis ℓ Α α τ_f τs w' hR
    obtain ⟨σ_f, σs, rfl, -⟩ := hR.invert
    exact ⟨vis, Α, α, σ_f, σs, rfl⟩
  have hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c',
        EnvRead Ω' π' (.cyclicMutBorrow ℓ Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c') ∧
        CyclicRepr D Δ Γs v_c v_c' := by
    intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    obtain ⟨w, hw, hrel⟩ := henv.read hb
    obtain ⟨d, rfl, hd⟩ := hrel.invert
    exact ⟨π, Α, β, τ_p_0, τ_p, τ_c_0, τ_c, d, hw, hd⟩
  have hcrb : ∀ {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} {w' : Value},
      CyclicRepr D Δ Γs (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) w' →
      ∃ Α' β' τ_f_0' τ_f' τ_p' τs', w' = .cyclicResBorrow ℓ Α' (id β₀) β' τ_f_0' τ_f' τ_p' τs' := by
    intro ℓ Α β₀ β τ_f_0 τ_f τ_p τs w' hR
    obtain ⟨p', ts', rfl, -⟩ := hR.invert
    exact ⟨Α, β, τ_f_0, τ_f, p', ts', rfl⟩
  have hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ π' vis' Α' β' τ_f' τs' v_c',
        EnvRead Ω' π' (.cyclicResLoan vis' ℓ Α' (id β₀) β' τ_f' τs' v_c') ∧
        CyclicRepr D Δ Γs v_c v_c' := by
    intro π vis ℓ Α β₀ β τ_f τs v_c hl
    obtain ⟨w, hw, hrel⟩ := henv.read hl
    obtain ⟨d, ts', rfl, -, hd⟩ := hrel.invert
    exact ⟨π, vis, Α, β, τ_f, ts', d, hw, hd⟩
  exact h.transport id (CyclicRepr D Δ Γs) (CyclicRepr D Δ Γs) (fun _ h => h) hseg hcml hcmb
    hcrb hcrl ha

/-- The positional bounds of a shared loan are kept by a cyclic-view refinement, at the loan
    read at the same place. -/
theorem Value.BoundAtLoan.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γs : LftCtx}
    {Ω Ω' : Env} (henv : Env.CyclicRepr D Δ Γs Ω Ω')
    (huniq : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some ℓ → v'.loanId = some ℓ → π' = π)
    {U : List (Option Lifetime)} {π_l : Path} {vis vis' : Bool} {ℓ : LoanId}
    {β : Option Lifetime} {c d : Value} (hl : EnvRead Ω π_l (.shrLoan vis ℓ β c))
    (hl' : EnvRead Ω' π_l (.shrLoan vis' ℓ β d))
    (h : Value.BoundAtLoan Ω U (.shrLoan vis ℓ β c)) :
    Value.BoundAtLoan Ω' U (.shrLoan vis' ℓ β d) := by
  obtain ⟨π_o, vis_o, ℓ_o, ρ_o, w, hr, hρo, hlog⟩ := h
  obtain ⟨o', hr', hrel⟩ := henv.read hr
  obtain ⟨vis_o', w', rfl, -, -⟩ := hrel.invert
  refine ⟨π_o, vis_o', ℓ_o, ρ_o, w', hr', hρo, fun Γ ρ hρ => ?_⟩
  obtain ⟨x, hx, hRx⟩ := (hlog Γ ρ hρ).cyclicRepr henv hrel
  obtain ⟨vis'', d', rfl, -, -⟩ := hRx.invert
  obtain ⟨π', hπ'⟩ := hx.envRead hr'
  obtain ⟨y, hy, hRy⟩ := henv.read_back hπ'
  obtain ⟨vis₀, y', rfl, -, -⟩ := hRy.invert_back
  have hπ : π' = π_l := huniq hl hy rfl rfl
  subst hπ
  rw [EnvRead.det hπ' hl'] at hx
  exact hx

/-- Cyclic linkage preservation from target local WF, including retained-current
    forgettability, and target-local forward pair checks. -/
theorem Env.CyclicRepr.wellFormed_of_currentForget
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CyclicRepr D Δ Γ Ω Ω') (hwf : Env.WellFormed D Δ Γ Ω)
    (hbindings : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅ false)
    (hpairs : ∀ p ∈ Ω'.bindings, CyclicPairs D Δ Γ p.2) :
    Env.WellFormed D Δ Γ Ω' := by
  refine {
    cmbContent := ?_
    crlContent := fun hl => by
      obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, -, -, ht⟩ := pairs_reserved_envRead hpairs hl
      exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht⟩
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := fun hl => by
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, ht, -⟩ := pairs_envRead hpairs hl
      exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, ht⟩
    cmbToCml := ?_
    rlToRb := ?_
    rbToRl := ?_
    crlToCrb := fun hl => by
      obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf, -⟩ := pairs_reserved_envRead hpairs hl
      exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩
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
    sbToSl := ?_ }
  · intro π vis ℓ α₀ α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    obtain ⟨τs₀, he, -⟩ := hrel.invert_back
    rw [he] at hl₀
    obtain ⟨π_b, β₀, β, τ_p_0, τ_p, c, hb, hpair⟩ := hwf.mlToMb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨d, rfl, hd⟩ := hborrow.invert
    exact ⟨π_b, β₀, β, τ_p_0, τ_p, d, hb', hpair⟩
  · intro π ℓ α₀ α τ_p_0 τ_p c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨d, rfl, hd⟩ := hrel.invert_back
    obtain ⟨π_l, vis, β₀, β, τ_f, τs, hl, hpair⟩ := hwf.mbToMl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨τs', he, -⟩ := hloan.invert
    rw [he] at hl'
    exact ⟨π_l, vis, β₀, β, τ_f, τs', hl', hpair⟩
  · intro π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨d, rfl, hd⟩ := hrel.invert_back
    obtain ⟨π_l, vis, α, τ_f, τs, hl, htOld⟩ := hwf.cmbToCml hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨σ_f, σs, rfl, hbase, hseq⟩ := hloan.invert
    obtain ⟨π_b, β', τ_p_0', τ_p', τ_c_0', τ_c', c', hb', ht⟩ := pairs_envRead hpairs hl'
    have heq : π_b = π := hΩ.borrowUnique hwf hb hb' rfl rfl
    subst π_b
    have hvalue := hb.det hb'
    cases hvalue
    exact ⟨π_l, vis, α, σ_f, σs, hl', ht.1⟩
  · intro π res vis ℓ a₀ b₀ β α p f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    obtain ⟨c₀, ts₀, rfl, -, hc⟩ := hrel.invert_back
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨ts_b', rfl, hviews⟩ := hborrow.invert
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b', hb', hp, hf⟩
  · intro π res_b ℓ a₀ α b₀ β p f₀ f ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨ts₀, rfl, hviews⟩ := hrel.invert_back
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', ts', rfl, -, hc⟩ := hloan.invert
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts', c', hl', hp, hf⟩
  · intro π ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨p₀, ts₀, rfl, hbase, hviews⟩ := hrel.invert_back
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', ts', rfl, -, hc⟩ := hloan.invert
    obtain ⟨π_b, β_b, f_b_0, f_b, p_b, ts_b, hb', ht', hf'⟩ := pairs_reserved_envRead hpairs hl'
    have heq : π_b = π := hΩ.borrowUnique hwf hb hb' rfl rfl
    subst π_b
    have he := hb.det hb'
    cases he
    exact ⟨π_l, vis, β_l, f_l, ts', c', hl', ht', hf'.1⟩
  · intro π ℓ α₀ τ₀ α τ hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert_back
    obtain ⟨π_l, vis, β, c, hl, hle, U, hαU, hU, ht⟩ := hwf.sbToSl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨vis', d, rfl, -, hd⟩ := hloan.invert
    have hwout₀ := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf
      (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
    have hwout₁ := Env.wellFormed_read_at (hD := hwf.declsWf) hbindings
      (hl'.append (.shrLoan rfl rfl (.base rfl rfl)))
    exact ⟨π_l, vis', β, d, hl', hle, U, hαU, hU.cyclicRepr hΩ hwf.loanUnique hl hl',
      ht.map (fun _ hs => hd.satBelow hs) (fun _ hs => hd.satBelowBound hs)
        (fun _ hle h => hd.sharedSubtypeB hwf.declsWf hle hwout₀ hwout₁
          (BC.ExtSubtypeMode.isShared_sharedExists _) h)⟩
  · intro π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨d, rfl, hd⟩ := hrel.invert_back
    obtain ⟨π_l, vis, α, τ_f, τs, hl, -⟩ := hwf.cmbToCml hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨σ_f, σs, rfl, hbase, hseq⟩ := hloan.invert
    obtain ⟨π_b, β', τ_p_0', τ_p', τ_c_0', τ_c', c', hb', -, ht⟩ := pairs_envRead hpairs hl'
    have heq : π_b = π := hΩ.borrowUnique hwf hb hb' rfl rfl
    subst π_b
    have hvalue := hb.det hb'
    cases hvalue
    exact ⟨π_l, vis, α, σ_f, σs, hl', ht⟩

/-- Target local WF already supplies every retained CRL current's Forget fact. -/
theorem Env.CyclicRepr.wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CyclicRepr D Δ Γ Ω Ω') (hwf : Env.WellFormed D Δ Γ Ω)
    (hbindings : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅ false)
    (hpairs : ∀ p ∈ Ω'.bindings, CyclicPairs D Δ Γ p.2) :
    Env.WellFormed D Δ Γ Ω' := by
  exact hΩ.wellFormed_of_currentForget hwf hbindings hpairs

/-- A checked cyclic root replacement supplies pair checks for the changed
    binding; source closed-cycle containment supplies them for every other one. -/
theorem CyclicPairs.update_bindings
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {i : Nat} {b : Binder} {v w : Value}
    (hwf : Env.WellFormed D Δ Γ Ω) (hc : Env.ClosedCycles Ω)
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
