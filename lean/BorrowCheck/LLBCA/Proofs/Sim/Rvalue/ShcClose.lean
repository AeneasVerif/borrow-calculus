/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.ShcClose — existence of the closure
  `shc_close(Γ, Ω, β, v)` (`doc/Proofs/llbca.typ`, § Rvalues).

  Each step `Γ_(i+1) = Γ_i ∪ C_i` adds constraints `λ ≤ η` that `Γ_i` does not entail, with `λ`
  live and `η` hidden (`hidden_wf`); all the contexts have the live and hidden lifetimes of `Γ`,
  so the number of pairs `(λ, η) ∈ Γ.live × Γ.hidden` not entailed decreases strictly until the
  step is empty.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The candidates of one step of `shc_close(·, Ω, β, v)` at `Γ₁`, before the entailment
    filter: the constraints recorded for the new borrow and for the shared borrows of `Ω` whose
    initial lifetime is not in `H`. Proof-only. -/
def ShcCand (H : Finset Lifetime) (Γ₁ : LftCtx) (Ω : Env) (β : Lifetime) (v : Value)
    (c : BC.LftConstraint) : Prop :=
  c ∈ Value.sharedHiddenConstraints Γ₁ (.sharedExists (some β)) v ∨
    ∃ (π_b : Path) (ℓ : LoanId) (α_k : Lifetime) (τ₀ : BC.Value)
      (α : Option Lifetime) (τ : BC.Value) (π_l : Path) (vis : Bool)
      (ρ : Option Lifetime) (v_k : Value),
      EnvRead Ω π_b (.shrBorrow ℓ α_k τ₀ α τ) ∧ α_k ∉ H ∧
      EnvRead Ω π_l (.shrLoan vis ℓ ρ v_k) ∧
      c ∈ Value.sharedHiddenConstraints Γ₁ (.sharedExists (some α_k)) v_k

private theorem shc_longer_hidden {Γ₀ Γ₁ : LftCtx} {Ω : Env} {π : Path} {w : Value}
    {m : BC.ExtSubtypeMode} {c : BC.LftConstraint}
    (hhwf : HiddenWf D Γ₀ Ω) (hread : EnvRead Ω π w)
    (hc : c ∈ Value.sharedHiddenConstraints Γ₁ m w) : c.longer ∈ Γ₀.hidden := by
  obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hη⟩ := Value.sharedHiddenConstraints_longer hc
  have h1 := Value.mem_hiddenAdt_of_read_adt hr hη
  have h2 : c.longer ∈ Ω.hiddenAdt :=
    Env.mem_hiddenAdtM.mp
      (Multiset.mem_of_le hread.hiddenAdtM_le ((Value.mem_hiddenAdtM _).mpr h1))
  exact hhwf.2.1.2.2 (Env.hiddenAdt_subset_hiddenOf Ω h2)

private theorem ShcCand.longer_hidden {H : Finset Lifetime} {Γ₀ Γ₁ : LftCtx} {Ω : Env}
    {π : Path} {β : Lifetime} {v : Value} {c : BC.LftConstraint}
    (hhwf : HiddenWf D Γ₀ Ω) (hread : EnvRead Ω π v) (h : ShcCand H Γ₁ Ω β v c) :
    c.longer ∈ Γ₀.hidden := by
  rcases h with hc | ⟨π_b, ℓ, α_k, τ₀, α, τ, ⟨pos, P⟩, vis, ρ, v_k, -, -, hl, hc⟩
  · exact shc_longer_hidden hhwf hread hc
  · exact shc_longer_hidden hhwf (hl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hc

private theorem ShcCand.shorter_not_hidden {H : Finset Lifetime} {Γ₁ : LftCtx} {Ω : Env}
    {β : Lifetime} {v : Value} {c : BC.LftConstraint} (hH : Γ₁.hidden = H) (hβ : β ∉ H)
    (h : ShcCand H Γ₁ Ω β v c) : c.shorter ∉ H := by
  subst hH
  rcases h with hc | ⟨π_b, ℓ, α_k, τ₀, α, τ, π_l, vis, ρ, v_k, -, hα, -, hc⟩
  · exact Value.sharedHiddenConstraints_shorter_not_hidden hβ hc
  · exact Value.sharedHiddenConstraints_shorter_not_hidden hα hc

/-- `Γ ∪ ∅ = Γ`. -/
private theorem LftCtx.isExtendC_self (Γ : LftCtx) : Γ.IsExtendC Γ ∅ := by
  refine ⟨?_, (Finset.inter_eq_left.mpr Γ.hiddenLive).symm⟩
  simp [LftCtx.extendC, BC.LftCtx.extend, BC.LftCtx.killSet]

/-- The last step of the closure: no candidate is left. -/
private theorem LftCtx.isShcClose_fix {Γ₁ : LftCtx} {Ω : Env} {β : Lifetime} {v : Value}
    (hall : ∀ c, ShcCand Γ₁.hidden Γ₁ Ω β v c → BC.LftLe Γ₁ (some c.shorter) (some c.longer)) :
    Γ₁.IsShcClose Γ₁ Ω β v := by
  unfold LftCtx.IsShcClose
  refine ⟨0, [Γ₁, Γ₁], [∅], rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, LftCtx.isExtendC_self Γ₁⟩
    ext c
    simp only [List.getElem_cons_zero, Finset.coe_empty, Set.mem_empty_iff_false,
      Set.mem_ofPred_eq, false_iff, not_and, not_not]
    exact hall c
  · intro i hi
    omega

/-- Prepending a non-trivial step to a closure sequence. -/
private theorem LftCtx.isShcClose_cons {Γ' Γ₁ Γ₂ : LftCtx} {Ω : Env} {β : Lifetime}
    {v : Value} {C : Finset BC.LftConstraint} (hh : Γ₂.hidden = Γ₁.hidden)
    (hC : (↑C : Set BC.LftConstraint) =
      {c | ShcCand Γ₁.hidden Γ₁ Ω β v c ∧ ¬ BC.LftLe Γ₁ (some c.shorter) (some c.longer)})
    (hext : Γ₂.IsExtendC Γ₁ C) (hne : Γ₂ ≠ Γ₁) (h : Γ'.IsShcClose Γ₂ Ω β v) :
    Γ'.IsShcClose Γ₁ Ω β v := by
  unfold LftCtx.IsShcClose at h ⊢
  obtain ⟨n, Γs, Cs, hΓs, hCs, h0, hstep, hfirst, hfix, hΓ'⟩ := h
  rw [hh] at hstep
  refine ⟨n + 1, Γ₁ :: Γs, C :: Cs, by simp [hΓs], by simp [hCs], rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [h0]
        exact ⟨hC, hext⟩
    | succ j =>
        simp only [List.getElem_cons_succ]
        exact hstep j (by omega)
  · intro i hi
    cases i with
    | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [h0]
        exact hne
    | succ j =>
        simp only [List.getElem_cons_succ]
        exact hfirst j (by omega)
  · simp only [List.getElem_cons_succ]
    exact hfix
  · simp only [List.getElem_cons_succ]
    exact hΓ'

/-- The number of pairs `(λ, η) ∈ Γ₀.live × Γ₀.hidden` that `Γ₁` does not entail. -/
private noncomputable def shcMeasure (Γ₀ Γ₁ : LftCtx) : Nat := by
  classical
  exact ((Γ₀.live ×ˢ Γ₀.hidden).filter (fun p => ¬ BC.LftLe Γ₁ (some p.1) (some p.2))).card

/-- One step of the closure: either no candidate is left, or `Γ₂ = Γ₁ ∪ C₁` is a strictly
    smaller (in `shcMeasure`) context. -/
private theorem shcClose_step {Γ₀ Γ₁ : LftCtx} {Ω : Env} {π : Path} {β : Lifetime}
    {v : Value} (hhwf : HiddenWf D Γ₀ Ω) (hread : EnvRead Ω π v)
    (hlive : Γ₁.live = Γ₀.live) (hH : Γ₁.hidden = Γ₀.hidden) :
    (∀ c, ShcCand Γ₀.hidden Γ₁ Ω β v c → BC.LftLe Γ₁ (some c.shorter) (some c.longer)) ∨
    ∃ (C : Finset BC.LftConstraint) (Γ₂ : LftCtx),
      (↑C : Set BC.LftConstraint) =
        {c | ShcCand Γ₁.hidden Γ₁ Ω β v c ∧ ¬ BC.LftLe Γ₁ (some c.shorter) (some c.longer)} ∧
      Γ₂.IsExtendC Γ₁ C ∧ Γ₂ ≠ Γ₁ ∧ Γ₂.live = Γ₁.live ∧ Γ₂.frozen = Γ₁.frozen ∧
      Γ₂.hidden = Γ₁.hidden ∧ Γ₁.constraints ⊆ Γ₂.constraints ∧
      (∀ c ∈ Γ₂.constraints, c ∉ Γ₁.constraints → ShcCand Γ₀.hidden Γ₁ Ω β v c) ∧
      shcMeasure Γ₀ Γ₂ < shcMeasure Γ₀ Γ₁ := by
  classical
  let C : Finset BC.LftConstraint :=
    ((Γ₀.live ×ˢ Γ₀.hidden).image (fun p => (⟨p.1, p.2⟩ : BC.LftConstraint))).filter
      (fun c => ShcCand Γ₀.hidden Γ₁ Ω β v c ∧ ¬ BC.LftLe Γ₁ (some c.shorter) (some c.longer))
  have hmemC : ∀ c, c ∈ C ↔
      ShcCand Γ₀.hidden Γ₁ Ω β v c ∧ ¬ BC.LftLe Γ₁ (some c.shorter) (some c.longer) := by
    intro c
    constructor
    · intro hc
      exact (Finset.mem_filter.mp hc).2
    · intro ⟨hcand, hne⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(c.shorter, c.longer), ?_, rfl⟩,
        hcand, hne⟩
      refine Finset.mem_product.mpr ⟨?_, ShcCand.longer_hidden hhwf hread hcand⟩
      by_contra hl
      exact hne (BC.LftLe.deadLe (BC.LftDead.mem (fun h => hl (by
        show c.shorter ∈ Γ₀.live
        rw [← hlive]
        exact h))))
  by_cases hC0 : C = ∅
  · left
    intro c hcand
    by_contra hne
    have hc := (hmemC c).mpr ⟨hcand, hne⟩
    rw [hC0] at hc
    exact Finset.notMem_empty c hc
  · right
    obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hC0
    have hC' : ∀ c ∈ C, c.longer ∈ Γ₁.hidden := by
      intro c hc
      rw [hH]
      exact ShcCand.longer_hidden hhwf hread ((hmemC c).mp hc).1
    obtain ⟨Γ₂, hext, hhid₂, hlive₂, hfrozen₂, hcons⟩ := LftCtx.exists_extendC_hidden hC'
    have hsub : Γ₁.constraints ⊆ Γ₂.constraints := fun c hc => (hcons c).mpr (Or.inl hc)
    have hle : BC.Ctx.Le Γ₁ Γ₂ := LftCtx.ctxLe_of_constraints_subset hlive₂ hsub
    have hc₀mem := (hmemC c₀).mp hc₀
    have hc₀live : c₀.shorter ∈ Γ₁.live := by
      rw [hlive]
      obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc₀).1
      rw [← hpe]
      exact (Finset.mem_product.mp hp).1
    have hent₀ : BC.LftLe Γ₂ (some c₀.shorter) (some c₀.longer) :=
      BC.LftLe.assum ((hcons c₀).mpr (Or.inr ⟨hc₀, hc₀live⟩))
    refine ⟨C, Γ₂, ?_, hext, ?_, hlive₂, hfrozen₂, hhid₂, hsub, ?_, ?_⟩
    · ext c
      simp only [Finset.mem_coe, Set.mem_ofPred_eq]
      rw [hmemC c, hH]
    · intro he
      rw [he] at hent₀
      exact hc₀mem.2 hent₀
    · intro c hc hnot
      rcases (hcons c).mp hc with h | ⟨hcC, -⟩
      · exact absurd h hnot
      · exact ((hmemC c).mp hcC).1
    · unfold shcMeasure
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(c₀.shorter, c₀.longer), ?_, ?_⟩
        · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc₀).1
          refine Finset.mem_filter.mpr ⟨?_, hc₀mem.2⟩
          rw [← hpe]
          exact hp
        · intro hm
          exact (Finset.mem_filter.mp hm).2 hent₀
      · intro p hp
        obtain ⟨hp₁, hp₂⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hp₁, fun h => hp₂ (hle.lftLe h)⟩

/-- The closure from an intermediate context `Γ₁` with the live, frozen and hidden lifetimes of
    `Γ₀`, by induction on `shcMeasure Γ₀ Γ₁`. -/
private theorem LftCtx.exists_shcClose_aux {Γ₀ : LftCtx} {Ω : Env} {π : Path} {β : Lifetime}
    {v : Value} (hhwf : HiddenWf D Γ₀ Ω) (hread : EnvRead Ω π v) :
    ∀ (n : Nat) (Γ₁ : LftCtx), Γ₁.live = Γ₀.live → Γ₁.frozen = Γ₀.frozen →
      Γ₁.hidden = Γ₀.hidden → shcMeasure Γ₀ Γ₁ ≤ n →
      ∃ Γ' : LftCtx, Γ'.IsShcClose Γ₁ Ω β v ∧ Γ'.live = Γ₀.live ∧ Γ'.frozen = Γ₀.frozen ∧
        Γ'.hidden = Γ₀.hidden ∧ Γ₁.constraints ⊆ Γ'.constraints ∧
        (∀ c ∈ Γ'.constraints, c ∉ Γ₁.constraints →
          ∃ Γ₂ : LftCtx, BC.Ctx.Le Γ₂ Γ' ∧ Γ₂.hidden = Γ₀.hidden ∧
            ShcCand Γ₀.hidden Γ₂ Ω β v c) ∧
        (∀ c, ShcCand Γ₀.hidden Γ' Ω β v c →
          BC.LftLe Γ' (some c.shorter) (some c.longer)) := by
  have hfix : ∀ (Γ₁ : LftCtx), Γ₁.live = Γ₀.live → Γ₁.frozen = Γ₀.frozen →
      Γ₁.hidden = Γ₀.hidden →
      (∀ c, ShcCand Γ₀.hidden Γ₁ Ω β v c → BC.LftLe Γ₁ (some c.shorter) (some c.longer)) →
      ∃ Γ' : LftCtx, Γ'.IsShcClose Γ₁ Ω β v ∧ Γ'.live = Γ₀.live ∧ Γ'.frozen = Γ₀.frozen ∧
        Γ'.hidden = Γ₀.hidden ∧ Γ₁.constraints ⊆ Γ'.constraints ∧
        (∀ c ∈ Γ'.constraints, c ∉ Γ₁.constraints →
          ∃ Γ₂ : LftCtx, BC.Ctx.Le Γ₂ Γ' ∧ Γ₂.hidden = Γ₀.hidden ∧
            ShcCand Γ₀.hidden Γ₂ Ω β v c) ∧
        (∀ c, ShcCand Γ₀.hidden Γ' Ω β v c →
          BC.LftLe Γ' (some c.shorter) (some c.longer)) := by
    intro Γ₁ hlive hfrozen hH hall
    refine ⟨Γ₁, LftCtx.isShcClose_fix (by rw [hH]; exact hall), hlive, hfrozen, hH,
      subset_refl _, fun c hc hnot => absurd hc hnot, hall⟩
  intro n
  induction n with
  | zero =>
      intro Γ₁ hlive hfrozen hH hμ
      rcases shcClose_step (β := β) hhwf hread hlive hH with hall |
        ⟨C, Γ₂, hC, hext, hne, hlive₂, hfrozen₂, hhid₂, hsub, hnew, hlt⟩
      · exact hfix Γ₁ hlive hfrozen hH hall
      · omega
  | succ n ih =>
      intro Γ₁ hlive hfrozen hH hμ
      rcases shcClose_step (β := β) hhwf hread hlive hH with hall |
        ⟨C, Γ₂, hC, hext, hne, hlive₂, hfrozen₂, hhid₂, hsub, hnew, hlt⟩
      · exact hfix Γ₁ hlive hfrozen hH hall
      · obtain ⟨Γ', hclose, hlive', hfrozen', hH', hsub', hprov, hall'⟩ :=
          ih Γ₂ (hlive₂.trans hlive) (hfrozen₂.trans hfrozen) (hhid₂.trans hH) (by omega)
        refine ⟨Γ', LftCtx.isShcClose_cons hhid₂ hC hext hne hclose, hlive', hfrozen', hH',
          hsub.trans hsub', ?_, hall'⟩
        intro c hc hnot
        by_cases hc₂ : c ∈ Γ₂.constraints
        · refine ⟨Γ₁, LftCtx.ctxLe_of_constraints_subset (hlive'.trans hlive.symm)
            (hsub.trans hsub'), hH, hnew c hc₂ hnot⟩
        · exact hprov c hc hc₂

/-- `Γ' = shc_close(Γ, Ω, β, v)` for a value `v` read in an environment with `hidden_wf`
    (`doc/Proofs/llbca.typ`, § Rvalues): the closure exists, keeps the live, frozen and hidden
    lifetimes of `Γ` and its BC view, only adds hidden constraints `λ ≤ η` (`λ` not hidden), each
    recorded by `shared_hidden_constraints` in some intermediate context below `Γ'`, and it is
    closed: `shc_closed(Γ', Ω)`, and `Γ'` entails `shared_hidden_constraints(Γ', shared-exists(β), v)`. -/
theorem LftCtx.exists_shcClose {Γ : LftCtx} {Ω : Env} {π : Path} {v : Value}
    (β : Lifetime) (hβh : β ∉ Γ.hidden) (hhwf : HiddenWf D Γ Ω) (hread : EnvRead Ω π v) :
    ∃ Γ' : LftCtx,
      Γ'.IsShcClose Γ Ω β v ∧
      BC.Ctx.Le Γ Γ' ∧ Γ'.toBC = Γ.toBC ∧ Γ.HiddenExt Γ' ∧
      (∀ c ∈ Value.sharedHiddenConstraints Γ' (.sharedExists (some β)) v,
        BC.LftLe Γ' (some c.shorter) (some c.longer)) ∧
      ShcClosed Γ' Ω ∧
      (∀ c ∈ Γ'.constraints, c ∉ Γ.constraints →
        ∃ Γ₁ : LftCtx, BC.Ctx.Le Γ₁ Γ' ∧ Γ₁.hidden = Γ.hidden ∧
          (c ∈ Value.sharedHiddenConstraints Γ₁ (.sharedExists (some β)) v ∨
            ∃ (π_b : Path) (ℓ : LoanId) (α_k : Lifetime) (τ₀ : BC.Value)
              (α : Option Lifetime) (τ : BC.Value) (π_l : Path) (vis : Bool)
              (ρ : Option Lifetime) (v_k : Value),
              EnvRead Ω π_b (.shrBorrow ℓ α_k τ₀ α τ) ∧ α_k ∉ Γ.hidden ∧
              EnvRead Ω π_l (.shrLoan vis ℓ ρ v_k) ∧
              c ∈ Value.sharedHiddenConstraints Γ₁ (.sharedExists (some α_k)) v_k)) := by
  obtain ⟨Γ', hclose, hlive', hfrozen', hH', hsub, hprov, hall⟩ :=
    LftCtx.exists_shcClose_aux (β := β) hhwf hread (shcMeasure Γ Γ) Γ rfl rfl rfl le_rfl
  have hext : Γ.HiddenExt Γ' := by
    refine ⟨hlive', hfrozen', hH', hsub, fun c hc hnot => ?_⟩
    obtain ⟨Γ₁, -, hH₁, hcand⟩ := hprov c hc hnot
    exact ⟨ShcCand.shorter_not_hidden hH₁ hβh hcand,
      ShcCand.longer_hidden hhwf hread hcand⟩
  refine ⟨Γ', hclose, LftCtx.ctxLe_of_constraints_subset hlive' hsub,
    LftCtx.toBC_eq_of_hiddenConstraints hH' hlive' hfrozen' (fun c =>
      ⟨fun hc => by
        by_cases hcΓ : c ∈ Γ.constraints
        · exact Or.inl hcΓ
        · exact Or.inr ⟨(hext.2.2.2.2 c hc hcΓ).2, hc⟩,
        fun h => h.elim (fun hc => hsub hc) (fun h => h.2)⟩),
    hext, fun c hc => hall c (Or.inl hc), ?_, hprov⟩
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hα hl c hc
  exact hall c (Or.inr ⟨π_b, ℓ, α₀, τ₀, α, τ, π_l, vis, ρ, v_l, hb, hH' ▸ hα, hl, hc⟩)

/-- **`hidden_constraints_valid` for the closure** (`doc/Proofs/llbca.typ`, § Rvalues): the
    constraints of `Γ` keep their justification, and every added constraint is recorded by
    `shared_hidden_constraints(Γ₁, shared-exists(x), w)` in a context `Γ₁ ≤ Γ'`, where `w` is the
    content of a shared loan `ρ` with `Γ' ⊢ x ≤ ρ`: the new loan (`x = β ≤ α`) or the loan of a
    shared borrow of initial lifetime `x = α_k` (`Γ' ⊢ α_k ≤ ρ`). The witness of the recorded
    constraint gives the path conditions. -/
theorem HiddenConstraintsValid.shcClose {Γ Γ' : LftCtx} {Ω : Env} {π_w : Path} {vis : Bool}
    {ℓ : LoanId} {α β : Lifetime} {v : Value}
    (hcv : HiddenConstraintsValid Γ Ω) (hle : BC.Ctx.Le Γ Γ') (hhid : Γ'.hidden = Γ.hidden)
    (hread : EnvRead Ω π_w (.shrLoan vis ℓ (some α) v))
    (hβα : BC.LftLe Γ' (some β) (some α))
    (hsbsl : ∀ {π_b : Path} {ℓ' : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α' : Option Lifetime} {τ : BC.Value}, EnvRead Ω π_b (.shrBorrow ℓ' α₀ τ₀ α' τ) →
      ∃ (π_l : Path) (vis' : Bool) (ρ : Option Lifetime) (v_l : Value),
        EnvRead Ω π_l (.shrLoan vis' ℓ' ρ v_l) ∧ BC.LftLe Γ' (some α₀) ρ)
    (huniq : ∀ {π π' : Path} {ℓ' : LoanId} {w w' : Value}, EnvRead Ω π w → EnvRead Ω π' w' →
      w.loanId = some ℓ' → w'.loanId = some ℓ' → π' = π)
    (hprov : ∀ c ∈ Γ'.constraints, c ∉ Γ.constraints →
      ∃ Γ₁ : LftCtx, BC.Ctx.Le Γ₁ Γ' ∧ Γ₁.hidden = Γ.hidden ∧
        (c ∈ Value.sharedHiddenConstraints Γ₁ (.sharedExists (some β)) v ∨
          ∃ (π_b : Path) (ℓ' : LoanId) (α_k : Lifetime) (τ₀ : BC.Value)
            (α' : Option Lifetime) (τ : BC.Value) (π_l : Path) (vis' : Bool)
            (ρ : Option Lifetime) (v_k : Value),
            EnvRead Ω π_b (.shrBorrow ℓ' α_k τ₀ α' τ) ∧ α_k ∉ Γ.hidden ∧
            EnvRead Ω π_l (.shrLoan vis' ℓ' ρ v_k) ∧
            c ∈ Value.sharedHiddenConstraints Γ₁ (.sharedExists (some α_k)) v_k)) :
    HiddenConstraintsValid Γ' Ω := by
  intro c hc
  obtain ⟨hcΓ', hlong⟩ := Finset.mem_filter.mp hc
  by_cases hcΓ : c ∈ Γ.constraints
  · obtain ⟨π_l, vis', ℓ', ρ, v_l, P, w, hr, hle', hread', hadt, hmb, hrl⟩ :=
      hcv c (Finset.mem_filter.mpr ⟨hcΓ, hhid ▸ hlong⟩)
    exact ⟨π_l, vis', ℓ', ρ, v_l, P, w, hr, hle.lftLe hle', hread', hadt,
      fun P₁ P₂ ℓ'' α₀ a τ_p_0 τ_p v_c hP hb => hle.lftLe (hmb P₁ P₂ ℓ'' α₀ a τ_p_0 τ_p v_c hP hb),
      fun P₁ P₂ res ℓ'' α₀ a τ_p v_c vis'' β₀ β' τ_f τs hP hb =>
        hle.lftLe (hrl P₁ P₂ res ℓ'' α₀ a τ_p v_c vis'' β₀ β' τ_f τs hP hb)⟩
  · obtain ⟨Γ₁, hle₁, -, hsrc⟩ := hprov c hcΓ' hcΓ
    rcases hsrc with hcβ | ⟨π_b, ℓ', α_k, τ₀, α', τ, π_l, vis', ρ, v_k, hb, -, hl, hck⟩
    · obtain ⟨ρ', hm, hρ', P, T, n, cons, αs?, τs, vs, ηs, hr, hη, hP⟩ :=
        Value.sharedHiddenConstraints_witness v _ c hcβ
      cases hm
      have hP' := hP.mono hle₁
      exact ⟨π_w, vis, ℓ, some α, v, P, _, hread, (hle₁.lftLe hρ').trans hβα, hr,
        ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hP'.1, hP'.2⟩
    · obtain ⟨ρ', hm, hρ', P, T, n, cons, αs?, τs, vs, ηs, hr, hη, hP⟩ :=
        Value.sharedHiddenConstraints_witness v_k _ c hck
      cases hm
      obtain ⟨π_l', vis'', ρ'', v_l, hl', hαρ⟩ := hsbsl hb
      have hπ := huniq hl hl' rfl rfl
      rw [hπ] at hl'
      obtain ⟨pos, Q⟩ := π_l
      cases EnvRead.det hl hl'
      have hP' := hP.mono hle₁
      exact ⟨⟨pos, Q⟩, vis', ℓ', ρ, v_k, P, _, hl, (hle₁.lftLe hρ').trans hαρ, hr,
        ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hP'.1, hP'.2⟩

/-- **Induction along `shc_close`.** A property of lifetime contexts that holds at `Γ` and is
    preserved by every step `Γ_(i+1) = Γ_i ∪ C_i` of hidden constraints (`c.longer` hidden for
    `c ∈ C_i`) holds at `Γ' = shc_close(Γ, Ω, β, v)`, provided the candidates of the closure have
    hidden longer lifetimes. The closure keeps the hidden lifetimes of `Γ`. -/
theorem LftCtx.IsShcClose.induction {Γ Γ' : LftCtx} {Ω : Env} {β : Lifetime} {v : Value}
    (P : LftCtx → Prop)
    (hlong : ∀ (Γ₁ : LftCtx) (c : BC.LftConstraint), Γ₁.hidden = Γ.hidden →
      ShcCand Γ.hidden Γ₁ Ω β v c → c.longer ∈ Γ.hidden)
    (hstep : ∀ (Γ₁ Γ₂ : LftCtx) (C : Finset BC.LftConstraint), P Γ₁ → Γ₁.hidden = Γ.hidden →
      (∀ c ∈ C, c.longer ∈ Γ₁.hidden) → Γ₂.IsExtendC Γ₁ C → P Γ₂)
    (h0 : P Γ) (h : Γ'.IsShcClose Γ Ω β v) : P Γ' ∧ Γ'.hidden = Γ.hidden := by
  obtain ⟨n, Γs, Cs, hΓs, hCs, hΓ0, hsteps, -, -, hΓ'⟩ := h
  have hall : ∀ i (hi : i ≤ n), P Γs[i] ∧ Γs[i].hidden = Γ.hidden := by
    intro i
    induction i with
    | zero =>
        intro _
        rw [show Γs[0] = Γ from hΓ0]
        exact ⟨h0, rfl⟩
    | succ j ih =>
        intro hj
        obtain ⟨hP, hH⟩ := ih (by omega)
        obtain ⟨hC, hext⟩ := hsteps j (by omega)
        have hCh : ∀ c ∈ Cs[j], c.longer ∈ Γs[j].hidden := by
          intro c hc
          have hc' : c ∈ (↑Cs[j] : Set BC.LftConstraint) := Finset.mem_coe.mpr hc
          rw [hC] at hc'
          rw [hH]
          exact hlong Γs[j] c hH hc'.1
        refine ⟨hstep Γs[j] Γs[j + 1] Cs[j] hP hH hCh hext, ?_⟩
        obtain ⟨hlive, -, -⟩ := LftCtx.extendC_hidden hCh
        have hlive' : Γs[j + 1].live = Γs[j].live := by
          rw [show Γs[j + 1].live = Γs[j + 1].toLftCtx.live from rfl, hext.1, hlive]
        rw [hext.2, hlive', Finset.inter_eq_left.mpr Γs[j].hiddenLive, hH]
  rw [hΓ']
  exact hall n le_rfl

end BorrowCheck.LLBCA

end
