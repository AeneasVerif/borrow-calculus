/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeUpToSatB — bounded shared views up to the
  saturation of the hidden constraints (Lean-only proof device).

  `SharedSubtypeVTB.UpToSat U` is `SharedSubtypeVT.UpToSat` for the bounded judgement
  `SharedSubtypeVTB U`: the view holds in every extension of the context by orderings of a
  lifetime which is not hidden below a hidden one, in which the hidden constraints justified
  inside the value below the mode and below every lifetime bounded by `U` hold
  (`Value.SatBelow`, `Value.SatBelowBound`). The bounds
  of the view of a value read below a shared loan are the lifetime of that loan and the initial
  lifetimes of the mutable borrows and reserved loans crossed in between
  (`Env.LoansHiddenSat.satBelowBound`): the saturation of the hidden constraints then provides
  the hypothesis. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMonoB
public import BorrowCheck.LLBCA.Proofs.Typing.ViewSatLoans

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLe)

/-! ### Saturation below a bound from the shared loans of the environment -/

/-- Prepending a read path satisfying the path conditions to a logical read. -/
theorem HiddenLogicalRead.prepend {Γ : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} :
    ∀ {Q : PathElems} {w v x : Value}, Read w Q v → ShcPath Γ «λ» w Q →
      HiddenLogicalRead Γ Ω «λ» v x → HiddenLogicalRead Γ Ω «λ» w x := by
  intro Q
  induction Q with
  | nil =>
      intro w v x hr _ h
      have hv : v = w := Read.det hr (Read.base rfl rfl)
      subst hv
      exact h
  | cons e Q ih =>
      intro w v x hr hP h
      obtain ⟨w₁, hc, hr₁⟩ := Read.cons_iff.mp hr
      refine HiddenLogicalRead.step hc ?_ ?_ (ih hr₁ (hP.tail hc) h)
      case refine_1 =>
        intro ℓ' α₀ α τ_p_0 τ_p v_c he hw
        subst he hw
        exact hP.1 [] Q ℓ' α₀ α τ_p_0 τ_p v_c rfl (Read.base rfl rfl)
      case refine_2 =>
        intro res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs he hw
        subst he hw
        exact hP.2 [] Q res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs rfl (Read.base rfl rfl)

/-- The path conditions for every lifetime bounded by `U`, when the initial lifetimes of the
    mutable borrows dereferenced and of the reserved loans entered along the path are bounds. -/
theorem ShcPath.of_bounds {Γ : BC.LftCtx} {U : List (Option Lifetime)} {w : Value}
    {Q : PathElems}
    (hmb : ∀ P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c, Q = P₁ ++ PathElem.deref :: P₂ →
      Read w P₁ (.mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c) → some α₀ ∈ U)
    (hrl : ∀ P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, Q = P₁ ++ PathElem.loan :: P₂ →
      Read w P₁ (.resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs) → some α₀ ∈ U)
    {ρ : Lifetime} (hρ : ∀ u ∈ U, LftLe Γ (some ρ) u) : ShcPath Γ ρ w Q :=
  ⟨fun P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr => hρ _ (hmb P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr),
    fun P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hr =>
      hρ _ (hrl P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hr)⟩

/-- **Saturation below an admissible bound.** A value read at `Q` below the content of a shared
    loan of lifetime `ρ_o`, along a path whose conditions hold for every lifetime bounded by
    `U ∋ ρ_o`, is saturated below every bounded lifetime which is not hidden (the constraints are
    justified by that loan, as in `hidden_constraints_valid`). -/
theorem Env.LoansHiddenSat.satBelowBound {Γ : LftCtx} {Ω : Env} (h : Env.LoansHiddenSat Γ Ω)
    {π_o : Path} {vis : Bool} {ℓ : LoanId} {ρ_o : Option Lifetime} {w : Value}
    (hl : EnvRead Ω π_o (.shrLoan vis ℓ ρ_o w)) {Q : PathElems} {v : Value} (hr : Read w Q v)
    {U : List (Option Lifetime)} (hU : ρ_o ∈ U)
    (hpath : ∀ ρ : Lifetime, (∀ u ∈ U, LftLe Γ (some ρ) u) → ShcPath Γ ρ w Q) :
    Value.SatBelowBound Γ Γ.hidden U v := by
  intro ρ hρ hρU lam η P hlam hadt hP _
  obtain ⟨T, n, cons, αs?, τs, vs, ηs, hrP, hη⟩ := hadt
  have hlamU : ∀ u ∈ U, LftLe Γ (some lam) u := fun u hu => hlam.trans (hρU u hu)
  exact h hl (hρU ρ_o hU) hρ lam η _ hlam
    (HiddenLogicalRead.prepend hr (hpath lam hlamU) (.read hrP hP))
    ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩

/-- Concatenation of logical reads. -/
theorem HiddenLogicalRead.trans {Γ : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {w v x : Value}
    (h₁ : HiddenLogicalRead Γ Ω «λ» w v) (h₂ : HiddenLogicalRead Γ Ω «λ» v x) :
    HiddenLogicalRead Γ Ω «λ» w x := by
  induction h₁ with
  | read hr hP => exact HiddenLogicalRead.prepend hr hP h₂
  | cml hr hP hb _ ih => exact .cml hr hP hb (ih h₂)
  | crb hr hP hl hβ _ ih => exact .crb hr hP hl hβ (ih h₂)

/-- A logical read for `λ` is one for every shorter `λ'`. -/
theorem HiddenLogicalRead.lowerLam {Γ : BC.LftCtx} {Ω : Env} {«λ» lam : Lifetime} {v w : Value}
    (hle : LftLe Γ (some lam) (some «λ»)) (h : HiddenLogicalRead Γ Ω «λ» v w) :
    HiddenLogicalRead Γ Ω lam v w := by
  have hc : ∀ {u : Value} {P : PathElems}, HiddenPathConds Γ «λ» u P → HiddenPathConds Γ lam u P :=
    fun hP => ⟨fun P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hQ hb =>
        hle.trans (hP.1 P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hQ hb),
      fun P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hQ hb =>
        hle.trans (hP.2 P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hQ hb)⟩
  induction h with
  | read hr hP => exact .read hr (hc hP)
  | cml hr hP hb _ ih => exact .cml hr (hc hP) hb ih
  | crb hr hP hl hβ _ ih => exact .crb hr (hc hP) hl (hle.trans hβ) ih

/-- Lean-only: `v` lies logically below a shared loan of `Ω` (as in `hidden_constraints_valid`)
    for every lifetime bounded by `U` which is not hidden: the bounds `U` of a view of `v` are
    admissible. Proof-only. -/
def Value.BoundAdmissible (Γ : LftCtx) (Ω : Env) (U : List (Option Lifetime)) (v : Value) :
    Prop :=
  ∀ ρ : Lifetime, ρ ∉ Γ.hidden → (∀ u ∈ U, LftLe Γ (some ρ) u) →
    ∃ (π_o : Path) (vis : Bool) (ℓ : LoanId) (ρ_o : Option Lifetime) (w : Value),
      EnvRead Ω π_o (.shrLoan vis ℓ ρ_o w) ∧ LftLe Γ (some ρ) ρ_o ∧
      HiddenLogicalRead Γ Ω ρ w v

/-- **Saturation below admissible bounds.** -/
theorem Env.LoansHiddenSat.satBelowBound_of_admissible {Γ : LftCtx} {Ω : Env}
    (h : Env.LoansHiddenSat Γ Ω) {U : List (Option Lifetime)} {v : Value}
    (hU : Value.BoundAdmissible Γ Ω U v) : Value.SatBelowBound Γ Γ.hidden U v := by
  intro ρ hρ hρU lam η P hlam hadt hP _
  obtain ⟨T, n, cons, αs?, τs, vs, ηs, hrP, hη⟩ := hadt
  obtain ⟨π_o, vis, ℓ, ρ_o, w, hl, hρo, hlog⟩ := hU ρ hρ hρU
  exact h hl hρo hρ lam η _ hlam ((hlog.lowerLam hlam).trans (.read hrP hP))
    ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩

/-- Lean-only: `v` lies below the content of a shared loan of `Ω` whose lifetime is a bound of
    `U`, along a logical read whose path conditions hold for every lifetime bounded by `U` in
    every context (e.g. the initial lifetimes of the mutable borrows and reserved loans crossed,
    and of the cyclic reserved borrows jumped through, are bounds). Unlike
    `Value.BoundAdmissible`, it only depends on `Ω`. Proof-only. -/
def Value.BoundAt (Ω : Env) (U : List (Option Lifetime)) (v : Value) : Prop :=
  ∃ (π_o : Path) (vis : Bool) (ℓ : LoanId) (ρ_o : Option Lifetime) (w : Value),
    EnvRead Ω π_o (.shrLoan vis ℓ ρ_o w) ∧ ρ_o ∈ U ∧
    ∀ (Γ : BC.LftCtx) (ρ : Lifetime), (∀ u ∈ U, LftLe Γ (some ρ) u) →
      HiddenLogicalRead Γ Ω ρ w v

/-- Bounds below a shared loan of `Ω` are admissible in every context. -/
theorem Value.BoundAt.admissible {Γ : LftCtx} {Ω : Env} {U : List (Option Lifetime)} {v : Value}
    (h : Value.BoundAt Ω U v) : Value.BoundAdmissible Γ Ω U v := by
  intro ρ _ hρU
  obtain ⟨π_o, vis, ℓ, ρ_o, w, hl, hρo, hlog⟩ := h
  exact ⟨π_o, vis, ℓ, ρ_o, w, hl, hρU ρ_o hρo, hlog Γ ρ hρU⟩

/-- The content of a shared loan is below it, bounded by its lifetime. -/
theorem Value.BoundAt.loan {Ω : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {ρ_l : Option Lifetime} {v : Value} (hl : EnvRead Ω π_l (.shrLoan vis ℓ ρ_l v)) :
    Value.BoundAt Ω [ρ_l] v :=
  ⟨π_l, vis, ℓ, ρ_l, v, hl, List.mem_singleton_self _,
    fun _ _ _ => .read (Read.base rfl rfl) ShcPath.nil⟩

/-! ### Bounded views up to saturation -/

/-- Lean-only: the bounded shared view `v ⊑ τ` in the mode `m` holds *up to the saturation of
    the hidden constraints*: in every context `Γ'` extending `Γ` only by orderings of a lifetime
    which is not hidden below a hidden one, in which the hidden constraints justified inside `v`
    below the mode (`Value.SatBelow`) and below every lifetime bounded by `U`
    (`Value.SatBelowBound`), for the lifetimes which are not hidden, hold. Proof-only. -/
def SharedSubtypeVTB.UpToSat (U : List (Option Lifetime)) (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : LftCtx) (m : BC.ExtSubtypeMode) (v : Value) (τ : BC.Value) : Prop :=
  BC.Value.WellFormed D Δ.toBC τ → ∀ Γ' : LftCtx, BC.Ctx.Le Γ Γ' → Γ.NewHiddenFacts Γ' →
    Value.SatBelow Γ' Γ.hidden m v → Value.SatBelowBound Γ' Γ.hidden U v →
    SharedSubtypeVTB U D Δ Γ' m v τ

/-- At a saturated context, a bounded view up to saturation holds. -/
theorem SharedSubtypeVTB.UpToSat.here {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ) (hw : BC.Value.WellFormed D Δ.toBC τ)
    (hsat : Value.SatBelow Γ Γ.hidden m v) (hsatU : Value.SatBelowBound Γ Γ.hidden U v) :
    SharedSubtypeVTB U D Δ Γ m v τ :=
  h hw Γ (BC.Ctx.Le.refl _) (LftCtx.NewHiddenFacts.refl Γ) hsat hsatU

/-- A bounded view holds up to saturation (`SharedSubtypeVTB.mono`). -/
theorem SharedSubtypeVTB.UpToSat.of_view {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} (hD : D.WellFormed)
    (hsh : m.IsShared) (h : SharedSubtypeVTB U D Δ Γ m v τ) :
    SharedSubtypeVTB.UpToSat U D Δ Γ m v τ :=
  fun hw _ hle hnew hsat hsatU =>
    h.mono hD hsh hle hnew hw hsat.toSatBelowMode hsatU.toSatBelowModes

/-- Fewer bounds. -/
theorem SharedSubtypeVTB.UpToSat.weaken {U₁ U₂ : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} (hU : U₂ ⊆ U₁)
    (hsat : ∀ {Γ' : LftCtx}, Value.SatBelowBound Γ' Γ.hidden U₂ v →
      Value.SatBelowBound Γ' Γ.hidden U₁ v)
    (h : SharedSubtypeVTB.UpToSat U₁ D Δ Γ m v τ) : SharedSubtypeVTB.UpToSat U₂ D Δ Γ m v τ :=
  fun hw Γ' hle hnew hs hsU => (h hw Γ' hle hnew hs (hsat hsU)).weaken U₂ hU

/-- A bounded view up to saturation is a view up to saturation when the saturation below the mode
    gives the saturation below the bounds. -/
theorem SharedSubtypeVTB.UpToSat.toVT {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (hU : ∀ {Γ' : LftCtx}, BC.Ctx.Le Γ Γ' → Value.SatBelow Γ' Γ.hidden m v →
      Value.SatBelowBound Γ' Γ.hidden U v)
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ) : SharedSubtypeVT.UpToSat D Δ Γ m v τ :=
  fun hw Γ' hle hnew hs => (h hw Γ' hle hnew hs (hU hle hs)).toVT

namespace SharedSubtypeVTB.UpToSat

variable {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}

/-- The bounded views up to saturation are kept by an extension of the context by orderings of a
    lifetime not hidden below a hidden one (`SharedSubtypeVT.UpToSat.ext`). -/
theorem ext {Γ₁ : LftCtx} (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ)
    (hle : BC.Ctx.Le Γ Γ₁) (hnew : Γ.NewHiddenFacts Γ₁) (hh : Γ₁.hidden = Γ.hidden) :
    SharedSubtypeVTB.UpToSat U D Δ Γ₁ m v τ := by
  intro hw Γ' hle' hnew' hsat hsatU
  rw [hh] at hsat hsatU
  exact h hw Γ' (hle.trans hle') (hnew.trans hh hnew') hsat hsatU

/-- A bounded view transport that holds in every weakening of the context, along which the hidden
    constraints justified inside the values below the mode and below the bounds are kept, keeps
    the bounded views up to saturation (`SharedSubtypeVT.UpToSat.map`). -/
theorem map {U' : List (Option Lifetime)} {u : Value}
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ)
    (hsat : ∀ Γ' : LftCtx, Value.SatBelow Γ' Γ.hidden m u → Value.SatBelow Γ' Γ.hidden m v)
    (hsatU : ∀ Γ' : LftCtx, Value.SatBelowBound Γ' Γ.hidden U' u →
      Value.SatBelowBound Γ' Γ.hidden U v)
    (hf : ∀ Γ' : LftCtx, BC.Ctx.Le Γ Γ' →
      SharedSubtypeVTB U D Δ Γ' m v τ → SharedSubtypeVTB U' D Δ Γ' m u τ) :
    SharedSubtypeVTB.UpToSat U' D Δ Γ m u τ :=
  fun hw Γ' hle hnew hs hsU => hf Γ' hle (h hw Γ' hle hnew (hsat Γ' hs) (hsatU Γ' hsU))

/-- At a state whose shared loans are saturated, the bounded view of a value below one of them,
    seen in a mode below the loan's lifetime, holds in the context itself. -/
theorem atLoan {π_l : Path} {vis : Bool} {ℓ : LoanId} {β : Option Lifetime} {α₀ : Lifetime}
    {Ω : Env} (h : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v τ)
    (hw : BC.Value.WellFormed D Δ.toBC τ) (hsatL : Env.LoansHiddenSat Γ Ω)
    (hl : EnvRead Ω π_l (.shrLoan vis ℓ β v)) (hα : LftLe Γ (some α₀) β)
    (hb : Value.BoundAt Ω U v) :
    SharedSubtypeVTB U D Δ Γ (.sharedExists (some α₀)) v τ :=
  h.here hw (hsatL.satBelow hl hα) (hsatL.satBelowBound_of_admissible hb.admissible)

end SharedSubtypeVTB.UpToSat

end BorrowCheck.LLBCA

end
