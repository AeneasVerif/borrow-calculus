/-
  BorrowCheck.LLBCA.Proofs.Typing.ViewSat — the shared views required by the simulation
  invariant up to the saturation of the hidden constraints (Lean-only).

  A shared view `v ⊑ τ` in `shared-exists(α₀)` may need hidden constraints `λ ≤ η` (`λ` below
  `α₀` and not hidden, `η` a hidden lifetime of an ADT value below `v`) that the lifetime context
  only entails after Reorg-AddHiddenConstraint steps: after ReorgEnd-MutableBorrow-Kill gives a
  value back below a live shared loan, or after `shc_close`. The simulation invariant therefore
  requires the shared views of the loans only in the extensions of the lifetime context in which
  the hidden constraints recorded below the mode hold (`SharedSubtypeVT.UpToSat`); the
  saturation of the hidden constraints yields such an extension. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.BC.Proofs.SubtypingBase

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only: every ordering entailed by `Γ'` but not by `Γ` relates a lifetime which is not
    hidden (in `Γ`) to a hidden one. Proof-only. -/
def LftCtx.NewHiddenFacts (Γ Γ' : LftCtx) : Prop :=
  ∀ a b : Option Lifetime, BC.LftLe Γ' a b → BC.LftLe Γ a b ∨
    ((∃ x, a = some x ∧ x ∉ Γ.hidden) ∧ ∃ y, b = some y ∧ y ∈ Γ.hidden)

/-- Lean-only: the hidden constraints of `v` recorded in `shared-exists(λ)` hold in `Γ'`, for
    every lifetime `λ` not in `H` and below the lifetime of the mode `m`. Proof-only. -/
def Value.SatBelowMode (Γ' : LftCtx) (H : Finset Lifetime) (m : BC.ExtSubtypeMode)
    (v : Value) : Prop :=
  ∀ ρ, m = .sharedExists (some ρ) → ∀ «λ» : Lifetime, «λ» ∉ H →
    BC.LftLe Γ' (some «λ») (some ρ) →
    ∀ c ∈ Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v,
      BC.LftLe Γ' (some c.shorter) (some c.longer)

/-- Lean-only: the values whose children `shared_hidden_constraints` does not visit (opaque
    payloads, contents of cyclic mutable borrows and of cyclic reserved loans). Proof-only. -/
def Value.ShcOpaque : Value → Prop
  | .var _ _ => True
  | .cyclicMutBorrow _ _ _ _ _ _ _ _ => True
  | .cyclicResLoan _ _ _ _ _ _ _ _ => True
  | _ => False

/-- Lean-only: the read path `P` below `v` only goes through values whose children
    `shared_hidden_constraints` visits. Proof-only. -/
def Value.ShcEdges (v : Value) (P : PathElems) : Prop :=
  ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (x : Value), P = P₁ ++ e :: P₂ →
    Read v P₁ x → ¬ x.ShcOpaque

theorem Value.ShcOpaque.cases {x : Value} (h : x.ShcOpaque) :
    (∃ a w, x = .var a w) ∨
    (∃ ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c w, x = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c w) ∨
    (∃ vis ℓ Α_c β₀ β τ_f τs w, x = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w) := by
  cases x with
  | var a w => exact Or.inl ⟨a, w, rfl⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c w =>
      exact Or.inr (Or.inl ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, w, rfl⟩)
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
      exact Or.inr (Or.inr ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, w, rfl⟩)
  | lit | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | ghost | box | adt | bot | fnPtr
  | ifThenElse => exact (h : False).elim

/-- Lean-only: every hidden constraint `λ ≤ η` justified inside `v` (as in
    `hidden_constraints_valid`, along a read path that `shared_hidden_constraints` visits) for a
    lifetime `λ` below `ρ` is entailed by `Γ'`. Proof-only. -/
def Value.PlainSatBelow (Γ' : LftCtx) (ρ : Lifetime) (v : Value) : Prop :=
  ∀ (lam η : Lifetime) (P : PathElems), BC.LftLe Γ' (some lam) (some ρ) →
    (∃ T n cons αs? τs vs ηs, Read v P (.adt T n cons αs? τs vs ηs) ∧ η ∈ ηs) →
    HiddenPathConds Γ' lam v P → v.ShcEdges P → BC.LftLe Γ' (some lam) (some η)

/-- Lean-only: the hidden constraints justified inside `v` below every lifetime `ρ` which is
    not hidden and is below the lifetime of the mode `m` are entailed by `Γ'`. Proof-only. -/
def Value.SatBelow (Γ' : LftCtx) (H : Finset Lifetime) (m : BC.ExtSubtypeMode) (v : Value) :
    Prop :=
  ∀ α₀ ρ : Lifetime, m = .sharedExists (some α₀) → ρ ∉ H → BC.LftLe Γ' (some ρ) (some α₀) →
    Value.PlainSatBelow Γ' ρ v

/-- Lean-only: the shared view `v ⊑ τ` in the mode `m` holds *up to the saturation of the
    hidden constraints*: in every lifetime context `Γ'` that extends `Γ` only by orderings of a
    lifetime which is not hidden below a hidden one (`LftCtx.NewHiddenFacts`), and in which the
    hidden constraints justified inside `v` below the mode, for the lifetimes which are not
    hidden, hold (`Value.SatBelow`). Proof-only. -/
def SharedSubtypeVT.UpToSat (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : BC.ExtSubtypeMode)
    (v : Value) (τ : BC.Value) : Prop :=
  BC.Value.WellFormed D Δ.toBC τ → ∀ Γ' : LftCtx, BC.Ctx.Le Γ Γ' → Γ.NewHiddenFacts Γ' →
    Value.SatBelow Γ' Γ.hidden m v → SharedSubtypeVT D Δ Γ' m v τ

theorem LftCtx.NewHiddenFacts.refl (Γ : LftCtx) : Γ.NewHiddenFacts Γ :=
  fun _ _ h => Or.inl h

theorem LftCtx.NewHiddenFacts.trans {Γ₁ Γ₂ Γ₃ : LftCtx} (hh : Γ₂.hidden = Γ₁.hidden)
    (h₁₂ : Γ₁.NewHiddenFacts Γ₂) (h₂₃ : Γ₂.NewHiddenFacts Γ₃) : Γ₁.NewHiddenFacts Γ₃ := by
  intro a b h
  rcases h₂₃ a b h with h₂ | hnew
  case inl => exact h₁₂ a b h₂
  case inr =>
    rw [hh] at hnew
    exact Or.inr hnew

/-- `PlainSatBelow` is transported to a value whose ADT values are read in the other at the
    same paths with the same hidden lists, and whose mutable borrows and reserved loans are read
    in the other at the same paths with the same initial lifetimes. -/
theorem Value.PlainSatBelow.of_reads {Γ' : LftCtx} {ρ : Lifetime} {u v : Value}
    (hadt : ∀ {P T n cons αs? τs vs ηs}, Read v P (.adt T n cons αs? τs vs ηs) →
      ∃ T' n' cons' αs'? τs' vs', Read u P (.adt T' n' cons' αs'? τs' vs' ηs))
    (hmb : ∀ {P ℓ α₀ α τ_p_0 τ_p v_c}, Read u P (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
      ∃ ℓ' α' τ'_p_0 τ'_p v'_c, Read v P (.mutBorrow ℓ' α₀ α' τ'_p_0 τ'_p v'_c))
    (hrl : ∀ {P res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs}, Read u P (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) →
      ∃ res' ℓ' α' τ'_p v'_c vis' β'₀ β' τ'_f τs',
        Read v P (.resLoan res' ℓ' α₀ α' τ'_p v'_c vis' β'₀ β' τ'_f τs'))
    (hop : ∀ {P x}, Read u P x → x.ShcOpaque → ∃ x', Read v P x' ∧ x'.ShcOpaque)
    (h : Value.PlainSatBelow Γ' ρ u) : Value.PlainSatBelow Γ' ρ v := by
  intro lam η P hle hadtv hP hE
  obtain ⟨T, n, cons, αs?, τs, vs, ηs, hr, hη⟩ := hadtv
  obtain ⟨T', n', cons', αs'?, τs', vs', hr'⟩ := hadt hr
  have hEu : u.ShcEdges P := by
    intro P₁ e P₂ x hP' hx hop'
    obtain ⟨x', hx', hop''⟩ := hop hx hop'
    exact hE P₁ e P₂ x' hP' hx' hop''
  refine h lam η P hle ⟨T', n', cons', αs'?, τs', vs', ηs, hr', hη⟩ ⟨?_, ?_, ?_, ?_⟩ hEu
  · intro P₁ P₂ ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hP' hr₁
    exact hEu P₁ .cycle P₂ _ hP' hr₁ trivial
  · intro P₁ P₂ vis ℓ Α_c β₀ β τ_f τs v_c hP' hr₁
    exact hEu P₁ .loan P₂ _ hP' hr₁ trivial
  · intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p v_c hP' hr₁
    obtain ⟨ℓ', α', τ'_p_0, τ'_p, v'_c, hr₁'⟩ := hmb hr₁
    exact hP.2.2.1 P₁ P₂ ℓ' α₀ α' τ'_p_0 τ'_p v'_c hP' hr₁'
  · intro P₁ P₂ res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs hP' hr₁
    obtain ⟨res', ℓ', α', τ'_p, v'_c, vis', β'₀, β', τ'_f, τs', hr₁'⟩ := hrl hr₁
    exact hP.2.2.2 P₁ P₂ res' ℓ' α₀ α' τ'_p v'_c vis' β'₀ β' τ'_f τs' hP' hr₁'

theorem Value.SatBelow.of_reads {Γ' : LftCtx} {H : Finset Lifetime} {m : BC.ExtSubtypeMode}
    {u v : Value}
    (hadt : ∀ {P T n cons αs? τs vs ηs}, Read v P (.adt T n cons αs? τs vs ηs) →
      ∃ T' n' cons' αs'? τs' vs', Read u P (.adt T' n' cons' αs'? τs' vs' ηs))
    (hmb : ∀ {P ℓ α₀ α τ_p_0 τ_p v_c}, Read u P (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
      ∃ ℓ' α' τ'_p_0 τ'_p v'_c, Read v P (.mutBorrow ℓ' α₀ α' τ'_p_0 τ'_p v'_c))
    (hrl : ∀ {P res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs}, Read u P (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) →
      ∃ res' ℓ' α' τ'_p v'_c vis' β'₀ β' τ'_f τs',
        Read v P (.resLoan res' ℓ' α₀ α' τ'_p v'_c vis' β'₀ β' τ'_f τs'))
    (hop : ∀ {P x}, Read u P x → x.ShcOpaque → ∃ x', Read v P x' ∧ x'.ShcOpaque)
    (h : Value.SatBelow Γ' H m u) : Value.SatBelow Γ' H m v :=
  fun α₀ ρ hm hρ hle => (h α₀ ρ hm hρ hle).of_reads hadt hmb hrl hop

namespace SharedSubtypeVT.UpToSat

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
  {τ : BC.Value}

/-- The view in `Γ` itself, when the hidden constraints recorded below the mode hold there
    (for instance, at a saturated context). -/
theorem here (h : SharedSubtypeVT.UpToSat D Δ Γ m v τ) (hw : BC.Value.WellFormed D Δ.toBC τ)
    (hsat : Value.SatBelow Γ Γ.hidden m v) : SharedSubtypeVT D Δ Γ m v τ :=
  h hw Γ (BC.Ctx.Le.refl _) (LftCtx.NewHiddenFacts.refl Γ) hsat

/-- The views up to saturation are kept by an extension of the context by orderings of a
    lifetime not hidden below a hidden one (Reorg-AddHiddenConstraint, `shc_close`). -/
theorem ext {Γ₁ : LftCtx} (h : SharedSubtypeVT.UpToSat D Δ Γ m v τ)
    (hle : BC.Ctx.Le Γ Γ₁) (hnew : Γ.NewHiddenFacts Γ₁) (hh : Γ₁.hidden = Γ.hidden) :
    SharedSubtypeVT.UpToSat D Δ Γ₁ m v τ := by
  intro hw Γ' hle' hnew' hsat
  rw [hh] at hsat
  exact h hw Γ' (hle.trans hle') (hnew.trans hh hnew') hsat

/-- A view transport that holds in every context, along which the hidden constraints justified
    inside the values below the mode are kept, keeps the views up to saturation. -/
theorem map {u : Value} (h : SharedSubtypeVT.UpToSat D Δ Γ m v τ)
    (hsat : ∀ Γ' : LftCtx, Value.SatBelow Γ' Γ.hidden m u → Value.SatBelow Γ' Γ.hidden m v)
    (hf : ∀ Γ' : LftCtx, BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m v τ → SharedSubtypeVT D Δ Γ' m u τ) :
    SharedSubtypeVT.UpToSat D Δ Γ m u τ :=
  fun hw Γ' hle hnew hs => hf Γ' hle (h hw Γ' hle hnew (hsat Γ' hs))

end SharedSubtypeVT.UpToSat

end BorrowCheck.LLBCA

end
