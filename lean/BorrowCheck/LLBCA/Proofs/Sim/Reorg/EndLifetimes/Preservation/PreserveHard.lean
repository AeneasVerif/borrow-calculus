module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvSubtype

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only (proof helper): every reserved borrow of `w` comes from a reserved borrow of `v`
    with the same initial reservation lifetime, a reservation lifetime below and a borrow
    lifetime above (in `K`). -/
def Value.RBOrigin (K : BC.LftCtx) (v w : Value) : Prop :=
  ∀ P res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f,
    Read w P (.resBorrow res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f) →
    ∃ Q res₁ ℓ₁ α τ_p₁ τ_s₁ β₀₁ β τ_f_0₁ τ_f₁,
      Read v Q (.resBorrow res₁ ℓ₁ α₀ α τ_p₁ τ_s₁ β₀₁ β τ_f_0₁ τ_f₁) ∧
      BC.LftLe K (some α) (some α') ∧ BC.LftLe K β' β

theorem Value.RBOrigin.refl {K : BC.LftCtx} {v : Value} : Value.RBOrigin K v v :=
  fun P res ℓ _ α' τ_p τ_s β₀ β' τ_f_0 τ_f hr =>
    ⟨P, res, ℓ, α', τ_p, τ_s, β₀, β', τ_f_0, τ_f, hr, .refl rfl, .refl rfl⟩

theorem Value.RBOrigin.trans {K : BC.LftCtx} {u v w : Value} (h₁ : Value.RBOrigin K u v)
    (h₂ : Value.RBOrigin K v w) : Value.RBOrigin K u w := by
  intro P res ℓ α₀ α'' τ_p τ_s β₀ β'' τ_f_0 τ_f hr
  obtain ⟨Q, res₁, ℓ₁, α', τ_p₁, τ_s₁, β₀₁, β', τ_f_0₁, τ_f₁, hr₁, hα₁, hβ₁⟩ :=
    h₂ P res ℓ α₀ α'' τ_p τ_s β₀ β'' τ_f_0 τ_f hr
  obtain ⟨R, res₂, ℓ₂, α, τ_p₂, τ_s₂, β₀₂, β, τ_f_0₂, τ_f₂, hr₂, hα₂, hβ₂⟩ :=
    h₁ Q res₁ ℓ₁ α₀ α' τ_p₁ τ_s₁ β₀₁ β' τ_f_0₁ τ_f₁ hr₁
  exact ⟨R, res₂, ℓ₂, α, τ_p₂, τ_s₂, β₀₂, β, τ_f_0₂, τ_f₂, hr₂, .trans hα₂ hα₁, .trans hβ₁ hβ₂⟩

/-- The origins of the reserved borrows of `w` in a value read in `v` are origins in `v`. -/
theorem Value.RBOrigin.of_read {K : BC.LftCtx} {v s w : Value} {Q : PathElems}
    (hs : Read v Q s) (h : Value.RBOrigin K s w) : Value.RBOrigin K v w := by
  intro P res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f hr
  obtain ⟨R, res₁, ℓ₁, α, τ_p₁, τ_s₁, β₀₁, β, τ_f_0₁, τ_f₁, hr₁, hα, hβ⟩ :=
    h P res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f hr
  exact ⟨Q ++ R, res₁, ℓ₁, α, τ_p₁, τ_s₁, β₀₁, β, τ_f_0₁, τ_f₁, hs.append hr₁, hα, hβ⟩

/-- A value which is not a reserved borrow and whose children have origins in `v`. -/
theorem Value.RBOrigin.of_children {K : BC.LftCtx} {v w : Value}
    (hnot : ∀ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      w ≠ .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f)
    (hch : ∀ e c, w.childAt e = some c → ∃ Q s, Read v Q s ∧ Value.RBOrigin K s c) :
    Value.RBOrigin K v w := by
  intro P res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f hr
  cases P with
  | nil => exact (hnot res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f (hr.det (.base rfl rfl)).symm).elim
  | cons e P' =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨Q, s, hs, ho⟩ := hch e c hc
      exact (Value.RBOrigin.of_read hs ho) P' res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f hrc

/-- A value which is not a reserved borrow and whose only child (at `e`) is `w_c`. -/
theorem Value.RBOrigin.of_oneChild {K : BC.LftCtx} {v w w_c s : Value} {e : PathElem}
    {Q : PathElems}
    (hnot : ∀ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      w ≠ .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f)
    (hch : ∀ e' c, w.childAt e' = some c → e' = e ∧ c = w_c)
    (hs : Read v Q s) (h : Value.RBOrigin K s w_c) : Value.RBOrigin K v w :=
  Value.RBOrigin.of_children hnot fun e' c hc => by
    obtain ⟨-, rfl⟩ := hch e' c hc
    exact ⟨Q, s, hs, h⟩

/-- A value without children which is not a reserved borrow has no reserved borrow. -/
theorem Value.RBOrigin.of_leaf {K : BC.LftCtx} {v w : Value}
    (hnot : ∀ res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
      w ≠ .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f)
    (hch : ∀ e, w.childAt e = none) : Value.RBOrigin K v w :=
  Value.RBOrigin.of_children hnot fun e c hc => by simp [hch e] at hc

/-- **Subtyping only moves reserved borrows**: every reserved borrow of the target comes from
    one of the source (Subtype-ReservedBorrow: `α ≤ α'`, `β' ≤ β`, same `α₀`). -/
theorem Value.RBOrigin.of_subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (h : Subtype D Δ Γ Α Λ v v') :
    Value.RBOrigin Γ.ctx v v' := by
  induction h with
  | refl he => subst he; exact Value.RBOrigin.refl
  | transRule _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | literalValue hv hv' =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | deadMutBorrow hv hv' _ _ _ =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .deref) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.deref] _) ih
  | cyclicMutBorrow hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .cycle) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.cycle] _) ih
  | shrBorrow hv hv' _ _ =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | deadShrBorrow hv hv' _ _ =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | mutLoan hv hv' _ _ _ _ =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | cyclicMutLoan hv hv' _ _ _ _ =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | virtualMutLoan hv hv' _ _ _ _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | fakeMutLoan hv hv' _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | fakeMutLoanDeadLeft hv _ _ ih =>
      subst hv
      exact Value.RBOrigin.of_read (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | shrLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | resBorrow hv hv' hα hβ _ _ _ _ =>
      subst hv hv'
      intro P res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f hr
      cases P with
      | nil =>
        cases hr.det (.base rfl rfl)
        exact ⟨[], _, _, _, _, _, _, _, _, _, .base rfl rfl, hα, hβ⟩
      | cons e P' =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResBorrow hv hv' _ _ _ _ =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | activatedResBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | activatedResBorrowLeft hv _ _ _ ih =>
      subst hv
      exact Value.RBOrigin.of_read (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | activatedResBorrowRight hv' _ =>
      subst hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (.base rfl rfl) Value.RBOrigin.refl
  | resLoan hv hv' _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | cyclicResLoan hv hv' _ _ _ _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | activatedResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | activatedResLoanLeft hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | activatedResLoanRight hv' _ _ _ _ =>
      subst hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (.base rfl rfl) Value.RBOrigin.refl
  | ghost hv hv' _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | box hv hv' _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .deref) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.deref] _) ih
  | fnPtr hv hv' _ _ =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | bot hv hv' _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .bot) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc)
        (.base rfl rfl) ih
  | botBotEmpty hv hv' _ =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | botBotValue hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .bot) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.bot] _) ih
  | shrLoanDeadLeft hv _ _ ih =>
      subst hv
      exact Value.RBOrigin.of_read (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _) ih
  | virtualMutLoanRight hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (.base rfl rfl) ih
  | fakeMutLoanRight hv hv' _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (.base rfl rfl) ih
  | shrLoanRight hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        (.base rfl rfl) ih
  | symbolicElim hv hv' =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | symbolicSubtype hv hv' _ _ =>
      subst hv hv'
      exact Value.RBOrigin.of_leaf (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  | ifThenElse hv hv' _ _ ih =>
      subst hv hv'
      exact Value.RBOrigin.of_oneChild (e := .ifThenElse) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c hc => by
          cases e with
          | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hc
            exact ⟨rfl, hc.symm⟩
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc)
        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.ifThenElse] _) ih
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      refine Value.RBOrigin.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) ?_
      intro e c hc
      cases e with
      | field i =>
        simp only [Value.childAt] at hc
        obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
        exact ⟨[.field i], _, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hlen ▸ hi], .base rfl rfl⟩,
          ih i (hlen ▸ hi)⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt hv hv' _ _ _ _ _ hlen _ _ ih =>
      subst hv hv'
      refine Value.RBOrigin.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) ?_
      intro e c hc
      cases e with
      | field i =>
        simp only [Value.childAt] at hc
        obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
        exact ⟨[.field i], _, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hlen ▸ hi], .base rfl rfl⟩,
          ih i (hlen ▸ hi)⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoanDeadLeft vl hv _ hlen h0 hn _ _ ih =>
      subst hv h0 hn
      have hchain : ∀ k (hk : k < vl.length), Value.RBOrigin Γ.ctx vl[0] vl[k] := by
        intro k hk
        induction k with
        | zero => exact Value.RBOrigin.refl
        | succ k ihk => exact (ihk (by omega)).trans (ih k (by omega))
      exact Value.RBOrigin.of_read (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩ : Read _ [.loan] _)
        (hchain _ (by omega))

/-- The reserved borrows at the end of a subtyped value sequence come from those of its start. -/
theorem subtypedValSequence.rbOrigin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γe : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v_r : Value} {τs : List BC.Value}
    (hseq : subtypedValSequence D Δ Γe Α Λ v τs v_r) : Value.RBOrigin Γe.ctx v v_r := by
  induction τs generalizing v Λ with
  | nil =>
    cases hseq
    exact Value.RBOrigin.refl
  | cons τ τs ih =>
    obtain ⟨v', hsub, -, -, hrest⟩ := hseq
    exact (Value.RBOrigin.of_subtype hsub).trans (ih hrest)

/-- Lean-only (proof helper): the hidden-implication parts of the reserved-borrow conjunct of
    `hidden_wf` for the reserved borrows of `v` (a hidden `α` or `β?` is the initial
    reservation lifetime). For a restored value, these are the future-view L-RB conjunct of
    `hidden_wf` at the reserved borrows of the latest stored view. -/
def Value.RBsHiddenOk (K : LftCtx) (v : Value) : Prop :=
  ∀ P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
    Read v P (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) →
    (α ∈ K.hidden → α = α₀) ∧ (∀ b, β = some b → b ∈ K.hidden → b = α₀)

/-- Lean-only (proof helper): the borrow-lifetime clause of the reserved-borrow conjunct for the
    reserved borrows of `v` whose initial reservation lifetime is hidden (no visible lifetime
    lies above a hidden one, so the clause cannot be moved along `β' ≤ β`). -/
def Value.RBsHiddenBorrowOk (K : LftCtx) (v : Value) : Prop :=
  ∀ P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f,
    Read v P (.resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f) →
    α₀ ∈ K.hidden → BC.LftDead K β ∨ BC.LftLe K (some α₀) β

/-- The reserved-borrow conjunct moves along `α ≤ α'`, `β' ≤ β` once the moved lifetimes satisfy
    the hidden-lifetime clauses (the borrow-lifetime clause needs a visible upper bound, which
    a hidden `α₀` cannot have: hence the last hypothesis). -/
theorem HiddenRBOk.of_origin {K : LftCtx} {α₀ α α' : Lifetime} {β β' : Option Lifetime}
    (h : HiddenRBOk K α₀ α β) (hα : BC.LftLe K (some α) (some α'))
    (hβ : BC.LftLe K β' β) (hαh : α' ∈ K.hidden → α' = α₀)
    (hβh : ∀ b, β' = some b → b ∈ K.hidden → b = α₀)
    (hα₀ : α₀ ∈ K.hidden → BC.LftDead K β' ∨ BC.LftLe K (some α₀) β') :
    HiddenRBOk K α₀ α' β' := by
  obtain ⟨⟨hα₀α, -⟩, hβhid, hβc⟩ := h
  refine ⟨⟨.trans hα₀α hα, hαh⟩, hβh, ?_⟩
  rcases hβc with hd | hl | ⟨γ, hγ, hne, h₁, h₂⟩
  · exact Or.inl (hd.leDead hβ)
  · by_cases hβeq : β' = β
    · subst hβeq
      exact Or.inr (Or.inl hl)
    · cases β with
      | none => exact Or.inl (BC.LftDead.empty.leDead hβ)
      | some b =>
        by_cases hbd : BC.LftDead K (some b)
        · exact Or.inl (hbd.leDead hβ)
        · by_cases hbh : b ∈ K.hidden
          · have hb : b = α₀ := hβhid b rfl hbh
            subst hb
            rcases hα₀ hbh with hd' | hl'
            · exact Or.inl hd'
            · exact Or.inr (Or.inl hl')
          · refine Or.inr (Or.inr ⟨b, ?_, fun he => hβeq he.symm, hl, hβ⟩)
            have hlive : b ∈ K.live := by
              by_contra hn
              exact hbd (.mem hn)
            exact Finset.mem_sdiff.mpr ⟨hlive, hbh⟩
  · by_cases hγβ : some γ = β'
    · subst hγβ
      exact Or.inr (Or.inl h₁)
    · exact Or.inr (Or.inr ⟨γ, hγ, hγβ, h₁, .trans hβ h₂⟩)

/-- The reserved-borrow conjunct of `hidden_wf` for a value whose reserved borrows come from
    those of a value satisfying it, given the hidden-lifetime clauses for its own. -/
theorem Value.HiddenRBs.of_rbOrigin {K : LftCtx} {v w : Value}
    (ho : Value.RBOrigin K.toLftCtx v w) (h : v.HiddenRBs K) (hw : w.RBsHiddenOk K)
    (hwβ : w.RBsHiddenBorrowOk K) : w.HiddenRBs K := by
  intro P res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f hr
  obtain ⟨Q, res₁, ℓ₁, α, τ_p₁, τ_s₁, β₀₁, β, τ_f_0₁, τ_f₁, hr₁, hα, hβ⟩ :=
    ho P res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f hr
  obtain ⟨hαh, hβh⟩ := hw P res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f hr
  exact (h Q res₁ ℓ₁ α₀ α τ_p₁ τ_s₁ β₀₁ β τ_f_0₁ τ_f₁ hr₁).of_origin hα hβ hαh hβh
    (hwβ P res ℓ α₀ α' τ_p τ_s β₀ β' τ_f_0 τ_f hr)

/-- The reserved-borrow conjunct of `hidden_wf` along a subtyped value sequence in `K` (the
    restorations run in `ext(kill(Γ, Α))`), given the hidden-implication parts for the reserved
    borrows of the result and, when their initial reservation lifetime is hidden, the
    borrow-lifetime clause (FALSE without it: a hidden `α₀ = β = h` and
    Subtype-ReservedBorrow shortening `β` to a visible `g ≤ h`, with `h ≰ g`). -/
theorem subtypedValSequence.hiddenRBs {D : BC.DeclCtx} {Δ : TyVarCtx} {K : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v_r : Value} {τs : List BC.Value}
    (hseq : subtypedValSequence D Δ (.ext K) Α Λ v τs v_r)
    (h : v.HiddenRBs K) (hw : v_r.RBsHiddenOk K) (hwβ : v_r.RBsHiddenBorrowOk K) :
    v_r.HiddenRBs K :=
  Value.HiddenRBs.of_rbOrigin hseq.rbOrigin h hw hwβ

/-- A value without children which is not a reserved borrow satisfies the reserved-borrow
    conjunct of `hidden_wf`. -/
theorem Value.HiddenRBs.deadMutBorrow {Γ : LftCtx} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime} :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs).HiddenRBs Γ := by
  refine Value.HiddenRBs.of_not_read fun P _ _ _ _ _ _ _ _ _ _ hr => ?_
  cases P with
  | nil => cases hr.det (.base rfl rfl)
  | cons e P' =>
    obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- A fake mutable loan of a value satisfying the reserved-borrow conjunct satisfies it. -/
theorem Value.HiddenRBs.fakeMutLoan {Γ : LftCtx} {α : Option Lifetime} {v : Value}
    (h : v.HiddenRBs Γ) : (Value.fakeMutLoan α v).HiddenRBs Γ :=
  Value.HiddenRBs.of_oneChild (e := .loan) (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e' c hc => by
      cases e' with
      | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact ⟨rfl, hc.symm⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc) h

/-- A mutable loan has no child, so it satisfies the reserved-borrow conjunct. -/
theorem Value.HiddenRBs.mutLoan {Γ : LftCtx} {vis : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).HiddenRBs Γ :=
  Value.HiddenRBs.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e c hc => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)

/-- A cyclic reserved borrow has no child, so it satisfies the reserved-borrow conjunct. -/
theorem Value.HiddenRBs.cyclicResBorrow {Γ : LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} :
    (Value.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs).HiddenRBs Γ :=
  Value.HiddenRBs.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e c hc => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)

/-- A cyclic mutable loan has no child, so it satisfies the reserved-borrow conjunct. -/
theorem Value.HiddenRBs.cyclicMutLoan {Γ : LftCtx} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value} :
    (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).HiddenRBs Γ :=
  Value.HiddenRBs.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e c hc => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)

/-- A cyclic mutable borrow of a value satisfying the reserved-borrow conjunct satisfies it. -/
theorem Value.HiddenRBs.cyclicMutBorrow {Γ : LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value}
    (h : v.HiddenRBs Γ) : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v).HiddenRBs Γ :=
  Value.HiddenRBs.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e c hc => by
      cases e with
      | cycle =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc ▸ h
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc)

/-- A ghost of a value satisfying the reserved-borrow conjunct satisfies it. -/
theorem Value.HiddenRBs.ghost {Γ : LftCtx} {v : Value} {ηs : List Lifetime}
    (h : v.HiddenRBs Γ) : (Value.ghost v ηs).HiddenRBs Γ :=
  Value.HiddenRBs.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e c hc => by
      cases e with
      | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)

/-- A mutable borrow of a value satisfying the reserved-borrow conjunct satisfies it. -/
theorem Value.HiddenRBs.mutBorrow {Γ : LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (h : v.HiddenRBs Γ) : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).HiddenRBs Γ :=
  Value.HiddenRBs.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e c hc => by
      cases e with
      | deref =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc ▸ h
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)

/-- An activated reserved borrow over a value satisfying the reserved-borrow conjunct
    satisfies it. -/
theorem Value.HiddenRBs.activatedResBorrow {Γ : LftCtx} {α β : Option Lifetime}
    {τ_p τ_f : BC.Value} {v : Value}
    (h : v.HiddenRBs Γ) : (Value.activatedResBorrow α τ_p β τ_f v).HiddenRBs Γ :=
  Value.HiddenRBs.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e c hc => by
      cases e with
      | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)

/-- An activated reserved loan over a value satisfying the reserved-borrow conjunct
    satisfies it. -/
theorem Value.HiddenRBs.activatedResLoan {Γ : LftCtx} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {v : Value} {ηs : List Lifetime}
    (h : v.HiddenRBs Γ) : (Value.activatedResLoan α τ_p τ_c β τ_f v ηs).HiddenRBs Γ :=
  Value.HiddenRBs.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e c hc => by
      cases e with
      | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)

/-- A cyclic reserved loan of a value satisfying the reserved-borrow conjunct satisfies it. -/
theorem Value.HiddenRBs.cyclicResLoan {Γ : LftCtx} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (h : v.HiddenRBs Γ) : (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v).HiddenRBs Γ :=
  Value.HiddenRBs.of_children (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e c hc => by
      cases e with
      | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc ▸ h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)

theorem Env.ReorgInvariant.preserve_end_write {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω')
    (htransform :
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true →
      Value.EndTransform D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π)
        Ω.loanSet old new)
    /- The `ForgetSide`-guarded form of the forgettability transport (z15): the
       caller may assume that the write position's own index `Ω.alphaAt (Γ.killSet Alpha) π` and
       the index `Α` at which forgettability is asked are reconciled, which is
       what lets it move the replacement's well-formedness across with
       `Value.WellFormed.change_alpha`. The unguarded form implies it. -/
    (hnewForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Ω.alphaAt (Γ.killSet Alpha) π) Α old →
      LftMultiset.ShiftLe Y Y' old.hiddenOf new.hiddenOf →
      old.hiddenOf ≤ Y →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y' inside new)
    (hback :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewNoHard :
      old.NoHardPendingIn (Γ.killSet Alpha) →
      new.NoHardPendingIn (Γ.killSet Alpha))
    (hnewCovered :
      old.HardHeadLive (Γ.killSet Alpha) →
      (∀ e c, old.childAt e = some c → c.HardCovered D Δ (Γ.killSet Alpha)) →
      new.HardCovered D Δ (Γ.killSet Alpha))
    (hnewFrozen :
      old.FrozenValue (Γ.killSet Alpha) →
      new.FrozenValue (Γ.killSet Alpha))
    (hvalid' : Env.AllValidLifetimes Γ Ω')
    (hfrozen' : Env.OuterFramesFrozen Γ Ω')
    (hend' : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r)
    (hnoVar : PathElem.var ∉ π.projs)
    (hpayloads : Call.varPayloads new = Call.varPayloads old)
    (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ Ω.hiddenAdt → x ∈ old.hiddenAdt)
    (hnewM : new.hiddenAdtM ≤ old.hiddenAdtM)
    (hnewRet : new.retained.toFinset ⊆ old.hiddenOf.toFinset)
    /- The BC side of the replacement in `toBC(Γ)`: the subtyping that produced it comes from
       BC, so the views and image lifetimes it introduces are not hidden. -/
    (hnewBack : Value.HeadReadsBackFree (Γ.killSet Alpha) Γ.hidden
      (Ω.alphaAt (Γ.killSet Alpha) π) new (Ω.alphaAt (Γ.killSet Alpha) π) old)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ Γ.hidden)
    /- The leaf obligations of the replacement for the typings re-established along the write
       path (`HasType.endWrite_back`). -/
    (hnewLeaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    /- The reserved-borrow conjunct of `hidden_wf` for the replacement. -/
    (hnewRB : new.HiddenRBs (Γ.killSet Alpha)) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hnewWf : ∀ {mode : Bool}, (true = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode →
      new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode := by
    intro mode hm
    have hmt : mode = true := hm rfl
    subst hmt
    exact fun hwf => (htransform hwf).targetWf
  have hnewVal : new.AllValidLifetimes Γ := hvalid'.read hwrite.read_written
  have hgrowP : ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf) :=
    EnvRead.growAlong_of_distinct hread hwrite hinv.hiddenInv.hiddenDistinct hnewM hnewHidden.le
  have hlocalPres :=
    hwrite.endWrite_preserves_transport_side hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hread hnewWf (fun hs hsh hc _ hf => hnewForget hs hsh hc hf) hnewEndable hnewNoHard
      hnewCovered
      hnewFrozen hback hnewOrigin
      hinv.allValid hnewVal hnewHidden hnewFresh (Value.newBC_killSet hnewBC)
      (hinv.hiddenOf_live hhid) hnewLeaf hgrowP
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ (Γ.killSet Alpha) ∅ true := by
    intro root target hlook hwriteValue
    /- At the root the environment-level descent index is the value-level one. -/
    simp only [Env.alphaAt, hlook] at hnewWf hnewForget
    obtain ⟨⟨binder, root₀⟩, hget, hvalue⟩ :=
      Option.map_eq_some_iff.mp hlook
    simp only at hvalue
    subst root₀
    have hrootWf :=
      hinv.wellFormed.bindingsWf (binder, root)
        (List.mem_of_getElem? hget)
    exact (Value.endWrite_preserves_transport_side (hidden := true)
      hinv.wellFormed.declsWf
      hrootWf (fun hhidden => by simp at hhidden)
      (by
        cases hread with
        | base hlook' hreadValue =>
            have hrootEq :=
              Option.some.inj (hlook.symm.trans hlook')
            subst root
            exact hreadValue)
      hwriteValue (fun {mode} hm => hnewWf (fun _ => hm rfl))
      (fun hs hsh hc _ hf => hnewForget hs hsh hc hf) hnewEndable hnewFrozen
      hback hnewOrigin (hinv.allValid (binder, root) (List.mem_of_getElem? hget)) hnewVal
      hnewHidden (fun x hx hr => hnewFresh x hx
        (EnvRead.hiddenAdt_subset (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl)) hr))
      (Value.newBC_killSet hnewBC)
      (hinv.read_hiddenOf_live hhid (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl))) hnewLeaf
      (hgrowP hlook)).wellFormed
  obtain ⟨hwf', hnosb'⟩ :=
    hwrite.endWrite_rootPreserves
      hinv.wellFormed hnosb
      hread
      htransform htargetRootWf
      hstep.symbolicOrigin hstep.conditionalOrigin
  exact ⟨⟨hinv.group, hlocalPres.endable,
    hvalid', hfrozen', ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', hlocalPres.anonDroppable,
    Env.CyclicPairsSameFrame.envWrite hinv.cyclicPairsSameFrame
      hinv.wellFormed hwf' hwrite,
    Env.CyclicResPairsUnderVar.envWrite_no_var hinv.cyclicResPairsUnderVar hinv.wellFormed hwf'
      hread hwrite hnoVar hpayloads,
    hstep.borrowDepAcyclic hinv.borrowDepAcyclic,
    (by
      have hsub : Ω'.hiddenOf.toFinset ⊆ Γ.hidden :=
        hwrite.hiddenOf_toFinset_subset hread hinv.hiddenInv.hiddenSub
          ((Value.hiddenOf_toFinset_subset_of hnewM hnewRet).trans
            (hread.hiddenOf_subset.trans hinv.hiddenInv.hiddenSub))
      have hreadsBack : Env.HeadReadsBackFree (Γ.killSet Alpha) Γ.hidden Ω' Ω :=
        hwrite.headReadsBackFree hread hnewBack
          (fun x hx => by
            rw [← Value.mem_hiddenAdtM] at hx ⊢
            exact Multiset.subset_of_le hnewM hx)
          hnewBC
      have hrest : Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω' ∧ Ω'.TransportHiddenFree :=
        ⟨hinv.hiddenInv.cyclicCover.of_headReadsBackFree hreadsBack,
          hinv.hiddenInv.transportFree.of_headReadsBackFree hreadsBack
            ((Env.hiddenAdt_subset_hiddenOf Ω').trans hsub)⟩
      exact ⟨hsub, hwrite.hiddenListsDistinct hread hinv.hiddenInv.hiddenDistinct hnewM,
        hrest.1, hrest.2, hinv.hiddenInv.hiddenRBs.write hnewRB hwrite,
        -- TODO(exadt-w3): the future-view conjunct after a hard ending step writing `new` over
        -- `old` at `π`: needs the caller's restoration tracking (the reserved borrows of `new`
        -- against the views of the holders above `π`, and the holders inside `new`).
        sorry⟩)⟩,
    hnosb'⟩

end BorrowCheck.LLBCA

end
