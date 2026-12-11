module

public import BorrowCheck.LLBCA.Proofs.RetargetLinks

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Every pinned mutable borrow of `source` is found in `target`, with the same loan, initial
    lifetime and initial view, through the same borrow trace, with a promised view that is a BC
    subtype of the source one (`Subtype-PinnedMutableBorrow`) and a content whose BC image is a
    BC subtype of the source one (the content is only rewritten by give-backs inside it). -/
structure Value.PinnedMutBorrowTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  readC : ∀ {Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value},
    Read source Q (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
    ∃ (Q' : PathElems) (β'_c : Option Lifetime) (τ'_p τ'_c : BC.Ty) (v'_c : Value),
      Read target Q' (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 τ'_p τ'_c v'_c) ∧
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q ∧
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p ∧
      BC.Subtype D Δ.toBC Γ ∅ v'_c.toBC v_c.toBC

theorem Value.PinnedMutBorrowTargets.read {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : source.PinnedMutBorrowTargets D Δ Γ target) {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hread : Read source Q (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)) :
    ∃ (Q' : PathElems) (β'_c : Option Lifetime) (τ'_p τ'_c : BC.Ty) (v'_c : Value),
      Read target Q' (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 τ'_p τ'_c v'_c) ∧
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q ∧
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p := by
  obtain ⟨Q', β'_c, τ'_p, τ'_c, v'_c, hr, ht, hp, -⟩ := h.readC hread
  exact ⟨Q', β'_c, τ'_p, τ'_c, v'_c, hr, ht, hp⟩

theorem Value.PinnedMutBorrowTargets.refl {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} :
    v.PinnedMutBorrowTargets D Δ Γ v := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hread
  exact ⟨Q, β_c, τ_p, τ_c, v_c, hread, rfl, .reflOld rfl, .reflOld rfl⟩

theorem Value.PinnedMutBorrowTargets.trans {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.PinnedMutBorrowTargets D Δ Γ v₁)
    (h₁₂ : v₁.PinnedMutBorrowTargets D Δ Γ v₂) :
    v₀.PinnedMutBorrowTargets D Δ Γ v₂ := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hread
  obtain ⟨Q₁, β₁, τ₁, c₁, v₁, hread₁, htrace₀₁, hτ₁, hv₁⟩ := h₀₁.readC hread
  obtain ⟨Q₂, β₂, τ₂, c₂, v₂, hread₂, htrace₁₂, hτ₂, hv₂⟩ := h₁₂.readC hread₁
  exact ⟨Q₂, β₂, τ₂, c₂, v₂, hread₂, htrace₁₂.trans htrace₀₁, BC.Subtype.trans hτ₂ hτ₁,
    BC.Subtype.trans hv₂ hv₁⟩

theorem Value.PinnedMutBorrowTargets.chain {Δ : TyVarCtx} {Γ : LftCtx}
    {vl : List Value} {n : Nat} {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.PinnedMutBorrowTargets D Δ Γ (vl[i]?.getD default) (vl[i + 1]?.getD default)) :
    source.PinnedMutBorrowTargets D Δ Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.PinnedMutBorrowTargets D Δ Γ (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.PinnedMutBorrowTargets.refl
    | succ i ih =>
        exact Value.PinnedMutBorrowTargets.trans (ih (by omega)) (hsteps i (by omega))
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

private theorem PathElems.borrowTrace_cons_congr {e : PathElem} {Q Q' : PathElems}
    (h : PathElems.borrowTrace Q' = PathElems.borrowTrace Q) :
    PathElems.borrowTrace (e :: Q') = PathElems.borrowTrace (e :: Q) := by
  unfold PathElems.borrowTrace at h ⊢
  simp only [List.filterMap_cons]
  rw [h]

private theorem PathElems.borrowTrace_cons_none {e : PathElem} {Q : PathElems}
    (he : e.borrowTrace? = none) :
    PathElems.borrowTrace (e :: Q) = PathElems.borrowTrace Q := by
  unfold PathElems.borrowTrace
  simp only [List.filterMap_cons, he]

/-- Children aligned edge by edge: a pinned borrow of `S` below an edge is found below the same
    edge of `T`. -/
theorem Value.PinnedMutBorrowTargets.ofChildren {Δ : TyVarCtx} {Γ : LftCtx} {S T : Value}
    (hroot : ∀ ℓ α₀ β_c p₀ p c v, S ≠ .pinnedMutBorrow ℓ α₀ β_c p₀ p c v)
    (h : ∀ e c, S.childAt e = some c →
      ∃ c', T.childAt e = some c' ∧ c.PinnedMutBorrowTargets D Δ Γ c') :
    S.PinnedMutBorrowTargets D Δ Γ T := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hread
  cases Q with
  | nil => exact (hroot _ _ _ _ _ _ _ (Read.det (Read.base rfl rfl) hread)).elim
  | cons e Q =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hread
      obtain ⟨c', hc', hcc⟩ := h e c hc
      obtain ⟨Q', β'_c, τ'_p, τ'_c, v'_c, hr', htrace, hτ, hv⟩ := hcc.readC hr
      exact ⟨e :: Q', β'_c, τ'_p, τ'_c, v'_c, Read.cons_iff.mpr ⟨c', hc', hr'⟩,
        PathElems.borrowTrace_cons_congr htrace, hτ, hv⟩

/-- `S` has a single child `c`, below a trace-free edge, whose pinned borrows are in `T`. -/
theorem Value.PinnedMutBorrowTargets.dropLeft {Δ : TyVarCtx} {Γ : LftCtx}
    {S T c : Value} {e : PathElem}
    (hS : ∀ e', S.childAt e' = if e' = e then some c else none)
    (he : e.borrowTrace? = none)
    (hroot : ∀ ℓ α₀ β_c p₀ p τ v, S ≠ .pinnedMutBorrow ℓ α₀ β_c p₀ p τ v)
    (h : c.PinnedMutBorrowTargets D Δ Γ T) : S.PinnedMutBorrowTargets D Δ Γ T := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hread
  rcases hread.single_child (Value.single_child_of_equations hS) with ⟨_, heq⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ _ heq).elim
  · obtain ⟨Q', β'_c, τ'_p, τ'_c, v'_c, hr', htrace, hτ, hv⟩ := h.readC hi
    exact ⟨Q', β'_c, τ'_p, τ'_c, v'_c, hr', htrace.trans (PathElems.borrowTrace_cons_none he).symm, hτ,
      hv⟩

/-- `T` has a child `c` below a trace-free edge that receives the pinned borrows of `S`. -/
theorem Value.PinnedMutBorrowTargets.addRight {Δ : TyVarCtx} {Γ : LftCtx}
    {S T c : Value} {e : PathElem}
    (hT : T.childAt e = some c)
    (he : e.borrowTrace? = none)
    (h : S.PinnedMutBorrowTargets D Δ Γ c) : S.PinnedMutBorrowTargets D Δ Γ T := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hread
  obtain ⟨Q', β'_c, τ'_p, τ'_c, v'_c, hr', htrace, hτ, hv⟩ := h.readC hread
  exact ⟨e :: Q', β'_c, τ'_p, τ'_c, v'_c, Read.cons_iff.mpr ⟨c, hT, hr'⟩,
    (PathElems.borrowTrace_cons_none he).trans htrace, hτ, hv⟩

/-- A value with no children and that is not a pinned borrow has none. -/
theorem Value.PinnedMutBorrowTargets.leaf {Δ : TyVarCtx} {Γ : LftCtx} {S T : Value}
    (hroot : ∀ ℓ α₀ β_c p₀ p c v, S ≠ .pinnedMutBorrow ℓ α₀ β_c p₀ p c v)
    (h : ∀ e, S.childAt e = none) :
    S.PinnedMutBorrowTargets D Δ Γ T :=
  Value.PinnedMutBorrowTargets.ofChildren hroot (fun e c hc => by rw [h e] at hc; cases hc)

theorem Value.PinnedMutBorrowOrigins.self {v : Value} : v.PinnedMutBorrowOrigins v := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hread
  exact ⟨Q, α₀, β_c, τ_p, τ_c, v_c, hread, rfl⟩

/-- Children aligned edge by edge: a pinned borrow of `T` below an edge comes from below the same
    edge of `S`. -/
theorem Value.PinnedMutBorrowOrigins.ofChildren {S T : Value}
    (hroot : ∀ ℓ α₀ β_c p₀ p c v, T ≠ .pinnedMutBorrow ℓ α₀ β_c p₀ p c v)
    (h : ∀ e c', T.childAt e = some c' →
      ∃ c, S.childAt e = some c ∧ c.PinnedMutBorrowOrigins c') :
    S.PinnedMutBorrowOrigins T := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hread
  cases Q with
  | nil => exact (hroot _ _ _ _ _ _ _ (Read.det (Read.base rfl rfl) hread)).elim
  | cons e Q =>
      obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp hread
      obtain ⟨c, hc, hcc⟩ := h e c' hc'
      obtain ⟨Q₀, β₀, β'_c, σ_p, σ_c, w_c, hr₀, htrace⟩ := hcc.read hr
      exact ⟨e :: Q₀, β₀, β'_c, σ_p, σ_c, w_c, Read.cons_iff.mpr ⟨c, hc, hr₀⟩,
        PathElems.borrowTrace_cons_congr htrace⟩

/-- A wrapper with a single child below `e` on both sides. -/
theorem Value.PinnedMutBorrowTargets.wrap {Δ : TyVarCtx} {Γ : LftCtx}
    {S T c c' : Value} {e : PathElem}
    (hS : ∀ e', S.childAt e' = if e' = e then some c else none)
    (hT : T.childAt e = some c')
    (hroot : ∀ ℓ α₀ β_c p₀ p τ v, S ≠ .pinnedMutBorrow ℓ α₀ β_c p₀ p τ v)
    (h : c.PinnedMutBorrowTargets D Δ Γ c') : S.PinnedMutBorrowTargets D Δ Γ T :=
  Value.PinnedMutBorrowTargets.ofChildren hroot (fun e' u hu => by
    obtain ⟨rfl, rfl⟩ := Value.single_child_of_equations hS hu
    exact ⟨c', hT, h⟩)

/-- A wrapper with a single child below `e` on both sides. -/
theorem Value.PinnedMutBorrowOrigins.wrap {S T c c' : Value} {e : PathElem}
    (hS : S.childAt e = some c)
    (hT : ∀ e', T.childAt e' = if e' = e then some c' else none)
    (hroot : ∀ ℓ α₀ β_c p₀ p τ v, T ≠ .pinnedMutBorrow ℓ α₀ β_c p₀ p τ v)
    (h : c.PinnedMutBorrowOrigins c') : S.PinnedMutBorrowOrigins T :=
  Value.PinnedMutBorrowOrigins.ofChildren hroot (fun e' u hu => by
    obtain ⟨rfl, rfl⟩ := Value.single_child_of_equations hT hu
    exact ⟨c, hS, h⟩)

/-- A pinned mutable borrow whose header is kept and whose content is transformed into one
    whose BC image is a subtype of the original one. -/
theorem Value.PinnedMutBorrowTargets.pinnedMutBorrow {Δ : TyVarCtx} {Γ : LftCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {c c' : Value}
    (h : c.PinnedMutBorrowTargets D Δ Γ c')
    (hsub : BC.Subtype D Δ.toBC Γ ∅ c'.toBC c.toBC) :
    (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c).PinnedMutBorrowTargets D Δ Γ
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c') := by
  constructor
  intro Q k γ₀ β_c σ_p_0 σ_p σ_c w hread
  cases Q with
  | nil =>
      have heq := Read.det hread (Read.base rfl rfl)
      injection heq with hk hγ hβ hσ₀ hσ hσc hw
      subst_vars
      exact ⟨[], _, _, _, _, Read.base rfl rfl, rfl, .reflOld rfl, hsub⟩
  | cons e Q =>
      obtain ⟨u, hu, hr⟩ := Read.cons_iff.mp hread
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hu
          subst u
          obtain ⟨Q', β'_c, τ'_p, τ'_c, v'_c, hr', htrace, hτ, hv⟩ := h.readC hr
          exact ⟨.deref :: Q', β'_c, τ'_p, τ'_c, v'_c, Read.cons_iff.mpr ⟨_, rfl, hr'⟩,
            PathElems.borrowTrace_cons_congr htrace, hτ, hv⟩
      | var | loan | ifThenElse | cycle | bot | field => simp [Value.childAt] at hu

/-- A pinned mutable borrow whose header is kept and whose content is transformed. -/
theorem Value.PinnedMutBorrowOrigins.pinnedMutBorrow
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {c c' : Value}
    (h : c.PinnedMutBorrowOrigins c') :
    (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c).PinnedMutBorrowOrigins
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c') := by
  constructor
  intro Q k γ₀ β_c σ_p_0 σ_p σ_c w hread
  cases Q with
  | nil =>
      have heq := Read.det hread (Read.base rfl rfl)
      injection heq with hk hγ hβ hσ₀ hσ hσc hw
      subst_vars
      exact ⟨[], _, _, _, _, _, Read.base rfl rfl, rfl⟩
  | cons e Q =>
      obtain ⟨u, hu, hr⟩ := Read.cons_iff.mp hread
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hu
          subst u
          obtain ⟨Q₀, β₀, β'_c, σ'_p, σ'_c, w_c, hr₀, htrace⟩ := h.read hr
          exact ⟨.deref :: Q₀, β₀, β'_c, σ'_p, σ'_c, w_c, Read.cons_iff.mpr ⟨_, rfl, hr₀⟩,
            PathElems.borrowTrace_cons_congr htrace⟩
      | var | loan | ifThenElse | cycle | bot | field => simp [Value.childAt] at hu

theorem Subtype.pinnedMutBorrowTargets {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v.PinnedMutBorrowTargets D Δ Γ v' := by
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ source target _ => source.PinnedMutBorrowTargets D Δ Γ target)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    constructor
    intro Q ℓ α₀ β_c p₀ p c w hr
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, ih⟩
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  case resLoan | activatedResLoan | activatedResBorrow =>
    intros
    subst_vars
    rename_i ih
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, ih⟩
      | var | deref | ifThenElse | cycle | bot | field => simp [Value.childAt] at hc
  case cyclicResLoan =>
    intros
    subst_vars
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, .refl⟩
      | var | deref | ifThenElse | cycle | bot | field => simp [Value.childAt] at hc
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v? hsource htarget hle hp hc
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      exact ⟨c, (Value.childAt_deadMutBorrow_eq e).symm.trans hc, .refl⟩
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v? hsource htarget hle hshared
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      exact ⟨c, (Value.childAt_deadShrBorrow_eq e).symm.trans hc, .refl⟩
  case resBorrow | cyclicResBorrow | shrBorrow | mutLoan
      | cyclicMutLoan | botBotEmpty =>
    intros
    subst_vars
    apply Value.PinnedMutBorrowTargets.leaf
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case activatedResLoanLeft | activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih
    apply Value.PinnedMutBorrowTargets.dropLeft (e := .loan)
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    exact Value.PinnedMutBorrowTargets.addRight (e := .loan) rfl rfl .refl
  case refl =>
    intro Α Λ source target heq
    subst target
    exact Value.PinnedMutBorrowTargets.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, ih⟩
      | var | loan | ifThenElse | cycle | bot | field => simp [Value.childAt] at hc
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, ih⟩
      | var | deref | ifThenElse | cycle | bot | field => simp [Value.childAt] at hc
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, ih⟩
      | var | deref | ifThenElse | cycle | bot | field => simp [Value.childAt] at hc
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    have hchain : inner.PinnedMutBorrowTargets D Δ Γ target := by
      have hzero : 0 < vl.length := by omega
      have hn : (τ_f :: τs).length < vl.length := by omega
      refine Value.PinnedMutBorrowTargets.chain (vl := vl) (n := (τ_f :: τs).length) ?_ ?_ ?_
      · rw [List.getElem?_eq_getElem hzero, hfirst]
      · rw [List.getElem?_eq_getElem hn, hlast]
      · intro i hi
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        exact ih i hi
    apply Value.PinnedMutBorrowTargets.dropLeft (e := .loan)
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact hchain
  case fakeMutLoanDeadLeft | shrLoanDeadLeft =>
    intros
    subst_vars
    rename_i ih
    apply Value.PinnedMutBorrowTargets.dropLeft (e := .loan)
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, ih⟩
      | var | deref | ifThenElse | cycle | bot | field => simp [Value.childAt] at hc
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, ih⟩
      | var | loan | ifThenElse | cycle | bot | field => simp [Value.childAt] at hc
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hc
          subst c
          have hi' : i < vs'.length := by omega
          exact ⟨vs'[i], by simp only [Value.childAt, List.getElem?_eq_getElem hi'], ih i hi⟩
      | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hsource htarget hT₀ hlenτ₀ harity₀ hτs₀
      hVV₀ hV'₀ hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hc
          subst c
          have hi' : i < vs'.length := by omega
          exact ⟨vs'[i], by simp only [Value.childAt, List.getElem?_eq_getElem hi'], ih i hi⟩
      | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hnone hlen hcomponents ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hc
          subst c
          have hi' : i < vs'.length := by omega
          exact ⟨vs'[i], by simp only [Value.childAt, List.getElem?_eq_getElem hi'], ih i hi⟩
      | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hlen hcomponents ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hc
          subst c
          have hi' : i < vs'.length := by omega
          exact ⟨vs'[i], by simp only [Value.childAt, List.getElem?_eq_getElem hi'], ih i hi⟩
      | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hsource htarget hlenτ' hcompat' hlen
      hcomponents hT hα hn hex hσ htyped ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hc
          subst c
          have hi' : i < vs'.length := by omega
          exact ⟨vs'[i], by simp only [Value.childAt, List.getElem?_eq_getElem hi'], ih i hi⟩
      | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hc
          subst c
          have hi' : i < vs'.length := by omega
          exact ⟨vs'[i], by simp only [Value.childAt, List.getElem?_eq_getElem hi'], ih i hi⟩
      | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih
    subst source
    subst target
    exact Value.PinnedMutBorrowTargets.addRight (e := .bot) rfl rfl ih
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, ih⟩
      | var | deref | loan | ifThenElse | cycle | field => simp [Value.childAt] at hc
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, ih⟩
      | var | deref | loan | ifThenElse | cycle | field => simp [Value.childAt] at hc
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, ih⟩
      | var | deref | loan | ifThenElse | cycle | field => simp [Value.childAt] at hc
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih
    subst target
    exact Value.PinnedMutBorrowTargets.addRight (e := .bot) rfl rfl ih
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih
    subst target
    exact Value.PinnedMutBorrowTargets.addRight (e := .bot) rfl rfl ih
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih
    subst source
    subst target
    exact Value.PinnedMutBorrowTargets.addRight (e := .loan) rfl rfl ih
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    exact Value.PinnedMutBorrowTargets.addRight (e := .loan) rfl rfl ih
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih
    subst source
    subst target
    exact Value.PinnedMutBorrowTargets.addRight (e := .loan) rfl rfl ih
  case cyclicMutBorrow =>
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc
    subst source
    subst target
    apply Value.PinnedMutBorrowTargets.ofChildren
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · intro e c hc
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          exact ⟨_, rfl, .refl⟩
      | var | deref | loan | ifThenElse | bot | field => simp [Value.childAt] at hc
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c σ_p_0 σ_p σ_c w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hk hγ hβc hσ₀ hσ hσc hw
        subst_vars
        exact ⟨[], β'_c, τ'_p, τ'_c, _, Read.base rfl rfl, rfl, hp, .reflOld rfl⟩
    | cons e Q =>
        obtain ⟨c, hchild, hr⟩ := Read.cons_iff.mp hread
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst c
            exact ⟨.deref :: Q, β_c, σ_p, σ_c, w, Read.cons_iff.mpr ⟨_, rfl, hr⟩, rfl, .reflOld rfl,
              .reflOld rfl⟩
        | var | loan | ifThenElse | cycle | bot | field => simp [Value.childAt] at hchild

theorem SubtypeSteps.pinnedMutBorrowTargets {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
    (h : SubtypeSteps D Δ Γ v v') : v.PinnedMutBorrowTargets D Δ Γ v' := by
  induction h with
  | refl => exact Value.PinnedMutBorrowTargets.refl
  | step hsub => exact hsub.pinnedMutBorrowTargets
  | trans _ _ ih₀₁ ih₁₂ => exact ih₀₁.trans ih₁₂

private theorem Read.pinnedMutBorrow_nonempty_trace {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c w : Value} {P : PathElems}
    (hr : Read (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) P w) (hn : P ≠ []) :
    0 < P.borrowTrace.length := by
  cases P with
  | nil => exact (hn rfl).elim
  | cons e P =>
      obtain ⟨child, hc, _⟩ := Read.cons_iff.mp hr
      cases e with
      | deref => simp [PathElems.borrowTrace, PathElem.borrowTrace?]
      | var | loan | cycle | bot | field | ifThenElse =>
          simp only [Value.childAt, reduceCtorEq] at hc

private theorem Read.pinnedMutBorrow_prefix_eq {root w : Value} {P Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hp : Read root P (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)) (hq : Read root Q w)
    (hpre : P <+: Q) (htrace : Q.borrowTrace = P.borrowTrace) : Q = P := by
  obtain ⟨R, rfl⟩ := PathElems.isPrefix_exists_append hpre
  obtain ⟨mid, hmid, htail⟩ := hq.split
  have he := hmid.det hp
  subst mid
  by_cases hR : R = []
  · subst R
    simp
  · have hpos := htail.pinnedMutBorrow_nonempty_trace hR
    have hlen := congrArg List.length htrace
    simp only [PathElems.borrowTrace_append, List.length_append] at hlen
    omega

/-- Two pinned mutable borrows of a value reached through the same borrow trace are at the same
    path. -/
theorem Read.pinnedMutBorrow_paths_eq_of_trace {root : Value} {P Q : PathElems}
    {ℓ ℓ' : LoanId} {α₀ α'₀ : Lifetime} {β_c β'_c : Option Lifetime}
    {τ_p_0 τ_p τ_c τ'_p_0 τ'_p τ'_c : BC.Ty} {v_c v'_c : Value}
    (hp : Read root P (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c))
    (hq : Read root Q (.pinnedMutBorrow ℓ' α'₀ β'_c τ'_p_0 τ'_p τ'_c v'_c))
    (htrace : Q.borrowTrace = P.borrowTrace) : Q = P := by
  have hbranches := PathElems.branches_eq_of_borrowTrace_eq htrace
  rcases Read.comparable_of_branches_comparable hp hq (Or.inl (by rw [hbranches])) with
    hpre | hpre
  · exact hp.pinnedMutBorrow_prefix_eq hq hpre htrace
  · exact (hq.pinnedMutBorrow_prefix_eq hp hpre htrace.symm).symm

theorem EnvRead.pinnedMutBorrow_paths_eq_of_trace {Ω : Env} {π π' : Path}
    {ℓ ℓ' : LoanId} {α₀ α'₀ : Lifetime} {β_c β'_c : Option Lifetime}
    {τ_p_0 τ_p τ_c τ'_p_0 τ'_p τ'_c : BC.Ty} {v_c v'_c : Value}
    (hp : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c))
    (hq : EnvRead Ω π' (.pinnedMutBorrow ℓ' α'₀ β'_c τ'_p_0 τ'_p τ'_c v'_c))
    (hpos : π.pos = π'.pos)
    (htrace : PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs) : π' = π := by
  obtain ⟨pos, P⟩ := π
  obtain ⟨pos', Q⟩ := π'
  change pos = pos' at hpos
  subst pos'
  cases hp with
  | @base source hl hp =>
      cases hq with
      | @base source' hl' hq =>
          have he := Option.some.inj (hl.symm.trans hl')
          subst source'
          have he := hp.pinnedMutBorrow_paths_eq_of_trace hq htrace
          change Q = P at he
          subst Q
          rfl

end BorrowCheck.LLBCA

end
