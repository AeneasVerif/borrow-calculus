module

public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Typing.LoanWrapper
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.BC.Proofs.Basic


@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Value.childAt_deadMutBorrow_eq {α β : Option Lifetime}
    {a b c d a' b' c' d' : BC.Ty} {v? : Option Value} (e : PathElem) :
    (Value.deadMutBorrow α a b c d v?).childAt e =
      (Value.deadMutBorrow β a' b' c' d' v?).childAt e := by
  cases v? with
  | none =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | some w =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl

theorem Value.childAt_deadShrBorrow_eq {α β : Option Lifetime}
    {a b a' b' : BC.Ty} {v? : Option Value} (e : PathElem) :
    (Value.deadShrBorrow α a b v?).childAt e = (Value.deadShrBorrow β a' b' v?).childAt e := by
  cases v? with
  | none =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | some w =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl

theorem Read.no_owned_read_of_loanFree {source target : Value} {P : PathElems}
    (h : Read source P target) (hf : source.loans = []) (hn : target.loans ≠ []) : False := by
  cases he : target.loans with
  | nil => exact hn he
  | cons ℓ ls =>
      have hm := h.loans_subset ℓ (by simp [he])
      rw [hf] at hm
      simp at hm

theorem Read.ifThenElse_payload {s : SymbolicId} {b : Bool} {v out : Value}
    {τ_i_0 τ : BC.Ty} {P : PathElems} (h : Read (.ifThenElse s b v τ_i_0 τ) P out)
    (hne : Value.ifThenElse s b v τ_i_0 τ ≠ out) :
    ∃ Q, P = .ifThenElse :: Q ∧ Read v Q out := by
  have hc : ∀ e, (Value.ifThenElse s b v τ_i_0 τ).childAt e =
      if e = .ifThenElse then some v else none := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  rcases h.single_child (Value.single_child_of_equations hc) with ⟨hp, he⟩ | hr
  · exact (hne he).elim
  · exact hr

private theorem listChain_getD {α : Type} [Inhabited α]
    {R : α → α → Prop} {xs : List α} {n : Nat}
    {source target : α}
    (hlen : xs.length = n + 1)
    (hfirst : xs[0] = source)
    (hlast : xs[n] = target)
    (hsteps : ∀ i (hi : i < n), R xs[i] xs[i + 1]) :
    xs[0]? = some source ∧ xs[n]? = some target ∧
      ∀ i, i < n →
        R (xs[i]?.getD default) (xs[i + 1]?.getD default) := by
  have hzero : 0 < xs.length := by omega
  have hn : n < xs.length := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hzero, hfirst]
  · rw [List.getElem?_eq_getElem hn, hlast]
  · intro i hi
    rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]
    exact hsteps i hi

private theorem subset_accumulatedLoanSet
    (Λ : Finset LoanId) (vs : List Value) (i : Nat) :
    Λ ⊆ accumulatedLoanSet Λ vs i := by
  unfold accumulatedLoanSet
  have foldSubset : ∀ (xs : List Value) (Λ : Finset LoanId),
      Λ ⊆ xs.foldl (fun loans v => loans ∪ v.loanSet) Λ := by
    intro xs
    induction xs with
    | nil => intro Λ; exact subset_rfl
    | cons v xs ih =>
        intro Λ
        exact Finset.Subset.trans Finset.subset_union_left
          (ih (Λ ∪ v.loanSet))
  exact foldSubset (vs.take i) Λ

/-- The latest future view stored by a mutable loan reachable inside a
    well-formed value is a well-formed BC type. -/
private theorem wf_latestFuture {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    {Α : BC.LftSet} {allowDead : Bool}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hread : Read v Q (.mutLoan vis ℓ α₀ α τ_f τs)) (hD : D.WellFormed := by assumption) :
    BC.Ty.WellFormedL D Δ.toBC (latestFuture τ_f τs) :=
  mutLoan_wf_view (hwf.read hread).choose_spec (latestFuture_mem τ_f τs)

/-- Membership in the index a shared loan hands to its payload. -/
private theorem mem_shrLoan_alpha {Α : BC.LftSet} {vis : Bool}
    {α γ : Option Lifetime} (hγ : γ ∈ Α) :
    γ ∈ (if vis then insert α Α else Α) := by
  cases vis with
  | false => simpa using hγ
  | true => exact Finset.mem_insert_of_mem hγ

/-- Inversion of that index: an element is either the loan's own lifetime, when
    the loan is visible, or an element of the ambient set. -/
private theorem shrLoan_alpha_cases {Α : BC.LftSet} {vis : Bool}
    {α γ : Option Lifetime} (hγ : γ ∈ (if vis then insert α Α else Α)) :
    γ = α ∨ γ ∈ Α := by
  cases vis with
  | false => exact Or.inr (by simpa using hγ)
  | true => exact Finset.mem_insert.mp hγ

/-- `Subtype-SharedLoan` hands the payload from the source loan's index to the
    target loan's. The move is legitimate because `α ≤ β`, and because a hidden
    target loan carries the rule's own subsumption-or-deadness side condition. -/
private theorem wf_shrLoan_step {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead vis vis' : Bool} {α β : Option Lifetime} {v : Value}
    (hle : BC.LftLe Γ α β)
    (hguard : vis' = false → BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ)
    (hwf : v.WellFormed D Δ Γ (if vis then insert α Α else Α) allowDead)
    (hHL : v.HiddenLive Γ) :
    v.WellFormed D Δ Γ (if vis' then insert β Α else Α) allowDead := by
  refine hwf.change_alpha (fun γ hγ => ?_) hHL
  rcases shrLoan_alpha_cases hγ with rfl | hγΑ
  · cases vis' with
    | true =>
        exact Or.inr ⟨β, Finset.mem_insert_self _ _, hle⟩
    | false =>
        rcases hguard rfl with hdead | ⟨δ, hδ, hβδ⟩
        · exact Or.inl (BC.LftDead.leDead hdead hle)
        · exact Or.inr ⟨δ, mem_shrLoan_alpha hδ, BC.LftLe.trans hle hβδ⟩
  · exact Or.inr ⟨γ, mem_shrLoan_alpha hγΑ, BC.LftLe.refl⟩

/-- `Subtype-SharedLoan-Dead-Left` drops the source loan, so the payload's index
    falls back to the ambient one; the loan's own lifetime is dead. -/
private theorem wf_shrLoan_drop {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead vis : Bool} {α : Option Lifetime} {v : Value}
    (hdead : BC.LftDead Γ α)
    (hwf : v.WellFormed D Δ Γ (if vis then insert α Α else Α) allowDead)
    (hHL : v.HiddenLive Γ) :
    v.WellFormed D Δ Γ Α allowDead := by
  refine hwf.change_alpha (fun γ hγ => ?_) hHL
  rcases shrLoan_alpha_cases hγ with rfl | hγΑ
  · exact Or.inl hdead
  · exact Or.inr ⟨γ, hγΑ, BC.LftLe.refl⟩

/-- `Subtype-SharedLoan-Right` introduces a fresh target loan around a value that
    was well formed at the ambient index; the index only grows. -/
private theorem wf_shrLoan_intro {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead vis : Bool} {α : Option Lifetime} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ (if vis then insert α Α else Α) allowDead :=
  hwf.mono_alpha (fun _ hγ => mem_shrLoan_alpha hγ)

inductive SubtypeSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Value → Value → Prop where
  | refl {v : Value} : SubtypeSteps D Δ Γ v v
  | step {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} :
      Subtype D Δ Γ Α Λ v v' → SubtypeSteps D Δ Γ v v'
  | trans {v₀ v₁ v₂ : Value} :
      SubtypeSteps D Δ Γ v₀ v₁ →
      SubtypeSteps D Δ Γ v₁ v₂ →
      SubtypeSteps D Δ Γ v₀ v₂

structure Value.MutLoanTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty},
    Read source Q (.mutLoan vis ℓ α₀ α τ_f τs) →
    ∃ (Q' : PathElems) (vis' : Bool) (β : Lifetime)
      (τs' : List BC.Ty),
      Read target Q' (.mutLoan vis' ℓ α₀ β τ_f τs') ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      ∃ Α : BC.LftSet,
        BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs)
          (latestFuture τ_f τs')

private theorem Value.MutLoanTargets.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} :
    v.MutLoanTargets D Δ Γ v := by
  constructor
  intro Q vis ℓ α₀ α τ_f τs hread
  exact ⟨Q, vis, α, τs, hread, rfl, .refl, ∅, .refl⟩

private theorem Value.MutLoanTargets.sameChildren {Δ : TyVarCtx} {Γ : LftCtx}
    {S T : Value} (hc : ∀ e, S.childAt e = T.childAt e)
    (hroot : ∀ vis ℓ α₀ α f ts, S ≠ .mutLoan vis ℓ α₀ α f ts) :
    S.MutLoanTargets D Δ Γ T := by
  constructor
  intro Q vis ℓ α₀ α f ts hr
  cases Q with
  | nil => exact (hroot _ _ _ _ _ _ (Read.det hr (Read.base rfl rfl)).symm).elim
  | cons e Q =>
      obtain ⟨c, hcS, hr'⟩ := Read.cons_iff.mp hr
      exact (Value.MutLoanTargets.refl (D := D) (Δ := Δ) (Γ := Γ) (v := T)).read
        (Read.cons_iff.mpr ⟨c, (hc e).symm.trans hcS, hr'⟩)

private theorem Value.MutLoanTargets.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutLoanTargets D Δ Γ v₁)
    (h₁₂ : v₁.MutLoanTargets D Δ Γ v₂) :
    v₀.MutLoanTargets D Δ Γ v₂ := by
  constructor
  intro Q vis ℓ α₀ α τ_f τs hread
  obtain ⟨Q₁, vis₁, β, τs₁, hread₁, hbranches₀₁, hαβ, Α₁, hτ₀₁⟩ :=
    h₀₁.read hread
  obtain ⟨Q₂, vis₂, γ, τs₂, hread₂, hbranches₁₂, hβγ, Α₂, hτ₁₂⟩ :=
    h₁₂.read hread₁
  exact ⟨Q₂, vis₂, γ, τs₂, hread₂,
    hbranches₁₂.trans hbranches₀₁,
    .trans hαβ hβγ,
    Α₁ ∪ Α₂,
    BC.Subtype.trans (hτ₀₁.mono_alpha Finset.subset_union_left)
      (hτ₁₂.mono_alpha Finset.subset_union_right)⟩

theorem Value.MutLoanTargets.chain {Δ : TyVarCtx}
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutLoanTargets D Δ Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutLoanTargets D Δ Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.MutLoanTargets D Δ Γ (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.MutLoanTargets.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.MutLoanTargets.trans (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

private theorem Value.MutLoanTargets.loanWrap {Δ : TyVarCtx} {Γ : LftCtx}
    {S T c c' : Value}
    (hS : ∀ e, S.childAt e = if e = .loan then some c else none)
    (hT : T.childAt .loan = some c')
    (hroot : ∀ vis ℓ α₀ α f ts, S ≠ .mutLoan vis ℓ α₀ α f ts)
    (h : c.MutLoanTargets D Δ Γ c') : S.MutLoanTargets D Δ Γ T := by
  constructor
  intro Q vis ℓ α₀ α f ts hr
  rcases hr.single_child (Value.single_child_of_equations hS) with ⟨hQ, he⟩ | ⟨Q, rfl, hinner⟩
  · exact (hroot _ _ _ _ _ _ he).elim
  · obtain ⟨Q', vis', β, ts', hr', hb, ha, ht⟩ := h.read hinner
    exact ⟨.loan :: Q', vis', β, ts', Read.cons_iff.mpr ⟨c', hT, hr'⟩, hb, ha, ht⟩

private theorem Value.MutLoanTargets.loanLeft {Δ : TyVarCtx} {Γ : LftCtx}
    {S c T : Value}
    (hS : ∀ e, S.childAt e = if e = .loan then some c else none)
    (hroot : ∀ vis ℓ α₀ α f ts, S ≠ .mutLoan vis ℓ α₀ α f ts)
    (h : c.MutLoanTargets D Δ Γ T) : S.MutLoanTargets D Δ Γ T := by
  constructor
  intro Q vis ℓ α₀ α f ts hr
  rcases hr.single_child (Value.single_child_of_equations hS) with ⟨hQ, he⟩ | ⟨Q, rfl, hinner⟩
  · exact (hroot _ _ _ _ _ _ he).elim
  · obtain ⟨Q', vis', β, ts', hr', hb, ha, ht⟩ := h.read hinner
    exact ⟨Q', vis', β, ts', hr', hb, ha, ht⟩

private theorem Value.MutLoanTargets.loanRight {Δ : TyVarCtx} {Γ : LftCtx}
    {S T c : Value} (hc : T.childAt .loan = some c)
    (h : S.MutLoanTargets D Δ Γ c) : S.MutLoanTargets D Δ Γ T := by
  constructor
  intro Q vis ℓ α₀ α f ts hr
  obtain ⟨Q', vis', β, ts', hr', hb, ha, ht⟩ := h.read hr
  exact ⟨.loan :: Q', vis', β, ts', Read.cons_iff.mpr ⟨c, hc, hr'⟩, hb, ha, ht⟩

theorem Subtype.mutLoanTargets {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') (hHL : v.HiddenLive Γ) :
    v.MutLoanTargets D Δ Γ v' := by
  have hwf : v.WellFormed D Δ Γ Α true := hwf.to_allowDead
  revert hHL hwf
  apply Subtype.rec (t := hsub)
    (motive := fun Α _ source target _ =>
      source.HiddenLive Γ → source.WellFormed D Δ Γ Α true → source.MutLoanTargets D Δ Γ target)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    constructor
    intro Q vis ℓ α₀ α f ts hr
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih hHL hw
    constructor
    intro Q vis ℓ α₀ α f ts hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
    obtain ⟨Q', vis', β, ts', hr', hb, ha, ht⟩ := (ih hHL hw.1).read hi
    exact ⟨.ifThenElse :: Q', vis', β, ts', .ifThenElse rfl rfl hr', hb, ha, ht⟩
  case resLoan =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutLoanTargets.loanWrap
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.2.2.1
  case activatedResLoan =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutLoanTargets.loanWrap
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.2.1
  case activatedResBorrow =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutLoanTargets.loanWrap
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.1
  case cyclicResLoan =>
    intros
    subst_vars
    apply Value.MutLoanTargets.loanWrap
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case resBorrow | cyclicResBorrow =>
    intros
    subst_vars
    constructor
    intro Q vis ℓ α₀ α f ts hr
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case activatedResLoanLeft =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutLoanTargets.loanLeft
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.2.1
  case activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutLoanTargets.loanLeft
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.1
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    apply Value.MutLoanTargets.loanRight
    · rfl
    · exact .refl
  case refl =>
    intro Α Λ source target heq hHL hwfS
    subst target
    exact Value.MutLoanTargets.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hHL hwfS
    exact (ih₀₁ hHL hwfS).trans
      (ih₁₂ (fun η hη => hHL η (h₀₁.hidden_subset η hη))
        (Value.WellFormed.subtype hD hwfS h₀₁ hHL))
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih hHL hwfS
    subst source
    have ih := ih hHL hwfS.2.2.2.1
    subst target
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', vis', δ, τs',
              Read.derefMutBorrow rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc hHL hwfS
    subst source
    subst target
    exact Value.MutLoanTargets.sameChildren (fun e => Value.childAt_deadMutBorrow_eq e)
      (fun _ _ _ _ _ _ h => by cases h)
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared hHL hwfS
    subst source
    subst target
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared hHL hwfS
    subst source
    subst target
    exact Value.MutLoanTargets.sameChildren (fun e => Value.childAt_deadShrBorrow_eq e)
      (fun _ _ _ _ _ _ h => by cases h)
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hHL hwfS
    subst source
    subst target
    constructor
    intro Q vis_k k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hvis hℓ hα₀ hα hτ_f hτs
        subst_vars
        exact ⟨[], vis', β, τs', Read.base rfl rfl, rfl, hle,
          Α, subtypeSequence.prefixLatest hprefix hseq⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih hHL hwfS
    subst source
    have ih := ih hHL hwfS.1
    subst target
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, σs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', vis', δ, σs',
              Read.virtualMutLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih hHL hwfS
    subst source
    have ih := ih hHL hwfS
    subst target
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', vis', δ, τs',
              Read.fakeMutLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih hHL hwfS
    subst source
    have hHLChain : ∀ i (hi : i < vl.length), vl[i].HiddenLive Γ := by
      intro i
      induction i with
      | zero =>
          intro _
          rw [hfirst]
          exact hHL
      | succ i ihi =>
          intro hi
          exact fun η hη => ihi (by omega) η ((hsubs i (by omega)).hidden_subset η hη)
    have hwfChain : ∀ i (hi : i < vl.length),
        vl[i].WellFormed D Δ Γ Α true := by
      intro i
      induction i with
      | zero => intro _; rw [hfirst]; exact hwfS.1
      | succ i ihi =>
          intro hi
          exact Value.WellFormed.subtype hD (ihi (by omega))
            (hsubs i (by omega)) (hHLChain i (by omega))
    have ih := fun i hi => ih i hi (hHLChain i (by omega)) (hwfChain i (by omega))
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨hfirst', hlast', ih'⟩ :=
              listChain_getD hlen hfirst hlast ih
            have hchain : inner.MutLoanTargets D Δ Γ target :=
              Value.MutLoanTargets.chain  hfirst' hlast' ih'
            obtain ⟨Q', vis', δ, σs', hread',
                hbranches, hγδ, hsub'⟩ :=
              hchain.read hread
            exact ⟨Q', vis', δ, σs', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih hHL hwfS
    subst source
    have ih := ih hHL hwfS
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨Q', vis', δ, τs', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih hHL hwfS
    subst source
    have ih := ih hHL (wf_shrLoan_step hle hguard hwfS.2 hHL)
    subst target
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', vis', δ, τs',
              Read.shrLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α
      hsource hdead hinner ih hHL hwfS
    subst source
    have ih := ih hHL (wf_shrLoan_drop hdead hwfS.2 hHL)
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨Q', vis', δ, τs', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih hHL hwfS
    subst source
    have ih := ih hHL hwfS
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', vis', β, τs',
              Read.derefBox rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih hHL hwfS
    subst source
    have ih := fun i hi => ih i hi
      (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
      (Values.WellFormed.get hwfS i (by omega))
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', vis', β, τs',
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih hHL hwfS
    subst source
    have ih := fun i hi =>
      ih i hi (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem (by omega) hη)))
        (Values.WellFormed.get hwfS.adt_values i (by omega))
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', vis', β, τs',
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hsource htarget hT₀ hlenτ₀ harity₀ hτs₀
      hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih hHL hwfS
    subst source
    have ih := fun i hi =>
      ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.2.2 i (by omega))
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', vis', β, τs',
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hnone hlen hcomponents ih
      hHL hwfS
    subst source
    have ih := fun i hi =>
      ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.adt_values i (by omega))
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', vis', β, τs',
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hlen hcomponents ih
      hHL hwfS
    subst source
    have ih := fun i hi =>
      ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.2.2 i (by omega))
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', vis', β, τs',
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hsource htarget hlenτ' hcompat' hlen
      hcomponents hT hα hn hex hσ htyped ih hHL hwfS
    subst source
    have ih := fun i hi =>
      ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.2.2 i (by omega))
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', vis', β, τs',
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih hHL hwfS
    subst source
    have ih := ih hHL hwfS
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    obtain ⟨Q', vis', β, τs', hread', hbranches, hαβ, hsub'⟩ :=
      ih.read hread
    exact ⟨.bot :: Q', vis', β, τs',
      Read.bot rfl rfl hread', hbranches, hαβ, hsub'⟩
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih hHL hwfS
    have ih := ih hHL hwfS
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    obtain ⟨Q', vis', β, τs', hread', hbranches, hαβ, hsub'⟩ :=
      ih.read hread
    exact ⟨.bot :: Q', vis', β, τs',
      Read.deadMutBorrow rfl rfl hread', hbranches, hαβ, hsub'⟩
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih hHL hwfS
    have ih := ih hHL hwfS
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    obtain ⟨Q', vis', β, τs', hread', hbranches, hαβ, hsub'⟩ :=
      ih.read hread
    exact ⟨.bot :: Q', vis', β, τs',
      Read.deadShrBorrow rfl rfl hread', hbranches, hαβ, hsub'⟩
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat hHL hwfS
    subst source
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih hHL hwfS
    subst source
    have ih := ih hHL hwfS.2.2.1
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.bot :: Q', vis', β, τs',
              Read.bot rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih hHL hwfS
    subst source
    have ih := ih hHL hwfS.2.2.2.2.2.2.2.2.2
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.bot :: Q', vis', β, τs',
              Read.deadMutBorrow rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih hHL hwfS
    subst source
    have ih := ih hHL hwfS.2.2.2.2.2.2
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', β, τs', hread',
                hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.bot :: Q', vis', β, τs',
              Read.deadShrBorrow rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih hHL hwfS
    subst source
    have ih := ih hHL hwfS
    subst target
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    obtain ⟨Q', vis', δ, σs', hread',
        hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', vis', δ, σs',
      Read.virtualMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih hHL hwfS
    subst source
    have ih := ih hHL hwfS
    subst target
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    obtain ⟨Q', vis', δ, τs', hread',
        hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', vis', δ, τs',
      Read.fakeMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih hHL hwfS
    subst source
    have ih := ih hHL (wf_shrLoan_intro hwfS)
    subst target
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    obtain ⟨Q', vis', δ, τs', hread',
        hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', vis', δ, τs',
      Read.shrLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case cyclicMutBorrow =>
    /- A cyclic mutable borrow is entered through `cycle`, exactly as an
       ordinary mutable borrow is entered through `deref`. -/
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc hHL hwfS
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.MutLoanTargets D Δ Γ v_c v_c := Value.MutLoanTargets.refl
    constructor
    intro Q vis_k k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.cycle :: Q', vis', δ, τs',
              Read.cyclicMutBorrow rfl rfl hread',
              by simp [hbranches], hγδ, hsub'⟩
        | field _ => simp [Value.childAt] at hchild
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc hHL hwfS
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-PinnedMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.MutLoanTargets D Δ Γ v_c v_c := Value.MutLoanTargets.refl
    constructor
    intro Q vis_k k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', vis', δ, τs', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', vis', δ, τs',
              Read.pinnedMutBorrow rfl rfl hread',
              by simp [hbranches], hγδ, hsub'⟩
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    /- A cyclic mutable loan is a leaf, exactly like an ordinary mutable loan,
       and it is not a mutable loan/borrow/shared loan, so every read is
       refuted. -/
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hHL hwfS
    subst source
    subst target
    constructor
    intro Q vis_k k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        simp [Value.childAt] at hchild

theorem Subtype.mutLoanTarget {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') (hHL : v.HiddenLive Γ)
    {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : Read v Q (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ (Q' : PathElems) (vis' : Bool) (β : Lifetime)
      (τs' : List BC.Ty),
      Read v' Q' (.mutLoan vis' ℓ α₀ β τ_f τs') ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      ∃ Α' : BC.LftSet,
        BC.Subtype D Δ.toBC Γ Α' (latestFuture τ_f τs)
          (latestFuture τ_f τs') :=
  (hsub.mutLoanTargets hD hwf hHL).read hread

structure Value.MutLoanOrigins
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {vis' : Bool} {ℓ : LoanId}
    {α₀ β : Lifetime} {τ_f : BC.Ty}
    {τs' : List BC.Ty},
    Read target Q (.mutLoan vis' ℓ α₀ β τ_f τs') →
    ∃ (Q₀ : PathElems) (vis : Bool) (α : Lifetime)
      (τs : List BC.Ty),
      Read source Q₀ (.mutLoan vis ℓ α₀ α τ_f τs) ∧
      PathElems.branches Q₀ = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      ∃ Α : BC.LftSet,
        BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs)
          (latestFuture τ_f τs')

private theorem Value.MutLoanOrigins.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} :
    v.MutLoanOrigins D Δ Γ v := by
  constructor
  intro Q vis ℓ α₀ α τ_f τs hread
  exact ⟨Q, vis, α, τs, hread, rfl, .refl, ∅, .refl⟩

private theorem Value.MutLoanOrigins.sameChildren {Δ : TyVarCtx} {Γ : LftCtx}
    {S T : Value} (hc : ∀ e, S.childAt e = T.childAt e)
    (hroot : ∀ vis ℓ α₀ α f ts, T ≠ .mutLoan vis ℓ α₀ α f ts) :
    S.MutLoanOrigins D Δ Γ T := by
  constructor
  intro Q vis ℓ α₀ α f ts hr
  cases Q with
  | nil => exact (hroot _ _ _ _ _ _ (Read.det hr (Read.base rfl rfl)).symm).elim
  | cons e Q =>
      obtain ⟨c, hcT, hr'⟩ := Read.cons_iff.mp hr
      exact (Value.MutLoanOrigins.refl (D := D) (Δ := Δ) (Γ := Γ) (v := S)).read
        (Read.cons_iff.mpr ⟨c, (hc e).trans hcT, hr'⟩)

private theorem Value.MutLoanOrigins.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutLoanOrigins D Δ Γ v₁)
    (h₁₂ : v₁.MutLoanOrigins D Δ Γ v₂) :
    v₀.MutLoanOrigins D Δ Γ v₂ := by
  constructor
  intro Q₂ vis₂ ℓ α₀ γ τ_f τs₂ hread₂
  obtain ⟨Q₁, vis₁, β, τs₁, hread₁, hbranches₁₂, hβγ, Α₁, hτ₁₂⟩ :=
    h₁₂.read hread₂
  obtain ⟨Q₀, vis₀, α, τs₀, hread₀, hbranches₀₁, hαβ, Α₀, hτ₀₁⟩ :=
    h₀₁.read hread₁
  exact ⟨Q₀, vis₀, α, τs₀, hread₀, hbranches₀₁.trans hbranches₁₂,
    .trans hαβ hβγ,
    Α₀ ∪ Α₁,
    BC.Subtype.trans (hτ₀₁.mono_alpha Finset.subset_union_left)
      (hτ₁₂.mono_alpha Finset.subset_union_right)⟩

theorem Value.MutLoanOrigins.chain {Δ : TyVarCtx}
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutLoanOrigins D Δ Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutLoanOrigins D Δ Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.MutLoanOrigins D Δ Γ (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.MutLoanOrigins.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.MutLoanOrigins.trans (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

private theorem Value.MutLoanOrigins.loanWrap {Δ : TyVarCtx} {Γ : LftCtx}
    {S T c c' : Value}
    (hS : S.childAt .loan = some c)
    (hT : ∀ e, T.childAt e = if e = .loan then some c' else none)
    (hroot : ∀ vis ℓ α₀ α f ts, T ≠ .mutLoan vis ℓ α₀ α f ts)
    (h : c.MutLoanOrigins D Δ Γ c') : S.MutLoanOrigins D Δ Γ T := by
  constructor
  intro Q vis ℓ α₀ α f ts hr
  rcases hr.single_child (Value.single_child_of_equations hT) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ he).elim
  · obtain ⟨Q', vis', β, ts', hr', hb, ha, ht⟩ := h.read hi
    exact ⟨.loan :: Q', vis', β, ts', Read.cons_iff.mpr ⟨c, hS, hr'⟩, hb, ha, ht⟩

private theorem Value.MutLoanOrigins.loanLeft {Δ : TyVarCtx} {Γ : LftCtx}
    {S c T : Value} (hS : S.childAt .loan = some c)
    (h : c.MutLoanOrigins D Δ Γ T) : S.MutLoanOrigins D Δ Γ T := by
  constructor
  intro Q vis ℓ α₀ α f ts hr
  obtain ⟨Q', vis', β, ts', hr', hb, ha, ht⟩ := h.read hr
  exact ⟨.loan :: Q', vis', β, ts', Read.cons_iff.mpr ⟨c, hS, hr'⟩, hb, ha, ht⟩

private theorem Value.MutLoanOrigins.loanRight {Δ : TyVarCtx} {Γ : LftCtx}
    {S T c : Value}
    (hT : ∀ e, T.childAt e = if e = .loan then some c else none)
    (hroot : ∀ vis ℓ α₀ α f ts, T ≠ .mutLoan vis ℓ α₀ α f ts)
    (h : S.MutLoanOrigins D Δ Γ c) : S.MutLoanOrigins D Δ Γ T := by
  constructor
  intro Q vis ℓ α₀ α f ts hr
  rcases hr.single_child (Value.single_child_of_equations hT) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ he).elim
  · obtain ⟨Q', vis', β, ts', hr', hb, ha, ht⟩ := h.read hi
    exact ⟨Q', vis', β, ts', hr', hb, ha, ht⟩

theorem Subtype.mutLoanOrigins (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') (hHL : v.HiddenLive Γ) :
    v.MutLoanOrigins D Δ Γ v' := by
  have hwf : v.WellFormed D Δ Γ Α true := hwf.to_allowDead
  revert hHL hwf
  apply Subtype.rec (t := hsub)
    (motive := fun Α _ source target _ =>
      source.HiddenLive Γ → source.WellFormed D Δ Γ Α true → source.MutLoanOrigins D Δ Γ target)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    constructor
    intro Q vis ℓ α₀ β f ts hr
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih hHL hw
    constructor
    intro Q vis ℓ α₀ β f ts hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
    obtain ⟨Q₀, vis₀, α, ts₀, hr₀, hb, ha, ht⟩ := (ih hHL hw.1).read hi
    exact ⟨.ifThenElse :: Q₀, vis₀, α, ts₀, .ifThenElse rfl rfl hr₀, hb, ha, ht⟩
  case resLoan =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutLoanOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.2.2.1
  case activatedResLoan =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutLoanOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.2.1
  case activatedResBorrow =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutLoanOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.1
  case cyclicResLoan =>
    intros
    subst_vars
    apply Value.MutLoanOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case resBorrow | cyclicResBorrow =>
    intros
    subst_vars
    constructor
    intro Q vis ℓ α₀ α f ts hr
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case activatedResLoanLeft =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutLoanOrigins.loanLeft
    · rfl
    · exact ih hHL hw.2.2.1
  case activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutLoanOrigins.loanLeft
    · rfl
    · exact ih hHL hw.2.1
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    apply Value.MutLoanOrigins.loanRight
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case refl =>
    intro Α Λ source target heq hHL hwfS
    subst target
    exact Value.MutLoanOrigins.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hHL hwfS
    exact (ih₀₁ hHL hwfS).trans
      (ih₁₂ (fun η hη => hHL η (h₀₁.hidden_subset η hη))
        (Value.WellFormed.subtype hD hwfS h₀₁ hHL))
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS.2.2.2.1
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, vis₀, δ, τs₀,
              Read.derefMutBorrow rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc hHL hwfS
    subst source
    subst target
    exact Value.MutLoanOrigins.sameChildren (fun e => Value.childAt_deadMutBorrow_eq e)
      (fun _ _ _ _ _ _ h => by cases h)
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared hHL hwfS
    subst source
    subst target
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared hHL hwfS
    subst source
    subst target
    exact Value.MutLoanOrigins.sameChildren (fun e => Value.childAt_deadShrBorrow_eq e)
      (fun _ _ _ _ _ _ h => by cases h)
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hHL hwfS
    subst source
    subst target
    constructor
    intro Q vis_k k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hvis hℓ hα₀ hβ hτ_f hτs
        subst_vars
        exact ⟨[], vis, α, τs, Read.base rfl rfl, rfl, hle,
          Α, subtypeSequence.prefixLatest hprefix hseq⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS.1
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, σs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, vis₀, δ, σs₀,
              Read.virtualMutLoan rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, vis₀, δ, τs₀,
              Read.fakeMutLoan rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih hHL hwfS
    subst source
    have hHLChain : ∀ i (hi : i < vl.length), vl[i].HiddenLive Γ := by
      intro i
      induction i with
      | zero =>
          intro _
          rw [hfirst]
          exact hHL
      | succ i ihi =>
          intro hi
          exact fun η hη => ihi (by omega) η ((hsubs i (by omega)).hidden_subset η hη)
    have hwfChain : ∀ i (hi : i < vl.length),
        vl[i].WellFormed D Δ Γ Α true := by
      intro i
      induction i with
      | zero => intro _; rw [hfirst]; exact hwfS.1
      | succ i ihi =>
          intro hi
          exact Value.WellFormed.subtype hD (ihi (by omega))
            (hsubs i (by omega)) (hHLChain i (by omega))
    have ih := fun i hi => ih i hi (hHLChain i (by omega)) (hwfChain i (by omega))
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD hlen hfirst hlast ih
    have hchain : inner.MutLoanOrigins D Δ Γ target :=
      Value.MutLoanOrigins.chain  hfirst' hlast' ih'
    obtain ⟨Q₀, vis₀, δ, σs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
      hchain.read hread
    exact ⟨.loan :: Q₀, vis₀, δ, σs₀,
      Read.virtualMutLoan rfl rfl hread₀,
      hbranches, hδγ, hsub₀⟩
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih hHL hwfS
    subst source
    have ih := ih hHL hwfS
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, vis₀, δ, τs₀,
      Read.fakeMutLoan rfl rfl hread₀,
      hbranches, hδγ, hsub₀⟩
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL (wf_shrLoan_step hle hguard hwfS.2 hHL)
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, vis₀, δ, τs₀,
              Read.shrLoan rfl rfl hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α
      hsource hdead hinner ih hHL hwfS
    subst source
    have ih := ih hHL (wf_shrLoan_drop hdead hwfS.2 hHL)
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, vis₀, δ, τs₀,
      Read.shrLoan rfl rfl hread₀,
      hbranches, hδγ, hsub₀⟩
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, vis₀, β, τs₀,
              Read.derefBox rfl rfl hread₀,
              hbranches, hαβ, hsub₀⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi
      (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
      (Values.WellFormed.get hwfS i (by omega))
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, vis₀, β, τs₀,
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hαβ, hsub₀⟩
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi
      (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem (by omega) hη)))
      (Values.WellFormed.get hwfS.adt_values i (by omega))
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, vis₀, β, τs₀,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hαβ, hsub₀⟩
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hsource htarget hT₀ hlenτ₀ harity₀ hτs₀
      hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.2.2 i (by omega))
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, vis₀, β, τs₀,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hαβ, hsub₀⟩
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hnone hlen hcomponents ih
      hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.adt_values i (by omega))
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, vis₀, β, τs₀,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hαβ, hsub₀⟩
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hlen hcomponents ih
      hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.2.2 i (by omega))
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, vis₀, β, τs₀,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hαβ, hsub₀⟩
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hsource htarget hlenτ' hcompat' hlen
      hcomponents hT hα hn hex hσ htyped ih hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.2.2 i (by omega))
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, vis₀, β, τs₀,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches], hαβ, hsub₀⟩
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, vis₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih hHL hwfS
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, vis₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih hHL hwfS
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, vis₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat hHL hwfS
    subst source
    subst target
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS.2.2.1
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, vis₀, β, τs₀,
              Read.bot rfl rfl hread₀, hbranches, hαβ, hsub₀⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS.2.2.2.2.2.2.2.2.2
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, vis₀, β, τs₀,
              Read.deadMutBorrow rfl rfl hread₀, hbranches, hαβ, hsub₀⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS.2.2.2.2.2.2
    constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, β, τs₀, hread₀, hbranches, hαβ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, vis₀, β, τs₀,
              Read.deadShrBorrow rfl rfl hread₀, hbranches, hαβ, hsub₀⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, vis₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q vis ℓ γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, vis₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL (wf_shrLoan_intro hwfS)
    constructor
    intro Q vis k γ₀ γ τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt,
              Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨Q₀, vis₀, δ, τs₀, hread₀,
              hbranches, hδγ, hsub₀⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutBorrow =>
    /- A cyclic mutable borrow is entered through `cycle`, exactly as an
       ordinary mutable borrow is entered through `deref`. -/
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc hHL hwfS
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.MutLoanOrigins D Δ Γ v_c v_c := Value.MutLoanOrigins.refl
    constructor
    intro Q vis_k k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.cycle :: Q₀, vis₀, δ, τs₀,
              Read.cyclicMutBorrow rfl rfl hread₀,
              by simp [hbranches], hδγ, hsub₀⟩
        | field _ => simp [Value.childAt] at hchild
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc hHL hwfS
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-PinnedMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.MutLoanOrigins D Δ Γ v_c v_c := Value.MutLoanOrigins.refl
    constructor
    intro Q vis_k k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, vis₀, δ, τs₀, hread₀, hbranches, hδγ, hsub₀⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, vis₀, δ, τs₀,
              Read.pinnedMutBorrow rfl rfl hread₀,
              by simp [hbranches], hδγ, hsub₀⟩
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    /- A cyclic mutable loan is a leaf, exactly like an ordinary mutable loan,
       and it is not a mutable loan/borrow/shared loan, so every read is
       refuted. -/
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hHL hwfS
    subst source
    subst target
    constructor
    intro Q vis_k k γ₀ γ σ_f σs hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        simp [Value.childAt] at hchild

theorem Subtype.mutLoanOrigin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') (hHL : v.HiddenLive Γ)
    {Q : PathElems} {vis' : Bool} {ℓ : LoanId} {α₀ β : Lifetime}
    {τ_f : BC.Ty} {τs' : List BC.Ty}
    (hread : Read v' Q (.mutLoan vis' ℓ α₀ β τ_f τs')) :
    ∃ (Q₀ : PathElems) (vis : Bool) (α : Lifetime)
      (τs : List BC.Ty),
      Read v Q₀ (.mutLoan vis ℓ α₀ α τ_f τs) ∧
      PathElems.branches Q₀ = PathElems.branches Q ∧
      BC.LftLe Γ (some α) (some β) ∧
      ∃ Α' : BC.LftSet,
        BC.Subtype D Δ.toBC Γ Α' (latestFuture τ_f τs)
          (latestFuture τ_f τs') :=
  (hsub.mutLoanOrigins hD hwf hHL).read hread

structure Value.MutBorrowTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value},
    Read source Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    ∃ (Q' : PathElems) (β : Option Lifetime)
      (τ'_p : BC.Ty) (v'_c : Value),
      Read target Q' (.mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c) ∧
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q ∧
      BC.LftGe Γ α β ∧ BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p ∧
      SubtypeSteps D Δ Γ v_c v'_c

private theorem Value.MutBorrowTargets.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} :
    v.MutBorrowTargets D Δ Γ v := by
  constructor
  intro Q ℓ α₀ α τ_p_0 τ_p v_c hread
  exact ⟨Q, α, τ_p, v_c, hread, rfl,
    .refl, .refl, .refl⟩

private theorem Value.MutBorrowTargets.sameChildren {Δ : TyVarCtx} {Γ : LftCtx}
    {S T : Value} (hc : ∀ e, S.childAt e = T.childAt e)
    (hroot : ∀ ℓ α₀ α p₀ p c, S ≠ .mutBorrow ℓ α₀ α p₀ p c) :
    S.MutBorrowTargets D Δ Γ T := by
  constructor
  intro Q ℓ α₀ α τ_p_0 τ_p v_c hr
  cases Q with
  | nil => exact (hroot _ _ _ _ _ _ (Read.det hr (Read.base rfl rfl)).symm).elim
  | cons e Q =>
      obtain ⟨c, hcS, hr'⟩ := Read.cons_iff.mp hr
      exact (Value.MutBorrowTargets.refl (D := D) (Δ := Δ) (Γ := Γ) (v := T)).read
        (Read.cons_iff.mpr ⟨c, (hc e).symm.trans hcS, hr'⟩)

private theorem Value.MutBorrowTargets.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutBorrowTargets D Δ Γ v₁)
    (h₁₂ : v₁.MutBorrowTargets D Δ Γ v₂) :
    v₀.MutBorrowTargets D Δ Γ v₂ := by
  constructor
  intro Q ℓ α₀ α τ_p_0 τ_p v_c hread
  obtain ⟨Q₁, β, τ₁, v₁, hread₁, hbranches₀₁,
      hαβ, hτ₁, hsteps₀₁⟩ :=
    h₀₁.read hread
  obtain ⟨Q₂, γ, τ₂, v₂, hread₂, hbranches₁₂,
      hβγ, hτ₂, hsteps₁₂⟩ :=
    h₁₂.read hread₁
  exact ⟨Q₂, γ, τ₂, v₂, hread₂,
    hbranches₁₂.trans hbranches₀₁,
    .trans hβγ hαβ,
    BC.Subtype.trans
      hτ₂ hτ₁,
    .trans hsteps₀₁ hsteps₁₂⟩

theorem Value.MutBorrowTargets.chain {Δ : TyVarCtx}
    {Γ : LftCtx} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutBorrowTargets D Δ Γ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutBorrowTargets D Δ Γ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.MutBorrowTargets D Δ Γ (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.MutBorrowTargets.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.MutBorrowTargets.trans (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

private theorem Value.MutBorrowTargets.loanWrap {Δ : TyVarCtx} {Γ : LftCtx}
    {S T c c' : Value}
    (hS : ∀ e, S.childAt e = if e = .loan then some c else none)
    (hT : T.childAt .loan = some c')
    (hroot : ∀ ℓ α₀ α p₀ p v, S ≠ .mutBorrow ℓ α₀ α p₀ p v)
    (h : c.MutBorrowTargets D Δ Γ c') : S.MutBorrowTargets D Δ Γ T := by
  constructor
  intro Q ℓ α₀ α p₀ p v hr
  rcases hr.single_child (Value.single_child_of_equations hS) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ he).elim
  · obtain ⟨Q', β, p', v', hr', hb, ha, ht, hs⟩ := h.read hi
    exact ⟨.loan :: Q', β, p', v', Read.cons_iff.mpr ⟨c', hT, hr'⟩, hb, ha, ht, hs⟩

private theorem Value.MutBorrowTargets.loanLeft {Δ : TyVarCtx} {Γ : LftCtx}
    {S c T : Value}
    (hS : ∀ e, S.childAt e = if e = .loan then some c else none)
    (hroot : ∀ ℓ α₀ α p₀ p v, S ≠ .mutBorrow ℓ α₀ α p₀ p v)
    (h : c.MutBorrowTargets D Δ Γ T) : S.MutBorrowTargets D Δ Γ T := by
  constructor
  intro Q ℓ α₀ α p₀ p v hr
  rcases hr.single_child (Value.single_child_of_equations hS) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ he).elim
  · obtain ⟨Q', β, p', v', hr', hb, ha, ht, hs⟩ := h.read hi
    exact ⟨Q', β, p', v', hr', hb, ha, ht, hs⟩

private theorem Value.MutBorrowTargets.loanRight {Δ : TyVarCtx} {Γ : LftCtx}
    {S T c : Value} (hc : T.childAt .loan = some c)
    (h : S.MutBorrowTargets D Δ Γ c) : S.MutBorrowTargets D Δ Γ T := by
  constructor
  intro Q ℓ α₀ α p₀ p v hr
  obtain ⟨Q', β, p', v', hr', hb, ha, ht, hs⟩ := h.read hr
  exact ⟨.loan :: Q', β, p', v', Read.cons_iff.mpr ⟨c, hc, hr'⟩, hb, ha, ht, hs⟩

theorem Subtype.mutBorrowTargets (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') (hHL : v.HiddenLive Γ) :
    v.MutBorrowTargets D Δ Γ v' := by
  have hwf : v.WellFormed D Δ Γ Α true := hwf.to_allowDead
  revert hHL hwf
  apply Subtype.rec (t := hsub)
    (motive := fun Α _ source target _ =>
      source.HiddenLive Γ → source.WellFormed D Δ Γ Α true → source.MutBorrowTargets D Δ Γ target)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    constructor
    intro Q ℓ α₀ α p₀ p c hr
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih hHL hw
    constructor
    intro Q ℓ α₀ α p₀ p c hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
    obtain ⟨Q', β, p', c', hr', hb, ha, hp, hc⟩ := (ih hHL hw.1).read hi
    exact ⟨.ifThenElse :: Q', β, p', c', .ifThenElse rfl rfl hr', hb, ha, hp, hc⟩
  case resLoan =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutBorrowTargets.loanWrap
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.2.2.1
  case activatedResLoan =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutBorrowTargets.loanWrap
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.2.1
  case activatedResBorrow =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutBorrowTargets.loanWrap
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.1
  case cyclicResLoan =>
    intros
    subst_vars
    apply Value.MutBorrowTargets.loanWrap
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case resBorrow | cyclicResBorrow =>
    intros
    subst_vars
    constructor
    intro Q ℓ α₀ α p₀ p c hr
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case activatedResLoanLeft =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutBorrowTargets.loanLeft
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.2.1
  case activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih hHL hw
    apply Value.MutBorrowTargets.loanLeft
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih hHL hw.2.1
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    apply Value.MutBorrowTargets.loanRight
    · rfl
    · exact .refl
  case refl =>
    intro Α Λ source target heq hHL hwfS
    subst target
    exact Value.MutBorrowTargets.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hHL hwfS
    exact (ih₀₁ hHL hwfS).trans
      (ih₁₂ (fun η hη => hHL η (h₀₁.hidden_subset η hη))
        (Value.WellFormed.subtype hD hwfS h₀₁ hHL))
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS.2.2.2.1
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hα₀ hα hpin hτ hv
        subst_vars
        exact ⟨[], β, τ'_p, v'_c, Read.base rfl rfl, rfl,
          hle, hp, .step hcur⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', δ, τ', w',
              Read.derefMutBorrow rfl rfl hread',
              by simp [hbranches], hγδ, hsub'⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc hHL hwfS
    subst source
    subst target
    exact Value.MutBorrowTargets.sameChildren (fun e => Value.childAt_deadMutBorrow_eq e)
      (fun _ _ _ _ _ _ h => by cases h)
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared hHL hwfS
    subst source
    subst target
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared hHL hwfS
    subst source
    subst target
    exact Value.MutBorrowTargets.sameChildren (fun e => Value.childAt_deadShrBorrow_eq e)
      (fun _ _ _ _ _ _ h => by cases h)
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hHL hwfS
    subst source
    subst target
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS.1
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', δ, τ', w',
              Read.virtualMutLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', δ, τ', w',
              Read.fakeMutLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih hHL hwfS
    subst source
    have hHLChain : ∀ i (hi : i < vl.length), vl[i].HiddenLive Γ := by
      intro i
      induction i with
      | zero =>
          intro _
          rw [hfirst]
          exact hHL
      | succ i ihi =>
          intro hi
          exact fun η hη => ihi (by omega) η ((hsubs i (by omega)).hidden_subset η hη)
    have hwfChain : ∀ i (hi : i < vl.length),
        vl[i].WellFormed D Δ Γ Α true := by
      intro i
      induction i with
      | zero => intro _; rw [hfirst]; exact hwfS.1
      | succ i ihi =>
          intro hi
          exact Value.WellFormed.subtype hD (ihi (by omega))
            (hsubs i (by omega)) (hHLChain i (by omega))
    have ih := fun i hi => ih i hi (hHLChain i (by omega)) (hwfChain i (by omega))
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨hfirst', hlast', ih'⟩ :=
              listChain_getD hlen hfirst hlast ih
            have hchain : inner.MutBorrowTargets D Δ Γ target :=
              Value.MutBorrowTargets.chain  hfirst' hlast' ih'
            obtain ⟨Q', δ, τ', w', hread',
                hbranches, hγδ, hsub'⟩ :=
              hchain.read hread
            exact ⟨Q', δ, τ', w', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih hHL hwfS
    subst source
    have ih := ih hHL hwfS
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨Q', δ, τ', w', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL (wf_shrLoan_step hle hguard hwfS.2 hHL)
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.loan :: Q', δ, τ', w',
              Read.shrLoan rfl rfl hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α
      hsource hdead hinner ih hHL hwfS
    subst source
    have ih := ih hHL (wf_shrLoan_drop hdead hwfS.2 hHL)
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread',
                hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨Q', δ, τ', w', hread',
              hbranches, hγδ, hsub'⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', β, τ', w',
              Read.derefBox rfl rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi
      (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
      (Values.WellFormed.get hwfS i (by omega))
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', β, τ', w',
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi
      (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem (by omega) hη)))
      (Values.WellFormed.get hwfS.adt_values i (by omega))
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', β, τ', w',
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hsource htarget hT₀ hlenτ₀ harity₀ hτs₀
      hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.2.2 i (by omega))
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', β, τ', w',
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hnone hlen hcomponents ih
      hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.adt_values i (by omega))
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', β, τ', w',
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hlen hcomponents ih
      hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.2.2 i (by omega))
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', β, τ', w',
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hsource htarget hlenτ' hcompat' hlen
      hcomponents hT hα hn hex hσ htyped ih hHL hwfS
    subst source
    subst target
    have ih := fun i hi => ih i hi (fun η hη => hHL η (Values.mem_hidden_of_getElem (by omega) hη))
        (Values.WellFormed.get hwfS.2.2 i (by omega))
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hi' : i < vs'.length := by omega
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              (ih i hi).read hread
            exact ⟨.field i :: Q', β, τ', w',
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hi') rfl hread',
              by simp [hbranches], hαβ, hsub'⟩
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
      ih.read hread
    exact ⟨.bot :: Q', β, τ', w',
      Read.bot rfl rfl hread', hbranches, hαβ, hsub'⟩
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih hHL hwfS
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
      ih.read hread
    exact ⟨.bot :: Q', β, τ', w',
      Read.deadMutBorrow rfl rfl hread', hbranches, hαβ, hsub'⟩
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih hHL hwfS
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
      ih.read hread
    exact ⟨.bot :: Q', β, τ', w',
      Read.deadShrBorrow rfl rfl hread', hbranches, hαβ, hsub'⟩
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat hHL hwfS
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS.2.2.1
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.bot :: Q', β, τ', w',
              Read.bot rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS.2.2.2.2.2.2.2.2.2
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.bot :: Q', β, τ', w',
              Read.deadMutBorrow rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS.2.2.2.2.2.2
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', β, τ', w', hread', hbranches, hαβ, hsub'⟩ :=
              ih.read hread
            exact ⟨.bot :: Q', β, τ', w',
              Read.deadShrBorrow rfl rfl hread',
              hbranches, hαβ, hsub'⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τ', w',
      Read.virtualMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL hwfS
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τ', w',
      Read.fakeMutLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih hHL hwfS
    subst source
    subst target
    have ih := ih hHL (wf_shrLoan_intro hwfS)
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
      ih.read hread
    exact ⟨.loan :: Q', δ, τ', w',
      Read.shrLoan rfl rfl hread',
      hbranches, hγδ, hsub'⟩
  case cyclicMutBorrow =>
    /- A cyclic mutable borrow is entered through `cycle`, exactly as an
       ordinary mutable borrow is entered through `deref`. -/
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc hHL hwfS
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.MutBorrowTargets D Δ Γ v_c v_c := Value.MutBorrowTargets.refl
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.cycle :: Q', δ, τ', w',
              Read.cyclicMutBorrow rfl rfl hread',
              by simp [hbranches], hγδ, hsub'⟩
        | field _ => simp [Value.childAt] at hchild
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc hHL hwfS
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-PinnedMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.MutBorrowTargets D Δ Γ v_c v_c := Value.MutBorrowTargets.refl
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q', δ, τ', w', hread', hbranches, hγδ, hsub'⟩ :=
              ih.read hread
            exact ⟨.deref :: Q', δ, τ', w',
              Read.pinnedMutBorrow rfl rfl hread',
              by simp [hbranches], hγδ, hsub'⟩
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    /- A cyclic mutable loan is a leaf, exactly like an ordinary mutable loan,
       and it is not a mutable loan/borrow/shared loan, so every read is
       refuted. -/
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead hHL hwfS
    subst source
    subst target
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        simp [Value.childAt] at hchild

theorem Subtype.mutBorrowTarget (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ v v') (hHL : v.HiddenLive Γ)
    {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hread : Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (Q' : PathElems) (β : Option Lifetime)
      (τ'_p : BC.Ty) (v'_c : Value),
      Read v' Q' (.mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c) ∧
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q ∧
      BC.LftGe Γ α β ∧ BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p ∧
      SubtypeSteps D Δ Γ v_c v'_c :=
  (hsub.mutBorrowTargets hD hwf hHL).read hread

structure Value.MutBorrowOrigins
    (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value},
    Read target Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    ∃ (Q₀ : PathElems) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Ty) (w_c : Value),
      Read source Q₀ (.mutBorrow ℓ β₀ β τ_p_0 σ_p w_c) ∧
      PathElems.borrowTrace Q₀ = PathElems.borrowTrace Q

private theorem Value.MutBorrowOrigins.refl {v : Value} :
    v.MutBorrowOrigins v := by
  constructor
  intro Q ℓ α₀ α τ_p_0 τ_p v_c hread
  exact ⟨Q, α₀, α, τ_p, v_c, hread, rfl⟩

private theorem Value.MutBorrowOrigins.sameChildren
    {S T : Value} (hc : ∀ e, S.childAt e = T.childAt e)
    (hroot : ∀ ℓ α₀ α p₀ p c, T ≠ .mutBorrow ℓ α₀ α p₀ p c) :
    S.MutBorrowOrigins T := by
  constructor
  intro Q ℓ α₀ α τ_p_0 τ_p v_c hr
  cases Q with
  | nil => exact (hroot _ _ _ _ _ _ (Read.det hr (Read.base rfl rfl)).symm).elim
  | cons e Q =>
      obtain ⟨c, hcT, hr'⟩ := Read.cons_iff.mp hr
      exact (Value.MutBorrowOrigins.refl (v := S)).read
        (Read.cons_iff.mpr ⟨c, (hc e).trans hcT, hr'⟩)

private theorem Value.MutBorrowOrigins.trans
    {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.MutBorrowOrigins v₁)
    (h₁₂ : v₁.MutBorrowOrigins v₂) :
    v₀.MutBorrowOrigins v₂ := by
  constructor
  intro Q₂ ℓ α₀ α τ_p_0 τ_p v_c hread₂
  obtain ⟨Q₁, β₀, β, σ_p, w_c, hread₁, hbranches₁₂⟩ :=
    h₁₂.read hread₂
  obtain ⟨Q₀, γ₀, γ, ρ_p, u_c, hread₀, hbranches₀₁⟩ :=
    h₀₁.read hread₁
  exact ⟨Q₀, γ₀, γ, ρ_p, u_c, hread₀,
    hbranches₀₁.trans hbranches₁₂⟩

theorem Value.MutBorrowOrigins.chain
    {vl : List Value} {n : Nat} {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.MutBorrowOrigins
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.MutBorrowOrigins target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.MutBorrowOrigins (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.MutBorrowOrigins.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.MutBorrowOrigins.trans
          (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

private theorem Value.MutBorrowOrigins.loanWrap {S T c c' : Value}
    (hS : S.childAt .loan = some c)
    (hT : ∀ e, T.childAt e = if e = .loan then some c' else none)
    (hroot : ∀ ℓ α₀ α p₀ p v, T ≠ .mutBorrow ℓ α₀ α p₀ p v)
    (h : c.MutBorrowOrigins c') : S.MutBorrowOrigins T := by
  constructor
  intro Q ℓ α₀ α p₀ p v hr
  rcases hr.single_child (Value.single_child_of_equations hT) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ he).elim
  · obtain ⟨Q', β₀, β, p', v', hr', hb⟩ := h.read hi
    exact ⟨.loan :: Q', β₀, β, p', v', Read.cons_iff.mpr ⟨c, hS, hr'⟩, hb⟩

private theorem Value.MutBorrowOrigins.loanLeft {S c T : Value}
    (hS : S.childAt .loan = some c) (h : c.MutBorrowOrigins T) : S.MutBorrowOrigins T := by
  constructor
  intro Q ℓ α₀ α p₀ p v hr
  obtain ⟨Q', β₀, β, p', v', hr', hb⟩ := h.read hr
  exact ⟨.loan :: Q', β₀, β, p', v', Read.cons_iff.mpr ⟨c, hS, hr'⟩, hb⟩

private theorem Value.MutBorrowOrigins.loanRight {S T c : Value}
    (hT : ∀ e, T.childAt e = if e = .loan then some c else none)
    (hroot : ∀ ℓ α₀ α p₀ p v, T ≠ .mutBorrow ℓ α₀ α p₀ p v)
    (h : S.MutBorrowOrigins c) : S.MutBorrowOrigins T := by
  constructor
  intro Q ℓ α₀ α p₀ p v hr
  rcases hr.single_child (Value.single_child_of_equations hT) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ he).elim
  · obtain ⟨Q', β₀, β, p', v', hr', hb⟩ := h.read hi
    exact ⟨Q', β₀, β, p', v', hr', hb⟩

theorem Subtype.mutBorrowOrigins {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v.MutBorrowOrigins v' := by
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ source target _ =>
      source.MutBorrowOrigins target)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    constructor
    intro Q ℓ α₀ α p₀ p c hr
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih
    constructor
    intro Q ℓ α₀ α p₀ p c hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
    obtain ⟨Q₀, β₀, β, p₀, c₀, hr₀, hb⟩ := ih.read hi
    exact ⟨.ifThenElse :: Q₀, β₀, β, p₀, c₀, .ifThenElse rfl rfl hr₀, hb⟩
  case resLoan =>
    intros
    subst_vars
    rename_i ih
    apply Value.MutBorrowOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih
  case activatedResLoan | activatedResBorrow =>
    intros
    subst_vars
    rename_i ih
    apply Value.MutBorrowOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih
  case cyclicResLoan =>
    intros
    subst_vars
    apply Value.MutBorrowOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case resBorrow | cyclicResBorrow =>
    intros
    subst_vars
    constructor
    intro Q ℓ α₀ α p₀ p c hr
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case activatedResLoanLeft | activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih
    apply Value.MutBorrowOrigins.loanLeft
    · rfl
    · exact ih
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    apply Value.MutBorrowOrigins.loanRight
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case refl =>
    intro Α Λ source target heq
    subst target
    exact Value.MutBorrowOrigins.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hα₀ hα hpin hτ hv
        subst_vars
        exact ⟨[], γ₀, α, τ_p, v_c,
          Read.base rfl rfl, rfl⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, δ₀, δ, ρ_p, u,
              Read.derefMutBorrow rfl rfl hread₀,
              by simp [hbranches]⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc
    subst source
    subst target
    exact Value.MutBorrowOrigins.sameChildren (fun e => Value.childAt_deadMutBorrow_eq e)
      (fun _ _ _ _ _ _ h => by cases h)
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared
    subst source
    subst target
    exact Value.MutBorrowOrigins.sameChildren (fun e => Value.childAt_deadShrBorrow_eq e)
      (fun _ _ _ _ _ _ h => by cases h)
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
              Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
              Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD hlen hfirst hlast ih
    have hchain : inner.MutBorrowOrigins target :=
      Value.MutBorrowOrigins.chain hfirst' hlast' ih'
    obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
      hchain.read hread
    exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
      Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih
    subst source
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
      Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
              Read.shrLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α
      hsource hdead hinner ih
    subst source
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ₀, δ, ρ_p, u,
      Read.shrLoan rfl rfl hread₀, hbranches⟩
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, β₀, β, σ_p, u,
              Read.derefBox rfl rfl hread₀,
              by simp [hbranches]⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, β, σ_p, u,
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, β, σ_p, u,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hsource htarget hT₀ hlenτ₀ harity₀ hτs₀
      hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, β, σ_p, u,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hnone hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, β, σ_p, u,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, β, σ_p, u,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hsource htarget hlenτ' hcompat' hlen
      hcomponents hT hα hn hex hσ htyped ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, β, σ_p, u,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, β, σ_p, u,
              Read.bot rfl rfl hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, β, σ_p, u,
              Read.deadMutBorrow rfl rfl hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, β, σ_p, u,
              Read.deadShrBorrow rfl rfl hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutBorrow =>
    /- A cyclic mutable borrow is entered through `cycle`, exactly as an
       ordinary mutable borrow is entered through `deref`. -/
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.MutBorrowOrigins v_c v_c := Value.MutBorrowOrigins.refl
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.cycle :: Q₀, δ₀, δ, ρ_p, u,
              Read.cyclicMutBorrow rfl rfl hread₀,
              by simp [hbranches]⟩
        | field _ => simp [Value.childAt] at hchild
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-PinnedMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.MutBorrowOrigins v_c v_c := Value.MutBorrowOrigins.refl
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, δ₀, δ, ρ_p, u,
              Read.pinnedMutBorrow rfl rfl hread₀,
              by simp [hbranches]⟩
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    /- A cyclic mutable loan is a leaf, exactly like an ordinary mutable loan,
       and it is not a mutable loan/borrow/shared loan, so every read is
       refuted. -/
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q k γ₀ γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        simp [Value.childAt] at hchild

theorem Subtype.mutBorrowOrigin {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v')
    {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hread : Read v' Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (Q₀ : PathElems) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Ty) (w_c : Value),
      Read v Q₀ (.mutBorrow ℓ β₀ β τ_p_0 σ_p w_c) ∧
      PathElems.borrowTrace Q₀ = PathElems.borrowTrace Q :=
  hsub.mutBorrowOrigins.read hread

/-- Every pinned mutable borrow of `target` comes from a pinned mutable borrow of `source`
    with the same loan and initial view, reached through the same borrow trace. -/
structure Value.PinnedMutBorrowOrigins
    (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value},
    Read target Q (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
    ∃ (Q₀ : PathElems) (β₀ : Lifetime) (β'_c : Option Lifetime) (σ_p σ_c : BC.Ty) (w_c : Value),
      Read source Q₀ (.pinnedMutBorrow ℓ β₀ β'_c τ_p_0 σ_p σ_c w_c) ∧
      PathElems.borrowTrace Q₀ = PathElems.borrowTrace Q

private theorem Value.PinnedMutBorrowOrigins.refl {v : Value} :
    v.PinnedMutBorrowOrigins v := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hread
  exact ⟨Q, α₀, β_c, τ_p, τ_c, v_c, hread, rfl⟩

private theorem Value.PinnedMutBorrowOrigins.sameChildren
    {S T : Value} (hc : ∀ e, S.childAt e = T.childAt e)
    (hroot : ∀ ℓ α₀ β_c p₀ p c v_c, T ≠ .pinnedMutBorrow ℓ α₀ β_c p₀ p c v_c) :
    S.PinnedMutBorrowOrigins T := by
  constructor
  intro Q ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
  cases Q with
  | nil => exact (hroot _ _ _ _ _ _ _ (Read.det hr (Read.base rfl rfl)).symm).elim
  | cons e Q =>
      obtain ⟨c, hcT, hr'⟩ := Read.cons_iff.mp hr
      exact (Value.PinnedMutBorrowOrigins.refl (v := S)).read
        (Read.cons_iff.mpr ⟨c, (hc e).trans hcT, hr'⟩)

private theorem Value.PinnedMutBorrowOrigins.trans
    {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.PinnedMutBorrowOrigins v₁)
    (h₁₂ : v₁.PinnedMutBorrowOrigins v₂) :
    v₀.PinnedMutBorrowOrigins v₂ := by
  constructor
  intro Q₂ ℓ α₀ β_c α τ_p_0 τ_p v_c hread₂
  obtain ⟨Q₁, β₀, β'_c, β, σ_p, w_c, hread₁, hbranches₁₂⟩ :=
    h₁₂.read hread₂
  obtain ⟨Q₀, γ₀, γ_c, γ, ρ_p, u_c, hread₀, hbranches₀₁⟩ :=
    h₀₁.read hread₁
  exact ⟨Q₀, γ₀, γ_c, γ, ρ_p, u_c, hread₀,
    hbranches₀₁.trans hbranches₁₂⟩

theorem Value.PinnedMutBorrowOrigins.chain
    {vl : List Value} {n : Nat} {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.PinnedMutBorrowOrigins
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.PinnedMutBorrowOrigins target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.PinnedMutBorrowOrigins (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.PinnedMutBorrowOrigins.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.PinnedMutBorrowOrigins.trans
          (ih hi') (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

private theorem Value.PinnedMutBorrowOrigins.loanWrap {S T c c' : Value}
    (hS : S.childAt .loan = some c)
    (hT : ∀ e, T.childAt e = if e = .loan then some c' else none)
    (hroot : ∀ ℓ α₀ β_c α p₀ p v, T ≠ .pinnedMutBorrow ℓ α₀ β_c α p₀ p v)
    (h : c.PinnedMutBorrowOrigins c') : S.PinnedMutBorrowOrigins T := by
  constructor
  intro Q ℓ α₀ β_c α p₀ p v hr
  rcases hr.single_child (Value.single_child_of_equations hT) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ _ he).elim
  · obtain ⟨Q', β₀, _, β, p', v', hr', hb⟩ := h.read hi
    exact ⟨.loan :: Q', β₀, _, β, p', v', Read.cons_iff.mpr ⟨c, hS, hr'⟩, hb⟩

private theorem Value.PinnedMutBorrowOrigins.loanLeft {S c T : Value}
    (hS : S.childAt .loan = some c) (h : c.PinnedMutBorrowOrigins T) : S.PinnedMutBorrowOrigins T := by
  constructor
  intro Q ℓ α₀ β_c α p₀ p v hr
  obtain ⟨Q', β₀, _, β, p', v', hr', hb⟩ := h.read hr
  exact ⟨.loan :: Q', β₀, _, β, p', v', Read.cons_iff.mpr ⟨c, hS, hr'⟩, hb⟩

private theorem Value.PinnedMutBorrowOrigins.loanRight {S T c : Value}
    (hT : ∀ e, T.childAt e = if e = .loan then some c else none)
    (hroot : ∀ ℓ α₀ β_c α p₀ p v, T ≠ .pinnedMutBorrow ℓ α₀ β_c α p₀ p v)
    (h : S.PinnedMutBorrowOrigins c) : S.PinnedMutBorrowOrigins T := by
  constructor
  intro Q ℓ α₀ β_c α p₀ p v hr
  rcases hr.single_child (Value.single_child_of_equations hT) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ _ _ _ he).elim
  · obtain ⟨Q', β₀, _, β, p', v', hr', hb⟩ := h.read hi
    exact ⟨Q', β₀, _, β, p', v', hr', hb⟩

theorem Subtype.pinnedMutBorrowOrigins {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v.PinnedMutBorrowOrigins v' := by
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ source target _ =>
      source.PinnedMutBorrowOrigins target)
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hsource htarget hT₀ hlenτ₀ harity₀ hτs₀
      hVV₀ hV'₀ hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hnone hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hsource htarget hlenτ' hcompat' hlen
      hcomponents hT hα hn hex hσ htyped ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldVariants rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    constructor
    intro Q ℓ α₀ β_c α p₀ p c hr
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih
    constructor
    intro Q ℓ α₀ β_c α p₀ p c hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
    obtain ⟨Q₀, β₀, _, β, p₀, c₀, hr₀, hb⟩ := ih.read hi
    exact ⟨.ifThenElse :: Q₀, β₀, _, β, p₀, c₀, .ifThenElse rfl rfl hr₀, hb⟩
  case resLoan =>
    intros
    subst_vars
    rename_i ih
    apply Value.PinnedMutBorrowOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih
  case activatedResLoan | activatedResBorrow =>
    intros
    subst_vars
    rename_i ih
    apply Value.PinnedMutBorrowOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih
  case cyclicResLoan =>
    intros
    subst_vars
    apply Value.PinnedMutBorrowOrigins.loanWrap
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case resBorrow | cyclicResBorrow =>
    intros
    subst_vars
    constructor
    intro Q ℓ α₀ β_c α p₀ p c hr
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case activatedResLoanLeft | activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih
    apply Value.PinnedMutBorrowOrigins.loanLeft
    · rfl
    · exact ih
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    apply Value.PinnedMutBorrowOrigins.loanRight
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case refl =>
    intro Α Λ source target heq
    subst target
    exact Value.PinnedMutBorrowOrigins.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.derefMutBorrow rfl rfl hread₀,
              by simp [hbranches]⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc
    subst source
    subst target
    exact Value.PinnedMutBorrowOrigins.sameChildren (fun e => Value.childAt_deadMutBorrow_eq e)
      (fun _ _ _ _ _ _ _ h => by cases h)
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared
    subst source
    subst target
    exact Value.PinnedMutBorrowOrigins.sameChildren (fun e => Value.childAt_deadShrBorrow_eq e)
      (fun _ _ _ _ _ _ _ h => by cases h)
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD hlen hfirst hlast ih
    have hchain : inner.PinnedMutBorrowOrigins target :=
      Value.PinnedMutBorrowOrigins.chain hfirst' hlast' ih'
    obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
      hchain.read hread
    exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
      Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih
    subst source
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
      Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.shrLoan rfl rfl hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α
      hsource hdead hinner ih
    subst source
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
      ih.read hread
    exact ⟨.loan :: Q₀, δ₀, _, δ, ρ_p, u,
      Read.shrLoan rfl rfl hread₀, hbranches⟩
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, β₀, _, β, σ_p, u,
              Read.derefBox rfl rfl hread₀,
              by simp [hbranches]⟩
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              (ih i hiSource).read hread
            exact ⟨.field i :: Q₀, β₀, _, β, σ_p, u,
              Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiSource) rfl hread₀,
              by simp [hbranches]⟩
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, _, β, σ_p, u,
              Read.bot rfl rfl hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, _, β, σ_p, u,
              Read.deadMutBorrow rfl rfl hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.bot :: Q₀, β₀, _, β, σ_p, u,
              Read.deadShrBorrow rfl rfl hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih
    subst target
    constructor
    intro Q ℓ α₀ β_c α pin τ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, β₀, _, β, σ_p, u, hread₀, hbranches⟩
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, _, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q ℓ γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, _, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨Q₀, δ₀, _, δ, ρ_p, u,
              hread₀, hbranches⟩
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutBorrow =>
    /- A cyclic mutable borrow is entered through `cycle`, exactly as an
       ordinary mutable borrow is entered through `deref`. -/
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.PinnedMutBorrowOrigins v_c v_c := Value.PinnedMutBorrowOrigins.refl
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.cycle :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.cyclicMutBorrow rfl rfl hread₀,
              by simp [hbranches]⟩
        | field _ => simp [Value.childAt] at hchild
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-PinnedMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.PinnedMutBorrowOrigins v_c v_c := Value.PinnedMutBorrowOrigins.refl
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hα₀ hp₀ hp hc hw
        subst_vars
        exact ⟨[], γ₀, _, τ_p, τ_c, w, Read.base rfl rfl, rfl⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            obtain ⟨Q₀, δ₀, _, δ, ρ_p, u, hread₀, hbranches⟩ :=
              ih.read hread
            exact ⟨.deref :: Q₀, δ₀, _, δ, ρ_p, u,
              Read.pinnedMutBorrow rfl rfl hread₀,
              by simp [hbranches]⟩
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    /- A cyclic mutable loan is a leaf, exactly like an ordinary mutable loan,
       and it is not a mutable loan/borrow/shared loan, so every read is
       refuted. -/
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q k γ₀ β_c γ pin σ_p w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        simp [Value.childAt] at hchild

theorem Subtype.pinnedMutBorrowOrigin {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v')
    {Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hread : Read v' Q (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)) :
    ∃ (Q₀ : PathElems) (β₀ : Lifetime) (β_c : Option Lifetime) (σ_p σ_c : BC.Ty) (w_c : Value),
      Read v Q₀ (.pinnedMutBorrow ℓ β₀ β_c τ_p_0 σ_p σ_c w_c) ∧
      PathElems.borrowTrace Q₀ = PathElems.borrowTrace Q :=
  hsub.pinnedMutBorrowOrigins.read hread

structure Value.SharedLoanOriginsOrFresh
    (Λ : Finset LoanId) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value},
    Read target Q (.shrLoan vis ℓ α v_inner) →
    (∃ (Q₀ : PathElems) (vis₀ : Bool) (β : Option Lifetime) (w_inner : Value),
      Read source Q₀ (.shrLoan vis₀ ℓ β w_inner) ∧
      PathElems.branches Q₀ = PathElems.branches Q) ∨
    ℓ ∉ Λ

private theorem Value.SharedLoanOriginsOrFresh.narrow
    {Λ Λ' : Finset LoanId} {source target : Value}
    (hΛ : Λ ⊆ Λ')
    (h : source.SharedLoanOriginsOrFresh Λ' target) :
    source.SharedLoanOriginsOrFresh Λ target := by
  constructor
  intro Q visT ℓ α v_inner hread
  rcases h.read hread with hfound | hfresh
  · exact Or.inl hfound
  · exact Or.inr (fun hmem => hfresh (hΛ hmem))

def Value.SharedLoanUnique (v : Value) : Prop :=
  ∀ {Q Q' : PathElems} {vis vis' : Bool} {ℓ : LoanId}
    {α α' : Option Lifetime} {v_inner v'_inner : Value},
    Read v Q (.shrLoan vis ℓ α v_inner) →
    Read v Q' (.shrLoan vis' ℓ α' v'_inner) →
    Q' = Q

private theorem Value.SharedLoanOriginsOrFresh.refl
    {Λ : Finset LoanId} {v : Value} :
    v.SharedLoanOriginsOrFresh Λ v := by
  constructor
  intro Q visT ℓ α v_inner hread
  exact Or.inl ⟨Q, visT, α, v_inner, hread, rfl⟩

private theorem Value.SharedLoanOriginsOrFresh.sameChildren
    {Λ : Finset LoanId} {S T : Value} (hc : ∀ e, S.childAt e = T.childAt e)
    (hroot : ∀ vis ℓ α c, T ≠ .shrLoan vis ℓ α c) :
    S.SharedLoanOriginsOrFresh Λ T := by
  constructor
  intro Q vis ℓ α v_inner hr
  cases Q with
  | nil => exact (hroot _ _ _ _ (Read.det hr (Read.base rfl rfl)).symm).elim
  | cons e Q =>
      obtain ⟨c, hcT, hr'⟩ := Read.cons_iff.mp hr
      exact (Value.SharedLoanOriginsOrFresh.refl (v := S)).read
        (Read.cons_iff.mpr ⟨c, (hc e).trans hcT, hr'⟩)

private theorem Value.SharedLoanOriginsOrFresh.trans
    {Λ Λ' : Finset LoanId} {v₀ v₁ v₂ : Value}
    (h₀₁ : v₀.SharedLoanOriginsOrFresh Λ v₁)
    (h₁₂ : v₁.SharedLoanOriginsOrFresh Λ' v₂)
    (hΛ : Λ ⊆ Λ') :
    v₀.SharedLoanOriginsOrFresh Λ v₂ := by
  constructor
  intro Q₂ visT ℓ α v_inner hread₂
  rcases h₁₂.read hread₂ with
    ⟨Q₁, visO, β, w₁, hread₁, hbranches₁₂⟩ | hfresh
  · rcases h₀₁.read hread₁ with
      ⟨Q₀, visO, γ, w₀, hread₀, hbranches₀₁⟩ | hfresh
    · exact Or.inl ⟨Q₀, visO, γ, w₀, hread₀,
        hbranches₀₁.trans hbranches₁₂⟩
    · exact Or.inr hfresh
  · exact Or.inr (fun hmem => hfresh (hΛ hmem))

theorem Value.SharedLoanOriginsOrFresh.chain
    {Λ : Finset LoanId} {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.SharedLoanOriginsOrFresh Λ
        (vl[i]?.getD default)
        (vl[i + 1]?.getD default)) :
    source.SharedLoanOriginsOrFresh Λ target := by
  have hstart : vl[0]?.getD default = source := by
    simp [hfirst]
  have hend : vl[n]?.getD default = target := by
    simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      source.SharedLoanOriginsOrFresh Λ
        (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.SharedLoanOriginsOrFresh.refl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact Value.SharedLoanOriginsOrFresh.trans
          (ih hi') (hsteps i hlt) Finset.Subset.rfl
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

private theorem Value.SharedLoanOriginsOrFresh.loanWrap {Λ Λ' : Finset LoanId}
    {S T c c' : Value} (hΛ : Λ ⊆ Λ')
    (hS : S.childAt .loan = some c)
    (hT : ∀ e, T.childAt e = if e = .loan then some c' else none)
    (hroot : ∀ vis ℓ α v, T ≠ .shrLoan vis ℓ α v)
    (h : c.SharedLoanOriginsOrFresh Λ' c') : S.SharedLoanOriginsOrFresh Λ T := by
  constructor
  intro Q vis ℓ α v hr
  rcases hr.single_child (Value.single_child_of_equations hT) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ he).elim
  · rcases h.read hi with ⟨Q', vis', β, v', hr', hb⟩ | hf
    · exact Or.inl ⟨.loan :: Q', vis', β, v', Read.cons_iff.mpr ⟨c, hS, hr'⟩, hb⟩
    · exact Or.inr (fun hmem => hf (hΛ hmem))

private theorem Value.SharedLoanOriginsOrFresh.loanLeft {Λ : Finset LoanId}
    {S c T : Value} (hS : S.childAt .loan = some c)
    (h : c.SharedLoanOriginsOrFresh Λ T) : S.SharedLoanOriginsOrFresh Λ T := by
  constructor
  intro Q vis ℓ α v hr
  rcases h.read hr with ⟨Q', vis', β, v', hr', hb⟩ | hf
  · exact Or.inl ⟨.loan :: Q', vis', β, v', Read.cons_iff.mpr ⟨c, hS, hr'⟩, hb⟩
  · exact Or.inr hf

private theorem Value.SharedLoanOriginsOrFresh.loanRight {Λ : Finset LoanId}
    {S T c : Value}
    (hT : ∀ e, T.childAt e = if e = .loan then some c else none)
    (hroot : ∀ vis ℓ α v, T ≠ .shrLoan vis ℓ α v)
    (h : S.SharedLoanOriginsOrFresh Λ c) : S.SharedLoanOriginsOrFresh Λ T := by
  constructor
  intro Q vis ℓ α v hr
  rcases hr.single_child (Value.single_child_of_equations hT) with ⟨hQ, he⟩ | ⟨Q, rfl, hi⟩
  · exact (hroot _ _ _ _ he).elim
  · rcases h.read hi with ⟨Q', vis', β, v', hr', hb⟩ | hf
    · exact Or.inl ⟨Q', vis', β, v', hr', hb⟩
    · exact Or.inr hf

theorem Subtype.sharedLoanOriginsOrFresh {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v.SharedLoanOriginsOrFresh Λ v' := by
  apply Subtype.rec (t := hsub)
    (motive := fun _ Λ source target _ =>
      source.SharedLoanOriginsOrFresh Λ target)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    constructor
    intro Q vis ℓ α c hr
    exact (hr.no_owned_read_of_loanFree rfl (by simp [Value.loans])).elim
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih
    constructor
    intro Q vis ℓ α c hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
    rcases ih.read hi with ⟨Q₀, vis₀, β, c₀, hr₀, hb⟩ | hf
    · exact Or.inl ⟨.ifThenElse :: Q₀, vis₀, β, c₀, .ifThenElse rfl rfl hr₀, hb⟩
    · exact Or.inr hf
  case resLoan =>
    intros
    subst_vars
    rename_i ih
    apply Value.SharedLoanOriginsOrFresh.loanWrap (Finset.subset_insert _ _)
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih
  case activatedResLoan | activatedResBorrow =>
    intros
    subst_vars
    rename_i ih
    apply Value.SharedLoanOriginsOrFresh.loanWrap (Finset.Subset.refl _)
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact ih
  case cyclicResLoan =>
    intros
    subst_vars
    apply Value.SharedLoanOriginsOrFresh.loanWrap (Finset.Subset.refl _)
    · rfl
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case resBorrow | cyclicResBorrow =>
    intros
    subst_vars
    constructor
    intro Q vis ℓ α c hr
    cases Q with
    | nil => have he := hr.det (.base rfl rfl); cases he
    | cons e Q =>
        obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case activatedResLoanLeft | activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih
    apply Value.SharedLoanOriginsOrFresh.loanLeft
    · rfl
    · exact ih
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    apply Value.SharedLoanOriginsOrFresh.loanRight
    · intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]
    · exact .refl
  case refl =>
    intro Α Λ source target heq
    subst target
    exact Value.SharedLoanOriginsOrFresh.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂ Finset.subset_union_left
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih
    subst source
    subst target
    constructor
    intro Q visT ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, δ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.deref :: Q₀, visO, δ, u,
                Read.derefMutBorrow rfl rfl hread₀,
                hbranches⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_insert_of_mem hmem))
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc
    subst source
    subst target
    exact Value.SharedLoanOriginsOrFresh.sameChildren (fun e => Value.childAt_deadMutBorrow_eq e)
      (fun _ _ _ _ h => by cases h)
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared
    subst source
    subst target
    constructor
    intro Q visT ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v?
      hsource htarget hle hshared
    subst source
    subst target
    exact Value.SharedLoanOriginsOrFresh.sameChildren (fun e => Value.childAt_deadShrBorrow_eq e)
      (fun _ _ _ _ h => by cases h)
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q visT ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih
    subst source
    subst target
    constructor
    intro Q visT ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, δ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.loan :: Q₀, visO, δ, u,
                Read.virtualMutLoan rfl rfl hread₀,
                hbranches⟩
            · exact Or.inr hfresh
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    constructor
    intro Q visT ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, δ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.loan :: Q₀, visO, δ, u,
                Read.fakeMutLoan rfl rfl hread₀,
                hbranches⟩
            · exact Or.inr hfresh
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    constructor
    intro Q visT ℓ γ w hread
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD hlen hfirst hlast (fun i hi =>
        (ih i hi).narrow (subset_accumulatedLoanSet Λ vl i))
    have hchain : inner.SharedLoanOriginsOrFresh Λ target :=
      Value.SharedLoanOriginsOrFresh.chain hfirst' hlast' ih'
    rcases hchain.read hread with
      ⟨Q₀, visO, δ, u, hread₀, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: Q₀, visO, δ, u,
        Read.virtualMutLoan rfl rfl hread₀, hbranches⟩
    · exact Or.inr hfresh
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih
    subst source
    constructor
    intro Q visT ℓ γ w hread
    rcases ih.read hread with
      ⟨Q₀, visO, δ, u, hread₀, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: Q₀, visO, δ, u,
        Read.fakeMutLoan rfl rfl hread₀, hbranches⟩
    · exact Or.inr hfresh
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' k α β
      hsource htarget hle hguard hinner ih
    subst source
    subst target
    constructor
    intro Q visT ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hvis hℓ hα hw
        subst_vars
        exact Or.inl ⟨[], vis, α, inner,
          Read.base rfl rfl, rfl⟩
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, δ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.loan :: Q₀, visO, δ, u,
                Read.shrLoan rfl rfl hread₀, hbranches⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_insert_of_mem hmem))
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis k α
      hsource hdead hinner ih
    subst source
    constructor
    intro Q visT ℓ γ w hread
    rcases ih.read hread with
      ⟨Q₀, visO, δ, u, hread₀, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: Q₀, visO, δ, u,
        Read.shrLoan rfl rfl hread₀, hbranches⟩
    · exact Or.inr (fun hmem =>
        hfresh (Finset.mem_insert_of_mem hmem))
  case box =>
    intro Α Λ source target inner inner'
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.deref :: Q₀, visO, β, u,
                Read.derefBox rfl rfl hread₀, hbranches⟩
            · exact Or.inr hfresh
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            rcases (ih i hiSource).read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.field i :: Q₀, visO, β, u,
                Read.fieldTuple rfl
                  (List.getElem?_eq_getElem hiSource) rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_union_left _
                  (Finset.mem_union_left _ hmem)))
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            rcases (ih i hiSource).read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.field i :: Q₀, visO, β, u,
                Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiSource) rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_union_left _
                  (Finset.mem_union_left _ hmem)))
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hsource htarget hT₀ hlenτ₀ harity₀ hτs₀
      hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            rcases (ih i hiSource).read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.field i :: Q₀, visO, β, u,
                Read.fieldVariants rfl
                  (List.getElem?_eq_getElem hiSource) rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_union_left _
                  (Finset.mem_union_left _ hmem)))
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hnone hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            rcases (ih i hiSource).read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.field i :: Q₀, visO, β, u,
                Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiSource) rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_union_left _
                  (Finset.mem_union_left _ hmem)))
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hlen hcomponents ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            rcases (ih i hiSource).read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.field i :: Q₀, visO, β, u,
                Read.fieldVariants rfl
                  (List.getElem?_eq_getElem hiSource) rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_union_left _
                  (Finset.mem_union_left _ hmem)))
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hsource htarget hlenτ' hcompat' hlen
      hcomponents hT hα hn hex hσ htyped ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i =>
            simp only [Value.childAt] at hchild
            obtain ⟨hi, hget⟩ :=
              List.getElem?_eq_some_iff.mp hchild
            subst child
            have hiSource : i < vs.length := by omega
            rcases (ih i hiSource).read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.field i :: Q₀, visO, β, u,
                Read.fieldVariants rfl
                  (List.getElem?_eq_getElem hiSource) rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_union_left _
                  (Finset.mem_union_left _ hmem)))
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, visO, β, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, visO, β, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, visO, β, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotEmpty =>
    intro Α Λ source target τ τ'
      hsource htarget hcompat
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.bot :: Q₀, visO, β, u,
                Read.bot rfl rfl hread₀, hbranches⟩
            · exact Or.inr hfresh
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.bot :: Q₀, visO, β, u,
                Read.deadMutBorrow rfl rfl hread₀, hbranches⟩
            · exact Or.inr hfresh
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih
    subst source
    subst target
    constructor
    intro Q visT ℓ α w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, β, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.bot :: Q₀, visO, β, u,
                Read.deadShrBorrow rfl rfl hread₀, hbranches⟩
            · exact Or.inr hfresh
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih
    subst source
    subst target
    constructor
    intro Q visT ℓ β w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, γ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, visO, γ, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    constructor
    intro Q visT ℓ β w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, γ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, visO, γ, u, hread₀, hbranches⟩
            · exact Or.inr hfresh
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis k α
      hsource htarget hfreshRoot hfreshSource hguard hinner ih
    subst source
    subst target
    constructor
    intro Q visT ℓ β w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        injection heq with hℓ hβ hw
        subst_vars
        exact Or.inr hfreshRoot
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, γ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨Q₀, visO, γ, u, hread₀, hbranches⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_insert_of_mem hmem))
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutBorrow =>
    /- A cyclic mutable borrow is entered through `cycle`, exactly as an
       ordinary mutable borrow is entered through `deref`. -/
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-CyclicMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.SharedLoanOriginsOrFresh (insert ℓ Λ) v_c v_c :=
      Value.SharedLoanOriginsOrFresh.refl
    constructor
    intro Q visT ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, δ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.cycle :: Q₀, visO, δ, u,
                Read.cyclicMutBorrow rfl rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_insert_of_mem hmem))
        | field _ => simp [Value.childAt] at hchild
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc
    subst source
    subst target
    /- The retained value is unchanged by `Subtype-PinnedMutableBorrow`, so the
       sub-result is reflexivity rather than an induction hypothesis. -/
    have ih : Value.SharedLoanOriginsOrFresh (insert ℓ Λ) v_c v_c :=
      Value.SharedLoanOriginsOrFresh.refl
    constructor
    intro Q visT ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        cases e with
        | var | ifThenElse => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | loan => simp [Value.childAt] at hchild
        | bot => simp [Value.childAt] at hchild
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            rcases ih.read hread with
              ⟨Q₀, visO, δ, u, hread₀, hbranches⟩ | hfresh
            · exact Or.inl ⟨.deref :: Q₀, visO, δ, u,
                Read.pinnedMutBorrow rfl rfl hread₀,
                by simp [hbranches]⟩
            · exact Or.inr (fun hmem =>
                hfresh (Finset.mem_insert_of_mem hmem))
        | field _ => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    /- A cyclic mutable loan is a leaf, exactly like an ordinary mutable loan,
       and it is not a mutable loan/borrow/shared loan, so every read is
       refuted. -/
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    constructor
    intro Q visT ℓ γ w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp at heq
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, _⟩ := hread
        simp [Value.childAt] at hchild

theorem Subtype.sharedLoanOriginOrFresh {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v')
    {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value}
    (hread : Read v' Q (.shrLoan vis ℓ α v_inner)) :
    (∃ (Q₀ : PathElems) (vis₀ : Bool) (β : Option Lifetime) (w_inner : Value),
      Read v Q₀ (.shrLoan vis₀ ℓ β w_inner) ∧
      PathElems.branches Q₀ = PathElems.branches Q) ∨
    ℓ ∉ Λ :=
  hsub.sharedLoanOriginsOrFresh.read hread


/-! ### Cyclic loan/borrow links across a transport step

`Value.CyclicLinksR R` records that cyclic mutable loans and cyclic mutable
borrows correspond, in both directions, across a transport step. The loan
identifier and the base future type `τ_f` are always preserved, so for the
leaf-like cyclic loan the only thing to track is the position of the read,
through `branches`. A cyclic borrow's position is tracked through `borrowTrace`
(a `cycle` step crosses a borrow exactly as `deref` does), and its retained
value is related by the parameter `R`.

`Value.CyclicLinks` is the instantiation at `Eq`, used for a retargeting step:
`Subtype-CyclicMutableBorrow` preserves the retained value, so both directions
of transport carry the whole payload of `Env.WellFormed.{cmlToCmb,cmbToCml}`
unchanged. A reorganization *write* may instead reach inside a cyclic mutable
borrow through `cycle`, and then `R` is the relation that write maintains. -/

/-- A value whose head constructor is neither of the two cyclic constructors. -/
def Value.NotCyclicRoot : Value → Prop
  | .cyclicMutLoan _ _ _ _ _ _ => False
  | .cyclicMutBorrow _ _ _ _ _ _ _ _ => False
  | _ => True

/-- Reads of cyclic mutable loans and of cyclic mutable borrows correspond, in
    both directions, between two values related by a transport step.

    The retained value of a cyclic mutable borrow is related by the parameter
    `R`. A `Subtype` step keeps it *equal* (`Subtype-CyclicMutableBorrow` fixes
    it), which is the `Value.CyclicLinks` instantiation below; a reorganization
    write may however reach *inside* a cyclic mutable borrow through `cycle`,
    and then `R` is the relation that write maintains. -/
structure Value.CyclicLinksR (R : Value → Value → Prop)
    (source target : Value) : Prop where
  loanTarget : ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
    Read source Q (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    ∃ (Q' : PathElems) (vis' : Bool) (β : Option Lifetime)
      (τs' : List BC.Ty),
      Read target Q' (.cyclicMutLoan vis' ℓ Α_c β τ_f τs') ∧
      PathElems.branches Q' = PathElems.branches Q
  loanOrigin : ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
    Read target Q (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    ∃ (Q₀ : PathElems) (vis₀ : Bool) (β : Option Lifetime)
      (τs₀ : List BC.Ty),
      Read source Q₀ (.cyclicMutLoan vis₀ ℓ Α_c β τ_f τs₀) ∧
      PathElems.branches Q₀ = PathElems.branches Q
  borrowTarget : ∀ {Q : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value},
    Read source Q (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) →
    ∃ (Q' : PathElems) (β : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty)
      (v'_c : Value),
      Read target Q' (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧ R v_c v'_c ∧
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q
  borrowOrigin : ∀ {Q : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value},
    Read target Q (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) →
    ∃ (Q₀ : PathElems) (β : Option Lifetime) (τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c : BC.Ty)
      (v₀_c : Value),
      Read source Q₀ (.cyclicMutBorrow ℓ Α_c β τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c v₀_c) ∧ R v₀_c v_c ∧
      PathElems.borrowTrace Q₀ = PathElems.borrowTrace Q

/-- The instantiation used across a `Subtype` step, where
    `Subtype-CyclicMutableBorrow` keeps the retained value fixed. -/
abbrev Value.CyclicLinks (source target : Value) : Prop :=
  Value.CyclicLinksR Eq source target

private theorem Value.CyclicLinksR.mono {R R' : Value → Value → Prop}
    (hRR' : ∀ {a b : Value}, R a b → R' a b) {v w : Value}
    (h : Value.CyclicLinksR R v w) : Value.CyclicLinksR R' v w := by
  refine ⟨h.loanTarget, h.loanOrigin, ?_, ?_⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hread', hrel, hb⟩ := h.borrowTarget hread
    exact ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hread', hRR' hrel, hb⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨Q₀, β, σ_p_0, σ_p, σ_c_0, σ_c, v₀_c, hread₀, hrel, hb⟩ := h.borrowOrigin hread
    exact ⟨Q₀, β, σ_p_0, σ_p, σ_c_0, σ_c, v₀_c, hread₀, hRR' hrel, hb⟩

/-- A `Subtype`-flavoured cyclic link is a link for any reflexive relation. -/
theorem Value.CyclicLinks.toR {R : Value → Value → Prop}
    (hR : ∀ x : Value, R x x) {v w : Value}
    (h : v.CyclicLinks w) : Value.CyclicLinksR R v w :=
  h.mono (fun heq => heq ▸ hR _)

/-- The `Eq`-flavoured reading of `Value.CyclicLinksR.borrowTarget`: the
    retained value is literally preserved. -/
theorem Value.CyclicLinks.borrowTarget {v w : Value} (h : v.CyclicLinks w)
    {Q : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hread : Read v Q (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (Q' : PathElems) (β : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty),
      Read w Q' (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v_c) ∧
      PathElems.borrowTrace Q' = PathElems.borrowTrace Q := by
  obtain ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hread', hrel, hb⟩ :=
    Value.CyclicLinksR.borrowTarget h hread
  subst hrel
  exact ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, hread', hb⟩

/-- The `Eq`-flavoured reading of `Value.CyclicLinksR.borrowOrigin`. -/
theorem Value.CyclicLinks.borrowOrigin {v w : Value} (h : v.CyclicLinks w)
    {Q : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hread : Read w Q (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (Q₀ : PathElems) (β : Option Lifetime) (τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c : BC.Ty),
      Read v Q₀ (.cyclicMutBorrow ℓ Α_c β τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c v_c) ∧
      PathElems.borrowTrace Q₀ = PathElems.borrowTrace Q := by
  obtain ⟨Q₀, β, σ_p_0, σ_p, σ_c_0, σ_c, v₀_c, hread₀, hrel, hb⟩ :=
    Value.CyclicLinksR.borrowOrigin h hread
  subst hrel
  exact ⟨Q₀, β, σ_p_0, σ_p, σ_c_0, σ_c, hread₀, hb⟩

private theorem Value.CyclicLinksR.symm {R : Value → Value → Prop} {v w : Value}
    (h : Value.CyclicLinksR R v w) :
    Value.CyclicLinksR (fun a b => R b a) w v :=
  ⟨h.loanOrigin, h.loanTarget, h.borrowOrigin, h.borrowTarget⟩

theorem Value.CyclicLinksR.refl {R : Value → Value → Prop}
    (hR : ∀ x : Value, R x x) {v : Value} : Value.CyclicLinksR R v v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q vis ℓ Α_c α τ_f τs hread
    exact ⟨Q, vis, α, τs, hread, rfl⟩
  · intro Q vis ℓ Α_c α τ_f τs hread
    exact ⟨Q, vis, α, τs, hread, rfl⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    exact ⟨Q, α, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hread, hR _, rfl⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    exact ⟨Q, α, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hread, hR _, rfl⟩

private theorem Value.CyclicLinks.refl {v : Value} : v.CyclicLinks v :=
  Value.CyclicLinksR.refl (fun _ => rfl)

private theorem Value.CyclicLinksR.trans {R : Value → Value → Prop}
    (hR : ∀ a b c : Value, R a b → R b c → R a c) {u v w : Value}
    (h₀ : Value.CyclicLinksR R u v) (h₁ : Value.CyclicLinksR R v w) :
    Value.CyclicLinksR R u w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q vis ℓ Α_c α τ_f τs hread
    obtain ⟨Q₁, vis₁, β, τs₁, hread₁, hb₁⟩ := h₀.loanTarget hread
    obtain ⟨Q₂, vis₂, γ, τs₂, hread₂, hb₂⟩ := h₁.loanTarget hread₁
    exact ⟨Q₂, vis₂, γ, τs₂, hread₂, hb₂.trans hb₁⟩
  · intro Q vis ℓ Α_c α τ_f τs hread
    obtain ⟨Q₁, vis₁, β, τs₁, hread₁, hb₁⟩ := h₁.loanOrigin hread
    obtain ⟨Q₂, vis₂, γ, τs₂, hread₂, hb₂⟩ := h₀.loanOrigin hread₁
    exact ⟨Q₂, vis₂, γ, τs₂, hread₂, hb₂.trans hb₁⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨Q₁, β, σ_p_0, σ_p, σ_c_0, σ_c, v₁_c, hread₁, hrel₁, hb₁⟩ := h₀.borrowTarget hread
    obtain ⟨Q₂, γ, ρ_p_0, ρ_p, ρ_c_0, ρ_c, v₂_c, hread₂, hrel₂, hb₂⟩ := h₁.borrowTarget hread₁
    exact ⟨Q₂, γ, ρ_p_0, ρ_p, ρ_c_0, ρ_c, v₂_c, hread₂, hR _ _ _ hrel₁ hrel₂, hb₂.trans hb₁⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨Q₁, β, σ_p_0, σ_p, σ_c_0, σ_c, v₁_c, hread₁, hrel₁, hb₁⟩ := h₁.borrowOrigin hread
    obtain ⟨Q₂, γ, ρ_p_0, ρ_p, ρ_c_0, ρ_c, v₂_c, hread₂, hrel₂, hb₂⟩ := h₀.borrowOrigin hread₁
    exact ⟨Q₂, γ, ρ_p_0, ρ_p, ρ_c_0, ρ_c, v₂_c, hread₂, hR _ _ _ hrel₂ hrel₁, hb₂.trans hb₁⟩

private theorem Value.CyclicLinks.trans {u v w : Value}
    (h₀ : u.CyclicLinks v) (h₁ : v.CyclicLinks w) :
    u.CyclicLinks w :=
  Value.CyclicLinksR.trans (fun _ _ _ h h' => h.trans h') h₀ h₁

private theorem Value.CyclicLinksR.chain {R : Value → Value → Prop}
    (hRrefl : ∀ x : Value, R x x)
    (hRtrans : ∀ a b c : Value, R a b → R b c → R a c)
    {vl : List Value} {n : Nat} {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.CyclicLinksR R (vl[i]?.getD default) (vl[i + 1]?.getD default)) :
    Value.CyclicLinksR R source target := by
  have hstart : vl[0]?.getD default = source := by simp [hfirst]
  have hend : vl[n]?.getD default = target := by simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      Value.CyclicLinksR R source (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact Value.CyclicLinksR.refl hRrefl
    | succ i ih =>
        have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
        have hlt : i < n := Nat.lt_of_succ_le hi
        exact (ih hi').trans hRtrans (hsteps i hlt)
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

theorem Value.CyclicLinks.chain {vl : List Value} {n : Nat}
    {source target : Value}
    (hfirst : vl[0]? = some source)
    (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.CyclicLinks (vl[i]?.getD default) (vl[i + 1]?.getD default)) :
    source.CyclicLinks target :=
  Value.CyclicLinksR.chain (fun _ => rfl) (fun _ _ _ h h' => h.trans h')
    hfirst hlast hsteps

private theorem read_of_single_child {S inner : Value} {e : PathElem}
    (hinv : ∀ {e' : PathElem} {u : Value},
      S.childAt e' = some u → e' = e ∧ u = inner)
    {Q : PathElems} {w : Value} (hread : Read S Q w) :
    (Q = [] ∧ S = w) ∨ ∃ Q₀, Q = e :: Q₀ ∧ Read inner Q₀ w := by
  cases Q with
  | nil => exact Or.inl ⟨rfl, Read.det (Read.base rfl rfl) hread⟩
  | cons e' Q =>
      rw [Read.cons_iff] at hread
      obtain ⟨child, hchild, hread⟩ := hread
      obtain ⟨he, hu⟩ := hinv hchild
      subst he
      subst hu
      exact Or.inr ⟨Q, rfl, hread⟩

/-- Transport through a wrapper that both values share: a single child, reached
    by the same path element on either side. -/
theorem Value.CyclicLinksR.wrap {R : Value → Value → Prop}
    {S T inner inner' : Value} {e : PathElem}
    (hSinv : ∀ {e' : PathElem} {u : Value},
      S.childAt e' = some u → e' = e ∧ u = inner)
    (hTinv : ∀ {e' : PathElem} {u : Value},
      T.childAt e' = some u → e' = e ∧ u = inner')
    (hSchild : S.childAt e = some inner)
    (hTchild : T.childAt e = some inner')
    (hSroot : S.NotCyclicRoot) (hTroot : T.NotCyclicRoot)
    (h : Value.CyclicLinksR R inner inner') :
    Value.CyclicLinksR R S T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q vis ℓ Α_c α τ_f τs hread
    rcases read_of_single_child hSinv hread with
      ⟨_, hS⟩ | ⟨Q₀, hQ, hread₀⟩
    · subst hS; simp [Value.NotCyclicRoot] at hSroot
    · subst hQ
      obtain ⟨Q', vis', β, τs', hread', hb⟩ := h.loanTarget hread₀
      exact ⟨e :: Q', vis', β, τs',
        Read.cons_iff.mpr ⟨inner', hTchild, hread'⟩,
        by
          cases e with
          | var | ifThenElse => simp [hb]
          | deref => simp [hb]
          | loan => simp [hb]
          | bot => simp [hb]
          | cycle => simp [hb]
          | field => simp [hb]⟩
  · intro Q vis ℓ Α_c α τ_f τs hread
    rcases read_of_single_child hTinv hread with
      ⟨_, hT⟩ | ⟨Q₀, hQ, hread₀⟩
    · subst hT; simp [Value.NotCyclicRoot] at hTroot
    · subst hQ
      obtain ⟨Q', vis', β, τs', hread', hb⟩ := h.loanOrigin hread₀
      exact ⟨e :: Q', vis', β, τs',
        Read.cons_iff.mpr ⟨inner, hSchild, hread'⟩,
        by
          cases e with
          | var | ifThenElse => simp [hb]
          | deref => simp [hb]
          | loan => simp [hb]
          | bot => simp [hb]
          | cycle => simp [hb]
          | field => simp [hb]⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    rcases read_of_single_child hSinv hread with
      ⟨_, hS⟩ | ⟨Q₀, hQ, hread₀⟩
    · subst hS; simp [Value.NotCyclicRoot] at hSroot
    · subst hQ
      obtain ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hread', hrel, hb⟩ := h.borrowTarget hread₀
      exact ⟨e :: Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v'_c,
        Read.cons_iff.mpr ⟨inner', hTchild, hread'⟩, hrel,
        by
          cases e with
          | var | ifThenElse => simp [hb]
          | deref => simp [hb]
          | loan => simp [hb]
          | bot => simp [hb]
          | cycle => simp [hb]
          | field => simp [hb]⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    rcases read_of_single_child hTinv hread with
      ⟨_, hT⟩ | ⟨Q₀, hQ, hread₀⟩
    · subst hT; simp [Value.NotCyclicRoot] at hTroot
    · subst hQ
      obtain ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v₀_c, hread', hrel, hb⟩ := h.borrowOrigin hread₀
      exact ⟨e :: Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v₀_c,
        Read.cons_iff.mpr ⟨inner, hSchild, hread'⟩, hrel,
        by
          cases e with
          | var | ifThenElse => simp [hb]
          | deref => simp [hb]
          | loan => simp [hb]
          | bot => simp [hb]
          | cycle => simp [hb]
          | field => simp [hb]⟩

theorem Value.CyclicLinks.wrap {S T inner inner' : Value} {e : PathElem}
    (hSinv : ∀ {e' : PathElem} {u : Value},
      S.childAt e' = some u → e' = e ∧ u = inner)
    (hTinv : ∀ {e' : PathElem} {u : Value},
      T.childAt e' = some u → e' = e ∧ u = inner')
    (hSchild : S.childAt e = some inner)
    (hTchild : T.childAt e = some inner')
    (hSroot : S.NotCyclicRoot) (hTroot : T.NotCyclicRoot)
    (h : inner.CyclicLinks inner') : S.CyclicLinks T :=
  Value.CyclicLinksR.wrap hSinv hTinv hSchild hTchild hSroot hTroot h

/-- Transport through a wrapper added on the *target* side only. The path
    element must be invisible to both `branches` and `borrowTrace`, i.e. one of
    `loan`, `bot`, `var`. -/
private theorem Value.CyclicLinksR.wrapRight {R : Value → Value → Prop}
    {S T inner' : Value} {e : PathElem}
    (hTinv : ∀ {e' : PathElem} {u : Value},
      T.childAt e' = some u → e' = e ∧ u = inner')
    (hTchild : T.childAt e = some inner')
    (hTroot : T.NotCyclicRoot)
    (hbranch : ∀ Q : PathElems,
      PathElems.branches (e :: Q) = PathElems.branches Q)
    (htrace : ∀ Q : PathElems,
      PathElems.borrowTrace (e :: Q) = PathElems.borrowTrace Q)
    (h : Value.CyclicLinksR R S inner') : Value.CyclicLinksR R S T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q vis ℓ Α_c α τ_f τs hread
    obtain ⟨Q', vis', β, τs', hread', hb⟩ := h.loanTarget hread
    exact ⟨e :: Q', vis', β, τs',
      Read.cons_iff.mpr ⟨inner', hTchild, hread'⟩,
      by rw [hbranch]; exact hb⟩
  · intro Q vis ℓ Α_c α τ_f τs hread
    rcases read_of_single_child hTinv hread with
      ⟨_, hT⟩ | ⟨Q₀, hQ, hread₀⟩
    · subst hT; simp [Value.NotCyclicRoot] at hTroot
    · subst hQ
      obtain ⟨Q', vis', β, τs', hread', hb⟩ := h.loanOrigin hread₀
      exact ⟨Q', vis', β, τs', hread', by rw [hbranch]; exact hb⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hread', hrel, hb⟩ := h.borrowTarget hread
    exact ⟨e :: Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v'_c,
      Read.cons_iff.mpr ⟨inner', hTchild, hread'⟩, hrel,
      by rw [htrace]; exact hb⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    rcases read_of_single_child hTinv hread with
      ⟨_, hT⟩ | ⟨Q₀, hQ, hread₀⟩
    · subst hT; simp [Value.NotCyclicRoot] at hTroot
    · subst hQ
      obtain ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v₀_c, hread', hrel, hb⟩ := h.borrowOrigin hread₀
      exact ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v₀_c, hread', hrel, by rw [htrace]; exact hb⟩

private theorem Value.CyclicLinks.wrapRight {S T inner' : Value} {e : PathElem}
    (hTinv : ∀ {e' : PathElem} {u : Value},
      T.childAt e' = some u → e' = e ∧ u = inner')
    (hTchild : T.childAt e = some inner')
    (hTroot : T.NotCyclicRoot)
    (hbranch : ∀ Q : PathElems,
      PathElems.branches (e :: Q) = PathElems.branches Q)
    (htrace : ∀ Q : PathElems,
      PathElems.borrowTrace (e :: Q) = PathElems.borrowTrace Q)
    (h : S.CyclicLinks inner') : S.CyclicLinks T :=
  Value.CyclicLinksR.wrapRight hTinv hTchild hTroot hbranch htrace h

/-- Transport through a wrapper present on the *source* side only. -/
private theorem Value.CyclicLinksR.wrapLeft {R : Value → Value → Prop}
    {S T inner : Value} {e : PathElem}
    (hSinv : ∀ {e' : PathElem} {u : Value},
      S.childAt e' = some u → e' = e ∧ u = inner)
    (hSchild : S.childAt e = some inner)
    (hSroot : S.NotCyclicRoot)
    (hbranch : ∀ Q : PathElems,
      PathElems.branches (e :: Q) = PathElems.branches Q)
    (htrace : ∀ Q : PathElems,
      PathElems.borrowTrace (e :: Q) = PathElems.borrowTrace Q)
    (h : Value.CyclicLinksR R inner T) : Value.CyclicLinksR R S T :=
  (Value.CyclicLinksR.wrapRight hSinv hSchild hSroot hbranch htrace
    h.symm).symm

private theorem Value.CyclicLinks.wrapLeft {S T inner : Value} {e : PathElem}
    (hSinv : ∀ {e' : PathElem} {u : Value},
      S.childAt e' = some u → e' = e ∧ u = inner)
    (hSchild : S.childAt e = some inner)
    (hSroot : S.NotCyclicRoot)
    (hbranch : ∀ Q : PathElems,
      PathElems.branches (e :: Q) = PathElems.branches Q)
    (htrace : ∀ Q : PathElems,
      PathElems.borrowTrace (e :: Q) = PathElems.borrowTrace Q)
    (h : inner.CyclicLinks T) : S.CyclicLinks T :=
  Value.CyclicLinksR.wrapLeft hSinv hSchild hSroot hbranch htrace h

private theorem read_of_leaf {S : Value}
    (hS : ∀ {e : PathElem} {u : Value}, S.childAt e ≠ some u)
    {Q : PathElems} {w : Value} (hread : Read S Q w) :
    Q = [] ∧ S = w := by
  cases Q with
  | nil => exact ⟨rfl, Read.det (Read.base rfl rfl) hread⟩
  | cons e' Q =>
      rw [Read.cons_iff] at hread
      obtain ⟨child, hchild, _⟩ := hread
      exact absurd hchild hS

/-- Two leaves carry no cyclic read at all. -/
private theorem Value.CyclicLinksR.leaf {R : Value → Value → Prop} {S T : Value}
    (hS : ∀ {e : PathElem} {u : Value}, S.childAt e ≠ some u)
    (hT : ∀ {e : PathElem} {u : Value}, T.childAt e ≠ some u)
    (hSroot : S.NotCyclicRoot) (hTroot : T.NotCyclicRoot) :
    Value.CyclicLinksR R S T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q vis ℓ Α_c α τ_f τs hread
    obtain ⟨_, hS'⟩ := read_of_leaf hS hread
    subst hS'; simp [Value.NotCyclicRoot] at hSroot
  · intro Q vis ℓ Α_c α τ_f τs hread
    obtain ⟨_, hT'⟩ := read_of_leaf hT hread
    subst hT'; simp [Value.NotCyclicRoot] at hTroot
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨_, hS'⟩ := read_of_leaf hS hread
    subst hS'; simp [Value.NotCyclicRoot] at hSroot
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨_, hT'⟩ := read_of_leaf hT hread
    subst hT'; simp [Value.NotCyclicRoot] at hTroot

private theorem Value.CyclicLinks.leaf {S T : Value}
    (hS : ∀ {e : PathElem} {u : Value}, S.childAt e ≠ some u)
    (hT : ∀ {e : PathElem} {u : Value}, T.childAt e ≠ some u)
    (hSroot : S.NotCyclicRoot) (hTroot : T.NotCyclicRoot) :
    S.CyclicLinks T :=
  Value.CyclicLinksR.leaf hS hT hSroot hTroot


/-- Transport through a positional wrapper (tuple or ADT). -/
theorem cyclicLinksR_fields {R : Value → Value → Prop}
    {S T : Value} {vs vs' : List Value}
    (hS : ∀ {e : PathElem} {u : Value},
      S.childAt e = some u → ∃ i, e = PathElem.field i ∧ vs[i]? = some u)
    (hT : ∀ {e : PathElem} {u : Value},
      T.childAt e = some u → ∃ i, e = PathElem.field i ∧ vs'[i]? = some u)
    (hSfield : ∀ i, i < vs.length → S.childAt (.field i) = vs[i]?)
    (hTfield : ∀ i, i < vs'.length → T.childAt (.field i) = vs'[i]?)
    (hSroot : S.NotCyclicRoot) (hTroot : T.NotCyclicRoot)
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.CyclicLinksR R (vs[i]) (vs'[i])) :
    Value.CyclicLinksR R S T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q vis ℓ Α_c α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det (Read.base (v := S) rfl rfl) hread
        subst heq; simp [Value.NotCyclicRoot] at hSroot
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        obtain ⟨i, he, hget⟩ := hS hchild
        subst he
        obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
        subst hvi
        obtain ⟨Q', vis', β, τs', hread', hb⟩ := (h i hi).loanTarget hread
        refine ⟨.field i :: Q', vis', β, τs', ?_, by simp [hb]⟩
        refine Read.cons_iff.mpr ⟨vs'[i], ?_, hread'⟩
        rw [hTfield i (by omega)]
        simp
  · intro Q vis ℓ Α_c α τ_f τs hread
    cases Q with
    | nil =>
        have heq := Read.det (Read.base (v := T) rfl rfl) hread
        subst heq; simp [Value.NotCyclicRoot] at hTroot
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        obtain ⟨i, he, hget⟩ := hT hchild
        subst he
        obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
        subst hvi
        have hi' : i < vs.length := by omega
        obtain ⟨Q', vis', β, τs', hread', hb⟩ := (h i hi').loanOrigin hread
        refine ⟨.field i :: Q', vis', β, τs', ?_, by simp [hb]⟩
        refine Read.cons_iff.mpr ⟨vs[i], ?_, hread'⟩
        rw [hSfield i hi']
        simp
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    cases Q with
    | nil =>
        have heq := Read.det (Read.base (v := S) rfl rfl) hread
        subst heq; simp [Value.NotCyclicRoot] at hSroot
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        obtain ⟨i, he, hget⟩ := hS hchild
        subst he
        obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
        subst hvi
        obtain ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hread', hrel, hb⟩ :=
          (h i hi).borrowTarget hread
        refine ⟨.field i :: Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, ?_, hrel, by simp [hb]⟩
        refine Read.cons_iff.mpr ⟨vs'[i], ?_, hread'⟩
        rw [hTfield i (by omega)]
        simp
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    cases Q with
    | nil =>
        have heq := Read.det (Read.base (v := T) rfl rfl) hread
        subst heq; simp [Value.NotCyclicRoot] at hTroot
    | cons e Q =>
        rw [Read.cons_iff] at hread
        obtain ⟨child, hchild, hread⟩ := hread
        obtain ⟨i, he, hget⟩ := hT hchild
        subst he
        obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
        subst hvi
        have hi' : i < vs.length := by omega
        obtain ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v₀_c, hread', hrel, hb⟩ :=
          (h i hi').borrowOrigin hread
        refine ⟨.field i :: Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v₀_c, ?_, hrel, by simp [hb]⟩
        refine Read.cons_iff.mpr ⟨vs[i], ?_, hread'⟩
        rw [hSfield i hi']
        simp

private theorem cyclicLinks_fields {S T : Value} {vs vs' : List Value}
    (hS : ∀ {e : PathElem} {u : Value},
      S.childAt e = some u → ∃ i, e = PathElem.field i ∧ vs[i]? = some u)
    (hT : ∀ {e : PathElem} {u : Value},
      T.childAt e = some u → ∃ i, e = PathElem.field i ∧ vs'[i]? = some u)
    (hSfield : ∀ i, i < vs.length → S.childAt (.field i) = vs[i]?)
    (hTfield : ∀ i, i < vs'.length → T.childAt (.field i) = vs'[i]?)
    (hSroot : S.NotCyclicRoot) (hTroot : T.NotCyclicRoot)
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), (vs[i]).CyclicLinks (vs'[i])) :
    S.CyclicLinks T :=
  cyclicLinksR_fields hS hT hSfield hTfield hSroot hTroot hlen h

/-- `Subtype-CyclicMutableLoan` keeps the loan identifier and the base future
    type; a cyclic mutable loan is a leaf. -/
private theorem Value.CyclicLinksR.cyclicMutLoan {R : Value → Value → Prop}
    {vis vis' : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α β : Option Lifetime} {τ_f : BC.Ty} {τs τs' : List BC.Ty} :
    Value.CyclicLinksR R (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs)
      (.cyclicMutLoan vis' ℓ Α_c β τ_f τs') := by
  have hS : ∀ {e : PathElem} {u : Value},
      (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).childAt e ≠ some u := by
    intro e u hc; simp [Value.childAt] at hc
  have hT : ∀ {e : PathElem} {u : Value},
      (Value.cyclicMutLoan vis' ℓ Α_c β τ_f τs').childAt e ≠ some u := by
    intro e u hc; simp [Value.childAt] at hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q vis₁ ℓ₁ A₁ α₁ τ₁ τs₁ hread
    obtain ⟨hQ, heq⟩ := read_of_leaf hS hread
    subst hQ
    injection heq with h₁ h₂ h₃ h₄ h₅ h₆
    subst_vars
    exact ⟨[], vis', β, τs', Read.base rfl rfl, rfl⟩
  · intro Q vis₁ ℓ₁ A₁ α₁ τ₁ τs₁ hread
    obtain ⟨hQ, heq⟩ := read_of_leaf hT hread
    subst hQ
    injection heq with h₁ h₂ h₃ h₄ h₅ h₆
    subst_vars
    exact ⟨[], vis, α, τs, Read.base rfl rfl, rfl⟩
  · intro Q ℓ₁ A₁ α₁ τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨hQ, heq⟩ := read_of_leaf hS hread
    simp at heq
  · intro Q ℓ₁ A₁ α₁ τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨hQ, heq⟩ := read_of_leaf hT hread
    simp at heq

private theorem Value.CyclicLinks.cyclicMutLoan {vis vis' : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α β : Option Lifetime} {τ_f : BC.Ty} {τs τs' : List BC.Ty} :
    (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).CyclicLinks
      (.cyclicMutLoan vis' ℓ Α_c β τ_f τs') :=
  Value.CyclicLinksR.cyclicMutLoan

/-- The only child of a cyclic mutable borrow is its retained value, reached
    through `cycle`. -/
private theorem childAt_cyclicMutBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value} {e' : PathElem} {u : Value}
    (hc : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).childAt e' = some u) :
    e' = PathElem.cycle ∧ u = v_c := by
  cases e' with
  | var | ifThenElse => simp_all [Value.childAt]
  | deref => simp_all [Value.childAt]
  | loan => simp_all [Value.childAt]
  | bot => simp_all [Value.childAt]
  | cycle => simp_all [Value.childAt]
  | field => simp_all [Value.childAt]

/-- `Subtype-CyclicMutableBorrow` keeps the loan identifier and the retained
    value; the retained value is reached through `cycle` on either side. In the
    general form the two retained values only have to be related by `R`. -/
theorem Value.CyclicLinksR.cyclicMutBorrow {R : Value → Value → Prop}
    {ℓ : LoanId} {Α_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty} {v_c v'_c : Value}
    (hrel : R v_c v'_c) (hinner : Value.CyclicLinksR R v_c v'_c) :
    Value.CyclicLinksR R (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
      (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) := by
  have hSinv : ∀ {e' : PathElem} {u : Value},
      (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).childAt e' = some u →
        e' = PathElem.cycle ∧ u = v_c := childAt_cyclicMutBorrow
  have hTinv : ∀ {e' : PathElem} {u : Value},
      (Value.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c).childAt e' = some u →
        e' = PathElem.cycle ∧ u = v'_c := childAt_cyclicMutBorrow
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q vis ℓ₁ A₁ α₁ τ_f τs hread
    rcases read_of_single_child hSinv hread with ⟨_, hS⟩ | ⟨Q₀, hQ, hread₀⟩
    · simp at hS
    · subst hQ
      obtain ⟨Q', vis', γ, τs', hread', hb⟩ := hinner.loanTarget hread₀
      exact ⟨.cycle :: Q', vis', γ, τs',
        Read.cyclicMutBorrow rfl rfl hread', by simp [hb]⟩
  · intro Q vis ℓ₁ A₁ α₁ τ_f τs hread
    rcases read_of_single_child hTinv hread with ⟨_, hT⟩ | ⟨Q₀, hQ, hread₀⟩
    · simp at hT
    · subst hQ
      obtain ⟨Q', vis', γ, τs', hread', hb⟩ := hinner.loanOrigin hread₀
      exact ⟨.cycle :: Q', vis', γ, τs',
        Read.cyclicMutBorrow rfl rfl hread', by simp [hb]⟩
  · intro Q ℓ₁ A₁ α₁ σ_p_0 σ_p σ_c_0 σ_c w hread
    rcases read_of_single_child hSinv hread with ⟨hQ, hS⟩ | ⟨Q₀, hQ, hread₀⟩
    · subst hQ
      injection hS with h₁ h₂ h₃ h₄ h₅ h₆
      subst_vars
      exact ⟨[], β, τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, Read.base rfl rfl, hrel, rfl⟩
    · subst hQ
      obtain ⟨Q', γ, ρ_p_0, ρ_p, ρ_c_0, ρ_c, w', hread', hrel', hb⟩ :=
        hinner.borrowTarget hread₀
      exact ⟨.cycle :: Q', γ, ρ_p_0, ρ_p, ρ_c_0, ρ_c, w',
        Read.cyclicMutBorrow rfl rfl hread', hrel', by simp [hb]⟩
  · intro Q ℓ₁ A₁ α₁ σ_p_0 σ_p σ_c_0 σ_c w hread
    rcases read_of_single_child hTinv hread with ⟨hQ, hT⟩ | ⟨Q₀, hQ, hread₀⟩
    · subst hQ
      injection hT with h₁ h₂ h₃ h₄ h₅ h₆
      subst_vars
      exact ⟨[], α, τ_p_0, τ_p, τ_c_0, τ_c, v_c, Read.base rfl rfl, hrel, rfl⟩
    · subst hQ
      obtain ⟨Q', γ, ρ_p_0, ρ_p, ρ_c_0, ρ_c, w₀, hread', hrel', hb⟩ :=
        hinner.borrowOrigin hread₀
      exact ⟨.cycle :: Q', γ, ρ_p_0, ρ_p, ρ_c_0, ρ_c, w₀,
        Read.cyclicMutBorrow rfl rfl hread', hrel', by simp [hb]⟩

private theorem Value.CyclicLinks.cyclicMutBorrow {ℓ : LoanId} {Α_c : BC.LftSet}
    {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty} {v_c : Value} :
    (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).CyclicLinks
      (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v_c) :=
  Value.CyclicLinksR.cyclicMutBorrow rfl Value.CyclicLinks.refl


/-- Cyclic mutable loans and cyclic mutable borrows correspond, in both
    directions, across a single `Subtype` step. Neither of the two rules that
    relate them touches the payload of `Env.WellFormed.{cmlToCmb,cmbToCml}`:
    `Subtype-CyclicMutableLoan` fixes the base future type `τ_f` and
    `Subtype-CyclicMutableBorrow` fixes the retained value `v_c`. -/
theorem Subtype.cyclicLinks {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v.CyclicLinks v' := by
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ source target _ => source.CyclicLinks target)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    apply Value.CyclicLinks.leaf
    · intro e u
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt]
    · intro e u
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt]
    · trivial
    · trivial
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih
    apply Value.CyclicLinks.wrap (e := .ifThenElse)
    · apply Value.single_child_of_equations
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · apply Value.single_child_of_equations
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · rfl
    · trivial
    · trivial
    · exact ih
  case resLoan =>
    intros
    subst_vars
    rename_i ih
    apply Value.CyclicLinks.wrap (e := .loan)
    · apply Value.single_child_of_equations
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · apply Value.single_child_of_equations
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · rfl
    · trivial
    · trivial
    · exact ih
  case activatedResLoan | activatedResBorrow =>
    intros
    subst_vars
    rename_i ih
    apply Value.CyclicLinks.wrap (e := .loan)
    · apply Value.single_child_of_equations
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · apply Value.single_child_of_equations
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · rfl
    · trivial
    · trivial
    · exact ih
  case cyclicResLoan =>
    intros
    subst_vars
    apply Value.CyclicLinks.wrap (e := .loan)
    · apply Value.single_child_of_equations
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · apply Value.single_child_of_equations
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · rfl
    · trivial
    · trivial
    · exact .refl
  case resBorrow | cyclicResBorrow =>
    intros
    subst_vars
    apply Value.CyclicLinks.leaf
    · intro e u
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt]
    · intro e u
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt]
    · trivial
    · trivial
  case activatedResLoanLeft | activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih
    apply Value.CyclicLinks.wrapLeft (e := .loan)
    · apply Value.single_child_of_equations
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · trivial
    · intro Q; rfl
    · intro Q; rfl
    · exact ih
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    apply Value.CyclicLinks.wrapRight (e := .loan)
    · apply Value.single_child_of_equations
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
    · rfl
    · trivial
    · intro Q; rfl
    · intro Q; rfl
    · exact .refl
  case refl =>
    intro Α Λ source target heq
    subst target
    exact Value.CyclicLinks.refl
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact ih₀₁.trans ih₁₂
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c
      hsource htarget hle hp hcur ih
    subst source
    subst target
    exact ih.wrap (e := .deref)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl rfl trivial trivial
  case pinnedMutBorrow =>
    intro Α Λ source target ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c
      hsource htarget hβ hp hc
    subst source
    subst target
    exact (Value.CyclicLinks.refl (v := v_c)).wrap (e := .deref)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl rfl trivial trivial
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v?
      hsource htarget hle hp hc
    subst source
    subst target
    cases v? with
    | none =>
        exact Value.CyclicLinks.leaf
          (by intro e u hc; simp [Value.childAt] at hc)
          (by intro e u hc; simp [Value.childAt] at hc)
          trivial trivial
    | some w =>
        exact Value.CyclicLinks.refl.wrap (e := .bot)
          (by
            intro e' u hc
            cases e' with
            | var | ifThenElse => simp_all [Value.childAt]
            | deref => simp_all [Value.childAt]
            | loan => simp_all [Value.childAt]
            | bot => simp_all [Value.childAt]
            | cycle => simp_all [Value.childAt]
            | field => simp_all [Value.childAt])
          (by
            intro e' u hc
            cases e' with
            | var | ifThenElse => simp_all [Value.childAt]
            | deref => simp_all [Value.childAt]
            | loan => simp_all [Value.childAt]
            | bot => simp_all [Value.childAt]
            | cycle => simp_all [Value.childAt]
            | field => simp_all [Value.childAt])
          rfl rfl trivial trivial
  case shrBorrow =>
    intro Α Λ source target ℓ α₀ τ₀ α β τ τ' hsource htarget hle hshared
    subst source
    subst target
    exact Value.CyclicLinks.leaf
      (by intro e u hc; simp [Value.childAt] at hc)
      (by intro e u hc; simp [Value.childAt] at hc)
      trivial trivial
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v? hsource htarget hle hshared
    subst source
    subst target
    cases v? with
    | none =>
        exact Value.CyclicLinks.leaf
          (by intro e u hc; simp [Value.childAt] at hc)
          (by intro e u hc; simp [Value.childAt] at hc)
          trivial trivial
    | some w =>
        exact Value.CyclicLinks.refl.wrap (e := .bot)
          (by
            intro e' u hc
            cases e' with
            | var | ifThenElse => simp_all [Value.childAt]
            | deref => simp_all [Value.childAt]
            | loan => simp_all [Value.childAt]
            | bot => simp_all [Value.childAt]
            | cycle => simp_all [Value.childAt]
            | field => simp_all [Value.childAt])
          (by
            intro e' u hc
            cases e' with
            | var | ifThenElse => simp_all [Value.childAt]
            | deref => simp_all [Value.childAt]
            | loan => simp_all [Value.childAt]
            | bot => simp_all [Value.childAt]
            | cycle => simp_all [Value.childAt]
            | field => simp_all [Value.childAt])
          rfl rfl trivial trivial
  case mutLoan =>
    intro Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    exact Value.CyclicLinks.leaf
      (by intro e u hc; simp [Value.childAt] at hc)
      (by intro e u hc; simp [Value.childAt] at hc)
      trivial trivial
  case virtualMutLoan =>
    intro Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih
    subst source
    subst target
    exact ih.wrap (e := .loan)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl rfl trivial trivial
  case fakeMutLoan =>
    intro Α Λ source target inner inner' α β
      hsource htarget hle hinner ih
    subst source
    subst target
    exact ih.wrap (e := .loan)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl rfl trivial trivial
  case virtualMutLoanDeadLeft =>
    intro Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih
    subst source
    obtain ⟨hfirst', hlast', ih'⟩ := listChain_getD hlen hfirst hlast ih
    have hchain : inner.CyclicLinks target :=
      Value.CyclicLinks.chain hfirst' hlast' ih'
    exact hchain.wrapLeft (e := .loan)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl trivial (fun _ => rfl) (fun _ => rfl)
  case fakeMutLoanDeadLeft =>
    intro Α Λ source target inner α hsource hdead hinner ih
    subst source
    exact ih.wrapLeft (e := .loan)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl trivial (fun _ => rfl) (fun _ => rfl)
  case shrLoan =>
    intro Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih
    subst source
    subst target
    exact ih.wrap (e := .loan)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl rfl trivial trivial
  case shrLoanDeadLeft =>
    intro Α Λ source target inner vis ℓ α hsource hdead hinner ih
    subst source
    exact ih.wrapLeft (e := .loan)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl trivial (fun _ => rfl) (fun _ => rfl)
  case box =>
    intro Α Λ source target inner inner' hsource htarget hinner ih
    subst source
    subst target
    exact ih.wrap (e := .deref)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl rfl trivial trivial
  case tuple =>
    intro Α Λ source target vs vs' hsource htarget hlen hcomponents ih
    subst source
    subst target
    exact cyclicLinks_fields
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (fun i _ => rfl) (fun i _ => rfl) trivial trivial hlen ih
  case adt =>
    intro Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ζ ζ' φ φ'
      hsource htarget hshape hshape' hlenτ hcompτ hargs hη hφ hζ hex hlen hcomponents hfields ih
    subst source
    subst target
    exact cyclicLinks_fields
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (fun i _ => rfl) (fun i _ => rfl) trivial trivial hlen ih
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hsource htarget hT₀ hlenτ₀ harity₀ hτs₀
      hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hcomponents ih
    subst source
    subst target
    exact cyclicLinks_fields
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (fun i _ => rfl) (fun i _ => rfl) trivial trivial hlen ih
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hnone hlen hcomponents ih
    subst source
    subst target
    exact cyclicLinks_fields
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (fun i _ => rfl) (fun i _ => rfl) trivial trivial hlen ih
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hsource htarget hT hn hV hlen hcomponents ih
    subst source
    subst target
    exact cyclicLinks_fields
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (fun i _ => rfl) (fun i _ => rfl) trivial trivial hlen ih
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hsource htarget hlenτ' hcompat' hlen
      hcomponents hT hα hn hex hσ htyped ih
    subst source
    subst target
    exact cyclicLinks_fields
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (by
        intro e u hc
        cases e with
        | field i => exact ⟨i, rfl, hc⟩
        | var | ifThenElse => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc)
      (fun i _ => rfl) (fun i _ => rfl) trivial trivial hlen ih
  case bot =>
    intro Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih
    subst source
    subst target
    exact ih.wrapRight (e := .bot)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl trivial (fun _ => rfl) (fun _ => rfl)
  case mutBorrowDeadRight =>
    intro Α Λ source target inner' α' τ_p' τ_c'
      htarget hdead hinner hforget hpc hcompat ih
    subst target
    exact ih.wrapRight (e := .bot)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl trivial (fun _ => rfl) (fun _ => rfl)
  case shrBorrowDeadRight =>
    intro Α Λ source target inner' α' τ'
      htarget hdead hinner hforget hcompat ih
    subst target
    exact ih.wrapRight (e := .bot)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl trivial (fun _ => rfl) (fun _ => rfl)
  case botBotEmpty =>
    intro Α Λ source target τ τ' hsource htarget hcompat
    subst source
    subst target
    exact Value.CyclicLinks.leaf
      (by intro e u hc; simp [Value.childAt] at hc)
      (by intro e u hc; simp [Value.childAt] at hc)
      trivial trivial
  case botBotValue =>
    intro Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih
    subst source
    subst target
    exact ih.wrap (e := .bot)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl rfl trivial trivial
  case deadMutBorrowValue =>
    intro Α Λ source target inner inner' aS aT tp0 tp tp' tc0 tc tc'
      hsource htarget hα hp hc hinner hforget htype ih
    subst source
    subst target
    exact ih.wrap (e := .bot)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl rfl trivial trivial
  case deadShrBorrowValue =>
    intro Α Λ source target inner inner' aS aT t0 t t'
      hsource htarget hα hs hinner hforget htype ih
    subst source
    subst target
    exact ih.wrap (e := .bot)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl rfl trivial trivial
  case virtualMutLoanRight =>
    intro Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih
    subst source
    subst target
    exact ih.wrapRight (e := .loan)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl trivial (fun _ => rfl) (fun _ => rfl)
  case fakeMutLoanRight =>
    intro Α Λ source target inner inner' α
      hsource htarget hinner ih
    subst source
    subst target
    exact ih.wrapRight (e := .loan)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl trivial (fun _ => rfl) (fun _ => rfl)
  case shrLoanRight =>
    intro Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih
    subst source
    subst target
    exact ih.wrapRight (e := .loan)
      (by
        intro e' u hc
        cases e' with
        | var | ifThenElse => simp_all [Value.childAt]
        | deref => simp_all [Value.childAt]
        | loan => simp_all [Value.childAt]
        | bot => simp_all [Value.childAt]
        | cycle => simp_all [Value.childAt]
        | field => simp_all [Value.childAt])
      rfl trivial (fun _ => rfl) (fun _ => rfl)
  case cyclicMutBorrow =>
    intro Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc
    subst source
    subst target
    exact Value.CyclicLinks.cyclicMutBorrow
  case cyclicMutLoan =>
    intro Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead
    subst source
    subst target
    exact Value.CyclicLinks.cyclicMutLoan

theorem SubtypeSteps.cyclicLinks {Δ : TyVarCtx}
    {Γ : LftCtx} {v v' : Value}
    (hsteps : SubtypeSteps D Δ Γ v v') :
    v.CyclicLinks v' := by
  induction hsteps with
  | refl => exact Value.CyclicLinks.refl
  | step hsub => exact hsub.cyclicLinks
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁

end BorrowCheck.LLBCA

end
