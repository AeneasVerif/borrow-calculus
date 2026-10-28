module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetHyps
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetVar
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetIte

@[expose] public section

/-!
# N3 — structure of the backward transport of `chain_forget` (the D-chain core)

N3 (positional `HasTypeY` plus `chain_forget` of the type gives funded LLBCα forgettability)
reduces, through HasType-Exact, to the *D-chain core*: `chain_forget` of the image `toBC(v)` gives
`Forgettable` of `v`. `ChainTransport D Δ Γ v` is that statement for one value, in `ext(Γ)`, for
every `μ^?`, index, budget and `inside` meeting `HiddenBudget` (the budget is hidden, the index
and `μ^?` are not: the side conditions of all head decompositions then hold,
`budget_hidden_side`). The core is proved by induction on `v`, one lemma per value form below,
each taking `ChainTransport` of the sub-values as hypothesis.

Modularity in the consumed set: everything here is in `ext(Γ)` (nothing consumed). The tuple and
constructor forms check their components in contexts consuming the siblings' budgets (P3: the
siblings' *used* budgets); their case lemmas are to be written against the P3 definitions, from
`chainForget.tuple_inv` (which yields exactly each component's used budget, in `ext(Γ)`) and a
lemma adding the siblings' used lifetimes as consumed.

Forms covered here (sorry-free): literal, type variable, shared borrows, bottom, function pointer,
dead mutable borrow, the leaf loans / borrows (visible and hidden mutable loans, cyclic mutable
loan, reserved borrow, cyclic reserved borrow, cyclic reserved loan), ghost, shared loan (hidden
and visible), fake mutable loan, box, if-then-else.
Not covered yet: tuple / constructor (P3), mutable borrow and reserved loan (`res = true`: the
content half at `inside = true` needs every budget lifetime above the borrow lifetime, and the
content index must be aligned with the D-FILT anchor `filter(Γ, β₀, Α)`), the payloads stored with
a typing (cyclic mutable borrow, activated reserved borrow / loan, `res = false` reserved loan,
virtual mutable loan: N3 itself on the stored typing, with its budget split), folded ADT.

Proof-only. -/

namespace BorrowCheck.LLBCA

/-- The side conditions of N3: the budget is made of hidden lifetimes, while the enclosing
    shared-loan lifetimes and `μ^?` are not hidden. Proof-only. -/
def HiddenBudget (Γ : LftCtx) (μ : Option Lifetime) (Α : BC.LftSet) (Y : Multiset Lifetime) :
    Prop :=
  (∀ γ ∈ Y, γ ∈ Γ.hidden) ∧ (∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Γ.hidden) ∧
    (∀ a, μ = some a → a ∉ Γ.hidden)

/-- The D-chain core of N3 for the value `v`: `chain_forget` of its image gives its funded LLBCα
    forgettability, in `ext(Γ)`. Proof-only. -/
def ChainTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value) : Prop :=
  ∀ (μ : Option Lifetime) (Α : BC.LftSet) (Y : Multiset Lifetime) (inside : Bool),
    HiddenBudget Γ μ Α Y → chainForget D Δ (.ext Γ) μ Α Y inside v.toBC →
      Forgettable D Δ (.ext Γ) μ Α Y inside v

namespace HiddenBudget

variable {Γ : LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}

/-- The side conditions of the head decompositions. -/
theorem side (h : HiddenBudget Γ μ Α Y) :
    (∀ γ ∈ Y, ¬ BC.LftDead (Γ : BC.LftCtx) (some γ)) ∧
      (∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y) ∧
      (∀ x ∈ Y, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ) :=
  budget_hidden_side h.1 h.2.1 h.2.2

/-- Entering a shared loan whose lifetime is not hidden. -/
theorem insert (h : HiddenBudget Γ μ Α Y) {α : Option Lifetime}
    (hα : ∀ a, α = some a → a ∉ Γ.hidden) : HiddenBudget Γ μ (insert α Α) Y := by
  refine ⟨h.1, fun γ hγ a ha => ?_, h.2.2⟩
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  case inl => exact hα a ha
  case inr => exact h.2.1 γ hγ a ha

end HiddenBudget

namespace ChainTransport

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

theorem lit (q : Option (SymbolId × Bool)) (lv : Literal) : ChainTransport D Δ Γ (.lit q lv) :=
  fun _ _ _ _ _ _ => .lit rfl

theorem var (name : String) (inner : Value) : ChainTransport D Δ Γ (.var name inner) := by
  intro μ Α Y inside _ h
  simp only [Value.toBC] at h
  exact .var rfl h.var_inv

theorem shrBorrow (ℓ : LoanId) (β₀ : Lifetime) (τ₀ : BC.Value) (β : Option Lifetime)
    (τ : BC.Value) : ChainTransport D Δ Γ (.shrBorrow ℓ β₀ τ₀ β τ) :=
  fun _ _ _ _ _ _ => .shrBorrow rfl

theorem deadShrBorrow (β : Option Lifetime) (τ₀ τ : BC.Value) :
    ChainTransport D Δ Γ (.deadShrBorrow β τ₀ τ) :=
  fun _ _ _ _ _ _ => .deadShrBorrow rfl

theorem bot (v : Option Value) (τ : BC.Value) : ChainTransport D Δ Γ (.bot v τ) :=
  fun _ _ _ _ _ _ => .bot rfl

theorem fnPtr (f : String) (τs : List BC.Value) (τ_fn τ_fn_0 : BC.Value) :
    ChainTransport D Δ Γ (.fnPtr f τs τ_fn τ_fn_0) :=
  fun _ _ _ _ _ _ => .fnPtr rfl

theorem deadMutBorrow (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value)
    (ηs : List Lifetime) : ChainTransport D Δ Γ (.deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c ηs) :=
  fun _ _ _ _ _ _ => .deadMutBorrow rfl (BC.ExtLftCtx.notForbidden_ext _ _)

/-- Prefixing ExtSubtype-MutableLoan-Dead-Left: a hidden loan of a dead lifetime. -/
theorem _root_.BorrowCheck.LLBCA.chainForget.of_dead_mutLoan {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {β : Option Lifetime}
    {τ : BC.Value} (hd : BC.LftDead (Γ : BC.LftCtx) β)
    (h : chainForget D Δ (.ext Γ) μ Α Y inside τ) :
    chainForget D Δ (.ext Γ) μ Α Y inside (.mutLoan β τ) := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  exact ⟨Y₁, X, τ', hY, hc,
    Chain.cons (.mutLoanDeadLeft rfl rfl (by simp) hd (BC.ExtSubtype.refl_ext τ)) hch, hf⟩

theorem mutLoan_vis (ℓ : LoanId) (β₀ β : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    ChainTransport D Δ Γ (.mutLoan true ℓ β₀ β τ_f τs) := by
  intro μ Α Y inside _ h
  simp only [Value.toBC] at h
  exact .mutLoan rfl h

theorem mutLoan_hidden (ℓ : LoanId) (β₀ β : Lifetime) (τ_f : BC.Value) (τs : List BC.Value)
    (hd : BC.LftDead (Γ : BC.LftCtx) (some β)) :
    ChainTransport D Δ Γ (.mutLoan false ℓ β₀ β τ_f τs) := by
  intro μ Α Y inside _ h
  simp only [Value.toBC] at h
  exact .mutLoan rfl (chainForget.of_dead_mutLoan hd h)

theorem cyclicMutLoan_vis (ℓ : LoanId) (Α_c : BC.LftSet) (β : Option Lifetime)
    (τ_f : BC.Value) (τs : List BC.Value) :
    ChainTransport D Δ Γ (.cyclicMutLoan true ℓ Α_c β τ_f τs) := by
  intro μ Α Y inside _ h
  simp only [Value.toBC] at h
  exact .cyclicMutLoan rfl h

theorem cyclicMutLoan_hidden (ℓ : LoanId) (Α_c : BC.LftSet) (β : Option Lifetime)
    (τ_f : BC.Value) (τs : List BC.Value) (hd : BC.LftDead (Γ : BC.LftCtx) β) :
    ChainTransport D Δ Γ (.cyclicMutLoan false ℓ Α_c β τ_f τs) := by
  intro μ Α Y inside _ h
  simp only [Value.toBC] at h
  exact .cyclicMutLoan rfl (chainForget.of_dead_mutLoan hd h)

theorem resBorrow (res : Bool) (ℓ : LoanId) (α₀ α β₀ : Lifetime) (β : Option Lifetime)
    (τ_p τ_f_0 τ_f : BC.Value) (τs : List BC.Value) :
    ChainTransport D Δ Γ (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) := by
  intro μ Α Y inside _ h
  cases res with
  | false =>
    simp only [Value.toBC] at h
    exact .resBorrow rfl (fun h => by cases h) (fun _ => h)
  | true =>
    simp only [Value.toBC] at h
    exact .resBorrow rfl (fun _ => h) (fun h => by cases h)

theorem cyclicResBorrow (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime) (β : Option Lifetime)
    (τ_f_0 τ_f τ_p : BC.Value) (τs : List BC.Value) :
    ChainTransport D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) := by
  intro μ Α Y inside _ h
  simp only [Value.toBC] at h
  exact .cyclicResBorrow rfl h

theorem cyclicResLoan_vis (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ β : Lifetime) (τ_f : BC.Value)
    (τs : List BC.Value) (v_c : Value) :
    ChainTransport D Δ Γ (.cyclicResLoan true ℓ Α_c β₀ β τ_f τs v_c) := by
  intro μ Α Y inside _ h
  simp only [Value.toBC] at h
  exact .cyclicResLoan rfl h

theorem cyclicResLoan_hidden (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ β : Lifetime) (τ_f : BC.Value)
    (τs : List BC.Value) (v_c : Value) (hd : BC.LftDead (Γ : BC.LftCtx) (some β)) :
    ChainTransport D Δ Γ (.cyclicResLoan false ℓ Α_c β₀ β τ_f τs v_c) := by
  intro μ Α Y inside _ h
  simp only [Value.toBC] at h
  exact .cyclicResLoan rfl (chainForget.of_dead_mutLoan hd h)

theorem ghost {v : Value} (ηs : List Lifetime) (ih : ChainTransport D Δ Γ v) :
    ChainTransport D Δ Γ (.ghost v ηs) := by
  intro μ Α Y inside hb h
  simp only [Value.toBC] at h
  exact .ghost rfl (ih μ Α Y inside hb h)

theorem shrLoan_hidden {v : Value} (ℓ : LoanId) (α : Option Lifetime)
    (ih : ChainTransport D Δ Γ v) : ChainTransport D Δ Γ (.shrLoan false ℓ α v) := by
  intro μ Α Y inside hb h
  simp only [Value.toBC] at h
  refine .shrLoan rfl (fun h => absurd h Bool.false_ne_true) ?_
  rw [if_neg Bool.false_ne_true]
  exact ih μ Α Y inside hb h

/-- A visible shared loan whose lifetime is not hidden. -/
theorem shrLoan_vis {v : Value} (ℓ : LoanId) {α : Option Lifetime}
    (hα : ∀ a, α = some a → a ∉ Γ.hidden) (ih : ChainTransport D Δ Γ v) :
    ChainTransport D Δ Γ (.shrLoan true ℓ α v) := by
  intro μ Α Y inside hb h
  simp only [Value.toBC] at h
  refine .shrLoan rfl (fun _ => ?_) ?_
  · cases inside with
    | true => exact Or.inl rfl
    | false => exact Or.inr h.shrLoan_side
  · rw [if_pos rfl]
    exact ih μ (insert α Α) Y inside (hb.insert hα) h.of_shrLoan_ext

theorem fakeMutLoan {v : Value} (α : Option Lifetime) (ih : ChainTransport D Δ Γ v) :
    ChainTransport D Δ Γ (.fakeMutLoan α v) := by
  intro μ Α Y inside hb h
  simp only [Value.toBC] at h
  refine .fakeMutLoan rfl ?_ (ih μ Α Y inside hb h.of_mutLoan_ext)
  cases inside with
  | true => exact Or.inl rfl
  | false => exact Or.inr h.mutLoan_dead

/-- A box whose content's image is well formed. -/
theorem box (hD : D.WellFormed) {v : Value} (hw : v.toBC.WellFormed D Δ.toBC)
    (ih : ChainTransport D Δ Γ v) : ChainTransport D Δ Γ (.box v) := by
  intro μ Α Y inside hb h
  simp only [Value.toBC] at h
  obtain ⟨hlive, _, hnb⟩ := hb.side
  exact .box rfl (ih μ Α Y true hb (h.box_inv_mu hD hlive hw hnb))

/-- An if-then-else whose branches' images are well formed. -/
theorem ifThenElse (hD : D.WellFormed) (s : SymbolId) (b : Bool) {v : Value} (τ_i_0 τ : BC.Value)
    (hw : v.toBC.WellFormed D Δ.toBC) (hwτ : τ.WellFormed D Δ.toBC)
    (ih : ChainTransport D Δ Γ v) : ChainTransport D Δ Γ (.ifThenElse s b v τ_i_0 τ) := by
  intro μ Α Y inside hb h
  obtain ⟨hlive, hΑY, hnb⟩ := hb.side
  cases b with
  | true =>
    simp only [Value.toBC, if_true] at h
    exact .ifThenElse rfl (ih μ Α Y inside hb (h.ite_inv_mu hD false hlive hΑY hw hnb))
      (h.ite_inv_mu hD true hlive hΑY hwτ hnb)
  | false =>
    simp only [Value.toBC] at h
    exact .ifThenElse rfl (ih μ Α Y inside hb (h.ite_inv_mu hD true hlive hΑY hw hnb))
      (h.ite_inv_mu hD false hlive hΑY hwτ hnb)

end ChainTransport

end BorrowCheck.LLBCA

end
