module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetHyps
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetVar
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetIte
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetBorrowIn
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetResFuture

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

Modularity in the consumed set: everything here is in `ext(Γ)` (nothing consumed), and so are
the components of Forgettable-Tuple / -Adt (constructor applications), which do not consume their
siblings' budgets. Their case lemmas are to come from `chainForget.tuple_inv` (each component's
chain in `ext(Γ)`, the components' binders summing to at most the budget) and the induction; the
obstacle is the funding: Forgettable-Tuple funds `hidden(vs[i])` and the binders `U_i` of the
component from one budget `Y_i ⊇ hidden(vs[i]) ∪ U_i`, `⊎ Y_i ⊆ Y`, while a component's chain may
bind a lifetime hidden in a sibling, whose image does not show it. This is a genuine failure of
`ChainTransport` at tuples (session 2026-10-29, par-w4): `struct S<∃'e> { f: &'e int }`,
`a ≤ c`, `β ≤ β₀`, `c` hidden; `v = (MB(β, S, S{&a}), w)` with `w` a folded `S` hiding `[c]`;
`Y = [c]`, `μ = none`, `Α = ∅`. BC: one ExtSubtype-Tuple step gives `c` to the first component,
whose content step weakens `&a` to `&c` and folds `S` binding `c`; then the tuple is forgotten.
LLBCα: Forgettable-Tuple forces `Y_2 ⊇ hidden(w) = [c]`, hence `U_1 ⊆ Y_1 = ∅`, while
Forgettable-MutableBorrow needs a chain `cons S [&a int] ≤* S`, every one of which binds a budget
lifetime (ExtSubtype-Cons-Adt binds the existential to `Γ.exists`). At the typed payloads the
chain comes from an LLBCα typing (funded like Forgettable) followed by BC forgettability in
`ext(Γ)`, which binds nothing, and a transport stated for that shape avoids the failure; the
`chain_forget` premises of the leaf rules (Forgettable-ReservedBorrow, read by
`Forgettable.mutBorrow_of_resBorrow`) are arbitrary BC chains, where it applies.

Forms covered here (sorry-free): literal, type variable, shared borrows, bottom, function pointer,
dead mutable borrow, the leaf loans / borrows (visible and hidden mutable loans, cyclic mutable
loan, reserved borrow, cyclic reserved borrow, cyclic reserved loan), ghost, shared loan (hidden
and visible), fake mutable loan, box, if-then-else, mutable borrow and reserved loan
(`res = true`); the last two are stated for one budget rather than as `ChainTransport`.
Not covered yet: tuple / constructor (funding, above), the payloads stored with a typing (cyclic mutable
borrow, activated reserved borrow / loan, `res = false` reserved loan, virtual mutable loan: N3
itself on the stored typing, with its budget split), folded ADT.

Proof-only. -/

namespace BorrowCheck.LLBCA

/-- The side conditions of N3: the budget is made of hidden lifetimes, while the enclosing
    shared-loan lifetimes and `μ^?` are not hidden. Proof-only. -/
def HiddenBudget (Γ : LftCtx) (μ : Option Lifetime) (Α : BC.LftSet) (Y : Multiset Lifetime) :
    Prop :=
  (∀ γ ∈ Y, γ ∈ Γ.hidden) ∧ (∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Γ.hidden) ∧
    (∀ a, μ = some a → a ∉ Γ.hidden)

/-- No lifetime of `X` is below a lifetime of the index `Α` (the binder form of the index side
    condition, Q5 of `exadt-budget-questions.md`). Proof-only. -/
def BelowNone (Γ : LftCtx) (Α : BC.LftSet) (X : Finset Lifetime) : Prop :=
  ∀ x ∈ X, ∀ e ∈ Α, ∀ a, e = some a → ¬ BC.LftLe (Γ : BC.LftCtx) (some x) (some a)

/-- The side conditions of N3 in binder form: the budget is made of hidden lifetimes below no
    lifetime of the index (`BelowNone`), and `μ^?` is not hidden. Weaker than `HiddenBudget`
    (`HiddenBudget.toB`): the index may hold hidden lifetimes, provided no budget lifetime is
    below them. Proof-only. -/
def HiddenBudgetB (Γ : LftCtx) (μ : Option Lifetime) (Α : BC.LftSet) (Y : Multiset Lifetime) :
    Prop :=
  (∀ γ ∈ Y, γ ∈ Γ.hidden) ∧ BelowNone Γ Α Y.toFinset ∧ (∀ a, μ = some a → a ∉ Γ.hidden)

/-- The D-chain core of N3 for the value `v`: `chain_forget` of its image gives its funded LLBCα
    forgettability, in `ext(Γ)`. Proof-only. -/
def ChainTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value) : Prop :=
  ∀ (μ : Option Lifetime) (Α : BC.LftSet) (Y : Multiset Lifetime) (inside : Bool),
    HiddenBudgetB Γ μ Α Y → chainForget D Δ (.ext Γ) μ Α Y inside v.toBC →
      Forgettable D Δ (.ext Γ) μ Α Y inside v

namespace BelowNone

variable {Γ : LftCtx} {Α : BC.LftSet} {X : Finset Lifetime}

/-- An index of lifetimes that are not hidden is above no hidden lifetime. -/
theorem of_not_hidden (hX : ∀ x ∈ X, x ∈ Γ.hidden)
    (hΑ : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Γ.hidden) : BelowNone Γ Α X :=
  fun x hx e he a ha => LftCtx.not_le_of_hidden (hX x hx) (fun y hy => by
    cases hy
    exact hΑ e he a ha)

theorem mono {X' : Finset Lifetime} (h : BelowNone Γ Α X) (hX : X' ⊆ X) : BelowNone Γ Α X' :=
  fun x hx => h x (hX hx)

/-- Entering a shared loan whose lifetime is not hidden, for hidden lifetimes. -/
theorem insert (h : BelowNone Γ Α X) (hX : ∀ x ∈ X, x ∈ Γ.hidden) {α : Option Lifetime}
    (hα : ∀ a, α = some a → a ∉ Γ.hidden) : BelowNone Γ (insert α Α) X := by
  intro x hx e he a ha
  rcases Finset.mem_insert.mp he with rfl | he
  case inl => exact LftCtx.not_le_of_hidden (hX x hx) (fun y hy => by
    cases hy
    exact hα a ha)
  case inr => exact h x hx e he a ha

/-- Filtering the index below a lifetime keeps it above no lifetime of `X`. -/
theorem filterLe (h : BelowNone Γ Α X) (β₀ : Option Lifetime) :
    BelowNone Γ (BC.LftSet.filterLe (Γ : BC.LftCtx) β₀ Α) X := by
  intro x hx e he a ha hle
  cases β₀ with
  | none => simp [BC.LftSet.filterLe] at he
  | some β₀ =>
    simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at he
    obtain ⟨g, ⟨_, _, β, hβ, hgβ⟩, rfl⟩ := he
    cases ha
    exact h x hx (some β) hβ β rfl (hle.trans hgβ)

end BelowNone

/-- `HiddenBudget` (index not hidden) gives the binder form. -/
theorem HiddenBudget.toB {Γ : LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} (h : HiddenBudget Γ μ Α Y) : HiddenBudgetB Γ μ Α Y :=
  ⟨h.1, .of_not_hidden (fun x hx => h.1 x (Multiset.mem_toFinset.mp hx)) h.2.1, h.2.2⟩

namespace HiddenBudgetB

variable {Γ : LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}

/-- The side conditions of the head decompositions. -/
theorem side (h : HiddenBudgetB Γ μ Α Y) :
    (∀ γ ∈ Y, ¬ BC.LftDead (Γ : BC.LftCtx) (some γ)) ∧
      (∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y) ∧
      (∀ x ∈ Y, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ) :=
  ⟨fun γ hγ => LftCtx.not_dead_of_hidden (h.1 γ hγ),
    fun γ hγ a ha haY => h.2.1 a (Multiset.mem_toFinset.mpr haY) γ hγ a ha (BC.LftLe.refl rfl),
    fun x hx => LftCtx.not_le_of_hidden (h.1 x hx) h.2.2⟩

/-- Entering a shared loan whose lifetime is not hidden. -/
theorem insert (h : HiddenBudgetB Γ μ Α Y) {α : Option Lifetime}
    (hα : ∀ a, α = some a → a ∉ Γ.hidden) : HiddenBudgetB Γ μ (insert α Α) Y :=
  ⟨h.1, h.2.1.insert (fun x hx => h.1 x (Multiset.mem_toFinset.mp hx)) hα, h.2.2⟩

/-- The side conditions hold at a smaller budget. -/
theorem mono {Y' : Multiset Lifetime} (h : HiddenBudgetB Γ μ Α Y') (hY : Y ≤ Y') :
    HiddenBudgetB Γ μ Α Y :=
  ⟨fun γ hγ => h.1 γ (Multiset.mem_of_le hY hγ),
    h.2.1.mono (fun _ hx => Multiset.mem_toFinset.mpr
      (Multiset.mem_of_le hY (Multiset.mem_toFinset.mp hx))), h.2.2⟩

/-- The side conditions at the empty budget: `μ^?` not hidden. -/
theorem zero (hμ : ∀ a, μ = some a → a ∉ Γ.hidden) : HiddenBudgetB Γ μ Α 0 :=
  ⟨fun γ hγ => absurd hγ (Multiset.notMem_zero γ),
    fun x hx => absurd (Multiset.mem_toFinset.mp hx) (Multiset.notMem_zero x), hμ⟩

/-- Adding hidden lifetimes below no lifetime of the index to the budget. -/
theorem add {U : Multiset Lifetime} (hU : ∀ γ ∈ U, γ ∈ Γ.hidden)
    (hUB : BelowNone Γ Α U.toFinset) (h : HiddenBudgetB Γ μ Α Y) : HiddenBudgetB Γ μ Α (U + Y) := by
  refine ⟨fun γ hγ => ?_, fun x hx => ?_, h.2.2⟩
  · rcases Multiset.mem_add.mp hγ with hγ | hγ
    case inl => exact hU γ hγ
    case inr => exact h.1 γ hγ
  · rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx) with hx | hx
    case inl => exact hUB x (Multiset.mem_toFinset.mpr hx)
    case inr => exact h.2.1 x (Multiset.mem_toFinset.mpr hx)

end HiddenBudgetB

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

/-- The filtered index of a borrow content meets the side conditions when the outer index does
    (binder form). -/
theorem _root_.BorrowCheck.LLBCA.HiddenBudgetB.filterLe {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} (hb : HiddenBudgetB Γ μ Α Y) {α : Option Lifetime}
    (hα : ∀ a, α = some a → a ∉ Γ.hidden) (β₀ : Option Lifetime) :
    HiddenBudgetB Γ α (BC.LftSet.filterLe (Γ : BC.LftCtx) β₀ Α) Y :=
  ⟨hb.1, hb.2.1.filterLe β₀, hα⟩

/-- The filtered index of a borrow content meets the side conditions when the outer index does. -/
theorem _root_.BorrowCheck.LLBCA.HiddenBudget.filterLe {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} (hb : HiddenBudget Γ μ Α Y) {α : Option Lifetime}
    (hα : ∀ a, α = some a → a ∉ Γ.hidden) (β₀ : Option Lifetime) :
    HiddenBudget Γ α (BC.LftSet.filterLe (Γ : BC.LftCtx) β₀ Α) Y := by
  refine ⟨hb.1, fun γ hγ a ha haH => ?_, hα⟩
  cases β₀ with
  | none => simp [BC.LftSet.filterLe] at hγ
  | some β₀ =>
    simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hγ
    obtain ⟨g, ⟨_, _, β, hβ, hgβ⟩, rfl⟩ := hγ
    cases ha
    obtain ⟨y, hy, hyH⟩ := LftCtx.hidden_of_le haH hgβ
    cases hy
    exact hb.2.1 (some β) hβ β rfl hyH

/-- Filtering at a longer lifetime keeps the lifetimes of the filter. -/
theorem _root_.BorrowCheck.BC.LftSet.filterLe_le {Γ₀ : BC.LftCtx} {α α₀ : Option Lifetime}
    (Α : BC.LftSet) (hle : BC.LftLe Γ₀ α α₀) :
    BC.LftSet.filterLe Γ₀ α Α ⊆ BC.LftSet.filterLe Γ₀ α₀ Α := by
  intro γ hγ
  cases α with
  | none => simp [BC.LftSet.filterLe] at hγ
  | some α =>
    cases α₀ with
    | none =>
      exfalso
      simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hγ
      obtain ⟨g, ⟨hg, hga, _⟩, rfl⟩ := hγ
      have hd := BC.LftDead.leDead BC.LftDead.empty (hga.trans hle)
      cases hd with
      | mem hn => exact hn hg
    | some α₀ =>
      simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hγ ⊢
      obtain ⟨g, ⟨hg, hga, hex⟩, rfl⟩ := hγ
      exact ⟨g, ⟨hg, hga.trans hle, hex⟩, rfl⟩

/-- **N3 at a mutable borrow** (content by `ChainTransport`): the kill chain by
    `chainForget.mutBorrow_kill`, the content by `chainForget.mutBorrow_content`. The borrow
    lifetime is not hidden and below the initial one (`Value.WellFormed`). -/
theorem mutBorrow (hD : D.WellFormed) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value} (ih : ChainTransport D Δ Γ v_c)
    (hle : BC.LftLe (Γ : BC.LftCtx) α (some α₀)) (hα : ∀ a, α = some a → a ∉ Γ.hidden)
    (hw : (BC.Value.mutBorrow α τ_p v_c.toBC).WellFormed D Δ.toBC)
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    (hb : HiddenBudgetB Γ μ Α Y)
    (h : chainForget D Δ (.ext Γ) μ Α Y inside (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).toBC) :
    Forgettable D Δ (.ext Γ) μ Α Y inside (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) := by
  simp only [Value.toBC] at h
  have hkill := chainForget.mutBorrow_kill hD h hw (budget_hidden_kill hb.1 hα)
  have hnb : ∀ x ∈ Y, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) α :=
    fun x hx => LftCtx.not_le_of_hidden (hb.1 x hx) hα
  have hc : chainForget D Δ (.ext Γ) α (BC.LftSet.filterLe (Γ : BC.LftCtx) (some α₀) Α) Y true
      v_c.toBC :=
    chainForget.mutBorrow_content hD _ (fun _ hγ => BC.LftSet.filterLe_le Α hle hγ) h hw
      hnb
  exact .mutBorrow rfl le_rfl (by simp [BC.ExtLftCtx.ext]) hkill
    (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
    (ih α _ Y true (hb.filterLe hα (some α₀)) hc)

/-- **N3 at a reserved loan** (`res = true`; content by `ChainTransport`): the kill chain and the
    content as at a mutable borrow (`chainForget.resLoan_kill`, `chainForget.resLoan_content`), the
    future part by `chainForget.resLoan_future_mu`. -/
theorem resLoan (hD : D.WellFormed) {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Value} {τs : List BC.Value} {vis : Bool} {v_c : Value}
    (ih : ChainTransport D Δ Γ v_c)
    (hle : BC.LftLe (Γ : BC.LftCtx) α (some α₀)) (hα : ∀ a, α = some a → a ∉ Γ.hidden)
    (hw : (BC.Value.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs)).WellFormed D Δ.toBC)
    (hwf : (BC.Value.mutLoan β (latestFuture τ_f τs)).WellFormed D Δ.toBC)
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    (hb : HiddenBudgetB Γ μ Α Y)
    (h : chainForget D Δ (.ext Γ) μ Α Y inside
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC) :
    Forgettable D Δ (.ext Γ) μ Α Y inside (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) := by
  simp only [Value.toBC] at h
  obtain ⟨hlive, hΑY, hnbμ⟩ := hb.side
  have hkill := chainForget.resLoan_kill hD h hw (budget_hidden_kill hb.1 hα)
  have hnb : ∀ x ∈ Y, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) α :=
    fun x hx => LftCtx.not_le_of_hidden (hb.1 x hx) hα
  have hc : chainForget D Δ (.ext Γ) α (BC.LftSet.filterLe (Γ : BC.LftCtx) (some α₀) Α) Y true
      v_c.toBC :=
    chainForget.resLoan_content hD _ (fun _ hγ => BC.LftSet.filterLe_le Α hle hγ) h hw
      hnb
  exact .resLoan rfl le_rfl (by simp [BC.ExtLftCtx.ext]) hkill
    (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
    (ih α _ Y true (hb.filterLe hα (some α₀)) hc)
    (h.resLoan_future_mu hD hlive hΑY hwf hnbμ)

end ChainTransport

end BorrowCheck.LLBCA

end
