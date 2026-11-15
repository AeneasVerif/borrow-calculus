/-
  BorrowCheck.LLBCA.Proofs.HiddenLists — `lists(v)` and the reads of `v`

  `lists(v)` (`Value.hiddenLists`, `doc/Proofs/llbca.typ` § Lifetime contexts) related
  to the reads of `v`: finiteness, membership, and the inclusion of the lists of a value
  read in `v`; and the lifetimes of the hidden lists unconstrained in a context
  (`Value.ListsUnconstrained`), the fact the transports of LLBCα forgettability need at
  the kill-steps of Forgettable-MutableBorrow / -ReservedLoan.
-/
module

public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Collapse
public import BorrowCheck.BC.Proofs.Symbols

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### `lists(v)` and the reads of `v` -/

/-- The lifetimes of the hidden lists of the ADT values read in `v`, before the finite
    conversion of `Value.hiddenLists`. Proof-only. -/
def Value.hiddenListsSet (v : Value) : Set Lifetime :=
  {η | ∃ (Pi : PathElems) (T : String) (n : Nat) (cons : Bool)
    (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
    (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
    Read v Pi (.adt T n cons αs? τs υs ηs τ_h_0?) ∧ η ∈ ηs}

private theorem subset_foldl_allLifetimes {vs : List Value} {c : Value} (hc : c ∈ vs) :
    c.allLifetimes ⊆ vs.foldl (fun acc v => acc ∪ v.allLifetimes) ∅ := by
  intro x hx
  exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨c, hc, hx⟩)

/-- The lifetimes of a child are lifetimes of its parent. -/
theorem Value.allLifetimes_childAt {v c : Value} {e : PathElem} (h : v.childAt e = some c) :
    c.allLifetimes ⊆ v.allLifetimes := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr
  | deadMutBorrow | deadShrBorrow =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | var x u =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | box u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | mutBorrow ℓ α₀ α τ_0 τ u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c u =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h
  | virtualMutLoan α₀ α u τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | fakeMutLoan α u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | shrLoan vis ℓ α u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | resLoan res ℓ α₀ α p u vis β₀ β f ts =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | activatedResLoan α p c₀ β f u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | activatedResBorrow α p β f u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | cyclicResLoan vis ℓ Α_c β₀ β f ts u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | ifThenElse σ b u τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          intro x hx
          simp [Value.allLifetimes, hx]
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h
  | bot o τ =>
      cases e with
      | bot =>
          cases o with
          | none => simp [Value.childAt] at h
          | some u =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              intro x hx
              simp [Value.allLifetimes, hx]
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          simp only [Value.allLifetimes]
          exact subset_foldl_allLifetimes (List.mem_of_getElem? h)
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  | adt T n cons αs? τs vs ηs τ_h_0? =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          intro x hx
          have hx' := subset_foldl_allLifetimes (List.mem_of_getElem? h) hx
          simp only [Value.allLifetimes, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr hx'))
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h

/-- The lifetimes of a value read in `v` are lifetimes of `v`. -/
theorem Read.allLifetimes_subset {v w : Value} {P : PathElems} (h : Read v P w) :
    w.allLifetimes ⊆ v.allLifetimes := by
  induction P generalizing v with
  | nil => rw [h.det (.base rfl rfl)]
  | cons e P ih =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      exact (ih hr).trans (Value.allLifetimes_childAt hc)

/-- `lists(v)` is finite: it is included in the lifetimes of `v`. -/
theorem Value.hiddenListsSet_finite (v : Value) : v.hiddenListsSet.Finite := by
  refine (v.allLifetimes.finite_toSet).subset ?_
  rintro η ⟨Pi, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hη⟩
  have hsub := Read.allLifetimes_subset hr
  exact hsub (by simp [Value.allLifetimes, hη])

/-- Membership in `lists(v)`: `η` is in the hidden list of an ADT value read in `v`. -/
theorem Value.mem_hiddenLists {v : Value} {η : Lifetime} :
    η ∈ v.hiddenLists ↔ η ∈ v.hiddenListsSet := by
  show η ∈ (open Classical in
    if h : v.hiddenListsSet.Finite then h.toFinset else ∅) ↔ _
  rw [dif_pos (Value.hiddenListsSet_finite v)]
  exact Set.Finite.mem_toFinset _

/-- The hidden lists of a value read in `v` are hidden lists of `v`. -/
theorem Read.hiddenLists_subset {v w : Value} {P : PathElems} (h : Read v P w) :
    w.hiddenLists ⊆ v.hiddenLists := by
  intro η hη
  obtain ⟨Q, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩ := Value.mem_hiddenLists.mp hη
  exact Value.mem_hiddenLists.mpr ⟨P ++ Q, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, h.append hr, hm⟩

/-! ### `lists(v)` by the shape of `v` -/

/-- The hidden lists of a child are hidden lists of the parent. -/
theorem Value.hiddenLists_childAt {v c : Value} {e : PathElem} (h : v.childAt e = some c) :
    c.hiddenLists ⊆ v.hiddenLists :=
  Read.hiddenLists_subset (Read.cons_iff.mpr ⟨c, h, .base rfl rfl⟩)

/-- The hidden list of an ADT value is included in its hidden lists. -/
theorem Value.mem_hiddenLists_adt {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {η : Lifetime} (hη : η ∈ ηs) :
    η ∈ (Value.adt T n cons αs? τs υs ηs τ_h_0?).hiddenLists :=
  Value.mem_hiddenLists.mpr ⟨[], T, n, cons, αs?, τs, υs, ηs, τ_h_0?, .base rfl rfl, hη⟩

/-- `lists(v) ⊆ S` when the hidden list of `v` itself (if `v` is an ADT value) and the
    hidden lists of its children are included in `S`. -/
theorem Value.hiddenLists_subset_of {v : Value} {S : Finset Lifetime}
    (hown : ∀ (T : String) (n : Nat) (cons : Bool) (αs? : Option (List (Option Lifetime)))
      (τs : List BC.Value) (υs : List Value) (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
      v = .adt T n cons αs? τs υs ηs τ_h_0? → ∀ η ∈ ηs, η ∈ S)
    (hchild : ∀ e c, v.childAt e = some c → c.hiddenLists ⊆ S) :
    v.hiddenLists ⊆ S := by
  intro η hη
  obtain ⟨Pi, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩ := Value.mem_hiddenLists.mp hη
  cases Pi with
  | nil => exact hown T n cons αs? τs υs ηs τ_h_0? (hr.det (.base rfl rfl)).symm η hm
  | cons e P =>
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      exact hchild e c hc
        (Value.mem_hiddenLists.mpr ⟨P, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr', hm⟩)

/-- A value which is not an ADT value and has a single child `u` has the hidden lists of
    `u`. -/
theorem Value.hiddenLists_eq_of_single {v u : Value} (e₀ : PathElem)
    (h₀ : v.childAt e₀ = some u) (hc : ∀ e c, v.childAt e = some c → c = u)
    (hnadt : ∀ (T : String) (n : Nat) (cons : Bool) (αs? : Option (List (Option Lifetime)))
      (τs : List BC.Value) (υs : List Value) (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
      v ≠ .adt T n cons αs? τs υs ηs τ_h_0?) :
    v.hiddenLists = u.hiddenLists := by
  refine Finset.Subset.antisymm ?_ (Value.hiddenLists_childAt h₀)
  refine Value.hiddenLists_subset_of (fun T n cons αs? τs υs ηs τ_h_0? he => ?_) ?_
  · exact absurd he (hnadt T n cons αs? τs υs ηs τ_h_0?)
  · intro e c hce
    rw [hc e c hce]

/-- A value which is not an ADT value and has no child has no hidden list. -/
theorem Value.hiddenLists_eq_empty_of_leaf {v : Value} (hc : ∀ e, v.childAt e = none)
    (hnadt : ∀ (T : String) (n : Nat) (cons : Bool) (αs? : Option (List (Option Lifetime)))
      (τs : List BC.Value) (υs : List Value) (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
      v ≠ .adt T n cons αs? τs υs ηs τ_h_0?) :
    v.hiddenLists = ∅ := by
  refine Finset.subset_empty.mp (Value.hiddenLists_subset_of ?_ ?_)
  · intro T n cons αs? τs υs ηs τ_h_0? he
    exact absurd he (hnadt T n cons αs? τs υs ηs τ_h_0?)
  · intro e c hce
    rw [hc e] at hce
    cases hce

theorem Value.hiddenLists_mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {u : Value} :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .deref rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | deref =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_cyclicMutBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {u : Value} :
    (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c u).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .cycle rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | cycle =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | loan | deref | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_virtualMutLoan {α₀ α : Lifetime} {u : Value} {τ_f : BC.Value}
    {τs : List BC.Value} :
    (Value.virtualMutLoan α₀ α u τ_f τs).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .loan rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_fakeMutLoan {α : Option Lifetime} {u : Value} :
    (Value.fakeMutLoan α u).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .loan rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_shrLoan {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {u : Value} :
    (Value.shrLoan vis ℓ α u).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .loan rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_resLoan {res : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {u : Value} {vis : Bool} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value} :
    (Value.resLoan res ℓ α₀ α τ_p u vis β₀ β τ_f τs).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .loan rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_activatedResLoan {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {β : Option Lifetime} {τ_f : BC.Value} {u : Value} :
    (Value.activatedResLoan α τ_p τ_c β τ_f u).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .loan rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_activatedResBorrow {α : Option Lifetime} {τ_p : BC.Value}
    {β : Option Lifetime} {τ_f : BC.Value} {u : Value} :
    (Value.activatedResBorrow α τ_p β τ_f u).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .loan rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_cyclicResLoan {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {u : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs u).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .loan rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_box {u : Value} : (Value.box u).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .deref rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | deref =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_botSome {u : Value} {τ : BC.Value} :
    (Value.bot (some u) τ).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .bot rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | bot =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | loan | cycle | deref | field | ifThenElse => simp [Value.childAt] at h

theorem Value.hiddenLists_ifThenElse {s : SymbolId} {b : Bool} {u : Value} {τ_i_0 τ : BC.Value} :
    (Value.ifThenElse s b u τ_i_0 τ).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .ifThenElse rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | ifThenElse =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | var | loan | cycle | deref | field | bot => simp [Value.childAt] at h

theorem Value.hiddenLists_var {x : String} {u : Value} :
    (Value.var x u).hiddenLists = u.hiddenLists := by
  refine Value.hiddenLists_eq_of_single .var rfl (fun e c h => ?_)
    (fun _ _ _ _ _ _ _ _ h => Value.noConfusion h)
  cases e with
  | var =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact h.symm
  | ifThenElse | loan | cycle | deref | field | bot => simp [Value.childAt] at h

/-- The childless constructors have no hidden list. -/
theorem Value.hiddenLists_leaf {v : Value}
    (hv : (∃ q l, v = .lit q l) ∨ (∃ β τ_p_0 τ_p τ_c_0 τ_c, v = .deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c) ∨
      (∃ vis ℓ β₀ β τ_f τs, v = .mutLoan vis ℓ β₀ β τ_f τs) ∨
      (∃ vis ℓ Α_c β τ_f τs, v = .cyclicMutLoan vis ℓ Α_c β τ_f τs) ∨
      (∃ ℓ α₀ τ₀ α τ, v = .shrBorrow ℓ α₀ τ₀ α τ) ∨
      (∃ α τ₀ τ, v = .deadShrBorrow α τ₀ τ) ∨
      (∃ res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f, v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) ∨
      (∃ ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs, v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) ∨
      (∃ f τs τ_fn τ_fn_0, v = .fnPtr f τs τ_fn τ_fn_0) ∨
      (∃ τ, v = .bot none τ)) :
    v.hiddenLists = ∅ := by
  refine Value.hiddenLists_eq_empty_of_leaf (fun e => ?_) (fun _ _ _ _ _ _ _ _ h => ?_)
  · rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩
    · cases e with
      | var | loan | cycle | deref | field | bot | ifThenElse => rfl
    · cases e with
      | var | loan | cycle | deref | field | bot | ifThenElse => rfl
    · cases e with
      | var | loan | cycle | deref | field | bot | ifThenElse => rfl
    · cases e with
      | var | loan | cycle | deref | field | bot | ifThenElse => rfl
    · cases e with
      | var | loan | cycle | deref | field | bot | ifThenElse => rfl
    · cases e with
      | var | loan | cycle | deref | field | bot | ifThenElse => rfl
    · cases e with
      | var | loan | cycle | deref | field | bot | ifThenElse => rfl
    · cases e with
      | var | loan | cycle | deref | field | bot | ifThenElse => rfl
    · cases e with
      | var | loan | cycle | deref | field | bot | ifThenElse => rfl
    · cases e with
      | var | loan | cycle | deref | field | bot | ifThenElse => rfl
  · rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩
    · exact Value.noConfusion h
    · exact Value.noConfusion h
    · exact Value.noConfusion h
    · exact Value.noConfusion h
    · exact Value.noConfusion h
    · exact Value.noConfusion h
    · exact Value.noConfusion h
    · exact Value.noConfusion h
    · exact Value.noConfusion h
    · exact Value.noConfusion h

/-- `lists(tuple(v⃗)) ⊆ S` when every `lists(v_i) ⊆ S`. -/
theorem Value.hiddenLists_tuple_subset {vs : List Value} {S : Finset Lifetime}
    (h : ∀ i (hi : i < vs.length), vs[i].hiddenLists ⊆ S) :
    (Value.tuple vs).hiddenLists ⊆ S := by
  refine Value.hiddenLists_subset_of (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he) ?_
  intro e c hc
  cases e with
  | field i =>
      simp only [Value.childAt] at hc
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
      exact h i hi
  | var | loan | cycle | deref | bot | ifThenElse => simp [Value.childAt] at hc

/-- `lists(v_i) ⊆ lists(tuple(v⃗))`. -/
theorem Value.hiddenLists_tuple_get {vs : List Value} (i : Nat) (hi : i < vs.length) :
    vs[i].hiddenLists ⊆ (Value.tuple vs).hiddenLists :=
  Value.hiddenLists_childAt (e := .field i) (by simp [Value.childAt, hi])

theorem Value.hiddenLists_tuple_mem {vs : List Value} {u : Value} (hu : u ∈ vs) :
    u.hiddenLists ⊆ (Value.tuple vs).hiddenLists := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  exact Value.hiddenLists_tuple_get i hi

/-- `lists(adt(…, v⃗, η⃗)) ⊆ S` when `η⃗ ⊆ S` and every `lists(v_k) ⊆ S`. -/
theorem Value.hiddenLists_adt_subset {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {S : Finset Lifetime}
    (hη : ∀ η ∈ ηs, η ∈ S) (h : ∀ k (hk : k < vs.length), vs[k].hiddenLists ⊆ S) :
    (Value.adt T n cons αs? τs vs ηs τ_h_0?).hiddenLists ⊆ S := by
  refine Value.hiddenLists_subset_of ?_ ?_
  · intro T' n' cons' αs'? τs' υs' ηs' τ'_h_0? he
    injection he with _ _ _ _ _ _ hηs
    subst hηs
    exact hη
  · intro e c hc
    cases e with
    | field k =>
        simp only [Value.childAt] at hc
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
        exact h k hk
    | var | loan | cycle | deref | bot | ifThenElse => simp [Value.childAt] at hc

/-- `lists(v_k) ⊆ lists(adt(…, v⃗, η⃗))`. -/
theorem Value.hiddenLists_adt_get {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value} (k : Nat) (hk : k < vs.length) :
    vs[k].hiddenLists ⊆ (Value.adt T n cons αs? τs vs ηs τ_h_0?).hiddenLists :=
  Value.hiddenLists_childAt (e := .field k) (by simp [Value.childAt, hk])

theorem Value.hiddenLists_adt_mem {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {u : Value} (hu : u ∈ vs) :
    u.hiddenLists ⊆ (Value.adt T n cons αs? τs vs ηs τ_h_0?).hiddenLists := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  exact Value.hiddenLists_adt_get k hk

/-! ### Hidden lists unconstrained in a context -/

/-- The lifetimes of the hidden lists of `v` are unconstrained in `Γ` (live, and the
    shorter end of no constraint), as `hidden_wf` gives for the values of an
    environment. Proof-only. -/
def Value.ListsUnconstrained (Γ : BC.LftCtx) (v : Value) : Prop :=
  ∀ x ∈ v.hiddenLists, Γ.Unconstrained x

theorem Value.ListsUnconstrained.read {Γ : BC.LftCtx} {v w : Value} {P : PathElems}
    (h : v.ListsUnconstrained Γ) (hr : Read v P w) : w.ListsUnconstrained Γ :=
  fun x hx => h x (hr.hiddenLists_subset hx)

theorem Value.ListsUnconstrained.of_subset {Γ : BC.LftCtx} {v w : Value}
    (h : v.ListsUnconstrained Γ) (hs : w.hiddenLists ⊆ v.hiddenLists) :
    w.ListsUnconstrained Γ :=
  fun x hx => h x (hs hx)

theorem Value.NotInHiddenLists.ne {β : Option Lifetime} {v : Value} {x : Lifetime}
    (hnl : Value.NotInHiddenLists β v) (hx : x ∈ v.hiddenLists) : β ≠ some x := by
  rintro rfl
  exact hnl x rfl hx

theorem Value.ListsUnconstrained.kill {Γ : BC.LftCtx} {v : Value} {β : Option Lifetime}
    (h : v.ListsUnconstrained Γ) (hnl : Value.NotInHiddenLists β v) :
    v.ListsUnconstrained (Γ.kill β) :=
  fun x hx => (h x hx).kill (hnl.ne hx)

/-- The context `Γ ∪ {β^? ≤ η | η ∈ S}` of Forgettable-MutableBorrow /
    -ReservedLoan keeps the lists of a value unconstrained, when `S` is empty or the lists
    do not contain `β^?`. -/
theorem Value.ListsUnconstrained.extendLeSet {Γ : BC.LftCtx} {v : Value}
    {β : Option Lifetime} {S : Finset Lifetime} (h : v.ListsUnconstrained Γ)
    (hnl : S ≠ ∅ → Value.NotInHiddenLists β v) :
    v.ListsUnconstrained (Γ.extend [] (LftOptConstraint.leSet β S)) := by
  intro x hx
  refine (h x hx).extendNil (fun c hc => ?_)
  simp only [LftOptConstraint.leSet, List.mem_map] at hc
  obtain ⟨η, hη, rfl⟩ := hc
  exact (hnl (Finset.ne_empty_of_mem (Finset.mem_toList.mp hη))).ne hx

/-- Along a weakening `Γ ≤ Γ'`, a list lifetime unconstrained in `Γ'` and distinct from
    `β^?` is live in `kill(Γ, β^?)`. -/
theorem Value.ListsUnconstrained.mem_kill_lifetimes {Γ Γ' : BC.LftCtx} {v : Value}
    {β : Option Lifetime} (hle : BC.Ctx.Le Γ Γ') (h : v.ListsUnconstrained Γ')
    (hnl : Value.NotInHiddenLists β v) {x : Lifetime} (hx : x ∈ v.hiddenLists) :
    x ∈ (Γ.kill β).lifetimes := by
  have hlive : x ∈ Γ.live := by
    by_contra hn
    exact BC.LftDead.some_iff.mp (hle.2 x hn) (h x hx).1
  refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
  rcases β with _ | a
  · exact hlive
  · simp only [BC.LftCtx.kill, BC.LftCtx.killSet, Finset.mem_filter, Finset.mem_singleton,
      exists_eq_left]
    exact ⟨hlive, fun hxa => hnl.ne hx ((h x hx).le_eq (hle.lftLe hxa))⟩

end BorrowCheck.LLBCA

end
