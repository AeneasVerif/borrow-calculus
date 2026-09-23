/-
  BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward — transporting an
  LLBCα value backwards along a BC subtyping derivation.

  Given `v` with `v.toBC = τ` and a BC subtyping `τ ⊑ τ'`, this produces an LLBCα
  value `v'` with `v ⊑ v'` (LLBCα subtyping) and `v'.toBC = τ'`.

  The transport recurses on the enriched *trans-free* relation `BC.SubtypeTF`,
  obtained from the incoming `BC.Subtype` by the proved `Subtype.toTransFree`
  in `BC/Proofs/TransFree.lean`. Its folded structural case retypes unchanged
  fields at the unique constructor, preserving hard counts without recursion
  on expanded field types.
  Because `SubtypeTF` has no `Subtype-Trans` constructor, the
  wrapper-materialising step that once forced a derivation-size measure is gone,
  and the recursion measure reverts to the pre-`b9fde8b` **target-type** measure
  `v.transportWork + bcValueWork τ'` (sequence form
  `v.transportWork + bcListWork τs + τs.length`). Every recursive call descends
  to a strict subterm of the target (a field `ῡ_k` at `Subtype-Adt-Struct`, the
  loan/borrow inner type, …) or, at a virtual mutable loan, exposes it along its
  own stored chain, whose cost `Value.transportWork` already charges — so the
  measure strictly decreases in every case. No derivation-size budget
  (`Value.SizedLe`) is needed.

  Two rules leave the target untouched and are paid for by the **source**
  component `v.transportWork` instead: `Subtype-*Loan-Dead-Left`, and
  `Subtype-SharedLoan-Subsumed`, which peels a shared loan off the source. The
  same source component pays for `toBC`'s hidden-SL case, where the LLBCα value
  carries a hidden shared loan that BC does not see at all and the recursion
  peels it against an unchanged BC step (`hiddenShrLoan` below):
  `Value.transportWork` charges a shared loan `1 + sizeOf α` on top of its
  payload, so both moves drop the measure by at least one.

  The result context `Γ'` is fixed up front so `AllValidLifetimes Γ'` is
  available in every case; the intended instance is `Γ = Γ₀.killSet Alpha`,
  `Γ' = Γ₀`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.StrongToWeak

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem subtypeSequence.append_one {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {τ_f τ' : BC.Value}
    {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hsub : BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) τ') :
    subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) := by
  induction τs generalizing τ_f with
  | nil =>
      simpa [subtypeSequence, latestFuture] using hsub
  | cons τ τs ih =>
      exact ⟨hseq.1, ih hseq.2 hsub⟩

@[simp] theorem latestFuture_append_one (τ_f τ' : BC.Value)
    (τs : List BC.Value) :
    latestFuture τ_f (τs ++ [τ']) = τ' := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih => exact ih τ

private theorem exists_freshLoanOutside (Λ : Finset LoanId) :
    ∃ ℓ, ℓ ∉ Λ := by
  let n := (Λ.toList.map LLBC.LoanId.id).foldr Nat.max 0 + 1
  refine ⟨⟨n⟩, ?_⟩
  intro hmem
  have hid : n ∈ Λ.toList.map LLBC.LoanId.id :=
    List.mem_map.mpr ⟨⟨n⟩, by simpa using hmem, rfl⟩
  have hle : ∀ (xs : List Nat) (k : Nat),
      k ∈ xs → k ≤ xs.foldr Nat.max 0 := by
    intro xs
    induction xs with
    | nil =>
        intro k hk
        simp at hk
    | cons x xs ih =>
        intro k hk
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih k hk) (Nat.le_max_right _ _)
  exact (Nat.not_succ_le_self _) (hle _ n hid)

noncomputable def bcValueWork (τ : BC.Value) : Nat :=
  4 * (sizeOf τ + 1)

noncomputable def bcListWork : List BC.Value → Nat
  | [] => 0
  | τ :: τs => bcValueWork τ + bcListWork τs

@[simp] theorem bcListWork_append_one
    (τs : List BC.Value) (τ : BC.Value) :
    bcListWork (τs ++ [τ]) = bcListWork τs + bcValueWork τ := by
  induction τs with
  | nil => simp [bcListWork]
  | cons τ' τs ih =>
      simp only [List.cons_append, bcListWork, ih, Nat.add_assoc]

mutual
noncomputable def Value.transportWork : Value → Nat
  | .lit lv => 1 + sizeOf lv
  | .var name v => 1 + sizeOf name + v.transportWork
  | .tuple vs => 2 + Values.transportWork vs + vs.length
  /- A concrete mutable loan carries no sub-value, so its stored future chain is
     never traversed recursively and needs no per-element charge. Charging only
     `bcListWork` makes appending a target type `τ'` to the chain cost exactly
     `bcValueWork τ'`, which is what the hidden-loan step of the transport
     spends. -/
  | .mutLoan _ _ α₀ α τ_f τs =>
      1 + sizeOf α₀ + sizeOf α +
        bcValueWork τ_f + bcListWork τs
  | .mutBorrow _ α₀ α τ_p v =>
      1 + sizeOf α₀ + sizeOf α + sizeOf τ_p + v.transportWork
  | .deadMutBorrow α τ_p τ_c none =>
      1 + sizeOf α + sizeOf τ_p + sizeOf τ_c
  | .deadMutBorrow α τ_p τ_c (some v) =>
      1 + sizeOf α + sizeOf τ_p + sizeOf τ_c + v.transportWork
  /- A cyclic mutable loan mirrors a concrete one: it stores no sub-value, so
     only its chain is charged, and it carries no initial lifetime. -/
  | .cyclicMutLoan _ _ α τ_f τs =>
      1 + sizeOf α + bcValueWork τ_f + bcListWork τs
  /- A cyclic mutable borrow mirrors a *dead* mutable borrow: BC sees only its
     two stored types, and the retained value is charged so that wrapping the
     whole value in a `deadMutBorrow` stays within budget. -/
  | .cyclicMutBorrow _ β τ_p τ_c v =>
      1 + sizeOf β + sizeOf τ_p + sizeOf τ_c + v.transportWork
  | .virtualMutLoan α₀ α v τ_f τs =>
      1 + sizeOf α₀ + sizeOf α + v.transportWork +
        bcValueWork τ_f + bcListWork τs + τs.length
  | .fakeMutLoan α v => 1 + sizeOf α + v.transportWork
  | .shrLoan _ _ α v => 1 + sizeOf α + v.transportWork
  | .shrBorrow _ P α₀ τ₀ α τ =>
      1 + sizeOf P + sizeOf α₀ + sizeOf τ₀ + sizeOf α + sizeOf τ
  | .deadShrBorrow α τ none => 1 + sizeOf α + sizeOf τ
  | .deadShrBorrow α τ (some v) =>
      1 + sizeOf α + sizeOf τ + v.transportWork
  | .box v => 1 + v.transportWork
  | .adt T n? _ αs τs vs =>
      3 + sizeOf T + sizeOf n? + sizeOf αs + bcListWork τs +
        Values.transportWork vs + vs.length
  | .bot none τ => 1 + sizeOf τ
  | .bot (some v) τ => 1 + v.transportWork + sizeOf τ

noncomputable def Values.transportWork : List Value → Nat
  | [] => 0
  | v :: vs => v.transportWork + Values.transportWork vs
end

mutual
def Value.NoHardPending
    (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .var _ v => v.NoHardPending Alpha
  | .tuple vs => Values.NoHardPending Alpha vs
  | .mutLoan _ _ α₀ α _ _ =>
      α₀ ∉ Alpha ∧ α ∉ Alpha
  | .mutBorrow _ α₀ _ _ v =>
      α₀ ∉ Alpha ∧ v.NoHardPending Alpha
  | .deadMutBorrow _ _ _ none => True
  | .deadMutBorrow _ _ _ (some v) => v.NoHardPending Alpha
  | .cyclicMutLoan _ _ α _ _ => α ∉ Alpha.image some
  | .cyclicMutBorrow _ _ _ _ v => v.NoHardPending Alpha
  | .virtualMutLoan α₀ α v _ _ =>
      α₀ ∉ Alpha ∧ α ∉ Alpha ∧ v.NoHardPending Alpha
  | .fakeMutLoan _ v => v.NoHardPending Alpha
  | .shrLoan _ _ _ v => v.NoHardPending Alpha
  | .shrBorrow _ _ α₀ _ _ _ => α₀ ∉ Alpha
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some v) => v.NoHardPending Alpha
  | .box v => v.NoHardPending Alpha
  -- The lifetime parameters of an ADT designate no loan nor borrow, so only the
  -- fields can carry a pending obligation.
  | .adt _ _ _ _ _ vs => Values.NoHardPending Alpha vs
  | .bot none _ => True
  | .bot (some v) _ => v.NoHardPending Alpha

def Values.NoHardPending
    (Alpha : Finset Lifetime) : List Value → Prop
  | [] => True
  | v :: vs =>
      v.NoHardPending Alpha ∧ Values.NoHardPending Alpha vs
end

mutual
/-- The number of *hard* pending obligations a value carries for `Alpha`:
    exactly the occurrences `Value.NoHardPending` forbids. It is defined here,
    next to `Value.NoHardPending`, because the backward transport's
    hard-obligation bound is stated with it. -/
noncomputable def Value.hardCount
    (Alpha : Finset Lifetime) : Value → Nat
  | .lit _ => 0
  | .var _ v => v.hardCount Alpha
  | .tuple vs => Values.hardCount Alpha vs
  | .mutLoan _ _ α₀ α _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) +
      (if α ∈ Alpha then 1 else 0)
  | .mutBorrow _ α₀ _ _ v =>
      (if α₀ ∈ Alpha then 1 else 0) +
      v.hardCount Alpha
  | .deadMutBorrow _ _ _ none => 0
  | .deadMutBorrow _ _ _ (some v) => v.hardCount Alpha
  | .cyclicMutLoan _ _ α _ _ =>
      if α ∈ Alpha.image some then 1 else 0
  | .cyclicMutBorrow _ _ _ _ v => v.hardCount Alpha
  | .virtualMutLoan α₀ α v _ _ =>
      (if α₀ ∈ Alpha then 1 else 0) +
      (if α ∈ Alpha then 1 else 0) +
      v.hardCount Alpha
  | .fakeMutLoan _ v => v.hardCount Alpha
  | .shrLoan _ _ _ v => v.hardCount Alpha
  | .shrBorrow _ _ α₀ _ _ _ =>
      if α₀ ∈ Alpha then 1 else 0
  | .deadShrBorrow _ _ none => 0
  | .deadShrBorrow _ _ (some v) => v.hardCount Alpha
  | .box v => v.hardCount Alpha
  | .adt _ _ _ _ _ vs => Values.hardCount Alpha vs
  | .bot none _ => 0
  | .bot (some v) _ => v.hardCount Alpha

noncomputable def Values.hardCount
    (Alpha : Finset Lifetime) : List Value → Nat
  | [] => 0
  | v :: vs => v.hardCount Alpha + Values.hardCount Alpha vs
end

private theorem Values.hardCount_eq_zero_iff
    {Alpha : Finset Lifetime} {vs : List Value} :
    Values.hardCount Alpha vs = 0 ↔
      ∀ i (hi : i < vs.length), vs[i].hardCount Alpha = 0 := by
  induction vs with
  | nil =>
      simp [Values.hardCount]
  | cons head tail ih =>
      simp only [Values.hardCount, Nat.add_eq_zero_iff]
      constructor
      · rintro ⟨hhead, htail⟩ i hi
        cases i with
        | zero => exact hhead
        | succ i =>
            rw [List.getElem_cons_succ]
            exact ih.mp htail i (by simpa using hi)
      · intro hall
        constructor
        · exact hall 0 (by simp)
        · apply ih.mpr
          intro i hi
          have hsucc := hall (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc

private theorem Values.noHardPending_iff
    {Alpha : Finset Lifetime} {vs : List Value} :
    Values.NoHardPending Alpha vs ↔
      ∀ i (hi : i < vs.length), vs[i].NoHardPending Alpha := by
  induction vs with
  | nil =>
      simp [Values.NoHardPending]
  | cons head tail ih =>
      constructor
      · intro h i hi
        cases i with
        | zero => exact h.1
        | succ i =>
            rw [List.getElem_cons_succ]
            exact ih.mp h.2 i (by simpa using hi)
      · intro hall
        constructor
        · exact hall 0 (by simp)
        · apply ih.mpr
          intro i hi
          have hsucc := hall (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc

@[simp] theorem Value.hardCount_eq_zero
    {Alpha : Finset Lifetime} :
    ∀ {v : Value},
      v.hardCount Alpha = 0 ↔ v.NoHardPending Alpha := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        simp [Value.hardCount, Value.NoHardPending]
    | var name inner =>
        simpa [Value.hardCount, Value.NoHardPending] using
          ih (sizeOf inner) (by
            simp at hsize ⊢
            omega) rfl
    | tuple vs =>
        change Values.hardCount Alpha vs = 0 ↔
          Values.NoHardPending Alpha vs
        rw [Values.hardCount_eq_zero_iff,
          Values.noHardPending_iff]
        constructor
        · intro hzero i hi
          exact (ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) rfl).mp (hzero i hi)
        · intro hnone i hi
          exact (ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) rfl).mpr (hnone i hi)
    | mutLoan vis ℓ α₀ α τ_f τs =>
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
        · by_cases hα : α ∈ Alpha
          · simp [Value.hardCount, Value.NoHardPending,
              hα₀, hα]
          · simp [Value.hardCount, Value.NoHardPending,
              hα₀, hα]
    | mutBorrow ℓ α₀ α τ_p w =>
        have hi := ih (sizeOf w) (by
          simp at hsize ⊢
          omega) rfl
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
        · simp [Value.hardCount, Value.NoHardPending,
            hα₀, hi]
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            simp [Value.hardCount, Value.NoHardPending]
        | some w =>
            simpa [Value.hardCount, Value.NoHardPending] using
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) rfl
    | cyclicMutLoan vis ℓ α τ_f τs =>
        by_cases hα : α ∈ Alpha.image some
        · simp [Value.hardCount, Value.NoHardPending, hα]
        · simp [Value.hardCount, Value.NoHardPending, hα]
    | cyclicMutBorrow ℓ β τ_p τ_c w =>
        simpa [Value.hardCount, Value.NoHardPending] using
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) rfl
    | virtualMutLoan α₀ α w τ_f τs =>
        have hi := ih (sizeOf w) (by
          simp at hsize ⊢
          omega) rfl
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
        · by_cases hα : α ∈ Alpha
          · simp [Value.hardCount, Value.NoHardPending,
              hα₀, hα]
          · simp [Value.hardCount, Value.NoHardPending,
              hα₀, hα, hi]
    | fakeMutLoan α w
    | shrLoan _ _ α w
    | box w =>
        simpa [Value.hardCount, Value.NoHardPending] using
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) rfl
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        by_cases hα₀ : α₀ ∈ Alpha
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
        · simp [Value.hardCount, Value.NoHardPending, hα₀]
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            simp [Value.hardCount, Value.NoHardPending]
        | some w =>
            simpa [Value.hardCount, Value.NoHardPending] using
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) rfl
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.hardCount, Value.NoHardPending]
        | some w =>
            simpa [Value.hardCount, Value.NoHardPending] using
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) rfl
    | adt T n? cons αs τs vs =>
        change Values.hardCount Alpha vs = 0 ↔
          Values.NoHardPending Alpha vs
        rw [Values.hardCount_eq_zero_iff,
          Values.noHardPending_iff]
        constructor
        · intro hzero i hi
          exact (ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) rfl).mp (hzero i hi)
        · intro hnone i hi
          exact (ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) rfl).mpr (hnone i hi)


@[simp] theorem Values.transportWork_append_one
    (vs : List Value) (v : Value) :
    Values.transportWork (vs ++ [v]) =
      Values.transportWork vs + v.transportWork := by
  induction vs with
  | nil => simp [Values.transportWork]
  | cons head tail ih =>
      simp only [List.cons_append, Values.transportWork, ih, Nat.add_assoc]

private theorem Values.transportWork_get_le (vs : List Value) (i : Nat)
    (hi : i < vs.length) :
    vs[i].transportWork ≤ Values.transportWork vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, Values.transportWork]
          omega
      | succ i =>
          simp only [List.getElem_cons_succ, Values.transportWork]
          have hi' : i < vs.length := by simpa using hi
          exact Nat.le_trans (ih i hi') (Nat.le_add_left _ _)

private theorem bcListWork_le_tuple (τs : List BC.Value) :
    bcListWork τs ≤ bcValueWork (.tuple τs) := by
  induction τs with
  | nil =>
      simp [bcListWork, bcValueWork]
  | cons τ τs ih =>
      simp only [bcListWork, bcValueWork,
        BC.Value.tuple.sizeOf_spec, List.cons.sizeOf_spec] at ih ⊢
      omega

/-- A sharper bound than `bcListWork_le_tuple`, without the tuple wrapper's
    constant: it is needed for the ADT cases, whose `transportWork` already
    charges the type-argument lists. -/
private theorem bcListWork_le_sizeOf (τs : List BC.Value) :
    bcListWork τs ≤ 4 * sizeOf τs := by
  induction τs with
  | nil => simp [bcListWork]
  | cons τ τs ih =>
      simp only [bcListWork, bcValueWork, List.cons.sizeOf_spec] at ih ⊢
      omega

theorem Values.NoHardPending.get {Alpha : Finset Lifetime}
    {vs : List Value} (h : Values.NoHardPending Alpha vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].NoHardPending Alpha := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Values.WellFormed.append_one {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value} {v : Value}
    (hvs : Values.WellFormed D Δ Γ Α vs allowDead)
    (hv : v.WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α (vs ++ [v]) allowDead := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons head tail ih => exact ⟨hvs.1, ih hvs.2⟩

private theorem Values.AllValidLifetimes.append_one {Γ : LftCtx}
    {vs : List Value} {v : Value}
    (hvs : Values.AllValidLifetimes Γ vs)
    (hv : v.AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ (vs ++ [v]) := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons head tail ih => exact ⟨hvs.1, ih hvs.2⟩

private theorem Values.NoHardPending.append_one {Alpha : Finset Lifetime}
    {vs : List Value} {v : Value}
    (hvs : Values.NoHardPending Alpha vs)
    (hv : v.NoHardPending Alpha) :
    Values.NoHardPending Alpha (vs ++ [v]) := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons head tail ih => exact ⟨hvs.1, ih hvs.2⟩

@[simp] theorem Values.hardCount_append_one {Alpha : Finset Lifetime}
    (vs : List Value) (v : Value) :
    Values.hardCount Alpha (vs ++ [v]) =
      Values.hardCount Alpha vs + v.hardCount Alpha := by
  induction vs with
  | nil => simp [Values.hardCount]
  | cons head tail ih =>
      simp only [List.cons_append, Values.hardCount, ih, Nat.add_assoc]

theorem BC.Values.AllValidLifetimes.get {Γ : LftCtx} {τs : List BC.Value}
    (h : BC.Values.AllValidLifetimes Γ τs) (i : Nat) (hi : i < τs.length) :
    BC.Value.AllValidLifetimes Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem tupleLoanSet_mono {vs ws : List Value}
    (hmem : ∀ v, v ∈ vs → v ∈ ws) :
    (Value.tuple vs).loanSet ⊆ (Value.tuple ws).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet_tuple, List.mem_toFinset] at hℓ ⊢
  induction vs with
  | nil => simp [Values.loans] at hℓ
  | cons v vs ih =>
      simp only [Values.loans, List.mem_append] at hℓ
      cases hℓ with
      | inl hv =>
          exact Values.loans_of_mem (hmem v (by simp)) hv
      | inr hvs =>
          exact ih (fun w hw => hmem w (by simp [hw])) hvs

private theorem loanSet_get_subset_tuple (vs : List Value)
    (i : Nat) (hi : i < vs.length) :
    vs[i].loanSet ⊆ (Value.tuple vs).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet, List.mem_toFinset] at hℓ ⊢
  exact Values.loans_of_getElem?_eq_some
    (List.getElem?_eq_getElem hi) hℓ

/-- LLBCα subtyping is antitone in the set of loan identifiers reserved by
    the surrounding value. -/
private theorem Subtype.antiLoanSet {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ Λ' : Finset LoanId}
    {v v' : Value}
    (hΛ : Λ ⊆ Λ')
    (hsub : Subtype D Δ Γ Α Λ' v v') :
    Subtype D Δ Γ Α Λ v v' :=
  hsub.narrowLoans hΛ

/-- The single move a concrete mutable loan whose current lifetime is dead can
    always make: append the BC target type to its stored future chain and hide
    it. `Subtype-MutableLoan` permits the visibility flip to `false` precisely
    because `Γ ⊢ dead(α)`, and `toBC`'s hidden-ML case then converts the result to
    the bare appended view, so the resulting BC image is exactly `τ'`.

    This is what lets the backward transport dispense with a `MutLoansLive`
    precondition: instead of ruling out a BC step that drops a loan wrapper, the
    transport answers it by hiding the loan. -/
private theorem hideMutLoanStep {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {allowDead : Bool}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ τ_f τ' : BC.Value} {τs : List BC.Value}
    (hτ : τ = latestFuture τ_f τs)
    (hdead : BC.LftDead Γ (some α))
    (hwf : (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hvalid : (Value.mutLoan vis ℓ α₀ α τ_f τs).AllValidLifetimes Γ')
    (hwfτ' : BC.Value.WellFormed D Δ.toBC τ')
    (hallτ' : BC.Value.AllValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    Subtype D Δ Γ Α Λ (.mutLoan vis ℓ α₀ α τ_f τs)
        (.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])) ∧
      ((Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).toBC = τ') ∧
      (Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).WellFormed D Δ Γ Α allowDead ∧
      (Value.mutLoan false ℓ α₀ α τ_f (τs ++ [τ'])).AllValidLifetimes Γ' := by
  subst hτ
  have hseq : subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) :=
    subtypeSequence.append_one hwf.2.2.1 hsub
  have hwfAll : ∀ σ ∈ τs ++ [τ'], BC.Value.WellFormed D Δ.toBC σ := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hwf.2.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hwfτ'
  have hallAll : ∀ σ ∈ τs ++ [τ'], σ.AllValidLifetimes Γ' := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hvalid.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hallτ'
  exact ⟨.mutLoan rfl rfl (BC.LftLe.refl rfl) ⟨[τ'], rfl⟩ hseq
      (fun _ => hdead),
    (by simp only [Value.toBC, latestFuture_append_one]),
    ⟨hwf.1, fun _ => hdead, hseq, hwf.2.2.2.1, hwfAll⟩,
    ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hallAll⟩⟩

/-- The cyclic counterpart of `hideMutLoanStep`. A cyclic mutable loan stores
    no value either, so the same move applies: append the BC target type to the
    stored chain and hide the loan. Its current lifetime is optional, so the
    deadness hypothesis is stated at `BC.LftDead Γ α` directly. -/
private theorem hideCyclicMutLoanStep {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {allowDead : Bool}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ τ_f τ' : BC.Value} {τs : List BC.Value}
    (hτ : τ = latestFuture τ_f τs)
    (hdead : BC.LftDead Γ α)
    (hwf : (Value.cyclicMutLoan vis ℓ α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hvalid : (Value.cyclicMutLoan vis ℓ α τ_f τs).AllValidLifetimes Γ')
    (hwfτ' : BC.Value.WellFormed D Δ.toBC τ')
    (hallτ' : BC.Value.AllValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    Subtype D Δ Γ Α Λ (.cyclicMutLoan vis ℓ α τ_f τs)
        (.cyclicMutLoan false ℓ α τ_f (τs ++ [τ'])) ∧
      ((Value.cyclicMutLoan false ℓ α τ_f (τs ++ [τ'])).toBC = τ') ∧
      (Value.cyclicMutLoan false ℓ α τ_f (τs ++ [τ'])).WellFormed D Δ Γ Α allowDead ∧
      (Value.cyclicMutLoan false ℓ α τ_f (τs ++ [τ'])).AllValidLifetimes Γ' := by
  subst hτ
  have hseq : subtypeSequence D Δ Γ Α τ_f (τs ++ [τ']) :=
    subtypeSequence.append_one hwf.2.1 hsub
  have hwfAll : ∀ σ ∈ τs ++ [τ'], BC.Value.WellFormed D Δ.toBC σ := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hwf.2.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hwfτ'
  have hallAll : ∀ σ ∈ τs ++ [τ'], σ.AllValidLifetimes Γ' := by
    intro σ hσ
    rcases List.mem_append.mp hσ with hσ | hσ
    · exact hvalid.2.2 σ hσ
    · simp only [List.mem_singleton] at hσ
      subst σ
      exact hallτ'
  exact ⟨.cyclicMutLoan rfl rfl (BC.LftLe.refl rfl) ⟨[τ'], rfl⟩ hseq
      (fun _ => hdead),
    (by simp only [Value.toBC, latestFuture_append_one]),
    ⟨fun _ => hdead, hseq, hwf.2.2.1, hwfAll⟩,
    ⟨hvalid.1, hvalid.2.1, hallAll⟩⟩

set_option maxHeartbeats 1000000 in
/-- Transport BC subtyping back to LLBCα. A concrete mutable loan carries no
    sub-value that `Subtype-MutableLoan-Dead-Left` could expose, so whenever BC
    drops the loan wrapper the transport answers by *hiding* the loan instead:
    `Subtype-MutableLoan` may flip the visibility flag to `false` exactly when
    the target lifetime is dead, and `toBC`'s hidden-ML case then converts the
    loan to its bare latest future view. No liveness precondition on the loan
    lifetimes is therefore needed.

    This is a key lemma to prove the case `Subtype-VirtualMutableLoan-Right`
    of the theorem that states that there is a forward simulation when
    applying `Reorg-Subtype` (the proof of `transportSubtypeBackward` itself
    actually also has to do something similar in the case `Subtype-VirtualMutableLoan-Right`),
    and when proving the cases `ReorgEnd-VirtualMutLoan` and `ReorgEnd-MutableBorrow-Kill` of
    the forward simulation about `ReorgEnd`.

    For the `ReorgEnd` theorems in particular, the key difficulty is to prove that
    the shared views over the mutable loan are preserved: the idea is to prove that
    there exists a sequence of subtypes (by means of this theorem) that satisfies the
    stored future views, then use the fact that shared views are preserved by subtyping
    (see the shared view preservation theorem). Since no `MutLoansLive` precondition
    is required, the simulation about reorganization may end the inner mutable loans
    and the outer mutable borrows in any order.
-/
private theorem transportSubtypeBackwardCore {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimes Γ')
    (hto : (v.toBC = τ))
    (hallτ' : BC.Value.AllValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    (∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha)) ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Value},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ) →
      subtypeSequence D Δ Γ Α τ τs →
      ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
        (v'.toBC = (latestFuture τ τs)) ∧
        v'.WellFormed D Δ Γ Α true ∧
        v'.AllValidLifetimes Γ' ∧
        (∀ (Alpha : Finset Lifetime),
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.hardCount Alpha ≤ v.hardCount Alpha)) := by
  /- The transport is stated in the permissive mode: `Subtype-SharedLoan-Dead-Left`
     answers a BC step that drops a shared loan of a dead lifetime, which moves the
     payload from `insert α Α` back to `Α` with only deadness to justify any hidden
     loan underneath. The intended instance is `Γ = Γ₀.killSet Alpha`, i.e. inside
     `Reorg-EndLifetimes`, which is exactly where `allowDead` is set. -/
  have hwf : v.WellFormed D Δ Γ Α true := hwf.to_allowDead
  have key : ∀ n,
      (∀ {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v : Value}
        {τ τ' : BC.Value},
        v.loanSet ⊆ Λ →
        (v.toBC = τ) → v.WellFormed D Δ Γ Α true →
        v.AllValidLifetimes Γ' →
        BC.Value.AllValidLifetimes Γ' τ' →
        BC.SubtypeTF D Δ.toBC Γ Α τ τ' →
        v.transportWork + bcValueWork τ' < n →
        ∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
          v'.WellFormed D Δ Γ Α true ∧
          v'.transportWork ≤ v.transportWork + bcValueWork τ' ∧
          v'.AllValidLifetimes Γ' ∧
          (∀ (Alpha : Finset Lifetime),
            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            v'.hardCount Alpha ≤ v.hardCount Alpha)) ∧
      (∀ {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId}
        {v : Value} {τ : BC.Value} {τs : List BC.Value},
        Λ₀ ⊆ Λ →
        v.loanSet ⊆ Λ →
        (v.toBC = τ) → v.WellFormed D Δ Γ Α true →
        v.AllValidLifetimes Γ' →
        (∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ) →
        subtypeSequence D Δ Γ Α τ τs →
        v.transportWork + bcListWork τs + τs.length < n →
        ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
          (v'.toBC = (latestFuture τ τs)) ∧
          v'.WellFormed D Δ Γ Α true ∧
          v'.transportWork ≤ v.transportWork + bcListWork τs ∧
          v'.AllValidLifetimes Γ' ∧
          (∀ (Alpha : Finset Lifetime),
            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            v'.hardCount Alpha ≤ v.hardCount Alpha)) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro Γ Γ' Α Λ v τ τ' hΛ hto hwf hvalid
            hallτ' hsub hsize
          omega
        · intro Γ Γ' Α Λ₀ Λ v τ τs hΛ₀ hΛ hto hwf
            hvalid hallτs hseq hsize
          omega
    | succ n ih =>
        constructor
        · intro Γ Γ' Α Λ v τ τ' hΛ hto hwf hvalid
            hallτ' hsub hsize
          /- The BC types at both ends of the subtyping derivation are well
             formed: `τ` because it is the conversion of the well-formed source
             value, `τ'` because subtyping preserves well-formedness. -/
          have hwfτ : BC.Value.WellFormed D Δ.toBC τ := hto ▸ hwf.toBC
          /- Kept across the case analysis on the trans-free derivation: the
             hidden-ML branches of `toBC` need the BC step as a whole, not the
             rule that produced it. -/
          have hsubBC : BC.Subtype D Δ.toBC Γ Α τ τ' := hsub.toSubtype
          have hwfτ' : BC.Value.WellFormed D Δ.toBC τ' :=
            (BC.Subtype.wellFormed_compat hD hsubBC).1.mp hwfτ
          /- The source type is live wherever the source value is valid. -/
          have hallτ : BC.Value.AllValidLifetimes Γ' τ := toBC_allLive (hwf.weak hD) hvalid hto
          /- `toBC`'s hidden-SL case produces no BC wrapper at all, so a hidden
             LLBCα shared loan is a possible source of *every* BC shape: it
             reappears as an extra alternative in every `ToBC` inversion below,
             exactly as the two hidden mutable-loan rules do. Peel it and
             recurse on the *same* BC step: the payload converts to the same
             `τ`, `Subtype-SharedLoan` re-hides the loan at its own lifetime, so
             the source's own well-formedness (`hwf.1`) discharges the rule's
             target-side condition verbatim, and `Value.transportWork` charges
             the wrapper `1 + sizeOf α`, so the measure strictly decreases even
             though the target is untouched. -/
          have hiddenShrLoan : ∀ {ℓ : LoanId} {α : Option Lifetime} {w : Value}
              {τ_inner : BC.Value},
              v = .shrLoan false ℓ α w → (w.toBC = τ_inner) → τ = τ_inner →
              ∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
                v'.WellFormed D Δ Γ Α true ∧
                v'.transportWork ≤ v.transportWork + bcValueWork τ' ∧
                v'.AllValidLifetimes Γ' ∧
                (∀ (Alpha : Finset Lifetime),
                  (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                  v'.hardCount Alpha ≤ v.hardCount Alpha) := by
            intro ℓ α w τ_inner hv htoInner hτ
            subst hτ
            subst hv
            have hΛInner : w.loanSet ⊆ insert ℓ Λ := by
              intro k hk
              exact Finset.mem_insert_of_mem (hΛ (by
                rw [Value.loanSet_shrLoan]
                exact Finset.mem_insert_of_mem hk))
            obtain ⟨w', hsubV, hto', hwf', hwork', hvalid', hclean'⟩ :=
              ih.1 (Λ := insert ℓ Λ) hΛInner htoInner hwf.2
                hvalid.2 hallτ' hsub (by
                  simp only [Value.transportWork] at hsize
                  omega)
            refine ⟨.shrLoan false ℓ α w',
              .shrLoan rfl rfl (BC.LftLe.refl rfl)
                (fun hvis => (hwf.1 hvis).imp And.right
                  (fun ⟨γ, hγ, hle, _⟩ => ⟨γ, hγ, hle⟩))
                (by simpa using hsubV),
              (by simpa only [Value.toBC] using hto'), ⟨hwf.1, hwf'⟩, ?_,
              ⟨hvalid.1, hvalid'⟩,
              fun Alpha hdead => by
                simpa only [Value.hardCount] using hclean' Alpha hdead⟩
            simp only [Value.transportWork]
            omega
          cases hsub with
          | refl heq =>
              subst heq
              exact ⟨v, .refl rfl, hto, hwf, by omega, hvalid,
                fun _ _ => Nat.le_refl _⟩
          | bot hsource htarget hforget hcompat =>
              subst hsource
              subst htarget
              have hforgetV : Forgettable D Δ Γ Α false v :=
                transportForgettableBackward hD hwf hto hforget
              exact ⟨.bot (some v) _, .bot rfl rfl (.refl rfl)
                hforgetV (by simpa only [CompatType, hto] using BC.Compat.symm hcompat),
                (by simp only [Value.toBC]), ⟨hforgetV,
                  (by simpa only [CompatType, hto] using BC.Compat.symm hcompat), hwf,
                  BC.Value.WellFormed.bot_iff.mp hwfτ'⟩,
                by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.bot.sizeOf_spec]
                  omega, hvalid,
                fun _ _ => Nat.le_refl _⟩
          | mutBorrowDeadRight htarget hdead hforget hpc hcompat =>
              subst htarget
              have hforgetV : Forgettable D Δ Γ Α false v :=
                transportForgettableBackward hD hwf hto hforget
              exact ⟨.deadMutBorrow _ _ _ (some v),
                .mutBorrowDeadRight rfl hdead hforgetV hpc
                  (by simpa only [CompatType, hto] using hcompat),
                (by simp only [Value.toBC]),
                ⟨hpc, hdead, (by simpa only [HasType, hto] using hsubBC),
                  hforgetV, hwf,
                  (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ').2.1,
                  (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ').2.2⟩,
                by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.mutBorrow.sizeOf_spec]
                  omega,
                ⟨hallτ'.1, hallτ'.2.1, hallτ'.2.2, hvalid⟩,
                fun _ _ => Nat.le_refl _⟩
          | shrBorrowDeadRight htarget hdead hforget hcompat =>
              subst htarget
              have hforgetV : Forgettable D Δ Γ Α false v :=
                transportForgettableBackward hD hwf hto hforget
              exact ⟨.deadShrBorrow _ _ (some v),
                .shrBorrowDeadRight rfl hdead hforgetV
                  (by simpa only [CompatType, hto] using hcompat),
                (by simp only [Value.toBC]),
                ⟨hdead, (by simpa only [CompatType, hto] using hcompat), hforgetV, hwf,
                  BC.Value.WellFormed.shrBorrow_iff.mp hwfτ'⟩,
                by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.shrBorrow.sizeOf_spec]
                  omega, ⟨hallτ'.1, hallτ'.2, hvalid⟩,
                fun _ _ => Nat.le_refl _⟩
          | mutLoanRight hsource htarget hinner hforget =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              cases α with
              | none =>
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 hΛ hto hwf hvalid hallτ'.2
                      hinner (by
                        simp only [bcValueWork,
                          BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                        omega)
                  exact ⟨.fakeMutLoan none v',
                    .fakeMutLoanRight rfl rfl hsubV,
                    (by simp only [Value.toBC, hto']), hwf',
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                      omega, ⟨trivial, hvalid'⟩,
                    fun Alpha hdead =>
                      hclean' Alpha hdead⟩
              | some α =>
                  by_cases hlv : BC.LftLive Γ α
                  · have hforgetV : Forgettable D Δ Γ Α true v :=
                      transportForgettableBackward hD hwf hto hforget
                    exact ⟨.virtualMutLoan α α v _ [],
                      .virtualMutLoanRight rfl rfl hlv
                        (.refl rfl)
                        hforgetV (hto.symm ▸ hinner.toSubtype) trivial,
                      (by simp only [Value.toBC, latestFuture]),
                      ⟨hwf, BC.LftLe.refl rfl,
                        (by simpa only [HasType, hto] using hinner.toSubtype), trivial,
                        hforgetV.change_alpha (fun _ _ => Or.inl rfl),
                        BC.Value.WellFormed.mutLoan_iff.mp hwfτ',
                        by simp⟩,
                      by
                        simp only [Value.transportWork, bcValueWork,
                          bcListWork, List.length_nil,
                          BC.Value.mutLoan.sizeOf_spec,
                          Option.some.sizeOf_spec]
                        omega,
                      ⟨hallτ'.1, hallτ'.1, hvalid, hallτ'.2, by simp⟩,
                      fun Alpha hdead => by
                        have hαnot : α ∉ Alpha := fun hα =>
                          (hdead α hα).not_live hlv
                        simp [Value.hardCount, hαnot]⟩
                  · have hdead : BC.LftDead Γ (some α) := .mem hlv
                    have hinner' :=
                      hinner.mono (BC.Ctx.Le.kill_dead_reverse hdead)
                    obtain ⟨v', hsubV, hto', hwf', hwork',
                        hvalid', hclean'⟩ :=
                      ih.1 hΛ hto hwf hvalid hallτ'.2
                        hinner' (by
                          simp only [bcValueWork,
                            BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                          omega)
                    exact ⟨.fakeMutLoan (some α) v',
                      .fakeMutLoanRight rfl rfl hsubV,
                      (by simp only [Value.toBC, hto']), hwf',
                      by
                        simp only [Value.transportWork, bcValueWork,
                          BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                        omega, ⟨hallτ'.1, hvalid'⟩,
                      fun Alpha hdead =>
                        hclean' Alpha hdead⟩
          | mutLoanSame hsource htarget hinner =>
              subst hsource
              subst htarget
              obtain ⟨v', hsubV, hto', hwf', hwork',
                  hvalid', hclean'⟩ :=
                ih.1 hΛ hto hwf hvalid hallτ'.2 hinner
                  (by
                    simp only [bcValueWork,
                      BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                    omega)
              exact ⟨.fakeMutLoan _ v',
                .fakeMutLoanRight rfl rfl hsubV,
                (by simp only [Value.toBC, hto']), hwf',
                by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                  omega, ⟨hallτ'.1, hvalid'⟩,
                fun Alpha hdead =>
                  hclean' Alpha hdead⟩
          | shrLoanRight hsource htarget hinner =>
              subst hsource
              subst htarget
              obtain ⟨ℓ, hfresh⟩ := exists_freshLoanOutside Λ
              obtain ⟨v', hsubV, hto', hwf', hwork',
                  hvalid', hclean'⟩ :=
                ih.1 (Finset.Subset.trans hΛ
                    (Finset.subset_insert ℓ Λ)) hto
                  (hwf.mono_alpha (Finset.subset_insert _ _)) hvalid hallτ'.2
                  hinner (by
                    simp only [bcValueWork,
                      BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                    omega)
              exact ⟨.shrLoan true ℓ _ v',
                .shrLoanRight rfl rfl hfresh
                  (fun hmem => hfresh (hΛ hmem)) (by simp) hsubV,
                (by simp only [Value.toBC, hto']), ⟨by simp, hwf'⟩,
                by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.shrLoan.sizeOf_spec] at hwork' ⊢
                  omega, ⟨hallτ'.1, hvalid'⟩,
                fun Alpha hdead =>
                  hclean' Alpha hdead⟩
          | mutBorrow hsource htarget hα hpromise hcurrent =>
              subst hsource
              subst htarget
              rename_i α β τ_p τ'_p τ_c τ'_c
              have hwfP : BC.Value.WellFormed D Δ.toBC τ_p :=
                (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.1
              have hwfC : BC.Value.WellFormed D Δ.toBC τ_c :=
                (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.2
              have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
                (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ').2.1
              have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
                (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ').2.2
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  /- A cyclic mutable borrow carries its own — necessarily dead
                     — lifetime, so BC's `Subtype-MutableBorrow` step is
                     mirrored **in place** by `Subtype-CyclicMutableBorrow`. No
                     `deadMutBorrow` wrapper is needed, hence no `Forgettable`
                     premise and no `τ_c ≤ τ_p` obligation. -/
                  injection htype with hαeq hpeq hceq
                  subst hαeq
                  subst hpeq
                  subst hceq
                  subst hv
                  have hdeadβ : BC.LftDead Γ β :=
                    BC.LftDead.leDead hwf.2.1 hα
                  have hsubP : BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p :=
                    hpromise.toSubtype
                  have hsubC : BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c :=
                    hcurrent.toSubtype
                  have hcompatP : BC.Compat D τ_p τ'_p :=
                    (hsubP.toCompat hD hwfP').symm
                  have hcompatC : BC.Compat D τ_c τ'_c :=
                    hsubC.toCompat hD hwfC
                  have hsubV := hwf.2.2.1
                  refine ⟨.cyclicMutBorrow _ β τ'_p τ'_c _,
                    .cyclicMutBorrow rfl rfl hα hsubP hsubC,
                    (by simp only [Value.toBC]),
                    ⟨BC.Compat.trans (BC.Compat.symm hcompatP)
                        (BC.Compat.trans hwf.1 hcompatC),
                      hdeadβ, BC.Subtype.trans hsubV hsubC,
                      hwf.2.2.2.1,
                      hwfP', hwfC'⟩,
                    ?_,
                    ⟨hallτ'.1, hallτ'.2.1, hallτ'.2.2, hvalid.2.2.2⟩,
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.mutBorrow.sizeOf_spec]
                  omega
              case mutBorrow =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_vars
                  intro htoInner
                  rename_i ℓ α₀ α τ_p v_c τ_c
                  have hΛInner : v_c.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_mutBorrow]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 (Λ := insert ℓ Λ)
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner hwf.2.2.1 hvalid.2.2.2 hallτ'.2.2
                      hcurrent (by
                        simp only [Value.transportWork, bcValueWork,
                          BC.Value.mutBorrow.sizeOf_spec] at hsize ⊢
                        omega)
                  have hcompat : BC.Compat D τ_c τ_p :=
                    htoInner ▸ hwf.2.1
                  have hcompat' : BC.Compat D τ'_c τ'_p :=
                    BC.Compat.trans
                      (BC.Compat.symm (hcurrent.toSubtype.toCompat hD hwfC))
                      (BC.Compat.trans hcompat
                        (BC.Compat.symm
                          (hpromise.toSubtype.toCompat hD hwfP')))
                  exact ⟨.mutBorrow ℓ α₀ β τ'_p v',
                    .mutBorrow rfl rfl hα hpromise.toSubtype hsubV,
                    (by simp only [Value.toBC, hto']),
                    ⟨BC.LftLe.trans hα hwf.1,
                      (by simpa only [CompatType, hto'] using hcompat'), hwf', hwfP'⟩,
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutBorrow.sizeOf_spec] at hwork' ⊢
                      omega,
                    ⟨hvalid.1, hallτ'.1, hallτ'.2.1, hvalid'⟩,
                    fun Alpha hdead => by
                      have h := hclean' Alpha hdead
                      simp only [Value.hardCount]
                      omega⟩
              case deadMutBorrow =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_vars
                  rename_i α τ_p τ_c v_inner
                  cases v_inner with
                  | none =>
                      exact ⟨.deadMutBorrow β τ'_p τ'_c none,
                        .deadMutBorrow rfl rfl hα hpromise.toSubtype
                          hcurrent.toSubtype,
                        (by simp only [Value.toBC]),
                        ⟨BC.Compat.trans
                            (hpromise.toSubtype.toCompat hD hwfP')
                            (BC.Compat.trans hwf.1
                              (hcurrent.toSubtype.toCompat hD hwfC)),
                          BC.LftDead.leDead hwf.2.1 hα,
                          hwfP', hwfC'⟩,
                        by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.mutBorrow.sizeOf_spec]
                          omega,
                        ⟨hallτ'.1, hallτ'.2.1, hallτ'.2.2⟩,
                        fun _ _ => Nat.zero_le _⟩
                  | some v_inner =>
                      have hbc : BC.Subtype D Δ.toBC Γ Α
                          (.mutBorrow α τ_p τ_c)
                          (.mutBorrow β τ'_p τ'_c) :=
                        .mutBorrow rfl rfl hα hpromise.toSubtype
                          hcurrent.toSubtype
                      have hsubV := hwf.2.2.1
                      have htypeTarget : HasType D Δ Γ Α v_inner
                          (.mutBorrow β τ'_p τ'_c) :=
                        BC.Subtype.trans hsubV hbc
                      exact ⟨.deadMutBorrow β τ'_p τ'_c (some v_inner),
                        .deadMutBorrow rfl rfl hα hpromise.toSubtype
                          hcurrent.toSubtype,
                        (by simp only [Value.toBC]),
                        ⟨BC.Compat.trans
                            (hpromise.toSubtype.toCompat hD hwfP')
                            (BC.Compat.trans hwf.1
                              (hcurrent.toSubtype.toCompat hD hwfC)),
                          BC.LftDead.leDead hwf.2.1 hα,
                          htypeTarget,
                          hwf.2.2.2.1, hwf.2.2.2.2.1,
                          hwfP', hwfC'⟩,
                        by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.mutBorrow.sizeOf_spec]
                          omega,
                        ⟨hallτ'.1, hallτ'.2.1, hallτ'.2.2, hvalid.2.2.2⟩,
                        fun _ _ => Nat.le_refl _⟩
              case var =>
                  intros
                  rename_i hv htype
                  simp at htype
              case lit =>
                  intros
                  rename_i hv htype
                  simp [BC.Literal.Val.toType] at htype
              case tuple =>
                  intros
                  rename_i hv htype _ _
                  simp at htype
              case mutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case virtualMutLoan =>
                  intros
                  rename_i hv htype
                  simp at htype
              case fakeMutLoan =>
                  intros
                  rename_i hv _ htype
                  simp at htype
              case shrLoanVisible =>
                  intros
                  rename_i hv _ htype
                  simp at htype
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case shrBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case deadShrBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case box =>
                  intros
                  rename_i hv _ htype
                  simp at htype
              case bot =>
                  intros
                  rename_i hv htype
                  simp at htype
              case adt =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cons =>
                  intros
                  rename_i hv _ _ htype
                  simp at htype
          | shrBorrow hsource htarget hα hshared =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              have hwfI : BC.Value.WellFormed D Δ.toBC τ_inner :=
                BC.Value.WellFormed.shrBorrow_iff.mp hwfτ
              have hwfI' : BC.Value.WellFormed D Δ.toBC τ'_inner :=
                BC.Value.WellFormed.shrBorrow_iff.mp hwfτ'
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case shrBorrow =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_vars
                  rename_i ℓ P α₀ τ₀ α τ_inner
                  exact ⟨.shrBorrow ℓ P α₀ τ₀ β τ'_inner,
                    .shrBorrow rfl rfl hα hshared,
                    (by simp only [Value.toBC]),
                    ⟨BC.LftLe.trans hα hwf.1,
                      BC.SharedSubtype.trans hD hwf.2.2.1 hwf.2.1 hshared,
                      hwf.2.2.1, hwfI'⟩,
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.shrBorrow.sizeOf_spec]
                      omega,
                    ⟨hvalid.1, hvalid.2.1, hallτ'.1, hallτ'.2⟩,
                    fun _ _ => Nat.le_refl _⟩
              case deadShrBorrow =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_vars
                  rename_i α τ_inner v_inner
                  cases v_inner with
                  | none =>
                      exact ⟨.deadShrBorrow β τ'_inner none,
                        .deadShrBorrow rfl rfl hα hshared,
                        (by simp only [Value.toBC]),
                        ⟨BC.LftDead.leDead hwf.1 hα, hwfI'⟩,
                        by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.shrBorrow.sizeOf_spec]
                          omega,
                        ⟨hallτ'.1, hallτ'.2⟩,
                        fun _ _ => Nat.zero_le _⟩
                  | some v_inner =>
                      have hcompatTarget : CompatType D v_inner
                          (.shrBorrow β τ'_inner) := by
                        exact BC.Compat.trans hwf.2.1
                          (BC.Compat.shrBorrow rfl rfl
                            (hshared.toCompat hD hwfI))
                      exact ⟨.deadShrBorrow β τ'_inner (some v_inner),
                        .deadShrBorrow rfl rfl hα hshared,
                        (by simp only [Value.toBC]),
                        ⟨BC.LftDead.leDead hwf.1 hα,
                          hcompatTarget,
                          hwf.2.2.1, hwf.2.2.2.1, hwfI'⟩,
                        by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.shrBorrow.sizeOf_spec]
                          omega,
                        ⟨hallτ'.1, hallτ'.2, hvalid.2.2⟩,
                        fun _ _ => Nat.le_refl _⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | mutLoan hsource htarget hα hinner =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  /- A cyclic mutable loan's current lifetime is already
                     optional, so — unlike a concrete one — it can be retargeted
                     in place at `∅`. The split is therefore on liveness of the
                     target, not on its shape: at a *live* target the loan stays
                     visible; at a dead one it is hidden and rewrapped as a fake
                     mutable loan, exactly as in the concrete case. -/
                  injection htype
                  subst_vars
                  rename_i ℓ current τ_f τs
                  by_cases hβlive : BC.LftLiveOpt Γ β
                  · have hseq :=
                      subtypeSequence.append_one hwf.2.1 hinner.toSubtype
                    exact ⟨.cyclicMutLoan true ℓ β τ_f (τs ++ [τ'_inner]),
                      .cyclicMutLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq (by simp),
                      (by simp only [Value.toBC, latestFuture_append_one]),
                      ⟨by simp, hseq, hwf.2.2.1, by
                          intro t ht
                          rcases List.mem_append.mp ht with ht | ht
                          · exact hwf.2.2.2 t ht
                          · simp only [List.mem_singleton] at ht
                            subst t
                            exact BC.Value.WellFormed.mutLoan_iff.mp hwfτ'⟩,
                      by
                        simp only [Value.transportWork, bcValueWork,
                          bcListWork_append_one,
                          BC.Value.mutLoan.sizeOf_spec]
                        omega,
                      ⟨hallτ'.1, hvalid.2.1, by
                        intro t ht
                        rcases List.mem_append.mp ht with ht | ht
                        · exact hvalid.2.2 t ht
                        · simp only [List.mem_singleton] at ht
                          subst t
                          exact hallτ'.2⟩,
                      fun Alpha hdead => by
                        have hβnot : β ∉ Alpha.image some := by
                          cases β with
                          | none => simp
                          | some β =>
                              simpa only [Finset.mem_image, Option.some.injEq,
                                exists_eq_right] using
                                (fun hβ => LftCtxWellFormed.not_live_of_dead
                                  (hdead β hβ) hβlive)
                        simp [Value.hardCount, hβnot]⟩
                  · /- The target lifetime is dead, hence so is the loan's own:
                       hide the loan and rewrap it as a fake mutable loan at
                       `β`, which reproduces the BC image `⌊β mut τ'⌋`. -/
                    have hdeadβ : BC.LftDead Γ β := by
                      cases β with
                      | none => exact BC.LftDead.empty
                      | some β => exact .mem hβlive
                    have hdeadCurrent : BC.LftDead Γ current :=
                      BC.LftDead.leDead hdeadβ hα
                    obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                      hideCyclicMutLoanStep (Λ := Λ) rfl hdeadCurrent hwf hvalid
                        (BC.Value.WellFormed.mutLoan_iff.mp hwfτ')
                        hallτ'.2 hinner.toSubtype
                    refine ⟨.fakeMutLoan β
                        (.cyclicMutLoan false ℓ current τ_f (τs ++ [τ'_inner])),
                      .fakeMutLoanRight rfl rfl hsubV,
                      (by simp only [Value.toBC, hto']), hwf', ?_,
                      ⟨hallτ'.1, hvalid'⟩, fun _ _ => Nat.le_refl _⟩
                    simp only [Value.transportWork, bcValueWork,
                      bcListWork_append_one,
                      BC.Value.mutLoan.sizeOf_spec]
                    omega
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case mutLoanVisible =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_vars
                  rename_i ℓ α₀ current τ_f τs
                  cases β with
                  | none =>
                      /- BC retargets the loan at the empty lifetime, so `Lft-Le-Dead`
                         makes `current` dead. `Subtype-MutableLoan` may therefore hide
                         the loan, and `Subtype-FakeMutableLoan-Right` rebuilds the BC
                         image `⌊∅ mut τ'⌋` around the hidden loan's bare view. -/
                      have hdeadCurrent : BC.LftDead Γ (some current) :=
                        BC.LftDead.leDead BC.LftDead.empty hα
                      obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                        hideMutLoanStep (Λ := Λ) rfl hdeadCurrent hwf hvalid
                          (BC.Value.WellFormed.mutLoan_iff.mp hwfτ')
                          hallτ'.2 hinner.toSubtype
                      refine ⟨.fakeMutLoan none
                          (.mutLoan false ℓ α₀ current τ_f (τs ++ [τ'_inner])),
                        .fakeMutLoanRight rfl rfl hsubV,
                        (by simp only [Value.toBC, hto']), hwf', ?_,
                        ⟨trivial, hvalid'⟩, fun _ _ => Nat.le_refl _⟩
                      simp only [Value.transportWork, bcValueWork,
                        bcListWork_append_one,
                        BC.Value.mutLoan.sizeOf_spec]
                      omega
                  | some β =>
                      by_cases hβlive : BC.LftLive Γ β
                      · have hseq :=
                          subtypeSequence.append_one hwf.2.2.1 hinner.toSubtype
                        exact ⟨.mutLoan true ℓ α₀ β τ_f (τs ++ [τ'_inner]),
                          .mutLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq (by simp),
                          (by simp only [Value.toBC, latestFuture_append_one]),
                          ⟨BC.LftLe.trans hwf.1 hα, by simp, hseq,
                            hwf.2.2.2.1, by
                              intro t ht
                              rcases List.mem_append.mp ht with ht | ht
                              · exact hwf.2.2.2.2 t ht
                              · simp only [List.mem_singleton] at ht
                                subst t
                                exact BC.Value.WellFormed.mutLoan_iff.mp hwfτ'⟩,
                          by
                            simp only [Value.transportWork, bcValueWork,
                              bcListWork_append_one,
                              BC.Value.mutLoan.sizeOf_spec,
                              Option.some.sizeOf_spec]
                            omega,
                          ⟨hvalid.1, hallτ'.1, hvalid.2.2.1, by
                            intro t ht
                            rcases List.mem_append.mp ht with ht | ht
                            · exact hvalid.2.2.2 t ht
                            · simp only [List.mem_singleton] at ht
                              subst t
                              exact hallτ'.2⟩,
                          fun Alpha hdead => by
                            have hβnot : β ∉ Alpha := fun hβ =>
                              (hdead β hβ).not_live hβlive
                            simp only [Value.hardCount, if_neg hβnot]
                            omega⟩
                      · /- The target lifetime is dead, hence so is `current`:
                           hide the loan and rewrap it as a fake mutable loan at
                           `β`, which reproduces the BC image `⌊β mut τ'⌋`. -/
                        have hdeadCurrent : BC.LftDead Γ (some current) :=
                          BC.LftDead.leDead (.mem hβlive) hα
                        obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                          hideMutLoanStep (Λ := Λ) rfl hdeadCurrent hwf hvalid
                            (BC.Value.WellFormed.mutLoan_iff.mp hwfτ')
                            hallτ'.2 hinner.toSubtype
                        refine ⟨.fakeMutLoan (some β)
                            (.mutLoan false ℓ α₀ current τ_f
                              (τs ++ [τ'_inner])),
                          .fakeMutLoanRight rfl rfl hsubV,
                          (by simp only [Value.toBC, hto']), hwf', ?_,
                          ⟨hallτ'.1, hvalid'⟩, fun _ _ => Nat.le_refl _⟩
                        simp only [Value.transportWork, bcValueWork,
                          bcListWork_append_one,
                          BC.Value.mutLoan.sizeOf_spec,
                          Option.some.sizeOf_spec]
                        omega
              case virtualMutLoan =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_vars
                  rename_i α₀ current v_inner τ_f τs
                  cases β with
                  | none =>
                      change v_inner.loanSet ⊆ Λ at hΛ
                      have hbase := hwf.2.2.1
                      have hcurrentDead :
                          BC.LftDead Γ (some current) :=
                        .mem (fun hlv =>
                          hα.not_le_none hlv)
                      have hfixedDead :
                          BC.LftDead Γ (some α₀) :=
                        .leDead hcurrentDead hwf.2.1
                      have hbaseΓ : BC.Subtype D Δ.toBC Γ Α v_inner.toBC τ_f :=
                        hbase.mono
                          (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                      have hfullSeq :
                          subtypeSequence D Δ Γ Α v_inner.toBC (τ_f :: τs) :=
                        ⟨hbaseΓ, hwf.2.2.2.1⟩
                      obtain ⟨v_f, hseqV, hto_f, hwf_f,
                          hwork_f, hvalid_f, hclean_f⟩ :=
                        ih.2 Finset.Subset.rfl hΛ rfl
                          hwf.1 hvalid.2.2.1
                          (by
                            intro t ht
                            rcases List.mem_cons.mp ht with rfl | ht
                            · exact hvalid.2.2.2.1
                            · exact hvalid.2.2.2.2 t ht)
                          hfullSeq (by
                            simp only [Value.transportWork, bcListWork,
                              List.length_cons, bcValueWork] at hsize ⊢
                            omega)
                      have hsubExpose :
                          Subtype D Δ Γ Α Λ
                            (.virtualMutLoan α₀ current v_inner τ_f τs)
                            v_f :=
                        Subtype.virtualMutLoanDeadLeftRule
                          rfl hcurrentDead hseqV
                      have hΛFinal :
                          v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                        Finset.subset_union_right
                      obtain ⟨v', hsubFinal, hto', hwf',
                          hwork', hvalid', hclean'⟩ :=
                        ih.1 hΛFinal hto_f hwf_f
                          hvalid_f hallτ'.2 hinner (by
                            simp only [Value.transportWork, bcValueWork,
                              bcListWork,
                              BC.Value.mutLoan.sizeOf_spec] at hsize hwork_f ⊢
                            omega)
                      have hwrap :
                          Subtype D Δ Γ Α (Λ ∪ v_f.loanSet) v_f
                            (.fakeMutLoan none v') :=
                        .fakeMutLoanRight rfl rfl hsubFinal
                      have hsubResult :
                          Subtype D Δ Γ Α Λ
                            (.virtualMutLoan α₀ current v_inner τ_f τs)
                            (.fakeMutLoan none v') :=
                        Subtype.trans hsubExpose hwrap
                          (Finset.union_subset Finset.subset_union_left
                            (Finset.Subset.trans hΛ
                              Finset.subset_union_left))
                      exact ⟨.fakeMutLoan none v', hsubResult,
                        (by simp only [Value.toBC, hto']), hwf',
                        by
                          simp only [Value.transportWork, bcValueWork,
                            bcListWork,
                            BC.Value.mutLoan.sizeOf_spec] at hwork_f hwork' ⊢
                          omega, ⟨trivial, hvalid'⟩,
                        fun Alpha hdead => by
                          have h1 := hclean_f Alpha hdead
                          have h2 := hclean' Alpha hdead
                          simp only [Value.hardCount]
                          omega⟩
                  | some β =>
                      by_cases hβlive : BC.LftLive Γ β
                      · have hbase := hwf.2.2.1
                        have hseq :=
                          subtypeSequence.append_one hwf.2.2.2.1
                            hinner.toSubtype
                        exact ⟨.virtualMutLoan α₀ β v_inner
                            τ_f (τs ++ [τ'_inner]),
                          .virtualMutLoan rfl rfl hα
                            ⟨[τ'_inner], rfl⟩
                            (.refl rfl) hseq hbase
                            (hwf.2.2.2.2.1.change_alpha (fun _ _ => Or.inl rfl)),
                          (by simp only [Value.toBC, latestFuture_append_one]),
                          ⟨hwf.1, BC.LftLe.trans hwf.2.1 hα,
                            hwf.2.2.1, hseq, hwf.2.2.2.2.1,
                            hwf.2.2.2.2.2.1, by
                              intro t ht
                              rcases List.mem_append.mp ht with ht | ht
                              · exact hwf.2.2.2.2.2.2 t ht
                              · simp only [List.mem_singleton] at ht
                                subst t
                                exact BC.Value.WellFormed.mutLoan_iff.mp
                                  hwfτ'⟩,
                          by
                            simp only [Value.transportWork, bcValueWork,
                              bcListWork_append_one, List.length_append,
                              List.length_singleton,
                              BC.Value.mutLoan.sizeOf_spec,
                              Option.some.sizeOf_spec]
                            omega,
                          ⟨hvalid.1, hallτ'.1, hvalid.2.2.1,
                            hvalid.2.2.2.1, by
                              intro t ht
                              rcases List.mem_append.mp ht with ht | ht
                              · exact hvalid.2.2.2.2 t ht
                              · simp only [List.mem_singleton] at ht
                                subst t
                                exact hallτ'.2⟩,
                          fun Alpha hdead => by
                            have hβnot : β ∉ Alpha := fun hβ =>
                              (hdead β hβ).not_live hβlive
                            simp only [Value.hardCount, if_neg hβnot]
                            omega⟩
                      · have hβdead : BC.LftDead Γ (some β) :=
                          .mem hβlive
                        have hcurrentDead :
                            BC.LftDead Γ (some current) :=
                          .leDead hβdead hα
                        have hfixedDead :
                            BC.LftDead Γ (some α₀) :=
                          .leDead hcurrentDead hwf.2.1
                        change v_inner.loanSet ⊆ Λ at hΛ
                        have hbase := hwf.2.2.1
                        have hbaseΓ : BC.Subtype D Δ.toBC Γ Α v_inner.toBC τ_f :=
                          hbase.mono
                            (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                        have hfullSeq :
                            subtypeSequence D Δ Γ Α v_inner.toBC (τ_f :: τs) :=
                          ⟨hbaseΓ, hwf.2.2.2.1⟩
                        obtain ⟨v_f, hseqV, hto_f, hwf_f,
                            hwork_f, hvalid_f, hclean_f⟩ :=
                          ih.2 Finset.Subset.rfl hΛ rfl
                            hwf.1 hvalid.2.2.1
                            (by
                              intro t ht
                              rcases List.mem_cons.mp ht with rfl | ht
                              · exact hvalid.2.2.2.1
                              · exact hvalid.2.2.2.2 t ht)
                            hfullSeq (by
                              simp only [Value.transportWork, bcListWork,
                                List.length_cons, bcValueWork] at hsize ⊢
                              omega)
                        have hsubExpose :
                            Subtype D Δ Γ Α Λ
                              (.virtualMutLoan α₀ current
                                v_inner τ_f τs) v_f :=
                          Subtype.virtualMutLoanDeadLeftRule
                            rfl hcurrentDead hseqV
                        have hΛFinal :
                            v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                          Finset.subset_union_right
                        obtain ⟨v', hsubFinal, hto', hwf',
                            hwork', hvalid', hclean'⟩ :=
                          ih.1 hΛFinal hto_f hwf_f
                            hvalid_f hallτ'.2 hinner (by
                              simp only [Value.transportWork, bcValueWork,
                                bcListWork,
                                BC.Value.mutLoan.sizeOf_spec] at hsize hwork_f ⊢
                              omega)
                        have hwrap :
                            Subtype D Δ Γ Α (Λ ∪ v_f.loanSet) v_f
                              (.fakeMutLoan (some β) v') :=
                          .fakeMutLoanRight rfl rfl hsubFinal
                        have hsubResult :
                            Subtype D Δ Γ Α Λ
                              (.virtualMutLoan α₀ current
                                v_inner τ_f τs)
                              (.fakeMutLoan (some β) v') :=
                          Subtype.trans hsubExpose hwrap
                            (Finset.union_subset
                              Finset.subset_union_left
                              (Finset.Subset.trans hΛ
                                Finset.subset_union_left))
                        exact ⟨.fakeMutLoan (some β) v', hsubResult,
                          (by simp only [Value.toBC, hto']), hwf',
                          by
                            simp only [Value.transportWork, bcValueWork,
                              bcListWork,
                              BC.Value.mutLoan.sizeOf_spec] at hwork_f hwork' ⊢
                            omega,
                          ⟨hallτ'.1, hvalid'⟩,
                          fun Alpha hdead => by
                            have h1 := hclean_f Alpha hdead
                            have h2 := hclean' Alpha hdead
                            simp only [Value.hardCount]
                            omega⟩
              case fakeMutLoan =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_vars
                  intro htoInner
                  rename_i source v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ Α true at hwf
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 hΛ htoInner hwf hvalid.2
                      hallτ'.2 hinner (by
                        simp only [Value.transportWork, bcValueWork,
                          BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                        omega)
                  exact ⟨.fakeMutLoan β v',
                    .fakeMutLoan rfl rfl hα hsubV,
                    (by simp only [Value.toBC, hto']), hwf',
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                      omega, ⟨hallτ'.1, hvalid'⟩,
                    fun Alpha hdead =>
                      hclean' Alpha hdead⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutBorrow | adt | cons | deadMutBorrow
                  | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | shrLoan hsource htarget hα hinner =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case shrLoanVisible =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_vars
                  intro htoInner
                  rename_i ℓ α v_inner τ_inner
                  /- The payload is well formed at `insert α Α` while the BC
                     premise runs at `insert β Α`; `α ≤ β` retargets it. -/
                  obtain ⟨-, hwf⟩ := hwf
                  have hΛInner : v_inner.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_shrLoan]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 (Λ := insert ℓ Λ)
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner
                      (hwf.relax_alpha (fun γ hγ => by
                        rcases Finset.mem_insert.mp hγ with rfl | hγ
                        · exact ⟨β, Finset.mem_insert_self _ _, hα⟩
                        · exact ⟨γ, Finset.mem_insert_of_mem hγ,
                            BC.LftLe.refl rfl⟩))
                      hvalid.2 hallτ'.2 hinner (by
                        simp only [Value.transportWork, bcValueWork,
                          BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                        omega)
                  exact ⟨.shrLoan true ℓ β v',
                    .shrLoan rfl rfl hα (fun h => by simp at h)
                      (by simpa using hsubV),
                    (by simp only [Value.toBC, hto']), ⟨by simp, hwf'⟩,
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.shrLoan.sizeOf_spec] at hwork' ⊢
                      omega, ⟨hallτ'.1, hvalid'⟩,
                    fun Alpha hdead =>
                      hclean' Alpha hdead⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | box hsource htarget hinner =>
              subst hsource
              subst htarget
              rename_i τb τb'
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case box =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_vars
                  intro htoInner
                  rename_i v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ Α true at hwf
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 hΛ htoInner hwf
                      hvalid (show BC.Value.AllValidLifetimes Γ' τb' from hallτ')
                      hinner (by
                        simp only [Value.transportWork, bcValueWork,
                          BC.Value.box.sizeOf_spec] at hsize ⊢
                        omega)
                  exact ⟨.box v', .box rfl rfl hsubV,
                    (by simp only [Value.toBC, hto']), hwf',
                    by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.box.sizeOf_spec] at hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead =>
                      hclean' Alpha hdead⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | tuple hsource htarget hlen hcomponents =>
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case tuple =>
                  intros
                  rename_i hv htype hlenTo htos
                  injection htype
                  subst_vars
                  rename_i τs' vs τs
                  classical
                  change Values.WellFormed D Δ Γ Α vs true at hwf
                  change Values.AllValidLifetimes Γ' vs at hvalid
                  change BC.Values.AllValidLifetimes Γ' τs' at hallτ'
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i)
                            (hjOut : j < outs.length),
                          Subtype D Δ Γ Α
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i)
                            (hjOut : j < outs.length),
                          ((outs.get ⟨j, hjOut⟩).toBC = (τs'.get ⟨j, by omega⟩))) ∧
                        Values.WellFormed D Δ Γ Α outs true ∧
                        Values.transportWork outs ≤
                          Values.transportWork (vs.take i) +
                            bcListWork (τs'.take i) ∧
                        Values.AllValidLifetimes Γ' outs ∧
                        (∀ (Alpha : Finset Lifetime),
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.hardCount Alpha outs ≤
                            Values.hardCount Alpha (vs.take i)) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          by simp [Values.transportWork, bcListWork],
                          trivial,
                          (fun _ _ => Nat.zero_le _)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < τs'.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hworkOut, hvalidOut,
                            hcleanOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        obtain ⟨out, hsubOut, htoOut, hwfOne,
                            hworkOne, hvalidOne, hcleanOne⟩ :=
                          ih.1 hΛi (htos i hiElem)
                            (Values.WellFormed.get hwf i hiElem)
                            (Values.AllValidLifetimes.get hvalid i hiElem)
                            (BC.Values.AllValidLifetimes.get hallτ' i hiTarget)
                            (hcomponents i (by omega)) (by
                              have hvWork :=
                                Values.transportWork_get_le vs i hiElem
                              have hτSize :=
                                BC.Value.getElem_size_lt τs' i hiTarget
                              simp only [Value.transportWork,
                                bcValueWork] at hsize ⊢
                              omega)
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          ?_,
                          Values.AllValidLifetimes.append_one hvalidOut
                            hvalidOne,
                          ?_⟩
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert hsubsOut j hji (by omega) using 1
                            · rw [List.take_append_of_le_length (by omega)]
                            · simp only [List.get_eq_getElem]
                              exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            have htakeOut : outs.take i = outs :=
                              (List.take_eq_self_iff outs).mpr (by omega)
                            simpa [hlenOut,
                              htakeOut,
                              List.take_append_of_le_length
                                (show i ≤ outs.length by omega)] using
                              hsubOut
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert htosOut j hji (by omega) using 1
                            simp only [List.get_eq_getElem]
                            exact congrArg Value.toBC (List.getElem_append_left (by omega))
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using htoOut
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          have htakeTargets :
                              τs'.take (i + 1) =
                                τs'.take i ++ [τs'[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiTarget]
                            rfl
                          rw [Values.transportWork_append_one,
                            htakeVs, htakeTargets,
                            Values.transportWork_append_one,
                            bcListWork_append_one]
                          omega
                        · intro Alpha hdead
                          have h1 := hcleanOut Alpha hdead
                          have h2 := hcleanOne Alpha hdead
                          have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          rw [htakeVs, Values.hardCount_append_one,
                            Values.hardCount_append_one]
                          omega
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hworkOut, hvalidOut,
                      hcleanOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : τs'.take vs.length = τs' :=
                    (List.take_eq_self_iff τs').mpr (by omega)
                  rw [htakeVs, htakeTargets] at hworkOut
                  have hbcWork := bcListWork_le_tuple τs'
                  exact ⟨.tuple outs,
                    .tuple rfl rfl hlenOut.symm (fun i hi => by
                      apply Subtype.antiLoanSet
                        (hsub := hsubsOut i hi (by omega))
                      intro ℓ hℓ
                      simp only [Finset.mem_union] at hℓ ⊢
                      rcases hℓ with (hbase | hprefix)
                      · rcases hbase with hbase | hother
                        · exact Or.inl hbase
                        · exact Or.inl (hΛ (tupleLoanSet_mono
                            (fun w hw => by
                              simp only [List.mem_append] at hw
                              rcases hw with hw | hw
                              · exact List.mem_of_mem_take hw
                              · exact List.mem_of_mem_drop hw)
                            hother))
                      · exact Or.inr hprefix),
                    (by
                      simp only [Value.toBC]
                      exact congrArg BC.Value.tuple
                        (Values.toBC_map_eq (by omega)
                          (fun i hi => htosOut i (by omega) hi))),
                    hwfOut,
                    by
                      simp only [Value.transportWork]
                      omega,
                    hvalidOut,
                    fun Alpha hdead => by
                      have h := hcleanOut Alpha hdead
                      simpa only [Value.hardCount, List.take_length] using h⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | mutLoanDeadLeft hsource htarget hdead hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  /- Same as the concrete case: `Subtype-MutableLoan-Dead-Left`
                     makes the cyclic loan's current lifetime dead, so the loan
                     may be hidden and its BC image becomes the bare target. -/
                  injection htype
                  subst_vars
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep (Λ := Λ) rfl hdead hwf hvalid hwfτ'
                      hallτ' hinner.toSubtype
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcValueWork,
                    bcListWork_append_one]
                  omega
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case mutLoanVisible =>
                  intros
                  rename_i hv htype
                  /- BC applied `Subtype-MutableLoan-Dead-Left`, so the loan's
                     current lifetime is dead: `Subtype-MutableLoan` may hide the
                     loan, and `toBC`'s hidden-ML case then makes its BC image the
                     bare target type. This is the case a `MutLoansLive`
                     precondition would have to rule out by contradiction. -/
                  injection htype
                  subst_vars
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep (Λ := Λ) rfl hdead hwf hvalid hwfτ' hallτ'
                      hinner.toSubtype
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcValueWork,
                    bcListWork_append_one]
                  omega
              case virtualMutLoan =>
                  intros
                  rename_i hv htype
                  injection htype
                  subst_vars
                  rename_i α₀ current v_inner τ_f τs
                  change v_inner.loanSet ⊆ Λ at hΛ
                  have hbase := hwf.2.2.1
                  have hfixedDead :
                      BC.LftDead Γ (some α₀) :=
                    .leDead hdead hwf.2.1
                  have hbaseΓ : BC.Subtype D Δ.toBC Γ Α v_inner.toBC τ_f :=
                    hbase.mono
                      (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                  have hfullSeq :
                      subtypeSequence D Δ Γ Α v_inner.toBC (τ_f :: τs) :=
                    ⟨hbaseΓ, hwf.2.2.2.1⟩
                  obtain ⟨v_f, hseqV, hto_f, hwf_f,
                      hwork_f, hvalid_f, hclean_f⟩ :=
                    ih.2 Finset.Subset.rfl hΛ rfl hwf.1
                      hvalid.2.2.1
                      (by
                        intro t ht
                        rcases List.mem_cons.mp ht with rfl | ht
                        · exact hvalid.2.2.2.1
                        · exact hvalid.2.2.2.2 t ht)
                      hfullSeq (by
                        simp only [Value.transportWork, bcListWork,
                          List.length_cons, bcValueWork] at hsize ⊢
                        omega)
                  have hsubExpose :
                      Subtype D Δ Γ Α Λ
                        (.virtualMutLoan α₀ current v_inner τ_f τs)
                        v_f :=
                    Subtype.virtualMutLoanDeadLeftRule
                      rfl hdead hseqV
                  have hΛFinal :
                      v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                    Finset.subset_union_right
                  obtain ⟨v', hsubFinal, hto', hwf',
                      hwork', hvalid', hclean'⟩ :=
                    ih.1 hΛFinal hto_f hwf_f
                      hvalid_f hallτ' hinner (by
                        simp only [Value.transportWork, bcValueWork,
                          bcListWork] at hsize hwork_f ⊢
                        omega)
                  have hsubResult :
                      Subtype D Δ Γ Α Λ
                        (.virtualMutLoan α₀ current v_inner τ_f τs)
                        v' :=
                    Subtype.trans hsubExpose hsubFinal
                      (Finset.union_subset Finset.subset_union_left
                        (Finset.Subset.trans hΛ
                          Finset.subset_union_left))
                  exact ⟨v', hsubResult, hto', hwf',
                    by
                      simp only [Value.transportWork, bcValueWork,
                        bcListWork] at hwork_f hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead => by
                      have h1 := hclean_f Alpha hdead
                      have h2 := hclean' Alpha hdead
                      simp only [Value.hardCount]
                      omega⟩
              case fakeMutLoan =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_vars
                  intro htoInner
                  rename_i source v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ Α true at hwf
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 hΛ htoInner hwf hvalid.2
                      hallτ' hinner (by
                        simp only [Value.transportWork, bcValueWork] at hsize ⊢
                        omega)
                  exact ⟨v', .fakeMutLoanDeadLeft rfl hdead hsubV,
                    hto', hwf',
                    by
                      simp only [Value.transportWork, bcValueWork] at hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead =>
                      hclean' Alpha hdead⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutBorrow | adt | cons | deadMutBorrow
                  | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | shrLoanDeadLeft hsource htarget hdead hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case shrLoanVisible =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_vars
                  intro htoInner
                  rename_i ℓ α v_inner τ_inner
                  /- The dropped loan's lifetime is dead, so the payload's
                     well-formedness collapses from `insert α Α` back to `Α`,
                     which is the index the BC premise already runs at. -/
                  obtain ⟨-, hwf⟩ := hwf
                  have hΛInner : v_inner.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_shrLoan]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 (Λ := insert ℓ Λ)
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner
                      (hwf.change_alpha (fun γ hγ => by
                        rcases Finset.mem_insert.mp hγ with rfl | hγ
                        · exact Or.inl hdead
                        · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩))
                      hvalid.2 hallτ' hinner (by
                        simp only [Value.transportWork, bcValueWork] at hsize ⊢
                        omega)
                  exact ⟨v', .shrLoanDeadLeft rfl hdead hsubV,
                    hto', hwf',
                    by
                      simp only [Value.transportWork, bcValueWork] at hwork' ⊢
                      omega, hvalid',
                    fun Alpha hdead =>
                      hclean' Alpha hdead⟩
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | shrLoanSubsumed hsource htarget hmem hle hinner =>
              /- `Subtype-SharedLoan-Subsumed` leaves the *target* alone and
                 peels a shared loan off the *source*, so the answer is
                 `Subtype-SharedLoan` re-hiding that loan: `toBC`'s hidden-SL case
                 then erases it from the BC view, and the rule's side condition
                 is exactly the BC rule's `β ∈ Α`, `α ≤ β`. The measure decreases
                 on the source (`Value.transportWork` charges the wrapper), not
                 on the target. -/
              subst hsource
              subst htarget
              rename_i α β τ_inner
              apply Value.toBC_cases hto
              case shrLoanVisible =>
                  intros
                  rename_i hv htoInner htype
                  revert htoInner
                  injection htype
                  subst_vars
                  intro htoInner
                  rename_i ℓ α₁ v_inner τ₁
                  /- The payload is well formed at `insert α₁ Α`; the subsuming
                     `β ∈ Α` with `α₁ ≤ β` collapses that back to `Α`, which is
                     the index the BC premise runs at. -/
                  obtain ⟨-, hwf⟩ := hwf
                  have hΛInner : v_inner.loanSet ⊆ insert ℓ Λ := by
                    intro k hk
                    exact Finset.mem_insert_of_mem (hΛ (by
                      rw [Value.loanSet_shrLoan]
                      exact Finset.mem_insert_of_mem hk))
                  obtain ⟨v', hsubV, hto', hwf', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 (Λ := insert ℓ Λ) hΛInner
                      htoInner
                      (hwf.relax_alpha (fun γ hγ => by
                        rcases Finset.mem_insert.mp hγ with rfl | hγ
                        · exact ⟨β, hmem, hle⟩
                        · exact ⟨γ, hγ, BC.LftLe.refl rfl⟩))
                      hvalid.2 hallτ' hinner (by
                        simp only [Value.transportWork] at hsize ⊢
                        omega)
                  refine ⟨.shrLoan false ℓ α₁ v',
                    .shrLoan rfl rfl (BC.LftLe.refl rfl)
                      (fun _ => Or.inr ⟨β, hmem, hle⟩) (by simpa using hsubV),
                    (by simpa only [Value.toBC] using hto'),
                    ⟨fun _ => hiddenJustify rfl (Or.inr ⟨β, hmem, hle⟩), hwf'⟩, ?_,
                    ⟨hvalid.1, hvalid'⟩,
                    fun Alpha hdead => by
                      simpa only [Value.hardCount] using hclean' Alpha hdead⟩
                  simp only [Value.transportWork] at hwork' ⊢
                  omega
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case lit | var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
                  | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | adt hsource htarget hdB hlenα hlft hlenτ hargs =>
              rename_i T _ βs βs' τs' τs''
              subst hsource
              subst htarget
              clear ih hsize
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case adt =>
                  intros
                  rename_i _ nn αs τs vs hv hτ
                  subst hv
                  have hsome : ∃ lfts, αs = some lfts := by
                    cases αs with
                    | none =>
                        obtain ⟨Td, hd, hshape, _⟩ := hwf.1
                        simp at hshape
                    | some lfts => exact ⟨lfts, rfl⟩
                  obtain ⟨lfts, rfl⟩ := hsome
                  simp only [Option.getD_some] at hτ
                  injection hτ with hT hβ hτs
                  subst hT; subst hβ; subst hτs
                  have hbcsub :
                      BC.Subtype D Δ.toBC Γ Α (.adt T βs τs')
                        (.adt T βs' τs'') :=
                    .adt rfl rfl hdB hlenα hlft hlenτ
                      (fun j hj => (hargs j hj).toSubtypeV)
                  obtain ⟨⟨T_d, hd, hshape, hlenβ, hlenτs,
                      hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  simp only [Option.getD_some] at hmatch
                  obtain rfl := hd.unique hdB
                  have hlenβ' : βs'.length = T_d.lifetimes.length := by
                    have := hlenβ βs rfl
                    omega
                  have hcompArgs : ∀ j (hj : j < τs'.length),
                      BC.Compat D τs'[j] τs''[j] := by
                    intro j hj
                    exact BC.Compat.ofShape
                      ((BC.Value.WellFormed.adt_iff.mp hwfτ).2 _ (List.getElem_mem hj))
                      ((BC.Value.WellFormed.adt_iff.mp hwfτ').2 _ (List.getElem_mem (by omega)))
                      (hargs j hj).toSubtypeV.toShape
                  have hokf : BC.SubstWfOk D T_d Δ.toBC τs' τs'' :=
                    ⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτ,
                      (BC.Value.WellFormed.adt_iff.mp hwfτ).2,
                      (BC.Value.WellFormed.adt_iff.mp hwfτ').2,
                      List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                        simp only [List.length_map] at h₀ h₁
                        simp only [List.getElem_map]
                        exact (hargs i h₀).toSubtypeV.toShape)⟩
                  have hfsub : ∀ (m : Nat) k
                      (hk : k < (T_d.fieldTypes m βs τs').length),
                      BC.Subtype D Δ.toBC Γ Α
                        (T_d.fieldTypes m βs τs')[k]
                        ((T_d.fieldTypes m βs' τs'')[k]'(by
                          simpa only [BC.TypeDecl.fieldTypes,
                            List.length_map] using hk)) :=
                    fun m => BC.TypeDecl.fieldTypes_subtype (hD.consistent hd)
                      (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) hokf
                      hlenα hlft hlenτ (fun j hj => (hargs j hj).toSubtypeV)
                  have hlenf : ∀ m : Nat,
                      (T_d.fieldTypes m βs τs').length =
                        (T_d.fieldTypes m βs' τs'').length := by
                    intro m; simp [BC.TypeDecl.fieldTypes]
                  have hhasType : ∀ k (hk : k < vs.length)
                        (hk' : k < (T_d.fieldTypes nn βs' τs'').length),
                        HasType D Δ Γ Α vs[k]
                          (T_d.fieldTypes nn βs' τs'')[k] := by
                    intro k hk hk'
                    obtain ⟨hlenvf, _, hhas⟩ := hmatch _ rfl
                    have hsubμ := hhas trivial k hk (by
                      rw [hlenf nn]; exact hk')
                    exact BC.Subtype.trans
                      hsubμ (hfsub nn k (by rw [hlenf nn]; exact hk'))
                  have hcompatType : ∀ k (hk : k < vs.length)
                        (hk' : k < (T_d.fieldTypes nn βs' τs'').length),
                        CompatType D vs[k]
                          (T_d.fieldTypes nn βs' τs'')[k] := by
                    intro k hk hk'
                    have hsubμ := hhasType k hk hk'
                    exact BC.Subtype.toCompat hD hsubμ
                      (Values.WellFormed.get hwfvs.1 k hk).toBC
                  refine ⟨.adt T nn false (some βs') τs'' vs,
                    .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
                      (fun xs ys hx hy => by
                        cases Option.some.inj hx
                        cases Option.some.inj hy
                        exact hbcsub)
                      rfl (fun k _ => .refl rfl)
                      (fun _ => by
                        exact ⟨T_d, βs', rfl, hd, hlenβ', hnnlt, fun τf hτf k hk hk' => by
                          subst hτf
                          exact hhasType k (by simpa using hk) hk'⟩),
                    (by simp only [Value.toBC]), ?_, ?_, ?_, ?_⟩
                  · refine ⟨⟨T_d, hd, by simp,
                      (by intro xs hx; cases Option.some.inj hx; exact hlenβ'), by omega,
                      hnnlt, fun τf hτf => ?_⟩,
                    hwfvs.1, (BC.Value.WellFormed.adt_iff.mp hwfτ').2⟩
                    subst hτf
                    simp only [Option.getD_some]
                    obtain ⟨hlenvf, _, _⟩ := hmatch _ rfl
                    refine ⟨by rw [hlenvf, hlenf nn], ?_, ?_⟩
                    · intro k hk hk'
                      exact hcompatType k hk hk'
                    · intro _ k hk hk'
                      exact hhasType k hk hk'
                  · /- **`Subtype-Adt` output, target-type measure.**  The folded
                       output `v' = Adt(T, nn, false, β̄', τ̄'', v̄)`
                       (`cons = false`, via `toBC`'s folded-ADT case) keeps the *same* field
                       values `v̄`, so `transportWork v'` differs from
                       `transportWork v` only in the type-argument lists
                       `β̄', τ̄''` (vs `β̄, τ̄'`), which are subterms of the target
                       type `τ' = T⟨β̄'⟩⟨τ̄''⟩`. The target-type charge
                       `bcValueWork τ'` therefore dominates the growth: recursing
                       on a trans-free derivation removed the `Subtype-Trans`
                       intermediate whose unbounded `bcValueWork m` sank this
                       measure in `b9fde8b`, so the pre-`b9fde8b` bound applies
                       again with no field-`HasType` budget. -/
                    have h₁ := bcListWork_le_tuple τs''
                    simp only [bcValueWork, BC.Value.tuple.sizeOf_spec] at h₁
                    simp only [Value.transportWork, bcValueWork,
                      BC.Value.adt.sizeOf_spec, Option.some.sizeOf_spec]
                    omega
                  · simp only [Value.AllValidLifetimes] at hvalid ⊢
                    simp only [BC.Value.AllValidLifetimes] at hallτ'
                    refine ⟨hallτ'.1, ?_, hvalid.2.2⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact BC.Values.AllValidLifetimes.get hallτ'.2 j hj
                  · intro Alpha _
                    exact Nat.le_refl _
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | adtStructAdt hsource htarget hdB hone hlenβ hlenβ' hlenτ hcompArgs hfields =>
              rename_i T T_d βs βs' τs' τs''
              subst hsource; subst htarget
              clear ih hsize
              apply Value.toBC_cases hto
              case adt =>
                  intros
                  rename_i Tv nn αs τs vs hv hτ
                  subst hv
                  have hsome : ∃ lfts, αs = some lfts := by
                    cases αs with
                    | none =>
                        obtain ⟨Td, hd, hshape, _⟩ := hwf.1
                        simp at hshape
                    | some lfts => exact ⟨lfts, rfl⟩
                  obtain ⟨lfts, rfl⟩ := hsome
                  simp only [Option.getD_some] at hτ
                  injection hτ with hT hβ hτs
                  subst Tv; subst lfts; subst τs
                  have hwfSource := hwf
                  obtain ⟨⟨Td, hd, hshape, hlenα, hlenτs, hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  obtain rfl := hd.unique hdB
                  have hn0 : nn = 0 := by omega
                  subst nn
                  simp only [Option.getD_some] at hmatch
                  have hlenf : (Td.fieldTypes 0 βs τs').length =
                      (Td.fieldTypes 0 βs' τs'').length := by
                    simp only [BC.TypeDecl.fieldTypes, List.length_map]
                  have hhasType : ∀ k (hk : k < vs.length)
                      (hk' : k < (Td.fieldTypes 0 βs' τs'').length),
                      HasType D Δ Γ Α vs[k] (Td.fieldTypes 0 βs' τs'')[k] := by
                    intro k hk hk'
                    obtain ⟨hlenvf, _, hhas⟩ := hmatch _ rfl
                    exact BC.Subtype.trans (hhas trivial k hk (by omega))
                      (hfields k (by omega)).toSubtype
                  have hsubV : Subtype D Δ Γ Α Λ
                      (.adt T 0 false (some βs) τs' vs)
                      (.adt T 0 false (some βs') τs'' vs) :=
                    .adt rfl rfl (by simp) (by simp) hlenτ hcompArgs
                      (fun xs ys hx hy => by
                        cases Option.some.inj hx
                        cases Option.some.inj hy
                        exact hsubBC)
                      rfl (fun k _ => .refl rfl)
                      (fun _ => ⟨Td, βs', rfl, hd, hlenβ', hnnlt,
                        fun τf hτf k hk hk' => by
                          subst hτf
                          exact hhasType k hk hk'⟩)
                  refine ⟨.adt T 0 false (some βs') τs'' vs, hsubV,
                    (by simp only [Value.toBC]), hwfSource.subtype hD hsubV, ?_, ?_,
                    fun _ _ => Nat.le_refl _⟩
                  · have h₁ := bcListWork_le_tuple τs''
                    simp only [bcValueWork, BC.Value.tuple.sizeOf_spec] at h₁
                    simp only [Value.transportWork, bcValueWork,
                      BC.Value.adt.sizeOf_spec, Option.some.sizeOf_spec]
                    omega
                  · refine ⟨hallτ'.1, ?_, hvalid.2.2⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact BC.Values.AllValidLifetimes.get hallτ'.2 j hj
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid', fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid', fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow
                  | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
                  | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | consAdt hsource htarget hdB hlenβ' hlenτ hargs hnidx hfieldTypes hlenυ hfields =>
              rename_i T _ n βs' τs' τs'' μs τf
              subst hsource
              subst htarget
              subst hfieldTypes
              clear ih hsize
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cons =>
                  intros
                  rename_i _ _ αs τs vs _ hv hlenv htos hτ
                  injection hτ with hT hn hτs hμ
                  subst hT; subst hn; subst hτs; subst hμ
                  subst hv
                  obtain ⟨⟨T_d, hd, hshape, hlenβ, hlenτs,
                      hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  have hnone := hshape.mp rfl
                  subst αs
                  obtain rfl := hd.unique hdB
                  have hhasType : ∀ k (hk : k < vs.length)
                      (hk' : k < (T_d.fieldTypes n βs' τs'').length),
                      HasType D Δ Γ Α vs[k]
                        (T_d.fieldTypes n βs' τs'')[k] :=
                    fun k hk hk' => by
                      simpa only [HasType, htos k hk] using
                        (hfields k (by omega)).toSubtype
                  refine ⟨.adt T n false (some βs') τs'' vs,
                    .adt rfl rfl (by simp) (by simp) hlenτ hargs (by simp)
                      rfl (fun k _ => .refl rfl)
                      (fun _ => by
                        exact ⟨T_d, βs', rfl, hd, hlenβ', hnnlt, fun τf hτf k hk hk' => by
                          subst hτf
                          exact hhasType k (by simpa using hk) hk'⟩),
                    (by simp only [Value.toBC]), ?_, ?_, ?_, ?_⟩
                  · refine ⟨⟨T_d, hd, by simp,
                      (by intro xs hx; cases Option.some.inj hx; exact hlenβ'), by omega,
                      hnnlt, ?_⟩,
                    hwfvs.1, (BC.Value.WellFormed.adt_iff.mp hwfτ').2⟩
                    · dsimp only
                      intro τf hτf
                      subst hτf
                      simp only [Option.getD_some]
                      refine ⟨by omega, ?_, ?_⟩
                      · intro k hk hk'
                        exact BC.Subtype.toCompat hD (hhasType k hk hk')
                          (Values.WellFormed.get hwfvs.1 k hk).toBC
                      · intro _ k hk hk'
                        exact hhasType k hk hk'
                  · have h₁ := bcListWork_le_tuple τs''
                    simp only [bcValueWork, BC.Value.tuple.sizeOf_spec] at h₁
                    simp only [Value.transportWork, bcValueWork,
                      BC.Value.adt.sizeOf_spec, Option.some.sizeOf_spec, Option.none.sizeOf_spec]
                    omega
                  · simp only [Value.AllValidLifetimes] at hvalid ⊢
                    simp only [BC.Value.AllValidLifetimes] at hallτ'
                    refine ⟨hallτ'.1, ?_, hvalid⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact BC.Values.AllValidLifetimes.get hallτ'.2 j hj
                  · intro Alpha _
                    exact Nat.le_refl _
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutLoanVisible | mutBorrow | adt | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | cons hsource htarget hlenτ hargs hlenυ hfields =>
              rename_i T n τs' τs'' μs μs'
              subst hsource
              subst htarget
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cons =>
                  intros
                  rename_i _ _ αs τs vs _ hv hlenTo htos hτ
                  injection hτ with hT hn hτs hμ
                  subst hT; subst hn; subst hτs; subst hμ
                  subst hv
                  classical
                  obtain ⟨⟨T_d, hd, hshape, hlenβ, hlenτs,
                      hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  have hnone := hshape.mp rfl
                  subst αs
                  have hvalidvs : Values.AllValidLifetimes Γ' vs := hvalid
                  have hallμs' : BC.Values.AllValidLifetimes Γ' μs' := hallτ'
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          Subtype D Δ Γ Α
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          ((outs.get ⟨j, hjOut⟩).toBC = (μs'.get ⟨j, by omega⟩))) ∧
                        Values.WellFormed D Δ Γ Α outs true ∧
                        Values.transportWork outs ≤
                          Values.transportWork (vs.take i) +
                            bcListWork (μs'.take i) ∧
                        Values.AllValidLifetimes Γ' outs ∧
                        (∀ (Alpha : Finset Lifetime),
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.hardCount Alpha outs ≤
                            Values.hardCount Alpha (vs.take i)) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          by simp [Values.transportWork, bcListWork],
                          trivial,
                          (fun _ _ => Nat.zero_le _)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < μs'.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hworkOut, hvalidOut,
                            hcleanOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        obtain ⟨out, hsubOut, htoOut, hwfOne,
                            hworkOne, hvalidOne, hcleanOne⟩ :=
                          ih.1 hΛi (htos i hiElem)
                            (Values.WellFormed.get hwfvs.1 i hiElem)
                            (Values.AllValidLifetimes.get hvalidvs i hiElem)
                            (BC.Values.AllValidLifetimes.get hallμs' i hiTarget)
                            (hfields i (by omega)) (by
                              have hvWork :=
                                Values.transportWork_get_le vs i hiElem
                              have hτSize :=
                                BC.Values.getElem_sizeOf_lt μs' i hiTarget
                              simp only [Value.transportWork,
                                bcValueWork,
                                BC.Value.cons.sizeOf_spec] at hsize ⊢
                              omega)
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          ?_,
                          Values.AllValidLifetimes.append_one hvalidOut
                            hvalidOne,
                          ?_⟩
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert hsubsOut j hji (by omega) using 1
                            · rw [List.take_append_of_le_length (by omega)]
                            · simp only [List.get_eq_getElem]
                              exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            have htakeOut : outs.take i = outs :=
                              (List.take_eq_self_iff outs).mpr (by omega)
                            simpa [hlenOut, htakeOut,
                              List.take_append_of_le_length
                                (show i ≤ outs.length by omega)] using
                              hsubOut
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert htosOut j hji (by omega) using 1
                            simp only [List.get_eq_getElem]
                            exact congrArg Value.toBC (List.getElem_append_left (by omega))
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using htoOut
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          have htakeTargets :
                              μs'.take (i + 1) =
                                μs'.take i ++ [μs'[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiTarget]
                            rfl
                          rw [Values.transportWork_append_one,
                            htakeVs, htakeTargets,
                            Values.transportWork_append_one,
                            bcListWork_append_one]
                          omega
                        · intro Alpha hdead
                          have h1 := hcleanOut Alpha hdead
                          have h2 := hcleanOne Alpha hdead
                          have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          rw [htakeVs, Values.hardCount_append_one,
                            Values.hardCount_append_one]
                          omega
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hworkOut, hvalidOut,
                      hcleanOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : μs'.take vs.length = μs' :=
                    (List.take_eq_self_iff μs').mpr (by omega)
                  rw [htakeVs, htakeTargets] at hworkOut
                  have hbcWork := bcListWork_le_sizeOf μs'
                  have hsubs : ∀ k (hk : k < vs.length),
                      Subtype D Δ Γ Α
                        ((Λ ∪ (Value.tuple
                            (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
                          (Value.tuple (outs.take k)).loanSet)
                        vs[k] (outs[k]'(by omega)) := by
                    intro k hk
                    apply Subtype.antiLoanSet
                      (hsub := hsubsOut k hk (by omega))
                    intro ℓ hℓ
                    simp only [Finset.mem_union] at hℓ ⊢
                    rcases hℓ with (hbase | hprefix)
                    · rcases hbase with hbase | hother
                      · exact Or.inl hbase
                      · exact Or.inl (hΛ (tupleLoanSet_mono
                          (fun w hw => by
                            simp only [List.mem_append] at hw
                            rcases hw with hw | hw
                            · exact List.mem_of_mem_take hw
                            · exact List.mem_of_mem_drop hw)
                          hother))
                    · exact Or.inr hprefix
                  have hcompatOut : ∀ k (hk : k < outs.length)
                      (hk' : k < (T_d.fieldTypes n
                        (List.replicate T_d.lifetimes.length none) τs'').length),
                      CompatType D outs[k] (T_d.fieldTypes n
                        (List.replicate T_d.lifetimes.length none) τs'')[k] := by
                    intro k hk hk'
                    obtain ⟨_, ⟨_, hd', _, _, hlenμ, hcμ⟩, _⟩ :=
                      BC.Value.WellFormed.cons_iff.mp hwfτ'
                    obtain rfl := hd.unique hd'
                    have hto' : outs[k].toBC = μs'[k]'(by omega) :=
                      htosOut k (by omega) (by omega)
                    simpa only [CompatType, hto'] using (hcμ k hk' (by omega)).symm
                  refine ⟨.adt T n true none τs'' outs,
                    .adt rfl rfl (by simp) (by simp) hlenτ hargs (by simp) (by omega) (fun k hk => hsubs k hk)
                      (by simp),
                    (by
                      simp only [Value.toBC]
                      exact congrArg (BC.Value.cons T n τs'')
                        (Values.toBC_map_eq (by omega)
                          (fun k hk => htosOut k (by omega) (by omega)))),
                    ?_, ?_, ?_, ?_⟩
                  · refine ⟨⟨T_d, hd, by simp, by simp, by omega,
                      hnnlt, ?_⟩, hwfOut,
                      (BC.Value.WellFormed.cons_iff.mp hwfτ').1⟩
                    dsimp only
                    intro τf hτf
                    subst hτf
                    simp only [Option.getD_none]
                    obtain ⟨_, ⟨_, hd', _, _, hlenμ, _⟩, _⟩ :=
                      BC.Value.WellFormed.cons_iff.mp hwfτ'
                    obtain rfl := hd.unique hd'
                    exact ⟨by omega, hcompatOut, by simp⟩
                  · have h₁ := bcListWork_le_sizeOf τs''
                    simp only [Value.transportWork, bcValueWork,
                      BC.Value.cons.sizeOf_spec]
                    omega
                  · exact hvalidOut
                  · intro Alpha hdead
                    have h := hcleanOut Alpha hdead
                    simpa only [Value.hardCount, List.take_length] using h
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutLoanVisible | mutBorrow | adt | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
          | adtStruct hsource htarget hdB hlenαB hlen1 hlenτsτs'' hhdr hftypes hlenυ hfields =>
              /- `Subtype-Adt-Struct` unfolds the source ADT `T⟨ᾱ⟩⟨τ̄⟩` into the
                 constructor `Cons(T, 0, τ̄', ῡ)`. The source LLBCα value is
                 a folded `.adt T 0 false … ᾱ τ̄ vs` (via `toBC`'s folded-ADT case, whose
                 well-formedness and `𝒟[T].constructors.length = 1` pin the index
                 to `0`). Retargeting field `i` from its conversion `μ_i` to
                 `ῡ_i` runs along the composite `μ_i ≤ 𝒟[T].fieldTypes 0 ᾱ τ̄ [i]
                 ≤ ῡ_i`: the first leg is the field's `HasType` derivation (from
                 the value's well-formedness), the second is the rule's own field
                 premise. Both start at the *source* arguments, so the two legs
                 compose by `Subtype-Trans` with no variance transport; the
                 composite uses the proved `Subtype.toTransFree`
                 before the field recursion. Since the retargeted field lands at
                 `ῡ_i`, a strict subterm of the target `Cons(T, 0, τ̄', ῡ)`,
                 the target-type charge `bcValueWork` drops and no
                 derivation-size budget is needed. -/
              rename_i T _ βs τs' τs'' υs τf
              subst hsource
              subst htarget
              subst hftypes
              apply Value.toBC_cases hto
              case mutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideMutLoanStep htype (hwf.2.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanHidden =>
                  intros
                  rename_i hv htype
                  /- `toBC`'s hidden-ML case: BC sees only the loan's latest future
                     view, so whatever step BC took is absorbed by appending the
                     target type to the loan's own chain, keeping it hidden. -/
                  subst hv
                  obtain ⟨hsubV, hto', hwf', hvalid'⟩ :=
                    hideCyclicMutLoanStep htype (hwf.1 rfl) hwf hvalid hwfτ'
                      hallτ' hsubBC
                  refine ⟨_, hsubV, hto', hwf', ?_, hvalid',
                    fun _ _ => Nat.le_refl _⟩
                  simp only [Value.transportWork, bcListWork_append_one]
                  omega
              case cyclicMutLoanVisible =>
                  intros
                  rename_i hv htype
                  simp at htype
              case cyclicMutBorrow =>
                  intros
                  rename_i hv htype
                  simp at htype
              case adt =>
                  intros
                  rename_i _ nn αs τs vs hv hτ
                  subst hv
                  have hsome : ∃ lfts, αs = some lfts := by
                    cases αs with
                    | none =>
                        obtain ⟨Td, hd, hshape, _⟩ := hwf.1
                        simp at hshape
                    | some lfts => exact ⟨lfts, rfl⟩
                  obtain ⟨lfts, rfl⟩ := hsome
                  simp only [Option.getD_some] at hτ
                  injection hτ with hT hβ hτs'
                  subst hT; subst hβ; subst hτs'
                  classical
                  obtain ⟨⟨T_d, hd, hshape, hlenβ, hlenτs,
                      hnnlt, hmatch⟩, hwfvs, _⟩ := hwf
                  simp only [Option.getD_some] at hmatch
                  obtain rfl := hd.unique hdB
                  obtain rfl : nn = 0 := by rw [hlen1] at hnnlt; omega
                  obtain ⟨hlenvf, _, hhasvs⟩ := hmatch _ rfl
                  have hvalidvs : Values.AllValidLifetimes Γ' vs :=
                    hvalid.2.2
                  have hallυs : BC.Values.AllValidLifetimes Γ' υs := hallτ'
                  have hfieldSub : ∀ i (hi : i < vs.length),
                      BC.Subtype D Δ.toBC Γ Α vs[i].toBC (υs[i]'(by
                          rw [← hlenυ, ← hlenvf]; exact hi)) := by
                    intro i hi
                    have hiField :
                        i < (T_d.fieldTypes 0 βs τs').length := by
                      rw [← hlenvf]; exact hi
                    exact BC.Subtype.trans (hhasvs trivial i hi hiField)
                      (hfields i hiField).toSubtype
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          Subtype D Δ Γ Α
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          ((outs.get ⟨j, hjOut⟩).toBC = (υs.get ⟨j, by rw [← hlenυ, ← hlenvf]; omega⟩))) ∧
                        Values.WellFormed D Δ Γ Α outs true ∧
                        Values.transportWork outs ≤
                          Values.transportWork (vs.take i) +
                            bcListWork (υs.take i) ∧
                        Values.AllValidLifetimes Γ' outs ∧
                        (∀ (Alpha : Finset Lifetime),
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.hardCount Alpha outs ≤
                            Values.hardCount Alpha (vs.take i)) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial,
                          by simp [Values.transportWork, bcListWork],
                          trivial,
                          (fun _ _ => Nat.zero_le _)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiυ : i < υs.length := by
                          rw [← hlenυ, ← hlenvf]; exact hiElem
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hworkOut, hvalidOut,
                            hcleanOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        have hσsub := hfieldSub i hiElem
                        have hσwf : BC.Value.WellFormed D Δ.toBC vs[i].toBC :=
                          (Values.WellFormed.get hwfvs i hiElem).toBC
                        obtain ⟨out, hsubOut, htoOut, hwfOne,
                            hworkOne, hvalidOne, hcleanOne⟩ :=
                          ih.1 hΛi rfl
                            (Values.WellFormed.get hwfvs i hiElem)
                            (Values.AllValidLifetimes.get hvalidvs i hiElem)
                            (BC.Values.AllValidLifetimes.get hallυs i hiυ)
                            (hσsub.toTransFree hD hσwf) (by
                              have hvWork :=
                                Values.transportWork_get_le vs i hiElem
                              have hτSize :=
                                BC.Values.getElem_sizeOf_lt υs i hiυ
                              simp only [Value.transportWork,
                                bcValueWork,
                                BC.Value.cons.sizeOf_spec] at hsize ⊢
                              omega)
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          ?_,
                          Values.AllValidLifetimes.append_one hvalidOut
                            hvalidOne,
                          ?_⟩
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert hsubsOut j hji (by omega) using 1
                            · rw [List.take_append_of_le_length (by omega)]
                            · simp only [List.get_eq_getElem]
                              exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            have htakeOut : outs.take i = outs :=
                              (List.take_eq_self_iff outs).mpr (by omega)
                            simpa [hlenOut, htakeOut,
                              List.take_append_of_le_length
                                (show i ≤ outs.length by omega)] using
                              hsubOut
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert htosOut j hji (by omega) using 1
                            simp only [List.get_eq_getElem]
                            exact congrArg Value.toBC (List.getElem_append_left (by omega))
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using htoOut
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          have htakeTargets :
                              υs.take (i + 1) =
                                υs.take i ++ [υs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiυ]
                            rfl
                          rw [Values.transportWork_append_one,
                            htakeVs, htakeTargets,
                            Values.transportWork_append_one,
                            bcListWork_append_one]
                          omega
                        · intro Alpha hdead
                          have h1 := hcleanOut Alpha hdead
                          have h2 := hcleanOne Alpha hdead
                          have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          rw [htakeVs, Values.hardCount_append_one,
                            Values.hardCount_append_one]
                          omega
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hworkOut, hvalidOut,
                      hcleanOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : υs.take vs.length = υs :=
                    (List.take_eq_self_iff υs).mpr (by
                      rw [← hlenυ, ← hlenvf])
                  rw [htakeVs, htakeTargets] at hworkOut
                  have hbcWork := bcListWork_le_sizeOf υs
                  have hsubs : ∀ k (hk : k < vs.length),
                      Subtype D Δ Γ Α
                        ((Λ ∪ (Value.tuple
                            (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
                          (Value.tuple (outs.take k)).loanSet)
                        vs[k] (outs[k]'(by omega)) := by
                    intro k hk
                    apply Subtype.antiLoanSet
                      (hsub := hsubsOut k hk (by omega))
                    intro ℓ hℓ
                    simp only [Finset.mem_union] at hℓ ⊢
                    rcases hℓ with (hbase | hprefix)
                    · rcases hbase with hbase | hother
                      · exact Or.inl hbase
                      · exact Or.inl (hΛ (tupleLoanSet_mono
                          (fun w hw => by
                            simp only [List.mem_append] at hw
                            rcases hw with hw | hw
                            · exact List.mem_of_mem_take hw
                            · exact List.mem_of_mem_drop hw)
                          hother))
                    · exact Or.inr hprefix
                  have hcompatOut : ∀ k (hk : k < outs.length)
                      (hk' : k < (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) τs'').length),
                      CompatType D outs[k]
                        (T_d.fieldTypes 0 (List.replicate T_d.lifetimes.length none) τs'')[k] := by
                    intro k hk hk'
                    obtain ⟨_, ⟨_, hd', _, _, hlenμ, hcμ⟩, _⟩ :=
                      BC.Value.WellFormed.cons_iff.mp hwfτ'
                    obtain rfl := hd.unique hd'
                    have hto' : outs[k].toBC =
                        υs[k]'(by rw [← hlenυ, ← hlenvf]; omega) :=
                      htosOut k (by omega) (by omega)
                    simpa only [CompatType, hto'] using (hcμ k hk' (by omega)).symm
                  refine ⟨.adt T 0 true none τs'' outs,
                    .adt rfl rfl (by simp) (by simp) hlenτsτs'' hhdr (by simp)
                      (by omega) (fun k hk => hsubs k hk)
                      (by simp),
                    (by
                      simp only [Value.toBC]
                      exact congrArg (BC.Value.cons T 0 τs'')
                        (Values.toBC_map_eq (by omega)
                          (fun k hk => htosOut k (by omega) (by omega)))),
                    ?_, ?_, ?_, ?_⟩
                  · refine ⟨⟨T_d, hd, by simp, by simp, by omega,
                      by omega, ?_⟩,
                    hwfOut,
                    (BC.Value.WellFormed.cons_iff.mp hwfτ').1⟩
                    dsimp only
                    intro τf hτf
                    subst hτf
                    simp only [Option.getD_none]
                    exact ⟨by rw [hlenOut, hlenvf]; simp [BC.TypeDecl.fieldTypes],
                      hcompatOut, by simp⟩
                  · have h₁ := bcListWork_le_sizeOf τs''
                    simp only [Value.transportWork, bcValueWork,
                      BC.Value.cons.sizeOf_spec, Option.none.sizeOf_spec, Option.some.sizeOf_spec]
                    omega
                  · exact hvalidOut
                  · intro Alpha hdead
                    have h := hcleanOut Alpha hdead
                    simpa only [Value.hardCount, List.take_length] using h
              case shrLoanHidden =>
                  intros
                  rename_i hv htoInner htype
                  exact hiddenShrLoan hv htoInner htype
              case lit | var | tuple | mutLoanVisible | mutBorrow | cons | deadMutBorrow
                  | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow | deadShrBorrow | box | bot =>
                  intros
                  simp only [BC.Literal.Val.toType, reduceCtorEq] at *
        · intro Γ Γ' Α Λ₀ Λ v τ τs hΛ₀ hΛ hto hwf
            hvalid hallτs hseq hsize
          cases τs with
          | nil =>
              exact ⟨v, rfl, hto, hwf, by simp [bcListWork], hvalid,
                fun _ _ => Nat.le_refl _⟩
          | cons τ' τs =>
              have hwfτ : BC.Value.WellFormed D Δ.toBC τ :=
                hto ▸ hwf.toBC
              obtain ⟨v₁, hsub₁, hto₁, hwf₁, hwork₁,
                  hvalid₁, hclean₁⟩ :=
                ih.1 hΛ hto hwf hvalid
                  (hallτs τ' (by simp)) (hseq.1.toTransFree hD hwfτ) (by
                    simp only [bcListWork, List.length_cons] at hsize
                    omega)
              have hsub₁Base : Subtype D Δ Γ Α Λ₀ v v₁ :=
                hsub₁.antiLoanSet hΛ₀
              have hΛ₀Next :
                  Λ₀ ∪ v.loanSet ⊆ Λ ∪ v₁.loanSet :=
                Finset.union_subset
                  (Finset.Subset.trans hΛ₀ Finset.subset_union_left)
                  (Finset.Subset.trans hΛ Finset.subset_union_left)
              have hΛNext : v₁.loanSet ⊆ Λ ∪ v₁.loanSet :=
                Finset.subset_union_right
              obtain ⟨v_f, hrest, hto_f, hwf_f, hwork_f,
                  hvalid_f, hclean_f⟩ :=
                ih.2 hΛ₀Next hΛNext hto₁ hwf₁
                  hvalid₁ (fun t ht => hallτs t (by simp [ht])) hseq.2
                  (by
                    simp only [bcListWork, List.length_cons] at hsize
                    omega)
              exact ⟨v_f, ⟨v₁, hsub₁Base, hto₁, hrest⟩,
                hto_f, hwf_f,
                by simp only [bcListWork] at hwork_f ⊢; omega, hvalid_f,
                fun Alpha hdead =>
                  Nat.le_trans (hclean_f Alpha hdead)
                    (hclean₁ Alpha hdead)⟩
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ := hto ▸ hwf.toBC
  constructor
  · obtain ⟨v', hsub', hto', hwf', _, hvalid',
      hclean'⟩ :=
    (key (v.transportWork + bcValueWork τ' + 1)).1
      (Λ := Λ) hΛ hto hwf hvalid hallτ'
      (hsub.toTransFree hD hwfτ) (by omega)
    exact ⟨v', hsub', hto', hwf', hvalid', hclean'⟩
  · intro Λ₀ τs hΛ₀ hallτs hseq
    obtain ⟨v', hseq', hto', hwf', _, hvalid',
        hclean'⟩ :=
      (key (v.transportWork + bcListWork τs + τs.length + 1)).2
        hΛ₀ hΛ hto hwf hvalid hallτs hseq (by omega)
    exact ⟨v', hseq', hto', hwf', hvalid', hclean'⟩
/-- Transport a single BC subtyping step back to LLBCα.

    `Γ'` is the context the *result*'s lifetimes must be valid in. It is fixed
    up front so the result's `AllValidLifetimes Γ'` is available in every case;
    the intended instance is `Γ = Γ₀.killSet Alpha`, `Γ' = Γ₀`. Nothing relates
    `Γ'` to the subtyping context `Γ`: the transport is driven by the BC target
    type, so every lifetime of the result is either retained from the source or
    read off a target type, and validity in `Γ'` therefore transports for **any**
    `Γ'` in which the source and the targets are valid. The instance
    `Γ' = Γ₀.frozenOnly` is what
    `Env.ReorgInvariant.restore_cyclicMutBorrow_at` uses to obtain a *frozen*
    restored value. The transport
    recurses on the **trans-free** mirror `BC.SubtypeTF` obtained from the
    incoming `BC.Subtype` by the proved `Subtype.toTransFree`.
    The recursion uses the target-type-based
    `transportWork + bcValueWork τ'` measure. -/
private theorem transportSubtypeBackward {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hvalid : v.AllValidLifetimes Γ')
    (hto : (v.toBC = τ))
    (hallτ' : BC.Value.AllValidLifetimes Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    ∃ v', Subtype D Δ Γ Α Λ v v' ∧ (v'.toBC = τ') ∧
      v'.AllValidLifetimes Γ' := by
  obtain ⟨v', hsub', hto', _, hvalid', _⟩ :=
    (transportSubtypeBackwardCore hD hΛ hwf hvalid
      hto hallτ' hsub).1
  exact ⟨v', hsub', hto', hvalid'⟩

theorem transportSubtypeSequenceBackward {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) := by
  exact (transportSubtypeBackwardCore hD hΛ hwf hvalid
    hto (toBC_allLive (hwf.weak hD) hvalid hto) (BC.Subtype.refl' τ)).2 hΛ₀ hallτs hseq
end BorrowCheck.LLBCA

end
