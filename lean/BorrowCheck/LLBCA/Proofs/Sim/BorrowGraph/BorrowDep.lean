/-
  BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep — the *counted* borrow-dependency
  judgement and the acyclicity invariant built on it.

  The combination of supporting recursive ADTs *and* allowing to move values
  that contain loans can lead to cycles in the mutable borrow graph (there
  are also cycles in the shared borrow graph, but these don't even need
  recursive ADTs), hence the cyclic ended mutable borrows and loans. We track
  the fact that such cycles need to go through at least one dereference (that is:
  there can be cycles, but they can not create values that live on the stack and have
  an infinite size - we need this for instance for the copy judgement, to prove
  there does not exist copyable values of an infinite size).

  For instance, the following is possible: `CMB l (SL l' (Box (CML l)))`, but
  the following is not: `CMB l (SL l' (CML l))`.

  Everything here is proof-layer machinery: it is used only to state and prove
  simulation theorems, never by the definition layer.
-/
module

public import BorrowCheck.LLBCA.Proofs.Retarget
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### The counting function on LLBC^α paths

`derefCount Π` is the number of *pointer indirections* a read along `Π` crosses.

`.deref` is consumed by `Read-DerefBox` and `Read-Deref-MutableBorrow`, and
`.cycle` by `Read-CyclicMutableBorrow`, which enters the retained value of a
cyclic mutable borrow. A cyclic mutable borrow is a dead mutable borrow that
still holds its value, so entering it crosses exactly one indirection, just as
dereferencing the live borrow it came from did; `ReorgEnd-MutableBorrow-Cyclic`
turns the one into the other in place, so the two must weigh the same.

`.loan`, `.bot`, `.var` and `.field` cross no indirection: they enter a loan
wrapper, a retained bottom, a type-variable wrapper, or a field, all of which
live at the same address as their parent. -/
def PathElem.derefCount : PathElem → Nat
  | .deref => 1
  | .cycle => 1
  | .loan => 0
  | .bot => 0
  | .var => 0
  | .field _ => 0

/-- `derefCount` of a projection sequence: see `PathElem.derefCount`. -/
def PathElems.derefCount (Pi : PathElems) : Nat :=
  (Pi.map PathElem.derefCount).sum

@[simp] theorem PathElems.derefCount_nil : PathElems.derefCount [] = 0 := rfl

@[simp] theorem PathElems.derefCount_cons (e : PathElem) (Pi : PathElems) :
    PathElems.derefCount (e :: Pi) = e.derefCount + PathElems.derefCount Pi := by
  simp [PathElems.derefCount]

@[simp] theorem PathElems.derefCount_append (Pi Q : PathElems) :
    PathElems.derefCount (Pi ++ Q) =
      PathElems.derefCount Pi + PathElems.derefCount Q := by
  induction Pi with
  | nil => simp
  | cons e Pi ih => simp [ih, Nat.add_assoc]

@[simp] theorem PathElems.derefCount_bot (Pi : PathElems) :
    PathElems.derefCount (PathElem.bot :: Pi) = PathElems.derefCount Pi := by
  simp [PathElem.derefCount]

@[simp] theorem PathElems.derefCount_loan (Pi : PathElems) :
    PathElems.derefCount (PathElem.loan :: Pi) = PathElems.derefCount Pi := by
  simp [PathElem.derefCount]

/-! ### Recognisers for the two ends of a dependency edge -/

/-- The identifier and *retained value* of the mutable borrow a value is, if it
    is one. Ordinary and cyclic mutable borrows are both accepted: a cyclic
    mutable borrow is a dead mutable borrow that still holds its value, and both
    are the source of a borrow dependency.

    The identifier component agrees with `Value.mutBorrowId`
    (`Value.toMutOrCyclicBorrow_mutBorrowId`); this refinement additionally
    returns the pointee, which the dependency rules read along. -/
def Value.toMutOrCyclicBorrow : Value → Option (LoanId × Value)
  | .mutBorrow ℓ _ _ _ v_c => some (ℓ, v_c)
  | .cyclicMutBorrow ℓ _ _ _ v_c => some (ℓ, v_c)
  | _ => none

/-- The identifier of the mutable loan a value is, if it is one. Shared loans
    are deliberately excluded — they are not the far end of a mutable-borrow
    dependency — which is exactly where this differs from `Value.loanId`
    (`Value.toMutOrCyclicLoan_loanId`). -/
def Value.toMutOrCyclicLoan : Value → Option LoanId
  | .mutLoan _ ℓ _ _ _ _ => some ℓ
  | .cyclicMutLoan _ ℓ _ _ _ => some ℓ
  | _ => none

private theorem Value.toMutOrCyclicBorrow_mutBorrowId {v v_c : Value} {ℓ : LoanId}
    (h : v.toMutOrCyclicBorrow = some (ℓ, v_c)) : v.mutBorrowId = some ℓ := by
  cases v <;> simp_all [Value.toMutOrCyclicBorrow, Value.mutBorrowId]

private theorem Value.toMutOrCyclicLoan_loanId {v : Value} {ℓ : LoanId}
    (h : v.toMutOrCyclicLoan = some ℓ) : v.loanId = some ℓ := by
  cases v <;> simp_all [Value.toMutOrCyclicLoan, Value.loanId]

private theorem Value.toMutOrCyclicBorrow_mem_loans {v v_c : Value} {ℓ : LoanId}
    (h : v.toMutOrCyclicBorrow = some (ℓ, v_c)) : ℓ ∈ v.loans := by
  cases v <;> simp_all [Value.toMutOrCyclicBorrow, Value.loans]

theorem Value.toMutOrCyclicLoan_mem_loans {v : Value} {ℓ : LoanId}
    (h : v.toMutOrCyclicLoan = some ℓ) : ℓ ∈ v.loans := by
  cases v <;> simp_all [Value.toMutOrCyclicLoan, Value.loans]

/-! ### The counted borrow-dependency judgement -/

/-- One *direct* borrow-dependency edge, counted.

    `DirectBorrowDep Ω ℓ ℓ' n` says that the pointee of the mutable (or cyclic
    mutable) borrow `ℓ'` sits `n` pointer indirections below the pointee of `ℓ`,
    by a single environment read.

    Written in the repository's parameters-plus-equality-premises style; the
    transitive closure below must index its target and count, exactly as the
    pre-`4c4a1d5` `Relation.TransGen` formulation did. -/
inductive DirectBorrowDep (Ω : Env) (source target : LoanId) (n : Nat) : Prop where
  /-- BorrowDep-Borrow: the borrow `ℓ'` itself lies below the pointee of `ℓ`;
      reaching *its* pointee costs one more indirection, hence the `1 +`. -/
  | borrow : ∀ {π : Path} {P : PathElems} {v_b v v' v'_c : Value},
      EnvRead Ω π v_b →
      v_b.toMutOrCyclicBorrow = some (source, v) →
      Read v P v' →
      v'.toMutOrCyclicBorrow = some (target, v'_c) →
      n = 1 + PathElems.derefCount P →
      DirectBorrowDep Ω source target n
  /-- BorrowDep-Loan: the loan `ℓ'` lies below the pointee of `ℓ`. A mutable
      loan occupies the very slot the borrowed value returns to, so it *is* the
      pointee of `ℓ'` and there is no `1 +` here. -/
  | loan : ∀ {π : Path} {P : PathElems} {v_b v v_l : Value},
      EnvRead Ω π v_b →
      v_b.toMutOrCyclicBorrow = some (source, v) →
      Read v P v_l →
      v_l.toMutOrCyclicLoan = some target →
      n = PathElems.derefCount P →
      DirectBorrowDep Ω source target n

/-- Counted transitive borrow dependency. -/
inductive BorrowDep (Ω : Env) : LoanId → LoanId → Nat → Prop where
  | single : ∀ {ℓ ℓ' : LoanId} {n : Nat},
      DirectBorrowDep Ω ℓ ℓ' n →
      BorrowDep Ω ℓ ℓ' n
  /-- BorrowDep-Trans -/
  | trans : ∀ {ℓ ℓ'' ℓ' : LoanId} {n n₀ m : Nat},
      n = n₀ + m →
      BorrowDep Ω ℓ ℓ'' n₀ →
      BorrowDep Ω ℓ'' ℓ' m →
      BorrowDep Ω ℓ ℓ' n

private theorem DirectBorrowDep.source_mem {Ω : Env} {ℓ ℓ' : LoanId} {n : Nat}
    (h : DirectBorrowDep Ω ℓ ℓ' n) : ℓ ∈ Ω.loanSet := by
  cases h with
  | borrow hread hborrow _ _ _ =>
      exact hread.loanSet_subset
        (by simpa [Value.loanSet] using
          Value.toMutOrCyclicBorrow_mem_loans hborrow)
  | loan hread hborrow _ _ _ =>
      exact hread.loanSet_subset
        (by simpa [Value.loanSet] using
          Value.toMutOrCyclicBorrow_mem_loans hborrow)

namespace BorrowDep

/-- `BorrowDep-Loan` at its canonical count. -/
theorem loan {Ω : Env} {π : Path} {P : PathElems}
    {v_b v v_l : Value} {ℓ ℓ' : LoanId}
    (hread : EnvRead Ω π v_b)
    (hborrow : v_b.toMutOrCyclicBorrow = some (ℓ, v))
    (hinner : Read v P v_l)
    (hloan : v_l.toMutOrCyclicLoan = some ℓ') :
    BorrowDep Ω ℓ ℓ' (PathElems.derefCount P) :=
  .single (.loan hread hborrow hinner hloan rfl)

/-- `BorrowDep-Borrow` at its canonical count. -/
theorem borrow {Ω : Env} {π : Path} {P : PathElems}
    {v_b v v' v'_c : Value} {ℓ ℓ' : LoanId}
    (hread : EnvRead Ω π v_b)
    (hborrow : v_b.toMutOrCyclicBorrow = some (ℓ, v))
    (hinner : Read v P v')
    (htarget : v'.toMutOrCyclicBorrow = some (ℓ', v'_c)) :
    BorrowDep Ω ℓ ℓ' (1 + PathElems.derefCount P) :=
  .single (.borrow hread hborrow hinner htarget rfl)

/-- Transitivity at the summed count. -/
private theorem trans' {Ω : Env} {ℓ ℓ'' ℓ' : LoanId} {n m : Nat}
    (h₀ : BorrowDep Ω ℓ ℓ'' n) (h₁ : BorrowDep Ω ℓ'' ℓ' m) :
    BorrowDep Ω ℓ ℓ' (n + m) :=
  .trans rfl h₀ h₁

/-- The source of a dependency is a loan identifier of the environment. -/
private theorem source_mem {Ω : Env} {ℓ ℓ' : LoanId} {n : Nat}
    (h : BorrowDep Ω ℓ ℓ' n) : ℓ ∈ Ω.loanSet := by
  induction h with
  | single hedge => exact hedge.source_mem
  | trans _ _ _ ih _ => exact ih

/-- Transport a dependency along a map that sends every *direct* edge of `Ω'` to
    a dependency of `Ω` at the same count. -/
private theorem map_direct {Ω Ω' : Env}
    (hmap : ∀ {ℓ ℓ' : LoanId} {n : Nat},
      DirectBorrowDep Ω' ℓ ℓ' n → BorrowDep Ω ℓ ℓ' n) :
    ∀ {ℓ ℓ' : LoanId} {n : Nat}, BorrowDep Ω' ℓ ℓ' n → BorrowDep Ω ℓ ℓ' n := by
  intro ℓ ℓ' n hdep
  induction hdep with
  | single hedge => exact hmap hedge
  | trans hn _ _ ih₀ ih₁ => exact hn ▸ ih₀.trans' ih₁

end BorrowDep

/-! ### The invariant -/

/-- `Env.BorrowDepAcyclic Ω`: **every cycle of the borrow-dependency graph goes
    through at least one dereference**.

    Forbidding cycles outright would be falsified by the cyclic mutable pairs
    that `ReorgEnd-MutableBorrow-Cyclic` creates. The name records what the
    predicate says: it is acyclicity *of the zero-distance sub-graph* of
    `BorrowDep`, not of `BorrowDep` itself.

    There is no `ℓ ∈ Ω.loanSet` guard: such a guard would only serve to make the
    statement provable for identifiers absent from `Ω`, and
    `BorrowDep.source_mem` supplies that membership wherever it is wanted. -/
def Env.BorrowDepAcyclic (Ω : Env) : Prop :=
  ∀ {ℓ : LoanId} {n : Nat}, BorrowDep Ω ℓ ℓ n → 0 < n

/-- The specialisation the termination argument uses: no borrow depends on
    itself at distance zero. -/
private theorem Env.BorrowDepAcyclic.not_self_zero {Ω : Env}
    (h : Ω.BorrowDepAcyclic) {ℓ : LoanId} (hdep : BorrowDep Ω ℓ ℓ 0) : False :=
  absurd (h hdep) (by simp)

/-- The zero-distance sub-relation is transitive; with `not_self_zero` it is
    therefore a strict partial order, which is what makes a repeated jump
    target impossible in the shared-access termination measure below. -/
private theorem BorrowDep.zero_trans {Ω : Env} {ℓ ℓ'' ℓ' : LoanId}
    (h₀ : BorrowDep Ω ℓ ℓ'' 0) (h₁ : BorrowDep Ω ℓ'' ℓ' 0) :
    BorrowDep Ω ℓ ℓ' 0 :=
  .trans (by simp) h₀ h₁

/-- Monotonicity/transport of the invariant: if every direct edge of `Ω'` is
    already a dependency of `Ω` **at the same count**, then `Ω'` inherits the
    invariant from `Ω`. -/
theorem Env.BorrowDepAcyclic.of_direct_origin {Ω Ω' : Env}
    (hacyc : Ω.BorrowDepAcyclic)
    (hmap : ∀ {ℓ ℓ' : LoanId} {n : Nat},
      DirectBorrowDep Ω' ℓ ℓ' n → BorrowDep Ω ℓ ℓ' n) :
    Ω'.BorrowDepAcyclic :=
  fun hcycle => hacyc (BorrowDep.map_direct hmap hcycle)

/-! ### Excluding the degenerate self-referential borrow

`x ↦ CMB ℓ ∅ (τ_p | τ_c) (CML true ℓ ∅ τ_f [])` — a cyclic mutable borrow whose
retained value *is* its own partner cyclic mutable loan, with no dereference in
between. This configuration satisfies every other invariant and defeats every
measure that does not count indirections, so ruling it out is the first thing
`Env.BorrowDepAcyclic` is asked to do. -/

/-- Any environment that reads a cyclic mutable borrow whose retained value is
    immediately its own cyclic mutable loan exhibits a zero-distance
    self-dependency. -/
private theorem BorrowDep.of_selfLoan_nil {Ω : Env} {π : Path} {ℓ : LoanId}
    {vis : Bool} {β α : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    {τs : List BC.Value}
    (hread : EnvRead Ω π
      (.cyclicMutBorrow ℓ β τ_p τ_c (.cyclicMutLoan vis ℓ α τ_f τs))) :
    BorrowDep Ω ℓ ℓ 0 :=
  by simpa using BorrowDep.loan (P := []) hread rfl (Read.base rfl rfl) rfl

/-- `Env.BorrowDepAcyclic` rules out a cyclic mutable borrow whose retained
    value is immediately its own cyclic mutable loan. -/
private theorem Env.BorrowDepAcyclic.not_selfLoan_nil {Ω : Env}
    (hacyc : Ω.BorrowDepAcyclic) {π : Path} {ℓ : LoanId}
    {vis : Bool} {β α : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    {τs : List BC.Value}
    (hread : EnvRead Ω π
      (.cyclicMutBorrow ℓ β τ_p τ_c (.cyclicMutLoan vis ℓ α τ_f τs))) :
    False :=
  hacyc.not_self_zero (BorrowDep.of_selfLoan_nil hread)

/-- The same exclusion stated on the *pre-state* of
    `ReorgEnd-MutableBorrow-Cyclic`: a live mutable borrow whose pointee is
    immediately its own mutable loan. Firing the rule on this configuration is
    exactly what would manufacture the degenerate self-referential borrow above,
    so excluding it is what makes the invariant inherited rather than
    re-established. -/
private theorem Env.BorrowDepAcyclic.not_degenerate_selfLoan {Ω : Env}
    (hacyc : Ω.BorrowDepAcyclic) {π : Path} {ℓ : LoanId} {vis : Bool}
    {α₀ α_l : Lifetime} {α : Option Lifetime} {τ_p τ_f : BC.Value}
    {τs : List BC.Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p (.mutLoan vis ℓ α₀ α_l τ_f τs))) :
    False :=
  hacyc.not_self_zero
    (by simpa using BorrowDep.loan (P := []) hread rfl (Read.base rfl rfl) rfl)


/-! ### The termination measure for shared access through a cyclic mutable loan

This is the payoff the invariant was designed for. In
`placeEval_shared_subtype` (and in `Place.normalize_sharedBorrow`), the
alternative `SharedSubtype-MutableLoan-Dead-Left` applied to
`SharedSubtype-CyclicMutableLoan` forces `PlaceProj-CyclicMutableLoan` on the
LLBC^α side while BC consumes no access step, so the access fuel does not
shrink. Between two such jumps the proof descends only through
`SharedSubtype-Bot-Enter`, `-SharedLoan-Left`, `-VirtualMutableLoan-Skip`,
`-FakeMutableLoan-Skip`, `-DeadMutableBorrow-Skip` and `-DeadSharedBorrow-Skip`,
each of which appends a `.bot` or a `.loan` to the environment read path — and
neither counts. So every jump edge is a `BorrowDep` edge of count `0`, a
repeated jump target would give `BorrowDep Ω ℓ ℓ 0`, and
`Env.BorrowDepAcyclic` forbids it.

`Env.ZeroReach Ω V v` is the hypothesis that carries this along the recursion:
`V` is the set of cyclic mutable loans already jumped through, and every loan
still reachable from `v` without crossing an indirection is at borrow-distance
`0` from all of them. -/

/-- Every mutable or cyclic mutable loan reachable from `v` without crossing a
    dereference is at borrow-distance `0` from every identifier of `V`. -/
def Env.ZeroReach (Ω : Env) (V : Finset LoanId) (v : Value) : Prop :=
  ∀ ℓ_j ∈ V, ∀ {Q : PathElems} {w : Value} {ℓ' : LoanId},
    Read v Q w → PathElems.derefCount Q = 0 →
    w.toMutOrCyclicLoan = some ℓ' → BorrowDep Ω ℓ_j ℓ' 0

/-- The recursion starts with nothing visited. -/
theorem Env.ZeroReach.empty {Ω : Env} {v : Value} : Env.ZeroReach Ω ∅ v := by
  intro ℓ_j hmem
  exact absurd hmem (by simp)

/-- Descending through wrappers that cross no indirection preserves the
    hypothesis. This is what the `.bot`/`.loan` steps of
    `placeEval_shared_subtype` use. -/
private theorem Env.ZeroReach.read {Ω : Env} {V : Finset LoanId} {v v₀ : Value}
    {Q₀ : PathElems} (h : Env.ZeroReach Ω V v)
    (hrd : Read v Q₀ v₀) (hQ₀ : PathElems.derefCount Q₀ = 0) :
    Env.ZeroReach Ω V v₀ := by
  intro ℓ_j hmem Q w ℓ' hread hQ hloan
  exact h ℓ_j hmem (hrd.append hread) (by simp [hQ₀, hQ]) hloan

/-- Specialisation to a single uncounted path element. -/
theorem Env.ZeroReach.elem {Ω : Env} {V : Finset LoanId} {v v₀ : Value}
    {e : PathElem} (h : Env.ZeroReach Ω V v)
    (hrd : Read v [e] v₀) (he : e.derefCount = 0) :
    Env.ZeroReach Ω V v₀ :=
  h.read hrd (by simp [he])

/-- **The key decrease step.**  A jump through a cyclic mutable loan `ℓ` never
    revisits an identifier already jumped through. -/
theorem Env.ZeroReach.not_mem {Ω : Env} {V : Finset LoanId} {v : Value}
    {ℓ : LoanId} (hacyc : Ω.BorrowDepAcyclic) (h : Env.ZeroReach Ω V v)
    (hloan : v.toMutOrCyclicLoan = some ℓ) :
    ℓ ∉ V := by
  intro hmem
  exact hacyc.not_self_zero
    (h ℓ hmem (Q := []) (Read.base rfl rfl) (by simp) hloan)

/-- The hypothesis is re-established at the jump target: after entering the
    retained value `v_c` of the matching cyclic mutable borrow, `ℓ` joins the
    visited set. -/
theorem Env.ZeroReach.jump {Ω : Env} {V : Finset LoanId} {v v_b v_c : Value}
    {π_b : Path} {ℓ : LoanId} (h : Env.ZeroReach Ω V v)
    (hborrow : EnvRead Ω π_b v_b)
    (hid : v_b.toMutOrCyclicBorrow = some (ℓ, v_c))
    (hloan : v.toMutOrCyclicLoan = some ℓ) :
    Env.ZeroReach Ω (insert ℓ V) v_c := by
  intro ℓ_j hmem Q w ℓ' hread hQ hloan'
  have hstep : BorrowDep Ω ℓ ℓ' 0 := by
    have := BorrowDep.loan hborrow hid hread hloan'
    rwa [hQ] at this
  rcases Finset.mem_insert.mp hmem with rfl | hmem'
  · exact hstep
  · exact BorrowDep.zero_trans
      (h ℓ_j hmem' (Q := []) (Read.base rfl rfl) (by simp) hloan) hstep

/-- The measure itself decreases at every jump. -/
theorem Env.ZeroReach.card_lt {Ω : Env} {V : Finset LoanId} {ℓ : LoanId}
    (hsub : V ⊆ Ω.loanSet) (hmem : ℓ ∈ Ω.loanSet) (hnot : ℓ ∉ V) :
    Ω.loanSet.card - (insert ℓ V).card < Ω.loanSet.card - V.card := by
  have hcard : (insert ℓ V).card = V.card + 1 := Finset.card_insert_of_notMem hnot
  have hle : (insert ℓ V).card ≤ Ω.loanSet.card :=
    Finset.card_le_card (Finset.insert_subset hmem hsub)
  omega

/-- The visited set stays inside the environment's loan set. -/
theorem Env.ZeroReach.insert_subset {Ω : Env} {V : Finset LoanId}
    {ρ : Path} {v : Value} {ℓ : LoanId}
    (hsub : V ⊆ Ω.loanSet) (hread : EnvRead Ω ρ v)
    (hloan : v.toMutOrCyclicLoan = some ℓ) :
    insert ℓ V ⊆ Ω.loanSet :=
  Finset.insert_subset
    (hread.loanSet_subset
      (by simpa [Value.loanSet] using Value.toMutOrCyclicLoan_mem_loans hloan))
    hsub

end BorrowCheck.LLBCA

end
