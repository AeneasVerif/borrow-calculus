module

public import Mathlib.Data.Finset.Basic
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftGe LftLe)

mutual
/-- `Γ ⊢ valid(v)` — every inspected lifetime is empty or live in `Γ`.
    Bottom and unfolded constructor layout annotations are ignored. -/
@[typst "jallvalid" [true, true]]
def Value.AllValidLifetimes (Γ : BC.LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.AllValidLifetimes Γ
  | .tuple vs => Values.AllValidLifetimes Γ vs
  | .mutLoan _ _ α₀ α τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .mutBorrow _ α₀ α τ_p_0 τ_p v_cur =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧ τ_p_0.AllValidLifetimes Γ ∧
      τ_p.AllValidLifetimes Γ ∧ Value.AllValidLifetimes Γ v_cur
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c _ =>
      BC.LftLiveOpt Γ α ∧ τ_p_0.AllValidLifetimes Γ ∧ τ_p.AllValidLifetimes Γ ∧
      τ_c_0.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ
  | .virtualMutLoan α₀ α v τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧
      Value.AllValidLifetimes Γ v ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .cyclicMutLoan _ _ Α_c α τ_f τs =>
      BC.LftLiveOpt Γ α ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧
      τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .cyclicMutBorrow _ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_cur =>
      BC.LftLiveOpt Γ β ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧ τ_p_0.AllValidLifetimes Γ ∧
      τ_p.AllValidLifetimes Γ ∧ τ_c_0.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧
      Value.AllValidLifetimes Γ v_cur
  | .fakeMutLoan α v =>
      BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrLoan _ _ α v => BC.LftLiveOpt Γ α ∧ Value.AllValidLifetimes Γ v
  | .shrBorrow _ α₀ τ₀ α τ =>
      BC.LftLive Γ α₀ ∧ τ₀.AllValidLifetimes Γ ∧
      BC.LftLiveOpt Γ α ∧ τ.AllValidLifetimes Γ
  | .deadShrBorrow α τ₀ τ =>
      BC.LftLiveOpt Γ α ∧ τ₀.AllValidLifetimes Γ ∧ τ.AllValidLifetimes Γ
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧ BC.LftLive Γ β₀ ∧
        BC.LftLiveOpt Γ β ∧ τ_p.AllValidLifetimes Γ ∧ τ_f_0.AllValidLifetimes Γ ∧
        τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧ v_b.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .cyclicResBorrow _ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      BC.LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧
        τ_f_0.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      BC.LftLive Γ α₀ ∧ BC.LftLiveOpt Γ α ∧
        BC.LftLive Γ β₀ ∧ BC.LftLiveOpt Γ β ∧ v_c.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ ∧
        ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .activatedResLoan α τ_p τ_c β τ_f v_l _ =>
      BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β ∧ v_l.AllValidLifetimes Γ ∧
        τ_p.AllValidLifetimes Γ ∧ τ_c.AllValidLifetimes Γ ∧ τ_f.AllValidLifetimes Γ
  | .ghost v _ => Value.AllValidLifetimes Γ v
  | .cyclicResLoan _ _ Α_c β₀ β τ_f τs v_c =>
      BC.LftLive Γ β₀ ∧ BC.LftLive Γ β ∧ (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) ∧ v_c.AllValidLifetimes Γ ∧
        τ_f.AllValidLifetimes Γ ∧ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | .box v => Value.AllValidLifetimes Γ v
  | .adt _ _ _ none _ vs ηs =>
      Values.AllValidLifetimes Γ vs ∧ (∀ η ∈ ηs, BC.LftLive Γ η)
  | .adt _ _ _ (some αs) τs vs ηs =>
      (∀ α ∈ αs, BC.LftLiveOpt Γ α) ∧
      (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧ Values.AllValidLifetimes Γ vs ∧
      (∀ η ∈ ηs, BC.LftLive Γ η)
  | .bot none _ => True
  | .bot (some v) _ => Value.AllValidLifetimes Γ v
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      (∀ τ ∈ τs, τ.AllValidLifetimes Γ) ∧ τ_fn.AllValidLifetimes Γ ∧
        τ_fn_0.AllValidLifetimes Γ
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.AllValidLifetimes Γ ∧ τ_i_0.AllValidLifetimes Γ ∧ τ.AllValidLifetimes Γ

def Values.AllValidLifetimes (Γ : BC.LftCtx) : List Value → Prop
  | [] => True
  | v :: vs =>
      Value.AllValidLifetimes Γ v ∧ Values.AllValidLifetimes Γ vs
end

/-- The stored future views form a chain of BC extended subtypes, in the sealed
    context `Γ°`. -/
@[typst "psubtype_sequence" [true, true, true, true, true, true] false]
def subtypeSequence (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) (Α : BC.LftSet) :
    BC.Value → List BC.Value → Prop
  | _, [] => True
  | τ, τ' :: τ_seq =>
      BC.ExtSubtype D Δ.toBC Γ.seal Α .regular τ τ' ∧ subtypeSequence D Δ Γ Α τ' τ_seq

/-- A multiset of lifetimes, possibly infinite, given by the multiplicity of each lifetime
    (the budget of a chain, `doc/Proofs/llbca.typ`): a set is a multiset (each of its elements
    once), and so is a finite multiset (in particular a list `η⃗` used as a multiset). -/
structure LftMultiset where
  count : Lifetime → Nat

open Classical in
/-- A set of lifetimes as a multiset. -/
@[coe] noncomputable def LftMultiset.ofSet (s : Set Lifetime) : LftMultiset :=
  ⟨fun γ => if γ ∈ s then 1 else 0⟩

/-- A finite multiset of lifetimes as a (possibly infinite) multiset. -/
@[coe] def LftMultiset.ofMultiset (m : Multiset Lifetime) : LftMultiset :=
  ⟨fun γ => m.count γ⟩

noncomputable instance : Coe (Set Lifetime) LftMultiset := ⟨LftMultiset.ofSet⟩
instance : Coe (Multiset Lifetime) LftMultiset := ⟨LftMultiset.ofMultiset⟩

/-- The multiset inclusion `Y ⊆ Y'`: each lifetime occurs in `Y` at most as many times
    as in `Y'`. -/
instance : HasSubset LftMultiset := ⟨fun Y Y' => ∀ γ, Y.count γ ≤ Y'.count γ⟩

/-- The multiset sum `⊎_i Y_i` of a list of multisets of lifetimes. -/
@[typst "pmsum" [true] false]
def LftMultiset.sum (Ys : List LftMultiset) : LftMultiset :=
  ⟨fun γ => (Ys.map (fun Y => Y.count γ)).sum⟩

/-- The multiset sum `⊎_i Y_i` of a list of finite multisets of lifetimes (the budgets of
    the components of a positional typing, `HasTypeY`). -/
@[typst "pmsum" [true] false]
def lftBudgetSum (Ys : List (Multiset Lifetime)) : Multiset Lifetime :=
  Ys.sum

/-- The multiset sum `⊎_(j ≠ i) Y_j` of the elements of a list of finite multisets of
    lifetimes other than the `i`-th one (the budgets allotted to the siblings of the
    component `i` of a positional typing, `HasTypeY`). -/
@[typst "pmsumexcept" [true, true] false]
def lftBudgetSumExcept (Ys : List (Multiset Lifetime)) (i : Nat) : Multiset Lifetime :=
  (Ys.eraseIdx i).sum

/-- The union `⋃_k U_k` of a list of finite multisets of lifetimes used as sets (the binding
    budgets of the fields of HasType-Fold, `HasTypeY`). -/
@[typst "pmunion" [true] false]
def lftBudgetUnion (Us : List (Multiset Lifetime)) : Finset Lifetime :=
  Us.foldr (fun U X => U.toFinset ∪ X) ∅

/-- The union `⋃_j lifetimes_nl(τ_j)` of the lifetimes of a list of BC types (the type
    arguments of the target of HasType-Fold and of the folding branch of Subtype-Adt). -/
@[typst "plftsnlunion" [true] false]
def tyLftsUnion (τs : List BC.Value) : Finset Lifetime :=
  τs.foldr (fun τ X => τ.lifetimes ∪ X) ∅

/-- Extended subtyping chain `chain(𝒟, Δ, Γ, Y, Α, m, τ_a, τ_b)`: a chain
    `τ_a = τ₀ ≤ τ₁ ≤ … ≤ τₙ = τ_b` of extended subtyping steps in mode `m`, step `i` in
    `Γ[exists := Γ.exists ∪ X_i]`, which together bind each lifetime at most as many times as
    it occurs in the multiset `Y` (`⊎_i X_i ⊆ Y`: the number of steps binding `γ` is at most
    the multiplicity of `γ` in `Y`). The reference lets an LLBC^α lifetime context `Γ` stand
    for `ext(Γ)`; the Lean writes `ext(Γ)` explicitly. The Lean indexes the steps from `0`:
    step `i : Fin n` (the reference's step `i + 1`) binds `Xs i` and relates `τs i.castSucc`
    to `τs i.succ`. -/
@[typst "pxchain" [true, true, true, true, true, true, true, true]]
def Chain (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) (Y : LftMultiset)
    (Α : BC.LftSet) (m : BC.ExtSubtypeMode) (τ_a τ_b : BC.Value) : Prop :=
  ∃ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime),
    τs 0 = τ_a ∧ τs (Fin.last n) = τ_b ∧
    (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) ∧
    ∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α m
      (τs i.castSucc) (τs i.succ)

/-- The pinned relation `pin(𝒟, Δ, Γ, Α, m, τ_a, τ_b)`: for some pairwise distinct lifetimes
    `f_i` not in `Γ`, `τ_a` and `τ_b` and some `κ_i ∈ Γ.live` (not necessarily distinct),
    `τ_a` and `τ_b` are related by the
    reflexive-transitive closure of the extended subtyping steps
    `𝒟, Δ, Γ'[exists := Γ.exists ∪ X], Α, m' ⊢^∃ τ ≤ τ'` in
    `Γ' = (Γ ∪ {f⃗}) ∪ {f_i ≤ κ_i, κ_i ≤ f_i | i}`, for any set `X` (unrestricted binding:
    pinned views are type-level links through which no value is typed; the aliases `f_i` let
    a step bind a lifetime equal to one it cannot bind, e.g. after Reorg-CollapseLifetimes)
    and any mode `m'` that is `m` or, when `m = shared-exists(ρ^?)`, is `shared-exists(μ^?)`
    with `Γ ⊢ ρ^? ≤ μ^?` (a pinned step may have been taken through a longer view, as in
    SharedSubtype-Lower). As for `Chain`, the Lean writes `ext(Γ)` explicitly. The Lean
    gives the aliases as two lists `fs` and `κs` of the same length, pairs them with
    `List.zip`, and writes `Γ ∪ {f⃗}` as `Γ ∪ {f⃗, []}`. -/
@[typst "ppin" [true, true, true, true, true, true, true]]
def Pin (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) (Α : BC.LftSet)
    (m : BC.ExtSubtypeMode) (τ_a τ_b : BC.Value) : Prop :=
  ∃ (fs κs : List Lifetime), fs.length = κs.length ∧ fs.Nodup ∧
    (∀ f ∈ fs, f ∉ Γ.lifetimes ∪ τ_a.allLifetimes ∪ τ_b.allLifetimes) ∧
    (∀ κ ∈ κs, κ ∈ Γ.ctx.live) ∧
    Relation.ReflTransGen
      (fun τ τ' => ∃ (X : Finset Lifetime) (m' : BC.ExtSubtypeMode),
        (m' = m ∨ ∃ ρ μ, m = .sharedExists ρ ∧ m' = .sharedExists μ ∧ LftLe Γ.ctx ρ μ) ∧
        BC.ExtSubtype D Δ.toBC
          (((Γ.extend fs []).extendC
              ((fs.zip κs).flatMap fun p => [⟨some p.1, some p.2⟩, ⟨some p.2, some p.1⟩])).withExists
            (Γ.exists ∪ X))
          Α m' τ τ')
      τ_a τ_b

/-- `own(v)`: the hidden lifetimes held by the root of `v` (`doc/Proofs/llbca.typ`, § Basic):
    the hidden list of a constructor application, the retained list of a DMB, an ARL or a GH
    value, and the hidden lifetimes `hidden(v_c)` of the value retained by a CMB (enumerated
    with multiplicities, as the retained list of the DMB that ReorgEnd-CyclicMutableBorrow
    replaces it with); `[]` otherwise. -/
@[typst "pown" [true] false]
noncomputable def Value.own : Value → List Lifetime
  | .adt _ _ true _ _ _ ηs => ηs
  | .deadMutBorrow _ _ _ _ _ ηs => ηs
  | .activatedResLoan _ _ _ _ _ _ ηs => ηs
  | .ghost _ ηs => ηs
  | .cyclicMutBorrow _ _ _ _ _ _ _ v_c => v_c.hiddenOf.toList
  | _ => []

/-- `{α⃗^?}`: the set of the lifetimes among the optional lifetimes `α⃗^?` (`∅` contributes
    none). The generated document renders `optLftSet [α^?, β^?]` as `{α^?, β^?}`. -/
def optLftSet (αs : List (Option Lifetime)) : Finset Lifetime :=
  (αs.filterMap id).toFinset

/-- `Γ[consumed := X] ::= ⟨Γ.ctx, Γ.exists, X⟩`. -/
@[typst "lxwithconsumed" [true, true] false]
def _root_.BorrowCheck.BC.ExtLftCtx.withConsumed (Γ : BC.ExtLftCtx) (X : Finset Lifetime) :
    BC.ExtLftCtx :=
  ⟨Γ.ctx, Γ.exists, X⟩

/-- Shared subtyping from an LLBC^α value to a BC type, `𝒟, Δ, Γ, m ⊢ v ⊑^& τ`, where
    `m ∈ {shared-strict, shared-exists(ρ^?)}` is a shared mode of BC extended
    subtyping. This judgement is fully environment-free: live mutable/shared borrows
    use their stored initial lifetime/type views, and dead and cyclic mutable/shared
    borrows their retained lifetime and pinned initial type views, so no rule looks
    up a matching loan. The BC premises use extended subtyping in `ext(Γ)`, and the
    modes evolve as in extended subtyping: the `-Exists` and `-View` rules and
    SharedSubtype-Lower are the additional rules of `shared-exists(ρ^?)`;
    SharedSubtype-Lower states that a view through a shared borrow also holds through a
    shorter one, and SharedSubtype-ReservedLoan-Exists likewise checks the content of a
    reserved loan through a view of some longer lifetime `μ^?` while its loan premises use
    `ρ^?`. -/
@[rules "Shared subtyping from LLBCα values to BC types", "SharedSubtype",
  typst "jsharedtypem" [true, true, true, true, true, true]]
inductive SharedSubtypeVT :
    BC.DeclCtx → TyVarCtx → LftCtx → BC.ExtSubtypeMode → Value → BC.Value → Prop where
  /-- SharedSubtype-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {v : Value} {τ : BC.Value}
      {transparent : Bool} {lit : BC.Literal.Val} {τ_lit : BC.Literal.Ty},
      v = .lit none ⟨transparent, lit⟩ →
      τ = .lit τ_lit →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.lit (.val lit)) (.lit τ_lit) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Var -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {v : Value} {τ : BC.Value} {name : String} {v_inner : Value},
      v = .var name v_inner →
      τ = .var name →
      Δ.Contains name →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      SharedSubtypeVT D Δ Γ m.strict v_c τ'_c →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-MutableBorrow-Exists -/
  | mutBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {ρ : Option Lifetime} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {γ β : Option Lifetime} {τ_p_0 τ_p τ''_p τ''_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ (some α₀) γ →
      LftGe Γ (some α₀) β →
      BC.Compat D τ_p_0 τ''_p →
      SharedSubtypeVT D Δ Γ (BC.ExtSubtypeMode.cross Γ m γ) v_c τ''_c →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutBorrow γ τ''_p τ''_c) (.mutBorrow β τ'_p τ'_c) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-CyclicMutableBorrow-Exists -/
  | cyclicMutBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime}
      {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      Pin D Δ (.ext Γ) ∅ m
        (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value}
      {ηs : List Lifetime},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-DeadMutableBorrow-Exists -/
  | deadMutBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime}
      {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value}
      {ηs : List Lifetime},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      Pin D Δ (.ext Γ) ∅ m
        (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-SharedBorrow (uses the borrow's stored initial view `τ₀`, not a
      loan lookup). -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ_b τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow (some α₀) τ₀) (.shrBorrow β τ') →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ₀ τ_b τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow α τ₀) (.shrBorrow β τ') →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-MutableLoan-Exists -/
  | mutLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime}
      {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-VirtualMutableLoan-Exists -/
  | virtualMutLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime}
      {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_seq →
      /- Unlike `SharedSubtype-MutableLoan` there is no lower bound on `β`: that
         rule anchors at the loan's *initial* lifetime `α₀`, and a cyclic loan's
         `α₀` is the lifetime of a borrow that has already ended. A dead
         lifetime is below everything, so `α₀ ≤ β` would hold for every `β`.
         Anchoring at the *current* `α` instead would be unsound in the other
         direction: `Subtype-CyclicMutableLoan` raises it, which would shrink the
         admissible shared views. -/
      τ_view ∈ τ_f :: τ_seq →
      Pin D Δ (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeVT D Δ Γ m.strict v_inner τ' →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-FakeMutableLoan-Exists -/
  | fakeMutLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime}
      {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      SharedSubtypeVT D Δ Γ .sharedStrict v_inner τ' →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-VirtualMutableLoan-Skip -/
  | virtualMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime} {v_inner : Value}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      SharedSubtypeVT D Δ Γ m v_inner τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-FakeMutableLoan-Skip -/
  | fakeMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {v_inner : Value},
      v = .fakeMutLoan α v_inner →
      SharedSubtypeVT D Δ Γ m v_inner τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-SharedLoan (the lifetimes of the shared loans are unconstrained) -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
      {v_inner : Value}
      {τ' : BC.Value},
      v = .shrLoan vis ℓ α v_inner →
      τ = .shrLoan β τ' →
      SharedSubtypeVT D Δ Γ m v_inner τ' →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ReservedBorrow -/
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value}
      {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Value} {τs : List BC.Value}
      {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      LftLe Γ (some α₀) α' → LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_f τ_f_0 →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resBorrow α' τ_view β' τ'_f) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ReservedBorrow-Exists -/
  | resBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {ρ : Option Lifetime}
      {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Value} {τs : List BC.Value}
      {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      m = .sharedExists ρ →
      LftLe Γ ρ α' → LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.Compat D τ_f_0 τ'_f →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resBorrow α' τ_view β' τ'_f) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-CyclicReservedBorrow -/
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value}
      {τs : List BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {β' : Option Lifetime},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β' τ'_f τ'_c →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_f τ_f_0 →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_view τ'_c →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-CyclicReservedBorrow-Exists -/
  | cyclicResBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {ρ : Option Lifetime}
      {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value}
      {τs : List BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {β' : Option Lifetime},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β' τ'_f τ'_c →
      m = .sharedExists ρ →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      BC.Compat D τ_f_0 τ'_f →
      Pin D Δ (.ext Γ) ∅ m
        (.mutBorrow (some β₀) τ_f_0 τ_view) (.mutBorrow β' τ'_f τ'_c) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ActivatedReservedBorrow -/
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v v_b : Value} {τ τ_p τ'_p τ_f τ'_f : BC.Value}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      τ = .resBorrow α' τ'_p β' τ'_f →
      SharedSubtypeVT D Δ Γ m v_b (.mutBorrow β' τ'_f τ'_p) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ActivatedReservedBorrow-Skip -/
  | activatedResBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v v_b : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      SharedSubtypeVT D Δ Γ m v_b τ → SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ReservedBorrow-Right -/
  | resBorrowRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      SharedSubtypeVT D Δ Γ m v (.mutBorrow β τ_f τ_p) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ReservedLoan -/
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v v_c : Value}
      {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Value} {τs : List BC.Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      LftGe Γ (some α₀) α' → LftLe Γ (some β₀) β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeVT D Δ Γ m.strict v_c τ'_c →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α' τ'_p τ'_c β' τ_view) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ReservedLoan-Exists -/
  | resLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v v_c : Value} {ρ : Option Lifetime}
      {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Value} {τs : List BC.Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime} {μ : Option Lifetime},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      m = .sharedExists ρ → LftLe Γ ρ μ →
      LftGe Γ (some α₀) α' → LftLe Γ ρ β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeVT D Δ Γ (BC.ExtSubtypeMode.cross Γ (.sharedExists μ) α') v_c τ'_c →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α' τ'_p τ'_c β' τ_view) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-CyclicReservedLoan -/
  | cyclicResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v v_c : Value} {τ τ_f τ_view : BC.Value} {τs : List BC.Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      LftLe Γ (some β₀) β' → τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β' τ_view) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-CyclicReservedLoan-Exists -/
  | cyclicResLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v v_c : Value} {ρ : Option Lifetime}
      {τ τ_f τ_view : BC.Value} {τs : List BC.Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      m = .sharedExists ρ →
      LftLe Γ ρ β' → τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β' τ_view) τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ActivatedReservedLoan -/
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v v_l : Value} {τ τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime} {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      τ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftDead Γ α' →
      BC.Compat D τ_p τ'_p →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_c τ'_c →
      SharedSubtypeVT D Δ Γ m v_l (.mutLoan β' τ'_f) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ActivatedReservedLoan-Skip -/
  | activatedResLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v v_l : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime}
      {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      SharedSubtypeVT D Δ Γ m v_l τ → SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Ghost -/
  | ghost : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v v₀ : Value} {τ : BC.Value} {ηs : List Lifetime},
      v = .ghost v₀ ηs →
      SharedSubtypeVT D Δ Γ m v₀ τ → SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ReservedLoan-Dead-Right -/
  | resLoanDeadRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      SharedSubtypeVT D Δ Γ m v (.mutLoan β τ_f) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ' : BC.Value},
      v = .box v_inner →
      τ = .box τ' →
      SharedSubtypeVT D Δ Γ m v_inner τ' →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {vs : List Value} {τs : List BC.Value},
      v = .tuple vs →
      τ = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length),
        SharedSubtypeVT D Δ Γ m vs[i] τs[i]) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-FnPtr: the pinned initial visible type `τ_fn,0` of the
      pointer, which subtyping does not change, is compared with the BC extended
      subtyping judgement. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ' : BC.Value}
      {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
      {n : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ'_out : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      τ' = .fnPtr n C' τs' τ'_out →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_fn_0 τ' →
      SharedSubtypeVT D Δ Γ m v τ'
  /-- SharedSubtype-Bot-Bot -/
  | botBot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat D τ₀ τ_b →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Bot-Enter -/
  | botEnter : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ₀ : BC.Value},
      v = .bot (some v_inner) τ₀ →
      SharedSubtypeVT D Δ Γ m v_inner τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Bot -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {τ_b : BC.Value},
      τ = .bot τ_b →
      CompatType D v τ_b →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-SharedLoan-Left -/
  | shrLoanLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v_inner : Value},
      v = .shrLoan vis ℓ α v_inner →
      SharedSubtypeVT D Δ Γ m v_inner τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ' : BC.Value},
      τ = .mutLoan α τ' →
      SharedSubtypeVT D Δ (Γ.kill α) .sharedStrict v τ' →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-SharedLoan-Right (no dead premise) -/
  | shrLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ' : BC.Value},
      τ = .shrLoan α τ' →
      SharedSubtypeVT D Δ Γ m v τ' →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-MutableLoan-Right-Exists -/
  | mutLoanRightExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime}
      {α : Option Lifetime} {τ₁ τ' : BC.Value},
      τ = .mutLoan α τ' →
      m = .sharedExists ρ →
      SharedSubtypeVT D Δ Γ m v τ₁ →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ₁ (.mutLoan α τ') →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-ReservedBorrow-Right-Exists -/
  | resBorrowRightExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ : Option Lifetime}
      {α β : Option Lifetime} {τ₁ τ_p τ_f : BC.Value},
      τ = .resBorrow α τ_p β τ_f →
      m = .sharedExists ρ →
      SharedSubtypeVT D Δ Γ m v τ₁ →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ₁ (.resBorrow α τ_p β τ_f) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Lower: a view through a shared borrow also holds through a shorter
      one. -/
  | lower : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {ρ ρ' : Option Lifetime},
      m = .sharedExists ρ' →
      LftLe Γ ρ' ρ →
      SharedSubtypeVT D Δ Γ (.sharedExists ρ) v τ →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Adt: every field value must be below the declared field
      type instantiated at the *target* arguments, the existential lifetimes of
      the constructor being instantiated with the hidden lifetimes `η⃗` of the
      value, and the two argument vectors must be compatible. In the mode
      `shared-exists(ρ^?)`, every hidden lifetime `η_l` must outlive `ρ^?`.

      The compatibility premise replaces a subtyping header: it is exactly
      "the arguments have the same shape" (`BC.Compat_iff_shape`), which is what
      `CompatType` at an ADT target demands, yet being symmetric it survives
      `Subtype-Adt` moving the value's arguments -- an ordering premise does
      not. Without it the rule is vacuous at a nullary constructor, where
      `fieldTypes` is empty for *every* instantiation. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {v : Value} {τ : BC.Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {αs' : List (Option Lifetime)} {τs' τf : List BC.Value}
      {vs : List Value} {ηs : List Lifetime},
      v = .adt T n cons αs? τs vs ηs →
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      ηs.length = (T_d.ctorExists n).length →
      (∀ ρ, m = .sharedExists ρ → ∀ l (hl : l < ηs.length), LftGe Γ (some ηs[l]) ρ) →
      T_d.fieldTypes n αs' τs' (ηs.map some) = τf →
      (hlen : vs.length = τf.length) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length),
        SharedSubtypeVT D Δ Γ m vs[k] τf[k]) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Adt-View: as `SharedSubtype-Adt`, the existential lifetimes of
      the constructor being instantiated with `ρ^?`, in the mode
      `shared-exists(ρ^?)`. -/
  | adtView : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {v : Value} {τ : BC.Value} {ρ : Option Lifetime} {T : String} {T_d : BC.TypeDecl}
      {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {αs' : List (Option Lifetime)} {τs' τf : List BC.Value}
      {vs : List Value} {ηs : List Lifetime},
      v = .adt T n cons αs? τs vs ηs →
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      m = .sharedExists ρ →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ) = τf →
      (hlen : vs.length = τf.length) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length),
        SharedSubtypeVT D Δ Γ m vs[k] τf[k]) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Cons: as for `SharedSubtype-Adt`, the two argument vectors are
      related by compatibility rather than by shared subtyping. Everything that
      consumes this premise needs only compatibility out of it, and being
      symmetric it survives `Subtype-Adt` moving the value's arguments -- which
      an ordering premise does not. -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {v : Value} {τ : BC.Value} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {vs : List Value} {ηs : List Lifetime} {μs : List BC.Value},
      v = .adt T n cons αs? τs vs ηs →
      τ = .cons T n τs' μs →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVT D Δ Γ m vs[k] μs[k]) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-Symbolic-Elim -/
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {v : Value} {τ : BC.Value} {s : SymbolId} {vis : Bool}
      {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .lit τ_lit →
      SharedSubtypeVT D Δ Γ m (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-SymbolicSubtype -/
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {v : Value} {τ : BC.Value} {s : SymbolId} {vis : Bool}
      {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      v = .lit (some (s, vis)) v_lit →
      τ = .symbolic s τ_lit →
      SharedSubtypeVT D Δ Γ m (.lit none v_lit) (.lit τ_lit) →
      SharedSubtypeVT D Δ Γ m v τ
  /-- SharedSubtype-IfThenElse-True -/
  | ifThenElseTrue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      source = .ifThenElse s true v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      SharedSubtypeVT D Δ Γ m v τ'₀ →
      Pin D Δ (.ext Γ) ∅ m τ_i_0 τ'₁ →
      SharedSubtypeVT D Δ Γ m source target
  /-- SharedSubtype-IfThenElse-False -/
  | ifThenElseFalse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {source v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      source = .ifThenElse s false v τ_i_0 τ →
      target = .ifThenElse s τ'₀ τ'₁ →
      Pin D Δ (.ext Γ) ∅ m τ_i_0 τ'₀ →
      SharedSubtypeVT D Δ Γ m v τ'₁ →
      SharedSubtypeVT D Δ Γ m source target

/-- Loan set used at step `i` of `subtypedValSequence`.
    This explicit form lets the inductive subtyping rule state the
    same accumulating-freshness condition without a forward reference. -/
def accumulatedLoanSet (Λ : Finset LoanId) (vs : List Value)
    (i : Nat) : Finset LoanId :=
  (vs.take i).foldl (fun loans v => loans ∪ v.loanSet) Λ

/-- `chain_forget(𝒟, Δ, Γ, μ^?, Α, U, inside, τ)` (`doc/Proofs/llbca.typ`, § Basic): the leaves
    of LLBC^α forgettability check BC forgettability of their image after a chain, both binding
    lifetimes paid from the binding budget `U` (as in HasType-Tail and HasType-Bot):
    `∃ Y₁, X, τ'. Y₁ ⊎ X ⊆ U ∧ (Y₁ ⊎ X) ∩ Γ.consumed = ∅ ∧ chain(Γ, Y₁, Α, regular, τ, τ') ∧
    𝒟, Δ, Γ[exists := Γ.exists ∪ X], μ^?, Α ⊢^∃_inside τ' ≤ ⊥`. -/
@[typst "pchainforget" [true, true, true, true, true, true, true, true] false]
def chainForget (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) (μ : Option Lifetime)
    (Α : BC.LftSet) (U : Multiset Lifetime) (inside : Bool) (τ : BC.Value) : Prop :=
  ∃ (Y₁ : Multiset Lifetime) (X : Finset Lifetime) (τ' : BC.Value),
    Y₁ + X.val ≤ U ∧ (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅ ∧
    Chain D Δ Γ Y₁ Α .regular τ τ' ∧
    BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) μ Α inside τ'

/-- Forgettability of an LLBC^α value, `𝒟, Δ, Γ, μ^?, Α, Y, U ⊢_inside v ≤ ⊥`, where `Γ` is
    an extended lifetime context. The structural judgement is implied by BC extended
    forgettability of a chain from the image (the converse does not hold): `inside` records whether the current position is inside a mutable
    borrow, `μ^?` is the lifetime of the innermost mutable borrow being forgotten
    (forgetting an ADT value, its hidden lifetimes, and the lifetimes `γ⃗` that a constructor
    application binds from the binding budget, may be assumed to outlive `μ^?`,
    Forgettable-Adt, as in ExtForgettable-Cons-Exists), and `Α` is the same set of enclosing target-side shared-loan
    lifetimes that subtyping carries. As in the positional typing `HasTypeY`, the multiset
    `Y` is the budget funding the hidden lifetimes of `v` and `U ⊆ Y` the binding budget its
    chains (and the chains of `chainForget` at the leaves) may bind, both split between the
    parts of a value (Forgettable-Tuple, Forgettable-Adt); unlike `HasTypeY`, a part does not
    see its siblings' binding budgets as consumed (consumed lifetimes come only from the
    context). The fields of folded ADT values are funded as roots (budget
    `hidden(·)`) and checked with nothing consumed. The budgets are finite multisets
    (`Multiset Lifetime`), so that the support of a budget is a finite set. It has no environment
    parameter and performs no loan lookup. `Forgettable` abbreviates the judgement at `U = Y`.

    Unlike BC forgettability, the index is not inert at `inside = true`: although the first
    disjunct of `Forgettable-SharedLoan` always fires there, the chains of the leaf premises
    `chain_forget` are at `Α` and may hide shared loans below a lifetime of `Α` (inside the
    contents of mutable borrows of the image too), which a chain at another index cannot
    (`Forgettable.change_alpha_core`). -/
@[rules "LLBCα forgettability rules", "Forgettable",
  typst "jforgetvyu" [true, true, true, true, true, true, true, true, true]]
inductive ForgettableU :
    BC.DeclCtx → TyVarCtx → BC.ExtLftCtx → Option Lifetime → BC.LftSet → Multiset Lifetime →
      Multiset Lifetime → Bool → Value → Prop where
  /-- Forgettable-Var -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
      {inside : Bool} {v v_inner : Value} {name : String},
      v = .var name v_inner →
      TyVarForget Δ name →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v : Value} {q : Option (SymbolId × Bool)} {lv : Literal},
      v = .lit q lv →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime},
      v = .deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c ηs →
      Γ.NotForbidden β →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v : Value} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan vis ℓ β₀ β τ_f τ_seq →
      chainForget D Δ Γ μ Α U inside
        (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c β τ_f τ_seq →
      chainForget D Δ Γ μ Α U inside
        (.mutLoan β (latestFuture τ_f τ_seq)) →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-CyclicMutableBorrow: a cyclic mutable borrow is a dead borrow
      that still holds its value `v_c`, which is checked with LLBCα forgettability (as
      Forgettable-ReservedLoan does for its content), funded by the content's hidden
      lifetimes on top of the node's budgets, as its typing does (`own(v)`). -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {Y₁ : Multiset Lifetime},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      Y₁ ≤ U →
      Y₁.toFinset ∩ Γ.consumed = ∅ →
      Chain D Δ Γ Y₁ ∅ .regular τ_c τ_p →
      ForgettableU D Δ Γ α Α_c (v_c.hiddenOf + Y) (v_c.hiddenOf + U) true v_c →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v v_inner : Value} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan β₀ β v_inner τ_f τ_seq →
      chainForget D Δ Γ μ Α U inside
        (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      ForgettableU D Δ Γ μ Α Y U inside v_inner →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-FakeMutableLoan -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v v_inner : Value} {β : Option Lifetime},
      v = .fakeMutLoan β v_inner →
      (inside = true ∨ LftDead Γ.ctx β) →
      ForgettableU D Δ Γ μ Α Y U inside v_inner →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-SharedLoan.

      Only a *visible* shared loan carries the loan obligation: BC does not see a
      hidden one at all (`ToBc-SharedLoan-Hidden`), so forgetting it is exactly
      forgetting its content. -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v v_inner : Value} {vis : Bool} {ℓ : LoanId} {β : Option Lifetime},
      v = .shrLoan vis ℓ β v_inner →
      (vis = true → inside = true ∨ LftDead Γ.ctx β ∨ ∃ γ ∈ Α, LftLe Γ.ctx β γ) →
      ForgettableU D Δ Γ μ (if vis = true then insert β Α else Α) Y U inside v_inner →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v : Value} {ℓ : LoanId} {β₀ : Lifetime} {τ₀ : BC.Value}
      {β : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ β₀ τ₀ β τ →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ₀ τ : BC.Value},
      v = .deadShrBorrow β τ₀ τ →
      ForgettableU D Δ Γ μ Α Y U inside v
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside res : Bool} {v : Value} {ℓ : LoanId}
      {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      (res = true →
        chainForget D Δ Γ μ Α U inside (.resBorrow (some α) (latestFuture τ_p τs) β τ_f)) →
      (res = false →
        chainForget D Δ Γ μ Α U inside (.mutBorrow β τ_f (latestFuture τ_p τs))) →
      ForgettableU D Δ Γ μ Α Y U inside v
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      chainForget D Δ Γ μ Α U inside (.resBorrow α τ_p β τ_f) →
      ForgettableU D Δ Γ μ Α Y U inside v_b →
      ForgettableU D Δ Γ μ Α Y U inside v
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      chainForget D Δ Γ μ Α U inside (.mutBorrow β τ_f (latestFuture τ_p τs)) →
      ForgettableU D Δ Γ μ Α Y U inside v
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v v_c : Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value} {τs : List BC.Value} {Y₁ : Multiset Lifetime},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      Y₁ ≤ U →
      Y₁.toFinset ∩ Γ.consumed = ∅ →
      Chain D Δ (Γ.kill α) Y₁ ∅ .regular v_c.toBC τ_p →
      (Γ.kill α).NoForbidden v_c.toBC →
      ForgettableU D Δ Γ α (BC.LftSet.filterLe Γ.ctx (some α₀) Α) Y U true v_c →
      chainForget D Δ Γ μ Α U inside
        (.mutLoan β (latestFuture τ_f τs)) →
      ForgettableU D Δ Γ μ Α Y U inside v
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v v_l : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      Γ.NotForbidden α →
      chainForget D Δ Γ μ Α U inside (.mutLoan β τ_f) →
      ForgettableU D Δ Γ μ Α Y U inside v_l →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-Ghost -/
  | ghost : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v v₀ : Value} {ηs : List Lifetime},
      v = .ghost v₀ ηs →
      ForgettableU D Δ Γ μ Α Y U inside v₀ →
      ForgettableU D Δ Γ μ Α Y U inside v
  | cyclicResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
      {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v v_c : Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      chainForget D Δ Γ μ Α U inside (.mutLoan (some β) (latestFuture τ_f τs)) →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v v_inner : Value},
      v = .box v_inner →
      ForgettableU D Δ Γ μ Α Y U true v_inner →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-Bottom -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v : Value} {v_inner : Option Value} {τ : BC.Value},
      v = .bot v_inner τ →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-FnPtr -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v : Value} {f : String} {τs : List BC.Value}
      {τ_fn τ_fn_0 : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v : Value} {vs : List Value} {Ys Us : List (Multiset Lifetime)},
      v = .tuple vs →
      (hlenY : Ys.length = vs.length) →
      lftBudgetSum Ys ≤ Y →
      (∀ i (hi : i < vs.length) (hi' : i < Ys.length), vs[i].hiddenOf ≤ Ys[i]) →
      (hlenU : Us.length = vs.length) →
      lftBudgetSum Us ≤ U →
      (∀ i (hi : i < Us.length) (hi' : i < Ys.length), Us[i] ≤ Ys[i]) →
      (∀ i (hi : i < vs.length) (hi' : i < Ys.length) (hi'' : i < Us.length),
        ForgettableU D Δ Γ μ Α Ys[i] Us[i] inside vs[i]) →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-MutableBorrow: the structural counterpart of the canonical BC rule. -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {Y₁ : Multiset Lifetime},
      v = .mutBorrow ℓ β₀ β τ_p_0 τ_p v_c →
      Y₁ ≤ U →
      Y₁.toFinset ∩ Γ.consumed = ∅ →
      Chain D Δ (Γ.kill β) Y₁ ∅ .regular v_c.toBC τ_p →
      (Γ.kill β).NoForbidden v_c.toBC →
      ForgettableU D Δ Γ β (BC.LftSet.filterLe Γ.ctx (some β₀) Α) Y U true v_c →
      ForgettableU D Δ Γ μ Α Y U inside v
  /-- Forgettable-Adt: at `cons = true` the constructor application may bind lifetimes `γ⃗`
      from the binding budget, which may be assumed to outlive `μ^?`, as in
      ExtForgettable-Cons-Exists. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
      {v : Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {vs : List Value} {ηs : List Lifetime} {γs : List Lifetime} {Γ' : BC.ExtLftCtx}
      {Ys Us : List (Multiset Lifetime)},
      v = .adt T n cons αs? τs vs ηs →
      D.HasTypeDecl T T_d →
      /- The type arguments carry the declared arity, the value names its
         constructor, and the fields have the declared layout -- the same facts
         `Value.WellFormed` records for an ADT value. Whichever of
         `BC.Forgettable-Adt` and `BC.Forgettable-Cons` the converted value
         meets, these are the premises it needs. -/
      (cons = true ↔ αs? = none) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (hn : n < T_d.constructors.length) →
      (hlenvs : vs.length = (T_d.ctor n).fields.length) →
      -- guarded to match `Value.toBC` exactly: since the value names its
      -- constructor it converts to `BC.Value.cons` precisely when it is seen as
      -- a constructor application, in which case `BC.Forgettable-Cons` applies
      -- and its remaining premises are the ones above; otherwise it converts to
      -- the folded `BC.Value.adt` and must satisfy `BC.Forgettable-Adt` outright
      (cons = false →
        ∃ αs, αs? = some αs ∧ T_d.lifetimes.length = αs.length ∧
          chainForget D Δ Γ μ Α U inside (.adt T (αs.map BC.LftVar.ofOpt) τs)) →
      (cons = false → γs = []) →
      (γs ≠ [] → γs.length = (T_d.ctorExists n).length ∧ γs.Nodup) →
      γs.toFinset ∩ Γ.consumed = ∅ →
      Γ' = Γ.extendC (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs) →
      (hlenY : Ys.length = vs.length) →
      (hlenU : Us.length = vs.length) →
      (cons = true → lftBudgetSum Ys ≤ Y ∧ (γs : Multiset Lifetime) + lftBudgetSum Us ≤ U ∧
        ∀ k (hk : k < vs.length) (hk' : k < Ys.length), vs[k].hiddenOf ≤ Ys[k]) →
      (cons = false → ∀ k (hk : k < vs.length) (hk' : k < Ys.length),
        Ys[k] = vs[k].hiddenOf) →
      (∀ k (hk : k < Us.length) (hk' : k < Ys.length), Us[k] ≤ Ys[k]) →
      (∀ k (hk : k < vs.length) (hk' : k < Ys.length) (hk'' : k < Us.length),
        ForgettableU D Δ (Γ'.withConsumed (if cons then Γ'.consumed else ∅)) μ Α
          Ys[k] Us[k] inside vs[k]) →
      ForgettableU D Δ Γ μ Α Y U inside v
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
      {inside : Bool} {source v : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      ForgettableU D Δ Γ μ Α Y U inside v →
      chainForget D Δ Γ μ Α U inside τ →
      ForgettableU D Δ Γ μ Α Y U inside source

/-- `𝒟, Δ, Γ, μ^?, Α, Y ⊢_inside v ≤ ⊥ ::= 𝒟, Δ, Γ, μ^?, Α, Y, Y ⊢_inside v ≤ ⊥`: forgettability
    with the budget `Y` as binding budget. -/
@[typst "jforgetvy" [true, true, true, true, true, true, true, true], typstFold]
abbrev Forgettable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) (μ : Option Lifetime)
    (Α : BC.LftSet) (Y : Multiset Lifetime) (inside : Bool) (v : Value) : Prop :=
  ForgettableU D Δ Γ μ Α Y Y inside v

/-- `𝒟, Δ, Γ, Α ⊢_inside v ≤ ⊥ ::= 𝒟, Δ, Γ, ∅, Α, hidden(v) ⊢_inside v ≤ ⊥`: forgettability
    of an LLBC^α value without an enclosing mutable borrow being forgotten, its chains
    binding the value's own hidden lifetimes. -/
@[typst "jforgetv" [true, true, true, true, true, true], typstFold]
abbrev Forgettable₀ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) (Α : BC.LftSet)
    (inside : Bool) (v : Value) : Prop :=
  Forgettable D Δ Γ none Α v.hiddenOf inside v

/-- `bindable(v)` (`doc/Proofs/llbca.typ`, § Basic): the list that HasType-Tail may bind at
    `v`, defined only at a dead mutable borrow or an activated reserved loan (whose image does
    not depend on the values it contains), where it is the list that `v` holds.
    `Value.Bindable v ηs` states that `bindable(v)` is defined and is `ηs`: one constructor per
    reference equation, and none at the other values, where `bindable(v)` is undefined. -/
@[rules "Lists that HasType-Tail may bind", "Bindable",
  typst "pbindableeq" [true, true] false]
inductive Value.Bindable (v : Value) (ηs : List Lifetime) : Prop where
  | deadMutBorrow : ∀ {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      Value.Bindable v ηs
  | activatedResLoan : ∀ {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {v_l : Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      Value.Bindable v ηs

/-- Positional typing of an LLBC^α value as a BC type, `𝒟, Δ, Γ, Α, Y, U ⊢ v ≤ τ`
    (`doc/Proofs/llbca.typ`, § Basic): `Γ` is an extended lifetime context, the multiset `Y`
    is the budget funding the hidden lifetimes of `v`, and the multiset `U ⊆ Y` is the binding
    budget, the lifetimes the derivation may bind. A part of the value binds only lifetimes
    hidden in its own subtree or left unused by its ancestors, never those of a sibling. A
    typing binds a lifetime only where LLBC^α subtyping can bind it on the value itself:
    HasType-Fold folds a constructor application with its own hidden list, in order;
    HasType-Tail binds lifetimes of the binding budget by a chain only at a dead mutable
    borrow or an activated reserved loan, from the list it holds (`Value.Bindable`);
    HasType-CyclicMutableBorrow relates the current type of a cyclic mutable borrow to the
    type of its content; and HasType-Bot binds by a chain followed by forgettability, both
    within the hidden lifetimes of the value (forgettability is checked with nothing
    consumed). Tuples and constructor applications split and fund the
    budgets as in Forgettable-Tuple and Forgettable-Adt, and, unlike them, each component
    sees the binding budgets allotted to its siblings as consumed (a
    multiset used as a set stands for its support, `Multiset.toFinset`); the fields of a
    constructor application see its list as consumed unless HasType-Fold binds it. The Lean budgets are
    finite multisets (`Multiset Lifetime`) so that this consumed set is a finite set; the root
    budgets `hidden(v)` of `HasType` are finite. -/
@[rules "Positional typing of LLBCα values", "HasType",
  typst "jhastypey" [true, true, true, true, true, true, true, true]]
inductive HasTypeY :
    BC.DeclCtx → TyVarCtx → BC.ExtLftCtx → BC.LftSet → Multiset Lifetime → Multiset Lifetime →
      Value → BC.Value → Prop where
  /-- HasType-Exact -/
  | exact : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {v : Value} {target : BC.Value},
      target = v.toBC →
      v.hiddenOf - (v.own : Multiset Lifetime) ≤ Y →
      Γ.NoForbidden v.toBC →
      HasTypeY D Δ Γ Α Y U v target
  /-- HasType-Tail -/
  | tail : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y₁ U₁ Y₂ : Multiset Lifetime} {v : Value} {τ τ' : BC.Value},
      HasTypeY D Δ Γ Α Y₁ U₁ v τ →
      Chain D Δ Γ Y₂ Α .regular τ τ' →
      Y₁ + Y₂ ≤ Y →
      U₁ + Y₂ ≤ U →
      U₁ ≤ Y₁ →
      (Y₂ ≠ ∅ → ∃ ηs, Value.Bindable v ηs ∧ U₁ + Y₂ ≤ (ηs : Multiset Lifetime)) →
      Y₂.toFinset ∩ Γ.consumed = ∅ →
      Γ.NoForbidden τ' →
      HasTypeY D Δ Γ Α Y U v τ'
  /-- HasType-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {source : Value} {target : BC.Value} {vs : List Value}
      {τs : List BC.Value} {Ys Us : List (Multiset Lifetime)},
      source = .tuple vs →
      target = .tuple τs →
      τs.length = vs.length →
      (hlenY : Ys.length = vs.length) →
      lftBudgetSum Ys ≤ Y →
      (∀ i (hi : i < vs.length) (hi' : i < Ys.length), vs[i].hiddenOf ≤ Ys[i]) →
      (hlenU : Us.length = vs.length) →
      lftBudgetSum Us ≤ U →
      (∀ i (hi : i < Us.length) (hi' : i < Ys.length), Us[i] ≤ Ys[i]) →
      (∀ i (hi : i < vs.length) (hi' : i < τs.length) (hi'' : i < Ys.length)
          (hi''' : i < Us.length),
        HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us i).toFinset)) Α
          Ys[i] Us[i] vs[i] τs[i]) →
      HasTypeY D Δ Γ Α Y U source target
  /-- HasType-Cons -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {source : Value} {target : BC.Value} {T : String} {n : Nat}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τs' : List BC.Value} {Ys Us : List (Multiset Lifetime)},
      source = .adt T n true αs? τs υs ηs →
      target = .cons T n τs τs' →
      τs'.length = υs.length →
      (hlenY : Ys.length = υs.length) →
      lftBudgetSum Ys ≤ Y →
      (∀ k (hk : k < υs.length) (hk' : k < Ys.length), υs[k].hiddenOf ≤ Ys[k]) →
      (hlenU : Us.length = υs.length) →
      lftBudgetSum Us ≤ U →
      (∀ k (hk : k < Us.length) (hk' : k < Ys.length), Us[k] ≤ Ys[k]) →
      (∀ k (hk : k < υs.length) (hk' : k < τs'.length) (hk'' : k < Ys.length)
          (hk''' : k < Us.length),
        HasTypeY D Δ
          (Γ.withConsumed (Γ.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Us k).toFinset)) Α
          Ys[k] Us[k] υs[k] τs'[k]) →
      HasTypeY D Δ Γ Α Y U source target
  /-- HasType-Fold -/
  | fold : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {source : Value} {target : BC.Value} {T : String}
      {T_d : BC.TypeDecl} {n : Nat} {αs? : Option (List (Option Lifetime))}
      {αs' : List (Option Lifetime)} {τs τs' : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τf : List BC.Value} {Ys Us : List (Multiset Lifetime)},
      source = .adt T n true αs? τs υs ηs →
      target = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      ηs.length = (T_d.ctorExists n).length →
      ηs.Nodup →
      ηs.toFinset ∩ Γ.consumed = ∅ →
      (∀ i (hi : i < αs'.length), Γ.NotForbidden αs'[i]) →
      (∀ j (hj : j < τs'.length), Γ.NoForbidden τs'[j]) →
      ηs.toFinset ∩ (optLftSet αs' ∪ tyLftsUnion τs') = ∅ →
      T_d.fieldTypes n αs' τs' (ηs.map some) = τf →
      υs.length = (T_d.ctor n).fields.length →
      (hlenY : Ys.length = υs.length) →
      (ηs : Multiset Lifetime) + lftBudgetSum Ys ≤ Y →
      (∀ k (hk : k < υs.length) (hk' : k < Ys.length), υs[k].hiddenOf ≤ Ys[k]) →
      (hlenU : Us.length = υs.length) →
      (ηs : Multiset Lifetime) + lftBudgetSum Us ≤ U →
      (∀ k (hk : k < Us.length) (hk' : k < Ys.length), Us[k] ≤ Ys[k]) →
      ηs.toFinset ∩ lftBudgetUnion Us = ∅ →
      (∀ k (hk : k < υs.length) (hk' : k < τf.length) (hk'' : k < Ys.length)
          (hk''' : k < Us.length),
        HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us k).toFinset)) Α
          Ys[k] Us[k] υs[k] τf[k]) →
      HasTypeY D Δ Γ Α Y U source target
  /-- HasType-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y_c U_c : Multiset Lifetime} {source : Value} {target : BC.Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α β : Option Lifetime} {τ_p_0 τ_p τ'_p τ'_c : BC.Value} {v_c : Value},
      source = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      target = .mutBorrow β τ'_p τ'_c →
      LftGe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ .regular τ'_p τ_p →
      Γ.NoForbidden τ_p → Γ.NoForbidden τ'_p →
      Y_c ≤ Y →
      U_c ≤ U →
      U_c ≤ Y_c →
      U_c.toFinset ∩ (optLftSet [α, β] ∪ τ_p.lifetimes ∪ τ'_p.lifetimes) = ∅ →
      HasTypeY D Δ Γ (BC.LftSet.filterLe Γ.ctx α Α) Y_c U_c v_c τ'_c →
      HasTypeY D Δ Γ Α Y U source target
  /-- HasType-CyclicMutableBorrow. The content premise is the reference's
      `has_type(𝒟, Δ, Γ, ∅, v_c, τ'_c)` written out, as `HasType` is defined from
      `HasTypeY`. -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y₂ : Multiset Lifetime} {source : Value} {target : BC.Value} {ℓ : LoanId}
      {Α_c : BC.LftSet} {α β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value}
      {v_c : Value},
      source = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      target = .mutBorrow β τ'_p τ'_c →
      LftGe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ .regular τ'_p τ_p →
      Γ.NoForbidden τ_p → Γ.NoForbidden τ'_p →
      Y₂ ≤ v_c.hiddenOf →
      Y₂ ≤ U →
      Y₂.toFinset ∩ Γ.consumed = ∅ →
      Y₂.toFinset ∩ (optLftSet [α, β] ∪ τ_p.lifetimes ∪ τ'_p.lifetimes) = ∅ →
      Chain D Δ Γ Y₂ ∅ .regular τ_c τ'_c →
      Γ.NoForbidden τ_c →
      Γ.NoForbidden τ'_c →
      HasTypeY D Δ (.ext Γ.ctx) ∅ v_c.hiddenOf v_c.hiddenOf v_c τ'_c →
      HasTypeY D Δ Γ Α Y U source target
  /-- HasType-ReservedLoan -/
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y_c U_c : Multiset Lifetime} {source : Value} {target : BC.Value} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α α' β β' : Option Lifetime} {vis : Bool}
      {τ_p τ'_p τ'_c τ_f τ'_f : BC.Value} {τ_s : List BC.Value} {v_c : Value},
      source = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s →
      target = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ.ctx α α' → LftLe Γ.ctx β β' →
      Γ.NotForbidden α ∧ Γ.NotForbidden α' ∧ Γ.NotForbidden β ∧ Γ.NotForbidden β' →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ .regular τ'_p τ_p →
      BC.ExtSubtype D Δ.toBC Γ.seal Α .regular (latestFuture τ_f τ_s) τ'_f →
      Γ.NoForbidden τ_p → Γ.NoForbidden τ'_p →
      Γ.NoForbidden (latestFuture τ_f τ_s) → Γ.NoForbidden τ'_f →
      Y_c ≤ Y →
      U_c ≤ U →
      U_c ≤ Y_c →
      U_c.toFinset ∩ (optLftSet [α, α', β, β'] ∪ τ_p.lifetimes ∪ τ'_p.lifetimes ∪
        (latestFuture τ_f τ_s).lifetimes ∪ τ'_f.lifetimes) = ∅ →
      HasTypeY D Δ Γ (BC.LftSet.filterLe Γ.ctx α Α) Y_c U_c v_c τ'_c →
      HasTypeY D Δ Γ Α Y U source target
  /-- HasType-SharedLoan-Hidden -/
  | shrLoanHidden : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {source v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α : Option Lifetime},
      source = .shrLoan false ℓ α v →
      HasTypeY D Δ Γ Α Y U v τ →
      HasTypeY D Δ Γ Α Y U source τ
  /-- HasType-Ghost -/
  | ghost : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {source v : Value} {τ : BC.Value} {ηs : List Lifetime},
      source = .ghost v ηs →
      HasTypeY D Δ Γ Α Y U v τ →
      HasTypeY D Δ Γ Α Y U source τ
  /-- HasType-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {source v : Value} {target τ : BC.Value},
      source = .box v →
      target = .box τ →
      HasTypeY D Δ Γ Α Y U v τ →
      HasTypeY D Δ Γ Α Y U source target
  /-- HasType-Bot -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y₁ : Multiset Lifetime} {v : Value} {target τ_b τ' : BC.Value} {X : Finset Lifetime},
      target = .bot τ_b →
      Y₁ + X.val ≤ U →
      Y₁ + X.val ≤ v.hiddenOf →
      (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅ →
      Chain D Δ Γ Y₁ Α .regular v.toBC τ' →
      BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ' →
      BC.Compat D τ' τ_b →
      Forgettable₀ D Δ (BC.ExtLftCtx.ext Γ.ctx) Α false v →
      CompatType D v τ_b →
      Γ.NoForbidden v.toBC →
      HasTypeY D Δ Γ Α Y U v target
  /-- HasType-IfThenElse-True -/
  | ifThenElseTrue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y_v U_v : Multiset Lifetime} {source v : Value} {target τ_i_0 τ τ' : BC.Value}
      {s : SymbolId},
      source = .ifThenElse s true v τ_i_0 τ →
      target = .ifThenElse s τ' τ →
      Y_v ≤ Y →
      U_v ≤ U →
      U_v ≤ Y_v →
      U_v.toFinset ∩ τ.lifetimes = ∅ →
      Γ.NoForbidden τ →
      HasTypeY D Δ Γ Α Y_v U_v v τ' →
      HasTypeY D Δ Γ Α Y U source target
  /-- HasType-IfThenElse-False -/
  | ifThenElseFalse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y_v U_v : Multiset Lifetime} {source v : Value} {target τ_i_0 τ τ' : BC.Value}
      {s : SymbolId},
      source = .ifThenElse s false v τ_i_0 τ →
      target = .ifThenElse s τ τ' →
      Y_v ≤ Y →
      U_v ≤ U →
      U_v ≤ Y_v →
      U_v.toFinset ∩ τ.lifetimes = ∅ →
      Γ.NoForbidden τ →
      HasTypeY D Δ Γ Α Y_v U_v v τ' →
      HasTypeY D Δ Γ Α Y U source target


/-- Typing of an LLBC^α value as a BC type, `has_type(𝒟, Δ, Γ, Α, v, τ) ::=
    𝒟, Δ, ext(Γ), Α, hidden(v), hidden(v) ⊢ v ≤ τ`: the positional typing `HasTypeY` with the
    hidden lifetimes of the value as both budgets, in the extended context `ext(Γ)` (`Γ` is the lifetime
    context of an LLBC^α context, in which the hidden lifetimes are live). The reference lets
    an LLBC^α lifetime context `Γ` stand for `ext(Γ)`; the Lean writes `ext(Γ)` explicitly. -/
@[typst "phas_type" [true, true, true, true, true, true], typstFold]
def HasType (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Value) : Prop :=
  HasTypeY D Δ (.ext Γ) Α v.hiddenOf v.hiddenOf v τ

/-- Explicit subtyping/retargeting between LLBC^α values, `Γ, Α, Λ ⊢ v ≤ v'`, where `Γ` is
    an extended lifetime context `⟨Γ₀, X, ∅⟩` built from an LLBC^α lifetime context `Γ₀`
    (`ext(Γ₀)` when no lifetime may be bound). The premises on stored promised and future
    types use the sealed context `Γ°`; the other BC judgements (typing, lifetime
    comparisons) use the lifetime context `Γ.ctx`. The premises stated with
    `Forgettable D Δ Γ none Α v.hiddenOf …` are the reference's `𝒟, Δ, Γ, Α ⊢_inside v ≤ ⊥`
    (written out rather than through the abbreviation `Forgettable₀`). This judgement
    is environment-free apart from the lifetime context `Γ`, the set `Α` of lifetimes of the
    enclosing *target*-side shared loans, and the set `Λ` of loan identifiers already in use;
    rules which introduce a shared loan require freshness with respect to both `Λ` and the
    source value. `Α` plays exactly the role it plays in `BC.Subtype`: it is what allows a
    shared loan to be hidden from the BC view. -/
@[rules "LLBCα subtyping rules", "Subtype", typst "jsubv" [true, true, true, true, true, true]]
inductive Subtype : BC.DeclCtx → TyVarCtx → BC.ExtLftCtx → BC.LftSet → Finset LoanId →
    Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value},
      v = v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Trans -/
  | transRule : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v₀ v₁ v₂ : Value},
      Subtype D Δ Γ Α Λ v₀ v₁ →
      Subtype D Δ Γ Α (Λ ∪ v₀.loanSet) v₁ v₂ →
      Subtype D Δ Γ Α Λ v₀ v₂
  | literalValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {lit : BC.Literal.Val},
      v = .lit none ⟨true, lit⟩ →
      v' = .lit none ⟨false, lit⟩ →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ_p τ'_p : BC.Value} {v_c v'_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      v' = .mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c →
      LftGe Γ.ctx α β →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ .regular τ'_p τ_p →
      Subtype D Δ Γ (BC.LftSet.filterLe Γ.ctx (some α₀) Α) (insert ℓ Λ) v_c v'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Value} {ηs : List Lifetime},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs →
      v' = .deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c ηs →
      LftGe Γ.ctx α β →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ .regular τ'_p τ_p →
      Chain D Δ Γ (ηs : Multiset Lifetime) ∅ .regular τ_c τ'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-CyclicMutableBorrow -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c v'_c : Value} {Y : Multiset Lifetime},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      v' = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ'_p τ_c_0 τ'_c v'_c →
      LftGe Γ.ctx α β →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ .regular τ'_p τ_p →
      Chain D Δ Γ Y ∅ .regular τ_c τ'_c →
      Y ≤ v_c.hiddenOf →
      Y.toFinset ∩ (optLftSet [α, β] ∪ τ_p.lifetimes ∪ τ'_p.lifetimes) = ∅ →
      Subtype D Δ Γ Α_c (insert ℓ Λ) v_c v'_c →
      HasType D Δ Γ.ctx ∅ v'_c τ'_c →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α β : Option Lifetime} {τ τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      v' = .shrBorrow ℓ α₀ τ₀ β τ' →
      LftGe Γ.ctx α β →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ (.sharedExists β) τ τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ₀ τ τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ →
      v' = .deadShrBorrow β τ₀ τ' →
      LftGe Γ.ctx α β →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ (.sharedExists β) τ τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {vis vis' : Bool} {ℓ : LoanId} {α₀ α β : Lifetime}
      {τ_f : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_seq →
      v' = .mutLoan vis' ℓ α₀ β τ_f τ'_seq →
      LftLe Γ.ctx (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      subtypeSequence D Δ Γ Α τ_f τ'_seq →
      (vis' = false → LftDead Γ.ctx (some β)) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {vis vis' : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α β : Option Lifetime}
      {τ_f : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_seq →
      v' = .cyclicMutLoan vis' ℓ Α_c β τ_f τ'_seq →
      LftLe Γ.ctx α β →
      List.IsPrefix τ_seq τ'_seq →
      subtypeSequence D Δ Γ Α τ_f τ'_seq →
      (vis' = false → LftDead Γ.ctx β) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α₀ α β : Lifetime}
      {τ_f : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      v' = .virtualMutLoan α₀ β v'_inner τ_f τ'_seq →
      LftLe Γ.ctx (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      subtypeSequence D Δ Γ Α τ_f τ'_seq →
      /- BC's counterpart `Subtype-MutableLoan-Right` keeps `Α`. -/
      HasType D Δ (Γ.kill (some α₀)).ctx Α v'_inner τ_f →
      Forgettable D Δ Γ none Α v'_inner.hiddenOf true v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α β : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      v' = .fakeMutLoan β v'_inner →
      LftLe Γ.ctx α β →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-VirtualMutableLoan-Dead-Left -/
  | virtualMutLoanDeadLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner : Value} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τ_s : List BC.Value} (vl : List Value),
      v = .virtualMutLoan α₀ α v_inner τ_f τ_s →
      LftDead Γ.ctx (some α) →
      (hlen : vl.length = (τ_f :: τ_s).length + 1) →
      vl[0] = v_inner →
      vl[(τ_f :: τ_s).length] = v' →
      (∀ i (hi : i < (τ_f :: τ_s).length),
        Subtype D Δ Γ Α (accumulatedLoanSet Λ vl i) vl[i] vl[i + 1]) →
      (∀ i (hi : i < (τ_f :: τ_s).length),
        vl[i + 1].toBC = (τ_f :: τ_s)[i]) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FakeMutableLoan-Dead-Left -/
  | fakeMutLoanDeadLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner : Value} {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      LftDead Γ.ctx α →
      Subtype D Δ Γ Α Λ v_inner v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedLoan. -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {vis vis' : Bool} {ℓ : LoanId}
      {α β : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner →
      v' = .shrLoan vis' ℓ β v'_inner →
      LftLe Γ.ctx α β →
      (vis' = true → β = α ∨ v'_inner.NotHidden β) →
      (vis' = false →
        (vis = false ∧ β = α) ∨ LftDead Γ.ctx β ∨
          ∃ γ ∈ Α, LftLe Γ.ctx β γ ∧ v'_inner.NotHidden γ) →
      Subtype D Δ Γ (if vis' then insert β Α else Α) (insert ℓ Λ) v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {res res' : Bool} {ℓ : LoanId} {α₀ α α' β₀ : Lifetime} {β β' : Option Lifetime}
      {τ_p τ_f_0 τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      v' = .resBorrow res' ℓ α₀ α' τ_p τs' β₀ β' τ_f_0 τ'_f →
      LftLe Γ.ctx (some α) (some α') → LftGe Γ.ctx β β' →
      List.IsPrefix τs τs' →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ.ctx (some β₀) Α) τ_p τs' →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ .regular τ'_f τ_f →
      (res' = false → LftDead Γ.ctx (some α')) →
      Subtype D Δ Γ Α Λ v v'
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β β' : Option Lifetime}
      {τ_f_0 τ_f τ'_f τ_p : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      v' = .cyclicResBorrow ℓ Α_c β₀ β' τ_f_0 τ'_f τ_p τs' →
      LftGe Γ.ctx β β' → List.IsPrefix τs τs' →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ .regular τ'_f τ_f →
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ.ctx (some β₀) Α) τ_p τs' →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_b v'_b : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      v' = .activatedResBorrow α' τ'_p β' τ'_f v'_b →
      BC.ExtSubtype D Δ.toBC Γ Α .regular (.resBorrow α τ_p β τ_f)
        (.resBorrow α' τ'_p β' τ'_f) →
      Subtype D Δ Γ Α Λ v_b v'_b →
      HasType D Δ Γ.ctx Α v'_b (.mutBorrow β' τ'_f τ'_p) →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrowLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      LftDead Γ.ctx α →
      Subtype D Δ Γ Α Λ v_b v' →
      v'.toBC = .mutBorrow β τ_f τ_p →
      Subtype D Δ Γ Α Λ v v'
  | activatedResBorrowRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v' = .activatedResBorrow α τ_p β τ_f v →
      HasType D Δ Γ.ctx Α v (.mutBorrow β τ_f τ_p) →
      Subtype D Δ Γ Α Λ v v'
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_c v'_c : Value}
      {res res' vis vis' : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f : BC.Value}
      {τs τs' : List BC.Value},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      v' = .resLoan res' ℓ α₀ α' τ'_p v'_c vis' β₀ β' τ_f τs' →
      LftGe Γ.ctx α α' → LftLe Γ.ctx β β' →
      BC.ExtSubtype D Δ.toBC Γ.seal ∅ .regular τ'_p τ_p →
      Subtype D Δ Γ (BC.LftSet.filterLe Γ.ctx (some α₀) Α) (insert ℓ Λ) v_c v'_c →
      List.IsPrefix τs τs' → subtypeSequence D Δ Γ Α τ_f τs' →
      (res' = false → LftDead Γ.ctx α') →
      (res' = false → Forgettable D Δ Γ none (BC.LftSet.filterLe Γ.ctx (some α₀) Α)
        v'_c.hiddenOf true v'_c) →
      (res' = false → HasType D Δ Γ.ctx ∅ v'_c τ'_p) →
      (vis' = false → LftDead Γ.ctx β') →
      Subtype D Δ Γ Α Λ v v'
  | cyclicResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_c v'_c : Value}
      {vis vis' : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β β' : Lifetime}
      {τ_f : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      v' = .cyclicResLoan vis' ℓ Α_c β₀ β' τ_f τs' v'_c →
      LftLe Γ.ctx (some β) (some β') →
      List.IsPrefix τs τs' → subtypeSequence D Δ Γ Α τ_f τs' →
      (vis' = false → LftDead Γ.ctx (some β')) →
      Subtype D Δ Γ Α_c (insert ℓ Λ) v_c v'_c →
      Forgettable D Δ Γ none Α_c v'_c.hiddenOf true v'_c →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_l v'_l : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value} {ηs : List Lifetime},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      v' = .activatedResLoan α' τ'_p τ'_c β' τ'_f v'_l ηs →
      Chain D Δ Γ (ηs : Multiset Lifetime) Α .regular (.resLoan α τ_p τ_c β τ_f)
        (.resLoan α' τ'_p τ'_c β' τ'_f) →
      LftDead Γ.ctx α' →
      Subtype D Δ Γ Α Λ v_l v'_l →
      HasType D Δ Γ.ctx Α v'_l (.mutLoan β' τ'_f) →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoanLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_l : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {ηs : List Lifetime}
      {X : Finset Lifetime} {v₀ : Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l ηs →
      v' = .ghost v₀ ηs →
      X.val ⊆ (ηs : Multiset Lifetime) →
      BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none ∅ false
        (.mutBorrow α τ_p τ_c) →
      LftDead Γ.ctx α →
      Subtype D Δ Γ Α Λ v_l v₀ →
      v₀.toBC = .mutLoan β τ_f →
      Subtype D Δ Γ Α Λ v v'
  | activatedResLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
      {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {ηs : List Lifetime},
      v' = .activatedResLoan α τ_p τ_c β τ_f v ηs →
      LftDead Γ.ctx α →
      BC.Compat D τ_p τ_c → BC.Compat D τ_c τ_f →
      HasType D Δ Γ.ctx Α v (.mutLoan β τ_f) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Ghost -/
  | ghost : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
        {Λ : Finset LoanId} {v v' v₀ v'₀ : Value} {ηs : List Lifetime},
      v = .ghost v₀ ηs →
      v' = .ghost v'₀ ηs →
      Subtype D Δ Γ Α Λ v₀ v'₀ →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
        {Λ : Finset LoanId} {v v' v_inner v'_inner : Value},
      v = .box v_inner →
      v' = .box v'_inner →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FnPtr: only the visible type changes, and stays a function
      pointer type; the pinned initial visible type is unchanged. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {f : String}
      {τs : List BC.Value} {τ_fn τ'_fn τ_fn_0 : BC.Value} {n' : Nat}
      {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ' : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      v' = .fnPtr f τs τ'_fn τ_fn_0 →
      τ'_fn = .fnPtr n' C' τs' τ' →
      BC.ExtSubtype D Δ.toBC Γ ∅ .regular τ_fn τ'_fn →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {τ_b : BC.Value},
      v = v_inner →
      v' = .bot (some v'_inner) τ_b →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Forgettable D Δ Γ none Α v'_inner.hiddenOf false v'_inner →
      CompatType D v'_inner τ_b →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot-Bot-Empty -/
  | botBotEmpty : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value}
      {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat D τ τ_b →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Bot-Bot-Value -/
  | botBotValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner w_inner : Value} {τ τ' : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ' →
      BC.Compat D τ τ' →
      Subtype D Δ Γ Α Λ v_inner w_inner →
      Forgettable D Δ Γ none Α w_inner.hiddenOf false w_inner →
      CompatType D w_inner τ' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner →
      LftDead Γ.ctx α →
      Subtype D Δ Γ Α (insert ℓ Λ) v_inner v' →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-VirtualMutableLoan-Right -/
  | virtualMutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α α v'_inner τ_f τ_seq →
      BC.LftLive Γ.ctx α →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Forgettable D Δ Γ none Α v'_inner.hiddenOf true v'_inner →
      HasType D Δ (Γ.kill (some α)).ctx Α v'_inner τ_f →
      subtypeSequence D Δ Γ Α τ_f τ_seq →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-FakeMutableLoan-Right -/
  | fakeMutLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Option Lifetime},
      v = v_inner →
      v' = .fakeMutLoan α v'_inner →
      Subtype D Δ Γ Α Λ v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = v_inner →
      v' = .shrLoan vis ℓ α v'_inner →
      ℓ ∉ Λ →
      ℓ ∉ v.loanSet →
      /- Introducing a *hidden* loan requires the same subsumption side condition
         as hiding an existing one in `Subtype-SharedLoan`. -/
      (vis = false → ∃ β ∈ Α, LftLe Γ.ctx α β) →
      Subtype D Δ Γ (if vis then insert α Α else Α) (insert ℓ Λ) v_inner v'_inner →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
            (Value.tuple (vs'.take i)).loanSet)
          vs[i]
          vs'[i]) →
      Subtype D Δ Γ Α Λ v v'
  /-- Subtype-Adt: layout arguments are compatible; folded-to-folded headers
      additionally compare by BC subtyping. Fields evolve pointwise, and folded
      targets retain the declared field types. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
      {v v' : Value} {T : String} {n : Nat} {cons cons' : Bool}
      {αs? αs'? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {vs vs' : List Value} {ηs : List Lifetime},
      v = .adt T n cons αs? τs vs ηs →
      v' = .adt T n cons' αs'? τs' vs' ηs →
      (cons = true ↔ αs? = none) →
      (cons' = true ↔ αs'? = none) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (∀ αs αs', αs? = some αs → αs'? = some αs' →
        BC.ExtSubtype D Δ.toBC Γ Α .regular (.adt T αs τs) (.adt T αs' τs')) →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length),
        Subtype D Δ Γ Α
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          vs[k]
          vs'[k]) →
      (cons' = false →
        ∃ T_d αs', αs'? = some αs' ∧ D.HasTypeDecl T T_d ∧
        αs'.length = T_d.lifetimes.length ∧
        n < T_d.constructors.length ∧
        ηs.length = (T_d.ctorExists n).length ∧
        (cons = true → ηs.toFinset ∩ (optLftSet αs' ∪ tyLftsUnion τs') = ∅) ∧
        ∀ (τf : List BC.Value), T_d.fieldTypes n αs' τs' (ηs.map some) = τf →
          ∀ k (hk : k < vs'.length) (hk' : k < τf.length),
            HasType D Δ Γ.ctx Α vs'[k] τf[k]) →
      Subtype D Δ Γ Α Λ v v'
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {s : SymbolId} {v_lit : Literal},
      v = .lit (some (s, true)) v_lit →
      v' = .lit (some (s, false)) v_lit →
      Subtype D Δ Γ Α Λ v v'
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {v v' : Value} {s : SymbolId} {vis : Bool}
      {v_lit v'_lit : Literal},
      v = .lit (some (s, vis)) v_lit →
      v' = .lit (some (s, vis)) v'_lit →
      Subtype D Δ Γ Α Λ (.lit none v_lit) (.lit none v'_lit) →
      Subtype D Δ Γ Α Λ v v'
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Λ : Finset LoanId} {source target v v' : Value} {s : SymbolId} {b : Bool}
      {τ_i_0 τ τ' : BC.Value},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v' τ_i_0 τ' →
      Subtype D Δ Γ Α Λ v v' →
      BC.ExtSubtype D Δ.toBC Γ Α .regular τ τ' →
      Subtype D Δ Γ Α Λ source target

/-- Successive subtyping steps whose targets realize the stored BC future
    views, ending at `v_f`. The intermediate values are valid in some lifetime
    context (`∃ Γ'. Γ' ⊢ valid(v')`). -/
@[typst "psubtyped_val_sequence" [true, true, true, true, true, true, true, true] false]
def subtypedValSequence (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) (Α : BC.LftSet)
    (Λ : Finset LoanId) (v : Value) : List BC.Value → Value → Prop
  | [], v_f => v = v_f
  | τ :: τ_seq, v_f =>
      ∃ v', Subtype D Δ Γ Α Λ v v' ∧ v'.toBC = τ ∧
        (∃ Γ' : BC.LftCtx, v'.AllValidLifetimes Γ') ∧
        subtypedValSequence D Δ Γ Α (Λ ∪ v.loanSet) v' τ_seq v_f


/-! ### DocGen annotations -/
attribute [docRule "Refl"] Subtype.refl
attribute [typst "oissome" [true] false] Option.isSome
attribute [typst "oisnone" [true] false] Option.isNone
attribute [typst "ogetd" [true, true] false] Option.getD
attribute [typst "iffprop" [true, true] false] Iff

attribute [docRule "Trans"] Subtype.transRule
attribute [docRule "Literal-Value"] Subtype.literalValue
attribute [docRule "MutableBorrow"] Subtype.mutBorrow
attribute [docRule "DeadMutableBorrow"] Subtype.deadMutBorrow
attribute [docRule "CyclicMutableBorrow"] Subtype.cyclicMutBorrow
attribute [docRule "SharedBorrow"] Subtype.shrBorrow
attribute [docRule "DeadSharedBorrow"] Subtype.deadShrBorrow
attribute [docRule "MutableLoan"] Subtype.mutLoan
attribute [docRule "CyclicMutableLoan"] Subtype.cyclicMutLoan
attribute [docRule "VirtualMutableLoan"] Subtype.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Subtype.fakeMutLoan
attribute [docRule "FakeMutableLoan-Dead-Left"] Subtype.fakeMutLoanDeadLeft
attribute [docRule "SharedLoan"] Subtype.shrLoan
attribute [docRule "ReservedBorrow"] Subtype.resBorrow
attribute [docRule "CyclicReservedBorrow"] Subtype.cyclicResBorrow
attribute [docRule "ActivatedReservedBorrow"] Subtype.activatedResBorrow
attribute [docRule "ActivatedReservedBorrow-Left"] Subtype.activatedResBorrowLeft
attribute [docRule "ActivatedReservedBorrow-Right"] Subtype.activatedResBorrowRight
attribute [docRule "ReservedLoan"] Subtype.resLoan
attribute [docRule "CyclicReservedLoan"] Subtype.cyclicResLoan
attribute [docRule "ActivatedReservedLoan"] Subtype.activatedResLoan
attribute [docRule "ActivatedReservedLoan-Left"] Subtype.activatedResLoanLeft
attribute [docRule "ActivatedReservedLoan-Right"] Subtype.activatedResLoanRight
attribute [docRule "Ghost"] Subtype.ghost
attribute [docRule "Box"] Subtype.box
attribute [docRule "FnPtr"] Subtype.fnPtr
attribute [docRule "Bot"] Subtype.bot
attribute [docRule "Bot-Bot-Empty"] Subtype.botBotEmpty
attribute [docRule "Bot-Bot-Value"] Subtype.botBotValue
attribute [docRule "SharedLoan-Dead-Left"] Subtype.shrLoanDeadLeft
attribute [docRule "VirtualMutableLoan-Right"] Subtype.virtualMutLoanRight
attribute [docRule "FakeMutableLoan-Right"] Subtype.fakeMutLoanRight
attribute [docRule "SharedLoan-Right"] Subtype.shrLoanRight
attribute [docRule "Tuple"] Subtype.tuple
attribute [docRule "Adt"] Subtype.adt
attribute [docRule "Symbolic-Elim"] Subtype.symbolicElim
attribute [docRule "SymbolicSubtype"] Subtype.symbolicSubtype
attribute [docRule "IfThenElse"] Subtype.ifThenElse
attribute [docRule "Var"] ForgettableU.var
attribute [docRule "Literal"] ForgettableU.lit
attribute [docRule "DeadMutableBorrow"] ForgettableU.deadMutBorrow
attribute [docRule "MutableLoan"] ForgettableU.mutLoan
attribute [docRule "CyclicMutableLoan"] ForgettableU.cyclicMutLoan
attribute [docRule "CyclicMutableBorrow"] ForgettableU.cyclicMutBorrow
attribute [docRule "VirtualMutableLoan"] ForgettableU.virtualMutLoan
attribute [docRule "FakeMutableLoan"] ForgettableU.fakeMutLoan
attribute [docRule "SharedLoan"] ForgettableU.shrLoan
attribute [docRule "SharedBorrow"] ForgettableU.shrBorrow
attribute [docRule "DeadSharedBorrow"] ForgettableU.deadShrBorrow
attribute [docRule "ReservedBorrow"] ForgettableU.resBorrow
attribute [docRule "ActivatedReservedBorrow"] ForgettableU.activatedResBorrow
attribute [docRule "CyclicReservedBorrow"] ForgettableU.cyclicResBorrow
attribute [docRule "ReservedLoan"] ForgettableU.resLoan
attribute [docRule "ActivatedReservedLoan"] ForgettableU.activatedResLoan
attribute [docRule "Ghost"] ForgettableU.ghost
attribute [docRule "CyclicReservedLoan"] ForgettableU.cyclicResLoan
attribute [docRule "Box"] ForgettableU.box
attribute [docRule "Bottom"] ForgettableU.bot
attribute [docRule "FnPtr"] ForgettableU.fnPtr
attribute [docRule "Tuple"] ForgettableU.tuple
attribute [docRule "MutableBorrow"] ForgettableU.mutBorrow
attribute [docRule "Adt"] ForgettableU.adt
attribute [docRule "IfThenElse"] ForgettableU.ifThenElse
attribute [docRule "Exact"] HasTypeY.exact
attribute [docRule "Tail"] HasTypeY.tail
attribute [docRule "Tuple"] HasTypeY.tuple
attribute [docRule "Cons"] HasTypeY.cons
attribute [docRule "Fold"] HasTypeY.fold
attribute [docRule "MutableBorrow"] HasTypeY.mutBorrow
attribute [docRule "CyclicMutableBorrow"] HasTypeY.cyclicMutBorrow
attribute [docRule "ReservedLoan"] HasTypeY.resLoan
attribute [docRule "SharedLoan-Hidden"] HasTypeY.shrLoanHidden
attribute [docRule "Ghost"] HasTypeY.ghost
attribute [docRule "Box"] HasTypeY.box
attribute [docRule "Bot"] HasTypeY.bot
attribute [docRule "DeadMutableBorrow"] Value.Bindable.deadMutBorrow
attribute [docRule "ActivatedReservedLoan"] Value.Bindable.activatedResLoan
attribute [docRule "IfThenElse-True"] HasTypeY.ifThenElseTrue
attribute [docRule "IfThenElse-False"] HasTypeY.ifThenElseFalse
attribute [docRule "Literal"] SharedSubtypeVT.lit
attribute [docRule "Var"] SharedSubtypeVT.var
attribute [docRule "MutableBorrow"] SharedSubtypeVT.mutBorrow
attribute [docRule "MutableBorrow-Exists"] SharedSubtypeVT.mutBorrowExists
attribute [docRule "CyclicMutableBorrow"] SharedSubtypeVT.cyclicMutBorrow
attribute [docRule "CyclicMutableBorrow-Exists"] SharedSubtypeVT.cyclicMutBorrowExists
attribute [docRule "DeadMutableBorrow"] SharedSubtypeVT.deadMutBorrow
attribute [docRule "DeadMutableBorrow-Exists"] SharedSubtypeVT.deadMutBorrowExists
attribute [docRule "SharedBorrow"] SharedSubtypeVT.shrBorrow
attribute [docRule "DeadSharedBorrow"] SharedSubtypeVT.deadShrBorrow
attribute [docRule "MutableLoan"] SharedSubtypeVT.mutLoan
attribute [docRule "MutableLoan-Exists"] SharedSubtypeVT.mutLoanExists
attribute [docRule "VirtualMutableLoan"] SharedSubtypeVT.virtualMutLoan
attribute [docRule "VirtualMutableLoan-Exists"] SharedSubtypeVT.virtualMutLoanExists
attribute [docRule "CyclicMutableLoan"] SharedSubtypeVT.cyclicMutLoan
attribute [docRule "FakeMutableLoan"] SharedSubtypeVT.fakeMutLoan
attribute [docRule "FakeMutableLoan-Exists"] SharedSubtypeVT.fakeMutLoanExists
attribute [docRule "VirtualMutableLoan-Skip"] SharedSubtypeVT.virtualMutLoanSkip
attribute [docRule "FakeMutableLoan-Skip"] SharedSubtypeVT.fakeMutLoanSkip
attribute [docRule "SharedLoan"] SharedSubtypeVT.shrLoan
attribute [docRule "ReservedBorrow"] SharedSubtypeVT.resBorrow
attribute [docRule "ReservedBorrow-Exists"] SharedSubtypeVT.resBorrowExists
attribute [docRule "CyclicReservedBorrow"] SharedSubtypeVT.cyclicResBorrow
attribute [docRule "CyclicReservedBorrow-Exists"] SharedSubtypeVT.cyclicResBorrowExists
attribute [docRule "ActivatedReservedBorrow"] SharedSubtypeVT.activatedResBorrow
attribute [docRule "ActivatedReservedBorrow-Skip"] SharedSubtypeVT.activatedResBorrowSkip
attribute [docRule "ReservedBorrow-Right"] SharedSubtypeVT.resBorrowRight
attribute [docRule "ReservedLoan"] SharedSubtypeVT.resLoan
attribute [docRule "ReservedLoan-Exists"] SharedSubtypeVT.resLoanExists
attribute [docRule "CyclicReservedLoan"] SharedSubtypeVT.cyclicResLoan
attribute [docRule "CyclicReservedLoan-Exists"] SharedSubtypeVT.cyclicResLoanExists
attribute [docRule "ActivatedReservedLoan"] SharedSubtypeVT.activatedResLoan
attribute [docRule "ActivatedReservedLoan-Skip"] SharedSubtypeVT.activatedResLoanSkip
attribute [docRule "Ghost"] SharedSubtypeVT.ghost
attribute [docRule "ReservedLoan-Dead-Right"] SharedSubtypeVT.resLoanDeadRight
attribute [docRule "Box"] SharedSubtypeVT.box
attribute [docRule "Tuple"] SharedSubtypeVT.tuple
attribute [docRule "FnPtr"] SharedSubtypeVT.fnPtr
attribute [docRule "Bot-Bot"] SharedSubtypeVT.botBot
attribute [docRule "Bot-Enter"] SharedSubtypeVT.botEnter
attribute [docRule "Bot"] SharedSubtypeVT.bot
attribute [docRule "SharedLoan-Left"] SharedSubtypeVT.shrLoanLeft
attribute [docRule "MutableLoan-Right"] SharedSubtypeVT.mutLoanRight
attribute [docRule "SharedLoan-Right"] SharedSubtypeVT.shrLoanRight
attribute [docRule "MutableLoan-Right-Exists"] SharedSubtypeVT.mutLoanRightExists
attribute [docRule "ReservedBorrow-Right-Exists"] SharedSubtypeVT.resBorrowRightExists
attribute [docRule "Lower"] SharedSubtypeVT.lower
attribute [docRule "Adt"] SharedSubtypeVT.adt
attribute [docRule "Adt-View"] SharedSubtypeVT.adtView
attribute [docRule "Cons"] SharedSubtypeVT.cons
attribute [docRule "Symbolic-Elim"] SharedSubtypeVT.symbolicElim
attribute [docRule "SymbolicSubtype"] SharedSubtypeVT.symbolicSubtype
attribute [docRule "IfThenElse-True"] SharedSubtypeVT.ifThenElseTrue
attribute [docRule "IfThenElse-False"] SharedSubtypeVT.ifThenElseFalse

end BorrowCheck.LLBCA

end
