/-
  BorrowCheck.BC.Proofs.SubtypeH — size-indexed mirrors of the BC subtyping
  judgements.

  `BC.Subtype` is a `Prop`, so it admits no large elimination: there is no
  `size : Subtype … → Nat`. Proofs that need to recurse on "the derivation,
  measured" therefore go through `SubtypeH n`, which carries a derivation size
  as an index, together with `Subtype.exists_sized` and `SubtypeH.toSubtype`.

  The index is the *node count*, not the height. Node count is additive —
  `Subtype-Trans` gets `1 + n₀ + n₁` — and additivity is exactly what a proof
  composing two transports needs: the intermediate type `Subtype-Trans`
  introduces is unbounded, but the cost of the sub-derivation that produced it
  is already inside the index. A height index would give `1 + max n₀ n₁`,
  which does not dominate `n₀ + n₁`.

  For the same reason every list of indexed premises carries its own list of
  indices, summed in the conclusion rather than replaced by a uniform bound.

  Constructor annotations are compared by static `Compat` premises, not by an
  indexed folded-header derivation. Constructor nodes therefore count only
  their current-field subderivations, with index `1 + Σ ns`.

  `Forgettable` is *not* mirrored. It appears only in premises here, never as
  something these proofs recurse into (backward transport of forgettability is
  the standalone `Forgettable.of_subtype`), so plain `Forgettable` is used and
  the mirror needs no mutual block with it.

  Two rules deliberately depart from `Subtype`.

  * `SubtypeH.adtRefl` mirrors `Subtype-Refl` *at an ADT node*. The mirror has
    no general reflexivity axiom — see `SubtypeH.reflH` for why — so
    reflexivity at an ADT would otherwise have to go through `SubtypeH.adt`,
    whose lookup premise `𝒟[T] = T_d` an arbitrary value cannot supply: the
    value may mention an undeclared ADT. `adtRefl` mirrors `Subtype-Refl`
    instead, so it needs no lookup, and it keeps the argument derivations and
    the cost `1 + Σ ns` of `SubtypeH.adt`, so reflexivity is still not a
    one-node axiom.
  * `SubtypeVH-Invariant` leaves its variance index free, where `SubtypeV-Invariant`
    fixes it to `inv`. This is what makes `SubtypeVH.of_invariant` index-preserving,
    and hence what lets a consumer of `adtRefl` that *does* have the declaration
    in hand re-emit the node as a genuine `SubtypeH.adt` at the declared variances
    without changing its size. It is sound because `SubtypeV.of_both` derives
    the comparison at every variance from an invariant pair.
-/
module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.BC

mutual

/-- `SubtypeH D Δ n Γ Α v₀ v₁`: there is a `Subtype D Δ Γ Α v₀ v₁` derivation
    whose node count is `n`. Mirrors `Subtype` constructor for constructor,
    including the placement of the enclosing-shared-loan index `Α`. -/
inductive SubtypeH (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → LftSet → Value → Value → Prop where
  /-- Subtype-Literal -/
  | lit : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {τ_lit : Literal.Ty},
      v₀ = .lit τ_lit →
      v₁ = .lit τ_lit →
      SubtypeH D Δ 1 Γ Α v₀ v₁
  /-- Subtype-Var -/
  | var : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {a : String},
      v₀ = .var a →
      v₁ = .var a →
      SubtypeH D Δ 1 Γ Α v₀ v₁
  /-- Subtype-Trans -/
  | transRule : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ v₂ : Value}
      {n₀ n₁ : Nat},
      SubtypeH D Δ n₀ Γ Α v₀ v₁ →
      SubtypeH D Δ n₁ Γ Α v₁ v₂ →
      SubtypeH D Δ (1 + n₀ + n₁) Γ Α v₀ v₂
  /-- Subtype-Literal-Value -/
  | literalValue : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) →
      v₁ = lit.toType →
      SubtypeH D Δ 1 Γ Α v₀ v₁
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value} {n_p n_c : Nat},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeH D Δ n_p Γ ∅ τ'_p τ_p →
      SubtypeH D Δ n_c Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeH D Δ (1 + n_p + n_c) Γ Α v₀ v₁
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype D Δ Γ τ τ' →
      SubtypeH D Δ 1 Γ Α v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value} {n : Nat},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SubtypeH D Δ n Γ Α τ τ' →
      SubtypeH D Δ (1 + n) Γ Α v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value} {n : Nat},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      SubtypeH D Δ n Γ (insert β Α) τ τ' →
      SubtypeH D Δ (1 + n) Γ Α v₀ v₁
  /-- Subtype-ReservedLoan -/
  | resLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {n_p n_c n_f : Nat},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeH D Δ n_p Γ ∅ τ'_p τ_p →
      SubtypeH D Δ n_c Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeH D Δ n_f Γ Α τ_f τ'_f →
      SubtypeH D Δ (1 + n_p + n_c + n_f) Γ Α v₀ v₁
  | resBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
      {n_p n_f : Nat},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeH D Δ n_p Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      SubtypeH D Δ n_f Γ ∅ τ'_f τ_f →
      SubtypeH D Δ (1 + n_p + n_f) Γ Α v₀ v₁
  | resLoanActivate : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .mutLoan β τ_f →
      LftDead Γ α →
      Compat D τ_c τ_f →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      SubtypeH D Δ 1 Γ Α v₀ v₁
  | resBorrowActivate : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .mutBorrow β τ_f τ_p →
      LftDead Γ α →
      SubtypeH D Δ 1 Γ Α v₀ v₁
  | resLoanDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₀ = .mutLoan β τ_f →
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeH D Δ 1 Γ Α v₀ v₁
  | resBorrowRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .mutBorrow β τ_f τ_p →
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeH D Δ 1 Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Subsumed -/
  | shrLoanSubsumed : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value} {n : Nat},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      β ∈ Α →
      LftLe Γ α β →
      SubtypeH D Δ n Γ Α τ τ' →
      SubtypeH D Δ (1 + n) Γ Α v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ' : Value}
      {n : Nat},
      v₀ = .box τ →
      v₁ = .box τ' →
      SubtypeH D Δ n Γ Α τ τ' →
      SubtypeH D Δ (1 + n) Γ Α v₀ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {τs τs' : List Value} {ns : List Nat},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (hlenn : ns.length = τs.length) →
      (∀ i (hi : i < τs.length),
        SubtypeH D Δ (ns[i]'(by omega)) Γ Α τs[i] τs'[i]) →
      SubtypeH D Δ (1 + ns.sum) Γ Α v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      Forgettable D Δ Γ Α false τ →
      Compat D τ_b τ →
      SubtypeH D Δ 1 Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value} {n : Nat},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeH D Δ n Γ Α τ τ' →
      SubtypeH D Δ (1 + n) Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value} {n : Nat},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeH D Δ n Γ Α τ τ' →
      SubtypeH D Δ (1 + n) Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value} {n : Nat},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeH D Δ n (Γ.kill α) Α τ τ' →
      Forgettable D Δ Γ Α true τ →
      SubtypeH D Δ (1 + n) Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Same -/
  | mutLoanSame : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value} {n : Nat},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeH D Δ n Γ Α τ τ' →
      SubtypeH D Δ (1 + n) Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value} {n : Nat},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SubtypeH D Δ n Γ (insert α Α) τ τ' →
      SubtypeH D Δ (1 + n) Γ Α v₀ v₁
  /-- Subtype-Adt -/
  | adt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ns : List Nat},
      v₀ = .adt T αs τs →
      v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (hlenn : ns.length = τs.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVH D Δ (ns[j]'(by omega)) Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeH D Δ (1 + ns.sum) Γ Α v₀ v₁
  /-- Subtype-Refl, at an ADT node.

      This mirrors `Subtype-Refl`, not `Subtype-Adt`, so it carries no
      declaration-lookup premise: both sides are literally the same value, and
      `SubtypeH.toSubtype` discharges it with `Subtype.refl`. The argument
      derivations are nevertheless retained, at the same cost `1 + Σ ns` as
      `SubtypeH.adt`, so reflexivity at an ADT is still *not* a one-node axiom.
      They are taken at `.invariant`, the strongest variance, so that a consumer
      that has to re-emit the node as a genuine `SubtypeH.adt` — which it can,
      once a well-formedness hypothesis supplies the declaration — can recover
      the declared variance at the *same* index through
      `SubtypeVH.of_invariant`. -/
  | adtRefl : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {αs : List (Option Lifetime)} {τs : List Value} {ns : List Nat},
      v₀ = .adt T αs τs →
      v₁ = .adt T αs τs →
      (hlenn : ns.length = τs.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVH D Δ (ns[j]'(by omega)) Γ .invariant τs[j] τs[j]) →
      SubtypeH D Δ (1 + ns.sum) Γ Α v₀ v₁
  /-- Subtype-Cons -/
  | cons : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List Value} {ns : List Nat},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (hlenn : ns.length = υs.length) →
      (∀ k (hk : k < υs.length),
        SubtypeH D Δ (ns[k]'(by omega)) Γ Α υs[k] υs'[k]) →
      SubtypeH D Δ (1 + ns.sum) Γ Α v₀ v₁
  /-- Subtype-Cons-Adt -/
  | consAdt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value}
      {ns : List Nat},
      v₀ = .cons T n τs υs →
      v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (hlenn : ns.length = υs.length) →
      (∀ k (hk : k < υs.length),
        SubtypeH D Δ (ns[k]'(by omega)) Γ Α υs[k] τf[k]) →
      SubtypeH D Δ (1 + ns.sum) Γ Α v₀ v₁
  /-- Subtype-Adt-Struct -/
  | adtStruct : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Value}
      {ns : List Nat},
      v₀ = .adt T αs τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (hlenn : ns.length = τf.length) →
      (∀ k (hk : k < τf.length),
        SubtypeH D Δ (ns[k]'(by omega)) Γ Α τf[k] υs[k]) →
      SubtypeH D Δ (1 + ns.sum) Γ Α v₀ v₁

  /-- Subtype-FnPtr -/
  | fnPtr : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {τs τs' : List Value} {τ τ' : Value} {ns : List Nat} {n : Nat},
      v₀ = .fnPtr τs τ →
      v₁ = .fnPtr τs' τ' →
      (hlen : τs.length = τs'.length) →
      (hlenn : ns.length = τs.length) →
      (∀ k (hk : k < τs.length),
        SubtypeH D Δ (ns[k]'(by omega)) Γ ∅ τs'[k] τs[k]) →
      SubtypeH D Δ n Γ ∅ τ τ' →
      SubtypeH D Δ (1 + ns.sum + n) Γ Α v₀ v₁
  /-- Subtype-Symbolic-Elim -/
  | symbolicElim : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .lit τ_lit →
      SubtypeH D Δ 1 Γ Α v₀ v₁
  /-- Subtype-SymbolicSubtype -/
  | symbolicSubtype : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit τ'_lit : Literal.Ty} {n : Nat},
      v₀ = .symbolic s τ_lit →
      v₁ = .symbolic s τ'_lit →
      SubtypeH D Δ n Γ Α (.lit τ_lit) (.lit τ'_lit) →
      SubtypeH D Δ (1 + n) Γ Α v₀ v₁
  /-- Subtype-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {Α : LftSet}
      {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId} {n₀ n₁ : Nat},
      v₀ = .ifThenElse s τ₀ τ₁ →
      v₁ = .ifThenElse s τ'₀ τ'₁ →
      SubtypeH D Δ n₀ Γ Α τ₀ τ'₀ →
      SubtypeH D Δ n₁ Γ Α τ₁ τ'₁ →
      SubtypeH D Δ (1 + n₀ + n₁) Γ Α v₀ v₁

/-- Size-indexed mirror of `SubtypeV`. -/
inductive SubtypeVH (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → Variance → Value → Value → Prop where
  /-- SubtypeV-Covariant -/
  | covariant : ∀ {Γ : LftCtx} {τ τ' : Value} {n : Nat},
      SubtypeH D Δ n Γ ∅ τ τ' →
      SubtypeVH D Δ (1 + n) Γ .covariant τ τ'
  /-- SubtypeV-Contravariant -/
  | contravariant : ∀ {Γ : LftCtx} {τ τ' : Value} {n : Nat},
      SubtypeH D Δ n Γ ∅ τ' τ →
      SubtypeVH D Δ (1 + n) Γ .contravariant τ τ'
  /-- SubtypeV-Invariant.

      The variance index is left free: an invariant pair of derivations
      justifies the comparison at *any* variance (`SubtypeV.of_both`), and
      keeping that flexibility inside the constructor is what lets
      `SubtypeVH.of_invariant` re-target a premise without changing its index.
      `SubtypeH.adtRefl`, whose argument premises are invariant, is what makes
      that necessary. -/
  | invariant : ∀ {Γ : LftCtx} {q : Variance} {τ τ' : Value}
      {n n' : Nat},
      SubtypeH D Δ n Γ ∅ τ τ' →
      SubtypeH D Δ n' Γ ∅ τ' τ →
      SubtypeVH D Δ (1 + n + n') Γ q τ τ'

end

/-- An element of a list of naturals is at most the list's sum: the premise
    indices of a rule with a list of premises are each below the conclusion's. -/
private theorem Values.Nat.getElem_le_sum (ns : List Nat) (i : Nat) (hi : i < ns.length) :
    ns[i] ≤ ns.sum := by
  induction ns generalizing i with
  | nil => simp at hi
  | cons a as ih =>
      cases i with
      | zero => simp
      | succ j =>
          simp only [List.getElem_cons_succ, List.sum_cons]
          have := ih j (by simpa using hi)
          omega

/-! ### Forgetting the index -/

mutual

/-- A sized derivation is a derivation. -/
theorem SubtypeH.toSubtype {n : Nat} {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeH D Δ n Γ Α v₀ v₁) :
    Subtype D Δ Γ Α v₀ v₁ := by
  cases h with
  | lit he₀ he₁ => exact .refl (he₀.trans he₁.symm)
  | var he₀ he₁ => exact .refl (he₀.trans he₁.symm)
  | transRule h₀ h₁ => exact .transRule h₀.toSubtype h₁.toSubtype
  | literalValue he₀ he₁ => exact .literalValue he₀ he₁
  | symbolicElim he₀ he₁ => exact .symbolicElim he₀ he₁
  | symbolicSubtype he₀ he₁ h => exact .symbolicSubtype he₀ he₁ h.toSubtype
  | ifThenElse he₀ he₁ h₀ h₁ =>
      exact .ifThenElse he₀ he₁ h₀.toSubtype h₁.toSubtype
  | mutBorrow he₀ he₁ hlft hp hc =>
      exact .mutBorrow he₀ he₁ hlft hp.toSubtype hc.toSubtype
  | shrBorrow he₀ he₁ hlft hss => exact .shrBorrow he₀ he₁ hlft hss
  | mutLoan he₀ he₁ hlft h => exact .mutLoan he₀ he₁ hlft h.toSubtype
  | shrLoan he₀ he₁ hlft h => exact .shrLoan he₀ he₁ hlft h.toSubtype
  | resLoan he₀ he₁ hα hβ hp hc hf =>
      exact .resLoan he₀ he₁ hα hβ hp.toSubtype hc.toSubtype hf.toSubtype
  | resBorrow he₀ he₁ hα hβ hp hf =>
      exact .resBorrow he₀ he₁ hα hβ hp.toSubtype hf.toSubtype
  | resLoanActivate he₀ he₁ hd hcf hf => exact .resLoanActivate he₀ he₁ hd hcf hf
  | resBorrowActivate he₀ he₁ hd => exact .resBorrowActivate he₀ he₁ hd
  | resLoanDeadRight he₀ he₁ hd hpc hcf => exact .resLoanDeadRight he₀ he₁ hd hpc hcf
  | resBorrowRight he₀ he₁ => exact .resBorrowRight he₀ he₁
  | shrLoanSubsumed he₀ he₁ hmem hlft h =>
      exact .shrLoanSubsumed he₀ he₁ hmem hlft h.toSubtype
  | box he₀ he₁ h => exact .box he₀ he₁ h.toSubtype
  | tuple he₀ he₁ hlen _ hs =>
      exact .tuple he₀ he₁ hlen (fun i hi => (hs i hi).toSubtype)
  | bot he₀ he₁ hf hc => exact .bot he₀ he₁ hf hc
  | mutLoanDeadLeft he₀ he₁ hdead h =>
      exact .mutLoanDeadLeft he₀ he₁ hdead h.toSubtype
  | shrLoanDeadLeft he₀ he₁ hdead h =>
      exact .shrLoanDeadLeft he₀ he₁ hdead h.toSubtype
  | mutLoanRight he₀ he₁ h hf => exact .mutLoanRight he₀ he₁ h.toSubtype hf
  | mutLoanSame he₀ he₁ h => exact .mutLoanSame he₀ he₁ h.toSubtype
  | shrLoanRight he₀ he₁ h => exact .shrLoanRight he₀ he₁ h.toSubtype
  | adt he₀ he₁ hd hlenα hα hlenτ _ hτ =>
      exact .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj => (hτ j hj).toSubtypeV)
  | adtRefl he₀ he₁ _ _ => exact .refl (he₀.trans he₁.symm)
  | cons he₀ he₁ hlenτ hcompat hlenυ _ hs =>
      exact .cons he₀ he₁ hlenτ hcompat hlenυ (fun k hk => (hs k hk).toSubtype)
  | consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ hs =>
      exact .consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ
        (fun k hk => (hs k hk).toSubtype)
  | adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ hs =>
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ
        (fun k hk => (hs k hk).toSubtype)
  | fnPtr he₀ he₁ hlen _ hs h =>
      exact .fnPtr he₀ he₁ hlen (fun k hk => (hs k hk).toSubtype) h.toSubtype

termination_by n
decreasing_by
  /- Every premise index is a summand of the conclusion's; `omega` closes the
     scalar cases and the list cases need `getElem_le_sum`. -/
  all_goals
    remove_invImage_assumptions
    first
      | omega
      | exact Nat.lt_of_le_of_lt
          (Values.Nat.getElem_le_sum _ _ (by omega)) (by omega)

/-- A sized variance-indexed derivation is a derivation. -/
private theorem SubtypeVH.toSubtypeV {n : Nat} {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {τ τ' : Value} (h : SubtypeVH D Δ n Γ q τ τ') :
    SubtypeV D Δ Γ q τ τ' := by
  cases h with
  | covariant h => exact .covariant h.toSubtype
  | contravariant h => exact .contravariant h.toSubtype
  | invariant h h' => exact SubtypeV.of_both h.toSubtype h'.toSubtype

termination_by n

end

/-! ### Weakening

Index-preserving mirror of `Subtype.mono`. Preserving the index is the whole
point: a proof recursing on the derivation size must be able to move a premise
that lives at `Γ.kill α` back to the ambient context without paying for it. -/

mutual

/-- Weakening a retargeting condition for `Α` through an `insert`. -/
private theorem SubtypeH.alpha_insert {Γ : LftCtx} {Α Α' : LftSet} {γ : Option Lifetime}
    (hΑ : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ β) :
    ∀ β ∈ insert γ Α, β ∈ insert γ Α' ∨ LftDead Γ β := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | hβ
  · exact Or.inl (Finset.mem_insert_self _ _)
  · rcases hΑ β hβ with hmem | hdead
    · exact Or.inl (Finset.mem_insert_of_mem hmem)
    · exact Or.inr hdead

/-- Sized subtyping is preserved by context weakening together with a
    retargeting of `Α` (every member kept or dead), at the same size. -/
theorem SubtypeH.monoAlpha {n : Nat} {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value} (hΓΓ' : Ctx.Le Γ Γ')
    (hΑ : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ' β) (h : SubtypeH D Δ n Γ Α v₀ v₁) :
    SubtypeH D Δ n Γ' Α' v₀ v₁ := by
  have hF : ∀ β ∈ Α, false = true ∨ LftDead Γ' β ∨ ∃ γ ∈ Α', LftLe Γ' β γ := by
    intro β hβ
    rcases hΑ β hβ with hmem | hdead
    · exact Or.inr (Or.inr ⟨β, hmem, .refl rfl⟩)
    · exact Or.inr (Or.inl hdead)
  cases h with
  | lit he₀ he₁ => exact .lit he₀ he₁
  | var he₀ he₁ => exact .var he₀ he₁
  | transRule h₀ h₁ => exact .transRule (h₀.monoAlpha hΓΓ' hΑ) (h₁.monoAlpha hΓΓ' hΑ)
  | literalValue he₀ he₁ => exact .literalValue he₀ he₁
  | symbolicElim he₀ he₁ => exact .symbolicElim he₀ he₁
  | symbolicSubtype he₀ he₁ h => exact .symbolicSubtype he₀ he₁ (h.monoAlpha hΓΓ' hΑ)
  | ifThenElse he₀ he₁ h₀ h₁ =>
      exact .ifThenElse he₀ he₁ (h₀.monoAlpha hΓΓ' hΑ) (h₁.monoAlpha hΓΓ' hΑ)
  | mutBorrow he₀ he₁ hlft hp hc =>
      refine .mutBorrow he₀ he₁ (hΓΓ'.lftLe hlft) (hp.monoAlpha hΓΓ' (fun β hβ => Or.inl hβ))
        (hc.monoAlpha hΓΓ' ?_)
      intro β hβ
      rcases LftSet.filterLe_ctxLe hΓΓ' β hβ with hmem | hdead
      · exact LftSet.filterLe_change hΑ β hmem
      · exact Or.inr hdead
  | shrBorrow he₀ he₁ hlft hss =>
      exact .shrBorrow he₀ he₁ (hΓΓ'.lftLe hlft) (hss.mono hΓΓ')
  | mutLoan he₀ he₁ hlft h =>
      exact .mutLoan he₀ he₁ (hΓΓ'.lftLe hlft) (h.monoAlpha hΓΓ' hΑ)
  | shrLoan he₀ he₁ hlft h =>
      exact .shrLoan he₀ he₁ (hΓΓ'.lftLe hlft)
        (h.monoAlpha hΓΓ' (SubtypeH.alpha_insert hΑ))
  | resLoan he₀ he₁ hα hβ hp hc hf =>
      refine .resLoan he₀ he₁ (hΓΓ'.lftLe hα) (hΓΓ'.lftLe hβ)
        (hp.monoAlpha hΓΓ' (fun β hβ => Or.inl hβ))
        (hc.monoAlpha hΓΓ' ?_) (hf.monoAlpha hΓΓ' hΑ)
      intro β hβ
      rcases LftSet.filterLe_ctxLe hΓΓ' β hβ with hmem | hdead
      · exact LftSet.filterLe_change hΑ β hmem
      · exact Or.inr hdead
  | resBorrow he₀ he₁ hα hβ hp hf =>
      refine .resBorrow he₀ he₁ (hΓΓ'.lftLe hα) (hΓΓ'.lftLe hβ)
        (hp.monoAlpha hΓΓ' ?_) (hf.monoAlpha hΓΓ' (fun β hβ => Or.inl hβ))
      intro β hβ
      rcases LftSet.filterLe_ctxLe hΓΓ' β hβ with hmem | hdead
      · exact LftSet.filterLe_change hΑ β hmem
      · exact Or.inr hdead
  | resLoanActivate he₀ he₁ hd hcf hf =>
      exact .resLoanActivate he₀ he₁ (hΓΓ'.lftDead hd) hcf (hf.mono hΓΓ')
  | resBorrowActivate he₀ he₁ hd =>
      exact .resBorrowActivate he₀ he₁ (hΓΓ'.lftDead hd)
  | resLoanDeadRight he₀ he₁ hd hpc hcf =>
      exact .resLoanDeadRight he₀ he₁ (hΓΓ'.lftDead hd) hpc hcf
  | resBorrowRight he₀ he₁ =>
      exact .resBorrowRight he₀ he₁
  | shrLoanSubsumed he₀ he₁ hmem hlft h =>
      rcases hΑ _ hmem with hmem' | hdead
      · exact .shrLoanSubsumed he₀ he₁ hmem' (hΓΓ'.lftLe hlft) (h.monoAlpha hΓΓ' hΑ)
      · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hdead (hΓΓ'.lftLe hlft))
          (h.monoAlpha hΓΓ' hΑ)
  | box he₀ he₁ h => exact .box he₀ he₁ (h.monoAlpha hΓΓ' hΑ)
  | tuple he₀ he₁ hlen hlenn hs =>
      exact .tuple he₀ he₁ hlen hlenn (fun i hi => (hs i hi).monoAlpha hΓΓ' hΑ)
  | bot he₀ he₁ hf hc => exact .bot he₀ he₁ ((hf.mono hΓΓ').change_alpha hF) hc
  | mutLoanDeadLeft he₀ he₁ hdead h =>
      exact .mutLoanDeadLeft he₀ he₁ (hΓΓ'.lftDead hdead) (h.monoAlpha hΓΓ' hΑ)
  | shrLoanDeadLeft he₀ he₁ hdead h =>
      exact .shrLoanDeadLeft he₀ he₁ (hΓΓ'.lftDead hdead) (h.monoAlpha hΓΓ' hΑ)
  | mutLoanRight he₀ he₁ h hf =>
      refine .mutLoanRight he₀ he₁ (h.monoAlpha (hΓΓ'.kill _) ?_)
        (hf.mono hΓΓ').change_alpha_inside
      intro β hβ
      rcases hΑ β hβ with hmem | hdead
      · exact Or.inl hmem
      · exact Or.inr (hdead.kill_mono _)
  | mutLoanSame he₀ he₁ h => exact .mutLoanSame he₀ he₁ (h.monoAlpha hΓΓ' hΑ)
  | shrLoanRight he₀ he₁ h =>
      exact .shrLoanRight he₀ he₁ (h.monoAlpha hΓΓ' (SubtypeH.alpha_insert hΑ))
  | adt he₀ he₁ hd hlenα hα hlenτ hlenn hτ =>
      exact .adt he₀ he₁ hd hlenα (fun i hi => LftComp.mono hΓΓ' (hα i hi))
        hlenτ hlenn (fun j hj => (hτ j hj).mono hΓΓ')
  | adtRefl he₀ he₁ hlenn hτ =>
      exact .adtRefl he₀ he₁ hlenn (fun j hj => (hτ j hj).mono hΓΓ')
  | cons he₀ he₁ hlenτ hcompat hlenυ hlenn hs =>
      exact .cons he₀ he₁ hlenτ hcompat hlenυ hlenn
        (fun k hk => (hs k hk).monoAlpha hΓΓ' hΑ)
  | consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ hlenn hs =>
      exact .consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ hlenn
        (fun k hk => (hs k hk).monoAlpha hΓΓ' hΑ)
  | adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ hlenn hs =>
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ hlenn
        (fun k hk => (hs k hk).monoAlpha hΓΓ' hΑ)
  | fnPtr he₀ he₁ hlen hlenn hs h =>
      exact .fnPtr he₀ he₁ hlen hlenn
        (fun k hk => (hs k hk).monoAlpha hΓΓ' (fun β hβ => Or.inl hβ))
        (h.monoAlpha hΓΓ' (fun β hβ => Or.inl hβ))

termination_by n
decreasing_by
  /- Same obligations as `SubtypeH.toSubtype`: every premise index is a summand
     of the conclusion's. -/
  all_goals
    remove_invImage_assumptions
    first
      | omega
      | exact Nat.lt_of_le_of_lt
          (Values.Nat.getElem_le_sum _ _ (by omega)) (by omega)

/-- The `SubtypeVH` companion of `SubtypeH.mono`. -/
private theorem SubtypeVH.mono {n : Nat} {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {τ τ' : Value} (hΓΓ' : Ctx.Le Γ Γ')
    (h : SubtypeVH D Δ n Γ q τ τ') : SubtypeVH D Δ n Γ' q τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.monoAlpha hΓΓ' (fun β hβ => Or.inl hβ))
  | contravariant h => exact .contravariant (h.monoAlpha hΓΓ' (fun β hβ => Or.inl hβ))
  | invariant h h' =>
      exact .invariant (h.monoAlpha hΓΓ' (fun β hβ => Or.inl hβ))
        (h'.monoAlpha hΓΓ' (fun β hβ => Or.inl hβ))

termination_by n

end

/-- Sized subtyping is preserved by context weakening, at the same size. -/
theorem SubtypeH.mono {n : Nat} {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (hΓΓ' : Ctx.Le Γ Γ') (h : SubtypeH D Δ n Γ Α v₀ v₁) :
    SubtypeH D Δ n Γ' Α v₀ v₁ :=
  h.monoAlpha hΓΓ' (fun _ hβ => Or.inl hβ)

/-! ### Producing an index

The direction that matters: an arbitrary derivation can be *entered* into the
sized world. `Subtype` is a `Prop` and the motive `∃ n, SubtypeH n …` is a
`Prop` too, so this goes through `Subtype.recSub` without needing large
elimination — which is exactly why the index has to be reconstructed rather
than read off. -/

/-- Collect a pointwise existential over an index range into a single list of
    witnesses. This is what the rules with a list of premises need: each
    premise supplies its own index, and the conclusion sums them. -/
private theorem Values.exists_natList (k : Nat) (P : Nat → Nat → Prop)
    (h : ∀ i, i < k → ∃ n, P i n) :
    ∃ ns : List Nat, ∃ hlen : ns.length = k,
      ∀ i (hi : i < k), P i (ns[i]'(by omega)) := by
  induction k with
  | zero => exact ⟨[], rfl, fun i hi => absurd hi (by omega)⟩
  | succ k ih =>
      obtain ⟨ns, hlen, hns⟩ := ih (fun i hi => h i (by omega))
      obtain ⟨n, hn⟩ := h k (by omega)
      refine ⟨ns ++ [n], by simp [hlen], ?_⟩
      intro i hi
      by_cases hik : i < k
      · have hilt : i < ns.length := by omega
        have hget : (ns ++ [n])[i]'(by simp; omega) = ns[i]'hilt :=
          List.getElem_append_left hilt
        rw [hget]
        exact hns i hik
      · have hik' : i = k := by omega
        subst hik'
        have hget : (ns ++ [n])[ns.length]'(by simp) = n := by
          simp
        simp only [hlen] at hget ⊢
        rw [hget]
        exact hn

/-- An invariant sized derivation is a derivation at any variance, *at the same
    index*. This is the whole reason `SubtypeVH-Invariant` leaves its variance
    free: re-deriving the fact from `SubtypeV.of_both` would rebuild the node
    and change its size. -/
theorem SubtypeVH.of_invariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {τ τ' : Value} {n : Nat}
    (h : SubtypeVH D Δ n Γ .invariant τ τ') : SubtypeVH D Δ n Γ q τ τ' := by
  cases h with
  | invariant h h' => exact .invariant h h'

/-- **Reflexivity, expanded to the leaves.**

`Subtype-Refl` is a rule of the judgement, but the sized normal form has no such
axiom: only `Subtype-Literal` and `Subtype-Var` are reflexive, and every other
reflexive instance is built from the congruence rules, with `⊥` reached through
`Subtype-Bot`. This is the translation, and the only place where reflexivity
costs an induction on the type.

Confining reflexivity to the leaves is what makes the index meaningful: as an
axiom, `τ ≤ τ` would cost one node however large `τ` is, so two derivations
differing only in the types stored inside a `⊥` could have wildly different
sizes. Reserved conversions can still require extra diagonal steps when ghost
annotations are changed, so `SubtypeH.killRel` now produces an existential
replacement index. `SubtypeH.adtRefl` respects the structural cost: it is reflexivity at an
ADT node, but it still pays `1 + Σ ns` for the arguments, exactly like
`SubtypeH.adt`. -/
private theorem SubtypeH.reflH {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (v : Value) (Α : LftSet), ∃ n, SubtypeH D Δ n Γ Α v v := by
  intro v
  induction v using Value.induct with
  | lit _ => exact fun _ => ⟨1, .lit rfl rfl⟩
  | var _ => exact fun _ => ⟨1, .var rfl rfl⟩
  | symbolic s l => exact fun _ => ⟨2, .symbolicSubtype rfl rfl (.lit rfl rfl)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Α
      obtain ⟨n₀, h₀⟩ := ih₀ Α
      obtain ⟨n₁, h₁⟩ := ih₁ Α
      exact ⟨1 + n₀ + n₁, .ifThenElse rfl rfl h₀ h₁⟩
  | tuple τs ih =>
      intro Α
      obtain ⟨ns, hlen, hs⟩ := Values.exists_natList τs.length
        (fun i n => ∀ (hi : i < τs.length), SubtypeH D Δ n Γ Α τs[i] τs[i])
        (fun i hi => (ih τs[i] (List.getElem_mem hi) Α).imp (fun _ h _ => h))
      exact ⟨1 + ns.sum, .tuple rfl rfl rfl hlen (fun i hi => hs i hi hi)⟩
  | mutBorrow _ _ _ ihp ihc =>
      intro Α
      /- The two premises of `Subtype-MutableBorrow` are taken at `∅`: crossing a
         borrow forgets the enclosing target-side shared loans. -/
      obtain ⟨np, hp⟩ := ihp ∅
      obtain ⟨nc, hc⟩ := ihc _
      exact ⟨1 + np + nc, .mutBorrow rfl rfl (LftLe.refl rfl) hp hc⟩
  | shrBorrow _ _ _ =>
      exact fun _ => ⟨1, .shrBorrow rfl rfl (LftLe.refl rfl) (.refl rfl)⟩
  | mutLoan _ _ ih =>
      intro Α
      obtain ⟨n, h⟩ := ih Α
      exact ⟨1 + n, .mutLoan rfl rfl (LftLe.refl rfl) h⟩
  | shrLoan α _ ih =>
      intro Α
      obtain ⟨n, h⟩ := ih (insert α Α)
      exact ⟨1 + n, .shrLoan rfl rfl (LftLe.refl rfl) h⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro Α
      obtain ⟨np, hp⟩ := ihp ∅
      obtain ⟨nc, hc⟩ := ihc _
      obtain ⟨nf, hf⟩ := ihf Α
      exact ⟨_, .resLoan rfl rfl (.refl rfl) (.refl rfl) hp hc hf⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro Α
      obtain ⟨np, hp⟩ := ihp _
      obtain ⟨nf, hf⟩ := ihf ∅
      exact ⟨_, .resBorrow rfl rfl (.refl rfl) (.refl rfl) hp hf⟩
  | box _ ih =>
      intro Α
      obtain ⟨n, h⟩ := ih Α
      exact ⟨1 + n, .box rfl rfl h⟩
  | adt _ _ τs ih =>
      intro Α
      obtain ⟨ns, hlen, hs⟩ := Values.exists_natList τs.length
        (fun j n => ∀ (hj : j < τs.length),
          SubtypeVH D Δ n Γ .invariant τs[j] τs[j])
        (fun j hj => by
          obtain ⟨n, hn⟩ := ih τs[j] (List.getElem_mem hj) ∅
          exact ⟨1 + n + n, fun _ => .invariant hn hn⟩)
      exact ⟨1 + ns.sum, .adtRefl rfl rfl hlen (fun j hj => hs j hj hj)⟩
  | cons _ _ τs υs ihτ ihυ =>
      intro Α
      obtain ⟨ns, hlen, hs⟩ := Values.exists_natList υs.length
        (fun k n => ∀ (hk : k < υs.length), SubtypeH D Δ n Γ Α υs[k] υs[k])
        (fun k hk => (ihυ υs[k] (List.getElem_mem hk) Α).imp (fun _ h _ => h))
      exact ⟨1 + ns.sum, .cons rfl rfl rfl (fun _ _ => .refl rfl)
        rfl hlen (fun k hk => hs k hk hk)⟩
  | bot _ _ =>
      /- `Subtype-Bot` at a bottom source: the payload is only ever seen through
         `Compat`, so this step is independent of it. -/
      exact fun _ => ⟨1, .bot rfl rfl (.bot rfl)
        (Compat.symm (Compat.bot rfl (Compat.refl rfl)))⟩
  | fnPtr τs τ ihs ih =>
      intro Α
      obtain ⟨ns, hlen, hs⟩ := Values.exists_natList τs.length
        (fun k n => ∀ (hk : k < τs.length), SubtypeH D Δ n Γ ∅ τs[k] τs[k])
        (fun k hk => (ihs τs[k] (List.getElem_mem hk) ∅).imp (fun _ h _ => h))
      obtain ⟨n, h⟩ := ih ∅
      exact ⟨1 + ns.sum + n, .fnPtr rfl rfl rfl hlen (fun k hk => hs k hk hk) h⟩

/-- **Every derivation has a size.**  Together with `SubtypeH.toSubtype` this
    makes `SubtypeH` an exact stand-in for `Subtype` in proofs that need to
    recurse on a measured derivation. -/
private theorem Subtype.exists_sized {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁) :
    ∃ n, SubtypeH D Δ n Γ Α v₀ v₁ := by
  refine Subtype.recSub
    (motive_1 := fun Γ Α v₀ v₁ _ => ∃ n, SubtypeH D Δ n Γ Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => ∃ n, SubtypeVH D Δ n Γ q τ τ')
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h
  case literalValue =>
      intros; rename_i he₀ he₁
      exact ⟨1, .literalValue he₀ he₁⟩
  case symbolicElim =>
      intros; rename_i he₀ he₁
      exact ⟨1, .symbolicElim he₀ he₁⟩
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨1 + n, .symbolicSubtype he₀ he₁ hn⟩
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      obtain ⟨n₀, hn₀⟩ := ih₀
      obtain ⟨n₁, hn₁⟩ := ih₁
      exact ⟨1 + n₀ + n₁, .ifThenElse he₀ he₁ hn₀ hn₁⟩
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
      intro _ _ _ _ he₀
      subst he₀
      exact SubtypeH.reflH _ _
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf
      obtain ⟨np, hp⟩ := ihp
      obtain ⟨nc, hc⟩ := ihc
      obtain ⟨nf, hf⟩ := ihf
      exact ⟨_, .resLoan he₀ he₁ hα hβ hp hc hf⟩
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf
      obtain ⟨np, hp⟩ := ihp
      obtain ⟨nf, hf⟩ := ihf
      exact ⟨_, .resBorrow he₀ he₁ hα hβ hp hf⟩
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf _
      exact ⟨1, .resLoanActivate he₀ he₁ hd hcf hf⟩
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd
      exact ⟨1, .resBorrowActivate he₀ he₁ hd⟩
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf
      exact ⟨1, .resLoanDeadRight he₀ he₁ hd hpc hcf⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      exact ⟨1, .resBorrowRight he₀ he₁⟩
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁
      obtain ⟨n₀, h₀⟩ := ih₀
      obtain ⟨n₁, h₁⟩ := ih₁
      exact ⟨_, .transRule h₀ h₁⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ ihp ihc
      obtain ⟨n_p, hp⟩ := ihp
      obtain ⟨n_c, hc⟩ := ihc
      exact ⟨_, .mutBorrow he₀ he₁ hlft hp hc⟩
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft hss
      exact ⟨1, .shrBorrow he₀ he₁ hlft hss⟩
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .mutLoan he₀ he₁ hlft hn⟩
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .shrLoan he₀ he₁ hlft hn⟩
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .shrLoanSubsumed he₀ he₁ hmem hlft hn⟩
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .box he₀ he₁ hn⟩
  case tuple =>
      intro Γ Α _ _ τs τs' he₀ he₁ hlen _ ih
      obtain ⟨ns, hlenn, hns⟩ :=
        Values.exists_natList τs.length
          (fun i n => ∀ (hi : i < τs.length),
            SubtypeH D Δ n Γ Α τs[i] τs'[i])
          (fun i hi => by
            obtain ⟨n, hn⟩ := ih i hi
            exact ⟨n, fun _ => hn⟩)
      exact ⟨_, .tuple he₀ he₁ hlen hlenn (fun i hi => hns i hi hi)⟩
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc _
      exact ⟨1, .bot he₀ he₁ hf hc⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .mutLoanDeadLeft he₀ he₁ hdead hn⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .shrLoanDeadLeft he₀ he₁ hdead hn⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih _
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .mutLoanRight he₀ he₁ hn hf⟩
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .mutLoanSame he₀ he₁ hn⟩
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .shrLoanRight he₀ he₁ hn⟩
  case adt =>
      intro Γ _ _ _ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ _ ih
      obtain ⟨ns, hlenn, hns⟩ :=
        Values.exists_natList τs.length
          (fun j n => ∀ (hj : j < τs.length),
            SubtypeVH D Δ n Γ (T_d.tyVarVariance j) τs[j] τs'[j])
          (fun j hj => by
            obtain ⟨n, hn⟩ := ih j hj
            exact ⟨n, fun _ => hn⟩)
      exact ⟨_, .adt he₀ he₁ hd hlenα hα hlenτ hlenn (fun j hj => hns j hj hj)⟩
  case cons =>
      intro Γ Α _ _ _ _ _ _ υs υs' he₀ he₁ hlenτ hcompat hlenυ _ ih
      obtain ⟨ns, hlenn, hns⟩ :=
        Values.exists_natList υs.length
          (fun k n => ∀ (hk : k < υs.length),
            SubtypeH D Δ n Γ Α υs[k] υs'[k])
          (fun k hk => by
            obtain ⟨n, hn⟩ := ih k hk
            exact ⟨n, fun _ => hn⟩)
      exact ⟨_, .cons he₀ he₁ hlenτ hcompat hlenυ hlenn (fun k hk => hns k hk hk)⟩
  case consAdt =>
      intro Γ Α _ _ _ _ _ _ _ _ υs τf he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih
      obtain ⟨ns, hlenn, hns⟩ :=
        Values.exists_natList υs.length
          (fun k n => ∀ (hk : k < υs.length) (hk' : k < τf.length),
            SubtypeH D Δ n Γ Α υs[k] τf[k])
          (fun k hk => by
            obtain ⟨n, hn⟩ := ih k hk
            exact ⟨n, fun _ _ => hn⟩)
      exact ⟨_, .consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ hlenn
        (fun k hk => hns k hk hk (by omega))⟩
  case adtStruct =>
      intro Γ Α _ _ _ _ _ _ _ υs τf he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih
      obtain ⟨ns, hlenn, hns⟩ :=
        Values.exists_natList τf.length
          (fun k n => ∀ (hk : k < τf.length),
            SubtypeH D Δ n Γ Α τf[k] υs[k])
          (fun k hk => by
            obtain ⟨n, hn⟩ := ih k hk
            exact ⟨n, fun _ => hn⟩)
      exact ⟨_, .adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ hlenn
        (fun k hk => hns k hk hk)⟩
  case fnPtr =>
      intro Γ _ _ _ τs τs' _ _ he₀ he₁ hlen _ _ ihs ih
      obtain ⟨ns, hlenn, hns⟩ :=
        Values.exists_natList τs.length
          (fun k n => ∀ (hk : k < τs.length),
            SubtypeH D Δ n Γ ∅ τs'[k] τs[k])
          (fun k hk => by
            obtain ⟨n, hn⟩ := ihs k hk
            exact ⟨n, fun _ => hn⟩)
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .fnPtr he₀ he₁ hlen hlenn (fun k hk => hns k hk hk) hn⟩
  case covariant =>
      intro _ _ _ _ ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .covariant hn⟩
  case contravariant =>
      intro _ _ _ _ ih
      obtain ⟨n, hn⟩ := ih
      exact ⟨_, .contravariant hn⟩
  case invariant =>
      intro _ _ _ _ _ ih ih'
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn'⟩ := ih'
      exact ⟨_, .invariant hn hn'⟩
  case fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fResLoan | fResBorrow
    | fAdt | fCons | fStruct | fBot | fFnPtr =>
      intros; trivial

/-- The `SubtypeV` companion of `Subtype.exists_sized`. -/
private theorem SubtypeV.exists_sized {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {τ τ' : Value} (h : SubtypeV D Δ Γ q τ τ') :
    ∃ n, SubtypeVH D Δ n Γ q τ τ' := by
  cases h with
  | covariant h =>
      obtain ⟨n, hn⟩ := h.exists_sized
      exact ⟨_, .covariant hn⟩
  | contravariant h =>
      obtain ⟨n, hn⟩ := h.exists_sized
      exact ⟨_, .contravariant hn⟩
  | invariant h h' =>
      obtain ⟨n, hn⟩ := h.exists_sized
      obtain ⟨n', hn'⟩ := h'.exists_sized
      exact ⟨_, .invariant hn hn'⟩

/-- Expose existence of a size without fixing a representation-dependent index. -/
theorem Subtype.hasSize {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {a b : Value} (h : Subtype D Δ Γ Α a b) :
    ∃ n, SubtypeH D Δ n Γ Α a b :=
  h.exists_sized

end BorrowCheck.BC

end
