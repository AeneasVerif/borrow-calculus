/-
  BorrowCheck.BC.Proofs.TransFree — an enriched trans-free normal form of BC
  subtyping and cut elimination for `Subtype-Trans`.

  `BC.Subtype` carries `Subtype-Trans` as a *primitive* rule: a derivation may
  pass through an arbitrary, unbounded intermediate type conjured from thin
  air. That single rule is the sole obstacle to the LLBCα backward transport
  `transportSubtypeBackwardCore`: the pre-`b9fde8b` measure
  `transportWork + bcValueWork τ'` (which measures the *target* type) is
  well-founded for every rule *except* `Subtype-Trans`, whose intermediate type
  is unbounded.

  `SubtypeTF` retains the nonreserved rules of `Subtype` except `Subtype-Trans`,
  and adds the proof-only folded structure comparison `adtStructAdt`.
  Reserved congruences are retained; activation and reverse conversion are
  focused into continuation-carrying left/right rules. RL-left may first
  shorten its reservation to none; RB-right may increase it after reversing
  at none. Soundness derives both operations from the core rules.
  It retains the subtyping index `Α` — the lifetimes of the
  *target*-side shared loans enclosing the current position — and the rule
  `Subtype-SharedLoan-Subsumed` that reads it. Cut elimination is the pair

    * `SubtypeTF.toSubtype`  : `SubtypeTF … → Subtype …`               (soundness)
    * `Subtype.toTransFree`  : well-formed `Subtype … → SubtypeTF …`   (completeness)

  whose completeness `transRule` case is discharged by

    * `SubtypeTF.trans` : the trans-free judgement is closed under composition.

  Symbolic elimination also has a focused left rule: its continuation starts
  at the source's literal annotation. This represents elimination after
  symbolic widening without introducing an arbitrary intermediate type.
  `symbolicNormalizationRegression` checks the widening/elimination chain.

  The old literal no-Trans mirror was not closed under an empty structure's
  unfold/refold round trip. `adtStructAdt` represents that missing case.
  The positive regression below checks that round trip directly. Cut elimination
  uses finite height certificates and a focused lexicographic induction, rather
  than the size of types that may grow during recursive field instantiation.

  Core `SharedSubtype` now has primitive transitivity, so its transitivity
  theorem is not a trans-free cut-elimination precedent. That primitive rule
  cannot be used to establish `SubtypeTF.trans`. `Forgettable` is not mirrored —
  it appears only in premises, never
  recursed into here, and `Forgettable.of_subtype` is proved independently at an
  arbitrary `Α` — so, exactly as in `BC/Proofs/SubtypeH.lean`, plain
  `Forgettable` is used as-is, at the ambient index.
-/
module

public import BorrowCheck.BC.Proofs.SubtypeTransport
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.BC

mutual

/-- Subtyping without an unrestricted `Subtype-Trans` constructor, enriched
    with a folded structure comparison and focused reserved conversions.
    Recursive continuations retain their explicit height certificates. -/
inductive SubtypeTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → LftSet → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ τ : Value},
      v₀ = τ →
      SubtypeTF D Δ Γ Α v₀ τ
  | literalValue : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) → v₁ = lit.toType →
      SubtypeTF D Δ Γ Α v₀ v₁
  | symbolicElim : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit →
      SubtypeTF D Δ Γ Α v₀ v₁
  | symbolicSubtype : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      SubtypeTF D Δ Γ Α (.lit τ_lit) (.lit τ'_lit) →
      SubtypeTF D Δ Γ Α v₀ v₁
  | ifThenElse : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value}
      {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      SubtypeTF D Δ Γ Α τ₀ τ'₀ → SubtypeTF D Δ Γ Α τ₁ τ'₁ →
      SubtypeTF D Δ Γ Α v₀ v₁
  | ifThenElseElim : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ τ' τ₀ τ₁ : Value} {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ →
      SubtypeTF D Δ Γ Α τ₀ τ' → SubtypeTF D Δ Γ Α τ₁ τ' →
      SubtypeTF D Δ Γ Α v₀ τ'
  /-- Focus symbolic elimination at the literal annotation of the source. -/
  | symbolicLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      SubtypeTF D Δ Γ Α (.lit τ_lit) w →
      SubtypeTF D Δ Γ Α v w
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeTF D Δ Γ ∅ τ_c τ'_c →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype D Δ Γ τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      SubtypeTF D Δ Γ (insert β Α) τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  | resLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeTF D Δ Γ ∅ τ_c τ'_c →
      SubtypeTF D Δ Γ Α τ_f τ'_f →
      SubtypeTF D Δ Γ Α v₀ v₁
  | resBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeTF D Δ Γ ∅ τ_p τ'_p →
      SubtypeTF D Δ Γ ∅ τ'_f τ_f →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Focused activation after shortening the reservation to none. -/
  | resLoanLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p τ_c) →
      SubtypeTF D Δ Γ Α (.mutLoan β τ_f) v₁ →
      SubtypeTF D Δ Γ Α v₀ v₁
  | resBorrowLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      SubtypeTF D Δ Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      SubtypeTF D Δ Γ Α v₀ v₁
  | resLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeTF D Δ Γ Α v₀ (.mutLoan β τ_f) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Reverse at none, followed by the permitted increase of reservation α. -/
  | resBorrowRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeTF D Δ Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Subsumed -/
  | shrLoanSubsumed : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      β ∈ Α →
      LftLe Γ α β →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SubtypeTF D Δ Γ Α τs[i] τs'[i]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      Forgettable D Δ Γ Α false τ →
      Compat D τ_b τ →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ_p τ_c : Value},
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Forgettable D Δ Γ Α false v₀ →
      Compat D τ_p τ_c →
      Compat D v₀ (.mutBorrow α τ_p τ_c) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ : Value},
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Forgettable D Δ Γ Α false v₀ →
      Compat D v₀ (.shrBorrow α τ) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeTF D Δ (Γ.kill α) Α τ τ' →
      Forgettable D Δ Γ Α true τ →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Same -/
  | mutLoanSame : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SubtypeTF D Δ Γ (insert α Α) τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Adt -/
  | adt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T αs τs →
      v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Cons -/
  | cons : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeTF D Δ Γ Α υs[k] υs'[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Cons-Adt -/
  | consAdt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeTF D Δ Γ Α υs[k] τf[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Adt-Struct -/
  | adtStruct : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .adt T αs τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SubtypeTF D Δ Γ Α τf[k] υs[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Proof-only folded comparison via a structure's unfold/refold round trip.
      Metadata is compatible; instantiated fields carry the recursive comparison. -/
  | adtStructAdt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T αs τs →
      v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      αs.length = T_d.lifetimes.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SubtypeTF D Δ Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      SubtypeTF D Δ Γ Α v₀ v₁

/-- Trans-free mirror of `SubtypeV`. Like `SubtypeV` it carries no index; its
    three constructors call `SubtypeTF` at `∅`. -/
inductive SubtypeVTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Variance → Value → Value → Prop where
  /-- SubtypeV-Covariant -/
  | covariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SubtypeTF D Δ Γ ∅ τ τ' →
      SubtypeVTF D Δ Γ .covariant τ τ'
  /-- SubtypeV-Contravariant -/
  | contravariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SubtypeTF D Δ Γ ∅ τ' τ →
      SubtypeVTF D Δ Γ .contravariant τ τ'
  /-- SubtypeV-Invariant -/
  | invariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SubtypeTF D Δ Γ ∅ τ τ' →
      SubtypeTF D Δ Γ ∅ τ' τ →
      SubtypeVTF D Δ Γ .invariant τ τ'

end

/- Finite certificates count only auxiliary rule nodes. Core shared-subtyping
   and forgettability premises remain opaque leaves. Every recursive premise
   has the predecessor budget, including variance-companion premises. -/
mutual

private inductive SubtypeTFHeight (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → LftSet → Value → Value → Prop where
  | refl {n Γ Α v₀ τ} :
      v₀ = τ → SubtypeTFHeight D Δ (n + 1) Γ Α v₀ τ
  | literalValue {n Γ Α v₀ v₁ lit} :
      v₀ = .lit (.val lit) → v₁ = lit.toType →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | symbolicElim {n Γ Α v₀ v₁ s τ_lit} :
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | symbolicSubtype {n Γ Α v₀ v₁ s τ_lit τ'_lit} :
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      SubtypeTFHeight D Δ n Γ Α (.lit τ_lit) (.lit τ'_lit) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | ifThenElse {n Γ Α v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s} :
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      SubtypeTFHeight D Δ n Γ Α τ₀ τ'₀ → SubtypeTFHeight D Δ n Γ Α τ₁ τ'₁ →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | ifThenElseElim {n Γ Α v₀ τ' τ₀ τ₁ s} :
      v₀ = .ifThenElse s τ₀ τ₁ →
      SubtypeTFHeight D Δ n Γ Α τ₀ τ' → SubtypeTFHeight D Δ n Γ Α τ₁ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ τ'
  | symbolicLeft {n Γ Α v w s τ_lit} :
      v = .symbolic s τ_lit →
      SubtypeTFHeight D Δ n Γ Α (.lit τ_lit) w →
      SubtypeTFHeight D Δ (n + 1) Γ Α v w
  | mutBorrow {n Γ Α v₀ v₁ α β τ_p τ'_p τ_c τ'_c} :
      v₀ = .mutBorrow α τ_p τ_c → v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeTFHeight D Δ n Γ ∅ τ'_p τ_p →
      SubtypeTFHeight D Δ n Γ ∅ τ_c τ'_c →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrBorrow {n Γ Α v₀ v₁ α β τ τ'} :
      v₀ = .shrBorrow α τ → v₁ = .shrBorrow β τ' →
      LftGe Γ α β → SharedSubtype D Δ Γ τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoan {n Γ Α v₀ v₁ α β τ τ'} :
      v₀ = .mutLoan α τ → v₁ = .mutLoan β τ' →
      LftLe Γ α β → SubtypeTFHeight D Δ n Γ Α τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoan {n Γ Α v₀ v₁ α β τ τ'} :
      v₀ = .shrLoan α τ → v₁ = .shrLoan β τ' →
      LftLe Γ α β → SubtypeTFHeight D Δ n Γ (insert β Α) τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resLoan {n Γ Α v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f} :
      v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeTFHeight D Δ n Γ ∅ τ'_p τ_p →
      SubtypeTFHeight D Δ n Γ ∅ τ_c τ'_c →
      SubtypeTFHeight D Δ n Γ Α τ_f τ'_f →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resBorrow {n Γ Α v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f} :
      v₀ = .resBorrow α τ_p β τ_f → v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeTFHeight D Δ n Γ ∅ τ_p τ'_p →
      SubtypeTFHeight D Δ n Γ ∅ τ'_f τ_f →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resLoanLeft {n Γ Α v₀ v₁ α β τ_p τ_c τ_f} :
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p τ_c) →
      SubtypeTFHeight D Δ n Γ Α (.mutLoan β τ_f) v₁ →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resBorrowLeft {n Γ Α v₀ v₁ α β τ_p τ_f} :
      v₀ = .resBorrow α τ_p β τ_f → LftDead Γ α →
      SubtypeTFHeight D Δ n Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resLoanRight {n Γ Α v₀ v₁ α β τ_p τ_c τ_f} :
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeTFHeight D Δ n Γ Α v₀ (.mutLoan β τ_f) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resBorrowRight {n Γ Α v₀ v₁ α β τ_p τ_f} :
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeTFHeight D Δ n Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanSubsumed {n Γ Α v₀ v₁ α β τ τ'} :
      v₀ = .shrLoan α τ → v₁ = τ' → β ∈ Α → LftLe Γ α β →
      SubtypeTFHeight D Δ n Γ Α τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | box {n Γ Α v₀ v₁ τ τ'} :
      v₀ = .box τ → v₁ = .box τ' → SubtypeTFHeight D Δ n Γ Α τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | tuple {n Γ Α v₀ v₁ τs τs'} :
      v₀ = .tuple τs → v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), SubtypeTFHeight D Δ n Γ Α τs[i] τs'[i]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | bot {n Γ Α v₀ v₁ τ τ_b} :
      v₀ = τ → v₁ = .bot τ_b → Forgettable D Δ Γ Α false τ → Compat D τ_b τ →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutBorrowDeadRight {n Γ Α v₀ v₁ α τ_p τ_c} :
      v₁ = .mutBorrow α τ_p τ_c → LftDead Γ α →
      Forgettable D Δ Γ Α false v₀ → Compat D τ_p τ_c →
      Compat D v₀ (.mutBorrow α τ_p τ_c) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrBorrowDeadRight {n Γ Α v₀ v₁ α τ} :
      v₁ = .shrBorrow α τ → LftDead Γ α →
      Forgettable D Δ Γ Α false v₀ → Compat D v₀ (.shrBorrow α τ) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanDeadLeft {n Γ Α v₀ v₁ α τ τ'} :
      v₀ = .mutLoan α τ → v₁ = τ' → LftDead Γ α →
      SubtypeTFHeight D Δ n Γ Α τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanDeadLeft {n Γ Α v₀ v₁ α τ τ'} :
      v₀ = .shrLoan α τ → v₁ = τ' → LftDead Γ α →
      SubtypeTFHeight D Δ n Γ Α τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanRight {n Γ Α v₀ v₁ α τ τ'} :
      v₀ = τ → v₁ = .mutLoan α τ' →
      SubtypeTFHeight D Δ n (Γ.kill α) Α τ τ' → Forgettable D Δ Γ Α true τ →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanSame {n Γ Α v₀ v₁ α τ τ'} :
      v₀ = τ → v₁ = .mutLoan α τ' → SubtypeTFHeight D Δ n Γ Α τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanRight {n Γ Α v₀ v₁ α τ τ'} :
      v₀ = τ → v₁ = .shrLoan α τ' →
      SubtypeTFHeight D Δ n Γ (insert α Α) τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | adt {n Γ Α v₀ v₁ T T_d αs αs' τs τs'} :
      v₀ = .adt T αs τs → v₁ = .adt T αs' τs' → D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVTFHeight D Δ n Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | cons {n Γ Α v₀ v₁ T i τs τs' υs υs'} :
      v₀ = .cons T i τs υs → v₁ = .cons T i τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeTFHeight D Δ n Γ Α υs[k] υs'[k]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | consAdt {n Γ Α v₀ v₁ T T_d i αs' τs τs' υs τf} :
      v₀ = .cons T i τs υs → v₁ = .adt T αs' τs' → D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      i < T_d.constructors.length → T_d.fieldTypes i αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeTFHeight D Δ n Γ Α υs[k] τf[k]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | adtStruct {n Γ Α v₀ v₁ T T_d αs τs τs' υs τf} :
      v₀ = .adt T αs τs → v₁ = .cons T 0 τs' υs → D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length → T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf → (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SubtypeTFHeight D Δ n Γ Α τf[k] υs[k]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | adtStructAdt {n Γ Α v₀ v₁ T T_d αs αs' τs τs'} :
      v₀ = .adt T αs τs → v₁ = .adt T αs' τs' → D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      αs.length = T_d.lifetimes.length → αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SubtypeTFHeight D Δ n Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁

private inductive SubtypeVTFHeight (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → Variance → Value → Value → Prop where
  | covariant {n Γ τ τ'} :
      SubtypeTFHeight D Δ n Γ ∅ τ τ' →
      SubtypeVTFHeight D Δ (n + 1) Γ .covariant τ τ'
  | contravariant {n Γ τ τ'} :
      SubtypeTFHeight D Δ n Γ ∅ τ' τ →
      SubtypeVTFHeight D Δ (n + 1) Γ .contravariant τ τ'
  | invariant {n Γ τ τ'} :
      SubtypeTFHeight D Δ n Γ ∅ τ τ' → SubtypeTFHeight D Δ n Γ ∅ τ' τ →
      SubtypeVTFHeight D Δ (n + 1) Γ .invariant τ τ'

end

/-! ### Soundness — a trans-free derivation is a derivation -/

private theorem symbolicNormalizationRegression {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} :
    (Value.symbolic ⟨0⟩ (.val (.bool true))).WellFormed D Δ ∧
    SubtypeTF D Δ Γ Α (.symbolic ⟨0⟩ (.val (.bool true))) (.symbolic ⟨0⟩ .bool) ∧
    SubtypeTF D Δ Γ Α (.symbolic ⟨0⟩ .bool) (.lit .bool) ∧
    SubtypeTF D Δ Γ Α (.symbolic ⟨0⟩ (.val (.bool true))) (.lit .bool) := by
  exact ⟨by simp, .symbolicSubtype rfl rfl (.literalValue rfl rfl),
    .symbolicElim rfl rfl, .symbolicLeft rfl (.literalValue rfl rfl)⟩

/-- `SubtypeTF … → Subtype …`. The structural folded comparison maps to
    an unfold/refold round trip; the other rules map to their core twins. -/
theorem SubtypeTF.toSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ Α v₀ v₁) : Subtype D Δ Γ Α v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => Subtype D Δ Γ Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => SubtypeV D Δ Γ q τ τ')
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?covariant ?contravariant ?invariant h
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf
      exact .resLoan he₀ he₁ hα hβ ihp ihc ihf
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf
      exact .resBorrow he₀ he₁ hα hβ ihp ihf
  case resLoanLeft =>
      intros; rename_i he _ hcf hguard _ ih
      subst he
      exact .transRule
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl)
          (.refl rfl) (.refl rfl) (.refl rfl))
        (.transRule (.resLoanActivate rfl rfl .empty hcf hguard) ih)
  case resBorrowLeft =>
      intros; rename_i he hd _ ih
      exact .transRule (.resBorrowActivate he rfl hd) ih
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ ih
      exact .transRule ih (.resLoanDeadRight rfl he hd hpc hcf)
  case resBorrowRight =>
      intros; rename_i he _ ih
      exact .transRule ih
        (.transRule (.resBorrowDeadRight (α := none) rfl rfl .empty)
          (.resBorrow rfl he (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  case refl => intro _ _ _ _ he; exact .refl he
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih
      exact .symbolicSubtype he₀ he₁ ih
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁
      exact .ifThenElse he₀ he₁ ih₀ ih₁
  case ifThenElseElim =>
      intros; rename_i he hs₀ hs₁ ih₀ ih₁
      exact .ifThenElseElim he ih₀ ih₁
  case symbolicLeft =>
      intros; rename_i he hs ih
      exact .transRule (.symbolicElim he rfl) ih
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ ihp ihc
      exact .mutBorrow he₀ he₁ hlft ihp ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft hss
      exact .shrBorrow he₀ he₁ hlft hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      exact .mutLoan he₀ he₁ hlft ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      exact .shrLoan he₀ he₁ hlft ih
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih
      exact .shrLoanSubsumed he₀ he₁ hmem hlft ih
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih
      exact .box he₀ he₁ ih
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih
      exact .tuple he₀ he₁ hlen ih
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc
      exact .bot he₀ he₁ hf hc
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he hdead hf hpc hc
      exact .mutBorrowDeadRight he hdead hf hpc hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he hdead hf hc
      exact .shrBorrowDeadRight he hdead hf hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      exact .mutLoanDeadLeft he₀ he₁ hdead ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      exact .shrLoanDeadLeft he₀ he₁ hdead ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih
      exact .mutLoanRight he₀ he₁ ih hf
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      exact .mutLoanSame he₀ he₁ ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      exact .shrLoanRight he₀ he₁ ih
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ ihτ
      exact .adt he₀ he₁ hd hlenα hα hlenτ ihτ
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ
      exact .cons he₀ he₁ hlenτ hcompat hlenυ ihυ
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ
      exact .consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ ihυ
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ ihυ
  case adtStructAdt =>
      intro Γ Α v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hone hlenα hlenα' hlenτ hcompat _ ih
      have hu : Subtype D Δ Γ Α v₀ (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) :=
        .adtStruct he₀ rfl hd hlenα hone rfl (fun _ _ => .refl rfl)
          rfl rfl (fun _ _ => .refl rfl)
      have hn : 0 < T_d.constructors.length := by omega
      have hlenf : (T_d.fieldTypes 0 αs τs).length =
          (T_d.fieldTypes 0 αs' τs').length := by
        simp only [TypeDecl.fieldTypes, List.length_map]
      exact .transRule hu (.consAdt rfl he₁ hd hlenα' hlenτ hcompat hn rfl hlenf ih)
  case covariant => intro _ _ _ _ ih; exact .covariant ih
  case contravariant => intro _ _ _ _ ih; exact .contravariant ih
  case invariant => intro _ _ _ _ _ ih ih'; exact .invariant ih ih'

/-- The `SubtypeVTF` companion of `SubtypeTF.toSubtype`. -/
theorem SubtypeVTF.toSubtypeV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {τ τ' : Value} (h : SubtypeVTF D Δ Γ q τ τ') :
    SubtypeV D Δ Γ q τ τ' := by
  cases h with
  | covariant h => exact .covariant h.toSubtype
  | contravariant h => exact .contravariant h.toSubtype
  | invariant h h' => exact .invariant h.toSubtype h'.toSubtype

/-! ### Weakening — index-free mirror of `Subtype.mono` -/

/-- Trans-free subtyping is preserved by context weakening. -/
theorem SubtypeTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hΓΓ' : Ctx.Le Γ Γ') (h : SubtypeTF D Δ Γ Α v₀ v₁) :
    SubtypeTF D Δ Γ' Α v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeTF D Δ Γ' Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeVTF D Δ Γ' q τ τ')
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?covariant ?contravariant ?invariant h Γ' hΓΓ'
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf _ hΓ
      exact .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp _ hΓ) (ihc _ hΓ) (ihf _ hΓ)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf _ hΓ
      exact .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp _ hΓ) (ihf _ hΓ)
  case resLoanLeft =>
      intros; rename_i he hpc hcf hf _ ih _ hΓ
      exact .resLoanLeft he hpc hcf (hf.mono hΓ) (ih _ hΓ)
  case resBorrowLeft =>
      intros; rename_i he hd _ ih _ hΓ
      exact .resBorrowLeft he (hΓ.lftDead hd) (ih _ hΓ)
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ ih _ hΓ
      exact .resLoanRight he (hΓ.lftDead hd) hpc hcf (ih _ hΓ)
  case resBorrowRight =>
      intros; rename_i he _ ih _ hΓ
      exact .resBorrowRight he (ih _ hΓ)
  case refl => intro _ _ _ _ he₀ _ _; exact .refl he₀
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih Γ' hΓ
      exact .symbolicSubtype he₀ he₁ (ih Γ' hΓ)
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse he₀ he₁ (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case ifThenElseElim =>
      intros; rename_i he hs₀ hs₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElseElim he (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case symbolicLeft =>
      intros; rename_i he hs ih Γ' hΓ
      exact .symbolicLeft he (ih Γ' hΓ)
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ _ ihp ihc _ hΓ
      exact .mutBorrow he₀ he₁ (hΓ.lftLe hle) (ihp _ hΓ) (ihc _ hΓ)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _ hΓ
      exact .shrBorrow he₀ he₁ (hΓ.lftLe hle) (hss.mono hΓ)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ
      exact .mutLoan he₀ he₁ (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ
      exact .shrLoan he₀ he₁ (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih _ hΓ
      exact .shrLoanSubsumed he₀ he₁ hmem (hΓ.lftLe hle) (ih _ hΓ)
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .box he₀ he₁ (ih _ hΓ)
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih _ hΓ
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi _ hΓ)
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc _ hΓ
      exact .bot he₀ he₁ (hf.mono hΓ) hc
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he hdead hf hpc hc _ hΓ
      exact .mutBorrowDeadRight he (hΓ.lftDead hdead) (hf.mono hΓ) hpc hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he hdead hf hc _ hΓ
      exact .shrBorrowDeadRight he (hΓ.lftDead hdead) (hf.mono hΓ) hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ
      exact .mutLoanDeadLeft he₀ he₁ (hΓ.lftDead hdead) (ih _ hΓ)
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ
      exact .shrLoanDeadLeft he₀ he₁ (hΓ.lftDead hdead) (ih _ hΓ)
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih _ hΓ
      exact .mutLoanRight he₀ he₁ (ih _ (hΓ.kill _)) (hf.mono hΓ)
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .mutLoanSame he₀ he₁ (ih _ hΓ)
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .shrLoanRight he₀ he₁ (ih _ hΓ)
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ ih _ hΓ
      exact .adt he₀ he₁ hd hlenα (fun i hi => LftComp.mono hΓ (hα i hi))
        hlenτ (fun j hj => ih j hj _ hΓ)
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ _ hΓ
      exact .cons he₀ he₁ hlenτ hcompat hlenυ (fun k hk => ihυ k hk _ hΓ)
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ _ hΓ
      exact .consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ _ hΓ
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case adtStructAdt =>
      intros; rename_i he₀ he₁ hd hone hlenα hlenα' hlenτ hcompat _ ih _ hΓ
      exact .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hcompat
        (fun k hk => ih k hk _ hΓ)
  case covariant => intro _ _ _ _ ih _ hΓ; exact .covariant (ih _ hΓ)
  case contravariant => intro _ _ _ _ ih _ hΓ; exact .contravariant (ih _ hΓ)
  case invariant =>
      intro _ _ _ _ _ ih ih' _ hΓ; exact .invariant (ih _ hΓ) (ih' _ hΓ)

/-- The `SubtypeVTF` companion of `SubtypeTF.mono`. -/
private theorem SubtypeVTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {τ τ' : Value} (hΓΓ' : Ctx.Le Γ Γ')
    (h : SubtypeVTF D Δ Γ q τ τ') : SubtypeVTF D Δ Γ' q τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓΓ')
  | contravariant h => exact .contravariant (h.mono hΓΓ')
  | invariant h h' => exact .invariant (h.mono hΓΓ') (h'.mono hΓΓ')

/-! ### Retargeting the enclosing shared-loan index

`Subtype` splits index retargeting into two lemmas: `Subtype.change_alpha`
keeps a lifetime or drops a *dead* one, `Subtype.relax_alpha` replaces a
lifetime by a *longer* one. `SubtypeTF.trans` needs both halves at once — the
`Subtype-SharedLoan`/`Subtype-SharedLoan` composition relaxes `insert β Α` to
`insert γ Α'` along `Γ ⊢ β ≤ γ`, while the
`Subtype-SharedLoan`/`Subtype-SharedLoan-Dead-Left` composition drops `β` from
`insert β Α` because it is dead — so the trans-free mirror takes their union as
its primitive. -/

/-- `AlphaRetarget Γ Α Α'`: every enclosing target-side shared loan recorded in
    `Α` is either dead in `Γ` or subsumed by one recorded in `Α'`. This is
    exactly the side condition of `Forgettable.change_alpha` at
    `inside = false`, which is what the four `Forgettable` premises of
    `SubtypeTF` need. -/
abbrev AlphaRetarget (Γ : LftCtx) (Α Α' : LftSet) : Prop :=
  ∀ β ∈ Α, LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ

/-- Every lifetime subsumes itself. -/
theorem AlphaRetarget.same {Γ : LftCtx} {Α : LftSet} : AlphaRetarget Γ Α Α :=
  fun β hβ => Or.inr ⟨β, hβ, LftLe.refl rfl⟩

/-- A larger target index retargets from a smaller source index. -/
theorem AlphaRetarget.of_subset {Γ : LftCtx} {Α Α' : LftSet} (hsub : Α ⊆ Α') :
    AlphaRetarget Γ Α Α' :=
  fun β hβ => Or.inr ⟨β, hsub hβ, LftLe.refl rfl⟩

/-- The empty index retargets to anything. -/
theorem AlphaRetarget.empty {Γ : LftCtx} {Α : LftSet} : AlphaRetarget Γ ∅ Α :=
  AlphaRetarget.of_subset (Finset.empty_subset Α)

/-- The side condition survives context weakening: both `LftDead` and `LftLe`
    do. -/
theorem AlphaRetarget.mono {Γ Γ' : LftCtx} {Α Α' : LftSet} (hΓ : Ctx.Le Γ Γ')
    (h : AlphaRetarget Γ Α Α') : AlphaRetarget Γ' Α Α' := by
  intro β hβ
  rcases h β hβ with hdead | ⟨γ, hmem, hle⟩
  · exact Or.inl (hΓ.lftDead hdead)
  · exact Or.inr ⟨γ, hmem, hΓ.lftLe hle⟩

/-- The side condition survives killing a lifetime — what
    `Subtype-MutableLoan-Right` needs, since its premise sits under `Γ[α? ↦ †]`. -/
theorem AlphaRetarget.kill {Γ : LftCtx} {Α Α' : LftSet} (h : AlphaRetarget Γ Α Α')
    (α : Option Lifetime) : AlphaRetarget (Γ.kill α) Α Α' :=
  h.mono (Ctx.Le.kill_self Γ α)

/-- Retargeting under a shared loan: the innermost element moves up the
    lifetime order, the rest retarget as before. -/
theorem AlphaRetarget.insert_le {Γ : LftCtx} {Α Α' : LftSet} {β β' : Option Lifetime}
    (h : AlphaRetarget Γ Α Α') (hle : LftLe Γ β β') :
    AlphaRetarget Γ (insert β Α) (insert β' Α') := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  · exact Or.inr ⟨β', Finset.mem_insert_self _ _, hle⟩
  · rcases h γ hγ with hdead | ⟨δ, hmem, hle'⟩
    · exact Or.inl hdead
    · exact Or.inr ⟨δ, Finset.mem_insert_of_mem hmem, hle'⟩

/-- Retargeting away the innermost element, which is discharged on its own. -/
theorem AlphaRetarget.insert_head {Γ : LftCtx} {Α Α' : LftSet} {β : Option Lifetime}
    (h : AlphaRetarget Γ Α Α')
    (hβ : LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) :
    AlphaRetarget Γ (insert β Α) Α' := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  · exact hβ
  · exact h γ hγ

/-- Retargeting away a *dead* innermost element. -/
theorem AlphaRetarget.insert_dead {Γ : LftCtx} {Α Α' : LftSet} {β : Option Lifetime}
    (h : AlphaRetarget Γ Α Α') (hdead : LftDead Γ β) :
    AlphaRetarget Γ (insert β Α) Α' :=
  h.insert_head (Or.inl hdead)

/-- Adding an element to the target index only helps. -/
theorem AlphaRetarget.insert_right {Γ : LftCtx} {Α Α' : LftSet}
    (h : AlphaRetarget Γ Α Α') (γ : Option Lifetime) :
    AlphaRetarget Γ Α (insert γ Α') := by
  intro δ hδ
  rcases h δ hδ with hdead | ⟨ε, hmem, hle⟩
  · exact Or.inl hdead
  · exact Or.inr ⟨ε, Finset.mem_insert_of_mem hmem, hle⟩

/-- The side condition of `Forgettable.change_alpha` is weaker. -/
theorem AlphaRetarget.forgettable {Γ : LftCtx} {Α Α' : LftSet} {inside : Bool}
    (h : AlphaRetarget Γ Α Α') :
    ∀ β ∈ Α, inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ :=
  fun β hβ => Or.inr (h β hβ)

/-- **Retargeting the enclosing shared-loan index of a trans-free derivation.**
    The union of `Subtype.change_alpha` and `Subtype.relax_alpha`. -/
theorem SubtypeTF.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : SubtypeTF D Δ Γ Α v₀ v₁) (hΑ : AlphaRetarget Γ Α Α') :
    SubtypeTF D Δ Γ Α' v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ Α' : LftSet, AlphaRetarget Γ Α Α' → SubtypeTF D Δ Γ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?covariant ?contravariant ?invariant h Α' hΑ
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp hc _ _ _ ihf Α'' hΑ''
      exact .resLoan he₀ he₁ hα hβ hp hc (ihf Α'' hΑ'')
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ hp hf _ _ _ _
      exact .resBorrow he₀ he₁ hα hβ hp hf
  case resLoanLeft =>
      intros; rename_i he hpc hcf hf _ ih Α'' hΑ''
      exact .resLoanLeft he hpc hcf hf (ih Α'' hΑ'')
  case resBorrowLeft =>
      intros; rename_i he hd _ ih Α'' hΑ''
      exact .resBorrowLeft he hd (ih Α'' hΑ'')
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ ih Α'' hΑ''
      exact .resLoanRight he hd hpc hcf (ih Α'' hΑ'')
  case resBorrowRight =>
      intros; rename_i he _ ih Α'' hΑ''
      exact .resBorrowRight he (ih Α'' hΑ'')
  case refl => intro _ _ _ _ he₀ _ _; exact .refl he₀
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih Α' hΑ
      exact .symbolicSubtype he₀ he₁ (ih Α' hΑ)
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ Α' hΑ
      exact .ifThenElse he₀ he₁ (ih₀ Α' hΑ) (ih₁ Α' hΑ)
  case ifThenElseElim =>
      intros; rename_i he hs₀ hs₁ ih₀ ih₁ Α' hΑ
      exact .ifThenElseElim he (ih₀ Α' hΑ) (ih₁ Α' hΑ)
  case symbolicLeft =>
      intros; rename_i he hs ih Α' hΑ
      exact .symbolicLeft he (ih Α' hΑ)
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hp hc _ _ _ _
      exact .mutBorrow he₀ he₁ hle hp hc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _ _
      exact .shrBorrow he₀ he₁ hle hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih Α'' hΑ''
      exact .mutLoan he₀ he₁ hle (ih Α'' hΑ'')
  case shrLoan =>
      intro _ _ _ _ _ β _ _ he₀ he₁ hle _ ih Α'' hΑ''
      exact .shrLoan he₀ he₁ hle (ih (insert β Α'') (hΑ''.insert_le (LftLe.refl rfl)))
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih Α'' hΑ''
      rcases hΑ'' _ hmem with hdead | ⟨β', hmem', hle'⟩
      · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hdead hle) (ih Α'' hΑ'')
      · exact .shrLoanSubsumed he₀ he₁ hmem' (LftLe.trans hle hle') (ih Α'' hΑ'')
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .box he₀ he₁ (ih Α'' hΑ'')
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih Α'' hΑ''
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi Α'' hΑ'')
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc _ hΑ''
      exact .bot he₀ he₁ (hf.change_alpha hΑ''.forgettable) hc
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he hdead hf hpc hc _ hΑ''
      exact .mutBorrowDeadRight he hdead (hf.change_alpha hΑ''.forgettable) hpc hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he hdead hf hc _ hΑ''
      exact .shrBorrowDeadRight he hdead (hf.change_alpha hΑ''.forgettable) hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih Α'' hΑ''
      exact .mutLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih Α'' hΑ''
      exact .shrLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case mutLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ hf ih Α'' hΑ''
      exact .mutLoanRight he₀ he₁ (ih Α'' (hΑ''.kill α)) hf.change_alpha_inside
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .mutLoanSame he₀ he₁ (ih Α'' hΑ'')
  case shrLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .shrLoanRight he₀ he₁ (ih (insert α Α'') (hΑ''.insert_le (LftLe.refl rfl)))
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ hτ _ _ _
      exact .adt he₀ he₁ hd hlenα hα hlenτ hτ
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ Α'' hΑ''
      exact .cons he₀ he₁ hlenτ hcompat hlenυ (fun k hk => ihυ k hk Α'' hΑ'')
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ Α'' hΑ''
      exact .consAdt he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ Α'' hΑ''
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case adtStructAdt =>
      intros; rename_i he₀ he₁ hd hone hlenα hlenα' hlenτ hcompat _ ih Α'' hΑ''
      exact .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hcompat
        (fun k hk => ih k hk Α'' hΑ'')
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- **Weakening in `Α`.** -/
theorem SubtypeTF.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : SubtypeTF D Δ Γ Α v₀ v₁) (hsub : Α ⊆ Α') :
    SubtypeTF D Δ Γ Α' v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.of_subset hsub)

/-- A derivation with no enclosing shared loan is a derivation at any `Α`. -/
theorem SubtypeTF.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ ∅ v₀ v₁) :
    SubtypeTF D Δ Γ Α v₀ v₁ :=
  h.mono_alpha (Finset.empty_subset Α)

/-- Moving the innermost element of the index up the lifetime order. -/
theorem SubtypeTF.relax_insert {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β β' : Option Lifetime} {v₀ v₁ : Value}
    (h : SubtypeTF D Δ Γ (insert β Α) v₀ v₁) (hle : LftLe Γ β β') :
    SubtypeTF D Δ Γ (insert β' Α) v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.same.insert_le hle)

/-! ### Compatibility and well-formedness, routed through soundness -/

private theorem SubtypeTFHeight.erase {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : SubtypeTFHeight D Δ n Γ Α v w) : SubtypeTF D Δ Γ Α v w := by
  refine SubtypeTFHeight.rec
    (motive_1 := fun _ Γ Α v w _ => SubtypeTF D Δ Γ Α v w)
    (motive_2 := fun _ Γ p v w _ => SubtypeVTF D Δ Γ p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?covariant ?contravariant ?invariant h
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf
    exact .resLoan he₀ he₁ hα hβ ihp ihc ihf
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf
    exact .resBorrow he₀ he₁ hα hβ ihp ihf
  case resLoanLeft =>
    intros; rename_i he hpc hcf hf _ ih
    exact .resLoanLeft he hpc hcf hf ih
  case resBorrowLeft =>
    intros; rename_i he hd _ ih
    exact .resBorrowLeft he hd ih
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ ih
    exact .resLoanRight he hd hpc hcf ih
  case resBorrowRight =>
    intros; rename_i he _ ih
    exact .resBorrowRight he ih
  case refl => intros; rename_i he; exact .refl he
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih
      exact .symbolicSubtype he₀ he₁ ih
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁
      exact .ifThenElse he₀ he₁ ih₀ ih₁
  case ifThenElseElim =>
      intros; rename_i he hs₀ hs₁ ih₀ ih₁
      exact .ifThenElseElim he ih₀ ih₁
  case symbolicLeft =>
      intros; rename_i he hs ih
      exact .symbolicLeft he ih
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ ihp ihc
    exact .mutBorrow he₀ he₁ hle ihp ihc
  case shrBorrow =>
    intros; rename_i he₀ he₁ hle hs
    exact .shrBorrow he₀ he₁ hle hs
  case mutLoan =>
    intros; rename_i he₀ he₁ hle _ ih
    exact .mutLoan he₀ he₁ hle ih
  case shrLoan =>
    intros; rename_i he₀ he₁ hle _ ih
    exact .shrLoan he₀ he₁ hle ih
  case shrLoanSubsumed =>
    intros; rename_i he₀ he₁ hm hle _ ih
    exact .shrLoanSubsumed he₀ he₁ hm hle ih
  case box => intros; rename_i he₀ he₁ _ ih; exact .box he₀ he₁ ih
  case tuple => intros; rename_i he₀ he₁ hn _ ih; exact .tuple he₀ he₁ hn ih
  case bot => intros; rename_i he₀ he₁ hf hc; exact .bot he₀ he₁ hf hc
  case mutBorrowDeadRight =>
    intros; rename_i he hd hf hpc hc
    exact .mutBorrowDeadRight he hd hf hpc hc
  case shrBorrowDeadRight =>
    intros; rename_i he hd hf hc
    exact .shrBorrowDeadRight he hd hf hc
  case mutLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih
    exact .mutLoanDeadLeft he₀ he₁ hd ih
  case shrLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih
    exact .shrLoanDeadLeft he₀ he₁ hd ih
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ hf ih
    exact .mutLoanRight he₀ he₁ ih hf
  case mutLoanSame =>
    intros; rename_i he₀ he₁ _ ih
    exact .mutLoanSame he₀ he₁ ih
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih
    exact .shrLoanRight he₀ he₁ ih
  case adt =>
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ ih
    exact .adt he₀ he₁ hd hnα hl hnτ ih
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ ih
    exact .cons he₀ he₁ hnτ hc hnυ ih
  case consAdt =>
    intros; rename_i he₀ he₁ hd hnα hnτ hc hi hf hnυ _ ih
    exact .consAdt he₀ he₁ hd hnα hnτ hc hi hf hnυ ih
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hnα hone hnτ hc hf hnυ _ ih
    exact .adtStruct he₀ he₁ hd hnα hone hnτ hc hf hnυ ih
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hnα hnα' hnτ hc _ ih
    exact .adtStructAdt he₀ he₁ hd hone hnα hnα' hnτ hc ih
  case covariant => intros; rename_i _ ih; exact .covariant ih
  case contravariant => intros; rename_i _ ih; exact .contravariant ih
  case invariant => intros; rename_i _ _ ih ih'; exact .invariant ih ih'

private theorem SubtypeTFHeight.pos {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : SubtypeTFHeight D Δ n Γ Α v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem SubtypeVTFHeight.pos {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {p : Variance} {v w : Value}
    (h : SubtypeVTFHeight D Δ n Γ p v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem SubtypeTFHeight.transport {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : SubtypeTFHeight D Δ n Γ Α v w) :
    ∀ {m Γ' Α'}, n ≤ m → Ctx.Le Γ Γ' → AlphaRetarget Γ' Α Α' →
      SubtypeTFHeight D Δ m Γ' Α' v w := by
  refine SubtypeTFHeight.rec
    (motive_1 := fun n Γ Α v w _ =>
      ∀ {m Γ' Α'}, n ≤ m → Ctx.Le Γ Γ' → AlphaRetarget Γ' Α Α' →
        SubtypeTFHeight D Δ m Γ' Α' v w)
    (motive_2 := fun n Γ p v w _ =>
      ∀ {m Γ'}, n ≤ m → Ctx.Le Γ Γ' → SubtypeVTFHeight D Δ m Γ' p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?covariant ?contravariant ?invariant h
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp (by omega) hΓ AlphaRetarget.empty)
      (ihc (by omega) hΓ AlphaRetarget.empty) (ihf (by omega) hΓ hΑ)
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp (by omega) hΓ AlphaRetarget.empty) (ihf (by omega) hΓ AlphaRetarget.empty)
  case resLoanLeft =>
    intros; rename_i he hpc hcf hf _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoanLeft he hpc hcf (hf.mono hΓ) (ih (by omega) hΓ hΑ)
  case resBorrowLeft =>
    intros; rename_i he hd _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrowLeft he (hΓ.lftDead hd) (ih (by omega) hΓ hΑ)
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoanRight he (hΓ.lftDead hd) hpc hcf (ih (by omega) hΓ hΑ)
  case resBorrowRight =>
    intros; rename_i he _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrowRight he (ih (by omega) hΓ hΑ)
  case refl =>
    intro n Γ Α v τ he m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .refl he
  case literalValue =>
    intros; rename_i he₀ he₁ m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .literalValue he₀ he₁
  case symbolicElim =>
    intros; rename_i he₀ he₁ m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .symbolicElim he₀ he₁
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ hs ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .symbolicSubtype he₀ he₁ (ih (by omega) hΓ hΑ)
  case ifThenElse =>
    intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .ifThenElse he₀ he₁ (ih₀ (by omega) hΓ hΑ) (ih₁ (by omega) hΓ hΑ)
  case ifThenElseElim =>
    intros; rename_i he hs₀ hs₁ ih₀ ih₁ m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .ifThenElseElim he (ih₀ (by omega) hΓ hΑ) (ih₁ (by omega) hΓ hΑ)
  case symbolicLeft =>
    intros; rename_i he hs ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .symbolicLeft he (ih (by omega) hΓ hΑ)
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ ihp ihc m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutBorrow he₀ he₁ (hΓ.lftLe hle)
      (ihp (by omega) hΓ AlphaRetarget.empty) (ihc (by omega) hΓ AlphaRetarget.empty)
  case shrBorrow =>
    intros; rename_i he₀ he₁ hle hs m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrBorrow he₀ he₁ (hΓ.lftLe hle) (hs.mono hΓ)
  case mutLoan =>
    intros; rename_i he₀ he₁ hle _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoan he₀ he₁ (hΓ.lftLe hle) (ih (by omega) hΓ hΑ)
  case shrLoan =>
    intros; rename_i he₀ he₁ hle _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrLoan he₀ he₁ (hΓ.lftLe hle)
      (ih (by omega) hΓ (hΑ.insert_le (.refl rfl)))
  case shrLoanSubsumed =>
    intros; rename_i he₀ he₁ hm hle _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rcases hΑ _ hm with hd | ⟨β', hm', hle'⟩
    · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hd (hΓ.lftLe hle))
        (ih (by omega) hΓ hΑ)
    · exact .shrLoanSubsumed he₀ he₁ hm' (LftLe.trans (hΓ.lftLe hle) hle')
        (ih (by omega) hΓ hΑ)
  case box =>
    intros; rename_i he₀ he₁ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .box he₀ he₁ (ih (by omega) hΓ hΑ)
  case tuple =>
    intros; rename_i he₀ he₁ hlen _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .tuple he₀ he₁ hlen (fun i hi => ih i hi (by omega) hΓ hΑ)
  case bot =>
    intros; rename_i he₀ he₁ hf hc m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .bot he₀ he₁ ((hf.mono hΓ).change_alpha hΑ.forgettable) hc
  case mutBorrowDeadRight =>
    intros; rename_i he hd hf hpc hc m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutBorrowDeadRight he (hΓ.lftDead hd)
      ((hf.mono hΓ).change_alpha hΑ.forgettable) hpc hc
  case shrBorrowDeadRight =>
    intros; rename_i he hd hf hc m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrBorrowDeadRight he (hΓ.lftDead hd)
      ((hf.mono hΓ).change_alpha hΑ.forgettable) hc
  case mutLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanDeadLeft he₀ he₁ (hΓ.lftDead hd) (ih (by omega) hΓ hΑ)
  case shrLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrLoanDeadLeft he₀ he₁ (hΓ.lftDead hd) (ih (by omega) hΓ hΑ)
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ hf ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanRight he₀ he₁ (ih (by omega) (hΓ.kill _) (hΑ.kill _))
      (hf.mono hΓ).change_alpha_inside
  case mutLoanSame =>
    intros; rename_i he₀ he₁ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanSame he₀ he₁ (ih (by omega) hΓ hΑ)
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrLoanRight he₀ he₁ (ih (by omega) hΓ (hΑ.insert_le (.refl rfl)))
  case adt =>
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adt he₀ he₁ hd hnα (fun i hi => LftComp.mono hΓ (hl i hi)) hnτ
      (fun j hj => ih j hj (by omega) hΓ)
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .cons he₀ he₁ hnτ hc hnυ (fun k hk => ih k hk (by omega) hΓ hΑ)
  case consAdt =>
    intros; rename_i he₀ he₁ hd hnα hnτ hc hi hf hnυ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .consAdt he₀ he₁ hd hnα hnτ hc hi hf hnυ (fun k hk => ih k hk (by omega) hΓ hΑ)
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hnα hone hnτ hc hf hnυ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adtStruct he₀ he₁ hd hnα hone hnτ hc hf hnυ
      (fun k hk => ih k hk (by omega) hΓ hΑ)
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hnα hnα' hnτ hc _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adtStructAdt he₀ he₁ hd hone hnα hnα' hnτ hc
      (fun k hk => ih k hk (by omega) hΓ hΑ)
  case covariant =>
    intros; rename_i _ ih m Γ' hn hΓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .covariant (ih (by omega) hΓ AlphaRetarget.empty)
  case contravariant =>
    intros; rename_i _ ih m Γ' hn hΓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .contravariant (ih (by omega) hΓ AlphaRetarget.empty)
  case invariant =>
    intros; rename_i _ _ ih ih' m Γ' hn hΓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .invariant (ih (by omega) hΓ AlphaRetarget.empty)
      (ih' (by omega) hΓ AlphaRetarget.empty)

private theorem SubtypeTFHeight.widen {D : DeclCtx} {Δ : TyVarCtx}
    {n m : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : SubtypeTFHeight D Δ n Γ Α v w) (hn : n ≤ m) :
    SubtypeTFHeight D Δ m Γ Α v w :=
  h.transport hn (Ctx.Le.refl Γ) AlphaRetarget.same

private theorem SubtypeVTFHeight.widen {D : DeclCtx} {Δ : TyVarCtx}
    {n m : Nat} {Γ : LftCtx} {p : Variance} {v w : Value}
    (h : SubtypeVTFHeight D Δ n Γ p v w) (hn : n ≤ m) :
    SubtypeVTFHeight D Δ m Γ p v w := by
  have hm : m ≠ 0 := by have := h.pos; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  cases h with
  | covariant h => exact .covariant (h.widen (by omega))
  | contravariant h => exact .contravariant (h.widen (by omega))
  | invariant h h' => exact .invariant (h.widen (by omega)) (h'.widen (by omega))

private theorem finiteUniformBound {N : Nat} {P : Fin N → Nat → Prop}
    (hmono : ∀ i n m, n ≤ m → P i n → P i m)
    (h : ∀ i, ∃ n, P i n) : ∃ n, ∀ i, P i n := by
  induction N with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ N ih =>
    obtain ⟨n₀, hn₀⟩ := h 0
    obtain ⟨n₁, hn₁⟩ := ih
      (fun i n m hnm hp => hmono i.succ n m hnm hp) (fun i => h i.succ)
    refine ⟨max n₀ n₁, ?_⟩
    intro i
    exact Fin.cases
      (hmono 0 n₀ _ (Nat.le_max_left _ _) hn₀)
      (fun j => hmono j.succ n₁ _ (Nat.le_max_right _ _) (hn₁ j)) i

private theorem SubtypeTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v w : Value} (h : SubtypeTF D Δ Γ Α v w) :
    ∃ n, SubtypeTFHeight D Δ n Γ Α v w := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v w _ => ∃ n, SubtypeTFHeight D Δ n Γ Α v w)
    (motive_2 := fun Γ p v w _ => ∃ n, SubtypeVTFHeight D Δ n Γ p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?covariant ?contravariant ?invariant h
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf
    obtain ⟨np, hp⟩ := ihp
    obtain ⟨nc, hc⟩ := ihc
    obtain ⟨nf, hf⟩ := ihf
    exact ⟨np + nc + nf + 1, .resLoan he₀ he₁ hα hβ
      (hp.widen (by omega)) (hc.widen (by omega)) (hf.widen (by omega))⟩
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf
    obtain ⟨np, hp⟩ := ihp
    obtain ⟨nf, hf⟩ := ihf
    exact ⟨np + nf + 1, .resBorrow he₀ he₁ hα hβ
      (hp.widen (by omega)) (hf.widen (by omega))⟩
  case resLoanLeft =>
    intros; rename_i he hpc hcf hf _ ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resLoanLeft he hpc hcf hf hn⟩
  case resBorrowLeft =>
    intros; rename_i he hd _ ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resBorrowLeft he hd hn⟩
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resLoanRight he hd hpc hcf hn⟩
  case resBorrowRight =>
    intros; rename_i he _ ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resBorrowRight he hn⟩
  case refl => intros; rename_i he; exact ⟨1, .refl he⟩
  case symbolicLeft =>
    intros; rename_i he hs ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .symbolicLeft he hn⟩
  case literalValue => intros; exact ⟨1, .literalValue (by assumption) (by assumption)⟩
  case symbolicElim => intros; exact ⟨1, .symbolicElim (by assumption) (by assumption)⟩
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ hs ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .symbolicSubtype he₀ he₁ hn⟩
  case ifThenElse =>
    intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁
    obtain ⟨n₀, hn₀⟩ := ih₀
    obtain ⟨n₁, hn₁⟩ := ih₁
    exact ⟨max n₀ n₁ + 1, .ifThenElse he₀ he₁
      (hn₀.widen (Nat.le_max_left ..)) (hn₁.widen (Nat.le_max_right ..))⟩
  case ifThenElseElim =>
    intros; rename_i he hs₀ hs₁ ih₀ ih₁
    obtain ⟨n₀, hn₀⟩ := ih₀
    obtain ⟨n₁, hn₁⟩ := ih₁
    exact ⟨max n₀ n₁ + 1, .ifThenElseElim he
      (hn₀.widen (Nat.le_max_left ..)) (hn₁.widen (Nat.le_max_right ..))⟩
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ ihp ihc
    obtain ⟨np, hp⟩ := ihp
    obtain ⟨nc, hc⟩ := ihc
    exact ⟨max np nc + 1, .mutBorrow he₀ he₁ hle
      (hp.widen (Nat.le_max_left _ _)) (hc.widen (Nat.le_max_right _ _))⟩
  case shrBorrow =>
    intros; rename_i he₀ he₁ hle hs
    exact ⟨1, .shrBorrow he₀ he₁ hle hs⟩
  case mutLoan =>
    intros; rename_i he₀ he₁ hle _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .mutLoan he₀ he₁ hle h⟩
  case shrLoan =>
    intros; rename_i he₀ he₁ hle _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .shrLoan he₀ he₁ hle h⟩
  case shrLoanSubsumed =>
    intros; rename_i he₀ he₁ hm hle _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .shrLoanSubsumed he₀ he₁ hm hle h⟩
  case box =>
    intros; rename_i he₀ he₁ _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .box he₀ he₁ h⟩
  case tuple =>
    intros; rename_i he₀ he₁ hlen _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .tuple he₀ he₁ hlen (fun i hi => hs ⟨i, hi⟩)⟩
  case bot => intros; rename_i he₀ he₁ hf hc; exact ⟨1, .bot he₀ he₁ hf hc⟩
  case mutBorrowDeadRight =>
    intros; rename_i he hd hf hpc hc
    exact ⟨1, .mutBorrowDeadRight he hd hf hpc hc⟩
  case shrBorrowDeadRight =>
    intros; rename_i he hd hf hc
    exact ⟨1, .shrBorrowDeadRight he hd hf hc⟩
  case mutLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .mutLoanDeadLeft he₀ he₁ hd h⟩
  case shrLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .shrLoanDeadLeft he₀ he₁ hd h⟩
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ hf ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .mutLoanRight he₀ he₁ h hf⟩
  case mutLoanSame =>
    intros; rename_i he₀ he₁ _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .mutLoanSame he₀ he₁ h⟩
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .shrLoanRight he₀ he₁ h⟩
  case adt =>
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adt he₀ he₁ hd hnα hl hnτ (fun j hj => hs ⟨j, hj⟩)⟩
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .cons he₀ he₁ hnτ hc hnυ (fun k hk => hs ⟨k, hk⟩)⟩
  case consAdt =>
    intros; rename_i he₀ he₁ hd hnα hnτ hc hi hf hnυ _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .consAdt he₀ he₁ hd hnα hnτ hc hi hf hnυ (fun k hk => hs ⟨k, hk⟩)⟩
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hnα hone hnτ hc hf hnυ _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adtStruct he₀ he₁ hd hnα hone hnτ hc hf hnυ (fun k hk => hs ⟨k, hk⟩)⟩
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hnα hnα' hnτ hc _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adtStructAdt he₀ he₁ hd hone hnα hnα' hnτ hc (fun k hk => hs ⟨k, hk⟩)⟩
  case covariant =>
    intros; rename_i _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .covariant h⟩
  case contravariant =>
    intros; rename_i _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .contravariant h⟩
  case invariant =>
    intros; rename_i _ _ ih ih'
    obtain ⟨n, h⟩ := ih
    obtain ⟨n', h'⟩ := ih'
    exact ⟨max n n' + 1, .invariant
      (h.widen (Nat.le_max_left _ _)) (h'.widen (Nat.le_max_right _ _))⟩

/-- Trans-free subtyping implies compatibility (source well formed). -/
private theorem SubtypeTF.toCompat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ Α v₀ v₁)
    (h₀ : v₀.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toSubtype.toCompat hD h₀

/-- `SubtypeTF.toCompat` read from the target. -/
private theorem SubtypeTF.toCompat_target {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ Α v₀ v₁)
    (h₁ : v₁.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toSubtype.toCompat_target hD h₁

/-- Trans-free subtyping preserves well-formedness. -/
private theorem SubtypeTF.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ Α v₀ v₁) :
    v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ :=
  h.toSubtype.wellFormed_iff hD

/-! ### The composition package carried at variance-indexed premises

Mirror of `SharedSubtypeV.Comp`: at a variance-indexed premise `a ≤_q b` the
four one-sided compositions are recorded separately, each guarded by the
polarity that makes it available. This is the shape the `Subtype-Adt` case
composes. -/

/-- The composition package for a variance-indexed trans-free premise. The
    premise itself sits at the empty index — that is where `SubtypeV`'s three
    constructors put theirs — but the *partner* is arbitrary: composing against
    a derivation at `∅` imposes no constraint on the ambient index, since
    `AlphaRetarget Γ ∅ Α` holds for every `Α`. `SubstHdrTF` needs that
    generality. -/
def SubtypeVTF.Comp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α b z → SubtypeTF D Δ Γ' Α a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α w a → SubtypeTF D Δ Γ' Α w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α a z → SubtypeTF D Δ Γ' Α b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α w b → SubtypeTF D Δ Γ' Α w a)

/-- Compose the package on the left of a variance-indexed partner. -/
private theorem SubtypeVTF.Comp.compL {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : SubtypeVTF.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ')
    (g : SubtypeVTF D Δ Γ' q b c) : SubtypeVTF D Δ Γ' q a c := by
  cases g with
  | covariant g => exact .covariant (h.1 Variance.le_refl hΓ g)
  | contravariant g => exact .contravariant (h.2.2.2 Variance.le_refl hΓ g)
  | invariant g g' =>
      exact .invariant (h.1 Variance.le_invariant hΓ g)
        (h.2.2.2 Variance.le_invariant hΓ g')

/-- Compose the package on the right of a variance-indexed partner. -/
private theorem SubtypeVTF.Comp.compR {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : SubtypeVTF.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ')
    (g : SubtypeVTF D Δ Γ' q c a) : SubtypeVTF D Δ Γ' q c b := by
  cases g with
  | covariant g => exact .covariant (h.2.1 Variance.le_refl hΓ g)
  | contravariant g => exact .contravariant (h.2.2.1 Variance.le_refl hΓ g)
  | invariant g g' =>
      exact .invariant (h.2.1 Variance.le_invariant hΓ g)
        (h.2.2.1 Variance.le_invariant hΓ g')

/-! ### Variance-indexed smart constructors for `SubtypeVTF`

Trans-free mirrors of the `SubtypeV.*` congruence combinators in
`BC/Proofs/Variance.lean`. These are the building blocks of the trans-free
declared-field-type transport `WfVariance.substDeclTF` below. -/

private theorem SubtypeVTF.of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value}
    (hpq : p ≤ q) (h : SubtypeVTF D Δ Γ q τ τ') : SubtypeVTF D Δ Γ p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

private theorem SubtypeVTF.of_reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeVTF D Δ Γ p.reverse τ τ') : SubtypeVTF D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

private theorem SubtypeVTF.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVTF D Δ Γ .covariant τ τ') : SubtypeTF D Δ Γ ∅ τ τ' := by
  cases h with | covariant h₀ => exact h₀

private theorem SubtypeVTF.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVTF D Δ Γ .contravariant τ τ') : SubtypeTF D Δ Γ ∅ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

private theorem SubtypeVTF.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVTF D Δ Γ .invariant τ τ') :
    SubtypeTF D Δ Γ ∅ τ τ' ∧ SubtypeTF D Δ Γ ∅ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

private theorem SubtypeVTF.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeTF D Δ Γ ∅ τ τ') (h' : SubtypeTF D Δ Γ ∅ τ' τ) :
    SubtypeVTF D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

private theorem SubtypeVTF.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ : Value} : SubtypeVTF D Δ Γ p τ τ :=
  SubtypeVTF.of_both (.refl rfl) (.refl rfl)

private theorem SubtypeVTF.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) :
    SubtypeVTF D Δ Γ p (.bot a) (.bot b) :=
  SubtypeVTF.of_both
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)))
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc))))

private theorem SubtypeVTF.boxV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeVTF D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

private theorem SubtypeVTF.tupleV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SubtypeVTF D Δ Γ p τs[i] τs'[i]) :
    SubtypeVTF D Δ Γ p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

private theorem SubtypeVTF.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SubtypeVTF D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeVTF D Δ Γ p τ_c τ'_c) :
    SubtypeVTF D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2)

private theorem SubtypeVTF.resLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : SubtypeVTF D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeVTF D Δ Γ p τ_c τ'_c) (hf : SubtypeVTF D Δ Γ p τ_f τ'_f) :
    SubtypeVTF D Δ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resLoan rfl rfl hα hβ hp.out_contra hc.out_cov hf.out_cov)
  | contravariant => exact .contravariant (.resLoan rfl rfl hα hβ hp.out_cov hc.out_contra hf.out_contra)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp.out_inv.2 hc.out_inv.1 hf.out_inv.1)
        (.resLoan rfl rfl hα.1 hβ.2 hp.out_inv.1 hc.out_inv.2 hf.out_inv.2)

private theorem SubtypeVTF.resBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SubtypeVTF D Δ Γ p τ_p τ'_p) (hf : SubtypeVTF D Δ Γ p.reverse τ_f τ'_f) :
    SubtypeVTF D Δ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov hf.out_contra)
  | contravariant => exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra hf.out_cov)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1 hf.out_inv.2)
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2 hf.out_inv.1)

private theorem SubtypeVTF.shrBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

private theorem SubtypeVTF.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVTF D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

private theorem SubtypeVTF.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVTF D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.shrLoan α τ) (.shrLoan β τ') := by
  /- `Subtype-SharedLoan` recurses under the *target*'s shared loan, so its
     premise sits at `insert β ∅`; `SubtypeTF.of_empty_alpha` puts it there. -/
  cases p
  · exact .covariant (.shrLoan rfl rfl hlft h.out_cov.of_empty_alpha)
  · exact .contravariant (.shrLoan rfl rfl hlft h.out_contra.of_empty_alpha)
  · exact .invariant (.shrLoan rfl rfl hlft.1 h.out_inv.1.of_empty_alpha)
      (.shrLoan rfl rfl hlft.2 h.out_inv.2.of_empty_alpha)

private theorem SubtypeVTF.adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SubtypeVTF D Δ Γ p (.adt U αs τs) (.adt U αs' τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SubtypeVTF.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SubtypeVTF.of_le Variance.le_invariant (hτ j hj)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SubtypeVTF.of_reverse (p := U_d.tyVarVariance j)
          (SubtypeVTF.of_le Variance.le_invariant (hτ j (by omega)))

private theorem SubtypeVTF.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat}
    {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeVTF D Δ Γ p υs[k] υs'[k]) :
    SubtypeVTF D Δ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_cov)
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hlen.symm
        fun k hk => (h k (by omega)).out_contra)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_inv.1)
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm)
          hlen.symm fun k hk => (h k (by omega)).out_inv.2)

/-- Equal shapes of two argument lists related pointwise by `SubtypeVTF`. -/
private theorem SubtypeVTF.map_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ps : Nat → Variance} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (ps j) τs[j] (τs'[j]'(by omega))) :
    τs.map Value.shape = τs'.map Value.shape := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₀ h₁ => ?_)
  simp only [List.length_map] at h₀ h₁
  simp only [List.getElem_map]
  exact (hτ i h₀).toSubtypeV.toShape

/-! ### The trans-free declared-field-type transport

`WfVariance.substDeclTF` is the trans-free twin of `WfVariance.substDecl`
(`BC/Proofs/Variance.lean`). It is a **pure congruence over the declared type
`f`**: structural recursion on the `WfVariance` derivation, emitting a
`SubtypeVTF` congruence rule at every node and returning the header
type-argument premise at a `.var` leaf. It never uses `Subtype-Trans` — no
composition happens here — so it does not depend on `SubtypeTF.trans`. -/
private theorem WfVariance.substDeclTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) :
    ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      τs.map Value.shape = τs'.map Value.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      (∀ j (hj : j < T_d.typeVars.length),
        SubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      (∀ j (hj : j < T_d.typeVars.length),
        SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      shared = false →
      SubstWfOk D T_d Δ τs τs' →
      τ.WellFormed D T_d.boundTyVarCtx →
      τ.ArityOk D →
      SubtypeVTF D Δ Γ p (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') := by
  induction h with
  | @resLoan _ _ _ _ α β τ_p τ_c τ_f i j hi hj heq hαname hβname hαle hβle _ _ _ ihp ihc ihf =>
      subst heq; subst hαname; subst hβname
      intro _ _ _ _ hs hα hτ hτsh hsh hok hw ha
      rw [Value.WellFormed.resLoan_iff] at hw
      simp only [Value.substDecl, Option.bind_some]
      exact SubtypeVTF.resLoanV (LftComp.of_le hαle (hα i hi))
        (LftComp.of_le hβle (hα j hj))
        (ihp hsh hs hα hτ hτsh hsh hok hw.2.2.1 ha.1)
        (ihc hs hα hτ hτsh hsh hok hw.2.2.2.1 ha.2.1)
        (ihf hs hα hτ hτsh hsh hok hw.2.2.2.2 ha.2.2)
  | @resBorrow _ _ _ _ α β τ_p τ_f i j hi hj heq hαname hβname hαle hβle _ _ ihp ihf =>
      subst heq; subst hαname; subst hβname
      intro _ _ _ _ hs hα hτ hτsh hsh hok hw ha
      rw [Value.WellFormed.resBorrow_iff] at hw
      simp only [Value.substDecl, Option.bind_some]
      exact SubtypeVTF.resBorrowV (LftComp.of_le hαle (hα i hi))
        (LftComp.of_le hβle (hα j hj))
        (ihp hs hα hτ hτsh hsh hok hw.2.1 ha.1)
        (ihf hsh hs hα hτ hτsh hsh hok hw.2.2 ha.2)
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ
      simp only [Value.substDecl]
      exact SubtypeVTF.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ
      rw [Value.WellFormed.bot_iff] at hwfτ
      simp only [Value.substDecl]
      exact SubtypeVTF.botV (Value.compat_substDecl hok hwfτ haτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      intro _ _ _ _ _ _ hτ _ _ hok hwfτ haτ
      simp only [Value.substDecl]
      exact SubtypeVTF.of_le hle (hτ i hi)
  | @tuple _ _ _ _ vs heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      rw [Value.WellFormed.tuple_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.substDecl]
      refine SubtypeVTF.tupleV (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' hs hα hτ hτsh hsh hok (hwfτ vs[i] (List.getElem_mem hi'))
        (haτ.get i hi')
  | @box _ _ _ _ v₀ heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hwfτ
      exact SubtypeVTF.boxV (ih hs hα hτ hτsh hsh hok hwfτ haτ)
  | @mutBorrow _ _ _ _ α τ_p τ_c i hi heq hname hle _ _ ihp ihc =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.mutBorrow_iff] at hwfτ
      exact SubtypeVTF.mutBorrowV (LftComp.of_le hle (hα i hi))
        (ihp hsh hs hα hτ hτsh hsh hok hwfτ.2.1 haτ.1)
        (ihc hs hα hτ hτsh hsh hok hwfτ.2.2 haτ.2)
  | @shrBorrow _ _ _ _ α τ₀ i hi heq hname hle hwf _ =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh _ hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.shrBorrow_iff] at hwfτ
      exact SubtypeVTF.shrBorrowV (LftComp.of_le hle (hα i hi))
        (hwf.substDeclShared hs hα hτsh hok hwfτ haτ)
  | @mutLoan _ _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.mutLoan_iff] at hwfτ
      exact SubtypeVTF.mutLoanV (LftComp.of_le hle (hα i hi))
        (ih hs hα hτ hτsh hsh hok hwfτ haτ)
  | @shrLoanRegular _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh _ hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.shrLoan_iff] at hwfτ
      exact SubtypeVTF.shrLoanV (LftComp.of_le hle (hα i hi))
        (ih hs hα hτ hτsh rfl hok hwfτ haτ)
  | @shrLoanShared _ _ _ α τ₀ heq _ _ =>
      intro _ _ _ _ _ _ _ _ hsh hok hwfτ haτ
      exact absurd hsh (by simp)
  | @adt shared p T_d _ U U_d as ts heq hd _ hlftarg _ _ ihf =>
      subst heq
      intro αs αs' τs τs' hs hα hτ hτsh hsh hok hwfτ haτ
      rw [Value.WellFormed.adt_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      obtain ⟨_, _, _, haτ⟩ := haτ
      simp only [Value.substDecl]
      refine SubtypeVTF.adt hd (by simp) ?_ (by simp) ?_
      · intro i hi
        simp only [List.length_map] at hi
        obtain ⟨l, hl, hasi, hlei⟩ := hlftarg i hi
        simp only [List.getElem_map, hasi, Option.bind_some]
        exact LftComp.of_le hlei (hα l hl)
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact ihf j hj' hs hα hτ hτsh hsh hok (hwfτ.2 ts[j] (List.getElem_mem hj'))
          (haτ.get j hj')
  | @cons _ _ _ _ _ _ _ _ heq _ ihf =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      rw [Value.WellFormed.cons_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      obtain ⟨U_d, hd, hlend, haτs, haυs⟩ := haτ
      simp only [Value.substDecl]
      refine SubtypeVTF.consV (by simp) ?_ (by simp) ?_
      · intro j hj
        simp only [List.getElem_map]
        exact Value.compat_substDecl hok
          (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
          (haτs.get j (by simpa using hj))
      · intro k hk
        simp only [List.getElem_map]
        exact ihf k (by simpa using hk) hs hα hτ hτsh hsh hok
          (hwfτ.2.2 _ (List.getElem_mem (by simpa using hk)))
          (haυs.get k (by simpa using hk))

/-- `Subtype-Bot` composes onto the right of any base derivation: its
    `Forgettable` premise on the (intermediate) source transports backward along
    the base via `Forgettable.of_subtype`, and its `Compat` premise composes. -/
private theorem SubtypeTF.bot_comp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {x y τ_b : Value} (hD : D.WellFormed) (hwf : x.WellFormed D Δ)
    (hbase : SubtypeTF D Δ Γ Α x y) (hf : Forgettable D Δ Γ Α false y)
    (hc : Compat D τ_b y) : SubtypeTF D Δ Γ Α x (.bot τ_b) :=
  .bot rfl rfl (Forgettable.of_subtype hD hwf hbase.toSubtype hf)
    (Compat.trans hc (hbase.toCompat hD hwf).symm)

/-- `Subtype-MutableBorrow-Dead-Right` composes onto the right of any base. -/
private theorem SubtypeTF.mutBorrowDeadRight_comp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {x y : Value} {α : Option Lifetime} {τ_p τ_c : Value}
    (hD : D.WellFormed) (hwf : x.WellFormed D Δ) (hbase : SubtypeTF D Δ Γ Α x y)
    (hdead : LftDead Γ α) (hf : Forgettable D Δ Γ Α false y)
    (hpc : Compat D τ_p τ_c) (hc : Compat D y (.mutBorrow α τ_p τ_c)) :
    SubtypeTF D Δ Γ Α x (.mutBorrow α τ_p τ_c) :=
  .mutBorrowDeadRight rfl hdead (Forgettable.of_subtype hD hwf hbase.toSubtype hf)
    hpc (Compat.trans (hbase.toCompat hD hwf) hc)

/-- `Subtype-SharedBorrow-Dead-Right` composes onto the right of any base. -/
private theorem SubtypeTF.shrBorrowDeadRight_comp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {x y : Value} {α : Option Lifetime} {τ : Value}
    (hD : D.WellFormed) (hwf : x.WellFormed D Δ) (hbase : SubtypeTF D Δ Γ Α x y)
    (hdead : LftDead Γ α) (hf : Forgettable D Δ Γ Α false y)
    (hc : Compat D y (.shrBorrow α τ)) :
    SubtypeTF D Δ Γ Α x (.shrBorrow α τ) :=
  .shrBorrowDeadRight rfl hdead (Forgettable.of_subtype hD hwf hbase.toSubtype hf)
    (Compat.trans (hbase.toCompat hD hwf) hc)

/-- Trans-free positional-to-binder bridge, mirror of `TypeDecl.tyArg_bridge`. -/
private theorem TypeDecl.tyArg_bridgeTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length),
      SubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
          (.var (T_d.typeVars[j]).name)) := by
  intro j hj
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ j hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact SubtypeVTF.refl_self

/-- **The trans-free declared-field-type transport, positional form.**  Mirror of
    `TypeDecl.fieldTypes_subtype`, built from `WfVariance.substDeclTF`, so it
    stays entirely trans-free. This is what the `Cons-Adt`/`Adt-Struct`
    first-rule cases of `SubtypeTF.trans` compose with their own field IHs. -/
private theorem TypeDecl.fieldTypes_subtypeTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SubtypeTF D Δ Γ ∅ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hshape : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toSubtypeV.toShape
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[]⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.boundTyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  exact (hwf.substDeclTF hshape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα)
    (TypeDecl.tyArg_bridgeTF hcons.2.2.2.2.1 hlenτ hτ)
    (TypeDecl.tyArg_bridgeShared hcons.2.2.2.2.1 hlenτ (fun j hj =>
      (hτ j hj).toSubtypeV.toShared hok.decls (hok.args _ (List.getElem_mem hj))))
    rfl hok hwff
    (Value.WellFormed.arityOk hwff)).out_cov

/-! ### The fused trans-free substitution transport

`SubtypeTF.substDeclTrans` composes an ADT header's variance transport onto one
side of an arbitrary partner derivation, by structural recursion on the
*partner*. It is the trans-free twin of `Subtype.substDeclTrans`
(`BC/Proofs/SubtypeTransport.lean`), but — mirroring `SharedSubtype.substDeclTrans`
(`BC/Proofs/VarianceTransport.lean`) — carries only the four directional clauses,
never the two-instantiation second component. It **never** calls
`SubtypeTF.trans`, so the `Subtype-Adt` cross-instantiation sub-branches close
without circularity.

`SubstHdrTF` is the header bundle it recurses under: the shared `SubstHdr` (reused
for the `Subtype-SharedBorrow` inner, and for `Compat`/shape/well-formedness
facts) together with the four directional `SubtypeTF` type-argument transports. -/

/-- The declared type-argument slot at binder position `j`, trans-free copy of
    `tyD`/`tyDT`. -/
def tyDTF (T_d : TypeDecl) (τs : List Value) (j : Nat)
    (hj : j < T_d.typeVars.length) : Value :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-- Header data relating the two instantiations `(αs, τs)` and `(αs', τs')` of
    `T_d`, trans-free version: the shared `SubstHdr` plus the four directional
    `SubtypeTF` type-argument transports. -/
structure SubstHdrTF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  shared : SubstHdr D Δ Γ T_d αs αs' τs τs'
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs j hj) →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs' j hj) →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs j hj)
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs' j hj) w →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs j hj) w →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs' j hj) w

/-- The header's lifetime comparison at binder position `i`. -/
private theorem SubstHdrTF.lftAt {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  hdr.shared.lftAt hΓ hi hq

/-- The two instantiations of any well-formed declared type are compatible. -/
private theorem SubstHdrTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    Compat D (g.substDecl T_d αs τs) (g.substDecl T_d αs' τs') :=
  hdr.shared.compat hg

/-- Either instantiation of a well-formed declared type is well formed. -/
private theorem SubstHdrTF.wfInst {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d αs τs).WellFormed D Δ :=
  hdr.shared.wfInst hg

/-- The second instantiation of a well-formed declared type is well formed. -/
private theorem SubstHdrTF.wfInst' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d αs' τs').WellFormed D Δ :=
  hdr.shared.wfInst' hg

/-- The raw variance-indexed type-argument transport at binder position `j`. -/
private theorem SubstHdrTF.tyV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') :
    ∀ j (hj : j < T_d.typeVars.length),
      SubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
        (tyDTF T_d τs j hj) (tyDTF T_d τs' j hj) := by
  intro j hj
  cases hv : (T_d.typeVars[j]).variance with
  | covariant =>
      exact .covariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | contravariant =>
      exact .contravariant
        (hdr.preRev j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | invariant =>
      exact .invariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
        (hdr.postRev j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))

/-- The header's own variance transport: the two instantiations of a
    well-varianced declared type are related at the polarity `p`. This is
    `WfVariance.substDeclTF` fed the header premises. -/
private theorem SubstHdrTF.transport {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D false p T_d f) :
    SubtypeVTF D Δ Γ' p (f.substDecl T_d αs τs) (f.substDecl T_d αs' τs') :=
  hf.variance.substDeclTF hdr.shared.shape
    (fun l hl => (hdr.shared.lft l hl).mono hΓ)
    (fun j hj => (hdr.tyV j hj).mono hΓ)
    (fun j hj => (hdr.shared.tyV j hj).mono hΓ)
    rfl hdr.shared.wf hf.wf hf.arity

/-- The `f = .var a` case of the transport: no recursion, the composed header
    hypotheses are exactly the four statements. -/
private theorem SubstHdrTF.varTrans {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D false p T_d (.var a))
    {Α : LftSet} {v w : Value} (d : SubtypeTF D Δ Γ' Α v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d αs τs →
       SubtypeTF D Δ Γ' Α v ((Value.var a).substDecl T_d αs' τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d αs' τs' →
       SubtypeTF D Δ Γ' Α v ((Value.var a).substDecl T_d αs τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d αs' τs' →
       SubtypeTF D Δ Γ' Α ((Value.var a).substDecl T_d αs τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d αs τs →
       SubtypeTF D Δ Γ' Α ((Value.var a).substDecl T_d αs' τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDTF T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDTF, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.post i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.postRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.pre i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.preRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

/-- **Building the trans-free header from positional premises**, mirror of
    `SubstHdr.ofPositional`: the four directional transports are supplied at the
    argument positions and lifted to binder positions; out-of-range positions
    receive `.var` on both sides where all four transports are the identity. -/
private theorem SubstHdrTF.ofPositional {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (shared : SubstHdr D Δ Γ T_d αs αs' τs τs')
    (hlenτ : τs.length = τs'.length)
    (hpost : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeTF D Δ Γ' Α w τs[j] → SubtypeTF D Δ Γ' Α w (τs'[j]'(by omega)))
    (hpostRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeTF D Δ Γ' Α w (τs'[j]'(by omega)) → SubtypeTF D Δ Γ' Α w τs[j])
    (hpre : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeTF D Δ Γ' Α (τs'[j]'(by omega)) w → SubtypeTF D Δ Γ' Α τs[j] w)
    (hpreRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeTF D Δ Γ' Α τs[j] w → SubtypeTF D Δ Γ' Α (τs'[j]'(by omega)) w) :
    SubstHdrTF D Δ Γ T_d αs αs' τs τs' := by
  have hin : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      tyDTF T_d τs j hj = τs[j] ∧ tyDTF T_d τs' j hj = τs'[j]'(by omega) := by
    intro j hj hlt
    constructor
    · simp only [tyDTF, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp only [tyDTF, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
  have hout : ∀ j (hj : j < T_d.typeVars.length), ¬ j < τs.length →
      tyDTF T_d τs j hj = tyDTF T_d τs' j hj := by
    intro j hj hlt
    have h₁ : τs[j]? = none := List.getElem?_eq_none (by omega)
    have h₂ : τs'[j]? = none := List.getElem?_eq_none (by omega)
    simp only [tyDTF, TypeDecl.tyArg_getElem hndt hj, h₁, h₂]
  have hvar : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      (T_d.typeVars[j]).variance = T_d.tyVarVariance j :=
    fun j hj _ => (TypeDecl.tyVarVariance_getElem hj).symm
  refine ⟨shared, ?_, ?_, ?_, ?_⟩
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpost j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpostRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpre j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpreRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h

private def tfCounterDecl : TypeDecl :=
  { TypeDecl.default with
    lifetimes := [⟨⟨"a"⟩, .covariant⟩]
    constructors := [⟨[]⟩] }

private def tfCounterCtx : DeclCtx :=
  { DeclCtx.empty with
    types := fun T => if T = "Empty" then some tfCounterDecl else none }

private def tfCounterLfts : LftCtx :=
  { live := {⟨"a"⟩}
    frozen := ∅
    constraints := ∅
    frozenLive := by simp
    liveValid := by simp }

private theorem tfCounterCtx_wellFormed : tfCounterCtx.WellFormed := by
  simp [tfCounterCtx, DeclCtx.WellFormed, DeclCtx.HasTypeDecl,
    DeclCtx.HasFunDecl, DeclCtx.empty, tfCounterDecl, TypeDecl.default,
    TypeDecl.WellFormed, TypeDecl.Consistent, TypeDecl.WellFormedCtors,
    TypeDecl.WfVarianceCond, TypeDecl.WfMoveable, TypeDecl.WfForgettable]

private theorem symbolicCutRegression {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} :
    tfCounterCtx.WellFormed ∧
    (Value.symbolic ⟨0⟩ (.val (.bool true))).WellFormed tfCounterCtx Δ ∧
    SubtypeTFHeight tfCounterCtx Δ 2 Γ Α
      (.symbolic ⟨0⟩ (.val (.bool true))) (.symbolic ⟨0⟩ .bool) ∧
    SubtypeTFHeight tfCounterCtx Δ 1 Γ Α (.symbolic ⟨0⟩ .bool) (.lit .bool) ∧
    SubtypeTF tfCounterCtx Δ Γ Α
      (.symbolic ⟨0⟩ (.val (.bool true))) (.lit .bool) := by
  exact ⟨tfCounterCtx_wellFormed, by simp,
    .symbolicSubtype rfl rfl (.literalValue rfl rfl),
    .symbolicElim rfl rfl, symbolicNormalizationRegression.2.2.2⟩

private theorem tfCounterSource_wellFormed {Δ : TyVarCtx} :
    (Value.adt "Empty" [none] []).WellFormed tfCounterCtx Δ := by
  apply Value.WellFormed.adt_iff.mpr
  exact ⟨⟨tfCounterDecl, rfl, rfl, rfl⟩, by simp⟩

private theorem tfCounterUnfold {Δ : TyVarCtx} :
    SubtypeTF tfCounterCtx Δ tfCounterLfts ∅
      (.adt "Empty" [none] []) (.cons "Empty" 0 [] []) := by
  refine .adtStruct (T_d := tfCounterDecl) (τf := [])
    rfl rfl rfl rfl rfl rfl ?_ rfl rfl ?_
  · intro j hj
    simp at hj
  · intro k hk
    simp at hk

private theorem tfCounterFold {Δ : TyVarCtx} :
    SubtypeTF tfCounterCtx Δ tfCounterLfts ∅
      (.cons "Empty" 0 [] []) (.adt "Empty" [some ⟨"a"⟩] []) := by
  refine .consAdt (T_d := tfCounterDecl) (τf := [])
    rfl rfl rfl rfl rfl ?_ (by decide) rfl rfl ?_
  · intro j hj
    simp at hj
  · intro k hk
    simp at hk

/- This empty structure refuted normalization for the former literal no-Trans
   mirror. Its unused lifetime can change along an unfold/refold round trip.
   The enriched relation now represents that route directly. -/
private theorem tfStructureNormalForm {Δ : TyVarCtx} :
    SubtypeTF tfCounterCtx Δ tfCounterLfts ∅
      (.adt "Empty" [none] []) (.adt "Empty" [some ⟨"a"⟩] []) := by
  refine .adtStructAdt (T_d := tfCounterDecl) rfl rfl rfl rfl rfl rfl rfl ?_ ?_
  · intro j hj
    simp at hj
  · intro k hk
    simp [TypeDecl.fieldTypes, TypeDecl.ctor, tfCounterDecl] at hk

private theorem tfStructureRegression {Δ : TyVarCtx} :
    tfCounterCtx.WellFormed ∧
    (Value.adt "Empty" [none] []).WellFormed tfCounterCtx Δ ∧
    Subtype tfCounterCtx Δ tfCounterLfts ∅
      (.adt "Empty" [none] []) (.adt "Empty" [some ⟨"a"⟩] []) ∧
    SubtypeTF tfCounterCtx Δ tfCounterLfts ∅
      (.adt "Empty" [none] []) (.adt "Empty" [some ⟨"a"⟩] []) :=
  ⟨tfCounterCtx_wellFormed, tfCounterSource_wellFormed,
    .transRule tfCounterUnfold.toSubtype tfCounterFold.toSubtype, tfStructureNormalForm⟩

/-- **The fused trans-free substitution transport.**  Composes an ADT header's
    variance transport onto one side of an arbitrary partner derivation, by
    structural recursion on the *partner*. Trans-free twin of
    `Subtype.substDeclTrans`, carrying only the four directional clauses (as
    `SharedSubtype.substDeclTrans` does), never `SubtypeTF.trans`. The
    `Subtype-Bot`/`-*-Dead-Right`/`-MutableLoan-Right` cases transport their
    `Forgettable` premise with `Forgettable.of_subtype`; `Subtype-SharedBorrow`
    reuses `SharedSubtype.substDeclTrans` on its shared inner. -/
private theorem WfDeclTy.resLoan_invTF {D : DeclCtx} {T_d : TypeDecl} {p : Variance}
    {α β : Option Lifetime} {gp gc gf : Value}
    (h : WfDeclTy D false p T_d (.resLoan α gp gc β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ β = some (T_d.lifetimes[j]).name ∧
      p ≤ (T_d.lifetimes[i]).variance ∧ p.reverse ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTy D false p.reverse T_d gp ∧ WfDeclTy D false p T_d gc ∧ WfDeclTy D false p T_d gf := by
  obtain ⟨hv, hw⟩ := h
  cases hv with
  | resLoan hi hj he hα hβ hαle hβle hp hc hf =>
      injection he
      subst_vars
      rw [Value.WellFormed.resLoan_iff] at hw
      exact ⟨_, hi, _, hj, rfl, rfl, hαle, hβle,
        ⟨hp rfl, hw.2.2.1⟩, ⟨hc, hw.2.2.2.1⟩, ⟨hf, hw.2.2.2.2⟩⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfDeclTy.resBorrow_invTF {D : DeclCtx} {T_d : TypeDecl} {p : Variance}
    {α β : Option Lifetime} {gp gf : Value}
    (h : WfDeclTy D false p T_d (.resBorrow α gp β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ β = some (T_d.lifetimes[j]).name ∧
      p.reverse ≤ (T_d.lifetimes[i]).variance ∧ p ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTy D false p T_d gp ∧ WfDeclTy D false p.reverse T_d gf := by
  obtain ⟨hv, hw⟩ := h
  cases hv with
  | resBorrow hi hj he hα hβ hαle hβle hp hf =>
      injection he
      subst_vars
      rw [Value.WellFormed.resBorrow_iff] at hw
      exact ⟨_, hi, _, hj, rfl, rfl, hαle, hβle, ⟨hp, hw.2.1⟩, ⟨hf rfl, hw.2.2⟩⟩
  | _ => simp only [reduceCtorEq] at *

private theorem SubstHdrTF.guardTransport {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hD : D.WellFormed) (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs')
    (hΓ : Ctx.Le Γ Γ') {p : Variance} {gp gc : Value}
    (hp : WfDeclTy D false p.reverse T_d gp) (hc : WfDeclTy D false p T_d gc)
    (hpc : Compat D gp gc) :
    (.covariant ≤ p →
      Forgettable D Δ Γ' ∅ false (.mutBorrow none (gp.substDecl T_d αs' τs') (gc.substDecl T_d αs' τs')) →
      Forgettable D Δ Γ' ∅ false (.mutBorrow none (gp.substDecl T_d αs τs) (gc.substDecl T_d αs τs))) ∧
    (.contravariant ≤ p →
      Forgettable D Δ Γ' ∅ false (.mutBorrow none (gp.substDecl T_d αs τs) (gc.substDecl T_d αs τs)) →
      Forgettable D Δ Γ' ∅ false (.mutBorrow none (gp.substDecl T_d αs' τs') (gc.substDecl T_d αs' τs'))) := by
  have hpv := (hdr.transport hΓ hp).toSubtypeV
  have hcv := (hdr.transport hΓ hc).toSubtypeV
  constructor
  · intro hpol hf
    have hw : (Value.mutBorrow none (gp.substDecl T_d αs τs) (gc.substDecl T_d αs τs)).WellFormed D Δ :=
      Value.WellFormed.mutBorrow_iff.mpr ⟨Compat.substDecl hD hpc hp.arity,
        hdr.wfInst hp.wf, hdr.wfInst hc.wf⟩
    exact Forgettable.of_subtype hD hw
      (.mutBorrow rfl rfl (.refl rfl)
        (hpv.of_le (Variance.reverse_le_reverse hpol)).out_contra (hcv.of_le hpol).out_cov) hf
  · intro hpol hf
    have hw : (Value.mutBorrow none (gp.substDecl T_d αs' τs') (gc.substDecl T_d αs' τs')).WellFormed D Δ :=
      Value.WellFormed.mutBorrow_iff.mpr ⟨Compat.substDecl hD hpc hp.arity,
        hdr.wfInst' hp.wf, hdr.wfInst' hc.wf⟩
    exact Forgettable.of_subtype hD hw
      (.mutBorrow rfl rfl (.refl rfl)
        (hpv.of_le (Variance.reverse_le_reverse hpol)).out_cov (hcv.of_le hpol).out_contra) hf

private theorem WfVariance.staticHead {D : DeclCtx} {shared : Bool} {p : Variance}
    {T_d : TypeDecl} {f : Value} (h : WfVariance D shared p T_d f) :
    match f with
    | .symbolic _ _ => False
    | .ifThenElse _ _ _ => False
    | _ => True := by
  cases h with
  | lit he => subst he; trivial
  | var hi he hname hle => subst he; trivial
  | tuple he hfields => subst he; trivial
  | mutBorrow hi he hname hle hp hc => subst he; trivial
  | shrBorrow hi he hname hle hc => subst he; trivial
  | mutLoan hi he hname hle hc => subst he; trivial
  | resBorrow hi hj he hα hβ hαle hβle hp hf => subst he; trivial
  | resLoan hi hj he hα hβ hαle hβle hp hc hf => subst he; trivial
  | shrLoanRegular hi he hname hle hc => subst he; trivial
  | shrLoanShared he hc => subst he; trivial
  | box he hc => subst he; trivial
  | adt he hd hlenα hlft hlenτ hargs => subst he; trivial
  | cons he hfields => subst he; trivial
  | bot he => subst he; trivial

private theorem SubtypeTF.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {Α : LftSet} {v₀ w₀ : Value} (d : SubtypeTF D Δ Γ₀ Α v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d αs τs →
         SubtypeTF D Δ Γ₀ Α v₀ (f.substDecl T_d αs' τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d αs' τs' →
         SubtypeTF D Δ Γ₀ Α v₀ (f.substDecl T_d αs τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d αs' τs' →
         SubtypeTF D Δ Γ₀ Α (f.substDecl T_d αs τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d αs τs →
         SubtypeTF D Δ Γ₀ Α (f.substDecl T_d αs' τs') w₀) := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ' Α v w _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        (.covariant ≤ p → w = f.substDecl T_d αs τs →
           SubtypeTF D Δ Γ' Α v (f.substDecl T_d αs' τs')) ∧
        (.contravariant ≤ p → w = f.substDecl T_d αs' τs' →
           SubtypeTF D Δ Γ' Α v (f.substDecl T_d αs τs)) ∧
        (.covariant ≤ p → v = f.substDecl T_d αs' τs' →
           SubtypeTF D Δ Γ' Α (f.substDecl T_d αs τs) w) ∧
        (.contravariant ≤ p → v = f.substDecl T_d αs τs →
           SubtypeTF D Δ Γ' Α (f.substDecl T_d αs' τs') w))
    (motive_2 := fun Γ' q a b _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        (q ≤ p → b = f.substDecl T_d αs τs →
           SubtypeVTF D Δ Γ' q a (f.substDecl T_d αs' τs')) ∧
        (q.reverse ≤ p → b = f.substDecl T_d αs' τs' →
           SubtypeVTF D Δ Γ' q a (f.substDecl T_d αs τs)) ∧
        (q ≤ p → a = f.substDecl T_d αs' τs' →
           SubtypeVTF D Δ Γ' q (f.substDecl T_d αs τs) b) ∧
        (q.reverse ≤ p → a = f.substDecl T_d αs τs →
           SubtypeVTF D Δ Γ' q (f.substDecl T_d αs' τs') b))
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?covariant ?contravariant ?invariant d
  case symbolicLeft =>
      intro Γ' Α v w s l he hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α v w := .symbolicLeft he hs
      refine ⟨fun hp hw => .symbolicLeft he ((ih hΓ hf).1 hp hw),
        fun hp hw => .symbolicLeft he ((ih hΓ hf).2.1 hp hw), ?_⟩
      subst he
      cases f with
      | var a => exact (hdr.varTrans hΓ hf d).2.2
      | symbolic s' l' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case literalValue =>
      intro Γ' Α v w lit he₀ he₁ hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α v w := .literalValue he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | lit l =>
          simp only [Value.substDecl]
          exact ⟨fun _ he => he ▸ d, fun _ he => he ▸ d,
            fun _ he => he ▸ d, fun _ he => he ▸ d⟩
      | symbolic s l => exact hf.variance.staticHead.elim
      | ifThenElse s f₀ f₁ => exact hf.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Value.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case symbolicElim =>
      intro Γ' Α v w s l he₀ he₁ hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α v w := .symbolicElim he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | lit l' =>
          simp only [Value.substDecl]
          exact ⟨fun _ he => he ▸ d, fun _ he => he ▸ d,
            (fun _ he => by cases he), (fun _ he => by cases he)⟩
      | symbolic s' l' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case symbolicSubtype =>
      intro Γ' Α v w s l l' he₀ he₁ hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α v w := .symbolicSubtype he₀ he₁ hs
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l'' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case ifThenElse =>
      intro Γ' Α v w τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ hs₀ hs₁ ih₀ ih₁ hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α v w := .ifThenElse he₀ he₁ hs₀ hs₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case ifThenElseElim =>
      intro Γ' Α v w τ₀ τ₁ s he hs₀ hs₁ ih₀ ih₁ hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α v w := .ifThenElseElim he hs₀ hs₁
      refine ⟨fun hp hw => .ifThenElseElim he
          ((ih₀ hΓ hf).1 hp hw) ((ih₁ hΓ hf).1 hp hw),
        fun hp hw => .ifThenElseElim he
          ((ih₀ hΓ hf).2.1 hp hw) ((ih₁ hΓ hf).2.1 hp hw), ?_⟩
      subst he
      cases f with
      | var a => exact (hdr.varTrans hΓ hf d).2.2
      | symbolic s' l => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case resLoanLeft =>
      intro Γ' Α₀ v w α β τp τc τf he hpc₀ hcf₀ hguard hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resLoanLeft he hpc₀ hcf₀ hguard hs
      subst he
      have hpre :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d αs' τs' →
            SubtypeTF D Δ Γ' Α₀ (f.substDecl T_d αs τs) w) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d αs τs →
            SubtypeTF D Δ Γ' Α₀ (f.substDecl T_d αs' τs') w) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
            have hml : WfDeclTy D false p T_d (.mutLoan (some (T_d.lifetimes[j]).name) gf) :=
              ⟨.mutLoan hj rfl rfl hqβ hgf.variance, Value.WellFormed.mutLoan_iff.mpr hgf.wf⟩
            have hpc := (Value.WellFormed.resLoan_iff.mp hf.wf).1
            have hcf := hpc.symm.trans (Value.WellFormed.resLoan_iff.mp hf.wf).2.1
            constructor
            · intro hp he
              simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he
              subst_vars
              apply SubtypeTF.resLoanLeft rfl
                (Compat.substDecl hD hpc hgp.arity) (Compat.substDecl hD hcf hgc.arity)
              · exact (hdr.guardTransport hD hΓ hgp hgc hpc).1 hp hguard
              · simpa only [Value.substDecl, Option.bind_some] using
                  (ih hΓ hml).2.2.1 hp (by simp only [Value.substDecl, Option.bind_some])
            · intro hp he
              simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he
              subst_vars
              apply SubtypeTF.resLoanLeft rfl
                (Compat.substDecl hD hpc hgp.arity) (Compat.substDecl hD hcf hgc.arity)
              · exact (hdr.guardTransport hD hΓ hgp hgc hpc).2 hp hguard
              · simpa only [Value.substDecl, Option.bind_some] using
                  (ih hΓ hml).2.2.2 hp (by simp only [Value.substDecl, Option.bind_some])
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he => .resLoanLeft rfl hpc₀ hcf₀ hguard ((ih hΓ hf).1 hp he),
        fun hp he => .resLoanLeft rfl hpc₀ hcf₀ hguard ((ih hΓ hf).2.1 hp he), hpre⟩
  case resBorrowLeft =>
      intro Γ' Α₀ v w α β τp τf he hd hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resBorrowLeft he hd hs
      subst he
      have hpre :
          (.covariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d αs' τs' →
            SubtypeTF D Δ Γ' Α₀ (f.substDecl T_d αs τs) w) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d αs τs →
            SubtypeTF D Δ Γ' Α₀ (f.substDecl T_d αs' τs') w) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
            have hw := Value.WellFormed.resBorrow_iff.mp hf.wf
            have hmb : WfDeclTy D false p T_d (.mutBorrow (some (T_d.lifetimes[j]).name) gf gp) :=
              ⟨.mutBorrow hj rfl rfl hqβ (fun _ => hgf.variance) hgp.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.wf, hgp.wf⟩⟩
            constructor
            · intro hp he
              simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he
              subst_vars
              apply SubtypeTF.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Value.substDecl, Option.bind_some] using
                  (ih hΓ hmb).2.2.1 hp (by simp only [Value.substDecl, Option.bind_some])
            · intro hp he
              simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he
              subst_vars
              apply SubtypeTF.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Value.substDecl, Option.bind_some] using
                  (ih hΓ hmb).2.2.2 hp (by simp only [Value.substDecl, Option.bind_some])
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he => .resBorrowLeft rfl hd ((ih hΓ hf).1 hp he),
        fun hp he => .resBorrowLeft rfl hd ((ih hΓ hf).2.1 hp he), hpre⟩
  case resLoanRight =>
      intro Γ' Α₀ v w α β τp τc τf he hd hpc hcf hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resLoanRight he hd hpc hcf hs
      subst he
      have hpost :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d αs τs →
            SubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d αs' τs')) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d αs' τs' →
            SubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d αs τs)) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
            have hml : WfDeclTy D false p T_d (.mutLoan (some (T_d.lifetimes[j]).name) gf) :=
              ⟨.mutLoan hj rfl rfl hqβ hgf.variance, Value.WellFormed.mutLoan_iff.mpr hgf.wf⟩
            have hw := Value.WellFormed.resLoan_iff.mp hf.wf
            constructor
            · intro hp he
              simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he
              subst_vars
              apply SubtypeTF.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact Compat.substDecl hD hw.1 hgp.arity
              · exact Compat.substDecl hD (hw.1.symm.trans hw.2.1) hgc.arity
              · simpa only [Value.substDecl, Option.bind_some] using
                  (ih hΓ hml).1 hp (by simp only [Value.substDecl, Option.bind_some])
            · intro hp he
              simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he
              subst_vars
              apply SubtypeTF.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact Compat.substDecl hD hw.1 hgp.arity
              · exact Compat.substDecl hD (hw.1.symm.trans hw.2.1) hgc.arity
              · simpa only [Value.substDecl, Option.bind_some] using
                  (ih hΓ hml).2.1 hp (by simp only [Value.substDecl, Option.bind_some])
        | var a => exact ⟨(hdr.varTrans hΓ hf d).1, (hdr.varTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he => .resLoanRight rfl hd hpc hcf ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .resLoanRight rfl hd hpc hcf ((ih hΓ hf).2.2.2 hp he)⟩
  case resBorrowRight =>
      intro Γ' Α₀ v w α β τp τf he hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resBorrowRight he hs
      subst he
      have hpost :
          (.covariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d αs τs →
            SubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d αs' τs')) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d αs' τs' →
            SubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d αs τs)) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
            have hw := Value.WellFormed.resBorrow_iff.mp hf.wf
            have hmb : WfDeclTy D false p T_d (.mutBorrow (some (T_d.lifetimes[j]).name) gf gp) :=
              ⟨.mutBorrow hj rfl rfl hqβ (fun _ => hgf.variance) hgp.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.wf, hgp.wf⟩⟩
            constructor
            · intro hp he
              simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he
              subst_vars
              apply SubtypeTF.resBorrowRight rfl
              simpa only [Value.substDecl, Option.bind_some] using
                (ih hΓ hmb).1 hp (by simp only [Value.substDecl, Option.bind_some])
            · intro hp he
              simp only [Value.substDecl, Option.bind_some] at he ⊢
              injection he
              subst_vars
              apply SubtypeTF.resBorrowRight rfl
              simpa only [Value.substDecl, Option.bind_some] using
                (ih hΓ hmb).2.1 hp (by simp only [Value.substDecl, Option.bind_some])
        | var a => exact ⟨(hdr.varTrans hΓ hf d).1, (hdr.varTrans hΓ hf d).2.1⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he => .resBorrowRight rfl ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .resBorrowRight rfl ((ih hΓ hf).2.2.2 hp he)⟩
  case resLoan =>
      intro Γ' Α₀ v w α α' β β' τp τ'p τc τ'c τf τ'f
        he0 he1 hα hβ hp hc hff ihp ihc ihf hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resLoan he0 he1 hα hβ hp hc hff
      subst he0; subst he1
      cases f with
      | resLoan γ gp gc δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hpol he => ?_, fun hpol he => ?_, fun hpol he => ?_, fun hpol he => ?_⟩
          · injection he with ha hep hec hb hef
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hpol) hep)
              ((ihc hΓ hgc).1 hpol hec) ((ihf hΓ hgf).1 hpol hef)
          · injection he with ha hep hec hb hef
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hpol) hep)
              ((ihc hΓ hgc).2.1 hpol hec) ((ihf hΓ hgf).2.1 hpol hef)
          · injection he with ha hep hec hb hef
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hpol) hep)
              ((ihc hΓ hgc).2.2.1 hpol hec) ((ihf hΓ hgf).2.2.1 hpol hef)
          · injection he with ha hep hec hb hef
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hpol) hep)
              ((ihc hΓ hgc).2.2.2 hpol hec) ((ihf hΓ hgf).2.2.2 hpol hef)
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case resBorrow =>
      intro Γ' Α₀ v w α α' β β' τp τ'p τf τ'f
        he0 he1 hα hβ hp hff ihp ihf hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resBorrow he0 he1 hα hβ hp hff
      subst he0; subst he1
      cases f with
      | resBorrow γ gp δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hpol he => ?_, fun hpol he => ?_, fun hpol he => ?_, fun hpol he => ?_⟩
          · injection he with ha hep hb hef
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 hpol hep)
              ((ihf hΓ hgf).2.2.2 (Variance.reverse_le_reverse hpol) hef)
          · injection he with ha hep hb hef
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 hpol hep)
              ((ihf hΓ hgf).2.2.1 (Variance.reverse_le_reverse hpol) hef)
          · injection he with ha hep hb hef
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              ((ihp hΓ hgp).2.2.1 hpol hep)
              ((ihf hΓ hgf).2.1 (Variance.reverse_le_reverse hpol) hef)
          · injection he with ha hep hb hef
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              ((ihp hΓ hgp).2.2.2 hpol hep)
              ((ihf hΓ hgf).1 (Variance.reverse_le_reverse hpol) hef)
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case refl =>
      intro Γ' Α₀ v w he₀ hΓ p f hf
      subst he₀
      exact ⟨fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha⟩
  case mutBorrow =>
      intro Γ' Α₀ v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur ihp ihc hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutBorrow he0 he1 hle hprom hcur
      subst he0; subst he1
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).1 hp hgce)
          · injection he with hβ hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).2.1 hp hgce)
          · injection he with hα hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).2.2.1 hp hgce)
          · injection he with hα hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).2.2.2 hp hgce)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrBorrow =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hss hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrBorrow he0 he1 hle hss
      subst he0; subst he1
      cases f with
      | shrBorrow γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hst := SharedSubtype.substDeclTrans hD hdr.shared hss hΓ hg
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .shrBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle)) (hst.1 hp hge)
          · injection he with hβ hge
            exact .shrBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle)) (hst.2.1 hp hge)
          · injection he with hα hge
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp)) (hst.2.2.1 hp hge)
          · injection he with hα hge
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp)) (hst.2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case mutLoan =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | mutLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp)) ((ih hΓ hg).1 hp hge)
          · injection he with hβ hge
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp)) ((ih hΓ hg).2.1 hp hge)
          · injection he with hα hge
            exact .mutLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.1 hp hge)
          · injection he with hα hge
            exact .mutLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrLoan =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | shrLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .shrLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp))
              (((ih hΓ hg).1 hp hge).relax_insert (LftLe.trans (LftLe.refl hβ) (hfwd hp)))
          · injection he with hβ hge
            exact .shrLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp))
              (((ih hΓ hg).2.1 hp hge).relax_insert (LftLe.trans (LftLe.refl hβ) (hbwd hp)))
          · injection he with hα hge
            exact .shrLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.1 hp hge)
          · injection he with hα hge
            exact .shrLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source keeps its shared loan and
         `Subtype-SharedLoan-Subsumed` is re-applied at the transported source
         lifetime, which is still below the same witness `β? ∈ Α`. -/
      intro Γ' Α₀ v w α β τ τ' he0 he1 hmem hle hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoanSubsumed he0 he1 hmem hle hs
      subst he0; subst he1
      refine ⟨fun hp he => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).1 hp he),
        fun hp he => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (hα ▸ hle))
              ((ih hΓ hg).2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (hα ▸ hle))
              ((ih hΓ hg).2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case box =>
      intro Γ' Α₀ v w τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .box he0 he1 hs
      subst he0; subst he1
      cases f with
      | box g =>
          have hg := hf.box_inv
          simp only [Value.substDecl]
          exact ⟨fun hp he => .box rfl rfl ((ih hΓ hg).1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.2.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.2.2 hp (by injection he))⟩
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case tuple =>
      intro Γ' Α₀ v w as bs he0 he1 hlen hss ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .tuple he0 he1 hlen hss
      subst he0; subst he1
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1 hp (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).2.1 hp (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case bot =>
      intro Γ' Α₀ v w τ τb he0 he1 hforget hcompat hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .bot he0 he1 hforget hcompat
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he => .bot rfl rfl
          (Forgettable.of_subtype hD (hdr.wfInst hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) ((hdr.compat hf.wf).symm)),
        fun hp he => .bot rfl rfl
          (Forgettable.of_subtype hD (hdr.wfInst' hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) (hdr.compat hf.wf))⟩
      · intro hp he
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans ((hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)).symm) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans (hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
  case mutBorrowDeadRight =>
      intro Γ' Α₀ v w α τp τc he1 hd hforget hpc hc hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutBorrowDeadRight he1 hd hforget hpc hc
      subst he1
      refine ⟨?_, ?_,
        fun hp he => .mutBorrowDeadRight rfl hd
          (Forgettable.of_subtype hD (hdr.wfInst hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget)) hpc
          (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun hp he => .mutBorrowDeadRight rfl hd
          (Forgettable.of_subtype hD (hdr.wfInst' hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget)) hpc
          (Compat.trans ((hdr.compat hf.wf).symm) (he ▸ hc))⟩
      · intro hp he
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.mutBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα hgp hgc
            subst hgp; subst hgc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget
              (Compat.trans ((hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.1).symm)
                (Compat.trans hpc (hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.2))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.mutBorrow_inv
            have hcv := Compat.trans (he ▸ hc) ((hdr.compat hf.wf).symm)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα hgp hgc
            subst hgp; subst hgc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget
              (Compat.trans (hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.1)
                (Compat.trans hpc ((hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.2).symm))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case shrBorrowDeadRight =>
      intro Γ' Α₀ v w α τ he1 hd hforget hc hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrBorrowDeadRight he1 hd hforget hc
      subst he1
      refine ⟨?_, ?_,
        fun hp he => .shrBorrowDeadRight rfl hd
          (Forgettable.of_subtype hD (hdr.wfInst hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun hp he => .shrBorrowDeadRight rfl hd
          (Forgettable.of_subtype hD (hdr.wfInst' hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans ((hdr.compat hf.wf).symm) (he ▸ hc))⟩
      · intro hp he
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) ((hdr.compat hf.wf).symm)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he),
        fun hp he => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case shrLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he),
        fun hp he => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs hforget ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoanRight he0 he1 hs hforget
      subst he0; subst he1
      have hkill : Ctx.Le Γ (Γ'.kill α) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' α)
      refine ⟨?_, ?_,
        fun hp he => .mutLoanRight rfl rfl ((ih hkill hf).2.2.1 hp he)
          (Forgettable.of_subtype hD (hdr.wfInst hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget)),
        fun hp he => .mutLoanRight rfl rfl ((ih hkill hf).2.2.2 hp he)
          (Forgettable.of_subtype hD (hdr.wfInst' hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).1 hp hτ').mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).2.1 hp hτ').mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanSame =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoanSame he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.2 hp he)⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).2.1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case shrLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.2 hp he)⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα' hτ'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).1 hp hτ').relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα' hτ'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).2.1 hp hτ').relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case adt =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hlenb hlft hlenσ hsv ihv hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .adt he0 he1 hd hlenb hlft hlenσ hsv
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨⟨U'_d, hdU', _, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hf.wf
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hdU'
          have hlfwd : Variance.covariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs)) (cs[i].bind (T_d.lftArg αs')) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
            rw [hcli]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          have hlbwd : Variance.contravariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs')) (cs[i].bind (T_d.lftArg αs)) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
            rw [hcli]
            exact LftComp.of_reverse
              (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlfwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).1 (Variance.le_compose hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlbwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).2.1 (Variance.reverse_le_compose hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlfwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.1
                (Variance.le_compose hp) (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlbwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.2
                (Variance.reverse_le_compose hp) (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case cons =>
      intro Γ' Α₀ v w U n σs σs' us us' he0 he1 hlenσ hcompat hlenu hus ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .cons he0 he1 hlenσ hcompat hlenu hus
      subst he0; subst he1
      cases f with
      | cons U' n' gs ws =>
          obtain ⟨hfa, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case consAdt =>
      intro Γ' Α₀ v w U U_d n bs' σs σs' us tf he0 he1 hd hlenb hlenσ hcompat hn htf hlenu hus
        ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w :=
        .consAdt he0 he1 hd hlenb hlenσ hcompat hn htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hn
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              refine (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf (by omega))).1 hp ?_
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hn
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              refine (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf (by omega))).2.1 hp ?_
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case adtStruct =>
      intro Γ' Α₀ v w U U_d bs σs σs' us tf he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus
        ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w :=
        .adtStruct he0 he1 hd hlenb hcl hlenσ hcompat htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .adtStruct rfl rfl hd hlenb hcl
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .adtStruct rfl rfl hd hlenb hcl
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
                (WfDeclTy.fieldType_false hD hd hf hk)).2.2.1 hp ?_
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
                (WfDeclTy.fieldType_false hD hd hf hk)).2.2.2 hp ?_
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case adtStructAdt =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hone hlenb hlenb' hlenσ hcompat hus
        ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w :=
        .adtStructAdt he0 he1 hd hone hlenb hlenb' hlenσ hcompat hus
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf hkf)).1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun a => a.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d αs τs)))[k]'(by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d αs τs := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf hkf)).2.1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun a => a.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d αs' τs')))[k]'(by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d αs' τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun a => a.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d αs' τs'))).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hki hΓ (WfDeclTy.fieldType_false hD hd hf hkf)).2.2.1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun a => a.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d αs' τs')))[k] =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d αs' τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun a => a.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d αs τs))).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hki hΓ (WfDeclTy.fieldType_false hD hd hf hkf)).2.2.2 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun a => a.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d αs τs)))[k] =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d αs τs := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case covariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he => .covariant ((ih hΓ hf).1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.2.2 hp he)⟩
  case contravariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he => .contravariant ((ih hΓ hf).2.2.2 hp he),
        fun hp he => .contravariant ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .contravariant ((ih hΓ hf).2.1 hp he),
        fun hp he => .contravariant ((ih hΓ hf).1 hp he)⟩
  case invariant =>
      intro Γ' a b _ _ ih₀ ih₁ hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      exact ⟨fun hp he => .invariant ((ih₀ hΓ hf).1 (hco hp) he) ((ih₁ hΓ hf).2.2.2 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.1 (hco hp) he) ((ih₁ hΓ hf).2.2.1 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.2.1 (hco hp) he) ((ih₁ hΓ hf).2.1 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.2.2 (hco hp) he) ((ih₁ hΓ hf).1 (hco hp) he)⟩

/-- A shared composition package follows from the core shared-transitivity
    theorem, independently of TF cut elimination. -/
private theorem SharedSubtypeV.Comp.of_wf {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (hwa : a.WellFormed D Δ) (h : SharedSubtypeV D Δ Γ q a b) :
    SharedSubtypeV.Comp D Δ Γ q a b := by
  have hwb : b.WellFormed D Δ := (h.wellFormed_iff hD).mp hwa
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' z hΓ hbz
    exact SharedSubtype.trans hD hwa (((h.of_le hq).out_cov).mono hΓ) hbz
  · intro hq Γ' w hΓ hwa'
    exact SharedSubtype.trans hD ((SharedSubtype.wellFormed_iff hD hwa').mpr hwa)
      hwa' (((h.of_le hq).out_cov).mono hΓ)
  · intro hq Γ' z hΓ haz
    exact SharedSubtype.trans hD hwb (((h.of_le hq).out_contra).mono hΓ) haz
  · intro hq Γ' w hΓ hwb'
    exact SharedSubtype.trans hD ((SharedSubtype.wellFormed_iff hD hwb').mpr hwb)
      hwb' (((h.of_le hq).out_contra).mono hΓ)

/- The distinguished height bounds the derivation whose two-sided cut property
   is being proved. Partners are unrestricted only in the induction hypothesis
   for strictly smaller distinguished heights. -/
private def TFHeightComposable (D : DeclCtx) (Δ : TyVarCtx) (n : Nat) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {a b : Value},
    SubtypeTFHeight D Δ n Γ Α a b →
    (a.WellFormed D Δ → ∀ {c : Value},
      SubtypeTF D Δ Γ Α b c → SubtypeTF D Δ Γ Α a c) ∧
    (b.WellFormed D Δ → ∀ {c : Value},
      SubtypeTF D Δ Γ Α c a → SubtypeTF D Δ Γ Α c b)

private theorem SubtypeVTFHeight.comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, TFHeightComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SubtypeVTFHeight D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SubtypeVTF.Comp D Δ Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hbz
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwa hbz
    · intro hq Γ' Α w hΓ hwa'
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwb hwa'
    · intro hq
      exact False.elim (Variance.contravariant_not_le_covariant hq)
    · intro hq
      exact False.elim (Variance.contravariant_not_le_covariant hq)
  | contravariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq
      exact False.elim (Variance.covariant_not_le_contravariant hq)
    · intro hq
      exact False.elim (Variance.covariant_not_le_contravariant hq)
    · intro hq Γ' Α z hΓ haz
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwb haz
    · intro hq Γ' Α w hΓ hwb'
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwa hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hbz
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwa hbz
    · intro hq Γ' Α w hΓ hwa'
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwb hwa'
    · intro hq Γ' Α z hΓ haz
      exact (ih _ (by omega) (h'.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwb haz
    · intro hq Γ' Α w hΓ hwb'
      exact (ih _ (by omega) (h'.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwa hwb'

private theorem SubtypeVTFHeight.erase {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {p : Variance} {a b : Value}
    (h : SubtypeVTFHeight D Δ n Γ p a b) : SubtypeVTF D Δ Γ p a b := by
  cases h with
  | covariant h => exact .covariant h.erase
  | contravariant h => exact .contravariant h.erase
  | invariant h h' => exact .invariant h.erase h'.erase

private theorem SubtypeVTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVTF D Δ Γ p a b)
    (hD : D.WellFormed) (hw : a.WellFormed D Δ) : Compat D a b := by
  cases h with
  | covariant h => exact h.toCompat hD hw
  | contravariant h => exact (h.toCompat_target hD hw).symm
  | invariant h h' => exact h.toCompat hD hw

private theorem SubtypeTF.adt_args_wf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SubstWfOk D T_d Δ τs τs' := by
  have hsub : Subtype D Δ Γ ∅ (.adt T αs τs) (.adt T αs' τs') :=
    .adt rfl rfl hd hlenα hα hlenτ (fun j hj => (ht j hj).toSubtypeV)
  have hw' := (hsub.wellFormed_iff hD).mp hw
  obtain ⟨⟨T₀, hd₀, _, hn₀⟩, ha⟩ := Value.WellFormed.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  obtain ⟨⟨T₁, hd₁, _, hn₁⟩, hb⟩ := Value.WellFormed.adt_iff.mp hw'
  obtain rfl := hd.unique hd₁
  exact ⟨hD, hn₀, hn₁, ha, hb, SubtypeVTF.map_shape hlenτ ht⟩

private theorem SubtypeTF.adt_fields {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (i k : Nat) (hk : k < (T_d.fieldTypes i αs τs).length) :
    SubtypeTF D Δ Γ Α (T_d.fieldTypes i αs τs)[k]
      ((T_d.fieldTypes i αs' τs')[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) :=
  (TypeDecl.fieldTypes_subtypeTF (hD.consistent hd) (hD.wfVarianceCond hd)
    (hD.wellFormedCtors hd) (SubtypeTF.adt_args_wf hD hd hw hlenα hα hlenτ ht)
    hlenα hα hlenτ ht k hk).of_empty_alpha

private theorem SubstHdrTF.of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, TFHeightComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTFHeight D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SubstHdrTF D Δ Γ T_d αs αs' τs τs' := by
  have ht : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).erase
  have hok := SubtypeTF.adt_args_wf hD hd hw hlenα hα hlenτ ht
  have hc : ∀ j (hj : j < τs.length),
      SubtypeVTF.Comp D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).comp_of_smaller ih hk
      (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  have hs : ∀ j (hj : j < τs.length),
      SharedSubtypeV.Comp D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => SharedSubtypeV.Comp.of_wf hD (hok.args _ (List.getElem_mem hj))
      ((ht j hj).toSubtypeV.toShared hD (hok.args _ (List.getElem_mem hj)))
  have shared : SubstHdr D Δ Γ T_d αs αs' τs τs' :=
    SubstHdr.ofPositional (hD.consistent hd).2.2.2.1
      (hD.consistent hd).2.2.2.2.1 hok hlenα hα hlenτ
      (fun j hj => (hs j hj).2.1) (fun j hj => (hs j hj).2.2.2)
      (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2.2.1)
  exact SubstHdrTF.ofPositional (hD.consistent hd).2.2.2.2.1 shared hlenτ
    (fun j hj => (hc j hj).2.1) (fun j hj => (hc j hj).2.2.2)
    (fun j hj => (hc j hj).1) (fun j hj => (hc j hj).2.2.1)

private def TypeDecl.headerTemplate (T_d : TypeDecl) (T : String) : Value :=
  .adt T (T_d.lifetimes.map (fun b => some b.name))
    (T_d.typeVars.map (fun b => .var b.name))

private theorem TypeDecl.headerTemplate_wf {D : DeclCtx} {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) :
    WfDeclTy D false .covariant T_d (T_d.headerTemplate T) := by
  constructor
  · refine .adt rfl hd (by simp) ?_ (by simp) ?_
    · intro i hi
      have hi' : i < T_d.lifetimes.length := by simpa using hi
      refine ⟨i, hi', ?_, ?_⟩
      · simp only [List.getElem_map]
      · simpa only [Variance.compose, TypeDecl.lftVariance_getElem hi'] using
          (Variance.le_refl (p := (T_d.lifetimes[i]).variance))
    · intro j hj
      have hj' : j < T_d.typeVars.length := by simpa using hj
      simp only [List.getElem_map]
      exact .var hj' rfl rfl (by
        simpa only [Variance.compose, TypeDecl.tyVarVariance_getElem hj'] using
          (Variance.le_refl (p := (T_d.typeVars[j]).variance)))
  · refine Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, by simp, by simp⟩, ?_⟩
    intro τ hτ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hτ
    exact Value.WellFormed.var_iff.mpr (by
      change b.name ∈ T_d.boundTypeVars
      simp only [TypeDecl.boundTypeVars, List.mem_toFinset]
      exact List.mem_map_of_mem hb)

private theorem TypeDecl.headerTemplate_subst {T_d : TypeDecl} {T : String}
    (hndα : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndτ : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlenα : αs.length = T_d.lifetimes.length)
    (hlenτ : τs.length = T_d.typeVars.length) :
    (T_d.headerTemplate T).substDecl T_d αs τs = .adt T αs τs := by
  simp only [TypeDecl.headerTemplate, Value.substDecl, List.map_map]
  congr 1
  · refine List.ext_getElem (by simp [hlenα]) ?_
    intro i hi hi'
    have hi'' : i < T_d.lifetimes.length := by simpa using hi
    simp only [List.getElem_map, Function.comp_apply, Option.bind_some, TypeDecl.lftArg_getElem hndα hi'',
      List.getElem?_eq_getElem hi', Option.getD_some]
  · refine List.ext_getElem (by simp [hlenτ]) ?_
    intro j hj hj'
    have hj'' : j < T_d.typeVars.length := by simpa using hj
    simp only [List.getElem_map, Function.comp_apply, Value.substDecl, TypeDecl.tyArg_getElem hndτ hj'',
      List.getElem?_eq_getElem hj', Option.getD_some]

private theorem SubtypeTF.adt_comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, TFHeightComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTFHeight D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SubtypeVTF.Comp D Δ Γ .covariant (.adt T αs τs) (.adt T αs' τs') := by
  have hdr := SubstHdrTF.of_smaller hD ih hk hd hw hlenα hα hlenτ hτ
  obtain ⟨⟨T₀, hd₀, hnα, hnτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  have hf := TypeDecl.headerTemplate_wf hd
  have he₀ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα.symm hnτ.symm
  have hnα' : αs'.length = T_d.lifetimes.length := by omega
  have hnτ' : τs'.length = T_d.typeVars.length := by omega
  have he₁ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα' hnτ'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' Α z hΓ hz
    have ht := (hz.substDeclTrans hD hdr hΓ hf).2.2.1 Variance.le_refl he₁.symm
    simpa only [he₀] using ht
  · intro hq Γ' Α w hΓ hw'
    have ht := (hw'.substDeclTrans hD hdr hΓ hf).1 Variance.le_refl he₀.symm
    simpa only [he₁] using ht
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)

private theorem natLex_right_of_eq {a b c d : Nat} (he : a = c) (hlt : b < d) :
    Prod.Lex Nat.lt Nat.lt (a, b) (c, d) := by
  subst he
  exact Prod.Lex.right _ hlt

/- Focus selects the original certificate whose height is primary. The `small`
   callbacks compose a strictly smaller distinguished certificate with any
   finite partner. A manufactured field transport may therefore enlarge only
   the secondary component. Swapping mutable promises also flips focus.
   Ordinary wrapper commutations decrease one input and preserve the other. -/
set_option maxHeartbeats 2000000 in
private theorem SubtypeTFHeight.cut {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {n m : Nat} {Γ : LftCtx} {Α : LftSet} {a b c : Value}
    (h₀ : SubtypeTFHeight D Δ n Γ Α a b) (h₁ : SubtypeTFHeight D Δ m Γ Α b c)
    (hw : a.WellFormed D Δ) (focus : Bool) : SubtypeTF D Δ Γ Α a c := by
  have small : ∀ k < (if focus then n else m), TFHeightComposable D Δ k := by
    intro k hk Γ' Α' x y hx
    constructor
    · intro hwx z hyz
      obtain ⟨r, hz⟩ := hyz.hasHeight
      exact SubtypeTFHeight.cut hD hx hz hwx true
    · intro hwy z hzx
      obtain ⟨r, hz⟩ := hzx.hasHeight
      have hwx := (hx.erase.wellFormed_iff hD).mpr hwy
      have hwz := (hzx.wellFormed_iff hD).mpr hwx
      exact SubtypeTFHeight.cut hD hz hx hwz false
  have hright := h₁
  cases h₁ with
  | symbolicLeft he h =>
      subst he
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he₁ g =>
          cases he₁
          exact .symbolicLeft he₀ (SubtypeTFHeight.cut hD g h (by simp) focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | resLoanLeft he hp hc hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he₁ hm hl g =>
          subst he₀; subst he₁
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he => cases he
  | symbolicElim he₀ he₁ =>
      subst he₀; subst he₁
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he₁ g =>
          cases he₁
          exact .symbolicLeft he₀ g.erase
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | resLoanLeft he hp hc hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he₁ hm hl g =>
          subst he₀; subst he₁
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he => cases he
  | symbolicSubtype he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he g =>
          cases he
          exact .symbolicSubtype he₀ he₁ (SubtypeTFHeight.cut hD g h (by simp) focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | resLoanLeft he hp hc hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he => cases he
  | literalValue he₀ he₁ =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | literalValue he₀ he =>
          rename_i lit
          cases lit with
          | bool b => simp [Literal.Val.toType, Literal.Val.ty] at he
          | u32 v => simp [Literal.Val.toType, Literal.Val.ty] at he
          | i32 v => simp [Literal.Val.toType, Literal.Val.ty] at he
      | symbolicElim he₀ he =>
          cases he
          exact .symbolicLeft he₀ (.literalValue rfl he₁)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | resLoanLeft he hp hc hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | symbolicSubtype _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he => cases he
  | ifThenElse he₀ he₁ h₀' h₁' =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | ifThenElse he₀ he g₀ g₁ =>
          cases he
          subst he₀
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElse rfl he₁
            (SubtypeTFHeight.cut hD g₀ h₀' hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ h₁' hr.2.2 focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | resLoanLeft he hp hc hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he => cases he
  | ifThenElseElim he h₀' h₁' =>
      subst he
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | ifThenElse he₀ he g₀ g₁ =>
          cases he
          subst he₀
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ h₀' hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ h₁' hr.2.2 focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | resLoanLeft he hp hc hf g =>
          subst he
          exact .resLoanLeft rfl hp hc hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he => cases he
  | resLoanRight he hd hpc hcf g =>
      exact .resLoanRight he hd hpc hcf (SubtypeTFHeight.cut hD h₀ g hw focus)
  | resBorrowRight he g =>
      exact .resBorrowRight he (SubtypeTFHeight.cut hD h₀ g hw focus)
  | resLoanLeft he hpc₀ hcf₀ hguard h =>
      subst he
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he hα hβ gp gc gf =>
          injection he
          subst_vars
          have hr := Value.WellFormed.resLoan_iff.mp hw
          have hfg := Forgettable.of_subtype hD
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩)
            (Subtype.mutBorrow (α := none) (β := none) rfl rfl (.refl rfl) gp.erase.toSubtype gc.erase.toSubtype)
            hguard
          exact .resLoanLeft rfl hr.1 (hr.1.symm.trans hr.2.1) hfg
            (SubtypeTFHeight.cut hD (.mutLoan rfl rfl hβ gf) h
              (Value.WellFormed.mutLoan_iff.mpr hr.2.2.2.2) focus)
      | resLoanRight he hd hpc hcf g =>
          injection he
          subst_vars
          exact SubtypeTFHeight.cut hD g h hw focus
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRight he | box _ he | tuple _ he | bot _ he
      | mutBorrowDeadRight he | shrBorrowDeadRight he | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he => cases he
  | resBorrowLeft he hd h =>
      subst he
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he hα hβ gp gf =>
          injection he
          subst_vars
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl (LftDead.leDead hd hα)
            (SubtypeTFHeight.cut hD (.mutBorrow rfl rfl hβ gf gp) h
              (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | resBorrowRight he g =>
          injection he
          subst_vars
          exact SubtypeTFHeight.cut hD g h hw focus
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRight he | box _ he | tuple _ he | bot _ he
      | mutBorrowDeadRight he | shrBorrowDeadRight he | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he => cases he
  | resLoan he₀ he₁ hα hβ hp hc hf =>
      have hmid := (h₀.erase.wellFormed_iff hD).mp hw
      have hfinal := (hright.erase.wellFormed_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he gα gβ gp gc gf =>
          injection he
          subst_vars
          have hr := Value.WellFormed.resLoan_iff.mp hw
          have hz := Value.WellFormed.resLoan_iff.mp hfinal
          exact .resLoan rfl rfl (.trans hα gα) (.trans gβ hβ)
            (SubtypeTFHeight.cut hD hp gp hz.2.2.1 (!focus))
            (SubtypeTFHeight.cut hD gc hc hr.2.2.2.1 focus)
            (SubtypeTFHeight.cut hD gf hf hr.2.2.2.2 focus)
      | resLoanRight he hd hpc hcf g =>
          injection he
          subst_vars
          have hz := Value.WellFormed.resLoan_iff.mp hfinal
          exact .resLoanRight rfl (LftDead.leDead hd hα) hz.1 (hz.1.symm.trans hz.2.1)
            (SubtypeTFHeight.cut hD g (.mutLoan rfl rfl hβ hf) hw focus)
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRight he | box _ he | tuple _ he | bot _ he
      | mutBorrowDeadRight he | shrBorrowDeadRight he | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he => cases he
  | resBorrow he₀ he₁ hα hβ hp hf =>
      have hmid := (h₀.erase.wellFormed_iff hD).mp hw
      have hfinal := (hright.erase.wellFormed_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he gα gβ gp gf =>
          injection he
          subst_vars
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          have hz := Value.WellFormed.resBorrow_iff.mp hfinal
          exact .resBorrow rfl rfl (.trans gα hα) (.trans hβ gβ)
            (SubtypeTFHeight.cut hD gp hp hr.2.1 focus)
            (SubtypeTFHeight.cut hD hf gf hz.2.2 (!focus))
      | resBorrowRight he g =>
          injection he
          subst_vars
          exact .resBorrowRight rfl
            (SubtypeTFHeight.cut hD g (.mutBorrow rfl rfl hβ hf hp) hw focus)
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRight he | box _ he | tuple _ he | bot _ he
      | mutBorrowDeadRight he | shrBorrowDeadRight he | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he => cases he
  | refl he =>
      subst he
      exact h₀.erase
  | mutBorrow he₀ he₁ hle hp hc =>
      have hmid := (h₀.erase.wellFormed_iff hD).mp hw
      have right : SubtypeTF D Δ Γ Α b c := .mutBorrow he₀ he₁ hle hp.erase hc.erase
      have hfinal := (right.wellFormed_iff hD).mp hmid
      have hcompat := right.toCompat hD hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow he₀ he hl gp gc =>
          cases he
          subst he₀; subst he₁
          exact .mutBorrow rfl rfl (LftLe.trans hle hl)
            (SubtypeTFHeight.cut hD hp gp (Value.WellFormed.mutBorrow_iff.mp hfinal).2.1 (!focus))
            (SubtypeTFHeight.cut hD gc hc (Value.WellFormed.mutBorrow_iff.mp hw).2.2 focus)
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he hd hf hpc hcomp =>
          cases he
          exact .mutBorrowDeadRight he₁ (LftDead.leDead hd hle) hf
            (Value.WellFormed.mutBorrow_iff.mp (he₁ ▸ hfinal)).1 (hcomp.trans (he₁ ▸ hcompat))
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc)
              (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | shrBorrow he₀ he₁ hle hs =>
      have right : SubtypeTF D Δ Γ Α b c := .shrBorrow he₀ he₁ hle hs
      have hcompat := right.toCompat hD ((h₀.erase.wellFormed_iff hD).mp hw)
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow he₀ he hl g =>
          cases he
          exact .shrBorrow he₀ he₁ (LftLe.trans hle hl) (.transRule g hs)
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright
              (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he hd hf hcomp =>
          cases he
          exact .shrBorrowDeadRight he₁ (LftDead.leDead hd hle) hf (hcomp.trans (he₁ ▸ hcompat))
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright
              (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright
              (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | mutLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .mutLoan rfl he₁ (LftLe.trans hl hle)
            (SubtypeTFHeight.cut hD g h (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight he₀ he g hf =>
          cases he
          subst he₀
          exact .mutLoanRight rfl he₁
            (SubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.kill_le hle) AlphaRetarget.same)
              (h.transport (Nat.le_refl _) (Ctx.Le.kill_self Γ _) AlphaRetarget.same)
              hw focus) hf
      | mutLoanSame he₀ he g =>
          cases he
          subst he₀
          exact .mutLoanSame rfl he₁ (SubtypeTFHeight.cut hD g h hw focus)
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | shrLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .shrLoan rfl he₁ (LftLe.trans hl hle)
            (SubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_le hle))
              h (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          cases he
          subst he₀
          exact .shrLoanRight rfl he₁
            (SubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_le hle))
              h hw focus)
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | shrLoanSubsumed he₀ he₁ hm hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanSubsumed rfl he₁ hm hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .shrLoanSubsumed rfl he₁ hm (LftLe.trans hl hle)
            (SubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ)
                (AlphaRetarget.same.insert_head (Or.inr ⟨_, hm, hle⟩)))
              h (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm' hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm' hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          cases he
          subst he₀; subst he₁
          exact SubtypeTFHeight.cut hD
            (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ)
              (AlphaRetarget.same.insert_head (Or.inr ⟨_, hm, hle⟩)))
            h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | box he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .box rfl he₁ h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hle g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hle
            (SubtypeTFHeight.cut hD g (.box rfl he₁ h)
              (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box he₀ he g =>
          cases he
          subst he₀
          exact .box rfl he₁
            (SubtypeTFHeight.cut hD g h (Value.WellFormed.box_iff.mp hw) focus)
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.box rfl he₁ h)
              (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.box rfl he₁ h)
              (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | tuple he₀ he₁ hlen h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .tuple rfl he₁ hlen (fun i hi => (h i hi).erase)
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple he₀ he hn g =>
          cases he
          subst he₀
          exact .tuple rfl he₁ (hn.trans hlen) (fun i hi =>
            SubtypeTFHeight.cut hD (g i hi) (h i (by omega))
              (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem hi)) focus)
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | bot he₀ he₁ hf hc =>
      subst he₀
      exact .bot rfl he₁ (Forgettable.of_subtype hD hw h₀.erase.toSubtype hf)
        (hc.trans (h₀.erase.toCompat hD hw).symm)
  | mutBorrowDeadRight he hd hf hpc hc =>
      exact .mutBorrowDeadRight he hd (Forgettable.of_subtype hD hw h₀.erase.toSubtype hf)
        hpc ((h₀.erase.toCompat hD hw).trans hc)
  | shrBorrowDeadRight he hd hf hc =>
      exact .shrBorrowDeadRight he hd (Forgettable.of_subtype hD hw h₀.erase.toSubtype hf)
        ((h₀.erase.toCompat hD hw).trans hc)
  | mutLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .mutLoanDeadLeft rfl he₁ (LftDead.leDead hd hl)
            (SubtypeTFHeight.cut hD g h (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight he₀ he g hf =>
          cases he
          subst he₀; subst he₁
          exact SubtypeTFHeight.cut hD
            (g.transport (Nat.le_refl _) (Ctx.Le.kill_dead hd) AlphaRetarget.same) h hw focus
      | mutLoanSame he₀ he g =>
          cases he
          subst he₀; subst he₁
          exact SubtypeTFHeight.cut hD g h hw focus
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | shrLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          cases he
          subst he₀
          exact .shrLoanDeadLeft rfl he₁ (LftDead.leDead hd hl)
            (SubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_dead hd))
              h (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          cases he
          subst he₀; subst he₁
          exact SubtypeTFHeight.cut hD
            (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_dead hd))
            h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | mutLoanRight he₀ he₁ h hf =>
      subst he₀
      exact .mutLoanRight rfl he₁
        (SubtypeTFHeight.cut hD
          (h₀.transport (Nat.le_refl _) (Ctx.Le.kill_self Γ _) AlphaRetarget.same)
          h hw focus)
        (Forgettable.of_subtype hD hw h₀.erase.toSubtype hf)
  | mutLoanSame he₀ he₁ h =>
      subst he₀
      exact .mutLoanSame rfl he₁ (SubtypeTFHeight.cut hD h₀ h hw focus)
  | shrLoanRight he₀ he₁ h =>
      subst he₀
      exact .shrLoanRight rfl he₁
        (SubtypeTFHeight.cut hD
          (h₀.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_right _))
          h hw focus)
  | adt he₀ he₁ hd hnα hl hnτ hτ =>
      have hmid := (h₀.erase.wellFormed_iff hD).mp hw
      subst he₀; subst he₁
      cases focus with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at small
          have hc := SubtypeTF.adt_comp_of_smaller hD small (by omega)
            hd hmid hnα hl hnτ hτ
          exact hc.2.1 Variance.le_refl (Ctx.Le.refl Γ) h₀.erase
      | true =>
          simp only [↓reduceIte] at small
          have hargs := (Value.WellFormed.adt_iff.mp hmid).2
          cases h₀ with
          | symbolicLeft he g =>
              subst he
              exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) true)
          | ifThenElseElim he g₀ g₁ =>
              subst he
              have hr := Value.WellFormed.ifThenElse_iff.mp hw
              exact .ifThenElseElim rfl
                (SubtypeTFHeight.cut hD g₀ hright hr.2.1 true)
                (SubtypeTFHeight.cut hD g₁ hright hr.2.2 true)
          | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
          | ifThenElse _ he => cases he
          | resLoan _ he _ _ _ _ _ => cases he
          | resBorrow _ he _ _ _ _ => cases he
          | resLoanRight he _ _ _ _ => cases he
          | resBorrowRight he _ => cases he
          | resLoanLeft he hpc hcf hf g =>
              subst he
              exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
                (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) true)
          | resBorrowLeft he hd g =>
              subst he
              have hr := Value.WellFormed.resBorrow_iff.mp hw
              exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
                (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) true)
          | refl he => subst he; exact hright.erase
          | mutBorrow _ he _ _ _ => cases he
          | shrBorrow _ he _ _ => cases he
          | mutLoan _ he _ _ => cases he
          | shrLoan _ he _ _ => cases he
          | shrLoanSubsumed he₀ he hm hl' g =>
              subst he₀; subst he
              exact .shrLoanSubsumed rfl rfl hm hl'
                (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) true)
          | box _ he _ => cases he
          | tuple _ he _ _ => cases he
          | bot _ he _ _ => cases he
          | mutBorrowDeadRight he _ _ _ _ => cases he
          | shrBorrowDeadRight he _ _ _ => cases he
          | mutLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .mutLoanDeadLeft rfl rfl hd'
                (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) true)
          | shrLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .shrLoanDeadLeft rfl rfl hd'
                (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) true)
          | mutLoanRight _ he _ _ => cases he
          | mutLoanSame _ he _ => cases he
          | shrLoanRight _ he _ => cases he
          | adt he₀ he hd' hnα' hl' hnσ g =>
              cases he
              subst he₀
              have hc := SubtypeTF.adt_comp_of_smaller hD small (by omega)
                hd' hw hnα' hl' hnσ g
              exact hc.1 Variance.le_refl (Ctx.Le.refl Γ) hright.erase
          | cons _ he _ _ _ _ => cases he
          | consAdt he₀ he hd' hnα' hnσ hc hi hf hnυ g =>
              cases he
              obtain rfl := hd'.unique hd
              subst he₀; subst hf
              refine .consAdt rfl rfl hd (by omega) (hnσ.trans hnτ) ?_ hi rfl ?_ ?_
              · intro j hj
                exact (hc j hj).trans ((hτ j (by omega)).erase.compat hD
                  (hargs _ (List.getElem_mem (by omega))))
              · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
              · intro k hk
                exact (small _ (by omega) (g k hk)).1
                  ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
                  (SubtypeTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) _ k (by omega))
          | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
          | adtStructAdt he₀ he hd' hone hnα₀ hnα₁ hnσ hc g =>
              cases he
              obtain rfl := hd'.unique hd
              subst he₀
              refine .adtStructAdt rfl rfl hd hone hnα₀ (by omega) (hnσ.trans hnτ) ?_ ?_
              · intro j hj
                exact (hc j hj).trans ((hτ j (by omega)).erase.compat hD
                  (hargs _ (List.getElem_mem (by omega))))
              · intro k hk
                exact (small _ (by omega) (g k hk)).1
                  (TypeDecl.fieldTypes_wellFormed hD hd hw k hk)
                  (SubtypeTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) 0 k (by
                      simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
  | cons he₀ he₁ hnτ hc hnυ hυ =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .cons rfl he₁ (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct he₀ he hd hnα hone hnσ hg htf hnᵥ g =>
          cases he
          subst he₀; subst htf
          exact .adtStruct rfl he₁ hd hnα hone (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) rfl (hnᵥ.trans hnυ)
            (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              (TypeDecl.fieldTypes_wellFormed hD hd hw k hk) focus)
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | consAdt he₀ he₁ hd hnα hnτ hc hi hf hnυ hυ =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .consAdt rfl he₁ hd hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) hi hf (hnᵥ.trans hnυ)
            (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | consAdt _ he _ _ _ _ _ _ _ _ => cases he
      | adtStruct he₀ he hd' hnα' hone hnσ hg htf hnᵥ g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀; subst htf; subst hf
          exact .adtStructAdt rfl he₁ hd hone hnα' hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega)))
            (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              (TypeDecl.fieldTypes_wellFormed hD hd hw k hk) focus)
      | adtStructAdt _ he _ _ _ _ _ _ _ => cases he
  | adtStruct he₀ he₁ hd hnα hone hnτ hc hf hnυ hυ =>
      have hmid := (h₀.erase.wellFormed_iff hD).mp hw
      subst he₀; subst hf
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα' hl hnσ g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SubtypeTF.adt_comp_of_smaller hD small (by omega)
                hd hw hnα' hl hnσ g).1 Variance.le_refl (Ctx.Le.refl Γ) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStruct rfl he₁ hd (by omega) hone (hnσ.trans hnτ) ?_ rfl ?_ ?_
              · intro j hj
                exact ((g j hj).erase.compat hD
                  ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem hj))).trans
                  (hc j (by omega))
              · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormed_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormed hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
                exact (small _ (by omega) hfield).2 hwt
                  (SubtypeTF.adt_fields hD hd hw hnα' hl hnσ
                    (fun j hj => (g j hj).erase) 0 k hk)
      | cons _ he _ _ _ _ => cases he
      | consAdt he₀ he hd' hnα' hnσ hg hi htf hnᵥ g =>
          cases he
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          subst he₀; subst htf
          exact .cons rfl he₁ (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt he₀ he hd' hone' hnα₀ hnα₁ hnσ hg g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          refine .adtStruct rfl he₁ hd hnα₀ hone (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) rfl ?_ ?_
          · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
          · intro k hk
            exact SubtypeTFHeight.cut hD (g k hk) (hυ k (by
              simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
              (TypeDecl.fieldTypes_wellFormed hD hd hw k hk) focus
  | adtStructAdt he₀ he₁ hd hone hnα hnα' hnτ hc hυ =>
      have hmid := (h₀.erase.wellFormed_iff hD).mp hw
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | ifThenElseElim he g₀ g₁ =>
          subst he
          have hr := Value.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElseElim rfl
            (SubtypeTFHeight.cut hD g₀ hright hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ hright hr.2.2 focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hf g =>
          subst he
          exact .resLoanLeft rfl hpc hcf hf (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2) focus)
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormed.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Value.WellFormed.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα₀ hl hnσ g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SubtypeTF.adt_comp_of_smaller hD small (by omega)
                hd hw hnα₀ hl hnσ g).1 Variance.le_refl (Ctx.Le.refl Γ) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStructAdt rfl he₁ hd hone (by omega) hnα' (hnσ.trans hnτ) ?_ ?_
              · intro j hj
                exact ((g j hj).erase.compat hD
                  ((Value.WellFormed.adt_iff.mp hw).2 _ (List.getElem_mem hj))).trans
                  (hc j (by omega))
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormed_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormed hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
                exact (small _ (by omega) hfield).2 hwt
                  (SubtypeTF.adt_fields hD hd hw hnα₀ hl hnσ
                    (fun j hj => (g j hj).erase) 0 k hk)
      | cons _ he _ _ _ _ => cases he
      | consAdt he₀ he hd' hnα₀ hnσ hg hi htf hnυ g =>
          cases he
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          subst he₀; subst htf
          refine .consAdt rfl he₁ hd hnα' (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (by omega) rfl ?_ ?_
          · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
          · intro k hk
            exact SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt he₀ he hd' hone' hnα₀ hnα₁ hnσ hg g =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀
          exact .adtStructAdt rfl he₁ hd hone hnα₀ hnα' (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega)))
            (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by
              simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
              (TypeDecl.fieldTypes_wellFormed hD hd hw k hk) focus)
termination_by (if focus then n else m, if focus then m else n)
decreasing_by
  all_goals
    remove_invImage_assumptions
    simp_wf
    first
    | exact Prod.Lex.left _ _ hk
    | cases focus
      · simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
          first | apply Prod.Lex.left; omega | apply natLex_right_of_eq <;> omega
      · simp only [Bool.true_eq_false, ↓reduceIte] at *
        first | apply Prod.Lex.left; omega | apply natLex_right_of_eq <;> omega

/-- Cut elimination for the enriched trans-free judgement. -/
private theorem SubtypeTF.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ v₂ : Value} (hD : D.WellFormed) (hw₀ : v₀.WellFormed D Δ)
    (h₀ : SubtypeTF D Δ Γ Α v₀ v₁) (h₁ : SubtypeTF D Δ Γ Α v₁ v₂) :
    SubtypeTF D Δ Γ Α v₀ v₂ := by
  obtain ⟨n, h₀⟩ := h₀.hasHeight
  obtain ⟨m, h₁⟩ := h₁.hasHeight
  exact SubtypeTFHeight.cut hD h₀ h₁ hw₀ true

set_option maxHeartbeats 1000000 in
/-- Every well-formed subtyping normalises to an enriched trans-free one.

Structural recursion on the `Subtype` derivation through `Subtype.rec`. Every
rule but `Subtype-Trans` maps to its `SubtypeTF` twin, threading the source
well-formedness each premise needs; the `Subtype-Trans` case is discharged by
the cut-elimination theorem `SubtypeTF.trans`. `Forgettable` premises pass
through unchanged (motive_3 is trivial), exactly as in `SubtypeTF`. -/
theorem Subtype.toTransFree {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ)
    (h : Subtype D Δ Γ Α v₀ v₁) : SubtypeTF D Δ Γ Α v₀ v₁ := by
  refine Subtype.rec
    (motive_1 := fun Γ Α a b _ => a.WellFormed D Δ → SubtypeTF D Δ Γ Α a b)
    (motive_2 := fun Γ q a b _ =>
      a.WellFormed D Δ → b.WellFormed D Δ → SubtypeVTF D Δ Γ q a b)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot
    ?fSymbolic ?fIfThenElse h hwf
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih hw
      exact .symbolicSubtype he₀ he₁ (ih (by simp))
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw
      subst he₀
      rw [Value.WellFormed.ifThenElse_iff] at hw
      exact .ifThenElse rfl he₁ (ih₀ hw.2.1) (ih₁ hw.2.2)
  case ifThenElseElim =>
      intros; rename_i he hs₀ hs₁ ih₀ ih₁ hw
      subst he
      rw [Value.WellFormed.ifThenElse_iff] at hw
      exact .ifThenElseElim rfl (ih₀ hw.2.1) (ih₁ hw.2.2)
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp hc hf ihp ihc ihf hw
      subst he₀; subst he₁
      have hr := Value.WellFormed.resLoan_iff.mp hw
      exact .resLoan rfl rfl hα hβ
        (ihp ((hp.wellFormed_iff hD).mpr hr.2.2.1))
        (ihc hr.2.2.2.1) (ihf hr.2.2.2.2)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw
      subst he₀; subst he₁
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl hα hβ (ihp hr.2.1) (ihf ((hf.wellFormed_iff hD).mpr hr.2.2))
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf _ hw
      subst he₀; subst he₁
      have hr := Value.WellFormed.resLoan_iff.mp hw
      have hguard := Forgettable.of_subtype hD
        (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩)
        (Subtype.mutBorrow (α := none) rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)) hf
      exact .resLoanLeft rfl hr.1 hcf hguard (.refl rfl)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _
      subst he₁
      exact .resBorrowLeft he₀ hd (.refl rfl)
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf _
      subst he₀
      exact .resLoanRight he₁ hd hpc hcf (.refl rfl)
  case resBorrowDeadRight =>
      intros; rename_i he₀ he₁ _ _
      subst he₀
      exact .resBorrowRight he₁ (.refl rfl)
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case refl => intro _ _ _ _ he₀ _; exact .refl he₀
  case transRule =>
      intro _ _ _ _ _ hs₀ _ ih₀ ih₁ hwa
      exact SubtypeTF.trans hD hwa (ih₀ hwa) (ih₁ ((hs₀.wellFormed_iff hD).mp hwa))
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hp _ ihp ihc hwa
      subst he₀; subst he₁
      obtain ⟨_, hwfp, hwfc⟩ := Value.WellFormed.mutBorrow_iff.mp hwa
      exact .mutBorrow rfl rfl hle (ihp ((hp.wellFormed_iff hD).mpr hwfp)) (ihc hwfc)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _
      subst he₀; subst he₁
      exact .shrBorrow rfl rfl hle hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih hwa
      subst he₀; subst he₁
      exact .mutLoan rfl rfl hle (ih (Value.WellFormed.mutLoan_iff.mp hwa))
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih hwa
      subst he₀; subst he₁
      exact .shrLoan rfl rfl hle (ih (Value.WellFormed.shrLoan_iff.mp hwa))
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih hwa
      subst he₀; subst he₁
      exact .shrLoanSubsumed rfl rfl hmem hle
        (ih (Value.WellFormed.shrLoan_iff.mp hwa))
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih hwa
      subst he₀; subst he₁
      exact .box rfl rfl (ih (Value.WellFormed.box_iff.mp hwa))
  case tuple =>
      intro _ _ _ _ τs _ he₀ he₁ hlen _ ih hwa
      subst he₀; subst he₁
      exact .tuple rfl rfl hlen
        (fun i hi => ih i hi (Value.WellFormed.tuple_iff.mp hwa τs[i] (List.getElem_mem hi)))
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hforget hcompat _ _
      subst he₀; subst he₁
      exact .bot rfl rfl hforget hcompat
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he₁ hdead hforget hpc hc _ _
      subst he₁
      exact .mutBorrowDeadRight rfl hdead hforget hpc hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he₁ hdead hforget hc _ _
      subst he₁
      exact .shrBorrowDeadRight rfl hdead hforget hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih hwa
      subst he₀; subst he₁
      exact .mutLoanDeadLeft rfl rfl hdead (ih (Value.WellFormed.mutLoan_iff.mp hwa))
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih hwa
      subst he₀; subst he₁
      exact .shrLoanDeadLeft rfl rfl hdead (ih (Value.WellFormed.shrLoan_iff.mp hwa))
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hforget ih _ hwa
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (ih hwa) hforget
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih hwa
      subst he₀; subst he₁
      exact .mutLoanSame rfl rfl (ih hwa)
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih hwa
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (ih hwa)
  case adt =>
      intro _ _ _ _ _ _ αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ ihτ hwa
      subst he₀; subst he₁
      have hwb :=
        ((Subtype.adt (D := D) (Δ := Δ) (Α := ∅) rfl rfl hd hlenα hα hlenτ
          hτ).wellFormed_iff hD).mp hwa
      have hwτs := (Value.WellFormed.adt_iff.mp hwa).2
      have hwτs' := (Value.WellFormed.adt_iff.mp hwb).2
      exact .adt rfl rfl hd hlenα hα hlenτ
        (fun j hj => ihτ j hj (hwτs τs[j] (List.getElem_mem hj))
          (hwτs' τs'[j] (List.getElem_mem (by omega))))
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ ihυ hwa
      subst he₀; subst he₁
      exact .cons rfl rfl hlenτ hcompat hlenυ
        (fun k hk => ihυ k hk ((Value.WellFormed.cons_iff.mp hwa).2.2 _ (List.getElem_mem hk)))
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ihυ hwa
      subst he₀; subst he₁
      exact .consAdt rfl rfl hd hlenα hlenτ hcompat hn hτf hlenυ
        (fun k hk => ihυ k hk ((Value.WellFormed.cons_iff.mp hwa).2.2 _ (List.getElem_mem hk)))
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ihυ hwa
      subst he₀; subst he₁; subst hτf
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hcompat rfl hlenυ
        (fun k hk => ihυ k hk (TypeDecl.fieldTypes_wellFormed hD hd hwa k hk))
  case covariant =>
      intro _ _ _ _ ih
      exact fun hwa _ => .covariant (ih hwa)
  case contravariant =>
      intro _ _ _ _ ih
      exact fun _ hwb => .contravariant (ih hwb)
  case invariant =>
      intro _ _ _ _ _ ih ih'
      exact fun hwa hwb => .invariant (ih hwa) (ih' hwb)
  case fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot =>
      intros; trivial

end BorrowCheck.BC

end
