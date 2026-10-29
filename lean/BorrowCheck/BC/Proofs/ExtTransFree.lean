/-
  BorrowCheck.BC.Proofs.ExtTransFree — trans-free regular-mode extended subtyping in `ext(Γ)`.

  `ExtSubtypeTF D Δ Γ Α τ τ'` mirrors `SubtypeTF` (BC/Proofs/TransFree.lean) for the
  regular-mode extended subtyping `𝒟, Δ, ext(Γ), Α, regular ⊢^∃ τ ≤ τ'`. In `ext(Γ)` no lifetime
  is bound or consumed: sealing, restricting and killing give back contexts of the form
  `ext(Γ')`, every lifetime is non-forbidden, and ExtSubtype-Cons-Adt / -Adt-Struct bind no
  lifetime. The regular-mode rules are then those of `Subtype`, except that

    * the premise of ExtSubtype-SharedBorrow is read in the mode `shared-exists(β^?)`;
    * the forgettability premises are extended forgettability;
    * function pointer comparisons are extended (in `fnptr` mode, plain: `fnptr_toPlain`).

  These premises are kept as opaque `ExtSubtype` / `ExtForgettable` facts: the trans-free
  skeleton recurses only through the regular mode. Proof-only.

  * `ExtSubtypeTF.toExtSubtype` : `ExtSubtypeTF … → ExtSubtype (ext Γ) … .regular …` (soundness)
  * `SubtypeTF.toExtTF`         : `SubtypeTF … → ExtSubtypeTF …`
-/
module

public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.ExtFieldTypes

@[expose] public section

namespace BorrowCheck.BC

/-- One ExtSubtype-SharedBorrow step in `ext(Γ)`, on (borrow lifetime, content) pairs: the
    borrow is shortened from `p.1` to `q.1`, and the content compared in the mode
    `share(regular, q.1) = shared-exists(q.1)`. -/
def ExtShrStep (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p q : Option Lifetime × Value) : Prop :=
  LftGe Γ p.1 q.1 ∧ ExtSubtype D Δ (.ext Γ) ∅ (.sharedExists q.1) p.2 q.2

mutual

/-- Regular-mode extended subtyping in `ext(Γ)` without an unrestricted `ExtSubtype-Trans`
    constructor: the rules of `SubtypeTF`, the premises read in a shared mode (below a shared
    borrow), the forgettability premises, the reserved-loan activation guard and function
    pointer comparisons being plain extended subtyping / forgettability facts in `ext(Γ)`. -/
inductive ExtSubtypeTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → LftSet → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ τ : Value},
      v₀ = τ →
      ExtSubtypeTF D Δ Γ Α v₀ τ
  | literalValue : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) → v₁ = lit.toType →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  | symbolicElim : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  | symbolicSubtype : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      ExtSubtypeTF D Δ Γ Α (.lit τ_lit) (.lit τ'_lit) →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  | ifThenElse : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value}
      {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      ExtSubtypeTF D Δ Γ Α τ₀ τ'₀ → ExtSubtypeTF D Δ Γ Α τ₁ τ'₁ →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Focus symbolic elimination at the literal annotation of the source. -/
  | symbolicLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      ExtSubtypeTF D Δ Γ Α (.lit τ_lit) w →
      ExtSubtypeTF D Δ Γ Α v w
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      ExtSubtypeTF D Δ Γ ∅ τ'_p τ_p →
      ExtSubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      Value.WellFormed D Δ τ'_p →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- A chain of ExtSubtype-SharedBorrow steps. A single step does not suffice: the
      premise of each step is read in `shared-exists` of the target borrow's lifetime, so two
      consecutive steps `&α τ ≤ &β τ' ≤ &γ τ''` need not compose into one (the first may
      instantiate an existential lifetime of `τ` with `β` by ExtSubtype-Shared-Adt-Struct-View,
      which `shared-exists(γ)` cannot do for `γ` shorter than `β`). -/
  | shrBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      Relation.TransGen (ExtShrStep D Δ Γ) (α, τ) (β, τ') →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      ExtSubtypeTF D Δ Γ Α τ τ' →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      ExtSubtypeTF D Δ Γ (insert β Α) τ τ' →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  | resLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      ExtSubtypeTF D Δ Γ ∅ τ'_p τ_p →
      ExtSubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      ExtSubtypeTF D Δ Γ Α τ_f τ'_f →
      Value.WellFormed D Δ τ'_p →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  | resBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      ExtSubtypeTF D Δ Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      ExtSubtypeTF D Δ Γ ∅ τ'_f τ_f →
      Value.WellFormed D Δ τ'_f →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Focused activation after shortening the reservation to none. The current
      is first relaxed (core `Subtype`, at the reservation's filter) to an
      intermediate `e`, which carries the activation guard. -/
  | resLoanLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f e : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      ExtSubtype D Δ (.ext Γ) (LftSet.filterLe Γ α Α) .regular τ_c e → Compat D τ_c e →
      ExtForgettable D Δ (.ext Γ) none ∅ false (.mutBorrow none τ_p e) →
      ExtSubtypeTF D Δ Γ Α (.mutLoan β τ_f) v₁ →
      Value.WellFormed D Δ τ_p →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  | resBorrowLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      ExtSubtypeTF D Δ Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  | resLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      ExtSubtypeTF D Δ Γ Α v₀ (.mutLoan β τ_f) →
      Value.WellFormed D Δ τ_p → Value.WellFormed D Δ τ_c →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Reverse at none, followed by the permitted increase of reservation α. -/
  | resBorrowRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₁ = .resBorrow α τ_p β τ_f →
      ExtSubtypeTF D Δ Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      Value.WellFormed D Δ τ_f →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Subsumed -/
  | shrLoanSubsumed : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      β ∈ Α →
      LftLe Γ α β →
      ExtSubtypeTF D Δ Γ Α τ τ' →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      ExtSubtypeTF D Δ Γ Α τ τ' →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        ExtSubtypeTF D Δ Γ Α τs[i] τs'[i]) →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      ExtForgettable D Δ (.ext Γ) none Α false τ →
      Compat D τ_b τ →
      Value.WellFormed D Δ τ_b →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      ExtSubtypeTF D Δ Γ Α τ τ' →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      ExtSubtypeTF D Δ Γ Α τ τ' →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      ExtSubtypeTF D Δ (Γ.kill α) Α τ τ' →
      ExtForgettable D Δ (.ext Γ) none Α true τ →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Same -/
  | mutLoanSame : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      ExtSubtypeTF D Δ Γ Α τ τ' →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      ExtSubtypeTF D Δ Γ (insert α Α) τ τ' →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Adt -/
  | adt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        ExtSubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Cons -/
  | cons : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), ExtSubtypeTF D Δ Γ Α υs[k] υs'[k]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Cons-Adt -/
  | consAdt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      n < T_d.constructors.length →
      T_d.ctorExists n = [] →
      T_d.fieldTypes n αs' τs' [] = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), ExtSubtypeTF D Δ Γ Α υs[k] τf[k]) →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Adt-Struct -/
  | adtStruct : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs [] = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), ExtSubtypeTF D Δ Γ Α τf[k] υs[k]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Proof-only folded comparison via a structure's unfold/refold round trip.
      Metadata is compatible; instantiated fields carry the recursive comparison. -/
  | adtStructAdt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      αs.length = T_d.lifetimes.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs []).length),
        ExtSubtypeTF D Δ Γ Α (T_d.fieldTypes 0 αs τs [])[k]
          ((T_d.fieldTypes 0 αs' τs' [])[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      ExtSubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-FnPtr. Function pointer types are opaque to the trans-free normal
      form: the comparison is a core derivation (at `∅`; the rule ignores the
      index). -/
  | fnPtr : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value},
      v₀ = .fnPtr n C τs τ → v₁ = .fnPtr n' C' τs' τ' →
      ExtSubtype D Δ (.ext Γ) ∅ .regular v₀ v₁ →
      ExtSubtypeTF D Δ Γ Α v₀ v₁

/-- Trans-free mirror of `SubtypeV`. Like `SubtypeV` it carries no index; its
    three constructors call `ExtSubtypeTF` at `∅`. -/
inductive ExtSubtypeVTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Variance → Value → Value → Prop where
  /-- SubtypeV-Covariant -/
  | covariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      ExtSubtypeTF D Δ Γ ∅ τ τ' →
      ExtSubtypeVTF D Δ Γ .covariant τ τ'
  /-- SubtypeV-Contravariant -/
  | contravariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      ExtSubtypeTF D Δ Γ ∅ τ' τ →
      ExtSubtypeVTF D Δ Γ .contravariant τ τ'
  /-- SubtypeV-Invariant -/
  | invariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      ExtSubtypeTF D Δ Γ ∅ τ τ' →
      ExtSubtypeTF D Δ Γ ∅ τ' τ →
      ExtSubtypeVTF D Δ Γ .invariant τ τ'

end

/-! ### Chains of shared-borrow steps -/

/-- A chain of ExtSubtype-SharedBorrow steps is an extended subtyping derivation. -/
theorem ExtShrStep.chain_toExtSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {α β : Option Lifetime} {τ τ' : Value}
    (h : Relation.TransGen (ExtShrStep D Δ Γ) (α, τ) (β, τ')) :
    ExtSubtype D Δ (.ext Γ) Α .regular (.shrBorrow α τ) (.shrBorrow β τ') := by
  suffices H : ∀ p q, Relation.TransGen (ExtShrStep D Δ Γ) p q →
      ExtSubtype D Δ (.ext Γ) Α .regular (.shrBorrow p.1 p.2) (.shrBorrow q.1 q.2) from
    H _ _ h
  intro p q hpq
  induction hpq with
  | single hs =>
      exact .shrBorrow rfl rfl hs.1
        ⟨ExtLftCtx.notForbidden_ext _ _, ExtLftCtx.notForbidden_ext _ _⟩
        (by rw [ExtLftCtx.seal_ext]; exact hs.2)
  | tail _ hs ih =>
      exact ExtSubtype.trans_ext ih
        (.shrBorrow rfl rfl hs.1
          ⟨ExtLftCtx.notForbidden_ext _ _, ExtLftCtx.notForbidden_ext _ _⟩
          (by rw [ExtLftCtx.seal_ext]; exact hs.2))

/-- Context weakening for a chain of shared-borrow steps (well-formed source content). -/
theorem ExtShrStep.chain_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p q : Option Lifetime × Value} (hD : D.WellFormed) (hΓ : Ctx.Le Γ Γ')
    (h : Relation.TransGen (ExtShrStep D Δ Γ) p q) (hw : p.2.WellFormed D Δ) :
    Relation.TransGen (ExtShrStep D Δ Γ') p q := by
  have key : Relation.TransGen (ExtShrStep D Δ Γ') p q ∧ q.2.WellFormed D Δ := by
    induction h with
    | single hs =>
        exact ⟨.single ⟨hΓ.lftLe hs.1, ExtSubtype.mono_ext hD hΓ hw hs.2⟩, hs.2.wf_fwd hD hw⟩
    | tail _ hs ih =>
        exact ⟨.tail ih.1 ⟨hΓ.lftLe hs.1, ExtSubtype.mono_ext hD hΓ ih.2 hs.2⟩,
          hs.2.wf_fwd hD ih.2⟩
  exact key.1

/-! ### Soundness — a trans-free derivation is an extended derivation -/

private theorem nfE {Γ : LftCtx} (α : Option Lifetime) : (ExtLftCtx.ext Γ).NotForbidden α :=
  ExtLftCtx.notForbidden_ext Γ α

/-- `ExtSubtypeTF … → ExtSubtype (ext Γ) … .regular …`. -/
theorem ExtSubtypeTF.toExtSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (h : ExtSubtypeTF D Δ Γ Α v₀ v₁) :
    ExtSubtype D Δ (.ext Γ) Α .regular v₀ v₁ := by
  refine ExtSubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => ExtSubtype D Δ (.ext Γ) Α .regular v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => ExtSubtypeV D Δ (.ext Γ) .regular q τ τ')
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant h
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ _ ihp ihc ihf
      exact .resLoan he₀ he₁ hα hβ ⟨nfE _, nfE _, nfE _, nfE _⟩
        (by rw [ExtLftCtx.seal_ext]; exact ihp) ihc (by rw [ExtLftCtx.seal_ext]; exact ihf)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihf
      exact .resBorrow he₀ he₁ hα hβ ⟨nfE _, nfE _, nfE _, nfE _⟩
        (by rw [ExtLftCtx.seal_ext]; exact ihp) (by rw [ExtLftCtx.seal_ext]; exact ihf)
  case resLoanLeft =>
      intros; rename_i Γ Α v₀ v₁ τ_p τ_c τ_f e α β he _ hcf hs hce hguard _ _ ih
      subst he
      refine ExtSubtype.trans_ext
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) ⟨nfE _, nfE _, nfE _, nfE _⟩
          (ExtSubtype.refl_ext _) hs (ExtSubtype.refl_ext _))
        (ExtSubtype.trans_ext
          (.resLoanActivate rfl rfl (by decide) .empty (.refl rfl) ⟨nfE _, nfE _⟩
            (hce.symm.trans hcf) hguard (ExtSubtype.refl_ext _)) ih)
  case resBorrowLeft =>
      intros; rename_i he hd _ ih
      exact ExtSubtype.trans_ext (.resBorrowActivate he rfl (by decide) hd (nfE _)) ih
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ _ _ ih
      exact ExtSubtype.trans_ext ih
        (.resLoanDeadRight rfl he (by decide) hd (nfE _)
          (ExtLftCtx.noForbidden_ext _ _) (ExtLftCtx.noForbidden_ext _ _) hpc hcf)
  case resBorrowRight =>
      intros; rename_i he _ _ ih
      exact ExtSubtype.trans_ext ih
        (ExtSubtype.trans_ext (.resBorrowRight (α := none) rfl rfl ⟨nfE _, nfE _⟩)
          (.resBorrow rfl he (.deadLe .empty) (.refl rfl) ⟨nfE _, nfE _, nfE _, nfE _⟩
            (ExtSubtype.refl_ext _) (ExtSubtype.refl_ext _)))
  case refl => intro _ _ _ _ he; exact .refl he rfl (ExtLftCtx.noForbidden_ext _ _)
  case fnPtr =>
      intros; rename_i h
      exact ExtSubtype.retarget_alpha_ext h (fun β hβ => absurd hβ (Finset.notMem_empty β))
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim =>
      intros; exact .symbolicElim (by assumption) (by assumption) (by decide)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih
      exact .symbolicSubtype he₀ he₁ (by decide) ih
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁
      exact .ifThenElse he₀ he₁ ih₀ ih₁
  case symbolicLeft =>
      intros; rename_i he hs ih
      exact ExtSubtype.trans_ext (.symbolicElim he rfl (by decide)) ih
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ _ ihp ihc
      exact .mutBorrow he₀ he₁ hlft ⟨nfE _, nfE _⟩ (by rw [ExtLftCtx.seal_ext]; exact ihp) ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hch
      subst he₀ he₁
      exact ExtShrStep.chain_toExtSubtype hch
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      exact .mutLoan he₀ he₁ hlft ⟨nfE _, nfE _⟩ (by rw [ExtLftCtx.seal_ext]; exact ih)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      exact .shrLoan he₀ he₁ hlft ⟨nfE _, nfE _⟩ (by rw [ExtLftCtx.restrict_ext]; exact ih)
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih
      exact .shrLoanSubsumed he₀ he₁ (by decide) hmem hlft ⟨nfE _, nfE _⟩
        (by rw [ExtLftCtx.restrict_ext]; exact ih)
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih
      exact .box he₀ he₁ ih
  case tuple =>
      intro Γ _ _ _ τs _ he₀ he₁ hlen _ ih
      exact .tuple he₀ he₁ hlen (ExtLftCtx.split_replicate rfl τs.length) List.length_replicate
        (fun i hi => by rw [List.getElem_replicate]; exact ih i hi)
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc _
      exact .bot he₀ he₁ hf hc nofun
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      exact .mutLoanDeadLeft he₀ he₁ (by decide) hdead ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      exact .shrLoanDeadLeft he₀ he₁ (by decide) hdead (by rw [ExtLftCtx.restrict_ext]; exact ih)
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih
      exact .mutLoanRight he₀ he₁ (by decide) (nfE _)
        (by rw [ExtLftCtx.seal_ext, ExtLftCtx.kill_ext]; exact ih) hf
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      exact .mutLoanSame he₀ he₁ (nfE _) (by rw [ExtLftCtx.seal_ext]; exact ih)
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      exact .shrLoanRight he₀ he₁ (nfE _) (by rw [ExtLftCtx.restrict_ext]; exact ih)
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ hfn _ _ ihτ
      refine .adt he₀ he₁ hd hlenα hlenτ hα (fun i _ => ⟨nfE _, nfE _⟩)
        (fun j _ => ⟨ExtLftCtx.noForbidden_ext _ _, ExtLftCtx.noForbidden_ext _ _⟩)
        (fun j hj => ?_)
      rw [ExtLftCtx.seal_ext]
      unfold TypeDecl.extAdtMode
      split
      · exact (hfn j hj ‹_›).toExtV
      · exact ihτ j hj
  case cons =>
      intro Γ _ _ _ _ _ _ _ υs _ he₀ he₁ hlenτ hcompat hlenυ _ _ ihυ
      exact .cons he₀ he₁ hlenτ hcompat hlenυ (ExtLftCtx.split_replicate rfl υs.length)
        List.length_replicate (fun k hk => by rw [List.getElem_replicate]; exact ihυ k hk)
  case consAdt =>
      intro Γ _ _ _ _ T_d n αs' τs τs' υs τf he₀ he₁ hd hlenα hlenτ hc _ hn hex hf hlenυ _ ih
      refine .consAdt (γs := []) (Γs := List.replicate υs.length (.ext Γ)) he₀ he₁ hd hlenα
        hlenτ hc hn (by simp [hex]) (by simp) List.nodup_nil (fun i _ => nfE αs'[i])
        (fun j _ => ExtLftCtx.noForbidden_ext Γ τs'[j]) hf ?_ ?_ List.length_replicate
        (fun k hk _ => ?_)
      · rw [hlenυ, ← hf]
        simp [TypeDecl.fieldTypes]
      · rw [ExtLftCtx.ext_withExists_nil]
        exact ExtLftCtx.split_replicate rfl υs.length
      · rw [List.getElem_replicate]
        exact ih k hk
  case adtStruct =>
      intro Γ _ _ _ _ T_d αs τs τs' υs τf he₀ he₁ hd hlenα hctor hex hlenτ hc hf hlenυ _ _ _ ih
      refine .adtStruct (γs := []) (Γs := List.replicate υs.length (.ext Γ)) he₀ he₁ hd hlenα
        hctor hlenτ hc (by simp [hex]) (by simp) List.nodup_nil (fun i _ => nfE αs[i])
        (fun j _ => ExtLftCtx.noForbidden_ext Γ τs[j]) hf ?_ ?_ List.length_replicate
        (fun k _ hk' => ?_)
      · rw [← hlenυ, ← hf]
        simp [TypeDecl.fieldTypes]
      · rw [ExtLftCtx.ext_withExists_nil]
        exact ExtLftCtx.split_replicate rfl υs.length
      · rw [List.getElem_replicate]
        exact ih k hk'
  case adtStructAdt =>
      intro Γ Α v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat _ _
        _ ih
      let τf := T_d.fieldTypes 0 αs τs []
      have hu : ExtSubtype D Δ (.ext Γ) Α .regular v₀ (.cons T 0 τs τf) :=
        .adtStruct (γs := []) (Γs := List.replicate τf.length (.ext Γ)) he₀ rfl hd hlenα hone
          rfl (fun _ _ => .refl rfl) (by simp [hex]) (by simp) List.nodup_nil
          (fun i _ => nfE αs[i]) (fun j _ => ExtLftCtx.noForbidden_ext Γ τs[j]) rfl
          (by simp [τf, TypeDecl.fieldTypes])
          (by rw [ExtLftCtx.ext_withExists_nil]; exact ExtLftCtx.split_replicate rfl _)
          List.length_replicate
          (fun k _ _ => by rw [List.getElem_replicate]; exact ExtSubtype.refl_ext _)
      have hn : 0 < T_d.constructors.length := by omega
      exact ExtSubtype.trans_ext hu
        (.consAdt (γs := []) (Γs := List.replicate τf.length (.ext Γ)) rfl he₁ hd hlenα'
          hlenτ hcompat hn (by simp [hex]) (by simp) List.nodup_nil
          (fun i _ => nfE αs'[i]) (fun j _ => ExtLftCtx.noForbidden_ext Γ τs'[j]) rfl
          (by simp [τf, TypeDecl.fieldTypes])
          (by rw [ExtLftCtx.ext_withExists_nil]; exact ExtLftCtx.split_replicate rfl _)
          List.length_replicate
          (fun k hk _ => by rw [List.getElem_replicate]; exact ih k hk))
  case covariant => intro _ _ _ _ ih; exact .covariant ih
  case contravariant => intro _ _ _ _ ih; exact .contravariant ih
  case invariant => intro _ _ _ _ _ ih ih'; exact .invariant ih ih'

/-- The `ExtSubtypeVTF` companion of `ExtSubtypeTF.toExtSubtype`. -/
theorem ExtSubtypeVTF.toExtSubtypeV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {τ τ' : Value} (h : ExtSubtypeVTF D Δ Γ q τ τ') :
    ExtSubtypeV D Δ (.ext Γ) .regular q τ τ' := by
  cases h with
  | covariant h => exact .covariant h.toExtSubtype
  | contravariant h => exact .contravariant h.toExtSubtype
  | invariant h h' => exact .invariant h.toExtSubtype h'.toExtSubtype

/-! ### Retargeting the enclosing shared-loan index -/

/-- `ExtForgettable.change_alpha` along `AlphaRetarget` in `ext(Γ)`. -/
theorem ExtForgettable.retarget_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {μ : Option Lifetime} {Α Α' : LftSet} {inside : Bool} {τ : Value}
    (h : ExtForgettable D Δ (.ext Γ) μ Α inside τ) (hΑ : AlphaRetarget Γ Α Α') :
    ExtForgettable D Δ (.ext Γ) μ Α' inside τ :=
  h.change_alpha_of_notForbidden hΑ.forgettable (fun γ _ => ExtLftCtx.notForbidden_ext Γ γ)

theorem ExtSubtypeTF.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : ExtSubtypeTF D Δ Γ Α v₀ v₁) (hΑ : AlphaRetarget Γ Α Α') :
    ExtSubtypeTF D Δ Γ Α' v₀ v₁ := by
  refine ExtSubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ Α' : LftSet, AlphaRetarget Γ Α Α' → ExtSubtypeTF D Δ Γ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant h Α' hΑ
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ hwf _ ihc ihf Α'' hΑ''
      exact .resLoan he₀ he₁ hα hβ hp (ihc _ hΑ''.filterLe) (ihf Α'' hΑ'') hwf
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ hf hwf ihp _ Α'' hΑ''
      exact .resBorrow he₀ he₁ hα hβ (ihp _ hΑ''.filterLe) hf hwf
  case resLoanLeft =>
      intros; rename_i he hpc hcf hs hce hf _ hwf ih Α'' hΑ''
      exact .resLoanLeft he hpc hcf (ExtSubtype.retarget_alpha_ext hs hΑ''.filterLe) hce hf
        (ih Α'' hΑ'') hwf
  case resBorrowLeft =>
      intros; rename_i he hd _ ih Α'' hΑ''
      exact .resBorrowLeft he hd (ih Α'' hΑ'')
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ hwp hwc ih Α'' hΑ''
      exact .resLoanRight he hd hpc hcf (ih Α'' hΑ'') hwp hwc
  case resBorrowRight =>
      intros; rename_i he _ hwf ih Α'' hΑ''
      exact .resBorrowRight he (ih Α'' hΑ'') hwf
  case refl => intro _ _ _ _ he₀ _ _; exact .refl he₀
  case fnPtr =>
      intros; rename_i he₀ he₁ h _ _
      exact .fnPtr he₀ he₁ h
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih Α' hΑ
      exact .symbolicSubtype he₀ he₁ (ih Α' hΑ)
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ Α' hΑ
      exact .ifThenElse he₀ he₁ (ih₀ Α' hΑ) (ih₁ Α' hΑ)
  case symbolicLeft =>
      intros; rename_i he hs ih Α' hΑ
      exact .symbolicLeft he (ih Α' hΑ)
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hp _ hwf _ ihc _ hΑ''
      exact .mutBorrow he₀ he₁ hle hp (ihc _ hΑ''.filterLe) hwf
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hch _ _
      exact .shrBorrow he₀ he₁ hch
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
      intro _ _ _ _ _ _ he₀ he₁ hf hc hwf _ hΑ''
      exact .bot he₀ he₁ (hf.retarget_ext hΑ'') hc hwf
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
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ hτ hcall hwf hwS _ _ _
      exact .adt he₀ he₁ hd hlenα hα hlenτ hτ hcall hwf hwS
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ hwf ihυ Α'' hΑ''
      exact .cons he₀ he₁ hlenτ hcompat hlenυ (fun k hk => ihυ k hk Α'' hΑ'') hwf
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ _ ihυ Α'' hΑ''
      exact .consAdt he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ _ hws hws' ihυ Α'' hΑ''
      exact .adtStruct he₀ he₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'') hws hws'
  case adtStructAdt =>
      intros; rename_i he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf _ hws₀ ih Α'' hΑ''
      exact .adtStructAdt he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf
        (fun k hk => ih k hk Α'' hΑ'') hws₀
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- **Weakening in `Α`.** -/
theorem ExtSubtypeTF.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : ExtSubtypeTF D Δ Γ Α v₀ v₁) (hsub : Α ⊆ Α') :
    ExtSubtypeTF D Δ Γ Α' v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.of_subset hsub)

/-- A derivation with no enclosing shared loan is a derivation at any `Α`. -/
theorem ExtSubtypeTF.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (h : ExtSubtypeTF D Δ Γ ∅ v₀ v₁) :
    ExtSubtypeTF D Δ Γ Α v₀ v₁ :=
  h.mono_alpha (Finset.empty_subset Α)

/-- Moving the innermost element of the index up the lifetime order. -/
theorem ExtSubtypeTF.relax_insert {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β β' : Option Lifetime} {v₀ v₁ : Value}
    (h : ExtSubtypeTF D Δ Γ (insert β Α) v₀ v₁) (hle : LftLe Γ β β') :
    ExtSubtypeTF D Δ Γ (insert β' Α) v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.same.insert_le hle)

/-! ### Weakening -/

/-- Trans-free extended subtyping is preserved by context weakening (well-formed source). -/
theorem ExtSubtypeTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hD : D.WellFormed) (hΓΓ' : Ctx.Le Γ Γ') (hw : v₀.WellFormed D Δ)
    (h : ExtSubtypeTF D Δ Γ Α v₀ v₁) :
    ExtSubtypeTF D Δ Γ' Α v₀ v₁ := by
  refine ExtSubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → v₀.WellFormed D Δ →
      ExtSubtypeTF D Δ Γ' Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → τ.WellFormed D Δ →
      τ'.WellFormed D Δ → ExtSubtypeVTF D Δ Γ' q τ τ')
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant h Γ' hΓΓ' hw
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ hwf ihp ihc ihf _ hΓ hw
      subst he₀
      obtain ⟨-, -, -, hwc, hwf', -⟩ := Value.WellFormed.resLoan_iff.mp hw
      exact .resLoan rfl he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp _ hΓ hwf)
        ((ihc _ hΓ hwc).retarget_alpha
          (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ)))
        (ihf _ hΓ hwf') hwf
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ hwf ihp ihf _ hΓ hw
      subst he₀
      obtain ⟨-, hwp, -, -⟩ := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
        ((ihp _ hΓ hwp).retarget_alpha
          (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ)))
        (ihf _ hΓ hwf) hwf
  case resLoanLeft =>
      intros; rename_i he hpc hcf hs hce hf _ hwf ih _ hΓ hw
      subst he
      obtain ⟨-, -, -, hwc, hwf', -, hβ⟩ := Value.WellFormed.resLoan_iff.mp hw
      have hwe := hs.wf_fwd hD hwc
      exact .resLoanLeft rfl hpc hcf
        (ExtSubtype.retarget_alpha_ext (ExtSubtype.mono_ext hD hΓ hwc hs)
          (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ)))
        hce (ExtForgettable.mono (Γ := .ext _) (Γ' := .ext _) hD hΓ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
          (Value.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans hce, hwf, hwe, by simp⟩) hf)
        (ih _ hΓ (Value.WellFormed.mutLoan_iff.mpr ⟨hwf', hβ⟩)) hwf
  case resBorrowLeft =>
      intros; rename_i he hd _ ih _ hΓ hw
      subst he
      obtain ⟨hpf, hwp, hwf', -, hβ⟩ := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrowLeft rfl (hΓ.lftDead hd)
        (ih _ hΓ (Value.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hwf', hwp, hβ⟩))
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ hwp hwc ih _ hΓ hw
      exact .resLoanRight he (hΓ.lftDead hd) hpc hcf (ih _ hΓ hw) hwp hwc
  case resBorrowRight =>
      intros; rename_i he _ hwf ih _ hΓ hw
      exact .resBorrowRight he (ih _ hΓ hw) hwf
  case refl => intro _ _ _ _ he₀ _ _ _; exact .refl he₀
  case fnPtr =>
      intros; rename_i he₀ he₁ h Γ' hΓ hw
      exact .fnPtr he₀ he₁ (ExtSubtype.mono_ext hD hΓ hw h)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih Γ' hΓ hw
      exact .symbolicSubtype he₀ he₁ (ih Γ' hΓ (Value.WellFormed.lit_iff.mpr trivial))
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ Γ' hΓ hw
      subst he₀
      obtain ⟨-, hw₀, hw₁⟩ := Value.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl he₁ (ih₀ Γ' hΓ hw₀) (ih₁ Γ' hΓ hw₁)
  case symbolicLeft =>
      intros; rename_i he hs ih Γ' hΓ hw
      exact .symbolicLeft he (ih Γ' hΓ (Value.WellFormed.lit_iff.mpr trivial))
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ _ hwf ihp ihc _ hΓ hw
      subst he₀
      obtain ⟨-, -, hwc, -⟩ := Value.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl he₁ (hΓ.lftLe hle) (ihp _ hΓ hwf)
        ((ihc _ hΓ hwc).retarget_alpha
          (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ))) hwf
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hch _ hΓ hw
      subst he₀
      obtain ⟨hwτ, -⟩ := Value.WellFormed.shrBorrow_iff.mp hw
      exact .shrBorrow rfl he₁ (ExtShrStep.chain_mono hD hΓ hch hwτ)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ hw
      subst he₀
      exact .mutLoan rfl he₁ (hΓ.lftLe hle) (ih _ hΓ (Value.WellFormed.mutLoan_iff.mp hw).1)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ hw
      subst he₀
      exact .shrLoan rfl he₁ (hΓ.lftLe hle) (ih _ hΓ (Value.WellFormed.shrLoan_iff.mp hw).1)
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih _ hΓ hw
      subst he₀
      exact .shrLoanSubsumed rfl he₁ hmem (hΓ.lftLe hle)
        (ih _ hΓ (Value.WellFormed.shrLoan_iff.mp hw).1)
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ hw
      subst he₀
      exact .box rfl he₁ (ih _ hΓ (Value.WellFormed.box_iff.mp hw))
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih _ hΓ hw
      subst he₀
      exact .tuple rfl he₁ hlen (fun i hi =>
        ih i hi _ hΓ (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem hi)))
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc hwf _ hΓ hw
      subst he₀
      exact .bot rfl he₁
        (ExtForgettable.mono (Γ := .ext _) (Γ' := .ext _) hD hΓ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hw hf)
        hc hwf
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hw
      subst he₀
      exact .mutLoanDeadLeft rfl he₁ (hΓ.lftDead hdead)
        (ih _ hΓ (Value.WellFormed.mutLoan_iff.mp hw).1)
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hw
      subst he₀
      exact .shrLoanDeadLeft rfl he₁ (hΓ.lftDead hdead)
        (ih _ hΓ (Value.WellFormed.shrLoan_iff.mp hw).1)
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih _ hΓ hw
      subst he₀
      exact .mutLoanRight rfl he₁ (ih _ (hΓ.kill _) hw)
        (ExtForgettable.mono (Γ := .ext _) (Γ' := .ext _) hD hΓ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hw hf)
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ hw
      exact .mutLoanSame he₀ he₁ (ih _ hΓ (he₀ ▸ hw))
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ hw
      exact .shrLoanRight he₀ he₁ (ih _ hΓ (he₀ ▸ hw))
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ hcall hwf hwS ih _ hΓ _
      exact .adt he₀ he₁ hd hlenα (fun i hi => LftComp.mono hΓ (hα i hi))
        hlenτ (fun j hj => ih j hj _ hΓ (hwS j hj) (hwf j (by omega)))
        (fun j hj hc => (hcall j hj hc).ctxLe_fnptr hΓ) hwf hwS
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ hwf ihυ _ hΓ hw
      subst he₀
      obtain ⟨-, -, hwυ⟩ := Value.WellFormed.cons_iff.mp hw
      exact .cons rfl he₁ hlenτ hcompat hlenυ
        (fun k hk => ihυ k hk _ hΓ (hwυ _ (List.getElem_mem hk))) hwf
  case consAdt =>
      intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ _ ihυ _ hΓ hw
      subst he₀
      obtain ⟨-, -, hwυ⟩ := Value.WellFormed.cons_iff.mp hw
      exact .consAdt rfl he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ
        (fun k hk => ihυ k hk _ hΓ (hwυ _ (List.getElem_mem hk)))
  case adtStruct =>
      intros; rename_i he₀ he₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ _ hws hws' ihυ _ hΓ hw
      subst he₀ hτf
      exact .adtStruct rfl he₁ hd hlenα hone hex hlenτ hcompat rfl hlenυ
        (fun k hk => ihυ k hk _ hΓ (TypeDecl.fieldTypes_wellFormed hD hd hw k hk)) hws hws'
  case adtStructAdt =>
      intros; rename_i he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf _ hws₀ ih _ hΓ hw
      subst he₀
      exact .adtStructAdt rfl he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf
        (fun k hk => ih k hk _ hΓ (TypeDecl.fieldTypes_wellFormed hD hd hw k hk)) hws₀
  case covariant => intro _ _ _ _ ih _ hΓ hw _; exact .covariant (ih _ hΓ hw)
  case contravariant => intro _ _ _ _ ih _ hΓ _ hw'; exact .contravariant (ih _ hΓ hw')
  case invariant =>
      intro _ _ _ _ _ ih ih' _ hΓ hw hw'; exact .invariant (ih _ hΓ hw) (ih' _ hΓ hw')

/-! ### Embedding plain trans-free subtyping -/

/-- Plain trans-free subtyping is trans-free extended subtyping in `ext(Γ)`. -/
theorem SubtypeTF.toExtTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ Α v₀ v₁) : ExtSubtypeTF D Δ Γ Α v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => ExtSubtypeTF D Δ Γ Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => ExtSubtypeVTF D Δ Γ q τ τ')
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant h
  case refl => intro _ _ _ _ he; exact .refl he
  case literalValue => intro _ _ _ _ _ he₀ he₁; exact .literalValue he₀ he₁
  case symbolicElim => intro _ _ _ _ _ _ he₀ he₁; exact .symbolicElim he₀ he₁
  case symbolicSubtype =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih; exact .symbolicSubtype he₀ he₁ ih
  case ifThenElse =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁; exact .ifThenElse he₀ he₁ ih₀ ih₁
  case symbolicLeft => intro _ _ _ _ _ _ he _ ih; exact .symbolicLeft he ih
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ hwf ihp ihc
      exact .mutBorrow he₀ he₁ hlft ihp ihc hwf
  case shrBorrow =>
      intro _ _ _ _ _ β _ _ he₀ he₁ hlft hss
      exact .shrBorrow he₀ he₁
        (.single ⟨hlft, SharedSubtype.toExt (ExtSubtypeMode.isShared_sharedExists β) hss⟩)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih; exact .mutLoan he₀ he₁ hlft ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih; exact .shrLoan he₀ he₁ hlft ih
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ hwf ihp ihc ihf
      exact .resLoan he₀ he₁ hα hβ ihp ihc ihf hwf
  case resBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hα hβ _ _ hwf ihp ihf
      exact .resBorrow he₀ he₁ hα hβ ihp ihf hwf
  case resLoanLeft =>
      intros; rename_i he hpc hcf hs hce hguard _ hwf ih
      exact .resLoanLeft he hpc hcf hs.toExt hce hguard.toExt ih hwf
  case resBorrowLeft =>
      intro _ _ _ _ _ _ _ _ he hd _ ih; exact .resBorrowLeft he hd ih
  case resLoanRight =>
      intro _ _ _ _ _ _ _ _ _ he hd hpc hcf _ hwp hwc ih
      exact .resLoanRight he hd hpc hcf ih hwp hwc
  case resBorrowRight =>
      intro _ _ _ _ _ _ _ _ he _ hwf ih; exact .resBorrowRight he ih hwf
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih
      exact .shrLoanSubsumed he₀ he₁ hmem hlft ih
  case box => intro _ _ _ _ _ _ he₀ he₁ _ ih; exact .box he₀ he₁ ih
  case tuple => intro _ _ _ _ _ _ he₀ he₁ hlen _ ih; exact .tuple he₀ he₁ hlen ih
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc hwf; exact .bot he₀ he₁ hf.toExt hc hwf
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih; exact .mutLoanDeadLeft he₀ he₁ hdead ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih; exact .shrLoanDeadLeft he₀ he₁ hdead ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih; exact .mutLoanRight he₀ he₁ ih hf.toExt
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih; exact .mutLoanSame he₀ he₁ ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih; exact .shrLoanRight he₀ he₁ ih
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ hfn hwf' hwf ihτ
      exact .adt he₀ he₁ hd hlenα hα hlenτ ihτ hfn hwf' hwf
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hcompat hlenυ _ hwf ihυ
      exact .cons he₀ he₁ hlenτ hcompat hlenυ ihυ hwf
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hc hwf hn hex hf hlenυ _ ih
      exact .consAdt he₀ he₁ hd hlenα hlenτ hc hwf hn hex hf hlenυ ih
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hctor hex hlenτ hc hf hlenυ _ hwf hwf' ih
      exact .adtStruct he₀ he₁ hd hlenα hctor hex hlenτ hc hf hlenυ ih hwf hwf'
  case adtStructAdt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf' _ hwf ih
      exact .adtStructAdt he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf' ih hwf
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ h; exact .fnPtr he₀ he₁ h.toExt
  case covariant => intro _ _ _ _ ih; exact .covariant ih
  case contravariant => intro _ _ _ _ ih; exact .contravariant ih
  case invariant => intro _ _ _ _ _ ih ih'; exact .invariant ih ih'

/-! ### Completeness — trans elimination in `ext(Γ)` -/

/-- **Trans elimination for regular-mode extended subtyping in `ext(Γ)`**: every derivation
    between closed values with a well-formed source normalises to a trans-free one. -/
theorem ExtSubtype.toExtTransFreeRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ)
    (hl₀ : v₀.Closed) (hl₁ : v₁.Closed)
    (h : ExtSubtype D Δ (.ext Γ) Α .regular v₀ v₁) : ExtSubtypeTF D Δ Γ Α v₀ v₁ := by
  -- TODO(exadt-w3): trans elimination, adapting `Subtype.toTransFreeRec` (TransFree.lean).
  sorry

/-- **Guided erasure in `ext(Γ)`**: the extended counterpart of `Subtype.guidedErase`
    (SnapErase.lean). A content relaxation `τ ≤_F σ` factors through an erasure `e` of `τ`
    with `e ≤_∅ σ`, and `e` mentions no lifetime `τ` does not. -/
theorem ExtSubtype.guidedErase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {F : LftSet}
    {τ σ : Value} (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (h : ExtSubtype D Δ (.ext Γ) F .regular τ σ) :
    ∃ e, ExtSubtype D Δ (.ext Γ) F .regular τ e ∧ ExtSubtype D Δ (.ext Γ) ∅ .regular e σ ∧
      (∀ Γ' : LftCtx, τ.AllValidLifetimes Γ' → e.AllValidLifetimes Γ') ∧
      e.lifetimes ⊆ τ.lifetimes := by
  -- TODO(exadt-w3): port `SnapErasure` and `Subtype.erasure_pullback` (SnapErase.lean) to
  -- regular-mode extended subtyping in `ext(Γ)`.
  sorry

/-- **Field types are monotone in the arguments of an ADT, for regular-mode extended
    subtyping in `ext(Γ)`**: the extended counterpart of `TypeDecl.fieldTypes_subtype_exists`
    (the existential lifetimes are instantiated with the same `γ⃗` on both sides). -/
theorem TypeDecl.fieldTypes_extSubtype_regular {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} (γs : List (Option Lifetime))
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlen : T_d.typeVars.length = τs.length) (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .regular) (T_d.tyVarVariance j)
        τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs γs).length),
      ExtSubtype D Δ (.ext Γ) Α .regular (T_d.fieldTypes n αs τs γs)[k]
        ((T_d.fieldTypes n αs' τs' γs)[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  -- TODO(exadt-w3): regular-mode counterpart of `TypeDecl.fieldTypes_extSubtype`
  -- (ExtFieldTypes.lean); needs regular-mode arguments to be read in the shared modes
  -- below shared borrows of the declared field types.
  sorry

end BorrowCheck.BC

end
