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
  recursed into here, and moving it backwards along subtyping is the rule
  Forgettable-Subtype — so plain `Forgettable` is used as-is, at the ambient index.
-/
module

public import BorrowCheck.BC.Proofs.SubtypeTransport
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.Tactics.LCv
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

mutual

/-- Subtyping without an unrestricted `Subtype-Trans` constructor, enriched
    with a folded structure comparison and focused reserved conversions.
    Recursive continuations retain their explicit height certificates. -/
inductive SubtypeTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → LftSet → Ty → Ty → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ τ : Ty},
      v₀ = τ →
      SubtypeTF D Δ Γ Α v₀ τ
  | literalValue : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {lit : Literal.Val},
      v₀ = .lit (.val lit) → v₁ = lit.toType →
      SubtypeTF D Δ Γ Α v₀ v₁
  | symbolicElim : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {s : SymbolicId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit →
      SubtypeTF D Δ Γ Α v₀ v₁
  | symbolicSubtype : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {s : SymbolicId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      SubtypeTF D Δ Γ Α (.lit τ_lit) (.lit τ'_lit) →
      SubtypeTF D Δ Γ Α v₀ v₁
  | ifThenElse : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Ty}
      {s : SymbolicId},
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      SubtypeTF D Δ Γ Α τ₀ τ'₀ → SubtypeTF D Δ Γ Α τ₁ τ'₁ →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Focus symbolic elimination at the literal annotation of the source. -/
  | symbolicLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v w : Ty}
      {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      SubtypeTF D Δ Γ Α (.lit τ_lit) w →
      SubtypeTF D Δ Γ Α v w
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Ty},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      Ty.WellFormed D Δ τ'_p →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ τ' : Ty},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype D Δ Γ τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ τ' : Ty},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ τ' : Ty},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      SubtypeTF D Δ Γ (insert β Α) τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  | resLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeTF D Δ Γ Α τ_f τ'_f →
      Ty.WellFormed D Δ τ'_p →
      SubtypeTF D Δ Γ Α v₀ v₁
  | resBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Ty},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeTF D Δ Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      SubtypeTF D Δ Γ ∅ τ'_f τ_f →
      Ty.WellFormed D Δ τ'_f →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Focused activation after shortening the reservation to none. The current
      is first relaxed (core `Subtype`, at the reservation's filter) to an
      intermediate `e`, which carries the activation guard. -/
  | resLoanLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ_p τ_c τ_f e : Ty},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ_c e → Compat D τ_c e →
      Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) →
      SubtypeTF D Δ Γ Α (.mutLoan β τ_f) v₁ →
      Ty.WellFormed D Δ τ_p →
      SubtypeTF D Δ Γ Α v₀ v₁
  | resBorrowLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ_p τ_f : Ty},
      v₀ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      SubtypeTF D Δ Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      SubtypeTF D Δ Γ Α v₀ v₁
  | resLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeTF D Δ Γ Α v₀ (.mutLoan β τ_f) →
      Ty.WellFormed D Δ τ_p → Ty.WellFormed D Δ τ_c →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Reverse at none, followed by the permitted increase of reservation α. -/
  | resBorrowRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ_p τ_f : Ty},
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeTF D Δ Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      Ty.WellFormed D Δ τ_f →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Subsumed -/
  | shrLoanSubsumed : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ τ' : Ty},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      β ∈ Α →
      LftLe Γ α β →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ' : Ty},
      v₀ = .box τ →
      v₁ = .box τ' →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {τs τs' : List Ty},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SubtypeTF D Δ Γ Α τs[i] τs'[i]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ_b : Ty},
      v₀ = τ →
      v₁ = .bot τ_b →
      Forgettable D Δ Γ Α false τ →
      Compat D τ_b τ →
      Ty.WellFormed D Δ τ_b →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α : Option Lifetime} {τ_p τ_c : Ty},
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Forgettable D Δ Γ Α false v₀ →
      Compat D τ_p τ_c →
      Compat D v₀ (.mutBorrow α τ_p τ_c) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α : Option Lifetime} {τ : Ty},
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Forgettable D Δ Γ Α false v₀ →
      Compat D v₀ (.shrBorrow α τ) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α : Option Lifetime} {τ τ' : Ty},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α : Option Lifetime} {τ τ' : Ty},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-RightForget -/
  | mutLoanRightForget : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α : Option Lifetime} {τ τ' : Ty},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeTF D Δ (Γ.killOpt α) Α τ τ' →
      Forgettable D Δ Γ Α true τ →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α : Option Lifetime} {τ τ' : Ty},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {α : Option Lifetime} {τ τ' : Ty},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SubtypeTF D Δ Γ (insert α Α) τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Adt -/
  | adt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), T_d.varIsCall j = true →
        SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Cons -/
  | cons : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List Ty},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeTF D Δ Γ Α υs[k] υs'[k]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Cons-Adt -/
  | consAdt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Ty},
      τs'.length = T_d.typeVars.length →
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      n < T_d.constructors.length →
      T_d.ctorExists n = [] →
      T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeTF D Δ Γ Α υs[k] τf[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Adt-Struct -/
  | adtStruct : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Ty},
      τs'.length = T_d.typeVars.length →
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SubtypeTF D Δ Γ Α τf[k] υs[k]) →
      (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Proof-only folded comparison via a structure's unfold/refold round trip.
      Metadata is compatible; instantiated fields carry the recursive comparison. -/
  | adtStructAdt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
      τs'.length = T_d.typeVars.length →
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      αs.length = T_d.lifetimes.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SubtypeTF D Δ Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk))) →
      (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-FnPtr. Function pointer types are opaque to the trans-free normal
      form: the comparison is a core derivation (at `∅`; the rule ignores the
      index). -/
  | fnPtr : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
      {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty},
      v₀ = .fnPtr n C τs τ → v₁ = .fnPtr n' C' τs' τ' →
      Subtype D Δ Γ ∅ v₀ v₁ →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Proof-only: a comparison of two sets of variants. The core derivation of the
      conclusion gives soundness; the fields of the variants present on both sides are
      compared trans-freely. -/
  | variants : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {τs τs' : List Ty}
      {V V' : List (Option (List Ty))},
      v₀ = .variants T τs V → v₁ = .variants T τs' V' →
      Subtype D Δ Γ Α v₀ v₁ →
      (∀ n, Variants.lookup V n ≠ none → Variants.lookup V' n ≠ none) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        υs.length = υs'.length) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), SubtypeTF D Δ Γ Α υs[k] υs'[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Proof-only: a constructor application below a set of variants containing its
      constructor (Subtype-Cons-Variants, generalised to the composition with Subtype-Cons
      and Subtype-Variants). -/
  | consVariants : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {n : Nat}
      {τs τs' υs υs' : List Ty} {V' : List (Option (List Ty))},
      v₀ = .cons T n τs υs → v₁ = .variants T τs' V' →
      Subtype D Δ Γ Α v₀ v₁ →
      Variants.lookup V' n = some υs' →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeTF D Δ Γ Α υs[k] υs'[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Proof-only: a set of variants below a folded ADT (Subtype-Variants-Adt). -/
  | variantsAdt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
      {αs' : List (Option Lifetime)} {τs τs' : List Ty} {V : List (Option (List Ty))},
      v₀ = .variants T τs V → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      Subtype D Δ Γ Α v₀ v₁ → D.HasTypeDecl T T_d →
      (∀ n υs, Variants.lookup V n = some υs → T_d.ctorExists n = []) →
      (∀ n υs, Variants.lookup V n = some υs →
        υs.length = (T_d.fieldTypes n αs' τs').length) →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes n αs' τs').length),
          SubtypeTF D Δ Γ Α υs[k] (T_d.fieldTypes n αs' τs')[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Proof-only: a folded structure below a set of variants (the composition of
      Subtype-Adt-Struct with Subtype-Cons-Variants). -/
  | adtVariants : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs' : List Ty} {V' : List (Option (List Ty))},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .variants T τs' V' →
      Subtype D Δ Γ Α v₀ v₁ → D.HasTypeDecl T T_d → T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      Variants.lookup V' 0 = some υs' →
      (hlen : (T_d.fieldTypes 0 αs τs).length = υs'.length) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SubtypeTF D Δ Γ Α (T_d.fieldTypes 0 αs τs)[k] (υs'[k]'(hlen ▸ hk))) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Proof-only: a set of variants below the constructor application of a structure (the
      composition of Subtype-Variants-Adt with Subtype-Adt-Struct). -/
  | variantsStruct : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {τs τs'
      υs' : List Ty} {V : List (Option (List Ty))}, v₀ = .variants T τs V → v₁ = .cons T 0 τs' υs' →
        Subtype D Δ Γ Α v₀ v₁ → D.HasTypeDecl T T_d → T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] → (∀ ws,
      Variants.lookup V 0 = some ws → ws.length = υs'.length) → (∀ ws,
      Variants.lookup V 0 = some ws →
        ∀ k (hk : k < ws.length) (hk' : k < υs'.length), SubtypeTF D Δ Γ Α ws[k] υs'[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Proof-only: a set of variants with at most the variant `n` below the constructor
      application `n` (Subtype-Variants-Cons, generalised to the compositions with
      Subtype-Variants on its left, which may empty the set). -/
  | variantsCons : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} {T : String} {n : Nat}
      {τs τs' υs' : List Ty} {V : List (Option (List Ty))},
      v₀ = .variants T τs V → v₁ = .cons T n τs' υs' →
      Subtype D Δ Γ Α v₀ v₁ →
      (∀ i, i ≠ n → Variants.lookup V i = none) →
      (∀ ws, Variants.lookup V n = some ws → ws.length = υs'.length) →
      (∀ ws, Variants.lookup V n = some ws →
        ∀ k (hk : k < ws.length) (hk' : k < υs'.length), SubtypeTF D Δ Γ Α ws[k] υs'[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁

/-- Trans-free mirror of `SubtypeV`. Like `SubtypeV` it carries no index; its
    three constructors call `SubtypeTF` at `∅`. -/
inductive SubtypeVTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Variance → Ty → Ty → Prop where
  /-- SubtypeV-Covariant -/
  | covariant : ∀ {Γ : LftCtx} {τ τ' : Ty},
      SubtypeTF D Δ Γ ∅ τ τ' →
      SubtypeVTF D Δ Γ .covariant τ τ'
  /-- SubtypeV-Contravariant -/
  | contravariant : ∀ {Γ : LftCtx} {τ τ' : Ty},
      SubtypeTF D Δ Γ ∅ τ' τ →
      SubtypeVTF D Δ Γ .contravariant τ τ'
  /-- SubtypeV-Invariant -/
  | invariant : ∀ {Γ : LftCtx} {τ τ' : Ty},
      SubtypeTF D Δ Γ ∅ τ τ' →
      SubtypeTF D Δ Γ ∅ τ' τ →
      SubtypeVTF D Δ Γ .invariant τ τ'

end

/- Finite certificates count only auxiliary rule nodes. Core shared-subtyping
   and forgettability premises remain opaque leaves. Every recursive premise
   has the predecessor budget, including variance-companion premises. -/
mutual

private inductive SubtypeTFHeight (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → LftSet → Ty → Ty → Prop where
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
  | symbolicLeft {n Γ Α v w s τ_lit} :
      v = .symbolic s τ_lit →
      SubtypeTFHeight D Δ n Γ Α (.lit τ_lit) w →
      SubtypeTFHeight D Δ (n + 1) Γ Α v w
  | mutBorrow {n Γ Α v₀ v₁ τ_p τ'_p τ_c τ'_c} {α β : Option Lifetime} :
      v₀ = .mutBorrow α τ_p τ_c → v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeTFHeight D Δ n Γ ∅ τ'_p τ_p →
      SubtypeTFHeight D Δ n Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      Ty.WellFormed D Δ τ'_p →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrBorrow {n Γ Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .shrBorrow α τ → v₁ = .shrBorrow β τ' →
      LftGe Γ α β → SharedSubtype D Δ Γ τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoan {n Γ Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .mutLoan α τ → v₁ = .mutLoan β τ' →
      LftLe Γ α β → SubtypeTFHeight D Δ n Γ Α τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoan {n Γ Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .shrLoan α τ → v₁ = .shrLoan β τ' →
      LftLe Γ α β → SubtypeTFHeight D Δ n Γ (insert β Α) τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resLoan {n Γ Α v₀ v₁ τ_p τ'_p τ_c τ'_c τ_f τ'_f} {α α' β β' : Option Lifetime} :
      v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeTFHeight D Δ n Γ ∅ τ'_p τ_p →
      SubtypeTFHeight D Δ n Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeTFHeight D Δ n Γ Α τ_f τ'_f →
      Ty.WellFormed D Δ τ'_p →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resBorrow {n Γ Α v₀ v₁ τ_p τ'_p τ_f τ'_f} {α α' β β' : Option Lifetime} :
      v₀ = .resBorrow α τ_p β τ_f → v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeTFHeight D Δ n Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      SubtypeTFHeight D Δ n Γ ∅ τ'_f τ_f →
      Ty.WellFormed D Δ τ'_f →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resLoanLeft {n Γ Α v₀ v₁ τ_p τ_c τ_f e} {α β : Option Lifetime} :
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ_c e → Compat D τ_c e →
      Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) →
      SubtypeTFHeight D Δ n Γ Α (.mutLoan β τ_f) v₁ →
      Ty.WellFormed D Δ τ_p →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resBorrowLeft {n Γ Α v₀ v₁ τ_p τ_f} {α β : Option Lifetime} :
      v₀ = .resBorrow α τ_p β τ_f → LftDead Γ α →
      SubtypeTFHeight D Δ n Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resLoanRight {n Γ Α v₀ v₁ τ_p τ_c τ_f} {α β : Option Lifetime} :
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeTFHeight D Δ n Γ Α v₀ (.mutLoan β τ_f) →
      Ty.WellFormed D Δ τ_p → Ty.WellFormed D Δ τ_c →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resBorrowRight {n Γ Α v₀ v₁ τ_p τ_f} {α β : Option Lifetime} :
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeTFHeight D Δ n Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      Ty.WellFormed D Δ τ_f →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanSubsumed {n Γ Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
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
      Ty.WellFormed D Δ τ_b →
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
  | mutLoanDeadLeft {n Γ Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = .mutLoan α τ → v₁ = τ' → LftDead Γ α →
      SubtypeTFHeight D Δ n Γ Α τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanDeadLeft {n Γ Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = .shrLoan α τ → v₁ = τ' → LftDead Γ α →
      SubtypeTFHeight D Δ n Γ Α τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanRightForget {n Γ Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = τ → v₁ = .mutLoan α τ' →
      SubtypeTFHeight D Δ n (Γ.killOpt α) Α τ τ' → Forgettable D Δ Γ Α true τ →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanRight {n Γ Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = τ → v₁ = .mutLoan α τ' → SubtypeTFHeight D Δ n Γ Α τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanRight {n Γ Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = τ → v₁ = .shrLoan α τ' →
      SubtypeTFHeight D Δ n Γ (insert α Α) τ τ' →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | adt {n Γ Α v₀ v₁ T T_d τs τs'} {αs αs' : List (Option Lifetime)} :
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVTFHeight D Δ n Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), T_d.varIsCall j = true →
        SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | cons {n Γ Α v₀ v₁ T i τs τs' υs υs'} :
      v₀ = .cons T i τs υs → v₁ = .cons T i τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeTFHeight D Δ n Γ Α υs[k] υs'[k]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | consAdt {n Γ Α v₀ v₁ T T_d i τs τs' υs τf} {αs' : List (Option Lifetime)} :
      τs'.length = T_d.typeVars.length →
      v₀ = .cons T i τs υs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      i < T_d.constructors.length → T_d.ctorExists i = [] → T_d.fieldTypes i αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeTFHeight D Δ n Γ Α υs[k] τf[k]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | adtStruct {n Γ Α v₀ v₁ T T_d τs τs' υs τf} {αs : List (Option Lifetime)} :
      τs'.length = T_d.typeVars.length →
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .cons T 0 τs' υs → D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length → T_d.constructors.length = 1 → T_d.ctorExists 0 = [] →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf → (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SubtypeTFHeight D Δ n Γ Α τf[k] υs[k]) →
      (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | adtStructAdt {n Γ Α v₀ v₁ T T_d τs τs'} {αs αs' : List (Option Lifetime)} :
      τs'.length = T_d.typeVars.length →
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 → T_d.ctorExists 0 = [] →
      αs.length = T_d.lifetimes.length → αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SubtypeTFHeight D Δ n Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk))) →
      (∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | fnPtr {n Γ Α v₀ v₁ m m' C C' τs τs' τ τ'} :
      v₀ = .fnPtr m C τs τ → v₁ = .fnPtr m' C' τs' τ' →
      Subtype D Δ Γ ∅ v₀ v₁ →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | variants {n Γ Α v₀ v₁ T τs τs' V V'} :
      v₀ = .variants T τs V → v₁ = .variants T τs' V' →
      Subtype D Δ Γ Α v₀ v₁ →
      (∀ i, Variants.lookup V i ≠ none → Variants.lookup V' i ≠ none) →
      (∀ i υs υs', Variants.lookup V i = some υs ∧ Variants.lookup V' i = some υs' →
        υs.length = υs'.length) →
      (∀ i υs υs', Variants.lookup V i = some υs ∧ Variants.lookup V' i = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
          SubtypeTFHeight D Δ n Γ Α υs[k] υs'[k]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | consVariants {n Γ Α v₀ v₁ T i τs τs' υs υs' V'} :
      v₀ = .cons T i τs υs → v₁ = .variants T τs' V' →
      Subtype D Δ Γ Α v₀ v₁ →
      Variants.lookup V' i = some υs' →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeTFHeight D Δ n Γ Α υs[k] υs'[k]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | variantsAdt {n Γ Α v₀ v₁ T T_d τs τs' V} {αs' : List (Option Lifetime)} :
      v₀ = .variants T τs V → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      Subtype D Δ Γ Α v₀ v₁ → D.HasTypeDecl T T_d →
      (∀ i υs, Variants.lookup V i = some υs → T_d.ctorExists i = []) →
      (∀ i υs, Variants.lookup V i = some υs →
        υs.length = (T_d.fieldTypes i αs' τs').length) →
      (∀ i υs, Variants.lookup V i = some υs →
        ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes i αs' τs').length),
          SubtypeTFHeight D Δ n Γ Α υs[k] (T_d.fieldTypes i αs' τs')[k]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | adtVariants {n Γ Α v₀ v₁ T T_d τs τs' υs' V'} {αs : List (Option Lifetime)} :
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .variants T τs' V' →
      Subtype D Δ Γ Α v₀ v₁ → D.HasTypeDecl T T_d → T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      Variants.lookup V' 0 = some υs' →
      (hlen : (T_d.fieldTypes 0 αs τs).length = υs'.length) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SubtypeTFHeight D Δ n Γ Α (T_d.fieldTypes 0 αs τs)[k] (υs'[k]'(hlen ▸ hk))) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | variantsStruct {n Γ Α v₀ v₁ T T_d τs τs' υs' V} :
      v₀ = .variants T τs V → v₁ = .cons T 0 τs' υs' →
      Subtype D Δ Γ Α v₀ v₁ → D.HasTypeDecl T T_d → T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      (∀ ws, Variants.lookup V 0 = some ws → ws.length = υs'.length) →
      (∀ ws, Variants.lookup V 0 = some ws →
        ∀ k (hk : k < ws.length) (hk' : k < υs'.length),
          SubtypeTFHeight D Δ n Γ Α ws[k] υs'[k]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | variantsCons {n Γ Α v₀ v₁ T i τs τs' υs' V} :
      v₀ = .variants T τs V → v₁ = .cons T i τs' υs' →
      Subtype D Δ Γ Α v₀ v₁ →
      (∀ j, j ≠ i → Variants.lookup V j = none) →
      (∀ ws, Variants.lookup V i = some ws → ws.length = υs'.length) →
      (∀ ws, Variants.lookup V i = some ws →
        ∀ k (hk : k < ws.length) (hk' : k < υs'.length),
          SubtypeTFHeight D Δ n Γ Α ws[k] υs'[k]) →
      SubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁

private inductive SubtypeVTFHeight (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → Variance → Ty → Ty → Prop where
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
    (Ty.symbolic ⟨0⟩ (.val (.bool true))).WellFormed D Δ ∧
    SubtypeTF D Δ Γ Α (.symbolic ⟨0⟩ (.val (.bool true))) (.symbolic ⟨0⟩ .bool) ∧
    SubtypeTF D Δ Γ Α (.symbolic ⟨0⟩ .bool) (.lit .bool) ∧
    SubtypeTF D Δ Γ Α (.symbolic ⟨0⟩ (.val (.bool true))) (.lit .bool) := by
  exact ⟨by simp, .symbolicSubtype rfl rfl (.literalValue rfl rfl),
    .symbolicElim rfl rfl, .symbolicLeft rfl (.literalValue rfl rfl)⟩

/-- `SubtypeTF … → Subtype …`. The structural folded comparison maps to
    an unfold/refold round trip; the other rules map to their core twins. -/
theorem SubtypeTF.toSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} (h : SubtypeTF D Δ Γ Α v₀ v₁) : Subtype D Δ Γ Α v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => Subtype D Δ Γ Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => SubtypeV D Δ Γ q τ τ')
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants
    ?variantsStruct ?variantsCons ?covariant ?contravariant ?invariant h
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ _ ihp ihc ihf
      exact .resLoan he₀ he₁ hα hβ ihp ihc ihf
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihf
      exact .resBorrow he₀ he₁ hα hβ ihp ihf
  case resLoanLeft =>
      intros; rename_i he _ hcf hs hce hguard _ _ ih
      subst he
      exact SubtypeM.trans
        (.resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) hs (.refl))
        (SubtypeM.trans (.resLoanActivate rfl rfl (by decide) (.emptyDead rfl) (hce.symm.trans hcf) hguard)
          ih)
  case resBorrowLeft =>
      intros; rename_i he hd _ ih
      exact SubtypeM.trans (.resBorrowActivate he rfl (by decide) hd) ih
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ _ _ ih
      exact SubtypeM.trans ih (.resLoanDeadRight rfl he (by decide) hd hpc hcf)
  case resBorrowRight =>
      intros; rename_i he _ _ ih
      exact SubtypeM.trans ih
        (SubtypeM.trans (.resBorrowRight (α := none) rfl rfl)
          (.resBorrow rfl he (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl)))
  case refl => intro _ _ _ _ he; exact .reflOld he
  case fnPtr =>
      intros; rename_i h
      exact h.of_empty_alpha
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
      exact SubtypeM.trans (.symbolicElim he rfl (by decide)) ih
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ _ ihp ihc
      exact .mutBorrow he₀ he₁ hlft ihp ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft hss
      exact .shrBorrow he₀ he₁ hlft hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      exact .mutLoan he₀ he₁ hlft ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      exact .shrLoanOld he₀ he₁ hlft ih
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih
      exact .shrLoanSubsumedOld he₀ he₁ (by decide) hmem hlft ih
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih
      exact .box he₀ he₁ ih
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih
      exact .tuple he₀ he₁ hlen ih
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc _
      exact .botOld he₀ he₁ hf hc nofun
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he hdead hf hpc hc
      exact .mutBorrowDeadRightOld rfl he (by decide) hdead hf hpc hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he hdead hf hc
      exact .shrBorrowDeadRightOld rfl he (by decide) hdead hf hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      exact .mutLoanDeadLeftOld he₀ he₁ (by decide) hdead ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      exact .shrLoanDeadLeftOld he₀ he₁ (by decide) hdead ih
  case mutLoanRightForget =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih
      exact .mutLoanRightForgetOld he₀ he₁ (by decide) ih hf
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      exact .mutLoanRightOld he₀ he₁ ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      exact .shrLoanRightOld he₀ he₁ ih
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ hfn _ _ ihτ
      refine .adtOld he₀ he₁ hd hlenα hα hlenτ (fun j hj => ?_)
      unfold TypeDecl.adtMode
      split
      · exact hfn j hj ‹_›
      · exact ihτ j hj
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ _ ihυ
      exact .cons he₀ he₁ hlenτ hcompat hlenυ ihυ
  case consAdt =>
      intros; rename_i harity he₀ he₁ hd hlenα hlenτ hcompat _ hn hex hτf hlenυ _ ihυ
      exact .consAdtOld he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ ihυ harity hex
  case adtStruct =>
      intros; rename_i harity he₀ he₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ _ _ _ ihυ
      exact .adtStructOld he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ ihυ harity hex
  case adtStructAdt =>
      intro Γ Α v₀ v₁ T T_d αs αs' τs τs' harity he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat
        _ _ _ ih
      have hu : Subtype D Δ Γ Α v₀ (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) :=
        .adtStructOld he₀ rfl hd hlenα hone rfl (fun _ _ => .refl) rfl rfl
          (fun _ _ => .reflOld rfl) (hlenτ.trans harity) hex
      have hn : 0 < T_d.constructors.length := by omega
      have hlenf : (T_d.fieldTypes 0 αs τs).length =
          (T_d.fieldTypes 0 αs' τs').length := by
        simp only [TypeDecl.fieldTypes_eq_substDecl, List.length_map]
      exact SubtypeM.trans hu (.consAdtOld rfl he₁ hd hlenα' hlenτ hcompat hn rfl hlenf ih harity hex)
  case covariant => intro _ _ _ _ ih; exact .covariant ih
  case contravariant => intro _ _ _ _ ih; exact .contravariant ih
  case invariant => intro _ _ _ _ _ ih ih'; exact .invariant ih ih'
  case variants | consVariants | variantsAdt | adtVariants | variantsStruct | variantsCons =>
      intros
      assumption

/-- Trans-free subtyping relates closed values to closed values. -/
theorem SubtypeTF.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Ty} (h : SubtypeTF D Δ Γ Α v₀ v₁) : v₀.Closed ↔ v₁.Closed :=
  h.toSubtype.closed_iff hD

/-- The `SubtypeVTF` companion of `SubtypeTF.toSubtype`. -/
theorem SubtypeVTF.toSubtypeV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {τ τ' : Ty} (h : SubtypeVTF D Δ Γ q τ τ') :
    SubtypeV D Δ Γ q τ τ' := by
  cases h with
  | covariant h => exact .covariant h.toSubtype
  | contravariant h => exact .contravariant h.toSubtype
  | invariant h h' => exact .invariant h.toSubtype h'.toSubtype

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
  fun β hβ => Or.inr ⟨β, hβ, LftLe.refl⟩

/-- A larger target index retargets from a smaller source index. -/
theorem AlphaRetarget.of_subset {Γ : LftCtx} {Α Α' : LftSet} (hsub : Α ⊆ Α') :
    AlphaRetarget Γ Α Α' :=
  fun β hβ => Or.inr ⟨β, hsub hβ, LftLe.refl⟩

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
    `Subtype-MutableLoan-RightForget` needs, since its premise sits under `Γ[α? ↦ †]`. -/
theorem AlphaRetarget.kill {Γ : LftCtx} {Α Α' : LftSet} (h : AlphaRetarget Γ Α Α')
    (α : Option Lifetime) : AlphaRetarget (Γ.killOpt α) Α Α' :=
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
theorem AlphaRetarget.forgettable {Γ : LftCtx} {Α Α' : LftSet}
    (h : AlphaRetarget Γ Α Α') :
    ∀ β ∈ Α, LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ :=
  h

/-- Every member kept or dead retargets. -/
theorem AlphaRetarget.of_mem_or_dead {Γ : LftCtx} {Α Α' : LftSet}
    (h : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ β) : AlphaRetarget Γ Α Α' := by
  intro β hβ
  rcases h β hβ with hmem | hdead
  · exact Or.inr ⟨β, hmem, LftLe.refl⟩
  · exact Or.inl hdead

/-- Retargeting `Α` retargets its filter below `μ`. -/
theorem AlphaRetarget.filterLe {Γ : LftCtx} {μ : Option Lifetime} {Α Α' : LftSet}
    (h : AlphaRetarget Γ Α Α') :
    AlphaRetarget Γ (LftSet.filterLe Γ μ Α) (LftSet.filterLe Γ μ Α') := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hdead | ⟨δ, hδ, hγδ⟩
  · exact Or.inl (hdead.leDead hβγ)
  · exact Or.inr ⟨β, LftSet.mem_filterLe.mpr ⟨hv, hle, δ, hδ, .trans hβγ hγδ⟩,
      LftLe.refl⟩

/-- Retargeting the filter across a context weakening. -/
theorem AlphaRetarget.filterLe_ctxLe {Γ Γ' : LftCtx} {μ : Option Lifetime} {Α Α' : LftSet}
    (hΓ : Ctx.Le Γ Γ') (h : AlphaRetarget Γ' Α Α') :
    AlphaRetarget Γ' (LftSet.filterLe Γ μ Α) (LftSet.filterLe Γ' μ Α') := by
  intro β hβ
  rcases LftSet.filterLe_ctxLe hΓ β hβ with hmem | hdead
  · exact h.filterLe β hmem
  · exact Or.inl hdead

/-- Raising the bound of the filter retargets it. -/
theorem AlphaRetarget.filterLe_le {Γ : LftCtx} {μ μ' : Option Lifetime} {Α : LftSet}
    (hle : LftLe Γ μ μ') :
    AlphaRetarget Γ (LftSet.filterLe Γ μ Α) (LftSet.filterLe Γ μ' Α) := by
  intro β hβ
  obtain ⟨hv, hβμ, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  exact Or.inr ⟨β, LftSet.mem_filterLe.mpr ⟨hv, .trans hβμ hle, γ, hγ, hβγ⟩, LftLe.refl⟩

/-- Below a dead bound every member of the filter is dead, so it retargets to
    anything. -/
theorem AlphaRetarget.filterLe_dead {Γ : LftCtx} {μ : Option Lifetime} {Α Α' : LftSet}
    (hd : LftDead Γ μ) : AlphaRetarget Γ (LftSet.filterLe Γ μ Α) Α' :=
  fun _ hβ => Or.inl (LftSet.dead_of_mem_filterLe hd hβ)

/-- **Retargeting the enclosing shared-loan index of a trans-free derivation.**
    The union of `Subtype.change_alpha` and `Subtype.relax_alpha`. -/
theorem SubtypeTF.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Ty}
    (h : SubtypeTF D Δ Γ Α v₀ v₁) (hΑ : AlphaRetarget Γ Α Α') :
    SubtypeTF D Δ Γ Α' v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ Α' : LftSet, AlphaRetarget Γ Α Α' → SubtypeTF D Δ Γ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants
    ?variantsStruct ?variantsCons ?covariant ?contravariant ?invariant h Α' hΑ
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ hwf _ ihc ihf Α'' hΑ''
      exact .resLoan he₀ he₁ hα hβ hp (ihc _ hΑ''.filterLe) (ihf Α'' hΑ'') hwf
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ hf hwf ihp _ Α'' hΑ''
      exact .resBorrow he₀ he₁ hα hβ (ihp _ hΑ''.filterLe) hf hwf
  case resLoanLeft =>
      intros; rename_i he hpc hcf hs hce hf _ hwf ih Α'' hΑ''
      exact .resLoanLeft he hpc hcf (hs.retarget_alpha hΑ''.filterLe) hce hf (ih Α'' hΑ'') hwf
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
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _ _
      exact .shrBorrow he₀ he₁ hle hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih Α'' hΑ''
      exact .mutLoan he₀ he₁ hle (ih Α'' hΑ'')
  case shrLoan =>
      intro _ _ _ _ _ β _ _ he₀ he₁ hle _ ih Α'' hΑ''
      exact .shrLoan he₀ he₁ hle (ih (insert β Α'') (hΑ''.insert_le (LftLe.refl)))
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
      exact .bot he₀ he₁ (hf.change_alpha hΑ''.forgettable) hc hwf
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
  case mutLoanRightForget =>
      intro _ _ _ _ α _ _ he₀ he₁ _ hf ih Α'' hΑ''
      exact .mutLoanRightForget he₀ he₁ (ih Α'' (hΑ''.kill α)) (hf.change_alpha hΑ'')
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .mutLoanRight he₀ he₁ (ih Α'' hΑ'')
  case shrLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .shrLoanRight he₀ he₁ (ih (insert α Α'') (hΑ''.insert_le (LftLe.refl)))
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ hτ hcall hwf hwS _ _ _
      exact .adt he₀ he₁ hd hlenα hα hlenτ hτ hcall hwf hwS
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ hwf ihυ Α'' hΑ''
      exact .cons he₀ he₁ hlenτ hcompat hlenυ (fun k hk => ihυ k hk Α'' hΑ'') hwf
  case consAdt =>
      intros; rename_i harity he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ _ ihυ Α'' hΑ''
      exact .consAdt harity he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case adtStruct =>
      intros; rename_i harity he₀ he₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ _ hws hws' ihυ Α'' hΑ''
      exact .adtStruct harity he₀ he₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'') hws hws'
  case adtStructAdt =>
      intros; rename_i harity he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf _ hws₀ ih Α'' hΑ''
      exact .adtStructAdt harity he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf
        (fun k hk => ih k hk Α'' hΑ'') hws₀
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case variants =>
      intro Γ Α v₀ v₁ T τs τs' V V' he₀ he₁ h hnone hlen _ ih Α'' hΑ''
      exact .variants he₀ he₁ (h.retarget_alpha hΑ'') hnone hlen
        (fun n υs υs' hn k hk hk' => ih n υs υs' hn k hk hk' Α'' hΑ'')
  case consVariants =>
      intro Γ Α v₀ v₁ T n τs τs' υs υs' V' he₀ he₁ h hl hlen _ ih Α'' hΑ''
      exact .consVariants he₀ he₁ (h.retarget_alpha hΑ'') hl hlen (fun k hk => ih k hk Α'' hΑ'')
  case variantsAdt =>
      intro Γ Α v₀ v₁ T T_d αs' τs τs' V he₀ he₁ h hd hex hlen _ ih Α'' hΑ''
      exact .variantsAdt he₀ he₁ (h.retarget_alpha hΑ'') hd hex hlen
        (fun n υs hn k hk hk' => ih n υs hn k hk hk' Α'' hΑ'')
  case adtVariants =>
      intro Γ Α v₀ v₁ T T_d αs τs τs' υs' V' he₀ he₁ h hd hone hex0 hl hlen _ ih Α'' hΑ''
      exact .adtVariants he₀ he₁ (h.retarget_alpha hΑ'') hd hone hex0 hl hlen
        (fun k hk => ih k hk Α'' hΑ'')
  case variantsStruct =>
      intro Γ Α v₀ v₁ T T_d τs τs' υs' V he₀ he₁ h hd hone hex0 hlen _ ih Α'' hΑ''
      exact .variantsStruct he₀ he₁ (h.retarget_alpha hΑ'') hd hone hex0 hlen
        (fun ws hw k hk hk' => ih ws hw k hk hk' Α'' hΑ'')
  case variantsCons =>
      intro Γ Α v₀ v₁ T i τs τs' υs' V he₀ he₁ h hnone hlen _ ih Α'' hΑ''
      exact .variantsCons he₀ he₁ (h.retarget_alpha hΑ'') hnone hlen
        (fun ws hw k hk hk' => ih ws hw k hk hk' Α'' hΑ'')

/-- **Weakening in `Α`.** -/
theorem SubtypeTF.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Ty}
    (h : SubtypeTF D Δ Γ Α v₀ v₁) (hsub : Α ⊆ Α') :
    SubtypeTF D Δ Γ Α' v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.of_subset hsub)

/-- A derivation with no enclosing shared loan is a derivation at any `Α`. -/
theorem SubtypeTF.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Ty} (h : SubtypeTF D Δ Γ ∅ v₀ v₁) :
    SubtypeTF D Δ Γ Α v₀ v₁ :=
  h.mono_alpha (Finset.empty_subset Α)

/-- Moving the innermost element of the index up the lifetime order. -/
theorem SubtypeTF.relax_insert {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β β' : Option Lifetime} {v₀ v₁ : Ty}
    (h : SubtypeTF D Δ Γ (insert β Α) v₀ v₁) (hle : LftLe Γ β β') :
    SubtypeTF D Δ Γ (insert β' Α) v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.same.insert_le hle)

/-! ### Weakening — index-free mirror of `Subtype.mono` -/

/-- Trans-free subtyping is preserved by context weakening. -/
theorem SubtypeTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} (hΓΓ' : Ctx.Le Γ Γ') (h : SubtypeTF D Δ Γ Α v₀ v₁) :
    SubtypeTF D Δ Γ' Α v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeTF D Δ Γ' Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeVTF D Δ Γ' q τ τ')
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants
    ?variantsStruct ?variantsCons ?covariant ?contravariant ?invariant h Γ' hΓΓ'
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ hwf ihp ihc ihf _ hΓ
      exact .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) (ihp _ hΓ)
        ((ihc _ hΓ).retarget_alpha (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ)))
        (ihf _ hΓ) hwf
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ hwf ihp ihf _ hΓ
      exact .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
        ((ihp _ hΓ).retarget_alpha (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ)))
        (ihf _ hΓ) hwf
  case resLoanLeft =>
      intros; rename_i he hpc hcf hs hce hf _ hwf ih _ hΓ
      exact .resLoanLeft he hpc hcf
        ((hs.mono hΓ).retarget_alpha (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ)))
        hce (hf.mono hΓ) (ih _ hΓ) hwf
  case resBorrowLeft =>
      intros; rename_i he hd _ ih _ hΓ
      exact .resBorrowLeft he (hΓ.lftDead hd) (ih _ hΓ)
  case resLoanRight =>
      intros; rename_i he hd hpc hcf _ hwp hwc ih _ hΓ
      exact .resLoanRight he (hΓ.lftDead hd) hpc hcf (ih _ hΓ) hwp hwc
  case resBorrowRight =>
      intros; rename_i he _ hwf ih _ hΓ
      exact .resBorrowRight he (ih _ hΓ) hwf
  case refl => intro _ _ _ _ he₀ _ _; exact .refl he₀
  case fnPtr =>
      intros; rename_i he₀ he₁ h Γ' hΓ
      exact .fnPtr he₀ he₁ (h.mono hΓ)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih Γ' hΓ
      exact .symbolicSubtype he₀ he₁ (ih Γ' hΓ)
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ Γ' hΓ
      exact .ifThenElse he₀ he₁ (ih₀ Γ' hΓ) (ih₁ Γ' hΓ)
  case symbolicLeft =>
      intros; rename_i he hs ih Γ' hΓ
      exact .symbolicLeft he (ih Γ' hΓ)
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ _ hwf ihp ihc _ hΓ
      exact .mutBorrow he₀ he₁ (hΓ.lftLe hle) (ihp _ hΓ)
        ((ihc _ hΓ).retarget_alpha (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ))) hwf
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
      intro _ _ _ _ _ _ he₀ he₁ hf hc hwf _ hΓ
      exact .bot he₀ he₁ (hf.mono hΓ) hc hwf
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
  case mutLoanRightForget =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih _ hΓ
      exact .mutLoanRightForget he₀ he₁ (ih _ (hΓ.kill _)) (hf.mono hΓ)
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .mutLoanRight he₀ he₁ (ih _ hΓ)
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .shrLoanRight he₀ he₁ (ih _ hΓ)
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ hcall hwf hwS ih _ hΓ
      exact .adt he₀ he₁ hd hlenα (fun i hi => LftComp.mono hΓ (hα i hi))
        hlenτ (fun j hj => ih j hj _ hΓ) (fun j hj hc => (hcall j hj hc).ctxLe_fnptr hΓ) hwf hwS
  case cons =>
      intros; rename_i he₀ he₁ hlenτ hcompat hlenυ _ hwf ihυ _ hΓ
      exact .cons he₀ he₁ hlenτ hcompat hlenυ (fun k hk => ihυ k hk _ hΓ) hwf
  case consAdt =>
      intros; rename_i harity he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ _ ihυ _ hΓ
      exact .consAdt harity he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case adtStruct =>
      intros; rename_i harity he₀ he₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ _ hws hws' ihυ _ hΓ
      exact .adtStruct harity he₀ he₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ
        (fun k hk => ihυ k hk _ hΓ) hws hws'
  case adtStructAdt =>
      intros; rename_i harity he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf _ hws₀ ih _ hΓ
      exact .adtStructAdt harity he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf
        (fun k hk => ih k hk _ hΓ) hws₀
  case covariant => intro _ _ _ _ ih _ hΓ; exact .covariant (ih _ hΓ)
  case contravariant => intro _ _ _ _ ih _ hΓ; exact .contravariant (ih _ hΓ)
  case invariant =>
      intro _ _ _ _ _ ih ih' _ hΓ; exact .invariant (ih _ hΓ) (ih' _ hΓ)
  case variants =>
      intro Γ Α v₀ v₁ T τs τs' V V' he₀ he₁ h hnone hlen _ ih Γ' hΓ
      exact .variants he₀ he₁ (h.mono hΓ) hnone hlen
        (fun n υs υs' hn k hk hk' => ih n υs υs' hn k hk hk' Γ' hΓ)
  case consVariants =>
      intro Γ Α v₀ v₁ T n τs τs' υs υs' V' he₀ he₁ h hl hlen _ ih Γ' hΓ
      exact .consVariants he₀ he₁ (h.mono hΓ) hl hlen (fun k hk => ih k hk Γ' hΓ)
  case variantsAdt =>
      intro Γ Α v₀ v₁ T T_d αs' τs τs' V he₀ he₁ h hd hex hlen _ ih Γ' hΓ
      exact .variantsAdt he₀ he₁ (h.mono hΓ) hd hex hlen
        (fun n υs hn k hk hk' => ih n υs hn k hk hk' Γ' hΓ)
  case adtVariants =>
      intro Γ Α v₀ v₁ T T_d αs τs τs' υs' V' he₀ he₁ h hd hone hex0 hl hlen _ ih Γ' hΓ
      exact .adtVariants he₀ he₁ (h.mono hΓ) hd hone hex0 hl hlen (fun k hk => ih k hk Γ' hΓ)
  case variantsStruct =>
      intro Γ Α v₀ v₁ T T_d τs τs' υs' V he₀ he₁ h hd hone hex0 hlen _ ih Γ' hΓ
      exact .variantsStruct he₀ he₁ (h.mono hΓ) hd hone hex0 hlen
        (fun ws hw k hk hk' => ih ws hw k hk hk' Γ' hΓ)
  case variantsCons =>
      intro Γ Α v₀ v₁ T i τs τs' υs' V he₀ he₁ h hnone hlen _ ih Γ' hΓ
      exact .variantsCons he₀ he₁ (h.mono hΓ) hnone hlen
        (fun ws hw k hk hk' => ih ws hw k hk hk' Γ' hΓ)

/-- The `SubtypeVTF` companion of `SubtypeTF.mono`. -/
private theorem SubtypeVTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {τ τ' : Ty} (hΓΓ' : Ctx.Le Γ Γ')
    (h : SubtypeVTF D Δ Γ q τ τ') : SubtypeVTF D Δ Γ' q τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓΓ')
  | contravariant h => exact .contravariant (h.mono hΓΓ')
  | invariant h h' => exact .invariant (h.mono hΓΓ') (h'.mono hΓΓ')

/-! ### Compatibility and well-formedness, routed through soundness -/

private theorem SubtypeTFHeight.erase {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Ty}
    (h : SubtypeTFHeight D Δ n Γ Α v w) : SubtypeTF D Δ Γ Α v w := by
  refine SubtypeTFHeight.rec
    (motive_1 := fun _ Γ Α v w _ => SubtypeTF D Δ Γ Α v w)
    (motive_2 := fun _ Γ p v w _ => SubtypeVTF D Δ Γ p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants
    ?variantsStruct ?variantsCons ?covariant ?contravariant ?invariant h
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ _ _ _ hwf ihp ihc ihf
    exact .resLoan he₀ he₁ hα hβ ihp ihc ihf hwf
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ hwf ihp ihf
    exact .resBorrow he₀ he₁ hα hβ ihp ihf hwf
  case resLoanLeft =>
    intros; rename_i he hpc hcf hs hce hf _ hwf ih
    exact .resLoanLeft he hpc hcf hs hce hf ih hwf
  case resBorrowLeft =>
    intros; rename_i he hd _ ih
    exact .resBorrowLeft he hd ih
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ hwp hwc ih
    exact .resLoanRight he hd hpc hcf ih hwp hwc
  case resBorrowRight =>
    intros; rename_i he _ hwf ih
    exact .resBorrowRight he ih hwf
  case refl => intros; rename_i he; exact .refl he
  case fnPtr =>
      intros; rename_i he₀ he₁ h
      exact .fnPtr he₀ he₁ h
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih
      exact .symbolicSubtype he₀ he₁ ih
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁
      exact .ifThenElse he₀ he₁ ih₀ ih₁
  case symbolicLeft =>
      intros; rename_i he hs ih
      exact .symbolicLeft he ih
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ hwf ihp ihc
    exact .mutBorrow he₀ he₁ hle ihp ihc hwf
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
  case bot => intros; rename_i he₀ he₁ hf hc hwf; exact .bot he₀ he₁ hf hc hwf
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
  case mutLoanRightForget =>
    intros; rename_i he₀ he₁ _ hf ih
    exact .mutLoanRightForget he₀ he₁ ih hf
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ ih
    exact .mutLoanRight he₀ he₁ ih
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih
    exact .shrLoanRight he₀ he₁ ih
  case adt =>
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ hcall hwf hwS ih
    exact .adt he₀ he₁ hd hnα hl hnτ ih hcall hwf hwS
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ hwf ih
    exact .cons he₀ he₁ hnτ hc hnυ ih hwf
  case consAdt =>
    intros; rename_i harity he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ _ ih
    exact .consAdt harity he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ ih
  case adtStruct =>
    intros; rename_i harity he₀ he₁ hd hnα hone hex hnτ hc hf hnυ _ hws hws' ih
    exact .adtStruct harity he₀ he₁ hd hnα hone hex hnτ hc hf hnυ ih hws hws'
  case adtStructAdt =>
    intros; rename_i harity he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf _ hws₀ ih
    exact .adtStructAdt harity he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf ih hws₀
  case covariant => intros; rename_i _ ih; exact .covariant ih
  case contravariant => intros; rename_i _ ih; exact .contravariant ih
  case invariant => intros; rename_i _ _ ih ih'; exact .invariant ih ih'
  case variants =>
      intro n Γ Α v₀ v₁ T τs τs' V V' he₀ he₁ h hnone hlen _ ih
      exact .variants he₀ he₁ h hnone hlen ih
  case consVariants =>
      intro n Γ Α v₀ v₁ T i τs τs' υs υs' V' he₀ he₁ h hl hlen _ ih
      exact .consVariants he₀ he₁ h hl hlen ih
  case variantsAdt =>
      intro n Γ Α v₀ v₁ T T_d τs τs' V αs' he₀ he₁ h hd hex hlen _ ih
      exact .variantsAdt he₀ he₁ h hd hex hlen ih
  case adtVariants =>
      intro n Γ Α v₀ v₁ T T_d τs τs' υs' V' αs he₀ he₁ h hd hone hex0 hl hlen _ ih
      exact .adtVariants he₀ he₁ h hd hone hex0 hl hlen ih
  case variantsStruct =>
      intro n Γ Α v₀ v₁ T T_d τs τs' υs' V he₀ he₁ h hd hone hex0 hlen _ ih
      exact .variantsStruct he₀ he₁ h hd hone hex0 hlen ih
  case variantsCons =>
      intro n Γ Α v₀ v₁ T i τs τs' υs' V he₀ he₁ h hnone hlen _ ih
      exact .variantsCons he₀ he₁ h hnone hlen ih

private theorem SubtypeTFHeight.pos {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Ty}
    (h : SubtypeTFHeight D Δ n Γ Α v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem SubtypeVTFHeight.pos {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {p : Variance} {v w : Ty}
    (h : SubtypeVTFHeight D Δ n Γ p v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem SubtypeTFHeight.transport {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Ty}
    (h : SubtypeTFHeight D Δ n Γ Α v w) :
    ∀ {m Γ' Α'}, n ≤ m → Ctx.Le Γ Γ' → AlphaRetarget Γ' Α Α' →
      SubtypeTFHeight D Δ m Γ' Α' v w := by
  refine SubtypeTFHeight.rec
    (motive_1 := fun n Γ Α v w _ =>
      ∀ {m Γ' Α'}, n ≤ m → Ctx.Le Γ Γ' → AlphaRetarget Γ' Α Α' →
        SubtypeTFHeight D Δ m Γ' Α' v w)
    (motive_2 := fun n Γ p v w _ =>
      ∀ {m Γ'}, n ≤ m → Ctx.Le Γ Γ' → SubtypeVTFHeight D Δ m Γ' p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants
    ?variantsStruct ?variantsCons ?covariant ?contravariant ?invariant h
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ _ _ _ hwA ihp ihc ihf m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp (by omega) hΓ AlphaRetarget.empty)
      (ihc (by omega) hΓ (AlphaRetarget.filterLe_ctxLe hΓ hΑ)) (ihf (by omega) hΓ hΑ) hwA
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ hwA ihp ihf m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
      (ihp (by omega) hΓ (AlphaRetarget.filterLe_ctxLe hΓ hΑ))
      (ihf (by omega) hΓ AlphaRetarget.empty) hwA
  case resLoanLeft =>
    intros; rename_i he hpc hcf hs hce hf _ hwA ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoanLeft he hpc hcf
      ((hs.mono hΓ).retarget_alpha (AlphaRetarget.filterLe_ctxLe hΓ hΑ)) hce
      (hf.mono hΓ) (ih (by omega) hΓ hΑ) hwA
  case resBorrowLeft =>
    intros; rename_i he hd _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrowLeft he (hΓ.lftDead hd) (ih (by omega) hΓ hΑ)
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ hwA hwB ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoanRight he (hΓ.lftDead hd) hpc hcf (ih (by omega) hΓ hΑ) hwA hwB
  case resBorrowRight =>
    intros; rename_i he _ hwA ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrowRight he (ih (by omega) hΓ hΑ) hwA
  case refl =>
    intro n Γ Α v τ he m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .refl he
  case literalValue =>
    intros; rename_i he₀ he₁ m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .literalValue he₀ he₁
  case fnPtr =>
    intros; rename_i he₀ he₁ h m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .fnPtr he₀ he₁ (h.mono hΓ)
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
  case symbolicLeft =>
    intros; rename_i he hs ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .symbolicLeft he (ih (by omega) hΓ hΑ)
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ hwA ihp ihc m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutBorrow he₀ he₁ (hΓ.lftLe hle)
      (ihp (by omega) hΓ AlphaRetarget.empty)
      (ihc (by omega) hΓ (AlphaRetarget.filterLe_ctxLe hΓ hΑ)) hwA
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
      (ih (by omega) hΓ (hΑ.insert_le (.refl)))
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
    intros; rename_i he₀ he₁ hf hc hwA m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .bot he₀ he₁ ((hf.mono hΓ).change_alpha hΑ.forgettable) hc hwA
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
  case mutLoanRightForget =>
    intros; rename_i he₀ he₁ _ hf ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanRightForget he₀ he₁ (ih (by omega) (hΓ.kill _) (hΑ.kill _))
      ((hf.mono hΓ).change_alpha hΑ)
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanRight he₀ he₁ (ih (by omega) hΓ hΑ)
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrLoanRight he₀ he₁ (ih (by omega) hΓ (hΑ.insert_le (.refl)))
  case adt =>
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ hcall hwA hwS ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adt he₀ he₁ hd hnα (fun i hi => LftComp.mono hΓ (hl i hi)) hnτ
      (fun j hj => ih j hj (by omega) hΓ) (fun j hj hc => (hcall j hj hc).ctxLe_fnptr hΓ) hwA hwS
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ hwA ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .cons he₀ he₁ hnτ hc hnυ (fun k hk => ih k hk (by omega) hΓ hΑ) hwA
  case consAdt =>
    intros; rename_i harity he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .consAdt harity he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ (fun k hk => ih k hk (by omega) hΓ hΑ)
  case adtStruct =>
    intros; rename_i harity he₀ he₁ hd hnα hone hex hnτ hc hf hnυ _ hwB hwC ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adtStruct harity he₀ he₁ hd hnα hone hex hnτ hc hf hnυ
      (fun k hk => ih k hk (by omega) hΓ hΑ) hwB hwC
  case adtStructAdt =>
    intros; rename_i harity he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf _ hwB ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adtStructAdt harity he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf
      (fun k hk => ih k hk (by omega) hΓ hΑ) hwB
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
  case variants =>
    intro n Γ Α v₀ v₁ T τs τs' V V' he₀ he₁ h hnone hlen _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .variants he₀ he₁ ((h.mono hΓ).retarget_alpha hΑ) hnone hlen
      (fun i υs υs' hi k hk hk' => ih i υs υs' hi k hk hk' (by omega) hΓ hΑ)
  case consVariants =>
    intro n Γ Α v₀ v₁ T i τs τs' υs υs' V' he₀ he₁ h hl hlen _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .consVariants he₀ he₁ ((h.mono hΓ).retarget_alpha hΑ) hl hlen
      (fun k hk => ih k hk (by omega) hΓ hΑ)
  case variantsAdt =>
    intro n Γ Α v₀ v₁ T T_d τs τs' V αs' he₀ he₁ h hd hex hlen _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .variantsAdt he₀ he₁ ((h.mono hΓ).retarget_alpha hΑ) hd hex hlen
      (fun i υs hi k hk hk' => ih i υs hi k hk hk' (by omega) hΓ hΑ)
  case adtVariants =>
    intro n Γ Α v₀ v₁ T T_d τs τs' υs' V' αs he₀ he₁ h hd hone hex0 hl hlen _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adtVariants he₀ he₁ ((h.mono hΓ).retarget_alpha hΑ) hd hone hex0 hl hlen
      (fun k hk => ih k hk (by omega) hΓ hΑ)
  case variantsStruct =>
    intro n Γ Α v₀ v₁ T T_d τs τs' υs' V he₀ he₁ h hd hone hex0 hlen _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .variantsStruct he₀ he₁ ((h.mono hΓ).retarget_alpha hΑ) hd hone hex0 hlen
      (fun ws hw k hk hk' => ih ws hw k hk hk' (by omega) hΓ hΑ)
  case variantsCons =>
    intro n Γ Α v₀ v₁ T i τs τs' υs' V he₀ he₁ h hnone hlen _ ih m Γ' Α' hn hΓ hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .variantsCons he₀ he₁ ((h.mono hΓ).retarget_alpha hΑ) hnone hlen
      (fun ws hw k hk hk' => ih ws hw k hk hk' (by omega) hΓ hΑ)

private theorem SubtypeTFHeight.retarget {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α Α' : LftSet} {v w : Ty}
    (h : SubtypeTFHeight D Δ n Γ Α v w) (hΑ : AlphaRetarget Γ Α Α') :
    SubtypeTFHeight D Δ n Γ Α' v w :=
  h.transport (Nat.le_refl n) (Ctx.Le.refl Γ) hΑ

private theorem SubtypeTFHeight.widen {D : DeclCtx} {Δ : TyVarCtx}
    {n m : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Ty}
    (h : SubtypeTFHeight D Δ n Γ Α v w) (hn : n ≤ m) :
    SubtypeTFHeight D Δ m Γ Α v w :=
  h.transport hn (Ctx.Le.refl Γ) AlphaRetarget.same

private theorem SubtypeVTFHeight.widen {D : DeclCtx} {Δ : TyVarCtx}
    {n m : Nat} {Γ : LftCtx} {p : Variance} {v w : Ty}
    (h : SubtypeVTFHeight D Δ n Γ p v w) (hn : n ≤ m) :
    SubtypeVTFHeight D Δ m Γ p v w := by
  have hm : m ≠ 0 := by have := h.pos; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  cases h with
  | covariant h => exact .covariant (h.widen (by omega))
  | contravariant h => exact .contravariant (h.widen (by omega))
  | invariant h h' => exact .invariant (h.widen (by omega)) (h'.widen (by omega))

theorem finiteUniformBound {N : Nat} {P : Fin N → Nat → Prop}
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

/-- `finiteUniformBound` over the fields of the variants of a set of variants. -/
private theorem lookupUniformBound {V : List (Option (List Ty))}
    {P : Nat → List Ty → Nat → Nat → Prop}
    (hmono : ∀ i υs k n m, n ≤ m → P i υs k n → P i υs k m)
    (h : ∀ i υs, Variants.lookup V i = some υs → ∀ k, k < υs.length → ∃ n, P i υs k n) :
    ∃ n, ∀ i υs, Variants.lookup V i = some υs → ∀ k, k < υs.length → P i υs k n := by
  have hfin : ∀ i : Fin V.length, ∃ n, ∀ υs, Variants.lookup V i = some υs →
      ∀ k, k < υs.length → P i υs k n := by
    intro i
    cases hV : Variants.lookup V i with
    | none => exact ⟨0, fun υs h => by simp at h⟩
    | some υs =>
        obtain ⟨n, hn⟩ := finiteUniformBound (P := fun (k : Fin υs.length) n => P i υs k n)
          (fun k n m hnm hp => hmono _ _ _ n m hnm hp) (fun k => h i υs hV k k.isLt)
        refine ⟨n, fun υs' h' k hk => ?_⟩
        obtain rfl : υs = υs' := Option.some.inj h'
        exact hn ⟨k, hk⟩
  obtain ⟨n, hn⟩ := finiteUniformBound
    (P := fun (i : Fin V.length) n => ∀ υs, Variants.lookup V i = some υs →
      ∀ k, k < υs.length → P i υs k n)
    (fun i n m hnm hp υs h k hk => hmono _ _ _ n m hnm (hp υs h k hk)) hfin
  exact ⟨n, fun i υs h k hk => hn ⟨i, Variants.lt_length_of_lookup h⟩ υs h k hk⟩

private theorem SubtypeTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v w : Ty} (h : SubtypeTF D Δ Γ Α v w) :
    ∃ n, SubtypeTFHeight D Δ n Γ Α v w := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v w _ => ∃ n, SubtypeTFHeight D Δ n Γ Α v w)
    (motive_2 := fun Γ p v w _ => ∃ n, SubtypeVTFHeight D Δ n Γ p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants
    ?variantsStruct ?variantsCons ?covariant ?contravariant ?invariant h
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ _ _ _ hwA ihp ihc ihf
    obtain ⟨np, hp⟩ := ihp
    obtain ⟨nc, hc⟩ := ihc
    obtain ⟨nf, hf⟩ := ihf
    exact ⟨np + nc + nf + 1, .resLoan he₀ he₁ hα hβ
      (hp.widen (by omega)) (hc.widen (by omega)) (hf.widen (by omega)) hwA⟩
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ hwA ihp ihf
    obtain ⟨np, hp⟩ := ihp
    obtain ⟨nf, hf⟩ := ihf
    exact ⟨np + nf + 1, .resBorrow he₀ he₁ hα hβ
      (hp.widen (by omega)) (hf.widen (by omega)) hwA⟩
  case resLoanLeft =>
    intros; rename_i he hpc hcf hs hce hf _ hwA ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resLoanLeft he hpc hcf hs hce hf hn hwA⟩
  case resBorrowLeft =>
    intros; rename_i he hd _ ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resBorrowLeft he hd hn⟩
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ hwA hwB ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resLoanRight he hd hpc hcf hn hwA hwB⟩
  case resBorrowRight =>
    intros; rename_i he _ hwA ih
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .resBorrowRight he hn hwA⟩
  case refl => intros; rename_i he; exact ⟨1, .refl he⟩
  case fnPtr =>
      intros; rename_i he₀ he₁ h
      exact ⟨1, .fnPtr he₀ he₁ h⟩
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
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ hwA ihp ihc
    obtain ⟨np, hp⟩ := ihp
    obtain ⟨nc, hc⟩ := ihc
    exact ⟨max np nc + 1, .mutBorrow he₀ he₁ hle
      (hp.widen (Nat.le_max_left _ _)) (hc.widen (Nat.le_max_right _ _)) hwA⟩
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
  case bot => intros; rename_i he₀ he₁ hf hc hwA; exact ⟨1, .bot he₀ he₁ hf hc hwA⟩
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
  case mutLoanRightForget =>
    intros; rename_i he₀ he₁ _ hf ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .mutLoanRightForget he₀ he₁ h hf⟩
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .mutLoanRight he₀ he₁ h⟩
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .shrLoanRight he₀ he₁ h⟩
  case adt =>
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ hcall hwA hwS ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adt he₀ he₁ hd hnα hl hnτ (fun j hj => hs ⟨j, hj⟩) hcall hwA hwS⟩
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ hwA ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .cons he₀ he₁ hnτ hc hnυ (fun k hk => hs ⟨k, hk⟩) hwA⟩
  case consAdt =>
    intros; rename_i harity he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .consAdt harity he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ (fun k hk => hs ⟨k, hk⟩)⟩
  case adtStruct =>
    intros; rename_i harity he₀ he₁ hd hnα hone hex hnτ hc hf hnυ _ hwB hwC ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adtStruct harity he₀ he₁ hd hnα hone hex hnτ hc hf hnυ (fun k hk => hs ⟨k, hk⟩) hwB hwC⟩
  case adtStructAdt =>
    intros; rename_i harity he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf _ hwB ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adtStructAdt harity he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf (fun k hk => hs ⟨k, hk⟩) hwB⟩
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
  case variants =>
    intro Γ Α v₀ v₁ T τs τs' V V' he₀ he₁ h hnone hlen _ ih
    obtain ⟨n, hn⟩ := lookupUniformBound (V := V)
      (P := fun i υs k n => ∀ (hk : k < υs.length) υs',
        Variants.lookup V' i = some υs' → ∀ (hk' : k < υs'.length),
          SubtypeTFHeight D Δ n Γ Α υs[k] υs'[k])
      (fun _ _ _ _ _ hnm hp hk υs' h' hk' => (hp hk υs' h' hk').widen hnm)
      (fun i υs hi k hk => by
        cases hi' : Variants.lookup V' i with
        | none => exact ⟨0, fun _ υs' h' => by simp at h'⟩
        | some υs' =>
            by_cases hk' : k < υs'.length
            · obtain ⟨n, hn⟩ := ih i υs υs' ⟨hi, hi'⟩ k hk hk'
              refine ⟨n, fun _ υs'' h'' _ => ?_⟩
              obtain rfl : υs' = υs'' := Option.some.inj h''
              exact hn
            · refine ⟨0, fun _ υs'' h'' hk'' => ?_⟩
              obtain rfl : υs' = υs'' := Option.some.inj h''
              exact absurd hk'' hk')
    exact ⟨n + 1, .variants he₀ he₁ h hnone hlen
      (fun i υs υs' hi k hk hk' => hn i υs hi.1 k hk hk υs' hi.2 hk')⟩
  case consVariants =>
    intro Γ Α v₀ v₁ T n τs τs' υs υs' V' he₀ he₁ h hl hlen _ ih
    obtain ⟨m, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨m + 1, .consVariants he₀ he₁ h hl hlen (fun k hk => hs ⟨k, hk⟩)⟩
  case variantsAdt =>
    intro Γ Α v₀ v₁ T T_d αs' τs τs' V he₀ he₁ h hd hex hlen _ ih
    obtain ⟨n, hn⟩ := lookupUniformBound (V := V)
      (P := fun i υs k n => ∀ (hk : k < υs.length) (hk' : k < (T_d.fieldTypes i αs' τs').length),
          SubtypeTFHeight D Δ n Γ Α υs[k] (T_d.fieldTypes i αs' τs')[k])
      (fun _ _ _ _ _ hnm hp hk hk' => (hp hk hk').widen hnm)
      (fun i υs hi k hk => by
        by_cases hk' : k < (T_d.fieldTypes i αs' τs').length
        · obtain ⟨n, hn⟩ := ih i υs hi k hk hk'
          exact ⟨n, fun _ _ => hn⟩
        · exact ⟨0, fun _ hk'' => absurd hk'' hk'⟩)
    exact ⟨n + 1, .variantsAdt he₀ he₁ h hd hex hlen
      (fun i υs hi k hk hk' => hn i υs hi k hk hk hk')⟩
  case adtVariants =>
    intro Γ Α v₀ v₁ T T_d αs τs τs' υs' V' he₀ he₁ h hd hone hex0 hl hlen _ ih
    obtain ⟨m, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨m + 1, .adtVariants he₀ he₁ h hd hone hex0 hl hlen (fun k hk => hs ⟨k, hk⟩)⟩
  case variantsStruct =>
    intro Γ Α v₀ v₁ T T_d τs τs' υs' V he₀ he₁ h hd hone hex0 hlen _ ih
    cases hV : Variants.lookup V 0 with
    | none =>
        exact ⟨1, .variantsStruct he₀ he₁ h hd hone hex0 hlen
          (fun ws hw => by rw [hV] at hw; cases hw)⟩
    | some ws =>
        obtain ⟨m, hs⟩ := finiteUniformBound
          (P := fun (k : Fin ws.length) n => ∀ (hk' : k.val < υs'.length),
            SubtypeTFHeight D Δ n Γ Α ws[k] υs'[k])
          (fun _ _ _ hnm h hk' => (h hk').widen hnm)
          (fun k => by
            by_cases hk' : k.val < υs'.length
            · obtain ⟨n, hn⟩ := ih ws hV k k.isLt hk'
              exact ⟨n, fun _ => hn⟩
            · exact ⟨0, fun hk'' => absurd hk'' hk'⟩)
        refine ⟨m + 1, .variantsStruct he₀ he₁ h hd hone hex0 hlen (fun ws' hw k hk hk' => ?_)⟩
        rw [hV] at hw
        obtain rfl : ws = ws' := Option.some.inj hw
        exact hs ⟨k, hk⟩ hk'
  case variantsCons =>
    intro Γ Α v₀ v₁ T i τs τs' υs' V he₀ he₁ h hnone hlen _ ih
    cases hV : Variants.lookup V i with
    | none =>
        exact ⟨1, .variantsCons he₀ he₁ h hnone hlen
          (fun ws hw => by rw [hV] at hw; cases hw)⟩
    | some ws =>
        obtain ⟨m, hs⟩ := finiteUniformBound
          (P := fun (k : Fin ws.length) n => ∀ (hk' : k.val < υs'.length),
            SubtypeTFHeight D Δ n Γ Α ws[k] υs'[k])
          (fun _ _ _ hnm h hk' => (h hk').widen hnm)
          (fun k => by
            by_cases hk' : k.val < υs'.length
            · obtain ⟨n, hn⟩ := ih ws hV k k.isLt hk'
              exact ⟨n, fun _ => hn⟩
            · exact ⟨0, fun hk'' => absurd hk'' hk'⟩)
        refine ⟨m + 1, .variantsCons he₀ he₁ h hnone hlen (fun ws' hw k hk hk' => ?_)⟩
        rw [hV] at hw
        obtain rfl : ws = ws' := Option.some.inj hw
        exact hs ⟨k, hk⟩ hk'

/-- Trans-free subtyping implies compatibility (source well formed). -/
private theorem SubtypeTF.toCompat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} (h : SubtypeTF D Δ Γ Α v₀ v₁)
    (h₀ : v₀.WellFormedL D Δ) (hc : v₀.Closed := by lcv_close) : Compat D v₀ v₁ :=
  h.toSubtype.toCompatRec hD h₀ hc

/-- `SubtypeTF.toCompat` read from the target. -/
private theorem SubtypeTF.toCompat_target {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} (h : SubtypeTF D Δ Γ Α v₀ v₁)
    (h₁ : v₁.WellFormedL D Δ) (hc : v₁.Closed := by lcv_close) : Compat D v₀ v₁ :=
  h.toSubtype.toCompatRec_target hD h₁ hc

/-- Trans-free subtyping preserves recursive well-formedness. -/
private theorem SubtypeTF.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} (h : SubtypeTF D Δ Γ Α v₀ v₁)
    (hc : v₀.Closed := by lcv_close) :
    v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ :=
  h.toSubtype.wellFormedL_iff hD hc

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
    generality. A composition only needs the closedness of the composed types. -/
def SubtypeVTF.Comp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Ty) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Ty}, Ctx.Le Γ Γ' →
      a.Closed → z.Closed → SubtypeTF D Δ Γ' Α b z → SubtypeTF D Δ Γ' Α a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Ty}, Ctx.Le Γ Γ' →
      w.Closed → b.Closed → SubtypeTF D Δ Γ' Α w a →
      SubtypeTF D Δ Γ' Α w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Ty}, Ctx.Le Γ Γ' →
      b.Closed → z.Closed → SubtypeTF D Δ Γ' Α a z → SubtypeTF D Δ Γ' Α b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Ty}, Ctx.Le Γ Γ' →
      w.Closed → a.Closed → SubtypeTF D Δ Γ' Α w b →
      SubtypeTF D Δ Γ' Α w a)

/-- Compose the package on the left of a variance-indexed partner. -/
private theorem SubtypeVTF.Comp.compL {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Ty}
    (h : SubtypeVTF.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ') (ha : a.Closed) (hc : c.Closed)
    (g : SubtypeVTF D Δ Γ' q b c) : SubtypeVTF D Δ Γ' q a c := by
  cases g with
  | covariant g => exact .covariant (h.1 Variance.le_refl hΓ ha hc g)
  | contravariant g => exact .contravariant (h.2.2.2 Variance.le_refl hΓ hc ha g)
  | invariant g g' =>
      exact .invariant (h.1 Variance.le_invariant hΓ ha hc g)
        (h.2.2.2 Variance.le_invariant hΓ hc ha g')

/-- Compose the package on the right of a variance-indexed partner. -/
private theorem SubtypeVTF.Comp.compR {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Ty}
    (h : SubtypeVTF.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ') (hb : b.Closed) (hc : c.Closed)
    (g : SubtypeVTF D Δ Γ' q c a) : SubtypeVTF D Δ Γ' q c b := by
  cases g with
  | covariant g => exact .covariant (h.2.1 Variance.le_refl hΓ hc hb g)
  | contravariant g => exact .contravariant (h.2.2.1 Variance.le_refl hΓ hb hc g)
  | invariant g g' =>
      exact .invariant (h.2.1 Variance.le_invariant hΓ hc hb g)
        (h.2.2.1 Variance.le_invariant hΓ hb hc g')

/-! ### Variance-indexed smart constructors for `SubtypeVTF`

Trans-free mirrors of the `SubtypeV.*` congruence combinators in
`BC/Proofs/Variance.lean`. These are the building blocks of the trans-free
declared-field-type transport `WfVariance.substDeclTF` below. -/

private theorem SubtypeVTF.of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Ty}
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
    {p : Variance} {τ τ' : Ty}
    (h : SubtypeVTF D Δ Γ p.reverse τ τ') : SubtypeVTF D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

private theorem SubtypeMV.of_reverseTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {τ τ' : Ty}
    (h : SubtypeMV D Δ Γ m p.reverse τ τ') : SubtypeMV D Δ Γ m p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

private theorem SubtypeMV.of_leTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p q : Variance} {τ τ' : Ty}
    (hpq : p ≤ q) (h : SubtypeMV D Δ Γ m q τ τ') : SubtypeMV D Δ Γ m p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

private theorem SubtypeVTF.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : SubtypeVTF D Δ Γ .covariant τ τ') : SubtypeTF D Δ Γ ∅ τ τ' := by
  cases h with | covariant h₀ => exact h₀

private theorem SubtypeVTF.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : SubtypeVTF D Δ Γ .contravariant τ τ') : SubtypeTF D Δ Γ ∅ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

private theorem SubtypeVTF.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Ty}
    (h : SubtypeVTF D Δ Γ .invariant τ τ') :
    SubtypeTF D Δ Γ ∅ τ τ' ∧ SubtypeTF D Δ Γ ∅ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

private theorem SubtypeVTF.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Ty}
    (h : SubtypeTF D Δ Γ ∅ τ τ') (h' : SubtypeTF D Δ Γ ∅ τ' τ) :
    SubtypeVTF D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

private theorem SubtypeVTF.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ : Ty} : SubtypeVTF D Δ Γ p τ τ :=
  SubtypeVTF.of_both (.refl rfl) (.refl rfl)

private theorem SubtypeVTF.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Ty} (hc : Compat D a b) (wa : a.WellFormed D Δ) (wb : b.WellFormed D Δ) :
    SubtypeVTF D Δ Γ p (.bot a) (.bot b) :=
  SubtypeVTF.of_both
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)) wb)
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc))) wa)

private theorem SubtypeVTF.boxV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Ty} (h : SubtypeVTF D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

private theorem SubtypeVTF.tupleV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SubtypeVTF D Δ Γ p τs[i] τs'[i]) :
    SubtypeVTF D Δ Γ p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

private theorem SubtypeVTF.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Ty}
    (hlft : LftComp Γ p α β)
    (hp : SubtypeVTF D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeVTF D Δ Γ p τ_c τ'_c)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    SubtypeVTF D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov.of_empty_alpha wp')
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra.of_empty_alpha wp)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1.of_empty_alpha wp')
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2.of_empty_alpha wp)

private theorem SubtypeVTF.resLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : SubtypeVTF D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeVTF D Δ Γ p τ_c τ'_c) (hf : SubtypeVTF D Δ Γ p τ_f τ'_f)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    SubtypeVTF D Δ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant (.resLoan rfl rfl hα hβ hp.out_contra hc.out_cov.of_empty_alpha hf.out_cov wp')
  | contravariant =>
      exact .contravariant
        (.resLoan rfl rfl hα hβ hp.out_cov hc.out_contra.of_empty_alpha hf.out_contra wp)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp.out_inv.2 hc.out_inv.1.of_empty_alpha hf.out_inv.1 wp')
        (.resLoan rfl rfl hα.1 hβ.2 hp.out_inv.1 hc.out_inv.2.of_empty_alpha hf.out_inv.2 wp)

private theorem SubtypeVTF.resBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Ty}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SubtypeVTF D Δ Γ p τ_p τ'_p) (hf : SubtypeVTF D Δ Γ p.reverse τ_f τ'_f)
    (wf : τ_f.WellFormed D Δ) (wf' : τ'_f.WellFormed D Δ) :
    SubtypeVTF D Δ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov.of_empty_alpha hf.out_contra wf')
  | contravariant =>
      exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra.of_empty_alpha hf.out_cov wf)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1.of_empty_alpha hf.out_inv.2 wf')
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2.of_empty_alpha hf.out_inv.1 wf)

private theorem SubtypeVTF.shrBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Ty}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

private theorem SubtypeVTF.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Ty}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVTF D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

private theorem SubtypeVTF.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Ty}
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
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), U_d.varIsCall j = true →
      SubtypeMV D Δ Γ .fnptr (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    SubtypeVTF D Δ Γ p (.adt U (αs.map LftVar.ofOpt) τs) (.adt U (αs'.map LftVar.ofOpt) τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ hcall w' w)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ ?_ w w')
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SubtypeVTF.of_reverse (hτ j (by omega))
    · intro j hj hc
      exact SubtypeMV.of_reverseTF (hcall j (by omega) hc)
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_ ?_ w' w)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ ?_ w w')
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SubtypeVTF.of_le Variance.le_invariant (hτ j hj)
    · exact fun j hj hc => SubtypeMV.of_leTF Variance.le_invariant (hcall j hj hc)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SubtypeVTF.of_reverse (p := U_d.tyVarVariance j)
          (SubtypeVTF.of_le Variance.le_invariant (hτ j (by omega)))
    · exact fun j hj hc =>
        SubtypeMV.of_reverseTF (p := U_d.tyVarVariance j)
          (SubtypeMV.of_leTF Variance.le_invariant (hcall j (by omega) hc))

private theorem SubtypeVTF.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat}
    {τs τs' υs υs' : List Ty}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeVTF D Δ Γ p υs[k] υs'[k])
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    SubtypeVTF D Δ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ hlen (fun k hk => (h k hk).out_cov) w')
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hlen.symm
        (fun k hk => (h k (by omega)).out_contra) w)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ hlen (fun k hk => (h k hk).out_inv.1) w')
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm)
          hlen.symm (fun k hk => (h k (by omega)).out_inv.2) w)

private theorem SubtypeVTF.map_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ps : Nat → Variance} {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (ps j) τs[j] (τs'[j]'(by omega))) :
    τs.map Ty.shape = τs'.map Ty.shape := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₀ h₁ => ?_)
  simp only [List.length_map] at h₀ h₁
  simp only [List.getElem_map]
  exact (hτ i h₀).toSubtypeV.toShape

/-- The binder-indexed regular (or shared) hypothesis of the core variance lemma, from
    trans-free premises at the non-`Call` type variables and `fnptr` premises at the
    `Call` ones. -/
private theorem VarHyp.ofTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {m : SubtypeMode} (hm : SubtypeMode.Le .regular m) {τs τs' : List Ty}
    {X : Finset String}
    (hτ : ∀ j (hj : j < T_d.typeVars.length),
      SubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hfn : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ T_d.callVars →
      SubtypeMV D Δ Γ .fnptr (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))) :
    VarHyp D Δ Γ T_d m τs τs' X := by
  intro j hj _
  unfold TypeDecl.adtMode
  split
  · exact hfn j hj ⟨j, hj, rfl, ‹_›⟩
  · exact (hτ j hj).toSubtypeV.mode_mono hm

/-- The binder-indexed `fnptr` hypothesis of the core variance lemma, at type variables
    that are all `Call`. -/
private theorem VarHyp.fnptrOfTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Ty} {X : Finset String}
    (hfn : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ T_d.callVars →
      SubtypeMV D Δ Γ .fnptr (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hX : ∀ a ∈ X, a ∈ T_d.callVars) :
    VarHyp D Δ Γ T_d .fnptr τs τs' X := by
  intro j hj hm
  rw [TypeDecl.adtMode_fnptr]
  exact hfn j hj (hX _ hm)

/-! ### The trans-free declared-field-type transport

`WfVariance.substDeclTF` is the trans-free twin of `WfVariance.substDecl`
(`BC/Proofs/Variance.lean`). It is a **pure congruence over the declared type
`f`**: structural recursion on the `WfVariance` derivation, emitting a
`SubtypeVTF` congruence rule at every node and returning the header
type-argument premise at a `.var` leaf. It never uses `Subtype-Trans` — no
composition happens here — so it does not depend on `SubtypeTF.trans`. At the
positions compared in the `fnptr` mode (function pointers, `Call` ADT
arguments), whose trans-free premises are core derivations, and under a shared
borrow, it wraps the core transport `WfVariance.substDeclM`; the type variables
there are `Call`, whose arguments are related in the `fnptr` mode (`hfn`). -/
private theorem WfVariance.substDeclTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {p : Variance} {τ : Ty}
    (h : WfVariance D p T_d τ) :
    ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
      τs.map Ty.shape = τs'.map Ty.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      (∀ j (hj : j < T_d.typeVars.length),
        SubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      (∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ T_d.callVars →
        SubtypeMV D Δ Γ .fnptr (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      Ty.fnVars D τ ⊆ T_d.callVars →
      SubstWfOkC D T_d Δ τs τs' →
      τ.WellFormed D T_d.tyVarCtx →
      τ.ArityOk D →
      τ.noEmptyLifetime →
      SubtypeVTF D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') := by
  induction h with
  | @resLoan _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' _ _ _ ihp ihc ihf =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hw ha hne
    rw [Ty.WellFormed.resLoan_iff] at hw
    simp only [Ty.noEmptyLifetime] at hne
    simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
    exact SubtypeVTF.resLoanV (hℓ.lftComp hα)
      (hℓ'.lftComp hα)
      (ihp hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.resLoanPromised rfl ha)) hok
        hw.2.2.1 ha.1 hne.2.2.1)
      (ihc hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.resLoanCurrent rfl ha)) hok
        hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
      (ihf hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.resLoanFuture rfl ha)) hok
        hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
      (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
  | @fnPtr _ _ _ n C fs f₀ βs heq hfr hfs hf₀ hC hCv _ _ =>
      /- The components of a function pointer are compared by the core transport
         (`WfVariance.substDeclM`), and `SubtypeTF-FnPtr` accepts any subtyping
         between function pointers. -/
      have hW : WfVariance D _ _ _ := .fnPtrOld heq hfr hfs hf₀ hC hCv
      subst heq
      intro _ _ _ _ hs hα hτ hfn hfv hok hw ha hne
      have hV := hW.substDeclM hfv .regular hs hα
        (VarHyp.ofTF (m := .regular) trivial hτ hfn) hok hw ha hne
      simp only [Ty.substDecl] at hV ⊢
      cases hV with
      | covariant h => exact .covariant (.fnPtr rfl rfl h)
      | contravariant h => exact .contravariant (.fnPtr rfl rfl h)
      | invariant h₁ h₂ => exact .invariant (.fnPtr rfl rfl h₁) (.fnPtr rfl rfl h₂)
  | @resBorrow _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' _ _ ihp ihf =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hw ha hne
    rw [Ty.WellFormed.resBorrow_iff] at hw
    simp only [Ty.noEmptyLifetime] at hne
    simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
    exact SubtypeVTF.resBorrowV (hℓ.lftComp hα) (hℓ'.lftComp hα)
      (ihp hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.resBorrowPromised rfl ha)) hok
        hw.2.1 ha.1 hne.2.2.1)
      (ihf hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.resBorrowFuture rfl ha)) hok
        hw.2.2.1 ha.2 hne.2.2.2)
      (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ _ _ _ _
      simp only [Ty.substDecl]
      exact SubtypeVTF.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ _
      rw [Ty.WellFormed.bot_iff] at hwfτ
      simp only [Ty.substDecl]
      exact SubtypeVTF.botV (Ty.compat_substDecl hok.toSubstWfOk hwfτ.toLayout.toBound)
        (hok.wfInst hwfτ) (hok.wfInst' hwfτ)
  | @var _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      intro _ _ _ _ _ _ hτ _ _ _ _ _ _
      simp only [Ty.substDecl]
      exact SubtypeVTF.of_le hle (hτ i hi)
  | @tuple _ _ _ vs heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
      rw [Ty.WellFormed.tuple_iff] at hwfτ
      simp only [Ty.ArityOk] at haτ
      simp only [Ty.noEmptyLifetime] at hne
      simp only [Ty.substDecl]
      refine SubtypeVTF.tupleV (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.tuple rfl hi' ha)) hok
        (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi') (hne _ (List.getElem_mem hi'))
  | @box _ _ _ v₀ heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
      simp only [Ty.substDecl]
      rw [Ty.WellFormed.box_iff] at hwfτ
      simp only [Ty.noEmptyLifetime] at hne
      exact SubtypeVTF.boxV (ih hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.box rfl ha)) hok
        hwfτ haτ hne)
  | @mutBorrow _ _ _ ℓ τ_p τ_c heq hℓ _ _ ihp ihc =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
    simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
    rw [Ty.WellFormed.mutBorrow_iff] at hwfτ
    simp only [Ty.noEmptyLifetime] at hne
    exact SubtypeVTF.mutBorrowV (hℓ.lftComp hα)
      (ihp hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.mutBorrowPromised rfl ha)) hok
        hwfτ.2.1 haτ.1 hne.2.1)
      (ihc hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.mutBorrowCurrent rfl ha)) hok
        hwfτ.2.2.1 haτ.2 hne.2.2)
      (hok.wfInst hwfτ.2.1) (hok.wfInst' hwfτ.2.1)
  | @shrBorrow _ _ _ ℓ τ₀ heq hℓ hwf _ =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
    simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
    rw [Ty.WellFormed.shrBorrow_iff] at hwfτ
    simp only [Ty.noEmptyLifetime] at hne
    exact SubtypeVTF.shrBorrowV (hℓ.lftComp hα)
      (hwf.substDeclM (fun a ha => hfv (Ty.InFnVars.shrBorrow rfl ha)) .shared hs hα
        (VarHyp.ofTF (m := .shared) trivial hτ hfn) hok hwfτ.1 haτ hne.2)
  | @mutLoan _ _ _ ℓ τ₀ heq hℓ _ ih =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
    simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
    rw [Ty.WellFormed.mutLoan_iff] at hwfτ
    simp only [Ty.noEmptyLifetime] at hne
    exact SubtypeVTF.mutLoanV (hℓ.lftComp hα)
      (ih hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.mutLoan rfl ha)) hok hwfτ.1 haτ hne.2)
  | @shrLoan _ _ _ ℓ τ₀ heq hℓ _ ih =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
    simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
    rw [Ty.WellFormed.shrLoan_iff] at hwfτ
    simp only [Ty.noEmptyLifetime] at hne
    exact SubtypeVTF.shrLoanV (hℓ.lftComp hα)
      (ih hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.shrLoan rfl ha)) hok hwfτ.1 haτ hne.2)
  | @adt p T_d _ U U_d as ts heq hd _ _ hlftarg hwv ihf =>
      subst heq
      intro αs αs' τs τs' hs hα hτ hfn hfv hok hwfτ haτ hne
      rw [Ty.WellFormed.adt_iff] at hwfτ
      simp only [Ty.ArityOk] at haτ
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨_, _, _, haτ⟩ := haτ
      obtain ⟨_, hwfArgs, hαLC⟩ := hwfτ
      have hfvj : ∀ j (hj : j < ts.length), Ty.fnVars D ts[j] ⊆ T_d.callVars := by
        intro j hj a ha
        by_cases hcj : U_d.varIsCall j = true
        · exact hfv (Ty.InFnVars.adtCall rfl hd hj hcj (Ty.InFnVars.mem_tyvars ha))
        · exact hfv (Ty.InFnVars.adtNotCall rfl hd hj hcj ha)
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine SubtypeVTF.adt hd (by simp) ?_ (by simp) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hlftarg i hi).lftComp hα
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact ihf j hj' hs hα hτ hfn (hfvj j hj') hok
          (hwfArgs ts[j] (List.getElem_mem hj')) (haτ.get j hj') (hne.2 _ (List.getElem_mem hj'))
      · intro j hj hcj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact (hwv j hj').substDeclM (hfvj j hj') .fnptr hs hα
          (VarHyp.fnptrOfTF hfn (fun a ha => hfv
            (Ty.InFnVars.adtCall rfl hd hj' hcj ha))) hok
          (hwfArgs ts[j] (List.getElem_mem hj')) (haτ.get j hj') (hne.2 _ (List.getElem_mem hj'))
      · intro j hj
        simpa only [List.getElem_map] using
          hok.wfInst (αs := αs) (hwfArgs _ (List.getElem_mem (by simpa using hj)))
      · intro j hj
        simpa only [List.getElem_map] using
          hok.wfInst' (αs := αs') (hwfArgs _ (List.getElem_mem (by simpa using hj)))
  | @cons _ _ _ _ _ _ υs heq _ ihf =>
      subst heq
      intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
      rw [Ty.WellFormed.cons_iff] at hwfτ
      simp only [Ty.ArityOk] at haτ
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨U_d, hd, hlend, haτs, haυs⟩ := haτ
      simp only [Ty.substDecl]
      refine SubtypeVTF.consV (by simp) ?_ (by simp) ?_ ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact Ty.compat_substDecl hok.toSubstWfOk
          (hwfτ.1 _ (List.getElem_mem (by simpa using hj))).toLayout.toBound
      · intro k hk
        simp only [List.getElem_map]
        have hk' : k < υs.length := by simpa using hk
        exact ihf k hk' hs hα hτ hfn (fun a ha => hfv (Ty.InFnVars.cons rfl hk' ha)) hok
          (hwfτ.2.2 _ (List.getElem_mem hk'))
          (haυs.get k hk') (hne.2 _ (List.getElem_mem hk'))
      · intro j hj
        simpa only [List.getElem_map] using
          hok.wfInst (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
      · intro j hj
        simpa only [List.getElem_map] using
          hok.wfInst' (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))

/-- Trans-free positional-to-binder bridge, mirror of `TypeDecl.tyArg_bridge`. -/
private theorem TypeDecl.tyArg_bridgeTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Ty} (hlen : τs.length = τs'.length)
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

/-- The positional `fnptr` premises at the `Call` parameters, at the binders. -/
private theorem TypeDecl.tyArg_bridgeFnTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (hcall : ∀ j (hj : j < τs.length), T_d.varIsCall j = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ T_d.callVars →
      SubtypeMV D Δ Γ .fnptr (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
          (.var (T_d.typeVars[j]).name)) := by
  intro j hj hmem
  obtain ⟨j', hj', hname, hc⟩ := hmem
  have hjj : j' = j := by
    have h₀ : (T_d.typeVars.map TyVarBinder.name)[j']'(by simpa using hj') =
        (T_d.typeVars.map TyVarBinder.name)[j]'(by simpa using hj) := by
      simpa only [List.getElem_map] using hname
    exact (List.Nodup.getElem_inj_iff hnd).mp h₀
  subst hjj
  exact TypeDecl.tyArg_bridgeAtM hnd hlen (fun _ => .fnptr) hj (fun hj'' => hcall j' hj'' hc)

/-- **The trans-free declared-field-type transport, positional form.**  Mirror of
    `TypeDecl.fieldTypes_subtype`, built from `WfVariance.substDeclTF`, so it
    stays entirely trans-free. This is what the `Cons-Adt`/`Adt-Struct`
    first-rule cases of `SubtypeTF.trans` compose with their own field IHs. -/
private theorem TypeDecl.fieldTypes_subtypeTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D) (hcallc : T_d.WfCall D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.varIsCall j = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SubtypeTF D Δ Γ ∅ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)) := by
  have hshape : τs.map Ty.shape = τs'.map Ty.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toSubtypeV.toShape
  intro k hk
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] at hk
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨none, [], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D .covariant T_d ((T_d.ctor n).types[k]'hk) :=
    hvar.types (TypeDecl.ctor_mem hn) (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).types[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors.types (TypeDecl.ctor_mem hn) k hk
  exact (hwf.substDeclTF hshape
    (TypeDecl.lftArg_bridge hcons.2.2.2.2.1 hlenα hα)
    (TypeDecl.tyArg_bridgeTF hcons.2.2.2.2.2.1 hlenτ hτ)
    (TypeDecl.tyArg_bridgeFnTF hcons.2.2.2.2.2.1 hlenτ hcall)
    (hcallc.field hctors (TypeDecl.ctor_mem hn) (List.getElem_mem hk))
    (SubstWfOkC.of_positional hok hargs hargs' hcons.2.2.2.2.2.1) hwff
    (Ty.WellFormed.arityOk hwff)
    (hcons.2.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov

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
def tyDTF (T_d : TypeDecl) (τs : List Ty) (j : Nat)
    (hj : j < T_d.typeVars.length) : Ty :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-- Header data relating the two instantiations `(αs, τs)` and `(αs', τs')` of
    `T_d`, trans-free version: the shared `SubstHdr` plus the four directional
    `SubtypeTF` type-argument transports. -/
structure SubstHdrTF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Ty) : Prop where
  shared : SubstHdr D Δ Γ T_d αs αs' τs τs'
  /- The raw type-argument comparison at binder position `j`. -/
  tyV : ∀ j (hj : j < T_d.typeVars.length),
    SubtypeVTF D Δ Γ (T_d.typeVars[j]).variance (tyDTF T_d τs j hj) (tyDTF T_d τs' j hj)
  /- The compositions produce derivations between values closed outside
     their layout annotations, as the forgettability premises need. -/
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Ty}, Ctx.Le Γ Γ' →
      w.Closed → (tyDTF T_d τs' j hj).Closed →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs j hj) →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Ty}, Ctx.Le Γ Γ' →
      w.Closed → (tyDTF T_d τs j hj).Closed →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs' j hj) →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs j hj)
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Ty}, Ctx.Le Γ Γ' →
      (tyDTF T_d τs j hj).Closed → w.Closed →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs' j hj) w →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Ty}, Ctx.Le Γ Γ' →
      (tyDTF T_d τs' j hj).Closed → w.Closed →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs j hj) w →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs' j hj) w
  /- The arguments at the `Call` type variables, by name, compared in the `fnptr`
     mode. -/
  fnN : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ T_d.callVars →
    SubtypeMV D Δ Γ .fnptr (T_d.typeVars[j]).variance (tyDTF T_d τs j hj) (tyDTF T_d τs' j hj)

/-- The header's lifetime comparison at binder position `i`. -/
private theorem SubstHdrTF.lftAt {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  hdr.shared.lftAt hΓ hi hq

/-- The two instantiations of any well-formed declared type are compatible. -/
private theorem SubstHdrTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Ty}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hdr.shared.compat hg

/-- `SubstHdrTF.compat` for a declared well-formed layout (e.g. an annotation). -/
private theorem SubstHdrTF.compatL {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Ty}
    (hg : g.WellFormedLayout D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  Ty.compat_substDecl hdr.shared.wf.toSubstWfOk hg.toBound

/-- Either instantiation of a well-formed declared type is well formed. -/
private theorem SubstHdrTF.wfInst {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Ty}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    (g.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedL D Δ :=
  hdr.shared.wfInst hg

/-- The second instantiation of a well-formed declared type is well formed. -/
private theorem SubstHdrTF.wfInst' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Ty}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    (g.substDecl T_d (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ :=
  hdr.shared.wfInst' hg

/-- The header's own variance transport: the two instantiations of a
    well-varianced declared type are related at the polarity `p`. This is
    `WfVariance.substDeclTF` fed the header premises. -/
private theorem SubstHdrTF.transport {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Ty} (hf : WfDeclTy D p T_d f) :
    SubtypeVTF D Δ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hf.variance.substDeclTF hdr.shared.shape
    (fun l hl => (hdr.shared.lft l hl).mono hΓ)
    (fun j hj => (hdr.tyV j hj).mono hΓ)
    (fun j hj hm => (hdr.fnN j hj hm).ctxLe_fnptr hΓ)
    (fun a ha => hf.fnv a ha) hdr.shared.wf hf.wf hf.arity hf.noEmpty

/-- The `f = .var a` case of the transport: no recursion, the composed header
    hypotheses are exactly the four statements. -/
private theorem SubstHdrTF.varTrans {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D p T_d (.var a))
    {Α : LftSet} {v w : Ty} (d : SubtypeTF D Δ Γ' Α v w) :
    (.covariant ≤ p → w = (Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       v.Closed → ((Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
       SubtypeTF D Δ Γ' Α v ((Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
    (.contravariant ≤ p → w = (Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       v.Closed → ((Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
       SubtypeTF D Δ Γ' Α v ((Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.covariant ≤ p → v = (Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       ((Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
       SubtypeTF D Δ Γ' Α ((Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
    (.contravariant ≤ p → v = (Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       ((Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
       SubtypeTF D Δ Γ' Α ((Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Ty),
          (Ty.var a).substDecl T_d (βs.map LftVar.ofOpt) ρs = tyDTF T_d ρs i hi := by
        intro _ _
        simp only [Ty.substDecl, tyDTF, hname]
      simp only [hsub]
      exact ⟨fun hp he hl hl' => hdr.post i hi (Variance.le_trans hp hle) hΓ hl hl' (he ▸ d),
        fun hp he hl hl' => hdr.postRev i hi (Variance.le_trans hp hle) hΓ hl hl' (he ▸ d),
        fun hp he hl hl' => hdr.pre i hi (Variance.le_trans hp hle) hΓ hl hl' (he ▸ d),
        fun hp he hl hl' => hdr.preRev i hi (Variance.le_trans hp hle) hΓ hl hl' (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

/-- **Building the trans-free header from positional premises**, mirror of
    `SubstHdr.ofPositional`: the four directional transports are supplied at the
    argument positions and lifted to binder positions; out-of-range positions
    receive `.var` on both sides where all four transports are the identity. -/
private theorem SubstHdrTF.ofPositional {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (shared : SubstHdr D Δ Γ T_d αs αs' τs τs')
    (hlenτ : τs.length = τs'.length)
    (htyV : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hpost : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Ty}, Ctx.Le Γ Γ' →
        w.Closed → (τs'[j]'(by omega)).Closed →
        SubtypeTF D Δ Γ' Α w τs[j] → SubtypeTF D Δ Γ' Α w (τs'[j]'(by omega)))
    (hpostRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Ty}, Ctx.Le Γ Γ' →
        w.Closed → τs[j].Closed →
        SubtypeTF D Δ Γ' Α w (τs'[j]'(by omega)) → SubtypeTF D Δ Γ' Α w τs[j])
    (hpre : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Ty}, Ctx.Le Γ Γ' →
        τs[j].Closed → w.Closed →
        SubtypeTF D Δ Γ' Α (τs'[j]'(by omega)) w → SubtypeTF D Δ Γ' Α τs[j] w)
    (hpreRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Ty}, Ctx.Le Γ Γ' →
        (τs'[j]'(by omega)).Closed → w.Closed →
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
  refine ⟨shared, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1, (hin j hj hlt).2, hvar j hj hlt]
      exact htyV j hlt
    · rw [← hout j hj hlt]
      exact SubtypeVTF.refl_self
  · intro j hj hp Γ' Α w hΓ hl hl' h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).2] at hl'
      rw [(hin j hj hlt).1] at h
      exact hpost j hlt ((hvar j hj hlt) ▸ hp) hΓ hl hl' h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ hl hl' h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).1] at hl'
      rw [(hin j hj hlt).2] at h
      exact hpostRev j hlt ((hvar j hj hlt) ▸ hp) hΓ hl hl' h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ hl hl' h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).1] at hl
      rw [(hin j hj hlt).2] at h
      exact hpre j hlt ((hvar j hj hlt) ▸ hp) hΓ hl hl' h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ hl hl' h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).2] at hl
      rw [(hin j hj hlt).1] at h
      exact hpreRev j hlt ((hvar j hj hlt) ▸ hp) hΓ hl hl' h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hmem
    obtain ⟨j', hj', hname, hc⟩ := hmem
    have hjj : j' = j := by
      have h₀ : (T_d.typeVars.map TyVarBinder.name)[j']'(by simpa using hj') =
          (T_d.typeVars.map TyVarBinder.name)[j]'(by simpa using hj) := by
        simpa only [List.getElem_map] using hname
      exact (List.Nodup.getElem_inj_iff hndt).mp h₀
    subst hjj
    exact shared.fn j' hj hc (Ctx.Le.refl _)

private def tfCounterDecl : TypeDecl :=
  { TypeDecl.default with
    name := "Empty"
    lifetimes := [⟨⟨"a"⟩, .covariant⟩]
    constructors := [⟨none, [], []⟩] }

private def tfCounterCtx : DeclCtx :=
  { DeclCtx.empty with
    types := [tfCounterDecl] }

private def tfCounterLfts : LftCtx :=
  { live := {⟨"a"⟩}
    frozen := ∅
    constraints := ∅
    frozenLive := by simp
    liveValid := by simp }

private theorem tfCounterCtx_wellFormed : tfCounterCtx.WellFormed := by
  simp [tfCounterCtx, DeclCtx.WellFormed, DeclCtx.empty, tfCounterDecl, TypeDecl.default,
    TypeDecl.WellFormed, TypeDecl.Consistent, TypeDecl.WellFormedCtors,
    TypeDecl.WfVarianceCond, TypeDecl.WfMoveable, TypeDecl.WfCopyable, TypeDecl.WfCall,
    TypeDecl.WfForgettable, TypeDecl.ctor]
  exact ⟨.cons rfl (fun k hk => absurd hk (by simp)), by simp [TypeDecl.WfExists, TypeDecl.ctor]⟩

private theorem symbolicCutRegression {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} :
    tfCounterCtx.WellFormed ∧
    (Ty.symbolic ⟨0⟩ (.val (.bool true))).WellFormed tfCounterCtx Δ ∧
    SubtypeTFHeight tfCounterCtx Δ 2 Γ Α
      (.symbolic ⟨0⟩ (.val (.bool true))) (.symbolic ⟨0⟩ .bool) ∧
    SubtypeTFHeight tfCounterCtx Δ 1 Γ Α (.symbolic ⟨0⟩ .bool) (.lit .bool) ∧
    SubtypeTF tfCounterCtx Δ Γ Α
      (.symbolic ⟨0⟩ (.val (.bool true))) (.lit .bool) := by
  exact ⟨tfCounterCtx_wellFormed, by simp,
    .symbolicSubtype rfl rfl (.literalValue rfl rfl),
    .symbolicElim rfl rfl, symbolicNormalizationRegression.2.2.2⟩

private theorem tfCounterSource_wellFormed {Δ : TyVarCtx} :
    (Ty.adt "Empty" [none] []).WellFormed tfCounterCtx Δ := by
  apply Ty.WellFormed.adt_iff.mpr
  exact ⟨⟨tfCounterDecl, rfl, rfl, rfl⟩, by simp⟩

private theorem tfCounterUnfold {Δ : TyVarCtx} :
    SubtypeTF tfCounterCtx Δ tfCounterLfts ∅
      (.adt "Empty" [none] []) (.cons "Empty" 0 [] []) := by
  refine .adtStruct (T_d := tfCounterDecl) (τf := []) (αs := [none])
    rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl ?_ (fun _ hj => by simp at hj)
    (fun _ hj => by simp at hj)
  · intro j hj
    simp at hj
  · intro k hk
    simp at hk

private theorem tfCounterFold {Δ : TyVarCtx} :
    SubtypeTF tfCounterCtx Δ tfCounterLfts ∅
      (.cons "Empty" 0 [] []) (.adt "Empty" [some (.free ⟨"a"⟩)] []) := by
  refine .consAdt (T_d := tfCounterDecl) (τf := []) (αs' := [some ⟨"a"⟩])
    rfl rfl rfl rfl rfl rfl ?_ (fun _ hj => by simp at hj) (by decide) rfl rfl rfl ?_
  · intro j hj
    simp at hj
  · intro k hk
    simp at hk

/- This empty structure refuted normalization for the former literal no-Trans
   mirror. Its unused lifetime can change along an unfold/refold round trip.
   The enriched relation now represents that route directly. -/
private theorem tfStructureNormalForm {Δ : TyVarCtx} :
    SubtypeTF tfCounterCtx Δ tfCounterLfts ∅
      (.adt "Empty" [none] []) (.adt "Empty" [some (.free ⟨"a"⟩)] []) := by
  refine .adtStructAdt (T_d := tfCounterDecl) (αs := [none]) (αs' := [some ⟨"a"⟩])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ (fun _ hj => by simp at hj) ?_
    (fun _ hj => by simp at hj)
  · intro j hj
    simp at hj
  · intro k hk
    simp [TypeDecl.fieldTypes_eq_substDecl, TypeDecl.ctor, tfCounterDecl] at hk

private theorem tfStructureRegression {Δ : TyVarCtx} :
    tfCounterCtx.WellFormed ∧
    (Ty.adt "Empty" [none] []).WellFormed tfCounterCtx Δ ∧
    Subtype tfCounterCtx Δ tfCounterLfts ∅
      (.adt "Empty" [none] []) (.adt "Empty" [some (.free ⟨"a"⟩)] []) ∧
    SubtypeTF tfCounterCtx Δ tfCounterLfts ∅
      (.adt "Empty" [none] []) (.adt "Empty" [some (.free ⟨"a"⟩)] []) :=
  ⟨tfCounterCtx_wellFormed, tfCounterSource_wellFormed,
    SubtypeM.trans tfCounterUnfold.toSubtype tfCounterFold.toSubtype, tfStructureNormalForm⟩

/-- A field type of an instantiated declared ADT is closed outside its layout
    annotations when the instantiated ADT is. -/
theorem TypeDecl.fieldType_substDecl_lcv {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {U : String} {U_d : TypeDecl} {n : Nat}
    {cs : List (Option Lifetime)} {gs : List Ty}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl U U_d) (hgl : U_d.typeVars.length ≤ gs.length)
    (h : ((Ty.adt U (cs.map LftVar.ofOpt) gs).substDecl T_d (αs.map LftVar.ofOpt) τs).LCv [])
    (k : Nat) (hk : k < (U_d.fieldTypes n cs gs).length) :
    (((U_d.fieldTypes n cs gs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs).LCv [] := by
  have he := congrArg (·[k]?) (TypeDecl.fieldTypes_substDecl (T_d := T_d) (αs := αs) (τs := τs)
    (n := n) (βs := cs) hD hd hgl)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at he
  simp only [Ty.substDecl, Ty.LCv, Tys.LCv_iff] at h
  have hk' : k < (U_d.fieldTypes n (cs.map (fun b => b.bind (T_d.lftArg αs)))
      (gs.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs))).length := by
    simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
  rw [List.getElem?_eq_getElem hk', Option.some.injEq] at he
  rw [he]
  exact TypeDecl.fieldTypes_LCv hD hd (Tys.LCv_iff.mpr h.2) k hk'

/-- Instantiating a declared lifetime with free arguments yields a free
    lifetime (in the coerced form of the rule metavariables). -/
theorem TypeDecl.lftArg_map_ofOpt (T_d : TypeDecl) (αs : List (Option Lifetime))
    (x : Lifetime) :
    T_d.lftArg (αs.map LftVar.ofOpt) x =
      (T_d.lftArg αs x >>= fun β => pure (LftVar.free β)) := by
  rw [LftVar.monadLift_eq_ofOpt]
  exact (TypeDecl.lftArg_map rfl).symm

theorem LftVar.monadLift_some (x : Lifetime) :
    (some x >>= fun a => pure (LftVar.free a)) = some (LftVar.free x) := rfl

/-- A reservation guard survives strengthening its promise. -/
theorem Forgettable.guardPre {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p p' e : Ty} (hg : Forgettable D Δ Γ ∅ false (.mutBorrow none p' e))
    (hp : Subtype D Δ Γ ∅ p' p) :
    Forgettable D Δ Γ ∅ false (.mutBorrow none p e) :=
  .subtype (.mutBorrow (α := none) (β := none) rfl rfl (LftLe.refl) hp (.refl)) hg

theorem WfVariance.staticHead {D : DeclCtx} {p : Variance}
    {T_d : TypeDecl} {f : Ty} (h : WfVariance D p T_d f) :
    match f with
    | .symbolic _ _ => False
    | .ifThenElse _ _ _ => False
    | .variants _ _ _ => False
    | _ => True := by
  cases h with
  | lit he => subst he; trivial
  | var hi he hname hle => subst he; trivial
  | tuple he hfields => subst he; trivial
  | mutBorrow he _ _ _ => subst he; trivial
  | shrBorrow he _ _ => subst he; trivial
  | mutLoan he _ _ => subst he; trivial
  | resBorrow he _ _ _ _ => subst he; trivial
  | resLoan he _ _ _ _ _ => subst he; trivial
  | shrLoan he _ _ => subst he; trivial
  | box he hc => subst he; trivial
  | adt he hd hlenα hlft hlenτ hargs => subst he; trivial
  | cons he hfields => subst he; trivial
  | fnPtr he _ _ => subst he; trivial
  | bot he => subst he; trivial

/-- A field of a variant of a closed set of variants is closed. -/
theorem Ty.Closed.variants_field {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} (h : (Ty.variants T τs V).Closed) {n : Nat} {υs : List Ty}
    (hn : Variants.lookup V n = some υs) {k : Nat} (hk : k < υs.length) : υs[k].Closed :=
  Variants.LC_iff.mp h.2 υs (Variants.lookup_mem hn) _ (List.getElem_mem hk)

private theorem SubtypeVTF.fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {a b : Ty} (h : SubtypeVTF D Δ Γ q a b) (hq : Variance.covariant ≤ q) :
    Subtype D Δ Γ ∅ a b := by
  cases h with
  | covariant h₀ => exact h₀.toSubtype
  | contravariant _ => exact absurd hq Variance.covariant_not_le_contravariant
  | invariant h₀ _ => exact h₀.toSubtype

private theorem SubtypeVTF.bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {a b : Ty} (h : SubtypeVTF D Δ Γ q a b) (hq : Variance.contravariant ≤ q) :
    Subtype D Δ Γ ∅ b a := by
  cases h with
  | covariant _ => exact absurd hq Variance.contravariant_not_le_covariant
  | contravariant h₀ => exact h₀.toSubtype
  | invariant _ h₁ => exact h₁.toSubtype

/-- The Cons-Adt premise (well-formed arguments) on the arguments of a well-formed ADT. -/
theorem Ty.WellFormed.consAdtArgs {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Ty}
    (hw : (Ty.adt T αs τs).WellFormed D Δ) :
    ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ := by
  obtain ⟨-, hτs, -⟩ := Ty.WellFormed.adt_iff.mp hw
  exact fun j hj => hτs _ (List.getElem_mem hj)

/-- An ADT at the declared arity whose arguments satisfy the Cons-Adt premise is well
    formed. -/
theorem Ty.WellFormed.adt_of_consAdtArgs {D : DeclCtx} {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d) (hlenα : αs.length = T_d.lifetimes.length)
    (hlenτ : T_d.typeVars.length = τs.length)
    (hwf : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ) :
    (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ := by
  refine Ty.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, by simp only [List.length_map, hlenα],
    hlenτ⟩, fun τ hτ => ?_, fun _ hα => LftVar.closed_of_mem_map_ofOpt hα⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
  exact hwf j hj

/-- The Cons-Adt premise of an instance `U<…, gs>[βs, σs]` of a declared type, transported
    to another instance `U<…, gs>[βs', σs']` along a well-formedness transport between the
    two instances. -/
theorem Ty.adtSubstDecl_consAdtArgs {D : DeclCtx} {Δ : TyVarCtx}
    {T_d : TypeDecl} {U : String} {U_d : TypeDecl} {cs : List (Option Lifetime)}
    {gs : List Ty} (hd : D.HasTypeDecl U U_d) (hlenc : cs.length = U_d.lifetimes.length)
    (hlenτ : gs.length = U_d.typeVars.length)
    {βs βs' : List (Option Lifetime)} {σs σs' : List Ty}
    (htr : ((Ty.adt U (cs.map LftVar.ofOpt) gs).substDecl T_d (βs.map LftVar.ofOpt)
        σs).WellFormed D Δ →
      ((Ty.adt U (cs.map LftVar.ofOpt) gs).substDecl T_d (βs'.map LftVar.ofOpt)
        σs').WellFormed D Δ)
    (hwf : ∀ j (hj : j < (gs.map (Ty.substDecl T_d (βs.map LftVar.ofOpt) σs)).length),
      Ty.WellFormed D Δ (gs.map (Ty.substDecl T_d (βs.map LftVar.ofOpt) σs))[j]) :
    ∀ j (hj : j < (gs.map (Ty.substDecl T_d (βs'.map LftVar.ofOpt) σs')).length),
      Ty.WellFormed D Δ (gs.map (Ty.substDecl T_d (βs'.map LftVar.ofOpt) σs'))[j] := by
  have hsrc : ((Ty.adt U (cs.map LftVar.ofOpt) gs).substDecl T_d (βs.map LftVar.ofOpt)
      σs).WellFormed D Δ := by
    simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
    exact Ty.WellFormed.adt_of_consAdtArgs hd
      (by simpa only [List.length_map] using hlenc)
      (by simpa only [List.length_map] using hlenτ.symm) hwf
  have htgt := htr hsrc
  simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at htgt
  exact Ty.WellFormed.consAdtArgs htgt

/-- The Cons-Adt premise of an ADT instance `U<…, gs>` of a declared type, transported
    from one header instantiation to the other along the header's variance transport
    (`dir = true`: from `(αs, τs)` to `(αs', τs')`, at a covariant polarity; `dir = false`:
    backwards, at a contravariant one). The transport only gives a subtyping, so this goes
    through the forward preservation `Subtype.wf_fwd` along the direction of the
    transport. -/
private theorem SubstHdrTF.consAdtArgs {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' : LftCtx} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ') {p : Variance}
    {U : String} {U_d : TypeDecl} {cs : List (Option Lifetime)} {gs : List Ty}
    (hf : WfDeclTy D p T_d (.adt U (cs.map LftVar.ofOpt) gs))
    (hd : D.HasTypeDecl U U_d) (dir : Bool)
    (hp : (if dir then Variance.covariant else Variance.contravariant) ≤ p)
    (hwf : ∀ j (hj : j < (gs.map (Ty.substDecl T_d
        ((if dir then αs else αs').map LftVar.ofOpt) (if dir then τs else τs'))).length),
      Ty.WellFormed D Δ (gs.map (Ty.substDecl T_d
        ((if dir then αs else αs').map LftVar.ofOpt) (if dir then τs else τs')))[j]) :
    ∀ j (hj : j < (gs.map (Ty.substDecl T_d
        ((if dir then αs' else αs).map LftVar.ofOpt) (if dir then τs' else τs))).length),
      Ty.WellFormed D Δ (gs.map (Ty.substDecl T_d
        ((if dir then αs' else αs).map LftVar.ofOpt) (if dir then τs' else τs)))[j] := by
  obtain ⟨hlenc, -, hlenτ, -⟩ := hf.adt_inv hd
  have hsrc : ∀ (βs : List (Option Lifetime)) (σs : List Ty),
      (∀ j (hj : j < (gs.map (Ty.substDecl T_d (βs.map LftVar.ofOpt) σs)).length),
        Ty.WellFormed D Δ (gs.map (Ty.substDecl T_d (βs.map LftVar.ofOpt) σs))[j]) →
      ((Ty.adt U (cs.map LftVar.ofOpt) gs).substDecl T_d (βs.map LftVar.ofOpt) σs).WellFormed
        D Δ := by
    intro βs σs hw
    simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
    exact Ty.WellFormed.adt_of_consAdtArgs hd
      (by simpa only [List.length_map] using hlenc)
      (by simpa only [List.length_map] using hlenτ.symm) hw
  have htgt : ∀ (βs : List (Option Lifetime)) (σs : List Ty),
      ((Ty.adt U (cs.map LftVar.ofOpt) gs).substDecl T_d (βs.map LftVar.ofOpt) σs).WellFormed
        D Δ →
      (∀ j (hj : j < (gs.map (Ty.substDecl T_d (βs.map LftVar.ofOpt) σs)).length),
        Ty.WellFormed D Δ (gs.map (Ty.substDecl T_d (βs.map LftVar.ofOpt) σs))[j]) := by
    intro βs σs hw
    simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at hw
    exact Ty.WellFormed.consAdtArgs hw
  have htr := hdr.transport hΓ hf
  cases dir with
  | true =>
      exact htgt _ _ ((htr.fwd hp).wf_fwd hD (hsrc _ _ hwf))
  | false =>
      exact htgt _ _ ((htr.bwd hp).wf_fwd hD (hsrc _ _ hwf))

/-- Transitivity of the variance-indexed comparison, in every mode. -/
private theorem SubtypeMV.transTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {q : Variance} {a b c : Ty}
    (h₁ : SubtypeMV D Δ Γ m q a b) (h₂ : SubtypeMV D Δ Γ m q b c) :
    SubtypeMV D Δ Γ m q a c := by
  cases h₁ with
  | covariant h₁ =>
      cases h₂ with
      | covariant h₂ => exact .covariant (SubtypeM.trans h₁ h₂)
  | contravariant h₁ =>
      cases h₂ with
      | contravariant h₂ => exact .contravariant (SubtypeM.trans h₂ h₁)
  | invariant h₁ h₁' =>
      cases h₂ with
      | invariant h₂ h₂' => exact .invariant (SubtypeM.trans h₁ h₂) (SubtypeM.trans h₂' h₁')

/-- The header's variance transport in the `fnptr` mode, at a declared type all of whose
    type variables are `Call`-marked. -/
private theorem SubstHdrTF.transportFn {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Ty} (hf : WfDeclTy D p T_d f)
    (hX : ∀ a ∈ f.typeVars, a ∈ T_d.callVars) :
    SubtypeMV D Δ Γ' .fnptr p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hf.variance.substDeclM (fun a ha => hX a (Ty.InFnVars.mem_tyvars ha)) .fnptr
    hdr.shared.shape (fun l hl => (hdr.shared.lft l hl).mono hΓ)
    (VarHyp.fnptrOfTF (fun j hj hm => (hdr.fnN j hj hm).ctxLe_fnptr hΓ) hX)
    hdr.shared.wf hf.wf hf.arity hf.noEmpty

/-- `SubstHdrTF.transportFn` at a `Call` argument of a declared ADT type. -/
private theorem SubstHdrTF.adtArgFn {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {U : String} {U_d : TypeDecl} {cs : List (Option Lifetime)}
    {gs : List Ty} (hf : WfDeclTy D p T_d (.adt U (cs.map LftVar.ofOpt) gs))
    (hd : D.HasTypeDecl U U_d) {j : Nat} (hj : j < gs.length)
    (hcj : U_d.varIsCall j = true) :
    SubtypeMV D Δ Γ' .fnptr (p.compose (U_d.tyVarVariance j))
      (gs[j].substDecl T_d (αs.map LftVar.ofOpt) τs)
      (gs[j].substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hdr.transportFn hΓ ((hf.adt_inv hd).2.2.2 j hj)
    (fun a ha => hf.fnv a (Ty.InFnVars.adtCall rfl hd hj hcj ha))

private theorem SubtypeTF.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {Α : LftSet} {v₀ w₀ : Ty} (d : SubtypeTF D Δ Γ₀ Α v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Ty}, WfDeclTy D p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         v₀.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
         SubtypeTF D Δ Γ₀ Α v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         v₀.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
         SubtypeTF D Δ Γ₀ Α v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w₀.Closed →
         SubtypeTF D Δ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w₀.Closed →
         SubtypeTF D Δ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀) := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ' Α v w _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Ty}, WfDeclTy D p T_d f →
        (.covariant ≤ p → w = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
           SubtypeTF D Δ Γ' Α v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
        (.contravariant ≤ p → w = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
           SubtypeTF D Δ Γ' Α v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (.covariant ≤ p → v = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
           SubtypeTF D Δ Γ' Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
        (.contravariant ≤ p → v = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
           SubtypeTF D Δ Γ' Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w))
    (motive_2 := fun Γ' q a b _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Ty}, WfDeclTy D p T_d f →
        (q ≤ p → b = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           a.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
           SubtypeVTF D Δ Γ' q a (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
        (q.reverse ≤ p → b = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           a.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
           SubtypeVTF D Δ Γ' q a (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (q ≤ p → a = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → b.Closed →
           SubtypeVTF D Δ Γ' q (f.substDecl T_d (αs.map LftVar.ofOpt) τs) b) ∧
        (q.reverse ≤ p → a = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → b.Closed →
           SubtypeVTF D Δ Γ' q (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') b))
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants
    ?variantsStruct ?variantsCons ?covariant ?contravariant ?invariant d
  case fnPtr =>
      intro Γ' Α v w _ _ _ _ _ _ _ _ he₀ he₁ h hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α v w := .fnPtr he₀ he₁ h
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | fnPtr m C fs f₀ =>
          have tr := hdr.transport hΓ hf
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · simp only [Ty.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (SubtypeM.trans h (tr.fwd hp))
          · simp only [Ty.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (SubtypeM.trans h (tr.bwd hp))
          · simp only [Ty.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (SubtypeM.trans (tr.fwd hp) h)
          · simp only [Ty.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (SubtypeM.trans (tr.bwd hp) h)
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | variants _ _ _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case symbolicLeft =>
      intro Γ' Α v w s l he hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α v w := .symbolicLeft he hs
      refine ⟨fun hp hw hlv hlw => .symbolicLeft he ((ih hΓ hf).1 hp hw (by lcv_close) (by
          lcv_close)),
        fun hp hw hlv hlw => .symbolicLeft he ((ih hΓ hf).2.1 hp hw (by lcv_close) (by lcv_close)),
            ?_⟩
      subst he
      cases f with
      | var a => exact (hdr.varTrans hΓ hf d).2.2
      | symbolic s' l' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ | variants _ _ _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case literalValue =>
      intro Γ' Α v w lit he₀ he₁ hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α v w := .literalValue he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | lit l =>
          simp only [Ty.substDecl]
          exact ⟨fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d,
            fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d⟩
      | symbolic s l => exact hf.variance.staticHead.elim
      | ifThenElse s f₀ f₁ => exact hf.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ | variants _ _ _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Ty.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case symbolicElim =>
      intro Γ' Α v w s l he₀ he₁ hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α v w := .symbolicElim he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | lit l' =>
          simp only [Ty.substDecl]
          exact ⟨fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d,
            (fun _ he => by cases he), (fun _ he => by cases he)⟩
      | symbolic s' l' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ | variants _ _ _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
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
      | bot _ | fnPtr _ _ | variants _ _ _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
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
      | bot _ | fnPtr _ _ | variants _ _ _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case resLoanLeft =>
      intro Γ' Α₀ v w α β τp τc τf e he hpc₀ hcf₀ hsub hce hguard hs hwp ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resLoanLeft he hpc₀ hcf₀ hsub hce hguard hs hwp
      subst he
      have hpre :
          (.covariant ≤ p → Ty.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
            SubtypeTF D Δ Γ' Α₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
          (.contravariant ≤ p → Ty.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
            SubtypeTF D Δ Γ' Α₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
            have hml : WfDeclTy D p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (LftVariance.some_iff_old.mpr (Or.inr ⟨j, hj, rfl, hqβ⟩)) hgf.variance,
                Ty.WellFormed.mutLoan_iff.mpr ⟨hgf.wf, by simp⟩,
                by simp only [Ty.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty⟩,
                fun x hx => by
                  simp only [Ty.lifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.lftScoped x),
                fun a ha => hgf.fnv a ha.mutLoan_inv⟩
            have hpc := (Ty.WellFormed.resLoan_iff.mp hf.wf).1
            have hcf := hpc.symm.trans (Ty.WellFormed.resLoan_iff.mp hf.wf).2.1
            constructor
            · intro hp he hlv hlw
              simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              have hcv := ((hdr.transport hΓ hgc).toSubtypeV.of_le hp).out_cov
              have hpv := ((hdr.transport hΓ hgp).toSubtypeV.of_le
                (Variance.reverse_le_reverse hp)).out_contra
              apply SubtypeTF.resLoanLeft rfl
                (hdr.shared.wf.compatSub₀ hpc hgp.wf hgc.wf) (hdr.shared.wf.compatSub₀ hcf hgc.wf hgf.wf)
                (Subtype.trans hcv.of_empty_alpha (hsub.retarget_alpha
                  (AlphaRetarget.filterLe_le (hdr.lftAt hΓ hi (Variance.le_trans hp hqα)))))
                ((hcv.toCompatRec hD (hdr.wfInst hgc.wf)).trans hce)
              · exact hguard.guardPre hpv
              · simpa only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).2.2.1 hp (by simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
              · exact hdr.shared.wf.wfInst hgp.wf
            · intro hp he hlv hlw
              simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              have hcv := ((hdr.transport hΓ hgc).toSubtypeV.of_le hp).out_contra
              have hpv := ((hdr.transport hΓ hgp).toSubtypeV.of_le
                (Variance.reverse_le_reverse hp)).out_cov
              apply SubtypeTF.resLoanLeft rfl
                ((by first | exact hdr.shared.wf.compatSub₀ hpc hgp.wf hgc.wf | exact hdr.shared.wf.compatSub₁ hpc hgp.wf hgc.wf)) ((by first | exact hdr.shared.wf.compatSub₀ hcf hgc.wf hgf.wf | exact hdr.shared.wf.compatSub₁ hcf hgc.wf hgf.wf))
                (Subtype.trans hcv.of_empty_alpha (hsub.retarget_alpha
                  (AlphaRetarget.filterLe_le (hdr.lftAt hΓ hi (Variance.le_trans hp hqα)))))
                ((hcv.toCompatRec hD (hdr.wfInst' hgc.wf)).trans hce)
              · exact hguard.guardPre hpv
              · simpa only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).2.2.2 hp (by simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
              · exact hdr.shared.wf.wfInst' hgp.wf
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).1 hp he
          (by lcv_close) (by lcv_close)) hwp,
        fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).2.1 hp he
            (by lcv_close) (by lcv_close)) hwp, hpre⟩
  case resBorrowLeft =>
      intro Γ' Α₀ v w α β τp τf he hd hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resBorrowLeft he hd hs
      subst he
      have hpre :
          (.covariant ≤ p → Ty.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
            SubtypeTF D Δ Γ' Α₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
          (.contravariant ≤ p → Ty.resBorrow α τp β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
            SubtypeTF D Δ Γ' Α₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
            have hw := Ty.WellFormed.resBorrow_iff.mp hf.wf
            have hmb : WfDeclTy D p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (LftVariance.some_iff_old.mpr (Or.inr ⟨j, hj, rfl, hqβ⟩)) hgf.variance hgp.variance,
                Ty.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.wf, hgp.wf, by simp⟩,
                by simp only [Ty.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty, hgp.noEmpty⟩,
                fun x hx => by
                  simp only [Ty.lifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.lftScoped x hx
                  · exact hgp.lftScoped x hx,
                fun a ha => ha.mutBorrow_inv.elim (hgf.fnv a) (hgp.fnv a)⟩
            constructor
            · intro hp he hlv hlw
              simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeTF.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hmb).2.2.1 hp (by simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
            · intro hp he hlv hlw
              simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeTF.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hmb).2.2.2 hp (by simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resBorrowLeft rfl hd ((ih hΓ hf).1 hp he (by lcv_close) (by
          lcv_close)),
        fun hp he hlv hlw => .resBorrowLeft rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by
            lcv_close)), hpre⟩
  case resLoanRight =>
      intro Γ' Α₀ v w α β τp τc τf he hd hpc hcf hs hwp hwc ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resLoanRight he hd hpc hcf hs hwp hwc
      subst he
      have hpost :
          (.covariant ≤ p → Ty.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            SubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Ty.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            SubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
            have hml : WfDeclTy D p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (LftVariance.some_iff_old.mpr (Or.inr ⟨j, hj, rfl, hqβ⟩)) hgf.variance,
                Ty.WellFormed.mutLoan_iff.mpr ⟨hgf.wf, by simp⟩,
                by simp only [Ty.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty⟩,
                fun x hx => by
                  simp only [Ty.lifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.lftScoped x),
                fun a ha => hgf.fnv a ha.mutLoan_inv⟩
            have hw := Ty.WellFormed.resLoan_iff.mp hf.wf
            constructor
            · intro hp he hlv hlw
              simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeTF.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact (by first | exact hdr.shared.wf.compatSub₀ hw.1 hgp.wf hgc.wf | exact hdr.shared.wf.compatSub₁ hw.1 hgp.wf hgc.wf)
              · exact (by first | exact hdr.shared.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.wf hgf.wf | exact hdr.shared.wf.compatSub₁ (hw.1.symm.trans hw.2.1) hgc.wf hgf.wf)
              · simpa only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).1 hp (by simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
              · exact hdr.shared.wf.wfInst' hgp.wf
              · exact hdr.shared.wf.wfInst' hgc.wf
            · intro hp he hlv hlw
              simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeTF.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact hdr.shared.wf.compatSub₀ hw.1 hgp.wf hgc.wf
              · exact hdr.shared.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.wf hgf.wf
              · simpa only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).2.1 hp (by simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_close) (by lcv_close)
              · exact hdr.shared.wf.wfInst hgp.wf
              · exact hdr.shared.wf.wfInst hgc.wf
        | var a =>
            exact ⟨fun hp he hl hl' => (hdr.varTrans hΓ hf d).1 hp he hl hl',
              fun hp he hl hl' => (hdr.varTrans hΓ hf d).2.1 hp he hl hl'⟩
        | _ => exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resLoanRight rfl hd hpc hcf ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)) hwp hwc,
        fun hp he hlv hlw => .resLoanRight rfl hd hpc hcf ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close)) hwp hwc⟩
  case resBorrowRight =>
      intro Γ' Α₀ v w α β τp τf he hs hwf ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resBorrowRight he hs hwf
      subst he
      have hpost :
          (.covariant ≤ p → Ty.resBorrow α τp β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            SubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Ty.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            SubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
            have hw := Ty.WellFormed.resBorrow_iff.mp hf.wf
            have hmb : WfDeclTy D p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (LftVariance.some_iff_old.mpr (Or.inr ⟨j, hj, rfl, hqβ⟩)) hgf.variance hgp.variance,
                Ty.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.wf, hgp.wf, by simp⟩,
                by simp only [Ty.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty, hgp.noEmpty⟩,
                fun x hx => by
                  simp only [Ty.lifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.lftScoped x hx
                  · exact hgp.lftScoped x hx,
                fun a ha => ha.mutBorrow_inv.elim (hgf.fnv a) (hgp.fnv a)⟩
            constructor
            · intro hp he hlv hlw
              simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeTF.resBorrowRight rfl
              simpa only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                (ih hΓ hmb).1 hp (by simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
              exact hdr.shared.wf.wfInst' hgf.wf
            · intro hp he hlv hlw
              simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply SubtypeTF.resBorrowRight rfl
              simpa only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                (ih hΓ hmb).2.1 hp (by simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_close) (by lcv_close)
              exact hdr.shared.wf.wfInst hgf.wf
        | var a =>
            exact ⟨fun hp he hl hl' => (hdr.varTrans hΓ hf d).1 hp he hl hl',
              fun hp he hl hl' => (hdr.varTrans hΓ hf d).2.1 hp he hl hl'⟩
        | _ => exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resBorrowRight rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)) hwf,
        fun hp he hlv hlw => .resBorrowRight rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close)) hwf⟩
  case resLoan =>
      intro Γ' Α₀ v w α α' β β' τp τ'p τc τ'c τf τ'f
        he0 he1 hα hβ hp hc hff hwp ihp ihc ihf hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resLoan he0 he1 hα hβ hp hc hff hwp
      subst he0; subst he1
      cases f with
      | resLoan γ gp gc δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
          simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_,
            fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_⟩
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              ((ihc hΓ hgc).1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).1 hpol hef
                  (by lcv_close) (by lcv_close)) (hdr.shared.wf.wfInst' hgp.wf)
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              ((ihc hΓ hgc).2.1 hpol hec (by lcv_close) (by lcv_close)) ((ihf hΓ hgf).2.1 hpol hef
                  (by lcv_close) (by lcv_close)) (hdr.shared.wf.wfInst hgp.wf)
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              (((ihc hΓ hgc).2.2.1 hpol hec (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (ha ▸ hdr.lftAt hΓ hi (Variance.le_trans hpol hqα))))
              ((ihf hΓ hgf).2.2.1 hpol hef (by lcv_close) (by lcv_close)) hwp
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hpol) hep (by lcv_close) (by lcv_close))
              (((ihc hΓ hgc).2.2.2 hpol hec (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (ha ▸ hdr.lftAt hΓ hi (Variance.le_trans hpol hqα))))
              ((ihf hΓ hgf).2.2.2 hpol hef (by lcv_close) (by lcv_close)) hwp
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Ty.substDecl] at he,
          fun _ he => by simp [Ty.substDecl] at he,
          fun _ he => by simp [Ty.substDecl] at he,
          fun _ he => by simp [Ty.substDecl] at he⟩
  case resBorrow =>
      intro Γ' Α₀ v w α α' β β' τp τ'p τf τ'f
        he0 he1 hα hβ hp hff hwf ihp ihf hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .resBorrow he0 he1 hα hβ hp hff hwf
      subst he0; subst he1
      cases f with
      | resBorrow γ gp δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
          simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_,
            fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_⟩
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.2.2 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
              (hdr.shared.wf.wfInst' hgf.wf)
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 hpol hep (by lcv_close) (by lcv_close))
              ((ihf hΓ hgf).2.2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close))
              (hdr.shared.wf.wfInst hgf.wf)
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              (((ihp hΓ hgp).2.2.1 hpol hep (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hb ▸ hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ))))
              ((ihf hΓ hgf).2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close)) hwf
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              (((ihp hΓ hgp).2.2.2 hpol hep (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hb ▸ hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ))))
              ((ihf hΓ hgf).1 (Variance.reverse_le_reverse hpol) hef (by lcv_close) (by lcv_close)) hwf
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Ty.substDecl] at he,
          fun _ he => by simp [Ty.substDecl] at he,
          fun _ he => by simp [Ty.substDecl] at he,
          fun _ he => by simp [Ty.substDecl] at he⟩
  case refl =>
      intro Γ' Α₀ v w he₀ hΓ p f hf
      subst he₀
      exact ⟨fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha⟩
  case mutBorrow =>
      intro Γ' Α₀ v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur hwp ihp ihc hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutBorrow he0 he1 hle hprom hcur hwp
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
          simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcov hp) (by subst hβ; exact hle))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).1 hp hgce (by lcv_close) (by lcv_close)) (hdr.shared.wf.wfInst' hgp.wf)
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (by subst hβ; exact hle))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              ((ihc hΓ hg).2.1 hp hgce (by lcv_close) (by lcv_close)) (hdr.shared.wf.wfInst hgp.wf)
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (by subst hα; exact hle) (hcov hp))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              (((ihc hΓ hg).2.2.1 hp hgce (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hα ▸ hcov hp))) hwp
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (by subst hα; exact hle) (hcon hp))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hp) hgpe (by lcv_close) (by lcv_close))
              (((ihc hΓ hg).2.2.2 hp hgce (by lcv_close) (by lcv_close)).retarget_alpha
                (AlphaRetarget.filterLe_le (hα ▸ hcon hp))) hwp
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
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
          simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrBorrow rfl rfl (LftLe.trans (hcov hp) (by subst hβ; exact hle)) (hst.1 hp hge)
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrBorrow rfl rfl (LftLe.trans (hcon hp) (by subst hβ; exact hle)) (hst.2.1 hp hge)
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrBorrow rfl rfl (LftLe.trans (by subst hα; exact hle) (hcov hp)) (hst.2.2.1 hp hge)
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrBorrow rfl rfl (LftLe.trans (by subst hα; exact hle) (hcon hp)) (hst.2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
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
          simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .mutLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hfwd hp))
                ((ih hΓ hg).1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .mutLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hbwd hp))
                ((ih hΓ hg).2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoan rfl rfl (LftLe.trans (hfwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoan rfl rfl (LftLe.trans (hbwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.2 hp hge (by lcv_close) (by lcv_close))
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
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
          simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hfwd hp))
              (((ih hΓ hg).1 hp hge (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans (LftLe.reflOld hβ) (hfwd hp)))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hbwd hp))
              (((ih hΓ hg).2.1 hp hge (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans
                  (LftLe.reflOld hβ) (hbwd hp)))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoan rfl rfl (LftLe.trans (hfwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.1 hp hge (by lcv_close) (by lcv_close))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoan rfl rfl (LftLe.trans (hbwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.2 hp hge (by lcv_close) (by lcv_close))
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source keeps its shared loan and
         `Subtype-SharedLoan-Subsumed` is re-applied at the transported source
         lifetime, which is still below the same witness `β? ∈ Α`. -/
      intro Γ' Α₀ v w α β τ τ' he0 he1 hmem hle hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoanSubsumed he0 he1 hmem hle hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).1 hp he (by
          lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).2.1 hp he (by lcv_close)
            (by lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (by subst hα; exact hle))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (by subst hα; exact hle))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
  case box =>
      intro Γ' Α₀ v w τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .box he0 he1 hs
      subst he0; subst he1
      cases f with
      | box g =>
          have hg := hf.box_inv
          simp only [Ty.substDecl]
          exact ⟨fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).1 hp (by injection he) (by lcv_close)
              (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.1 hp (by injection he) (by lcv_close)
                (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.2.1 hp (by injection he) (by lcv_close) (by lcv_close)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.2.2 hp (by injection he) (by lcv_close) (by lcv_close))⟩
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case tuple =>
      intro Γ' Α₀ v w as bs he0 he1 hlen hss ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .tuple he0 he1 hlen hss
      subst he0; subst he1
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · simp only [Ty.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1 hp (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).2.1 hp (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.1 hp
              (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.2 hp
              (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case bot =>
      intro Γ' Α₀ v w τ τb he0 he1 hforget hcompat hwb hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .bot he0 he1 hforget hcompat hwb
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .bot rfl rfl
          (Forgettable.of_subtype
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) ((hdr.compat hf.wf).symm)) hwb,
        fun hp he hlv hlw => .bot rfl rfl
          (Forgettable.of_subtype
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) (hdr.compat hf.wf)) hwb⟩
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Ty.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans ((hdr.compatL (Ty.WellFormed.bot_iff.mp hf.wf).toLayout).symm) (hg ▸ hcompat))
              (hdr.shared.wf.wfInst' (Ty.WellFormed.bot_iff.mp hf.wf))
        | _ => simp [Ty.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | bot g =>
            simp only [Ty.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans (hdr.compatL (Ty.WellFormed.bot_iff.mp hf.wf).toLayout) (hg ▸ hcompat))
              (hdr.shared.wf.wfInst (Ty.WellFormed.bot_iff.mp hf.wf))
        | _ => simp [Ty.substDecl] at he
  case mutBorrowDeadRight =>
      intro Γ' Α₀ v w α τp τc he1 hd hforget hpc hc hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutBorrowDeadRight he1 hd hforget hpc hc
      subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .mutBorrowDeadRight rfl hd
          (Forgettable.of_subtype
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget)) hpc
          (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun hp he hlv hlw => .mutBorrowDeadRight rfl hd
          (Forgettable.of_subtype
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget)) hpc
          (Compat.trans ((hdr.compat hf.wf).symm) (he ▸ hc))⟩
      · intro hp he hlv hlw
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
            have hgp := hf.mutBorrow_inv_promise
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf)
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt,
              LftVar.monadLift_some] at he hcv ⊢
            injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            subst hgpe; subst hgce
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (by subst hα; exact hd) (hdr.lftAt hΓ hi (Variance.le_trans hp hq)))
              hforget
              (Compat.trans ((hdr.compat hgp.wf).symm) (Compat.trans hpc (hdr.compat hg.wf))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
            have hgp := hf.mutBorrow_inv_promise
            have hcv := Compat.trans (he ▸ hc) ((hdr.compat hf.wf).symm)
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt,
              LftVar.monadLift_some] at he hcv ⊢
            injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            subst hgpe; subst hgce
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (by subst hα; exact hd) (hdr.lftAt hΓ hi (Variance.le_trans hp hq)))
              hforget
              (Compat.trans (hdr.compat hgp.wf) (Compat.trans hpc ((hdr.compat hg.wf).symm))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
  case shrBorrowDeadRight =>
      intro Γ' Α₀ v w α τ he1 hd hforget hc hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrBorrowDeadRight he1 hd hforget hc
      subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .shrBorrowDeadRight rfl hd
          (Forgettable.of_subtype
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun hp he hlv hlw => .shrBorrowDeadRight rfl hd
          (Forgettable.of_subtype
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans ((hdr.compat hf.wf).symm) (he ▸ hc))⟩
      · intro hp he hlv hlw
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf)
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt,
              LftVar.monadLift_some] at he hcv ⊢
            injection he with hα _
            rw [LftVar.monadLift_inj] at hα
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (by subst hα; exact hd) (hdr.lftAt hΓ hi (Variance.le_trans hp hq)))
              hforget hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) ((hdr.compat hf.wf).symm)
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt,
              LftVar.monadLift_some] at he hcv ⊢
            injection he with hα _
            rw [LftVar.monadLift_inj] at hα
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (by subst hα; exact hd) (hdr.lftAt hΓ hi (Variance.le_trans hp hq)))
              hforget hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
  case mutLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_close)
          (by lcv_close)),
        fun hp he hlv hlw => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by
            lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
  case shrLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_close)
          (by lcv_close)),
        fun hp he hlv hlw => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_close) (by
            lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
  case mutLoanRightForget =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs hforget ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoanRightForget he0 he1 hs hforget
      subst he0; subst he1
      have hkill : Ctx.Le Γ (Γ'.killOpt α) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' α)
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .mutLoanRightForget rfl rfl ((ih hkill hf).2.2.1 hp he (by lcv_close) (by lcv_close))
          (Forgettable.of_subtype
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget)),
        fun hp he hlv hlw => .mutLoanRightForget rfl rfl ((ih hkill hf).2.2.2 hp he (by lcv_close) (by lcv_close))
          (Forgettable.of_subtype
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ'
            rw [LftVar.monadLift_inj] at hα
            subst hα
            exact .mutLoanRightForget rfl rfl
              (((ih hkill hg).1 hp hτ' (by lcv_close) (by lcv_close)).mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ'
            rw [LftVar.monadLift_inj] at hα
            subst hα
            exact .mutLoanRightForget rfl rfl
              (((ih hkill hg).2.1 hp hτ' (by lcv_close) (by lcv_close)).mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
  case mutLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanRight rfl rfl ((ih hΓ hg).1 hp hτ' (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanRight rfl rfl ((ih hΓ hg).2.1 hp hτ' (by lcv_close) (by lcv_close))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
  case shrLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα' hτ'
            rw [LftVar.monadLift_inj] at hα'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).1 hp hτ' (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans (LftLe.reflOld hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Ty.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα' hτ'
            rw [LftVar.monadLift_inj] at hα'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).2.1 hp hτ' (by lcv_close) (by lcv_close)).relax_insert (LftLe.trans (LftLe.reflOld hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
  case adt =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hlenb hlft hlenσ hsv hcall hwσ hwsσ ihv hΓ p f
        hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .adt he0 he1 hd hlenb hlft hlenσ hsv hcall hwσ hwsσ
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Ty.WellFormed.adt_iff.mp hf.wf).2.2
          obtain ⟨⟨U'_d, hdU', _, _⟩, _⟩ := Ty.WellFormed.adt_iff.mp hf.wf
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hdU'
          have hcl' : ∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
              cs[i] = some (T_d.lifetimes[l]).name ∧
                p.compose (U'_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance := by
            intro i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i (by simpa using hi)
            exact ⟨l, hl, LftVar.ofOpt_inj.mp (by
              simpa only [List.getElem_map, LftVar.monadLift_eq_ofOpt] using hcli), hle⟩
          have hlfwd : Variance.covariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs)) (cs[i].bind (T_d.lftArg αs')) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl' i hi
            rw [hcli, Option.bind_some, Option.bind_some]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          have hlbwd : Variance.contravariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs')) (cs[i].bind (T_d.lftArg αs)) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl' i hi
            rw [hcli, Option.bind_some, Option.bind_some]
            exact LftComp.of_reverse
              (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst' (hgl j (by simpa using hj)).wf)
              hwsσ
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by omega
              have h₁ := hcall j hj hcj
              simp only [List.getElem_map] at h₁ ⊢
              exact SubtypeMV.transTF h₁
                (SubtypeMV.of_leTF (Variance.le_compose hp) (hdr.adtArgFn hΓ hf hd hj' hcj))
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlfwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).1 (Variance.le_compose hp)
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst (hgl j (by simpa using hj)).wf)
              hwsσ
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by omega
              have h₁ := hcall j hj hcj
              simp only [List.getElem_map] at h₁ ⊢
              exact SubtypeMV.transTF h₁ (SubtypeMV.of_reverseTF
                (SubtypeMV.of_leTF (Variance.reverse_le_compose hp)
                  (hdr.adtArgFn hΓ hf hd hj' hcj)))
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlbwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).2.1 (Variance.reverse_le_compose hp)
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_ hwσ
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst (hgl j (by simpa using hj)).wf)
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by simpa using hj
              have h₁ := hcall j (by simpa using hj') hcj
              simp only [List.getElem_map] at h₁ ⊢
              exact SubtypeMV.transTF
                (SubtypeMV.of_leTF (Variance.le_compose hp) (hdr.adtArgFn hΓ hf hd hj' hcj)) h₁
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
                (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_ ?_ hwσ
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst' (hgl j (by simpa using hj)).wf)
            rotate_right
            · intro j hj hcj
              have hj' : j < gs.length := by simpa using hj
              have h₁ := hcall j (by simpa using hj') hcj
              simp only [List.getElem_map] at h₁ ⊢
              exact SubtypeMV.transTF (SubtypeMV.of_reverseTF
                (SubtypeMV.of_leTF (Variance.reverse_le_compose hp)
                  (hdr.adtArgFn hΓ hf hd hj' hcj))) h₁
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
                (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case cons =>
      intro Γ' Α₀ v w U n σs σs' us us' he0 he1 hlenσ hcompat hlenu hus hwσ ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .cons he0 he1 hlenσ hcompat hlenu hus hwσ
      subst he0; subst he1
      cases f with
      | cons U' n' gs ws =>
          obtain ⟨hfa, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · simp only [Ty.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst'
                  ((Ty.WellFormed.cons_iff.mp hf.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst
                  ((Ty.WellFormed.cons_iff.mp hf.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_ hwσ
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_ hwσ
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case consAdt =>
      intro Γ' Α₀ v w U U_d n bs' σs σs' us tf harity he0 he1 hd hlenb hlenσ hcompat hwf hn hex htf hlenu
        hus ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w :=
        .consAdt harity he0 he1 hd hlenb hlenσ hcompat hwf hn hex htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he
          hlv hlw => ?_⟩
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Ty.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            have hcw := hdr.consAdtArgs hD hΓ hf hd true hp hwf
            refine .consAdt (by simpa using harity) rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hcw hn hex
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType (n := n) (k := k) hD hd hf hex (by omega)
              have hih := (ihus k hk hΓ hf').1 hp
              simp only [hfe] at hih
              refine hih ?_
                (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Ty.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            have hcw := hdr.consAdtArgs hD hΓ hf hd false hp hwf
            refine .consAdt (by simpa using harity) rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hcw hn hex
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType (n := n) (k := k) hD hd hf hex (by omega)
              have hih := (ihus k hk hΓ hf').2.1 hp
              simp only [hfe] at hih
              refine hih ?_
                (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Ty.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt (by simpa using harity) rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hwf hn hex htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              have htfl : Tys.LCv [] tf := by
                rw [← htf]
                refine Tys.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_close) k' hk'
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Ty.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt (by simpa using harity) rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hwf hn hex htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              have htfl : Tys.LCv [] tf := by
                rw [← htf]
                refine Tys.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_close) k' hk'
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
  case adtStruct =>
      intro Γ' Α₀ v w U U_d bs σs σs' us tf harity he0 he1 hd hlenb hcl hex hlenσ hcompat htf hlenu hus
        hws hws' ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w :=
        .adtStruct harity he0 he1 hd hlenb hcl hex hlenσ hcompat htf hlenu hus hws hws'
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he
          hlv hlw => ?_⟩
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Ty.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            have hlenU : U_d.typeVars.length = σs.length := by
              obtain ⟨-, ⟨U₀, hd₀, hl₀, -⟩, -⟩ := Ty.WellFormed.cons_iff.mp hf.wf
              obtain rfl := hd.unique hd₀
              simp only [List.length_map] at hlenσ
              omega
            refine .adtStruct (by simpa using harity) rfl rfl hd hlenb hcl hex
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              hws
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst'
                  ((Ty.WellFormed.cons_iff.mp hf.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              have htfl : Tys.LCv [] tf := by
                rw [← htf]
                refine Tys.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_close) k' hk'
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Ty.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            have hlenU : U_d.typeVars.length = σs.length := by
              obtain ⟨-, ⟨U₀, hd₀, hl₀, -⟩, -⟩ := Ty.WellFormed.cons_iff.mp hf.wf
              obtain rfl := hd.unique hd₀
              simp only [List.length_map] at hlenσ
              omega
            refine .adtStruct (by simpa using harity) rfl rfl hd hlenb hcl hex
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              hws
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst
                  ((Ty.WellFormed.cons_iff.mp hf.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              have htfl : Tys.LCv [] tf := by
                rw [← htf]
                refine Tys.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_close) k' hk'
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map]) (by lcv_close) (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Ty.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct (by simpa using harity) rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl hex
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst
                  ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
              hws'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType hD hd hf hex hk
              have hih := (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ hf').2.2.1 hp
              simp only [hfe] at hih
              refine hih ?_
                (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Ty.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct (by simpa using harity) rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl hex
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst'
                  ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
              hws'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType hD hd hf hex hk
              have hih := (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ hf').2.2.2 hp
              simp only [hfe] at hih
              refine hih ?_
                (by lcv_close) (by lcv_close)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_close) (by lcv_close)
        | _ => simp [Ty.substDecl] at he
  case adtStructAdt =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' harity he0 he1 hd hone hex hlenb hlenb' hlenσ hcompat hwf
        hus hws₀ ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w :=
        .adtStructAdt harity he0 he1 hd hone hex hlenb hlenb' hlenσ hcompat hwf hus hws₀
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Ty.WellFormed.adt_iff.mp hf.wf).2.2
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hlenU : U_d.typeVars.length = σs.length := by
              have := (hf.adt_inv hd).2.2.1
              simp only [List.length_map] at hlenσ
              omega
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            have hcw := hdr.consAdtArgs hD hΓ hf hd true hp hwf
            refine .adtStructAdt (by simpa using harity) rfl rfl hd hone hex hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ hcw ?_ hws₀
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
              obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType hD hd hf hex hkf
              have hfield := (ihus k hk hΓ hf').1 hp
              simp only [hfe] at hfield
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)))[k]'(by
                    simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hlenU : U_d.typeVars.length = σs.length := by
              have := (hf.adt_inv hd).2.2.1
              simp only [List.length_map] at hlenσ
              omega
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            have hcw := hdr.consAdtArgs hD hΓ hf hd false hp hwf
            refine .adtStructAdt (by simpa using harity) rfl rfl hd hone hex hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ hcw ?_ hws₀
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
              obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType hD hd hf hex hkf
              have hfield := (ihus k hk hΓ hf').2.1 hp
              simp only [hfe] at hfield
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Ty.substDecl T_d (αs'.map LftVar.ofOpt) τs')))[k]'(by
                    simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs'.map LftVar.ofOpt) τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt (by simpa using harity) rfl rfl hd hone hex
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ hwf ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst
                  ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Ty.substDecl T_d (αs'.map LftVar.ofOpt) τs'))).length := by
                simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
              obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType hD hd hf hex hkf
              have hfield := (ihus k hki hΓ hf').2.2.1 hp
              simp only [hfe] at hfield
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Ty.substDecl T_d (αs'.map LftVar.ofOpt) τs')))[k] =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs'.map LftVar.ofOpt) τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
          · simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt (by simpa using harity) rfl rfl hd hone hex
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ hwf ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst'
                  ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Ty.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs).length := by
                simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs))).length := by
                simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
              obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType hD hd hf hex hkf
              have hfield := (ihus k hki hΓ hf').2.2.2 hp
              simp only [hfe] at hfield
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)))[k] =
                  ((U_d.fieldTypes 0 cs gs)[k]).substDecl T_d (αs.map LftVar.ofOpt) τs := by
                simp only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_close) (by lcv_close)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case variants =>
      intro Γ' Α₀ v w U σs σs' V V' he0 he1 h hnone hlen hus _ hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .variants he0 he1 h hnone hlen hus
      subst he0 he1
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | variants U' fs W => exact hf.variance.staticHead.elim
      | _ =>
          exact ⟨fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he,
            fun _ he => by simp [Ty.substDecl] at he⟩
  case consVariants =>
      intro Γ' Α₀ v w U n σs σs' υs υs' V' he0 he1 h hl hlen hus ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .consVariants he0 he1 h hl hlen hus
      subst he0 he1
      have tr := hdr.transport hΓ hf
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_,
        fun hp he hlv hlw => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨-, hfw⟩ := hf.cons_inv
            have hcore := SubtypeM.trans (tr.fwd hp).of_empty_alpha (he ▸ h)
            simp only [Ty.substDecl] at he hcore ⊢
            injection he with hU hn' hg hw
            subst hU hn' hg hw
            refine .consVariants rfl rfl hcore hl (by simpa using hlen) (fun k hk => ?_)
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
              (by simp only [List.getElem_map]) (by lcv_close)
              (Ty.Closed.variants_field hlw hl (by rw [← hlen, List.length_map]; exact hk))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨-, hfw⟩ := hf.cons_inv
            have hcore := SubtypeM.trans (tr.bwd hp).of_empty_alpha (he ▸ h)
            simp only [Ty.substDecl] at he hcore ⊢
            injection he with hU hn' hg hw
            subst hU hn' hg hw
            refine .consVariants rfl rfl hcore hl (by simpa using hlen) (fun k hk => ?_)
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ih k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
              (by simp only [List.getElem_map]) (by lcv_close)
              (Ty.Closed.variants_field hlw hl (by rw [← hlen, List.length_map]; exact hk))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
  case variantsAdt =>
      intro Γ' Α₀ v w U U_d bs σs σs' V he0 he1 h hd hex hlenu hus ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .variantsAdt he0 he1 h hd hex hlenu hus
      subst he0 he1
      have tr := hdr.transport hΓ hf
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_,
        fun hp he hlv hlw => ?_⟩
      · cases f with
        | adt U' cs gs =>
            have hcore := SubtypeM.trans (he ▸ h) (tr.fwd hp).of_empty_alpha
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Ty.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he hcore ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU hb hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .variantsAdt rfl rfl hcore hd hex (fun n υs hn => ?_) (fun n υs hn k hk hk' => ?_)
            · rw [hlenu n υs hn, ← TypeDecl.fieldTypes_substDecl hD hd hgl,
                ← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map, List.length_map]
            · have hk₀ : k < (U_d.fieldTypes n cs gs).length := by
                simpa only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map] using hk'
              obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType (n := n) (k := k) hD hd hf (hex n υs hn) hk₀
              have hih := (ihus n υs hn k hk (by
                simpa only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map]
                  using hk₀) hΓ hf').1 hp
              simp only [hfe] at hih
              simp only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.getElem_map]
              refine hih ?_ (Ty.Closed.variants_field hlv hn hk) (by lcv_close)
              simp only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he hlv hlw
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            have hcore := SubtypeM.trans (he ▸ h) (tr.bwd hp).of_empty_alpha
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Ty.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he hcore ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU hb hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .variantsAdt rfl rfl hcore hd hex (fun n υs hn => ?_) (fun n υs hn k hk hk' => ?_)
            · rw [hlenu n υs hn, ← TypeDecl.fieldTypes_substDecl hD hd hgl,
                ← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map, List.length_map]
            · have hk₀ : k < (U_d.fieldTypes n cs gs).length := by
                simpa only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map] using hk'
              obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType (n := n) (k := k) hD hd hf (hex n υs hn) hk₀
              have hih := (ihus n υs hn k hk (by
                simpa only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map]
                  using hk₀) hΓ hf').2.1 hp
              simp only [hfe] at hih
              simp only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.getElem_map]
              refine hih ?_ (Ty.Closed.variants_field hlv hn hk) (by lcv_close)
              simp only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he hlv hlw
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
  case adtVariants =>
      intro Γ' Α₀ v w U U_d bs σs σs' υs' V' he0 he1 h hd hone hex0 hl hlen hus ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .adtVariants he0 he1 h hd hone hex0 hl hlen hus
      subst he0 he1
      have tr := hdr.transport hΓ hf
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_,
        fun hp he hlv hlw => ?_⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            have hcore := SubtypeM.trans (tr.fwd hp).of_empty_alpha (he ▸ h)
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Ty.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he hcore ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU hb hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            have hlenf : (U_d.fieldTypes 0 (cs.map fun b => b.bind (T_d.lftArg αs))
                (gs.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs))).length =
                υs'.length := by
              rw [← hlen, ← TypeDecl.fieldTypes_substDecl hD hd hgl,
                ← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map, List.length_map]
            refine .adtVariants rfl rfl hcore hd hone hex0 hl hlenf (fun k hk => ?_)
            have hk₀ : k < (U_d.fieldTypes 0 cs gs).length := by
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map] using hk
            obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType (n := 0) (k := k) hD hd hf hex0 hk₀
            have hih := (ih k (by
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map]
                using hk₀) hΓ hf').2.2.1 hp
            simp only [hfe] at hih
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.getElem_map]
            refine hih ?_ (by lcv_close) (Ty.Closed.variants_field hlw hl (by omega))
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he hlv hlw
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            have hcore := SubtypeM.trans (tr.bwd hp).of_empty_alpha (he ▸ h)
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Ty.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at he hcore ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU hb hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            have hlenf : (U_d.fieldTypes 0 (cs.map fun b => b.bind (T_d.lftArg αs'))
                (gs.map (Ty.substDecl T_d (αs'.map LftVar.ofOpt) τs'))).length =
                υs'.length := by
              rw [← hlen, ← TypeDecl.fieldTypes_substDecl hD hd hgl,
                ← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map, List.length_map]
            refine .adtVariants rfl rfl hcore hd hone hex0 hl hlenf (fun k hk => ?_)
            have hk₀ : k < (U_d.fieldTypes 0 cs gs).length := by
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map] using hk
            obtain ⟨f', hf', hfe⟩ := WfDeclTy.fieldType (n := 0) (k := k) hD hd hf hex0 hk₀
            have hih := (ih k (by
              simpa only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.length_map]
                using hk₀) hΓ hf').2.2.2 hp
            simp only [hfe] at hih
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.getElem_map]
            refine hih ?_ (by lcv_close) (Ty.Closed.variants_field hlw hl (by omega))
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hgl, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he hlv hlw
        | _ => simp [Ty.substDecl] at he
  case variantsStruct =>
      intro Γ' Α₀ v w U U_d σs σs' υs' V he0 he1 h hd hone hex0 hlen hus ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .variantsStruct he0 he1 h hd hone hex0 hlen hus
      subst he0 he1
      have tr := hdr.transport hΓ hf
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_,
        fun hp he hlv hlw => ?_⟩
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨-, hfw⟩ := hf.cons_inv
            have hcore := SubtypeM.trans (he ▸ h) (tr.fwd hp).of_empty_alpha
            simp only [Ty.substDecl] at he hcore ⊢
            injection he with hU hn' hg hw
            subst hU hn' hg hw
            refine .variantsStruct rfl rfl hcore hd hone hex0 (fun ws' hw => ?_)
              (fun ws' hw k hk hk' => ?_)
            · simpa using hlen ws' hw
            · simp only [List.length_map] at hk'
              simp only [List.getElem_map]
              exact (ih ws' hw k hk (by simpa only [List.length_map] using hk') hΓ (hfw k hk')).1
                hp (by simp only [List.getElem_map]) (Ty.Closed.variants_field hlv hw hk)
                (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he hlv hlw
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨-, hfw⟩ := hf.cons_inv
            have hcore := SubtypeM.trans (he ▸ h) (tr.bwd hp).of_empty_alpha
            simp only [Ty.substDecl] at he hcore ⊢
            injection he with hU hn' hg hw
            subst hU hn' hg hw
            refine .variantsStruct rfl rfl hcore hd hone hex0 (fun ws' hw => ?_)
              (fun ws' hw k hk hk' => ?_)
            · simpa using hlen ws' hw
            · simp only [List.length_map] at hk'
              simp only [List.getElem_map]
              exact (ih ws' hw k hk (by simpa only [List.length_map] using hk') hΓ (hfw k hk')).2.1
                hp (by simp only [List.getElem_map]) (Ty.Closed.variants_field hlv hw hk)
                (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he hlv hlw
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
  case variantsCons =>
      intro Γ' Α₀ v w U i σs σs' υs' V he0 he1 h hnone hlen hus ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .variantsCons he0 he1 h hnone hlen hus
      subst he0 he1
      have tr := hdr.transport hΓ hf
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_,
        fun hp he hlv hlw => ?_⟩
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨-, hfw⟩ := hf.cons_inv
            have hcore := SubtypeM.trans (he ▸ h) (tr.fwd hp).of_empty_alpha
            simp only [Ty.substDecl] at he hcore ⊢
            injection he with hU hn' hg hw
            subst hU hn' hg hw
            refine .variantsCons rfl rfl hcore hnone (fun ws' hw => ?_)
              (fun ws' hw k hk hk' => ?_)
            · simpa using hlen ws' hw
            · simp only [List.length_map] at hk'
              simp only [List.getElem_map]
              exact (ih ws' hw k hk (by simpa only [List.length_map] using hk') hΓ (hfw k hk')).1
                hp (by simp only [List.getElem_map]) (Ty.Closed.variants_field hlv hw hk)
                (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he hlv hlw
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨-, hfw⟩ := hf.cons_inv
            have hcore := SubtypeM.trans (he ▸ h) (tr.bwd hp).of_empty_alpha
            simp only [Ty.substDecl] at he hcore ⊢
            injection he with hU hn' hg hw
            subst hU hn' hg hw
            refine .variantsCons rfl rfl hcore hnone (fun ws' hw => ?_)
              (fun ws' hw k hk hk' => ?_)
            · simpa using hlen ws' hw
            · simp only [List.length_map] at hk'
              simp only [List.getElem_map]
              exact (ih ws' hw k hk (by simpa only [List.length_map] using hk') hΓ (hfw k hk')).2.1
                hp (by simp only [List.getElem_map]) (Ty.Closed.variants_field hlv hw hk)
                (by lcv_close)
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he hlv hlw
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he hlv hlw
        | variants U' fs W => exact hf.variance.staticHead.elim
        | _ => simp [Ty.substDecl] at he
  case covariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he hlv hlw => .covariant ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by lcv_close))⟩
  case contravariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.2.2 hp he (by lcv_close) (by
          lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.1 hp he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).1 hp he (by lcv_close) (by lcv_close))⟩
  case invariant =>
      intro Γ' a b _ _ ih₀ ih₁ hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      exact ⟨fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).1 (hco hp) he (by lcv_close)
          (by lcv_close)) ((ih₁ hΓ hf).2.2.2 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.1 (hco hp) he (by lcv_close) (by lcv_close))
            ((ih₁ hΓ hf).2.2.1 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.2.1 (hco hp) he (by lcv_close)
            (by lcv_close)) ((ih₁ hΓ hf).2.1 (hco hp) he (by lcv_close) (by lcv_close)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.2.2 (hco hp) he (by lcv_close)
            (by lcv_close)) ((ih₁ hΓ hf).1 (hco hp) he (by lcv_close) (by lcv_close))⟩

/-- A shared composition package follows from the core shared-transitivity
    theorem, independently of TF cut elimination. -/
private theorem SharedSubtypeV.Comp.of_wf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance} {a b : Ty}
    (h : SharedSubtypeV D Δ Γ q a b) :
    SharedSubtypeV.Comp D Δ Γ q a b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' z hΓ hbz
    exact SubtypeM.trans (((h.of_le hq).out_cov).mono hΓ) hbz
  · intro hq Γ' w hΓ hwa'
    exact SubtypeM.trans hwa' (((h.of_le hq).out_cov).mono hΓ)
  · intro hq Γ' z hΓ haz
    exact SubtypeM.trans (((h.of_le hq).out_contra).mono hΓ) haz
  · intro hq Γ' w hΓ hwb'
    exact SubtypeM.trans hwb' (((h.of_le hq).out_contra).mono hΓ)

/-- Indexed well-formedness of a list, as membership well-formedness. -/
private theorem Tys.wf_of_getElem {D : DeclCtx} {Δ : TyVarCtx} {τs : List Ty}
    (h : ∀ j (hj : j < τs.length), Ty.WellFormed D Δ τs[j]) :
    ∀ v ∈ τs, v.WellFormed D Δ := fun v hv => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact h j hj

/- The distinguished height bounds the derivation whose two-sided cut property
   is being proved. Partners are unrestricted only in the induction hypothesis
   for strictly smaller distinguished heights. -/
private def TFHeightComposable (D : DeclCtx) (Δ : TyVarCtx) (n : Nat) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {a b : Ty},
    SubtypeTFHeight D Δ n Γ Α a b →
    (a.WellFormedL D Δ → ∀ {c : Ty}, a.Closed → c.Closed →
      SubtypeTF D Δ Γ Α b c →
      SubtypeTF D Δ Γ Α a c) ∧
    (b.WellFormedL D Δ → ∀ {c : Ty}, c.Closed → b.Closed →
      SubtypeTF D Δ Γ Α c a →
      SubtypeTF D Δ Γ Α c b)

private theorem SubtypeVTFHeight.comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, TFHeightComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Ty}
    (h : SubtypeVTFHeight D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) :
    SubtypeVTF.Comp D Δ Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hla hlz hbz
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w hΓ hlw hlb hwa'
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwb hlw hlb hwa'
    · intro hq
      exfalso
      exact Variance.contravariant_not_le_covariant hq
    · intro hq
      exfalso
      exact Variance.contravariant_not_le_covariant hq
  | contravariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq
      exfalso
      exact Variance.covariant_not_le_contravariant hq
    · intro hq
      exfalso
      exact Variance.covariant_not_le_contravariant hq
    · intro hq Γ' Α z hΓ hlb hlz haz
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w hΓ hlw hla hwb'
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwa hlw hla hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hla hlz hbz
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w hΓ hlw hlb hwa'
      exact (ih _ (by omega) (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwb hlw hlb hwa'
    · intro hq Γ' Α z hΓ hlb hlz haz
      exact (ih _ (by omega) (h'.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w hΓ hlw hla hwb'
      exact (ih _ (by omega) (h'.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwa hlw hla hwb'

private theorem SubtypeVTFHeight.erase {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {p : Variance} {a b : Ty}
    (h : SubtypeVTFHeight D Δ n Γ p a b) : SubtypeVTF D Δ Γ p a b := by
  cases h with
  | covariant h => exact .covariant h.erase
  | contravariant h => exact .contravariant h.erase
  | invariant h h' => exact .invariant h.erase h'.erase

private theorem SubtypeVTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Ty} (h : SubtypeVTF D Δ Γ p a b)
    (hD : D.WellFormed) (hw : a.WellFormedL D Δ) (hc : a.Closed := by lcv_close) :
    Compat D a b := by
  cases h with
  | covariant h => exact h.toCompat hD hw
  | contravariant h => exact (h.toCompat_target hD hw).symm
  | invariant h h' => exact h.toCompat hD hw

/-- The type arguments of two closed ADT endpoints are closed, as the
    `SubstWfOk.closed`/`closed'` fields ask. -/
theorem Ty.WellFormedL.adt_args_closed {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hc : (Ty.adt T (αs.map LftVar.ofOpt) τs).Closed)
    (hc' : (Ty.adt T (αs'.map LftVar.ofOpt) τs').Closed) :
    (∀ v ∈ τs, v.Closed) ∧ ∀ v ∈ τs', v.Closed :=
  ⟨Tys.LC_iff.mp hc.2, Tys.LC_iff.mp hc'.2⟩

private theorem SubtypeTF.adt_args_wf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hd : D.HasTypeDecl T T_d) (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (_hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (_hcall : ∀ j (hj : j < τs.length), T_d.varIsCall j = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hc : (Ty.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubstWfOk D T_d Δ τs τs' := by
  obtain ⟨⟨T₀, hd₀, _, hn₀⟩, ha⟩ := Ty.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  have hcτ : ∀ v ∈ τs, v.Closed := Tys.LC_iff.mp hc.2
  have hcτ' : ∀ v ∈ τs', v.Closed := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj0 : j < τs.length := by omega
    have hcj := hcτ _ (List.getElem_mem hj0)
    have hs := (ht j hj0).toSubtypeV
    generalize T_d.tyVarVariance j = p at hs
    cases hs with
    | covariant h => exact (h.closed_iff hD).mp hcj
    | contravariant h => exact (h.closed_iff hD).mpr hcj
    | invariant h _ => exact (h.closed_iff hD).mp hcj
  have hb : ∀ v ∈ τs', v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj0 : j < τs.length := by omega
    exact ((ht j hj0).toSubtypeV.wellFormedL_iff hD (hcτ _ (List.getElem_mem hj0))).mp
      (ha _ (List.getElem_mem hj0))
  exact ⟨hD, hn₀, by omega, ha, hb, SubtypeVTF.map_shape hlenτ ht, hcτ, hcτ'⟩

private theorem SubtypeTF.adt_fields {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hd : D.HasTypeDecl T T_d) (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.varIsCall j = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ)
    (i k : Nat) (hk : k < (T_d.fieldTypes i αs τs).length)
    (hc : (Ty.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubtypeTF D Δ Γ Α (T_d.fieldTypes i αs τs)[k]
      ((T_d.fieldTypes i αs' τs')[k]'(by
        simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)) :=
  (TypeDecl.fieldTypes_subtypeTF (hD.consistent hd) (hD.wfVarianceCond hd)
    (hD.wellFormedCtors hd) (hD.wfCall hd)
    (SubtypeTF.adt_args_wf hD hd hw hlenα hα hlenτ ht hcall)
    hlenα hα hlenτ ht hcall hwτ hwτ' k hk).of_empty_alpha

private theorem SubstHdrTF.of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, TFHeightComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hd : D.HasTypeDecl T T_d) (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTFHeight D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.varIsCall j = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ)
    (hc : (Ty.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubstHdrTF D Δ Γ T_d αs αs' τs τs' := by
  have ht : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).erase
  have hok := SubtypeTF.adt_args_wf hD hd hw hlenα hα hlenτ ht hcall
  have hc : ∀ j (hj : j < τs.length),
      SubtypeVTF.Comp D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).comp_of_smaller ih hk
      (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  have hs : ∀ j (hj : j < τs.length),
      SharedSubtypeV.Comp D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => SharedSubtypeV.Comp.of_wf
      ((ht j hj).toSubtypeV.toSharedRec)
  have shared : SubstHdr D Δ Γ T_d αs αs' τs τs' :=
    SubstHdr.ofPositional (hD.consistent hd).2.2.2.2.1
      (hD.consistent hd).2.2.2.2.2.1 hok hlenα hα hlenτ
      (fun j hj => (hs j hj).2.1) (fun j hj => (hs j hj).2.2.2)
      (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2.2.1) hcall hwτ hwτ'
  exact SubstHdrTF.ofPositional (hD.consistent hd).2.2.2.2.2.1 shared hlenτ ht
    (fun j hj hq Γ' Α w hΓ hlw hlb h => (hc j hj).2.1 hq hΓ hlw hlb h)
    (fun j hj hq Γ' Α w hΓ hlw hla h => (hc j hj).2.2.2 hq hΓ hlw hla h)
    (fun j hj => (hc j hj).1) (fun j hj => (hc j hj).2.2.1)

def TypeDecl.headerTemplate (T_d : TypeDecl) (T : String) : Ty :=
  .adt T (T_d.lifetimes.map (fun b => some (.free b.name)))
    (T_d.typeVars.map (fun b => .var b.name))

/-- The type variables of the header template compared in the `fnptr` mode are its
    `Call` variables. -/
theorem TypeDecl.headerTemplate_fnVars {D : DeclCtx} {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {a : String}
    (ha : Ty.InFnVars D (T_d.headerTemplate T) a) : a ∈ T_d.callVars := by
  have hvar : ∀ {b : String}, ¬ Ty.InFnVars D (.var b) a := by
    intro b h
    cases h with
    | _ => simp only [reduceCtorEq] at *
  unfold TypeDecl.headerTemplate at ha
  cases ha with
  | @adtCall _ _ _ _ _ _ j he hd' hj hc hmem =>
      injection he with hT _ hτ
      subst hT
      obtain rfl := hd.unique hd'
      subst hτ
      have hj' : j < T_d.typeVars.length := by simpa using hj
      simp only [List.getElem_map, Ty.typeVars, Finset.mem_singleton] at hmem
      exact ⟨j, hj', hmem.symm, hc⟩
  | adtNotCall he hd' hj hc hin =>
      injection he with hT _ hτ
      subst hτ
      simp only [List.getElem_map] at hin
      exact (hvar hin).elim
  | _ => simp only [reduceCtorEq] at *

theorem TypeDecl.headerTemplate_wf {D : DeclCtx} {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) :
    WfDeclTy D .covariant T_d (T_d.headerTemplate T) := by
  constructor
  · refine .adt (U_d := T_d) (αs := T_d.lifetimes.map (fun b => some b.name))
      (τs := T_d.typeVars.map (fun b => .var b.name)) ?_ hd
      (by simp) (by simp) ?_ ?_
    · simp [TypeDecl.headerTemplate, List.map_map, Function.comp_def, LftVar.ofOpt]
    · intro i hi
      have hi' : i < T_d.lifetimes.length := by simpa using hi
      simp only [List.getElem_map]
      refine LftVariance.some_iff_old.mpr (Or.inr ⟨i, hi', rfl, ?_⟩)
      simp only [Variance.compose, TypeDecl.lftVariance, List.getElem?_eq_getElem hi',
        Option.map_some, Option.getD_some]
      exact Variance.le_refl
    · intro j hj
      have hj' : j < T_d.typeVars.length := by simpa [TypeDecl.headerTemplate] using hj
      simp only [List.getElem_map]
      refine .varOld hj' rfl rfl ?_
      simp only [Variance.compose, TypeDecl.tyVarVariance, List.getElem?_eq_getElem hj',
        Option.map_some, Option.getD_some]
      exact Variance.le_refl
  · refine Ty.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, by simp, by simp⟩, ?_, ?_⟩
    · intro τ hτ
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hτ
      exact Ty.WellFormed.var_iff.mpr (by
        change b.name ∈ T_d.boundTypeVars
        simp only [TypeDecl.boundTypeVars, List.mem_toFinset]
        exact List.mem_map_of_mem hb)
    · intro α hα
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hα
      exact LftVar.LC_free _ _
  · simp [TypeDecl.headerTemplate, Ty.noEmptyLifetime]
  · intro x hx
    simp only [TypeDecl.headerTemplate, Ty.lifetimes, Finset.mem_union, List.mem_toFinset,
      List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨_, ⟨b, hb, rfl⟩, hx⟩ | hx
    · simp only [LftVar.toFree?, Option.toList_some, List.mem_singleton] at hx
      subst hx
      simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
      exact ⟨b, hb, rfl⟩
    · exfalso
      have key : ∀ (l : List TyVarBinder) (acc : Finset Lifetime),
          x ∈ (l.map (fun b => Ty.var b.name)).foldl
            (fun acc τ => acc ∪ τ.lifetimes) acc → x ∈ acc := by
        intro l
        induction l with
        | nil => intro acc h; simpa using h
        | cons b l ih =>
            intro acc h
            simp only [List.map_cons, List.foldl_cons] at h
            simpa [Ty.lifetimes] using ih _ h
      simpa using key _ ∅ hx
  · intro a ha
    exact TypeDecl.headerTemplate_fnVars hd ha

theorem TypeDecl.headerTemplate_subst {T_d : TypeDecl} {T : String}
    (hndα : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndτ : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hlenα : αs.length = T_d.lifetimes.length)
    (hlenτ : τs.length = T_d.typeVars.length) :
    (T_d.headerTemplate T).substDecl T_d (αs.map LftVar.ofOpt) τs = .adt T (αs.map LftVar.ofOpt) τs := by
  simp only [TypeDecl.headerTemplate, Ty.substDecl, List.map_map]
  congr 1
  · refine List.ext_getElem (by simp [hlenα]) ?_
    intro i hi hi'
    have hi'' : i < T_d.lifetimes.length := by simpa using hi
    simp only [List.getElem_map, Function.comp_apply, TypeDecl.substLftVar,
      TypeDecl.lftArg_getElem hndα hi'',
      List.getElem?_eq_getElem hi', Option.getD_some]
  · refine List.ext_getElem (by simp [hlenτ]) ?_
    intro j hj hj'
    have hj'' : j < T_d.typeVars.length := by simpa using hj
    simp only [List.getElem_map, Function.comp_apply, Ty.substDecl, TypeDecl.tyArg_getElem hndτ hj'',
      List.getElem?_eq_getElem hj', Option.getD_some]

private theorem SubtypeTF.adt_comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, TFHeightComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hd : D.HasTypeDecl T T_d) (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTFHeight D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.varIsCall j = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ) :
    SubtypeVTF.Comp D Δ Γ .covariant (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
  obtain ⟨⟨T₀, hd₀, hnα, hnτ⟩, _⟩ := Ty.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  simp only [List.length_map] at hnα
  have hf := TypeDecl.headerTemplate_wf hd
  have he₀ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.2.1 (hD.consistent hd).2.2.2.2.2.1 hnα.symm hnτ.symm
  have hnα' : αs'.length = T_d.lifetimes.length := by omega
  have hnτ' : τs'.length = T_d.typeVars.length := by omega
  have he₁ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.2.1 (hD.consistent hd).2.2.2.2.2.1 hnα' hnτ'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' Α z hΓ hla hlz hz
    have hdr := SubstHdrTF.of_smaller hD ih hk hd hw hlenα hα hlenτ hτ hcall hwτ hwτ'
    have ht := (hz.substDeclTrans hD hdr hΓ hf).2.2.1 Variance.le_refl he₁.symm
      (by rw [he₀]; exact hla) hlz
    simpa only [he₀] using ht
  · intro hq Γ' Α w hΓ hlw hlb hw'
    have hdr := SubstHdrTF.of_smaller hD ih hk hd hw hlenα hα hlenτ hτ hcall hwτ hwτ'
    have ht := (hw'.substDeclTrans hD hdr hΓ hf).1 Variance.le_refl he₀.symm hlw
      (by rw [he₁]; exact hlb)
    simpa only [he₁] using ht
  · intro hq
    exfalso
    exact Variance.contravariant_not_le_covariant hq
  · intro hq
    exfalso
    exact Variance.contravariant_not_le_covariant hq

theorem natLex_right_of_eq {a b c d : Nat} (he : a = c) (hlt : b < d) :
    Prod.Lex Nat.lt Nat.lt (a, b) (c, d) := by
  subst he
  exact Prod.Lex.right _ hlt

/-- Compatible arguments, read off the shapes of the endpoints of a core derivation. -/
private theorem SubtypeTF.argsCompat_of_core {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} (hD : D.WellFormed) {a c : Ty} (h : Subtype D Δ Γ Α a c)
    (hwa : a.WellFormedL D Δ) (hca : a.Closed) {T : String} {τs τs' : List Ty}
    (hsa : a.shape = .adt T (τs.map Ty.shape)) (hsc : c.shape = .adt T (τs'.map Ty.shape))
    (hl : ∀ τ ∈ τs, τ.WellFormedL D Δ) (hl' : ∀ τ ∈ τs', τ.WellFormedL D Δ)
    (hc : ∀ τ ∈ τs, τ.Closed) (hc' : ∀ τ ∈ τs', τ.Closed) :
    ∃ hlen : τs.length = τs'.length, ∀ j (hj : j < τs.length),
      Compat D τs[j] (τs'[j]'(hlen ▸ hj)) := by
  have hs := (h.toCompatRec hD hwa hca).toShape
  rw [hsa, hsc] at hs
  injection hs with _ hs
  have hlen : τs.length = τs'.length := by simpa using congrArg List.length hs
  refine ⟨hlen, fun j hj => Compat.ofShapeRec (hl _ (List.getElem_mem hj))
    (hl' _ (List.getElem_mem _)) (hc _ (List.getElem_mem hj)) (hc' _ (List.getElem_mem _)) ?_⟩
  have := List.getElem_of_eq hs (i := j) (by simpa using hj)
  simpa using this

/-- A field of a variant of a set of variants is well formed. -/
theorem Ty.WellFormedL.variants_field {D : DeclCtx} {Δ : TyVarCtx} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} (hw : (Ty.variants T τs V).WellFormedL D Δ) {n : Nat}
    {υs : List Ty} (hn : Variants.lookup V n = some υs) {k : Nat} (hk : k < υs.length) :
    υs[k].WellFormedL D Δ :=
  (Ty.WellFormedL.variants_iff.mp hw).2.2 υs (Variants.lookup_mem hn) _ (List.getElem_mem hk)

/-- A variant of a well-formed set of variants is a constructor of the declaration. -/
theorem Ty.WellFormedL.variants_lt_ctors {D : DeclCtx} {Δ : TyVarCtx} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} (hw : (Ty.variants T τs V).WellFormedL D Δ)
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat} {υs : List Ty}
    (hn : Variants.lookup V n = some υs) : n < T_d.constructors.length := by
  obtain ⟨-, ⟨T_d', hd', -, hV, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw
  obtain rfl := hd.unique hd'
  have := Variants.lt_length_of_lookup hn
  omega

/-- The only variant of a well-formed set of variants of a structure is its constructor. -/
private theorem variants_index_zero {D : DeclCtx} {Δ : TyVarCtx} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} (hw : (Ty.variants T τs V).WellFormedL D Δ)
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1) {n : Nat}
    {υs : List Ty} (hn : Variants.lookup V n = some υs) : n = 0 := by
  have := Ty.WellFormedL.variants_lt_ctors hw hd hn
  omega

/-- The only variant of a set of variants empty outside `n` is `n`. -/
private theorem variants_index_of_none {V : List (Option (List Ty))} {n i : Nat} {υs : List Ty}
    (hnone : ∀ j, j ≠ n → Variants.lookup V j = none) (hi : Variants.lookup V i = some υs) :
    i = n := by
  by_contra hne
  rw [hnone i hne] at hi
  cases hi

/- Focus selects the original certificate whose height is primary. The `small`
   callbacks compose a strictly smaller distinguished certificate with any
   finite partner. A manufactured field transport may therefore enlarge only
   the secondary component. Swapping mutable promises also flips focus.
   Ordinary wrapper commutations decrease one input and preserve the other.
   The Bot and MutableLoan-RightForget cases read forgettability backwards
   (`Forgettable.of_subtypeRecCS`). -/
set_option maxHeartbeats 2000000 in
private theorem SubtypeTFHeight.cut {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {n m : Nat} {Γ : LftCtx} {Α : LftSet} {a b c : Ty}
    (h₀ : SubtypeTFHeight D Δ n Γ Α a b) (h₁ : SubtypeTFHeight D Δ m Γ Α b c)
    (hw : a.WellFormedL D Δ) (focus : Bool)
    (hlA : a.Closed := by lcv_close) (hlC : c.Closed := by lcv_close) :
    SubtypeTF D Δ Γ Α a c := by
  have hlB : b.Closed := (h₀.erase.closed_iff hD).mp hlA
  have small : ∀ k < (if focus then n else m), TFHeightComposable D Δ k := by
    intro k hk Γ' Α' x y hx
    constructor
    · intro hwx z hlx hlz hyz
      obtain ⟨r, hz⟩ := hyz.hasHeight
      exact SubtypeTFHeight.cut hD hx hz hwx true hlx hlz
    · intro hwy z hlz hly hzx
      obtain ⟨r, hz⟩ := hzx.hasHeight
      have hwx := (hx.erase.wellFormedL_iff hD).mpr hwy
      have hwz := (hzx.wellFormedL_iff hD).mpr hwx
      exact SubtypeTFHeight.cut hD hz hx hwz false hlz hly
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
      | resLoanLeft he hp hc hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he₁ hm hl g =>
          subst he₀; subst he₁
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRightForget _ he | mutLoanRight _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ _ he | adtStruct _ _ he | adtStructAdt _ _ he | fnPtr _ he
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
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
      | resLoanLeft he hp hc hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he₁ hm hl g =>
          subst he₀; subst he₁
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRightForget _ he | mutLoanRight _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ _ he | adtStruct _ _ he | adtStructAdt _ _ he | fnPtr _ he
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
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
      | resLoanLeft he hp hc hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRightForget _ he | mutLoanRight _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ _ he | adtStruct _ _ he | adtStructAdt _ _ he | fnPtr _ he
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | literalValue he₀ he₁ =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | literalValue he₀ he =>
          rename_i lit
          cases lit with
          | bool b => simp [Literal.Val.toType, Literal.Val.ty] at he
          | int τ_int v => simp [Literal.Val.toType, Literal.Val.ty] at he
      | symbolicElim he₀ he =>
          cases he
          exact .symbolicLeft he₀ (.literalValue rfl he₁)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | symbolicSubtype _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRightForget _ he | mutLoanRight _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ _ he | adtStruct _ _ he | adtStructAdt _ _ he | fnPtr _ he
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | ifThenElse he₀ he₁ h₀' h₁' =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | ifThenElse he₀ he g₀ g₁ =>
          cases he
          subst he₀
          have hr := Ty.WellFormedL.ifThenElse_iff.mp hw
          exact .ifThenElse rfl he₁
            (SubtypeTFHeight.cut hD g₀ h₀' hr.2.1 focus)
            (SubtypeTFHeight.cut hD g₁ h₁' hr.2.2 focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRightForget _ he | mutLoanRight _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ _ he | adtStruct _ _ he | adtStructAdt _ _ he | fnPtr _ he
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | resLoanRight he hd hpc hcf g hwp hwc =>
      exact .resLoanRight he hd hpc hcf (SubtypeTFHeight.cut hD h₀ g hw focus) hwp hwc
  | resBorrowRight he g hwf =>
      exact .resBorrowRight he (SubtypeTFHeight.cut hD h₀ g hw focus) hwf
  | resLoanLeft he hpc₀ hcf₀ hsub hce hguard h =>
      subst he
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he hα hβ gp gc gf hwpb =>
          injection he
          subst_free
          have hr := Ty.WellFormedL.resLoan_iff.mp hw
          have gc' := gc.erase.toSubtype
          refine .resLoanLeft rfl hr.1 (hr.1.symm.trans hr.2.1)
            (Subtype.trans gc' (hsub.retarget_alpha (AlphaRetarget.filterLe_le hα)))
            ((gc'.toCompatRec hD hr.2.2.2.1).trans hce) (hguard.guardPre gp.erase.toSubtype)
            (SubtypeTFHeight.cut hD (.mutLoan rfl rfl hβ gf) h
              (Ty.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2) focus)
            (gp.erase.toSubtype.wf_fwd hD hwpb)
      | resLoanRight he hd hpc hcf g =>
          injection he
          subst_free
          exact SubtypeTFHeight.cut hD g h hw focus
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRight he | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRightForget _ he
      | mutLoanRight _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ _ he | adtStruct _ _ he | adtStructAdt _ _ he | fnPtr _ he
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | resBorrowLeft he hd h =>
      subst he
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he hα hβ gp gf hwfb =>
          injection he
          subst_free
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl (LftDead.leDead hd hα)
            (SubtypeTFHeight.cut hD
              (.mutBorrow rfl rfl hβ gf gp hwfb) h
              (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | resBorrowRight he g =>
          injection he
          subst_free
          exact SubtypeTFHeight.cut hD g h hw focus
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRight he | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRightForget _ he
      | mutLoanRight _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ _ he | adtStruct _ _ he | adtStructAdt _ _ he | fnPtr _ he
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | resLoan he₀ he₁ hα hβ hp hc hf hwpc =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have hfinal := (hright.erase.wellFormedL_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he gα gβ gp gc gf =>
          injection he
          subst_free
          have hr := Ty.WellFormedL.resLoan_iff.mp hw
          have hz := Ty.WellFormedL.resLoan_iff.mp hfinal
          exact .resLoan rfl rfl (.trans hα gα) (.trans gβ hβ)
            (SubtypeTFHeight.cut hD hp gp hz.2.2.1 (!focus))
            (SubtypeTFHeight.cut hD gc (hc.retarget (AlphaRetarget.filterLe_le gα))
              hr.2.2.2.1 focus)
            (SubtypeTFHeight.cut hD gf hf hr.2.2.2.2 focus) hwpc
      | resLoanRight he hd hpc hcf g _ hwcb =>
          injection he
          subst_free
          have hz := Ty.WellFormedL.resLoan_iff.mp hfinal
          exact .resLoanRight rfl (LftDead.leDead hd hα) hz.1 (hz.1.symm.trans hz.2.1)
            (SubtypeTFHeight.cut hD g (.mutLoan rfl rfl hβ hf) hw focus) hwpc
            (hc.erase.toSubtype.wf_fwd hD hwcb)
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRight he | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRightForget _ he
      | mutLoanRight _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ _ he | adtStruct _ _ he | adtStructAdt _ _ he | fnPtr _ he
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | resBorrow he₀ he₁ hα hβ hp hf hwfc =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have hfinal := (hright.erase.wellFormedL_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he gα gβ gp gf =>
          injection he
          subst_free
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          have hz := Ty.WellFormedL.resBorrow_iff.mp hfinal
          exact .resBorrow rfl rfl (.trans gα hα) (.trans hβ gβ)
            (SubtypeTFHeight.cut hD gp (hp.retarget (AlphaRetarget.filterLe_le gβ)) hr.2.1 focus)
            (SubtypeTFHeight.cut hD hf gf hz.2.2 (!focus)) hwfc
      | resBorrowRight he g _ =>
          injection he
          subst_free
          exact .resBorrowRight rfl
            (SubtypeTFHeight.cut hD g (.mutBorrow rfl rfl hβ hf hp hwfc) hw focus) hwfc
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRight he | box _ he | tuple _ he | bot _ he | mutBorrowDeadRight he | shrBorrowDeadRight he
      | mutLoanRightForget _ he
      | mutLoanRight _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ _ he | adtStruct _ _ he | adtStructAdt _ _ he | fnPtr _ he
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | refl he =>
      subst he
      exact h₀.erase
  | mutBorrow he₀ he₁ hle hp hc hwpc =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have right : SubtypeTF D Δ Γ Α b c := .mutBorrow he₀ he₁ hle hp.erase hc.erase hwpc
      have hfinal := (right.wellFormedL_iff hD).mp hmid
      have hcompat := right.toCompat hD hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow he₀ he hl gp gc =>
          injection he
          subst_free
          exact .mutBorrow rfl rfl (LftLe.trans hle hl)
            (SubtypeTFHeight.cut hD hp gp (Ty.WellFormedL.mutBorrow_iff.mp hfinal).2.1 (!focus))
            (SubtypeTFHeight.cut hD gc (hc.retarget (AlphaRetarget.filterLe_le hl))
              (Ty.WellFormedL.mutBorrow_iff.mp hw).2.2 focus) hwpc
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc hwpc)
              (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he hd hf _ hcomp =>
          injection he
          subst_free
          exact .mutBorrowDeadRight rfl (LftDead.leDead hd hle) hf
            (Ty.WellFormedL.mutBorrow_iff.mp hfinal).1 (hcomp.trans hcompat)
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc hwpc)
              (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc hwpc)
              (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | shrBorrow he₀ he₁ hle hs =>
      have right : SubtypeTF D Δ Γ Α b c := .shrBorrow he₀ he₁ hle hs
      have hcompat := right.toCompat hD ((h₀.erase.wellFormedL_iff hD).mp hw)
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow he₀ he hl g =>
          injection he
          subst_free
          exact .shrBorrow rfl rfl (LftLe.trans hle hl) (SubtypeM.trans g hs)
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright
              (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he hd hf hcomp =>
          injection he
          subst_free
          exact .shrBorrowDeadRight rfl (LftDead.leDead hd hle) hf (hcomp.trans hcompat)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright
              (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright
              (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | mutLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan he₀ he hl g =>
          injection he
          subst_free
          exact .mutLoan rfl rfl (LftLe.trans hl hle)
            (SubtypeTFHeight.cut hD g h (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget he₀ he g hf =>
          injection he
          subst_free
          exact .mutLoanRightForget rfl rfl
            (SubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.kill_le hle) AlphaRetarget.same)
              (h.transport (Nat.le_refl _) (Ctx.Le.kill_self Γ _) AlphaRetarget.same)
              hw focus) hf
      | mutLoanRight he₀ he g =>
          injection he
          subst_free
          exact .mutLoanRight rfl rfl (SubtypeTFHeight.cut hD g h hw focus)
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | shrLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          injection he
          subst_free
          exact .shrLoan rfl rfl (LftLe.trans hl hle)
            (SubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_le hle))
              h (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight he₀ he g =>
          injection he
          subst_free
          exact .shrLoanRight rfl rfl
            (SubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_le hle))
              h hw focus)
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | shrLoanSubsumed he₀ he₁ hm hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanSubsumed rfl he₁ hm hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          injection he
          subst_free
          exact .shrLoanSubsumed rfl rfl hm (LftLe.trans hl hle)
            (SubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ)
                (AlphaRetarget.same.insert_head (Or.inr ⟨_, hm, hle⟩)))
              h (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm' hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm' hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight he₀ he g =>
          injection he
          subst_free
          exact SubtypeTFHeight.cut hD
            (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ)
              (AlphaRetarget.same.insert_head (Or.inr ⟨_, hm, hle⟩)))
            h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | box he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .box rfl he₁ h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hle g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hle
            (SubtypeTFHeight.cut hD g (.box rfl he₁ h)
              (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box he₀ he g =>
          cases he
          subst he₀
          exact .box rfl he₁
            (SubtypeTFHeight.cut hD g h (Ty.WellFormedL.box_iff.mp hw) focus)
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.box rfl he₁ h)
              (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.box rfl he₁ h)
              (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | tuple he₀ he₁ hlen h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .tuple rfl he₁ hlen (fun i hi => (h i hi).erase)
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple he₀ he hn g =>
          cases he
          subst he₀
          exact .tuple rfl he₁ (hn.trans hlen) (fun i hi =>
            SubtypeTFHeight.cut hD (g i hi) (h i (by omega))
              (Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi)) focus)
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | fnPtr he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hsub hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hsub hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .fnPtr rfl he₁ h
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hle g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hle
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
      | fnPtr he₀ he h' =>
          cases he
          subst he₀
          exact .fnPtr rfl he₁ (SubtypeM.trans h' h)
  | bot he₀ he₁ hf hc hwb =>
      subst he₀
      exact .bot rfl he₁ (Forgettable.of_subtypeRecCS h₀.erase.toSubtype hf)
        (hc.trans (h₀.erase.toCompat hD hw).symm) hwb
  | mutBorrowDeadRight he hd hf hpc hc =>
      exact .mutBorrowDeadRight he hd (Forgettable.of_subtypeRecCS h₀.erase.toSubtype hf) hpc
        ((h₀.erase.toCompat hD hw).trans hc)
  | shrBorrowDeadRight he hd hf hc =>
      exact .shrBorrowDeadRight he hd (Forgettable.of_subtypeRecCS h₀.erase.toSubtype hf)
        ((h₀.erase.toCompat hD hw).trans hc)
  | mutLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan he₀ he hl g =>
          injection he
          subst_free
          exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hd hl)
            (SubtypeTFHeight.cut hD g h (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget he₀ he g hf =>
          injection he
          subst_free
          exact SubtypeTFHeight.cut hD
            (g.transport (Nat.le_refl _) (Ctx.Le.kill_dead hd) AlphaRetarget.same) h hw focus
      | mutLoanRight he₀ he g =>
          injection he
          subst_free
          exact SubtypeTFHeight.cut hD g h hw focus
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | shrLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          injection he
          subst_free
          exact .shrLoanDeadLeft rfl rfl (LftDead.leDead hd hl)
            (SubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_dead hd))
              h (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight he₀ he g =>
          injection he
          subst_free
          exact SubtypeTFHeight.cut hD
            (g.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_dead hd))
            h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
  | mutLoanRightForget he₀ he₁ h hf =>
      subst he₀
      exact .mutLoanRightForget rfl he₁
        (SubtypeTFHeight.cut hD
          (h₀.transport (Nat.le_refl _) (Ctx.Le.kill_self Γ _) AlphaRetarget.same)
          h hw focus)
        (Forgettable.of_subtypeRecCS h₀.erase.toSubtype hf)
  | mutLoanRight he₀ he₁ h =>
      subst he₀
      exact .mutLoanRight rfl he₁ (SubtypeTFHeight.cut hD h₀ h hw focus)
  | shrLoanRight he₀ he₁ h =>
      subst he₀
      exact .shrLoanRight rfl he₁
        (SubtypeTFHeight.cut hD
          (h₀.transport (Nat.le_refl _) (Ctx.Le.refl Γ) (AlphaRetarget.same.insert_right _))
          h hw focus)
  | adt he₀ he₁ hd hnα hl hnτ hτ hcall hwT hwS =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀; subst he₁
      cases focus with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at small
          have hc := SubtypeTF.adt_comp_of_smaller hD small (by omega)
            hd hmid hnα hl hnτ hτ hcall (Tys.wf_of_getElem hwS) (Tys.wf_of_getElem hwT)
          exact hc.2.1 Variance.le_refl (Ctx.Le.refl Γ) (by lcv_close) (by lcv_close) h₀.erase
      | true =>
          simp only [↓reduceIte] at small
          have hargs := (Ty.WellFormedL.adt_iff.mp hmid).2
          cases h₀ with
          | symbolicLeft he g =>
              subst he
              exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) true)
          | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
          | ifThenElse _ he => cases he
          | resLoan _ he _ _ _ _ _ => cases he
          | resBorrow _ he _ _ _ _ => cases he
          | resLoanRight he _ _ _ _ => cases he
          | resBorrowRight he _ => cases he
          | fnPtr _ he _ => cases he
          | resLoanLeft he hpc hcf hs hce hf g hwL =>
              subst he
              exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
                (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) true) hwL
          | resBorrowLeft he hd g =>
              subst he
              have hr := Ty.WellFormedL.resBorrow_iff.mp hw
              exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
                (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) true)
          | refl he => subst he; exact hright.erase
          | mutBorrow _ he _ _ _ => cases he
          | shrBorrow _ he _ _ => cases he
          | mutLoan _ he _ _ => cases he
          | shrLoan _ he _ _ => cases he
          | shrLoanSubsumed he₀ he hm hl' g =>
              subst he₀; subst he
              exact .shrLoanSubsumed rfl rfl hm hl'
                (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) true)
          | box _ he _ => cases he
          | tuple _ he _ _ => cases he
          | bot _ he _ _ => cases he
          | mutBorrowDeadRight he _ _ _ _ => cases he
          | shrBorrowDeadRight he _ _ _ => cases he
          | mutLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .mutLoanDeadLeft rfl rfl hd'
                (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) true)
          | shrLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .shrLoanDeadLeft rfl rfl hd'
                (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) true)
          | mutLoanRightForget _ he _ _ => cases he
          | mutLoanRight _ he _ => cases he
          | shrLoanRight _ he _ => cases he
          | adt he₀ he hd' hnα' hl' hnσ g hcall' hwT₀ hwS₀ =>
              injection he
              subst_free
              have hc := SubtypeTF.adt_comp_of_smaller hD small (by omega)
                hd' hw hnα' hl' hnσ g hcall' (Tys.wf_of_getElem hwS₀) (Tys.wf_of_getElem hwT₀)
              exact hc.1 Variance.le_refl (Ctx.Le.refl Γ) (by lcv_close) (by lcv_close) hright.erase
          | variantsAdt he₀' he h' hd' hex' hlen' g' =>
              injection he
              subst_free
              obtain rfl := hd'.unique hd
              refine .variantsAdt rfl rfl (SubtypeM.trans h' hright.erase.toSubtype) hd hex'
                (fun i υs hi => ?_) (fun i υs hi k hk hk' => ?_)
              · rw [hlen' i υs hi]
                simp only [TypeDecl.fieldTypes_eq_substDecl, List.length_map]
              · exact (small _ (by omega) (g' i υs hi k hk (by
                  simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk'))).1
                  (Ty.WellFormedL.variants_field hw hi hk) (Ty.Closed.variants_field hlA hi hk)
                      (by lcv_close)
                  (SubtypeTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) hcall (Tys.wf_of_getElem hwS)
                    (Tys.wf_of_getElem hwT) i k (by
                      simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk'))
          | variants _ he | consVariants _ he | adtVariants _ he | variantsStruct _ he
              | variantsCons _ he => cases he
          | cons _ he _ _ _ _ => cases he
          | consAdt harity he₀ he hd' hnα' hnσ hc hwf₀ hi hex hf hnυ g =>
              injection he
              subst_free
              obtain rfl := hd'.unique hd
              refine .consAdt (by grind) rfl rfl hd (by omega) (hnσ.trans hnτ) ?_
                (fun j hj => hwT j (by omega)) hi hex rfl ?_ ?_
              · intro j hj
                exact (hc j hj).trans ((hτ j (by omega)).erase.compat hD
                  (hargs _ (List.getElem_mem (by omega))))
              · simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hnυ
              · intro k hk
                exact (small _ (by omega) (g k hk)).1
                  ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) (by lcv_close) (by lcv_close)
                  (SubtypeTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) hcall (Tys.wf_of_getElem hwS)
                    (Tys.wf_of_getElem hwT) _ k (by omega))
          | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
          | adtStructAdt harity he₀ he hd' hone hex hnα₀ hnα₁ hnσ hc hwf₀ g hwsA =>
              injection he
              subst_free
              obtain rfl := hd'.unique hd
              refine .adtStructAdt (by grind) rfl rfl hd hone hex hnα₀ (by omega) (hnσ.trans hnτ) ?_
                (fun j hj => hwT j (by omega)) ?_ hwsA
              · intro j hj
                exact (hc j hj).trans ((hτ j (by omega)).erase.compat hD
                  (hargs _ (List.getElem_mem (by omega))))
              · intro k hk
                exact (small _ (by omega) (g k hk)).1
                  (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) (by lcv_close) (by lcv_close)
                  (SubtypeTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) hcall (Tys.wf_of_getElem hwS)
                    (Tys.wf_of_getElem hwT) 0 k (by
                      simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk))
  | cons he₀ he₁ hnτ hc hnυ hυ hwT =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .cons rfl he₁ (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus) hwT
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct harity he₀ he hd hnα hone hex hnσ hg htf hnᵥ g hwsA _ =>
        cases he
        subst he₀; subst htf
        exact .adtStruct (by grind) rfl he₁ hd hnα hone hex (hnσ.trans hnτ)
          (fun j hj => (hg j hj).trans (hc j (by omega))) rfl (hnᵥ.trans hnυ)
          (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus) hwsA hwT
      | variantsStruct he₀' he h' hd' hone' hex0' hlen' g' =>
          cases he
          subst he₀'
          exact .variantsStruct rfl he₁ (SubtypeM.trans h' hright.erase.toSubtype) hd' hone' hex0'
            (fun ws hws => (hlen' ws hws).trans hnυ)
            (fun ws hws k hk hk₂ => SubtypeTFHeight.cut hD
              (g' ws hws k hk (by have := hlen' ws hws; omega))
              (hυ k (by have := hlen' ws hws; omega)) (Ty.WellFormedL.variants_field hw hws hk)
                  focus
              (Ty.Closed.variants_field hlA hws hk) (by lcv_close))
      | variantsCons he₀' he h' hnone' hlen' g' =>
          cases he
          subst he₀'
          exact .variantsCons rfl he₁ (SubtypeM.trans h' hright.erase.toSubtype) hnone'
            (fun ws hws => (hlen' ws hws).trans hnυ)
            (fun ws hws k hk hk₂ => SubtypeTFHeight.cut hD
              (g' ws hws k hk (by have := hlen' ws hws; omega))
              (hυ k (by have := hlen' ws hws; omega)) (Ty.WellFormedL.variants_field hw hws hk)
                  focus
              (Ty.Closed.variants_field hlA hws hk) (by lcv_close))
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | consAdt harity he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ hυ =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .consAdt (by simpa using harity) rfl he₁ hd hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) hwf hi hex hf (hnᵥ.trans hnυ)
            (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct harity' he₀ he hd' hnα' hone hex₀ hnσ hg htf hnᵥ g hwsA _ =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀; subst htf; subst hf
          exact .adtStructAdt (by grind) rfl he₁ hd hone hex₀ hnα' hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) hwf
            (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus) hwsA
      | variantsStruct he₀' he h' hd' hone' hex0' hlen' g' =>
          cases he
          subst he₀' hf
          obtain rfl := hd'.unique hd
          refine .variantsAdt rfl he₁ (SubtypeM.trans h' hright.erase.toSubtype) hd
            (fun i υs hi => ?_) (fun i υs hi => ?_) (fun i υs hi k hk hk' => ?_)
          · obtain rfl := variants_index_zero hw hd hone' hi
            exact hex
          · obtain rfl := variants_index_zero hw hd hone' hi
            exact (hlen' υs hi).trans hnυ
          · obtain rfl := variants_index_zero hw hd hone' hi
            have hl₁ := hlen' υs hi
            exact SubtypeTFHeight.cut hD (g' υs hi k hk (hl₁ ▸ hk)) (hυ k (hl₁ ▸ hk))
              (Ty.WellFormedL.variants_field hw hi hk) focus (Ty.Closed.variants_field hlA hi hk)
              (by lcv_close)
      | variantsCons he₀' he h' hnone' hlen' g' =>
          cases he
          subst he₀' hf
          refine .variantsAdt rfl he₁ (SubtypeM.trans h' hright.erase.toSubtype) hd
            (fun i υs hx => ?_) (fun i υs hx => ?_) (fun i υs hx k hk hk' => ?_)
          · obtain rfl := variants_index_of_none hnone' hx
            exact hex
          · obtain rfl := variants_index_of_none hnone' hx
            exact (hlen' υs hx).trans hnυ
          · obtain rfl := variants_index_of_none hnone' hx
            have hl₁ := hlen' υs hx
            exact SubtypeTFHeight.cut hD (g' υs hx k hk (hl₁ ▸ hk)) (hυ k (hl₁ ▸ hk))
              (Ty.WellFormedL.variants_field hw hx hk) focus (Ty.Closed.variants_field hlA hx hk)
              (by lcv_close)
      | variants _ he | consVariants _ he | variantsAdt _ he | adtVariants _ he => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | adtStruct harity he₀ he₁ hd hnα hone hex hnτ hc hf hnυ hυ hwsB hwT =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀; subst hf
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα' hl hnσ g hcall hwT₀ hwS₀ =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SubtypeTF.adt_comp_of_smaller hD small (by omega)
                hd hw hnα' hl hnσ g hcall (Tys.wf_of_getElem hwS₀)
                (Tys.wf_of_getElem hwT₀)).1 Variance.le_refl (Ctx.Le.refl Γ)
                  (by lcv_close) (by lcv_close) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStruct (by simpa using harity) rfl rfl hd (by omega) hone hex (hnσ.trans hnτ) ?_ rfl ?_ ?_
                hwS₀ hwT
              · intro j hj
                exact ((g j hj).erase.compat hD
                  ((Ty.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj))).trans
                  (hc j (by omega))
              · simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hnυ
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedL_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedL hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk))
                exact (small _ (by omega) hfield).2 hwt (by lcv_close) (by lcv_close)
                  (SubtypeTF.adt_fields hD hd hw hnα' hl hnσ
                    (fun j hj => (g j hj).erase) hcall (Tys.wf_of_getElem hwS₀)
                    (Tys.wf_of_getElem hwT₀) 0 k hk)
      | variantsAdt he₀' he h' hd' hex' hlen' g' =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          refine .variantsStruct rfl rfl (SubtypeM.trans h' hright.erase.toSubtype) hd hone hex
            (fun ws hws => (hlen' 0 ws hws).trans hnυ) (fun ws hws k hk hk₂ => ?_)
          have hl₁ := hlen' 0 ws hws
          exact SubtypeTFHeight.cut hD (g' 0 ws hws k hk (hl₁ ▸ hk)) (hυ k (hl₁ ▸ hk))
            (Ty.WellFormedL.variants_field hw hws hk) focus (Ty.Closed.variants_field hlA hws hk)
            (by lcv_close)
      | variants _ he | consVariants _ he | adtVariants _ he | variantsStruct _ he
          | variantsCons _ he => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt harity' he₀ he hd' hnα' hnσ hg hwf₀ hi _ htf hnᵥ g =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          exact .cons rfl rfl (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus) hwT
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt harity' he₀ he hd' hone' _ hnα₀ hnα₁ hnσ hg hwf₀ g hwsA =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          refine .adtStruct (by simpa using harity) rfl rfl hd hnα₀ hone hex (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) rfl ?_ ?_ hwsA hwT
          · simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hnυ
          · intro k hk
            exact SubtypeTFHeight.cut hD (g k hk) (hυ k (by
              simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk))
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus
  | adtStructAdt harity he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf hυ hwsB =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα₀ hl hnσ g hcall hwT₀ hwS₀ =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SubtypeTF.adt_comp_of_smaller hD small (by omega)
                hd hw hnα₀ hl hnσ g hcall (Tys.wf_of_getElem hwS₀)
                (Tys.wf_of_getElem hwT₀)).1 Variance.le_refl (Ctx.Le.refl Γ)
                  (by lcv_close) (by lcv_close) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStructAdt (by simpa using harity) rfl rfl hd hone hex (by omega) hnα' (hnσ.trans hnτ) ?_ hwf ?_
                hwS₀
              · intro j hj
                exact ((g j hj).erase.compat hD
                  ((Ty.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj))).trans
                  (hc j (by omega))
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedL_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedL hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk))
                exact (small _ (by omega) hfield).2 hwt (by lcv_close) (by lcv_close)
                  (SubtypeTF.adt_fields hD hd hw hnα₀ hl hnσ
                    (fun j hj => (g j hj).erase) hcall (Tys.wf_of_getElem hwS₀)
                    (Tys.wf_of_getElem hwT₀) 0 k hk)
      | variantsAdt he₀' he h' hd' hex' hlen' g' =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          refine .variantsAdt rfl rfl (SubtypeM.trans h' hright.erase.toSubtype) hd hex'
            (fun i υs hi => ?_) (fun i υs hi k hk hk' => ?_)
          · obtain rfl := variants_index_zero hw hd hone hi
            rw [hlen' 0 υs hi]
            simp only [TypeDecl.fieldTypes_eq_substDecl, List.length_map]
          · obtain rfl := variants_index_zero hw hd hone hi
            have hk₁ := (hlen' 0 υs hi) ▸ hk
            exact SubtypeTFHeight.cut hD (g' 0 υs hi k hk hk₁) (hυ k hk₁)
              (Ty.WellFormedL.variants_field hw hi hk) focus (Ty.Closed.variants_field hlA hi hk)
              (by lcv_close)
      | variants _ he | consVariants _ he | adtVariants _ he | variantsStruct _ he
          | variantsCons _ he => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt harity' he₀ he hd' hnα₀ hnσ hg hwf₀ hi _ htf hnυ g =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          refine .consAdt (by grind) rfl rfl hd hnα' (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) hwf (by omega) hex rfl ?_ ?_
          · simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hnυ
          · intro k hk
            exact SubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt harity' he₀ he hd' hone' _ hnα₀ hnα₁ hnσ hg hwf₀ g hwsA =>
        injection he
        subst_free
        obtain rfl := hd'.unique hd
        exact .adtStructAdt (by simpa using harity) rfl rfl hd hone hex hnα₀ hnα' (hnσ.trans hnτ)
          (fun j hj => (hg j hj).trans (hc j (by omega))) hwf
          (fun k hk => SubtypeTFHeight.cut hD (g k hk) (hυ k (by
            simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk))
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus) hwsA
  | variants he₀ he₁ h hnone hlen g =>
      have hleft := h₀
      subst he₀ he₁
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | variantsAdt _ he => cases he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
      | variants he₀' he h' hnone' hlen' g' =>
          cases he
          subst he₀'
          refine .variants rfl rfl (SubtypeM.trans h' h) (fun i hi => hnone i (hnone' i hi))
            (fun i υs υs₂ hi => ?_) (fun i υs υs₂ hi k hk hk₂ => ?_)
          · obtain ⟨υs₁, hυs₁⟩ := Option.ne_none_iff_exists'.mp (hnone' i (by simp [hi.1]))
            exact (hlen' i υs υs₁ ⟨hi.1, hυs₁⟩).trans (hlen i υs₁ υs₂ ⟨hυs₁, hi.2⟩)
          · obtain ⟨υs₁, hυs₁⟩ := Option.ne_none_iff_exists'.mp (hnone' i (by simp [hi.1]))
            have hl₁ := hlen' i υs υs₁ ⟨hi.1, hυs₁⟩
            exact SubtypeTFHeight.cut hD (g' i υs υs₁ ⟨hi.1, hυs₁⟩ k hk (hl₁ ▸ hk))
              (g i υs₁ υs₂ ⟨hυs₁, hi.2⟩ k (hl₁ ▸ hk) hk₂) (Ty.WellFormedL.variants_field hw hi.1 hk)
                  focus
              (Ty.Closed.variants_field hlA hi.1 hk) (Ty.Closed.variants_field hlC hi.2 hk₂)
      | consVariants he₀' he h' hl' hlen' g' =>
          cases he
          subst he₀'
          obtain ⟨υs₂, hυs₂⟩ := Option.ne_none_iff_exists'.mp (hnone _
              (Option.ne_none_iff_exists'.mpr ⟨_, hl'⟩))
          have hl₂ := hlen _ _ _ ⟨hl', hυs₂⟩
          exact .consVariants rfl rfl (SubtypeM.trans h' h) hυs₂ (hlen'.trans hl₂)
            (fun k hk => SubtypeTFHeight.cut hD (g' k hk)
              (g _ _ _ ⟨hl', hυs₂⟩ k (hlen' ▸ hk) (hl₂ ▸ hlen' ▸ hk))
              ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus (by lcv_close)
              (Ty.Closed.variants_field hlC hυs₂ (hl₂ ▸ hlen' ▸ hk)))
      | adtVariants he₀' he h' hd' hone' hex0' hl' hlen' g' =>
          cases he
          subst he₀'
          obtain ⟨υs₂, hυs₂⟩ := Option.ne_none_iff_exists'.mp (hnone _
              (Option.ne_none_iff_exists'.mpr ⟨_, hl'⟩))
          have hl₂ := hlen _ _ _ ⟨hl', hυs₂⟩
          exact .adtVariants rfl rfl (SubtypeM.trans h' h) hd' hone' hex0' hυs₂ (hlen'.trans hl₂)
            (fun k hk => SubtypeTFHeight.cut hD (g' k hk)
              (g _ _ _ ⟨hl', hυs₂⟩ k (hlen' ▸ hk) (hl₂ ▸ hlen' ▸ hk))
              (TypeDecl.fieldTypes_wellFormedL hD hd' hw k hk) focus (by lcv_close)
              (Ty.Closed.variants_field hlC hυs₂ (hl₂ ▸ hlen' ▸ hk)))
  | consVariants he₀ he₁ h hl hlen g =>
      have hleft := h₀
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀ he₁
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | variants _ he => cases he
      | consVariants _ he => cases he
      | variantsAdt _ he => cases he
      | adtVariants _ he => cases he
      | cons he₀' he hnσ hg hnᵥ g' _ =>
          cases he
          subst he₀'
          exact .consVariants rfl rfl (SubtypeM.trans hleft.erase.toSubtype h) hl (hnᵥ.trans hlen)
            (fun k hk => SubtypeTFHeight.cut hD (g' k hk) (g k (hnᵥ ▸ hk))
              ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus (by lcv_close)
              (Ty.Closed.variants_field hlC hl (hlen ▸ hnᵥ ▸ hk)))
      | adtStruct harity' he₀' he hd' hnα hone hex₁ hnσ hg htf hnᵥ g' hwsA _ =>
          cases he
          subst he₀' htf
          exact .adtVariants rfl rfl (SubtypeM.trans hleft.erase.toSubtype h) hd' hone hex₁ hl
            (hnᵥ.trans hlen)
            (fun k hk => SubtypeTFHeight.cut hD (g' k hk) (g k (hnᵥ ▸ hk))
              (TypeDecl.fieldTypes_wellFormedL hD hd' hw k hk) focus (by lcv_close)
              (Ty.Closed.variants_field hlC hl (hlen ▸ hnᵥ ▸ hk)))
      | variantsStruct he₀' he h' hd' hone' hex0' hlen' g' =>
          cases he
          subst he₀'
          refine .variants rfl rfl (SubtypeM.trans h' h) (fun i hi => ?_)
            (fun i ws υs₂ hi => ?_) (fun i ws υs₂ hi k hk hk₂ => ?_)
          · obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hi
            obtain rfl := variants_index_zero hw hd' hone' hws
            simp [hl]
          · obtain rfl := variants_index_zero hw hd' hone' hi.1
            obtain rfl := Option.some.inj (hl.symm.trans hi.2)
            exact (hlen' ws hi.1).trans hlen
          · obtain rfl := variants_index_zero hw hd' hone' hi.1
            obtain rfl := Option.some.inj (hl.symm.trans hi.2)
            have hl₁ := hlen' ws hi.1
            exact SubtypeTFHeight.cut hD (g' ws hi.1 k hk (hl₁ ▸ hk)) (g k (hl₁ ▸ hk))
              (Ty.WellFormedL.variants_field hw hi.1 hk) focus
                  (Ty.Closed.variants_field hlA hi.1 hk)
              (Ty.Closed.variants_field hlC hi.2 hk₂)
      | variantsCons he₀' he h' hnone' hlen' g' =>
          cases he
          subst he₀'
          refine .variants rfl rfl (SubtypeM.trans h' h) (fun i hi => ?_)
            (fun i ws υs₂ hi => ?_) (fun i ws υs₂ hi k hk hk₂ => ?_)
          · obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hi
            obtain rfl := variants_index_of_none hnone' hws
            simp [hl]
          · obtain rfl := variants_index_of_none hnone' hi.1
            obtain rfl := Option.some.inj (hl.symm.trans hi.2)
            exact (hlen' ws hi.1).trans hlen
          · obtain rfl := variants_index_of_none hnone' hi.1
            obtain rfl := Option.some.inj (hl.symm.trans hi.2)
            have hl₁ := hlen' ws hi.1
            exact SubtypeTFHeight.cut hD (g' ws hi.1 k hk (hl₁ ▸ hk)) (g k (hl₁ ▸ hk))
              (Ty.WellFormedL.variants_field hw hi.1 hk) focus
                  (Ty.Closed.variants_field hlA hi.1 hk)
              (Ty.Closed.variants_field hlC hi.2 hk₂)
  | variantsAdt he₀ he₁ h hdS hexS hlen g =>
      have hleft := h₀
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have hwc := (hright.erase.wellFormedL_iff hD).mp hmid
      subst he₀ he₁
      obtain ⟨⟨T_d', hd', hα₂, harity₂⟩, hargs₂⟩ := Ty.WellFormedL.adt_iff.mp hwc
      obtain rfl := hdS.unique hd'
      have hc₂ : ∀ τ ∈ _, Ty.Closed τ := Tys.LC_iff.mp hlC.2
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | variantsAdt _ he => cases he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
      | variants he₀' he h' hnone' hlen' g' =>
          cases he
          subst he₀'
          refine .variantsAdt rfl rfl (SubtypeM.trans h' h) hdS (fun i υs hi => ?_)
            (fun i υs hi => ?_) (fun i υs hi k hk hk₂ => ?_)
          · obtain ⟨υs₁, hυs₁⟩ := Option.ne_none_iff_exists'.mp (hnone' i (by simp [hi]))
            exact hexS i υs₁ hυs₁
          · obtain ⟨υs₁, hυs₁⟩ := Option.ne_none_iff_exists'.mp (hnone' i (by simp [hi]))
            exact (hlen' i υs υs₁ ⟨hi, hυs₁⟩).trans (hlen i υs₁ hυs₁)
          · obtain ⟨υs₁, hυs₁⟩ := Option.ne_none_iff_exists'.mp (hnone' i (by simp [hi]))
            have hl₁ := hlen' i υs υs₁ ⟨hi, hυs₁⟩
            exact SubtypeTFHeight.cut hD (g' i υs υs₁ ⟨hi, hυs₁⟩ k hk (hl₁ ▸ hk))
              (g i υs₁ hυs₁ k (hl₁ ▸ hk) hk₂) (Ty.WellFormedL.variants_field hw hi hk) focus
              (Ty.Closed.variants_field hlA hi hk) (by lcv_close)
      | consVariants he₀' he h' hl' hlen' g' =>
          cases he
          subst he₀'
          have hcore := SubtypeM.trans h' h
          obtain ⟨hlenτ, hcompat⟩ := SubtypeTF.argsCompat_of_core hD hcore hw hlA
            (by simp only [Ty.shape]; rfl) (by simp only [Ty.shape])
                (Ty.WellFormedL.cons_iff.mp hw).1
            hargs₂ (Tys.LC_iff.mp hlA.1) hc₂
          exact .consAdt harity₂.symm rfl rfl hdS (by simpa using hα₂.symm) hlenτ hcompat
            (fun j hj => Ty.WellFormed.iff_closed_L.mpr
              ⟨hc₂ _ (List.getElem_mem hj), hargs₂ _ (List.getElem_mem hj)⟩)
            (Ty.WellFormedL.variants_lt_ctors hmid hdS hl') (hexS _ _ hl') rfl
            (hlen'.trans (hlen _ _ hl'))
            (fun k hk => SubtypeTFHeight.cut hD (g' k hk)
              (g _ _ hl' k (hlen' ▸ hk) (hlen _ _ hl' ▸ hlen' ▸ hk))
              ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus (by lcv_close)
              (by lcv_close))
      | adtVariants he₀' he h' hd₀ hone' hex0' hl' hlen' g' =>
          cases he
          subst he₀'
          obtain rfl := hdS.unique hd₀
          have hcore := SubtypeM.trans h' h
          obtain ⟨⟨T_d'', hd'', hα₀, harity₀⟩, hargs₀⟩ := Ty.WellFormedL.adt_iff.mp hw
          obtain rfl := hdS.unique hd''
          have hc₀ : ∀ τ ∈ _, Ty.Closed τ := Tys.LC_iff.mp hlA.2
          obtain ⟨hlenτ, hcompat⟩ := SubtypeTF.argsCompat_of_core hD hcore hw hlA
            (by simp only [Ty.shape]; rfl) (by simp only [Ty.shape]) hargs₀ hargs₂ hc₀ hc₂
          refine .adtStructAdt harity₂.symm rfl rfl hdS hone' hex0' (by simpa using hα₀.symm)
            (by simpa using hα₂.symm) hlenτ hcompat
            (fun j hj => Ty.WellFormed.iff_closed_L.mpr
              ⟨hc₂ _ (List.getElem_mem hj), hargs₂ _ (List.getElem_mem hj)⟩)
            (fun k hk => ?_)
            (fun j hj => Ty.WellFormed.iff_closed_L.mpr
              ⟨hc₀ _ (List.getElem_mem hj), hargs₀ _ (List.getElem_mem hj)⟩)
          have hk₁ := hlen' ▸ hk
          exact SubtypeTFHeight.cut hD (g' k hk)
            (g 0 _ hl' k hk₁ (by
              rw [← hlen _ _ hl']; exact hk₁))
            (TypeDecl.fieldTypes_wellFormedL hD hdS hw k hk) focus (by lcv_close) (by lcv_close)
  | adtVariants he₀ he₁ h hdS hone hex0 hl hlen g =>
      have hleft := h₀
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀ he₁
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | cons _ he _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | variants _ he => cases he
      | consVariants _ he => cases he
      | adtVariants _ he => cases he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
      | adt he₀' he hd' hnα' hl'' hnσ g' hcall hwT₀ hwS₀ =>
          injection he
          subst_free
          obtain rfl := hd'.unique hdS
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (SubtypeTF.adt_comp_of_smaller hD small (by omega) hdS hw hnα' hl'' hnσ g'
                hcall (Tys.wf_of_getElem hwS₀) (Tys.wf_of_getElem hwT₀)).1 Variance.le_refl
                (Ctx.Le.refl Γ) hlA hlC hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtVariants rfl rfl (SubtypeM.trans hleft.erase.toSubtype h) hdS hone hex0 hl ?_
                (fun k hk => ?_)
              · rw [← hlen]
                simp only [TypeDecl.fieldTypes_eq_substDecl, List.length_map]
              · have hfield := g k (by
                  simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedL_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedL hD hdS hmid k (by
                    simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk))
                exact (small _ (by omega) hfield).2 hwt (by lcv_close)
                  (Ty.Closed.variants_field hlC hl _)
                  (SubtypeTF.adt_fields hD hdS hw hnα' hl'' hnσ (fun j hj => (g' j hj).erase) hcall
                    (Tys.wf_of_getElem hwS₀) (Tys.wf_of_getElem hwT₀) 0 k hk)
      | consAdt harity' he₀' he hd' hnα' hnσ hg hwf₀ hi _ htf hnᵥ g' =>
          injection he
          subst_free
          obtain rfl := hd'.unique hdS
          have hi0 := Nat.lt_one_iff.mp (hone ▸ hi)
          subst hi0
          exact .consVariants rfl rfl (SubtypeM.trans hleft.erase.toSubtype h) hl (hnᵥ.trans hlen)
            (fun k hk => SubtypeTFHeight.cut hD (g' k hk) (g k (hnᵥ ▸ hk))
              ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus (by lcv_close)
              (Ty.Closed.variants_field hlC hl (hlen ▸ hnᵥ ▸ hk)))
      | variantsAdt he₀' he h' hd' hex' hlen' g' =>
          injection he
          subst_free
          obtain rfl := hd'.unique hdS
          refine .variants rfl rfl (SubtypeM.trans h' h) (fun i hi => ?_)
            (fun i ws υs₂ hi => ?_) (fun i ws υs₂ hi k hk hk₂ => ?_)
          · obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hi
            obtain rfl := variants_index_zero hw hdS hone hws
            simp [hl]
          · obtain rfl := variants_index_zero hw hdS hone hi.1
            obtain rfl := Option.some.inj (hl.symm.trans hi.2)
            exact (hlen' 0 ws hi.1).trans hlen
          · obtain rfl := variants_index_zero hw hdS hone hi.1
            obtain rfl := Option.some.inj (hl.symm.trans hi.2)
            have hl₁ := hlen' 0 ws hi.1
            exact SubtypeTFHeight.cut hD (g' 0 ws hi.1 k hk (hl₁ ▸ hk)) (g k (hl₁ ▸ hk))
              (Ty.WellFormedL.variants_field hw hi.1 hk) focus
                  (Ty.Closed.variants_field hlA hi.1 hk)
              (Ty.Closed.variants_field hlC hl hk₂)
      | adtStructAdt harity' he₀' he hd' hone' _ hnα₀ hnα₁ hnσ hc hwf₀ g' hwsA =>
          injection he
          subst_free
          obtain rfl := hd'.unique hdS
          refine .adtVariants rfl rfl (SubtypeM.trans hleft.erase.toSubtype h) hdS hone hex0 hl ?_
            (fun k hk => ?_)
          · rw [← hlen]
            simp only [TypeDecl.fieldTypes_eq_substDecl, List.length_map]
          · exact SubtypeTFHeight.cut hD (g' k hk) (g k (by
              simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk))
              (TypeDecl.fieldTypes_wellFormedL hD hdS hw k hk) focus (by lcv_close)
              (Ty.Closed.variants_field hlC hl _)
  | variantsStruct he₀ he₁ h hdS hone hex0 hlen g =>
      have hleft := h₀
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have hwc := (hright.erase.wellFormedL_iff hD).mp hmid
      subst he₀ he₁
      obtain ⟨hargs₂, ⟨T_d', hd', harity₂, -⟩, -⟩ := Ty.WellFormedL.cons_iff.mp hwc
      obtain rfl := hdS.unique hd'
      have hc₂ : ∀ τ ∈ _, Ty.Closed τ := Tys.LC_iff.mp hlC.1
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | variantsAdt _ he => cases he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
      | variants he₀' he h' hnone' hlen' g' =>
          cases he
          subst he₀'
          refine .variantsStruct rfl rfl (SubtypeM.trans h' h) hdS hone hex0 (fun w₀ hx₀ => ?_)
            (fun w₀ hx₀ k hk hk₂ => ?_)
          · obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp (hnone' 0 (by simp [hx₀]))
            exact (hlen' 0 w₀ ws ⟨hx₀, hws⟩).trans (hlen ws hws)
          · obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp (hnone' 0 (by simp [hx₀]))
            have hl₁ := hlen' 0 w₀ ws ⟨hx₀, hws⟩
            exact SubtypeTFHeight.cut hD (g' 0 w₀ ws ⟨hx₀, hws⟩ k hk (hl₁ ▸ hk))
              (g ws hws k (hl₁ ▸ hk) hk₂) (Ty.WellFormedL.variants_field hw hx₀ hk) focus
              (Ty.Closed.variants_field hlA hx₀ hk) (by lcv_close)
      | consVariants he₀' he h' hl' hlen' g' =>
          cases he
          subst he₀'
          obtain rfl := variants_index_zero hmid hdS hone hl'
          have hcore := SubtypeM.trans h' h
          obtain ⟨hlenτ, hcompat⟩ := SubtypeTF.argsCompat_of_core hD hcore hw hlA
            (by simp only [Ty.shape]; rfl) (by simp only [Ty.shape])
                (Ty.WellFormedL.cons_iff.mp hw).1
            hargs₂ (Tys.LC_iff.mp hlA.1) hc₂
          have hl₂ := hlen _ hl'
          exact .cons rfl rfl hlenτ hcompat (hlen'.trans hl₂)
            (fun k hk => SubtypeTFHeight.cut hD (g' k hk) (g _ hl' k (hlen' ▸ hk)
                (hl₂ ▸ hlen' ▸ hk))
              ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus (by lcv_close)
              (by lcv_close))
            (fun j hj => Ty.WellFormed.iff_closed_L.mpr
              ⟨hc₂ _ (List.getElem_mem hj), hargs₂ _ (List.getElem_mem hj)⟩)
      | adtVariants he₀' he h' hd₀ hone' hex0' hl' hlen' g' =>
          cases he
          subst he₀'
          obtain rfl := hdS.unique hd₀
          have hcore := SubtypeM.trans h' h
          obtain ⟨⟨T_d'', hd'', hα₀, harity₀⟩, hargs₀⟩ := Ty.WellFormedL.adt_iff.mp hw
          obtain rfl := hdS.unique hd''
          have hc₀ : ∀ τ ∈ _, Ty.Closed τ := Tys.LC_iff.mp hlA.2
          obtain ⟨hlenτ, hcompat⟩ := SubtypeTF.argsCompat_of_core hD hcore hw hlA
            (by simp only [Ty.shape]; rfl) (by simp only [Ty.shape]) hargs₀ hargs₂ hc₀ hc₂
          have hl₂ := hlen _ hl'
          exact .adtStruct harity₂.symm rfl rfl hdS (by simpa using hα₀.symm) hone hex0 hlenτ hcompat rfl
            (hlen'.trans hl₂)
            (fun k hk => SubtypeTFHeight.cut hD (g' k hk) (g _ hl' k (hlen' ▸ hk)
                (hl₂ ▸ hlen' ▸ hk))
              (TypeDecl.fieldTypes_wellFormedL hD hdS hw k hk) focus (by lcv_close) (by lcv_close))
            (fun j hj => Ty.WellFormed.iff_closed_L.mpr
              ⟨hc₀ _ (List.getElem_mem hj), hargs₀ _ (List.getElem_mem hj)⟩)
            (fun j hj => Ty.WellFormed.iff_closed_L.mpr
              ⟨hc₂ _ (List.getElem_mem hj), hargs₂ _ (List.getElem_mem hj)⟩)
  | @variantsCons _ _ _ _ _ _ i _ _ _ _ he₀ he₁ h hnone hlen g =>
      have hleft := h₀
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have hwc := (hright.erase.wellFormedL_iff hD).mp hmid
      subst he₀ he₁
      obtain ⟨hargs₂, ⟨T_d', hd', harity₂, -⟩, -⟩ := Ty.WellFormedL.cons_iff.mp hwc
      have hc₂ : ∀ τ ∈ _, Ty.Closed τ := Tys.LC_iff.mp hlC.1
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (SubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutLoan_iff.mpr (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Ty.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (SubtypeTFHeight.cut hD g hright
            (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutBorrowDeadRight he _ _ _ _ => cases he
      | shrBorrowDeadRight he _ _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (SubtypeTFHeight.cut hD g hright (Ty.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRightForget _ he _ _ => cases he
      | mutLoanRight _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ _ he _ _ _ _ _ _ _ _ _ => cases he
      | variantsAdt _ he => cases he
      | variantsStruct _ he => cases he
      | variantsCons _ he => cases he
      | variants he₀' he h' hnone' hlen' g' =>
          cases he
          subst he₀'
          refine .variantsCons rfl rfl (SubtypeM.trans h' h) (fun j hj => ?_) (fun w₀ hx₀ => ?_)
            (fun w₀ hx₀ k hk hk₂ => ?_)
          · cases hx : Variants.lookup _ j with
            | none => rfl
            | some ws => exact absurd (hnone j hj) (hnone' j (by simp [hx]))
          · obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp (hnone' i (by simp [hx₀]))
            exact (hlen' i w₀ ws ⟨hx₀, hws⟩).trans (hlen ws hws)
          · obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp (hnone' i (by simp [hx₀]))
            have hl₁ := hlen' i w₀ ws ⟨hx₀, hws⟩
            exact SubtypeTFHeight.cut hD (g' i w₀ ws ⟨hx₀, hws⟩ k hk (hl₁ ▸ hk))
              (g ws hws k (hl₁ ▸ hk) hk₂) (Ty.WellFormedL.variants_field hw hx₀ hk) focus
              (Ty.Closed.variants_field hlA hx₀ hk) (by lcv_close)
      | consVariants he₀' he h' hl' hlen' g' =>
          cases he
          subst he₀'
          obtain rfl := variants_index_of_none hnone hl'
          have hcore := SubtypeM.trans h' h
          obtain ⟨hlenτ, hcompat⟩ := SubtypeTF.argsCompat_of_core hD hcore hw hlA
            (by simp only [Ty.shape]; rfl) (by simp only [Ty.shape])
                (Ty.WellFormedL.cons_iff.mp hw).1
            hargs₂ (Tys.LC_iff.mp hlA.1) hc₂
          have hl₂ := hlen _ hl'
          exact .cons rfl rfl hlenτ hcompat (hlen'.trans hl₂)
            (fun k hk => SubtypeTFHeight.cut hD (g' k hk) (g _ hl' k (hlen' ▸ hk)
                (hl₂ ▸ hlen' ▸ hk))
              ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus (by lcv_close)
              (by lcv_close))
            (fun j hj => Ty.WellFormed.iff_closed_L.mpr
              ⟨hc₂ _ (List.getElem_mem hj), hargs₂ _ (List.getElem_mem hj)⟩)
      | adtVariants he₀' he h' hd₀ hone' hex0' hl' hlen' g' =>
          cases he
          subst he₀'
          obtain rfl := variants_index_of_none hnone hl'
          obtain rfl := hd'.unique hd₀
          have hcore := SubtypeM.trans h' h
          obtain ⟨⟨T_d'', hd'', hα₀, harity₀⟩, hargs₀⟩ := Ty.WellFormedL.adt_iff.mp hw
          obtain rfl := hd₀.unique hd''
          have hc₀ : ∀ τ ∈ _, Ty.Closed τ := Tys.LC_iff.mp hlA.2
          obtain ⟨hlenτ, hcompat⟩ := SubtypeTF.argsCompat_of_core hD hcore hw hlA
            (by simp only [Ty.shape]; rfl) (by simp only [Ty.shape]) hargs₀ hargs₂ hc₀ hc₂
          have hl₂ := hlen _ hl'
          exact .adtStruct harity₂.symm rfl rfl hd₀ (by simpa using hα₀.symm)
              hone' hex0' hlenτ hcompat rfl
            (hlen'.trans hl₂)
            (fun k hk => SubtypeTFHeight.cut hD (g' k hk) (g _ hl' k (hlen' ▸ hk)
                (hl₂ ▸ hlen' ▸ hk))
              (TypeDecl.fieldTypes_wellFormedL hD hd₀ hw k hk) focus (by lcv_close) (by lcv_close))
            (fun j hj => Ty.WellFormed.iff_closed_L.mpr
              ⟨hc₀ _ (List.getElem_mem hj), hargs₀ _ (List.getElem_mem hj)⟩)
            (fun j hj => Ty.WellFormed.iff_closed_L.mpr
              ⟨hc₂ _ (List.getElem_mem hj), hargs₂ _ (List.getElem_mem hj)⟩)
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
    {v₀ v₁ v₂ : Ty} (hD : D.WellFormed) (hw₀ : v₀.WellFormed D Δ) (hl₂ : v₂.Closed)
    (h₀ : SubtypeTF D Δ Γ Α v₀ v₁) (h₁ : SubtypeTF D Δ Γ Α v₁ v₂) :
    SubtypeTF D Δ Γ Α v₀ v₂ := by
  obtain ⟨n, h₀⟩ := h₀.hasHeight
  obtain ⟨m, h₁⟩ := h₁.hasHeight
  exact SubtypeTFHeight.cut hD h₀ h₁ hw₀.toL true hw₀.closed hl₂

/-- Every subtyping derivation between well-formed values normalises to an
    enriched trans-free one between their sanitized forms. The induction runs
    on derivations between locally closed values (`subtypeBlock_closedRec`):
    every rule but `Subtype-Trans` maps to its `SubtypeTF` twin, and
    `Subtype-Trans` is the cut-elimination theorem `SubtypeTF.trans`, whose
    endpoints are then locally closed. -/
private theorem Subtype.toTransFreeSanitized {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) (hw₀ : v₀.WellFormedL D Δ) (hw₁ : v₁.WellFormedL D Δ)
    (hc₀ : v₀.Closed) (hc₁ : v₁.Closed) :
    (v₀.sanitize []).WellFormed D Δ → SubtypeTF D Δ Γ Α (v₀.sanitize []) (v₁.sanitize []) := by
  refine (subtypeBlock_closedRec (Δ := Δ) hD
      (fun _ _ _ => True) (fun _ _ _ _ => True)
      (fun Γ Α v w => v.WellFormed D Δ → SubtypeTF D Δ Γ Α v w)
      (fun Γ p v w => v.WellFormed D Δ → w.WellFormed D Δ → SubtypeVTF D Δ Γ p v w)
      (fun Γ Α v w => v.WellFormed D Δ → SubtypeTF D Δ Γ Α v w)
      (fun Γ p v w => v.WellFormed D Δ → w.WellFormed D Δ → SubtypeVTF D Δ Γ p v w)
      (fun _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ hlw h₀ h₁ hW => SubtypeTF.trans hD hW hlw (h₀ hW)
        (h₁ ((h₀ hW).toSubtype.wf_fwd hD hW)))
      (fun _ _ _ _ _ hlw h₀ h₁ hW => SubtypeTF.trans hD hW hlw (h₀ hW)
        (h₁ ((h₀ hW).toSubtype.wf_fwd hD hW)))
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoanDeadRight ?sBox ?sTuple ?sMutLoanDeadLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sVariants ?sConsVariants ?sVariantsCons ?sVariantsAdt
      ?sSharedShrLoanLeft ?sSharedBot ?sSharedMutBorrowDeadRight ?sSharedShrBorrowDeadRight
          ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants
      ?consVariants ?variantsCons ?variantsAdt ?covariant
      ?contravariant ?invariant
      ?fnRefl ?fnLiteralValue ?fnMutBorrow ?fnShrBorrow ?fnMutLoan ?fnShrLoan ?fnResBorrow
      ?fnResBorrowRight ?fnResLoan ?fnBox ?fnTuple ?fnBot ?fnMutLoanRight ?fnShrLoanRight ?fnAdt
      ?fnCons ?fnConsAdt ?fnAdtStruct ?fnFnPtr ?fnIfThenElse ?fnVariants ?fnConsVariants
      ?fnVariantsCons ?fnVariantsAdt ?fnCovariant ?fnContravariant
      ?fnInvariant
      ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan
      ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic
      ?fIfThenElse ?fVariants).2.1 h hw₀ hw₁ hc₀ hc₁
  case sRefl | sLiteralValue | sMutBorrow | sShrBorrow | sMutLoan | sShrLoan
    | sResBorrow | sResBorrowActivate | sResBorrowRight | sSharedResLoan | sSharedResLoanActivate
    | sResLoanDeadRight | sBox | sTuple | sSharedBot | sSharedMutBorrowDeadRight
    | sSharedShrBorrowDeadRight | sMutLoanDeadLeft | sSharedShrLoanLeft
    | sSharedMutLoanRight | sMutLoanRight | sShrLoanRight | sAdt | sCons | sConsAdt | sAdtStruct | sFnPtr
    | sSymbolicElim | sSymbolicSubtype | sIfThenElse | sCovariant | sContravariant
    | sInvariant | sVariants | sConsVariants | sVariantsCons | sVariantsAdt =>
      intros; intros; trivial
  case fSubtype | fVar | fBox | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan
    | fResBorrow | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic
    | fIfThenElse | fVariants =>
      intros; intros; trivial
  case variants =>
      intro Γ₀ Α₀ v w T T_d τs τs' V V' σ he₀ he₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ
        hlen' hcomp ih hw hw' hc hc' hW
      subst he₀ he₁
      have hf : ∀ n υs υs' (h : Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs')
          k (hk : k < υs.length) (hk' : k < υs'.length), SubtypeTF D Δ Γ₀ Α₀ υs[k] υs'[k] :=
        fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk' (Ty.WellFormedL.variants_field hw h.1 hk)
          (Ty.WellFormedL.variants_field hw' h.2 hk') (Ty.Closed.variants_field hc h.1 hk)
          (Ty.Closed.variants_field hc' h.2 hk') (hW.variants_inv.2 n υs h.1 k hk)
      exact .variants rfl rfl (.variants rfl rfl hd hlenτ harity hargs hV hV' hnone hlenυ
        (fun n υs υs' h k hk hk' => (hf n υs υs' h k hk hk').toSubtype) hσ hlen' hcomp)
        hnone hlenυ hf
  case consVariants =>
      intro Γ₀ Α₀ v w T T_d n τs υs V he₀ he₁ hd hV hn hnone _ _ _ _ _
      exact .consVariants he₀ he₁ (.consVariants he₀ he₁ hd hV hn hnone) hn rfl
        (fun _ _ => .refl rfl)
  case variantsCons =>
      intro Γ₀ Α₀ v w T T_d n τs τs' υs υs' V he₀ he₁ hd hV hlenτ hargs hn hnone hlenυ _ ih hw hw'
        hc hc' hW
      subst he₀ he₁
      have hf : ∀ k (hk : k < υs.length), SubtypeTF D Δ Γ₀ Α₀ υs[k] υs'[k] :=
        fun k hk => ih k hk (Ty.WellFormedL.variants_field hw hn hk)
          ((Ty.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (hlenυ ▸ hk)))
          (Ty.Closed.variants_field hc hn hk) (by lcv_close) (hW.variants_inv.2 n υs hn k hk)
      refine .variantsCons rfl rfl (.variantsCons rfl rfl hd hV hlenτ hargs hn hnone hlenυ
        (fun k hk => (hf k hk).toSubtype)) hnone (fun ws hws => ?_) (fun ws hws k hk hk' => ?_)
      · obtain rfl := Option.some.inj (hn.symm.trans hws)
        exact hlenυ
      · obtain rfl := Option.some.inj (hn.symm.trans hws)
        exact hf k hk
  case variantsAdt =>
      intro Γ₀ Α₀ v w T T_d αs' τs τs' V σ he₀ he₁ hd hα hlenτ harity hargs hV hex hσ hlen _ ih hw
        hw'
        hc hc' hW
      subst he₀ he₁ hσ
      have hfield : ∀ n k (hk' : k < (T_d.ctor n).fields.length),
          (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).WellFormedL D Δ ∧
            (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).Closed := by
        intro n k hk'
        have hkf : k < (T_d.fieldTypes n αs' τs').length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        rw [← TypeDecl.getElem_fieldTypes hkf hk']
        exact ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hkf (Tys.LC_iff.mpr
            (Tys.LC_iff.mp hc'.2)),
          TypeDecl.fieldTypes_closed hD hd (Tys.LC_iff.mp hc'.2) _ (List.getElem_mem hkf)⟩
      have hf : ∀ n υs (h : Variants.lookup V n = some υs) k (hk : k < υs.length)
          (hk' : k < (T_d.ctor n).fields.length),
          SubtypeTF D Δ Γ₀ Α₀ υs[k] (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]) :=
        fun n υs h k hk hk' => ih n υs h k hk hk' (Ty.WellFormedL.variants_field hw h hk)
                                 (hfield n k hk').1
          (Ty.Closed.variants_field hc h hk) (hfield n k hk').2 (hW.variants_inv.2 n υs h k hk)
      refine .variantsAdt rfl rfl (.variantsAdt rfl rfl hd hα hlenτ harity hargs hV hex rfl hlen
        (fun n υs h k hk hk' => (hf n υs h k hk hk').toSubtype)) hd hex (fun n υs h => ?_)
        (fun n υs h k hk hk' => ?_)
      · rw [hlen n υs h]
        simp [TypeDecl.fieldTypes, Constructor.types]
      · have hkf : k < (T_d.ctor n).fields.length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        rw [TypeDecl.getElem_fieldTypes hk' hkf]
        exact hf n υs h k hk hkf
  case fnVariants =>
      intro Γ₀ Α₀ v w T T_d τs τs' V V' σ he₀ he₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ
        hlen' hcomp ih hw hw' hc hc' hW
      subst he₀ he₁
      have hf : ∀ n υs υs' (h : Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs')
          k (hk : k < υs.length) (hk' : k < υs'.length), SubtypeTF D Δ Γ₀ Α₀ υs[k] υs'[k] :=
        fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk' (Ty.WellFormedL.variants_field hw h.1 hk)
          (Ty.WellFormedL.variants_field hw' h.2 hk') (Ty.Closed.variants_field hc h.1 hk)
          (Ty.Closed.variants_field hc' h.2 hk') (hW.variants_inv.2 n υs h.1 k hk)
      exact .variants rfl rfl (.variants rfl rfl hd hlenτ harity hargs hV hV' hnone hlenυ
        (fun n υs υs' h k hk hk' => (hf n υs υs' h k hk hk').toSubtype) hσ hlen' hcomp)
        hnone hlenυ hf
  case fnConsVariants =>
      intro Γ₀ Α₀ v w T T_d n τs υs V he₀ he₁ hd hV hn hnone _ _ _ _ _
      exact .consVariants he₀ he₁ (.consVariants he₀ he₁ hd hV hn hnone) hn rfl
        (fun _ _ => .refl rfl)
  case fnVariantsCons =>
      intro Γ₀ Α₀ v w T T_d n τs τs' υs υs' V he₀ he₁ hd hV hlenτ hargs hn hnone hlenυ _ ih hw hw'
        hc hc' hW
      subst he₀ he₁
      have hf : ∀ k (hk : k < υs.length), SubtypeTF D Δ Γ₀ Α₀ υs[k] υs'[k] :=
        fun k hk => ih k hk (Ty.WellFormedL.variants_field hw hn hk)
          ((Ty.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (hlenυ ▸ hk)))
          (Ty.Closed.variants_field hc hn hk) (by lcv_close) (hW.variants_inv.2 n υs hn k hk)
      refine .variantsCons rfl rfl (.variantsCons rfl rfl hd hV hlenτ hargs hn hnone hlenυ
        (fun k hk => (hf k hk).toSubtype)) hnone (fun ws hws => ?_) (fun ws hws k hk hk' => ?_)
      · obtain rfl := Option.some.inj (hn.symm.trans hws)
        exact hlenυ
      · obtain rfl := Option.some.inj (hn.symm.trans hws)
        exact hf k hk
  case fnVariantsAdt =>
      intro Γ₀ Α₀ v w T T_d αs' τs τs' V σ he₀ he₁ hd hα hlenτ harity hargs hV hex hσ hlen _ ih hw
        hw'
        hc hc' hW
      subst he₀ he₁ hσ
      have hfield : ∀ n k (hk' : k < (T_d.ctor n).fields.length),
          (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).WellFormedL D Δ ∧
            (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]).Closed := by
        intro n k hk'
        have hkf : k < (T_d.fieldTypes n αs' τs').length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        rw [← TypeDecl.getElem_fieldTypes hkf hk']
        exact ⟨TypeDecl.fieldTypes_wellFormedL hD hd hw' k hkf (Tys.LC_iff.mpr
            (Tys.LC_iff.mp hc'.2)),
          TypeDecl.fieldTypes_closed hD hd (Tys.LC_iff.mp hc'.2) _ (List.getElem_mem hkf)⟩
      have hf : ∀ n υs (h : Variants.lookup V n = some υs) k (hk : k < υs.length)
          (hk' : k < (T_d.ctor n).fields.length),
          SubtypeTF D Δ Γ₀ Α₀ υs[k] (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[k]) :=
        fun n υs h k hk hk' => ih n υs h k hk hk' (Ty.WellFormedL.variants_field hw h hk)
                                 (hfield n k hk').1
          (Ty.Closed.variants_field hc h hk) (hfield n k hk').2 (hW.variants_inv.2 n υs h k hk)
      refine .variantsAdt rfl rfl (.variantsAdt rfl rfl hd hα hlenτ harity hargs hV hex rfl hlen
        (fun n υs h k hk hk' => (hf n υs h k hk hk').toSubtype)) hd hex (fun n υs h => ?_)
        (fun n υs h k hk hk' => ?_)
      · rw [hlen n υs h]
        simp [TypeDecl.fieldTypes, Constructor.types]
      · have hkf : k < (T_d.ctor n).fields.length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        rw [TypeDecl.getElem_fieldTypes hk' hkf]
        exact hf n υs h k hk hkf
  case refl =>
      intros; intros; rename_i he₀ _ _ _ _ _
      exact .refl he₀
  case literalValue => intros; intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; intros; exact .symbolicElim (by assumption) (by assumption)
  case fnPtr =>
      intros; intros
      rename_i hγ hΓ_fb he₀ he₁ hlen hfr hcl' hΓ' hδ hΓ₃ hιlen hιlive hcl hsat hs ht
        _ _ _ _ _ _ _
      obtain ⟨_, _, _, hw₀⟩ := Ty.eq_fnPtr_of_mapOptLifetimes he₀
      obtain ⟨_, _, _, hw₁⟩ := Ty.eq_fnPtr_of_mapOptLifetimes he₁
      exact .fnPtr hw₀ hw₁ (.fnPtrOld hγ hΓ_fb he₀ he₁ hlen hfr hcl' hΓ' hδ hΓ₃ hιlen
        hιlive hcl hsat hs ht)
  case symbolicSubtype =>
      intros; intros; rename_i he₀ he₁ _ ih _ _ _ _ _
      exact .symbolicSubtype he₀ he₁ (ih (by simp) (by simp) (by simp [Ty.ClosedIn])
        (by simp [Ty.ClosedIn]) (.lit rfl))
  case ifThenElse =>
      intros; intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc' hW
      subst he₀; subst he₁
      rw [Ty.WellFormedL.ifThenElse_iff] at hw hw'
      rw [Ty.WellFormed.ifThenElse_iff] at hW
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 (by lcv_close) (by lcv_close) hW.2.1)
        (ih₁ hw.2.2 hw'.2.2 (by lcv_close) (by lcv_close) hW.2.2)
  case resLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hcur hfut ihp ihc ihf hw hw' hc hc' hW
      have hW' := (SubtypeM.resLoan he₀ he₁ hα hβ hp hcur hfut).wf_fwd hD hW
      subst he₀; subst he₁
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      have hr' := Ty.WellFormedL.resLoan_iff.mp hw'
      have hR := Ty.WellFormed.resLoan_iff.mp hW
      have hwfp := (Ty.WellFormed.resLoan_iff.mp hW').2.2.1
      exact .resLoan rfl rfl hα hβ
        (ihp hr'.2.2.1 hr.2.2.1 (by lcv_close) (by lcv_close) hwfp)
        (ihc hr.2.2.2.1 hr'.2.2.2.1 (by lcv_close) (by lcv_close) hR.2.2.2.1)
        (ihf hr.2.2.2.2 hr'.2.2.2.2 (by lcv_close) (by lcv_close) hR.2.2.2.2.1) hwfp
  case resBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hw' hc hc' hW
      have hW' := (SubtypeM.resBorrow he₀ he₁ hα hβ hp hf).wf_fwd hD hW
      subst he₀; subst he₁
      have hr := Ty.WellFormedL.resBorrow_iff.mp hw
      have hr' := Ty.WellFormedL.resBorrow_iff.mp hw'
      have hwff := (Ty.WellFormed.resBorrow_iff.mp hW').2.2.1
      exact .resBorrow rfl rfl hα hβ
        (ihp hr.2.1 hr'.2.1 (by lcv_close) (by lcv_close)
          (Ty.WellFormed.resBorrow_iff.mp hW).2.1)
        (ihf hr'.2.2 hr.2.2 (by lcv_close) (by lcv_close) hwff) hwff
  case resLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hcf hf _ hw _ hc _ hW
      subst he₀; subst he₁
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      have hwp := (Ty.WellFormed.resLoan_iff.mp hW).2.2.1
      refine .resLoanLeft rfl hr.1 hcf (.refl) (Compat.reflOld rfl) ?_ (.refl rfl) hwp
      exact .subtype (.mutBorrow (α := none) rfl rfl (.deadLe hd) (.refl) (.refl)) hf
  case resBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd _ _ _ _ _
      subst he₁
      exact .resBorrowLeft he₀ hd (.refl rfl)
  case resLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf _ _ _ _ hW
      have hW' := (SubtypeM.resLoanDeadRight (m := .regular) (Α := ∅) he₀ he₁ (by decide) hd
        hpc hcf).wf_fwd hD hW
      subst he₀; subst he₁
      have hR := Ty.WellFormed.resLoan_iff.mp hW'
      exact .resLoanRight rfl hd hpc hcf (.refl rfl) hR.2.2.1 hR.2.2.2.1
  case resBorrowRight =>
      intros; intros; rename_i he₀ he₁ _ _ _ _ hW
      subst he₀
      exact .resBorrowRight he₁ (.refl rfl) (Ty.WellFormed.mutBorrow_iff.mp hW).2.1
  case mutBorrow =>
      intros; intros; rename_i he₀ he₁ hle hp hcur ihp ihc hw hw' hc hc' hW
      have hW' := (SubtypeM.mutBorrow he₀ he₁ hle hp hcur).wf_fwd hD hW
      subst he₀; subst he₁
      obtain ⟨_, hwp, hwc⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨_, hwp', hwc'⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw'
      have hwfp := (Ty.WellFormed.mutBorrow_iff.mp hW').2.1
      exact .mutBorrow rfl rfl hle (ihp hwp' hwp (by lcv_close) (by lcv_close) hwfp)
        (ihc hwc hwc' (by lcv_close) (by lcv_close) (Ty.WellFormed.mutBorrow_iff.mp hW).2.2.1)
        hwfp
  case shrBorrow =>
      intros; intros; rename_i he₀ he₁ hle hss _ _ _ _ _ _
      subst he₀; subst he₁
      exact .shrBorrow rfl rfl hle hss
  case mutLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .mutLoan rfl rfl hle (ih (Ty.WellFormedL.mutLoan_iff.mp hw)
        (Ty.WellFormedL.mutLoan_iff.mp hw') (by lcv_close) (by lcv_close)
        (Ty.WellFormed.mutLoan_iff.mp hW).1)
  case shrLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .shrLoan rfl rfl hle (ih (Ty.WellFormedL.shrLoan_iff.mp hw)
        (Ty.WellFormedL.shrLoan_iff.mp hw') (by lcv_close) (by lcv_close)
        (Ty.WellFormed.shrLoan_iff.mp hW).1)
  case shrLoanSubsumed =>
      intros; intros; rename_i he₀ he₁ hmem hle _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .shrLoanSubsumed rfl rfl hmem hle (ih (Ty.WellFormedL.shrLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close) (Ty.WellFormed.shrLoan_iff.mp hW).1)
  case box =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .box rfl rfl (ih (Ty.WellFormedL.box_iff.mp hw)
        (Ty.WellFormedL.box_iff.mp hw') (by lcv_close) (by lcv_close)
        (Ty.WellFormed.box_iff.mp hW))
  case tuple =>
      intros; intros; rename_i he₀ he₁ hlen _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .tuple rfl rfl hlen fun i hi => ih i hi
        (Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi))
        (Ty.WellFormedL.tuple_iff.mp hw' _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close) (Ty.WellFormed.tuple_iff.mp hW _ (List.getElem_mem hi))
  case bot =>
      intros; intros; rename_i he₀ he₁ hforget hcompat _ _ _ _ _ hW
      have hW' := (SubtypeM.botOld (m := .regular) he₀ he₁ hforget hcompat nofun).wf_fwd hD hW
      subst he₀; subst he₁
      exact .bot rfl rfl hforget hcompat (Ty.WellFormed.bot_iff.mp hW')
  case mutBorrowDeadRight =>
      intros; intros; rename_i he₀ he₁ hdead hforget hpc hcompat _ _ _ _ _ _
      subst he₀; subst he₁
      exact .mutBorrowDeadRight rfl hdead hforget hpc hcompat
  case shrBorrowDeadRight =>
      intros; intros; rename_i he₀ he₁ hdead hforget hcompat _ _ _ _ _ _
      subst he₀; subst he₁
      exact .shrBorrowDeadRight rfl hdead hforget hcompat
  case mutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .mutLoanDeadLeft rfl rfl hdead (ih (Ty.WellFormedL.mutLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close) (Ty.WellFormed.mutLoan_iff.mp hW).1)
  case shrLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .shrLoanDeadLeft rfl rfl hdead (ih (Ty.WellFormedL.shrLoan_iff.mp hw) hw'
        (by lcv_close) (by lcv_close) (Ty.WellFormed.shrLoan_iff.mp hW).1)
  case mutLoanRightForget =>
      intros; intros; rename_i he₀ he₁ _ hforget ih _ hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .mutLoanRightForget rfl rfl (ih hw (Ty.WellFormedL.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close) hW) hforget
  case mutLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (ih hw (Ty.WellFormedL.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close) hW)
  case shrLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (ih hw (Ty.WellFormedL.shrLoan_iff.mp hw')
        (by lcv_close) (by lcv_close) hW)
  case adt =>
      intro Γ₀ Α₀ v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ ihτ hw hw' hc hc' hW
      have hW' := (SubtypeM.adtOld (Α := Α₀) he₀ he₁ hd hlenα hα hlenτ hτ).wf_fwd hD hW
      subst he₀; subst he₁
      have hwτs := (Ty.WellFormedL.adt_iff.mp hw).2
      have hwτs' := (Ty.WellFormedL.adt_iff.mp hw').2
      have hWs := (Ty.WellFormed.adt_iff.mp hW).2.1
      have hWs' := (Ty.WellFormed.adt_iff.mp hW').2.1
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
      refine .adt rfl rfl hd hlenα hα hlenτ (fun j hj => ?_)
        (fun j hj hcj => SubtypeMV.fnptr_of_adtMode hcj (hτ j hj))
        (fun j hj => hWs' _ (List.getElem_mem hj)) (fun j hj => hWs _ (List.getElem_mem hj))
      exact SubtypeMode.casesOn_imp_ne_shared
        (Q := fun a => SubtypeMV D Δ Γ₀ a (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
        (ihτ j hj) (TypeDecl.adtMode_ne_shared T_d j (by decide))
        (fun _ h => h (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
          (hc.2 _ (List.getElem_mem hj)) (hc'.2 _ (List.getElem_mem (by omega)))
          (hWs _ (List.getElem_mem hj)) (hWs' _ (List.getElem_mem (by omega))))
        (fun _ h => h (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
          (hc.2 _ (List.getElem_mem hj)) (hc'.2 _ (List.getElem_mem (by omega)))
          (hWs _ (List.getElem_mem hj)) (hWs' _ (List.getElem_mem (by omega))))
  case cons =>
      intros; intros; rename_i he₀ he₁ hlenτ hcompat hlenυ hυ ihυ hw hw' hc hc' hW
      have hW' := (SubtypeM.cons he₀ he₁ hlenτ hcompat hlenυ hυ).wf_fwd hD hW
      subst he₀; subst he₁
      exact .cons rfl rfl hlenτ hcompat hlenυ (fun k hk => ihυ k hk
        ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        ((Ty.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
        ((Ty.WellFormed.cons_iff.mp hW).2.2 _ (List.getElem_mem hk)))
        (fun j hj => (Ty.WellFormed.cons_iff.mp hW').1 _ (List.getElem_mem hj))
  case consAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ hυ ihυ harity hex hw hw' hc hc' hW
      have hW' := (SubtypeM.consAdtOld he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ hυ (by simpa using harity) hex).wf_fwd hD hW
      subst he₀; subst he₁; subst hτf
      have hwadt := hw'.toLayout hc'
      have hWs' := (Ty.WellFormed.adt_iff.mp hW').2.1
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc'
      exact .consAdt (by simpa using harity) rfl rfl hd hlenα hlenτ hcompat (fun j hj => hWs' _ (List.getElem_mem hj)) hn hex
        rfl hlenυ fun k hk => ihυ k hk
          ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
          (TypeDecl.fieldTypes_wellFormedL hD hd hw' k (by omega))
          (by lcv_close)
          ((TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k (by omega)).closed _)
          ((Ty.WellFormed.cons_iff.mp hW).2.2 _ (List.getElem_mem hk))
  case adtStruct =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ hυ ihυ harity hex hw hw' hc hc' hW
      have hW' := (SubtypeM.adtStructOld he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ hυ (by simpa using harity) hex).wf_fwd
        hD hW
      subst he₀; subst he₁; subst hτf
      have hwadt := hw.toLayout hc
      have hWs := (Ty.WellFormed.adt_iff.mp hW).2.1
      have hWs' := (Ty.WellFormed.cons_iff.mp hW').1
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc
      exact .adtStruct (by simpa using harity) rfl rfl hd hlenα hone hex hlenτ hcompat rfl hlenυ (fun k hk => ihυ k hk
        (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
        ((Ty.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        ((TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k hk).closed _)
        (by lcv_close) (TypeDecl.fieldTypes_wellFormed hD hd hW k hk))
        (fun j hj => hWs _ (List.getElem_mem hj)) (fun j hj => hWs' _ (List.getElem_mem hj))
  case covariant =>
      intros; intros; rename_i ih hw hw' hc hc' hWv _
      exact .covariant (ih hw hw' hc hc' hWv)
  case contravariant =>
      intros; intros; rename_i ih hw hw' hc hc' _ hWw
      exact .contravariant (ih hw' hw hc' hc hWw)
  case invariant =>
      intros; intros; rename_i ih ih' hw hw' hc hc' hWv hWw
      exact .invariant (ih hw hw' hc hc' hWv) (ih' hw' hw hc' hc hWw)
  case fnRefl =>
      intros; intros; rename_i he₀ _ _ _ _ _
      exact .refl he₀
  case fnLiteralValue => intros; intros; exact .literalValue (by assumption) (by assumption)
  case fnMutBorrow =>
      intros; intros; rename_i he₀ he₁ hle hp hcur ihp ihc hw hw' hc hc' hW
      have hW' := (SubtypeM.mutBorrow he₀ he₁ hle hp hcur).wf_fwd hD hW
      subst he₀; subst he₁
      obtain ⟨_, hwp, hwc⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw
      obtain ⟨_, hwp', hwc'⟩ := Ty.WellFormedL.mutBorrow_iff.mp hw'
      have hwfp := (Ty.WellFormed.mutBorrow_iff.mp hW').2.1
      exact .mutBorrow rfl rfl hle (ihp hwp' hwp (by lcv_close) (by lcv_close) hwfp)
        (ihc hwc hwc' (by lcv_close) (by lcv_close) (Ty.WellFormed.mutBorrow_iff.mp hW).2.2.1)
        hwfp
  case fnShrBorrow =>
      intros; intros; rename_i he₀ he₁ hle hss _ _ _ _ _ _
      subst he₀; subst he₁
      exact .shrBorrow rfl rfl hle (hss.mode_mono trivial)
  case fnMutLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .mutLoan rfl rfl hle (ih (Ty.WellFormedL.mutLoan_iff.mp hw)
        (Ty.WellFormedL.mutLoan_iff.mp hw') (by lcv_close) (by lcv_close)
        (Ty.WellFormed.mutLoan_iff.mp hW).1)
  case fnShrLoan =>
      intros; intros; rename_i he₀ he₁ hle _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .shrLoan rfl rfl hle (ih (Ty.WellFormedL.shrLoan_iff.mp hw)
        (Ty.WellFormedL.shrLoan_iff.mp hw') (by lcv_close) (by lcv_close)
        (Ty.WellFormed.shrLoan_iff.mp hW).1)
  case fnResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hw' hc hc' hW
      have hW' := (SubtypeM.resBorrow he₀ he₁ hα hβ hp hf).wf_fwd hD hW
      subst he₀; subst he₁
      have hr := Ty.WellFormedL.resBorrow_iff.mp hw
      have hr' := Ty.WellFormedL.resBorrow_iff.mp hw'
      have hwff := (Ty.WellFormed.resBorrow_iff.mp hW').2.2.1
      exact .resBorrow rfl rfl hα hβ
        (ihp hr.2.1 hr'.2.1 (by lcv_close) (by lcv_close)
          (Ty.WellFormed.resBorrow_iff.mp hW).2.1)
        (ihf hr'.2.2 hr.2.2 (by lcv_close) (by lcv_close) hwff) hwff
  case fnResBorrowRight =>
      intros; intros; rename_i he₀ he₁ _ _ _ _ hW
      subst he₀
      exact .resBorrowRight he₁ (.refl rfl) (Ty.WellFormed.mutBorrow_iff.mp hW).2.1
  case fnResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hcur hfut ihp ihc ihf hw hw' hc hc' hW
      have hW' := (SubtypeM.resLoan he₀ he₁ hα hβ hp hcur hfut).wf_fwd hD hW
      subst he₀; subst he₁
      have hr := Ty.WellFormedL.resLoan_iff.mp hw
      have hr' := Ty.WellFormedL.resLoan_iff.mp hw'
      have hR := Ty.WellFormed.resLoan_iff.mp hW
      have hwfp := (Ty.WellFormed.resLoan_iff.mp hW').2.2.1
      exact .resLoan rfl rfl hα hβ
        (ihp hr'.2.2.1 hr.2.2.1 (by lcv_close) (by lcv_close) hwfp)
        (ihc hr.2.2.2.1 hr'.2.2.2.1 (by lcv_close) (by lcv_close) hR.2.2.2.1)
        (ihf hr.2.2.2.2 hr'.2.2.2.2 (by lcv_close) (by lcv_close) hR.2.2.2.2.1) hwfp
  case fnBox =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .box rfl rfl (ih (Ty.WellFormedL.box_iff.mp hw)
        (Ty.WellFormedL.box_iff.mp hw') (by lcv_close) (by lcv_close)
        (Ty.WellFormed.box_iff.mp hW))
  case fnTuple =>
      intros; intros; rename_i he₀ he₁ hlen _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .tuple rfl rfl hlen fun i hi => ih i hi
        (Ty.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi))
        (Ty.WellFormedL.tuple_iff.mp hw' _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close) (Ty.WellFormed.tuple_iff.mp hW _ (List.getElem_mem hi))
  case fnBot =>
      intros; intros; rename_i he₀ he₁ hforget hcompat hside _ _ _ _ _ hW
      have hW' := (SubtypeM.botOld (m := .fnptr) he₀ he₁ hforget hcompat hside).wf_fwd hD hW
      subst he₀; subst he₁
      exact .bot rfl rfl hforget hcompat (Ty.WellFormed.bot_iff.mp hW')
  case fnMutLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (ih hw (Ty.WellFormedL.mutLoan_iff.mp hw')
        (by lcv_close) (by lcv_close) hW)
  case fnShrLoanRight =>
      intros; intros; rename_i he₀ he₁ _ ih hw hw' hc hc' hW
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (ih hw (Ty.WellFormedL.shrLoan_iff.mp hw')
        (by lcv_close) (by lcv_close) hW)
  case fnAdt =>
      intro Γ₀ Α₀ v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ ihτ hw hw' hc hc' hW
      have hW' := (SubtypeM.adtOld (Α := Α₀) he₀ he₁ hd hlenα hα hlenτ hτ).wf_fwd hD hW
      subst he₀; subst he₁
      have hwτs := (Ty.WellFormedL.adt_iff.mp hw).2
      have hwτs' := (Ty.WellFormedL.adt_iff.mp hw').2
      have hWs := (Ty.WellFormed.adt_iff.mp hW).2.1
      have hWs' := (Ty.WellFormed.adt_iff.mp hW').2.1
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
      refine .adt rfl rfl hd hlenα hα hlenτ (fun j hj => ?_)
        (fun j hj hcj => SubtypeMV.fnptr_of_adtMode hcj (hτ j hj))
        (fun j hj => hWs' _ (List.getElem_mem hj)) (fun j hj => hWs _ (List.getElem_mem hj))
      exact SubtypeMode.casesOn_imp_ne_shared
        (Q := fun a => SubtypeMV D Δ Γ₀ a (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
        (ihτ j hj) (TypeDecl.adtMode_ne_shared T_d j (by decide))
        (fun _ h => h (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
          (hc.2 _ (List.getElem_mem hj)) (hc'.2 _ (List.getElem_mem (by omega)))
          (hWs _ (List.getElem_mem hj)) (hWs' _ (List.getElem_mem (by omega))))
        (fun _ h => h (hwτs _ (List.getElem_mem hj)) (hwτs' _ (List.getElem_mem (by omega)))
          (hc.2 _ (List.getElem_mem hj)) (hc'.2 _ (List.getElem_mem (by omega)))
          (hWs _ (List.getElem_mem hj)) (hWs' _ (List.getElem_mem (by omega))))
  case fnCons =>
      intros; intros; rename_i he₀ he₁ hlenτ hcompat hlenυ hυ ihυ hw hw' hc hc' hW
      have hW' := (SubtypeM.cons he₀ he₁ hlenτ hcompat hlenυ hυ).wf_fwd hD hW
      subst he₀; subst he₁
      exact .cons rfl rfl hlenτ hcompat hlenυ (fun k hk => ihυ k hk
        ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        ((Ty.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        (by lcv_close) (by lcv_close)
        ((Ty.WellFormed.cons_iff.mp hW).2.2 _ (List.getElem_mem hk)))
        (fun j hj => (Ty.WellFormed.cons_iff.mp hW').1 _ (List.getElem_mem hj))
  case fnConsAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ hυ ihυ harity hex hw hw' hc hc' hW
      have hW' := (SubtypeM.consAdtOld he₀ he₁ hd hlenα hlenτ hcompat hn hτf hlenυ hυ (by simpa using harity) hex).wf_fwd hD hW
      subst he₀; subst he₁; subst hτf
      have hwadt := hw'.toLayout hc'
      have hWs' := (Ty.WellFormed.adt_iff.mp hW').2.1
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc'
      exact .consAdt (by simpa using harity) rfl rfl hd hlenα hlenτ hcompat (fun j hj => hWs' _ (List.getElem_mem hj)) hn hex
        rfl hlenυ fun k hk => ihυ k hk
          ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
          (TypeDecl.fieldTypes_wellFormedL hD hd hw' k (by omega))
          (by lcv_close)
          ((TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k (by omega)).closed _)
          ((Ty.WellFormed.cons_iff.mp hW).2.2 _ (List.getElem_mem hk))
  case fnAdtStruct =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ hυ ihυ harity hex hw hw' hc hc' hW
      have hW' := (SubtypeM.adtStructOld he₀ he₁ hd hlenα hone hlenτ hcompat hτf hlenυ hυ (by simpa using harity) hex).wf_fwd
        hD hW
      subst he₀; subst he₁; subst hτf
      have hwadt := hw.toLayout hc
      have hWs := (Ty.WellFormed.adt_iff.mp hW).2.1
      have hWs' := (Ty.WellFormed.cons_iff.mp hW').1
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc
      exact .adtStruct (by simpa using harity) rfl rfl hd hlenα hone hex hlenτ hcompat rfl hlenυ (fun k hk => ihυ k hk
        (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk)
        ((Ty.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
        ((TypeDecl.fieldTypes_wellFormedLayout hD hd hwadt k hk).closed _)
        (by lcv_close) (TypeDecl.fieldTypes_wellFormed hD hd hW k hk))
        (fun j hj => hWs _ (List.getElem_mem hj)) (fun j hj => hWs' _ (List.getElem_mem hj))
  case fnFnPtr =>
      intros; intros
      rename_i hγ hΓ_fb he₀ he₁ hlen hfr hcl' hΓ' hδ hΓ₃ hιlen hιlive hcl hsat hs ht
        _ _ _ _ _ _ _
      obtain ⟨_, _, _, hw₀⟩ := Ty.eq_fnPtr_of_mapOptLifetimes he₀
      obtain ⟨_, _, _, hw₁⟩ := Ty.eq_fnPtr_of_mapOptLifetimes he₁
      exact .fnPtr hw₀ hw₁ (SubtypeM.fnPtrOld (m := .regular) hγ hΓ_fb he₀ he₁ hlen hfr hcl' hΓ' hδ hΓ₃
          hιlen
        hιlive hcl hsat hs ht)
  case fnIfThenElse =>
      intros; intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw hw' hc hc' hW
      subst he₀; subst he₁
      rw [Ty.WellFormedL.ifThenElse_iff] at hw hw'
      rw [Ty.WellFormed.ifThenElse_iff] at hW
      exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 (by lcv_close) (by lcv_close) hW.2.1)
        (ih₁ hw.2.2 hw'.2.2 (by lcv_close) (by lcv_close) hW.2.2)
  case fnCovariant =>
      intros; intros; rename_i ih hw hw' hc hc' hWv _
      exact .covariant (ih hw hw' hc hc' hWv)
  case fnContravariant =>
      intros; intros; rename_i ih hw hw' hc hc' _ hWw
      exact .contravariant (ih hw' hw hc' hc hWw)
  case fnInvariant =>
      intros; intros; rename_i ih ih' hw hw' hc hc' hWv hWw
      exact .invariant (ih hw hw' hc hc' hWv) (ih' hw' hw hc' hc hWw)

/-- Every subtyping between closed, recursively well-formed values normalises to
    an enriched trans-free one (`Subtype.toTransFreeSanitized`; sanitizing a
    closed value is the identity). -/
theorem Subtype.toTransFreeRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ)
    (hl₀ : v₀.Closed) (hl₁ : v₁.Closed)
    (h : Subtype D Δ Γ Α v₀ v₁) : SubtypeTF D Δ Γ Α v₀ v₁ := by
  have hw₁ := (h.wellFormedL_iff hD hl₀).mp hwf.toL
  have hmid := Subtype.toTransFreeSanitized hD h hwf.toL hw₁ hl₀ hl₁
  rw [Ty.sanitize_of_LC v₀ [] hl₀, Ty.sanitize_of_LC v₁ [] hl₁] at hmid
  exact hmid hwf

theorem Subtype.toTransFree {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ)
    (h : Subtype D Δ Γ Α v₀ v₁) : SubtypeTF D Δ Γ Α v₀ v₁ :=
  Subtype.toTransFreeRec hD hwf hwf.closed ((h.closed_iff hD).mp hwf.closed) h


end BorrowCheck.BC

end
