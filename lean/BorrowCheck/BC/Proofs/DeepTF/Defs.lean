/-
  BorrowCheck.BC.Proofs.DeepTF.Defs — a *deep* trans-free normal form of BC regular
  and shared subtyping.

  `SubtypeTF` (`TransFree.lean`) removes `Subtype-Trans` but keeps the premises of
  `Subtype-FnPtr` and `Subtype-SharedBorrow` as core derivations, which may again
  use `Subtype-Trans` / `SharedSubtype-Trans` through arbitrary intermediate types.
  `SubtypeDTF` / `SharedDTF` are trans-free all the way down: every type compared
  anywhere in a derivation is reached by structural rules from the two endpoints
  (or is an instantiated field of an ADT of an endpoint).

  Between callable endpoints no intermediate type contains a loan, which is what
  Lemma (R) (`DeepTF/SubstEmpty.lean`) and the call-pointer reductions use.

  The function-pointer rules are deep too: their premises hold at every choice of the
  lifetime `γ` replacing the dead lifetimes, of the opening `β⃗` of the target and of the
  lifetime `δ` below the live ones, fresh for a cofinite set (`L`, the context and both
  pointers), the source binders being instantiated by a function `ιf` of that choice.

  Soundness (`SubtypeDTF.toSubtype`, `SharedDTF.toShared`) is proved here;
  completeness of the shared form is `SharedSubtype.toSharedDTF`
  (`DeepTF/Completeness.lean`), by the cut elimination of `DeepTF/Cut.lean`.
-/
module

public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WeakenExcept

@[expose] public section

namespace BorrowCheck.BC

/-- The opened components of a closed function pointer are closed. -/
theorem Value.fnPtr_openBody_closed {n : Nat} {C : List LftVarConstraint} {τs : List Value}
    {τ : Value} (hc : (Value.fnPtr n C τs τ).Closed) {βs : List Lifetime} (hβ : βs.length = n) :
    (∀ τ' ∈ τs, (τ'.openBody (βs.map some)).Closed) ∧ (τ.openBody (βs.map some)).Closed := by
  have h : Value.ClosedIn [] (.fnPtr n C τs τ) := hc
  simp only [Value.ClosedIn] at h
  exact ⟨fun τ' hτ' => (Value.closedIn_iff_openBody hβ τ').mp (Values.LC_iff.mp h.2.1 τ' hτ'),
    (Value.closedIn_iff_openBody hβ τ).mp h.2.2⟩

mutual

/-- `SubtypeTF` made *deep*: the premises of `Subtype-FnPtr` and of
    `Subtype-SharedBorrow` are themselves trans-free (`SubtypeDTF`, `SharedDTF`),
    so that every type compared anywhere in a derivation is reached by structural
    rules only. -/
inductive SubtypeDTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → LftSet → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ τ : Value},
      v₀ = τ →
      SubtypeDTF D Δ Γ Α v₀ τ
  | literalValue : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) → v₁ = lit.toType →
      SubtypeDTF D Δ Γ Α v₀ v₁
  | symbolicElim : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit →
      SubtypeDTF D Δ Γ Α v₀ v₁
  | symbolicSubtype : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      SubtypeDTF D Δ Γ Α (.lit τ_lit) (.lit τ'_lit) →
      SubtypeDTF D Δ Γ Α v₀ v₁
  | ifThenElse : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value}
      {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      SubtypeDTF D Δ Γ Α τ₀ τ'₀ → SubtypeDTF D Δ Γ Α τ₁ τ'₁ →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Focus symbolic elimination at the literal annotation of the source. -/
  | symbolicLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      SubtypeDTF D Δ Γ Α (.lit τ_lit) w →
      SubtypeDTF D Δ Γ Α v w
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeDTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeDTF D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      Value.WellFormed D Δ τ'_p →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedDTF D Δ Γ τ τ' →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SubtypeDTF D Δ Γ Α τ τ' →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      SubtypeDTF D Δ Γ (insert β Α) τ τ' →
      SubtypeDTF D Δ Γ Α v₀ v₁
  | resLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeDTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeDTF D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeDTF D Δ Γ Α τ_f τ'_f →
      Value.WellFormed D Δ τ'_p →
      SubtypeDTF D Δ Γ Α v₀ v₁
  | resBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeDTF D Δ Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      SubtypeDTF D Δ Γ ∅ τ'_f τ_f →
      Value.WellFormed D Δ τ'_f →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Focused activation after shortening the reservation to none. The current
      is first relaxed (core `Subtype`, at the reservation's filter) to an
      intermediate `e`, which carries the activation guard. -/
  | resLoanLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f e : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ_c e → Compat D τ_c e →
      Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) →
      SubtypeDTF D Δ Γ Α (.mutLoan β τ_f) v₁ →
      Value.WellFormed D Δ τ_p →
      SubtypeDTF D Δ Γ Α v₀ v₁
  | resBorrowLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      SubtypeDTF D Δ Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      SubtypeDTF D Δ Γ Α v₀ v₁
  | resLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeDTF D Δ Γ Α v₀ (.mutLoan β τ_f) →
      Value.WellFormed D Δ τ_p →
      Value.WellFormed D Δ τ_c →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Reverse at none, followed by the permitted increase of reservation α. -/
  | resBorrowRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeDTF D Δ Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      Value.WellFormed D Δ τ_f →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Subsumed -/
  | shrLoanSubsumed : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      β ∈ Α →
      LftLe Γ α β →
      SubtypeDTF D Δ Γ Α τ τ' →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SubtypeDTF D Δ Γ Α τ τ' →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SubtypeDTF D Δ Γ Α τs[i] τs'[i]) →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      Forgettable D Δ Γ Α false τ →
      Compat D τ_b τ →
      Value.WellFormed D Δ τ_b →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeDTF D Δ Γ Α τ τ' →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeDTF D Δ Γ Α τ τ' →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeDTF D Δ (Γ.kill α) Α τ τ' →
      Forgettable D Δ Γ Α true τ →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Same -/
  | mutLoanSame : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeDTF D Δ Γ Α τ τ' →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SubtypeDTF D Δ Γ (insert α Α) τ τ' →
      SubtypeDTF D Δ Γ Α v₀ v₁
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
        SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j] ∧ Value.Callable D Δ τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-Cons -/
  | cons : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeDTF D Δ Γ Α υs[k] υs'[k]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      SubtypeDTF D Δ Γ Α v₀ v₁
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
      (∀ j (hj : j < τs'.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      n < T_d.constructors.length →
      T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeDTF D Δ Γ Α υs[k] τf[k]) →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-Adt-Struct -/
  | adtStruct : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SubtypeDTF D Δ Γ Α τf[k] υs[k]) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Proof-only folded comparison via a structure's unfold/refold round trip.
      Metadata is compatible; instantiated fields carry the recursive comparison. -/
  | adtStructAdt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      αs.length = T_d.lifetimes.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SubtypeDTF D Δ Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      SubtypeDTF D Δ Γ Α v₀ v₁
  /-- Subtype-FnPtr, with deep premises at *every* fresh choice `(γ, β⃗, δ)` (fresh for a
      cofinite set: `L`, the context and both pointers); the bound lifetimes of the source
      are instantiated with `ιf γ β⃗ δ`. The instantiation is a function of the choice
      rather than an existential, which would nest the recursive premises under `Exists`. -/
  | fnPtr : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {n n' : Nat}
      {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value},
      v₀ = .fnPtr n C τs τ → v₁ = .fnPtr n' C' τs' τ' →
      Value.Callable D Δ v₀ → Value.Callable D Δ v₁ →
      (hlen : τs.length = τs'.length) →
      ∀ (L : Finset Lifetime) (ιf : Lifetime → List Lifetime → Lifetime → List Lifetime),
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        (ιf γ βs δ).length = n ∧
        (∀ ι ∈ ιf γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ι) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ).SatisfiesList
          (LftVarConstraint.openFree ((ιf γ βs δ).map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C))) →
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        ∀ k (hk : k < τs.length),
        SubtypeDTF D Δ (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ∅
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))) →
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        SubtypeDTF D Δ (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ∅
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))) →
      Value.WellFormed D Δ v₁ →
      SubtypeDTF D Δ Γ Α v₀ v₁

/-- Trans-free mirror of `SubtypeV`. Like `SubtypeV` it carries no index; its
    three constructors call `SubtypeDTF` at `∅`. -/
inductive SubtypeVDTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Variance → Value → Value → Prop where
  /-- SubtypeV-Covariant -/
  | covariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SubtypeDTF D Δ Γ ∅ τ τ' →
      SubtypeVDTF D Δ Γ .covariant τ τ'
  /-- SubtypeV-Contravariant -/
  | contravariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SubtypeDTF D Δ Γ ∅ τ' τ →
      SubtypeVDTF D Δ Γ .contravariant τ τ'
  /-- SubtypeV-Invariant -/
  | invariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SubtypeDTF D Δ Γ ∅ τ τ' →
      SubtypeDTF D Δ Γ ∅ τ' τ →
      SubtypeVDTF D Δ Γ .invariant τ τ'

/-- Trans-free shared subtyping: the rules of `SharedSubtype` without
    `SharedSubtype-Trans`, with deep premises, enriched with the folded structure
    comparison `adtStructAdt` and with focused forms of symbolic elimination and of
    the reserved conversions (each followed or preceded by a continuation). The
    unfocused reserved conversions are the focused ones with a reflexive
    continuation, so they are not repeated. -/
inductive SharedDTF (D : DeclCtx) (Δ : TyVarCtx) : LftCtx → Value → Value → Prop where
  /-- SharedSubtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {v₀ τ : Value},
      v₀ = τ → SharedDTF D Δ Γ v₀ τ
  | literalValue : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) → v₁ = lit.toType → SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c → v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SharedDTF D Δ Γ τ'_p τ_p →
      SharedDTF D Δ Γ τ_c τ'_c →
      Value.WellFormed D Δ τ'_p →
      SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ → v₁ = .shrBorrow β τ' →
      LftGe Γ α β → SharedDTF D Δ Γ τ τ' → SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ → v₁ = .mutLoan β τ' →
      LftLe Γ α β → SharedDTF D Δ Γ τ τ' → SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ → v₁ = .shrLoan β τ' →
      SharedDTF D Δ Γ τ τ' → SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-ReservedBorrow -/
  | resBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f → v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SharedDTF D Δ Γ τ_p τ'_p → SharedDTF D Δ Γ τ'_f τ_f →
      Value.WellFormed D Δ τ'_f →
      SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-ReservedLoan -/
  | resLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      Compat D τ_p τ'_p →
      SharedDTF D Δ Γ τ_c τ'_c → SharedDTF D Δ Γ τ_f τ'_f →
      Value.WellFormed D Δ τ'_p →
      SharedDTF D Δ Γ v₀ v₁
  /-- Focused symbolic elimination, continued from the literal annotation. -/
  | symbolicLeft : ∀ {Γ : LftCtx} {v w : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      SharedDTF D Δ Γ (.lit τ_lit) w → SharedDTF D Δ Γ v w
  /-- Focused activation of a reserved borrow, followed by a continuation. -/
  | resBorrowLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f → LftDead Γ α →
      SharedDTF D Δ Γ (.mutBorrow β τ_f τ_p) v₁ → SharedDTF D Δ Γ v₀ v₁
  /-- Focused reversal to a reserved borrow, preceded by a continuation. -/
  | resBorrowRightF : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₁ = .resBorrow α τ_p β τ_f →
      SharedDTF D Δ Γ v₀ (.mutBorrow β τ_f τ_p) → SharedDTF D Δ Γ v₀ v₁
  /-- Focused activation of a reserved loan (after shortening its reservation to
      `∅`), followed by a continuation. -/
  | resLoanLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f → Compat D τ_p τ_c → Compat D τ_c τ_f →
      SharedDTF D Δ Γ (.mutLoan β τ_f) v₁ →
      (LftDead Γ α ∨ ∃ τ'_p, Compat D τ_p τ'_p ∧ Value.WellFormed D Δ τ'_p) →
      SharedDTF D Δ Γ v₀ v₁
  /-- Focused `SharedSubtype-ReservedLoan-Dead-Right`, preceded by a continuation. -/
  | resLoanRightF : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₁ = .resLoan α τ_p τ_c β τ_f → LftDead Γ α →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      SharedDTF D Δ Γ v₀ (.mutLoan β τ_f) →
      Value.WellFormed D Δ τ_p →
      Value.WellFormed D Δ τ_c →
      SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-Box -/
  | box : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ → v₁ = .box τ' → SharedDTF D Δ Γ τ τ' → SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs → v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), SharedDTF D Δ Γ τs[i] τs'[i]) →
      SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {v₀ v₁ τ τ_p : Value},
      v₀ = τ → v₁ = .bot τ_p → Compat D τ τ_p →
      Value.WellFormed D Δ τ_p →
      SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ → v₁ = τ' → LftDead Γ α →
      SharedDTF D Δ Γ τ τ' → SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-SharedLoan-Left -/
  | shrLoanLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ → v₁ = τ' →
      SharedDTF D Δ Γ τ τ' → SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ → v₁ = .mutLoan α τ' →
      SharedDTF D Δ (Γ.kill α) τ τ' → SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ → v₁ = .shrLoan α τ' →
      SharedDTF D Δ Γ τ τ' → SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-Adt, with deep premises. -/
  | adt : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SharedVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j] ∧ Value.Callable D Δ τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-Cons -/
  | cons : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      v₀ = .cons T n τs υs → v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SharedDTF D Δ Γ υs[k] υs'[k]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-Cons-Adt -/
  | consAdt : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T n τs υs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      n < T_d.constructors.length →
      T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SharedDTF D Δ Γ υs[k] τf[k]) →
      SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-Adt-Struct -/
  | adtStruct : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SharedDTF D Δ Γ τf[k] υs[k]) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      SharedDTF D Δ Γ v₀ v₁
  /-- Proof-only folded comparison via a structure's unfold/refold round trip. -/
  | adtStructAdt : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      αs.length = T_d.lifetimes.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SharedDTF D Δ Γ (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      SharedDTF D Δ Γ v₀ v₁
  /-- SharedSubtype-FnPtr, with deep premises at every fresh choice `(γ, β⃗, δ)` (see
      `SubtypeDTF.fnPtr`). -/
  | fnPtr : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {n n' : Nat}
      {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value},
      v₀ = .fnPtr n C τs τ → v₁ = .fnPtr n' C' τs' τ' →
      Value.Callable D Δ v₀ → Value.Callable D Δ v₁ →
      (hlen : τs.length = τs'.length) →
      ∀ (L : Finset Lifetime) (ιf : Lifetime → List Lifetime → Lifetime → List Lifetime),
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        (ιf γ βs δ).length = n ∧
        (∀ ι ∈ ιf γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ι) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ).SatisfiesList
          (LftVarConstraint.openFree ((ιf γ βs δ).map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C))) →
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        ∀ k (hk : k < τs.length),
        SharedDTF D Δ (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))) →
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh n' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        SharedDTF D Δ (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))) →
      Value.WellFormed D Δ v₁ →
      SharedDTF D Δ Γ v₀ v₁
  | symbolicElim : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit → SharedDTF D Δ Γ v₀ v₁
  | symbolicSubtype : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {s : SymbolId}
      {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      SharedDTF D Δ Γ (.lit τ_lit) (.lit τ'_lit) → SharedDTF D Δ Γ v₀ v₁
  | ifThenElse : ∀ {Γ : LftCtx} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      SharedDTF D Δ Γ τ₀ τ'₀ → SharedDTF D Δ Γ τ₁ τ'₁ → SharedDTF D Δ Γ v₀ v₁

/-- Trans-free mirror of `SharedSubtypeV`. -/
inductive SharedVDTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Variance → Value → Value → Prop where
  | covariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SharedDTF D Δ Γ τ τ' → SharedVDTF D Δ Γ .covariant τ τ'
  | contravariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SharedDTF D Δ Γ τ' τ → SharedVDTF D Δ Γ .contravariant τ τ'
  | invariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SharedDTF D Δ Γ τ τ' → SharedDTF D Δ Γ τ' τ → SharedVDTF D Δ Γ .invariant τ τ'

end

/-! ### Soundness -/

mutual

/-- A deep trans-free derivation is a derivation. -/
theorem SubtypeDTF.toSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {a b : Value} : SubtypeDTF D Δ Γ Α a b → Subtype D Δ Γ Α a b
  | .refl he => .refl he
  | .literalValue he₀ he₁ => .literalValue he₀ he₁
  | .symbolicElim he₀ he₁ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h => .symbolicSubtype he₀ he₁ h.toSubtype
  | .ifThenElse he₀ he₁ h₀ h₁ => .ifThenElse he₀ he₁ h₀.toSubtype h₁.toSubtype
  | .symbolicLeft he h => .transRule (.symbolicElim he rfl) h.toSubtype
  | .mutBorrow he₀ he₁ hl hp hc hw =>
      .mutBorrow he₀ he₁ hl hp.toSubtype hw hc.toSubtype
  | .shrBorrow he₀ he₁ hl h => .shrBorrow he₀ he₁ hl h.toShared
  | .mutLoan he₀ he₁ hl h => .mutLoan he₀ he₁ hl h.toSubtype
  | .shrLoan he₀ he₁ hl h => .shrLoan he₀ he₁ hl h.toSubtype
  | .resLoan he₀ he₁ hα hβ hp hc hf hw =>
      .resLoan he₀ he₁ hα hβ hp.toSubtype hw hc.toSubtype hf.toSubtype
  | .resBorrow he₀ he₁ hα hβ hp hf hw =>
      .resBorrow he₀ he₁ hα hβ hp.toSubtype hf.toSubtype hw
  | .resLoanLeft he _ hcf hs hce hguard h hw => by
      subst he
      exact .transRule
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) hw hs (.refl rfl))
        (.transRule (.resLoanActivate rfl rfl .empty (hce.symm.trans hcf) hguard)
          h.toSubtype)
  | .resBorrowLeft he hd h => .transRule (.resBorrowActivate he rfl hd) h.toSubtype
  | .resLoanRight he hd hpc hcf h hwp hwc =>
      .transRule h.toSubtype (.resLoanDeadRight rfl he hd hpc hcf hwp hwc)
  | .resBorrowRight he h hw =>
      .transRule h.toSubtype
        (.transRule (.resBorrowRight (α := none) rfl rfl)
          (.resBorrow rfl he (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) hw))
  | .shrLoanSubsumed he₀ he₁ hm hl h => .shrLoanSubsumed he₀ he₁ hm hl h.toSubtype
  | .box he₀ he₁ h => .box he₀ he₁ h.toSubtype
  | .tuple he₀ he₁ hlen h => .tuple he₀ he₁ hlen (fun i hi => (h i hi).toSubtype)
  | .bot he₀ he₁ hf hc hw =>
      .bot he₀ he₁ hf hc hw
  | .mutLoanDeadLeft he₀ he₁ hd h => .mutLoanDeadLeft he₀ he₁ hd h.toSubtype
  | .shrLoanDeadLeft he₀ he₁ hd h => .shrLoanDeadLeft he₀ he₁ hd h.toSubtype
  | .mutLoanRight he₀ he₁ h hf => .mutLoanRight he₀ he₁ h.toSubtype hf
  | .mutLoanSame he₀ he₁ h => .mutLoanSame he₀ he₁ h.toSubtype
  | .shrLoanRight he₀ he₁ h => .shrLoanRight he₀ he₁ h.toSubtype
  | .adt he₀ he₁ hd hlenα hα hlenτ h hcall hw' _ =>
      .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj => (h j hj).toSubtypeV) hw' hcall
  | .cons he₀ he₁ hlenτ hc hlenυ h hw' =>
      .cons he₀ he₁ hlenτ hc hw' hlenυ (fun k hk => (h k hk).toSubtype)
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ h =>
      .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ (fun k hk => (h k hk).toSubtype)
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h hcs hw hw' =>
      .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hcs hw hw' hτf hlenυ
        (fun k hk => (h k hk).toSubtype)
  | .adtStructAdt (T := T) (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcs₀ hw₀ => by
      have hu : Subtype D Δ Γ Α a (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) :=
        .adtStruct he₀ rfl hd hlenα hone rfl (fun _ _ => .refl rfl) hcs₀ hw₀ hw₀ rfl rfl
          (fun _ _ => .refl rfl)
      have hn : 0 < T_d.constructors.length := by omega
      have hlenf : (T_d.fieldTypes 0 αs τs).length =
          (T_d.fieldTypes 0 αs' τs').length := by
        simp only [TypeDecl.fieldTypes, List.length_map]
      exact .transRule hu (.consAdt rfl he₁ hd hlenα' hlenτ hc hcs hwf hn rfl hlenf
        (fun k hk => (h k hk).toSubtype))
  | .fnPtr (n := n) (C := C) (C' := C') (τs := τs) (τs' := τs') (τ := τ) (τ' := τ')
      he₀ he₁ hcs hcs' hlen L ιf hc hs h hw => by
      obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset
        (L ∪ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes)
      obtain ⟨βs, hfr⟩ :=
        Fresh.exists (L ∪ (Γ.freshBelow γ).lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) _
      obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset
        (L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          a.allLifetimes ∪ b.allLifetimes)
      obtain ⟨hC', hιlen, hιlive, hC, hsat⟩ := hc γ hγ βs hfr δ hδ
      exact .fnPtr (γ := γ) (δ := δ) hcs hcs' hw
        (fun hx => hγ (by simp only [Finset.mem_union] at hx ⊢; tauto)) rfl
        (C := LftVarConstraint.mapFree (Γ.substDead γ) C)
        (C' := LftVarConstraint.mapFree (Γ.substDead γ) C')
        (τs := τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τs' := τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τ := τ.mapOptLifetimes (Γ.substDead γ)) (τ' := τ'.mapOptLifetimes (Γ.substDead γ))
        (by rw [he₀]; simp only [Value.replaceDead, Value.mapOptLifetimes])
        (by rw [he₁]; simp only [Value.replaceDead, Value.mapOptLifetimes])
        (by simpa only [List.length_map] using hlen)
        (hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)) hC' rfl
        (fun hx => hδ (by simp only [Finset.mem_union] at hx ⊢; tauto)) rfl hιlen hιlive hC hsat
        (fun k hk => by
          simpa only [List.getElem_map] using
            (hs γ hγ βs hfr δ hδ k (by simpa only [List.length_map] using hk)).toSubtype)
        (h γ hγ βs hfr δ hδ).toSubtype

/-- The variance-indexed companion of `SubtypeDTF.toSubtype`. -/
theorem SubtypeVDTF.toSubtypeV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {a b : Value} : SubtypeVDTF D Δ Γ q a b → SubtypeV D Δ Γ q a b
  | .covariant h => .covariant h.toSubtype
  | .contravariant h => .contravariant h.toSubtype
  | .invariant h h' => .invariant h.toSubtype h'.toSubtype

/-- A deep trans-free shared derivation is a shared derivation. -/
theorem SharedDTF.toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} : SharedDTF D Δ Γ a b → SharedSubtype D Δ Γ a b
  | .refl he => .refl he
  | .literalValue he₀ he₁ => .literalValue he₀ he₁
  | .mutBorrow he₀ he₁ hl hp hc hw =>
      .mutBorrow he₀ he₁ hl hp.toShared hw hc.toShared.of_empty_alpha
  | .shrBorrow he₀ he₁ hl h => .shrBorrow he₀ he₁ hl h.toShared
  | .mutLoan he₀ he₁ hl h => .mutLoan he₀ he₁ hl h.toShared
  | .shrLoan he₀ he₁ h => by
      subst he₀ he₁
      exact SubtypeM.shrLoan_shared h.toShared
  | .resBorrow he₀ he₁ hα hβ hp hf hw =>
      .resBorrow he₀ he₁ hα hβ hp.toShared.of_empty_alpha hf.toShared hw
  | .resLoan he₀ he₁ hα hβ hp hc hf hw =>
      .sharedResLoan rfl he₀ he₁ hα hβ hp hw hc.toShared.of_empty_alpha hf.toShared
  | .symbolicLeft he h => .transRule (.symbolicElim he rfl) h.toShared
  | .resBorrowLeft he hd h => .transRule (.resBorrowActivate he rfl hd) h.toShared
  | .resBorrowRightF he h => .transRule h.toShared (.resBorrowRight rfl he)
  | .resLoanLeft he hpc hcf h hw => by
      subst he
      rcases hw with hd | ⟨τ'_p, hpp, hw'⟩
      · exact .transRule (.sharedResLoanActivate rfl rfl rfl hd hpc hcf) h.toShared
      · exact .transRule
          (.sharedResLoan rfl rfl rfl (.deadLe .empty) (.refl rfl) hpp hw' (.refl rfl) (.refl rfl))
          (.transRule (.sharedResLoanActivate rfl rfl rfl .empty (hpp.symm.trans hpc) hcf)
            h.toShared)
  | .resLoanRightF he hd hpc hcf h hwp hwc =>
      .transRule h.toShared (.resLoanDeadRight rfl he hd hpc hcf hwp hwc)
  | .box he₀ he₁ h => .box he₀ he₁ h.toShared
  | .tuple he₀ he₁ hlen h => .tuple he₀ he₁ hlen (fun i hi => (h i hi).toShared)
  | .bot he₀ he₁ hc hw =>
      .sharedBot rfl he₀ he₁ hc hw
  | .mutLoanDeadLeft he₀ he₁ hd h => .mutLoanDeadLeft he₀ he₁ hd h.toShared
  | .shrLoanLeft he₀ he₁ h => .sharedShrLoanLeft rfl he₀ he₁ h.toShared
  | .mutLoanRight he₀ he₁ h => .sharedMutLoanRight rfl he₀ he₁ h.toShared
  | .shrLoanRight he₀ he₁ h => .shrLoanRight he₀ he₁ h.toShared.of_empty_alpha
  | .adt he₀ he₁ hd hlenα hα hlenτ hsh hcall hw' _ =>
      .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj => (hsh j hj).toSharedV) hw' hcall
  | .cons he₀ he₁ hlenτ hc hlenυ h hw' =>
      .cons he₀ he₁ hlenτ hc hw' hlenυ (fun k hk => (h k hk).toShared)
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ h =>
      .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ (fun k hk => (h k hk).toShared)
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h hcs hw hw' =>
      .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hcs hw hw' hτf hlenυ
        (fun k hk => (h k hk).toShared)
  | .adtStructAdt (T := T) (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcs₀ hw₀ => by
      have hu : SharedSubtype D Δ Γ a (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) :=
        .adtStruct he₀ rfl hd hlenα hone rfl (fun _ _ => .refl rfl) hcs₀ hw₀ hw₀ rfl rfl
          (fun _ _ => .refl rfl)
      have hn : 0 < T_d.constructors.length := by omega
      have hlenf : (T_d.fieldTypes 0 αs τs).length =
          (T_d.fieldTypes 0 αs' τs').length := by
        simp only [TypeDecl.fieldTypes, List.length_map]
      exact .transRule hu (.consAdt rfl he₁ hd hlenα' hlenτ hc hcs hwf hn rfl hlenf
        (fun k hk => (h k hk).toShared))
  | .fnPtr (n := n) (C := C) (C' := C') (τs := τs) (τs' := τs') (τ := τ) (τ' := τ')
      he₀ he₁ hcs hcs' hlen L ιf hc hs h hw => by
      obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset
        (L ∪ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes)
      obtain ⟨βs, hfr⟩ :=
        Fresh.exists (L ∪ (Γ.freshBelow γ).lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) _
      obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset
        (L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          a.allLifetimes ∪ b.allLifetimes)
      obtain ⟨hC', hιlen, hιlive, hC, hsat⟩ := hc γ hγ βs hfr δ hδ
      exact .fnPtr (γ := γ) (δ := δ) hcs hcs' hw
        (fun hx => hγ (by simp only [Finset.mem_union] at hx ⊢; tauto)) rfl
        (C := LftVarConstraint.mapFree (Γ.substDead γ) C)
        (C' := LftVarConstraint.mapFree (Γ.substDead γ) C')
        (τs := τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τs' := τs'.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τ := τ.mapOptLifetimes (Γ.substDead γ)) (τ' := τ'.mapOptLifetimes (Γ.substDead γ))
        (by rw [he₀]; simp only [Value.replaceDead, Value.mapOptLifetimes])
        (by rw [he₁]; simp only [Value.replaceDead, Value.mapOptLifetimes])
        (by simpa only [List.length_map] using hlen)
        (hfr.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)) hC' rfl
        (fun hx => hδ (by simp only [Finset.mem_union] at hx ⊢; tauto)) rfl hιlen hιlive hC hsat
        (fun k hk => by
          simpa only [List.getElem_map] using
            (hs γ hγ βs hfr δ hδ k (by simpa only [List.length_map] using hk)).toShared)
        (h γ hγ βs hfr δ hδ).toShared
  | .symbolicElim he₀ he₁ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h => .symbolicSubtype he₀ he₁ h.toShared
  | .ifThenElse he₀ he₁ h₀ h₁ => .ifThenElse he₀ he₁ h₀.toShared h₁.toShared

/-- The variance-indexed companion of `SharedDTF.toShared`. -/
theorem SharedVDTF.toSharedV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {a b : Value} : SharedVDTF D Δ Γ q a b → SharedSubtypeV D Δ Γ q a b
  | .covariant h => .covariant h.toShared
  | .contravariant h => .contravariant h.toShared
  | .invariant h h' => .invariant h.toShared h'.toShared

end

/-- Deep trans-free subtyping relates closed values to closed values. -/
theorem SubtypeDTF.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {a b : Value} (h : SubtypeDTF D Δ Γ Α a b) : a.Closed ↔ b.Closed :=
  h.toSubtype.closed_iff hD

/-- Deep trans-free shared subtyping relates closed values to closed values. -/
theorem SharedDTF.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (h : SharedDTF D Δ Γ a b) : a.Closed ↔ b.Closed :=
  h.toShared.closed_iff hD

/-- Well-formedness along a variance-indexed deep trans-free comparison whose variance
    is at least covariant: forward preservation of the underlying derivation. -/
theorem SubtypeVDTF.wf_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {a b : Value} (h : SubtypeVDTF D Δ Γ q a b) (hD : D.WellFormed)
    (hq : .covariant ≤ q) (hw : a.WellFormed D Δ) : b.WellFormed D Δ := by
  cases h with
  | covariant h₀ => exact h₀.toSubtype.wf_fwd hD hw
  | contravariant _ => exact absurd hq Variance.covariant_not_le_contravariant
  | invariant h₀ _ => exact h₀.toSubtype.wf_fwd hD hw

/-- `SubtypeVDTF.wf_cov` at a variance that is at least contravariant: the target's
    well-formedness gives the source's, by forward preservation of the reversed
    derivation. -/
theorem SubtypeVDTF.wf_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {a b : Value} (h : SubtypeVDTF D Δ Γ q a b) (hD : D.WellFormed)
    (hq : .contravariant ≤ q) (hw : b.WellFormed D Δ) : a.WellFormed D Δ := by
  cases h with
  | covariant _ => exact absurd hq Variance.contravariant_not_le_covariant
  | contravariant h₀ => exact h₀.toSubtype.wf_fwd hD hw
  | invariant _ h₁ => exact h₁.toSubtype.wf_fwd hD hw

/-- `SubtypeVDTF.wf_cov` for shared subtyping. -/
theorem SharedVDTF.wf_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {a b : Value} (h : SharedVDTF D Δ Γ q a b) (hD : D.WellFormed)
    (hq : .covariant ≤ q) (hw : a.WellFormed D Δ) : b.WellFormed D Δ := by
  cases h with
  | covariant h₀ => exact h₀.toShared.wf_fwd hD hw
  | contravariant _ => exact absurd hq Variance.covariant_not_le_contravariant
  | invariant h₀ _ => exact h₀.toShared.wf_fwd hD hw

/-- `SubtypeVDTF.wf_contra` for shared subtyping. -/
theorem SharedVDTF.wf_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {a b : Value} (h : SharedVDTF D Δ Γ q a b) (hD : D.WellFormed)
    (hq : .contravariant ≤ q) (hw : b.WellFormed D Δ) : a.WellFormed D Δ := by
  cases h with
  | covariant _ => exact absurd hq Variance.contravariant_not_le_covariant
  | contravariant h₀ => exact h₀.toShared.wf_fwd hD hw
  | invariant _ h₁ => exact h₁.toShared.wf_fwd hD hw

end BorrowCheck.BC

end
