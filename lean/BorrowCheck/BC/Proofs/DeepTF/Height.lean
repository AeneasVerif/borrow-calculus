/-
  BorrowCheck.BC.Proofs.DeepTF.Height — finite height certificates for the deep
  trans-free forms `SubtypeDTF` / `SharedDTF` (`DeepTF/Defs.lean`).

  This is the deep counterpart of `SubtypeTFHeight` (`TransFree.lean`): every
  premise, including those of `Subtype-FnPtr`, `Subtype-SharedBorrow` and the
  callable-marked arguments of `SharedSubtype-Adt`, sits one level below its
  conclusion. Cut elimination (`DeepTF/Cut.lean`) is by induction on these
  heights.

  Proved here: `erase` (a certificate is a derivation), `transport` (heights may
  grow, the context may weaken and the shared-loan index may be retargeted),
  and `hasHeight` (every derivation has a certificate). Consequences for the
  height-free judgements: `SubtypeDTF.mono`, `SubtypeDTF.retarget_alpha`,
  `SharedDTF.mono`.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Defs

@[expose] public section

namespace BorrowCheck.BC

mutual

inductive SubtypeDTFH (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → LftSet → Value → Value → Prop where
  | refl : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ τ : Value},
      v₀ = τ →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ τ
  | literalValue : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) → v₁ = lit.toType →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | symbolicElim : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | symbolicSubtype : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      SubtypeDTFH D Δ n Γ Α (.lit τ_lit) (.lit τ'_lit) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | ifThenElse : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value}
      {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      SubtypeDTFH D Δ n Γ Α τ₀ τ'₀ → SubtypeDTFH D Δ n Γ Α τ₁ τ'₁ →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | symbolicLeft : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      SubtypeDTFH D Δ n Γ Α (.lit τ_lit) w →
      SubtypeDTFH D Δ (n + 1) Γ Α v w
  | mutBorrow : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeDTFH D Δ n Γ ∅ τ'_p τ_p →
      SubtypeDTFH D Δ n Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | shrBorrow : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedDTFH D Δ n Γ τ τ' →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | mutLoan : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SubtypeDTFH D Δ n Γ Α τ τ' →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | shrLoan : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      SubtypeDTFH D Δ n Γ (insert β Α) τ τ' →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | resLoan : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeDTFH D Δ n Γ ∅ τ'_p τ_p →
      SubtypeDTFH D Δ n Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeDTFH D Δ n Γ Α τ_f τ'_f →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | resBorrow : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeDTFH D Δ n Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      SubtypeDTFH D Δ n Γ ∅ τ'_f τ_f →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | resLoanLeft : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f e : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ_c e → Compat D τ_c e →
      Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) →
      SubtypeDTFH D Δ n Γ Α (.mutLoan β τ_f) v₁ →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | resBorrowLeft : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      SubtypeDTFH D Δ n Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | resLoanRight : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeDTFH D Δ n Γ Α v₀ (.mutLoan β τ_f) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | resBorrowRight : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeDTFH D Δ n Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanSubsumed : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      β ∈ Α →
      LftLe Γ α β →
      SubtypeDTFH D Δ n Γ Α τ τ' →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | box : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SubtypeDTFH D Δ n Γ Α τ τ' →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | tuple : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SubtypeDTFH D Δ n Γ Α τs[i] τs'[i]) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | bot : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      Forgettable D Δ Γ Α false τ →
      Compat D τ_b τ →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanDeadLeft : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeDTFH D Δ n Γ Α τ τ' →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanDeadLeft : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeDTFH D Δ n Γ Α τ τ' →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanRight : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeDTFH D Δ n (Γ.kill α) Α τ τ' →
      Forgettable D Δ Γ Α true τ →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanSame : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeDTFH D Δ n Γ Α τ τ' →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanRight : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SubtypeDTFH D Δ n Γ (insert α Α) τ τ' →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | adt : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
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
        SubtypeVDTFH D Δ n Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | cons : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {i : Nat}
      {τs τs' υs υs' : List Value},
      v₀ = .cons T i τs υs →
      v₁ = .cons T i τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeDTFH D Δ n Γ Α υs[k] υs'[k]) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | consAdt : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl} {i : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T i τs υs →
      v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      i < T_d.constructors.length →
      T_d.fieldTypes i αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeDTFH D Δ n Γ Α υs[k] τf[k]) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | adtStruct : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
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
      (∀ k (hk : k < τf.length), SubtypeDTFH D Δ n Γ Α τf[k] υs[k]) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | adtStructAdt : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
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
        SubtypeDTFH D Δ n Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | fnPtr : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {τs τs' : List Value} {τ τ' : Value},
      v₀ = .fnPtr τs τ → v₁ = .fnPtr τs' τ' →
      (hlen : τs.length = τs'.length) →
      (∀ k (hk : k < τs.length), SubtypeDTFH D Δ n Γ ∅ τs'[k] τs[k]) →
      SubtypeDTFH D Δ n Γ ∅ τ τ' →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁

inductive SubtypeVDTFH (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → Variance → Value → Value → Prop where
  | covariant : ∀ {n : Nat} {Γ : LftCtx} {τ τ' : Value},
      SubtypeDTFH D Δ n Γ ∅ τ τ' →
      SubtypeVDTFH D Δ (n + 1) Γ .covariant τ τ'
  | contravariant : ∀ {n : Nat} {Γ : LftCtx} {τ τ' : Value},
      SubtypeDTFH D Δ n Γ ∅ τ' τ →
      SubtypeVDTFH D Δ (n + 1) Γ .contravariant τ τ'
  | invariant : ∀ {n : Nat} {Γ : LftCtx} {τ τ' : Value},
      SubtypeDTFH D Δ n Γ ∅ τ τ' →
      SubtypeDTFH D Δ n Γ ∅ τ' τ →
      SubtypeVDTFH D Δ (n + 1) Γ .invariant τ τ'

inductive SharedDTFH (D : DeclCtx) (Δ : TyVarCtx) : Nat → LftCtx → Value → Value → Prop where
  | refl : ∀ {n : Nat} {Γ : LftCtx} {v₀ τ : Value},
      v₀ = τ → SharedDTFH D Δ (n + 1) Γ v₀ τ
  | literalValue : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) → v₁ = lit.toType → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | mutBorrow : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c → v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SharedDTFH D Δ n Γ τ'_p τ_p →
      SharedDTFH D Δ n Γ τ_c τ'_c →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | shrBorrow : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ → v₁ = .shrBorrow β τ' →
      LftGe Γ α β → SharedDTFH D Δ n Γ τ τ' → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | mutLoan : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ → v₁ = .mutLoan β τ' →
      LftLe Γ α β → SharedDTFH D Δ n Γ τ τ' → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | shrLoan : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ → v₁ = .shrLoan β τ' →
      SharedDTFH D Δ n Γ τ τ' → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | resBorrow : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f → v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SharedDTFH D Δ n Γ τ_p τ'_p → SharedDTFH D Δ n Γ τ'_f τ_f →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | resLoan : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      Compat D τ_p τ'_p →
      SharedDTFH D Δ n Γ τ_c τ'_c → SharedDTFH D Δ n Γ τ_f τ'_f →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | symbolicLeft : ∀ {n : Nat} {Γ : LftCtx} {v w : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      SharedDTFH D Δ n Γ (.lit τ_lit) w → SharedDTFH D Δ (n + 1) Γ v w
  | resBorrowLeft : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f → LftDead Γ α →
      SharedDTFH D Δ n Γ (.mutBorrow β τ_f τ_p) v₁ → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | resBorrowRightF : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₁ = .resBorrow α τ_p β τ_f →
      SharedDTFH D Δ n Γ v₀ (.mutBorrow β τ_f τ_p) → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | resLoanLeft : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f → Compat D τ_p τ_c → Compat D τ_c τ_f →
      SharedDTFH D Δ n Γ (.mutLoan β τ_f) v₁ → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | resLoanRightF : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₁ = .resLoan α τ_p τ_c β τ_f → LftDead Γ α →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      SharedDTFH D Δ n Γ v₀ (.mutLoan β τ_f) → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | box : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ → v₁ = .box τ' → SharedDTFH D Δ n Γ τ τ' → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | tuple : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs → v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), SharedDTFH D Δ n Γ τs[i] τs'[i]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | bot : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ τ τ_p : Value},
      v₀ = τ → v₁ = .bot τ_p → Compat D τ τ_p → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | mutLoanDeadLeft : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ → v₁ = τ' → LftDead Γ α →
      SharedDTFH D Δ n Γ τ τ' → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | shrLoanLeft : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ → v₁ = τ' →
      SharedDTFH D Δ n Γ τ τ' → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | mutLoanRight : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ → v₁ = .mutLoan α τ' →
      SharedDTFH D Δ n (Γ.kill α) τ τ' → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | shrLoanRight : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ → v₁ = .shrLoan α τ' →
      SharedDTFH D Δ n Γ τ τ' → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | adt : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T αs τs → v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), T_d.callableClause j = true →
        SubtypeVDTFH D Δ n Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), T_d.callableClause j = false →
        SharedVDTFH D Δ n Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | cons : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {i : Nat}
      {τs τs' υs υs' : List Value},
      v₀ = .cons T i τs υs → v₁ = .cons T i τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SharedDTFH D Δ n Γ υs[k] υs'[k]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | consAdt : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {i : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T i τs υs → v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      i < T_d.constructors.length →
      T_d.fieldTypes i αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SharedDTFH D Δ n Γ υs[k] τf[k]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | adtStruct : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .adt T αs τs → v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SharedDTFH D Δ n Γ τf[k] υs[k]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | adtStructAdt : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T αs τs → v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      αs.length = T_d.lifetimes.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SharedDTFH D Δ n Γ (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | fnPtr : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {τs τs' : List Value} {τ τ' : Value},
      v₀ = .fnPtr τs τ → v₁ = .fnPtr τs' τ' →
      (hlen : τs.length = τs'.length) →
      (∀ k (hk : k < τs.length), SubtypeDTFH D Δ n Γ ∅ τs'[k] τs[k]) →
      SubtypeDTFH D Δ n Γ ∅ τ τ' →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | symbolicElim : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | symbolicSubtype : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {s : SymbolId}
      {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      SharedDTFH D Δ n Γ (.lit τ_lit) (.lit τ'_lit) → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | ifThenElse : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      SharedDTFH D Δ n Γ τ₀ τ'₀ → SharedDTFH D Δ n Γ τ₁ τ'₁ → SharedDTFH D Δ (n + 1) Γ v₀ v₁

inductive SharedVDTFH (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → Variance → Value → Value → Prop where
  | covariant : ∀ {n : Nat} {Γ : LftCtx} {τ τ' : Value},
      SharedDTFH D Δ n Γ τ τ' → SharedVDTFH D Δ (n + 1) Γ .covariant τ τ'
  | contravariant : ∀ {n : Nat} {Γ : LftCtx} {τ τ' : Value},
      SharedDTFH D Δ n Γ τ' τ → SharedVDTFH D Δ (n + 1) Γ .contravariant τ τ'
  | invariant : ∀ {n : Nat} {Γ : LftCtx} {τ τ' : Value},
      SharedDTFH D Δ n Γ τ τ' → SharedDTFH D Δ n Γ τ' τ → SharedVDTFH D Δ (n + 1) Γ .invariant τ τ'

end

/-! ### Erasure — a certificate is a derivation -/

mutual

theorem SubtypeDTFH.erase {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {Α : LftSet} {v w : Value} : SubtypeDTFH D Δ n Γ Α v w → SubtypeDTF D Δ Γ Α v w
  | .refl he => .refl he
  | .literalValue he₀ he₁ => .literalValue he₀ he₁
  | .symbolicElim he₀ he₁ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h => .symbolicSubtype he₀ he₁ h.erase
  | .ifThenElse he₀ he₁ h₀ h₁ => .ifThenElse he₀ he₁ h₀.erase h₁.erase
  | .symbolicLeft he h => .symbolicLeft he h.erase
  | .mutBorrow he₀ he₁ hl hp hc => .mutBorrow he₀ he₁ hl hp.erase hc.erase
  | .shrBorrow he₀ he₁ hl h => .shrBorrow he₀ he₁ hl h.erase
  | .mutLoan he₀ he₁ hl h => .mutLoan he₀ he₁ hl h.erase
  | .shrLoan he₀ he₁ hl h => .shrLoan he₀ he₁ hl h.erase
  | .resLoan he₀ he₁ hα hβ hp hc hf => .resLoan he₀ he₁ hα hβ hp.erase hc.erase hf.erase
  | .resBorrow he₀ he₁ hα hβ hp hf => .resBorrow he₀ he₁ hα hβ hp.erase hf.erase
  | .resLoanLeft he hpc hcf hs hce hguard h => .resLoanLeft he hpc hcf hs hce hguard h.erase
  | .resBorrowLeft he hd h => .resBorrowLeft he hd h.erase
  | .resLoanRight he hd hpc hcf h => .resLoanRight he hd hpc hcf h.erase
  | .resBorrowRight he h => .resBorrowRight he h.erase
  | .shrLoanSubsumed he₀ he₁ hm hl h => .shrLoanSubsumed he₀ he₁ hm hl h.erase
  | .box he₀ he₁ h => .box he₀ he₁ h.erase
  | .tuple he₀ he₁ hlen h => .tuple he₀ he₁ hlen (fun i hi => (h i hi).erase)
  | .bot he₀ he₁ hf hc => .bot he₀ he₁ hf hc
  | .mutLoanDeadLeft he₀ he₁ hd h => .mutLoanDeadLeft he₀ he₁ hd h.erase
  | .shrLoanDeadLeft he₀ he₁ hd h => .shrLoanDeadLeft he₀ he₁ hd h.erase
  | .mutLoanRight he₀ he₁ h hf => .mutLoanRight he₀ he₁ h.erase hf
  | .mutLoanSame he₀ he₁ h => .mutLoanSame he₀ he₁ h.erase
  | .shrLoanRight he₀ he₁ h => .shrLoanRight he₀ he₁ h.erase
  | .adt he₀ he₁ hd hlenα hα hlenτ h =>
      .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj => (h j hj).erase)
  | .cons he₀ he₁ hlenτ hc hlenυ h =>
      .cons he₀ he₁ hlenτ hc hlenυ (fun k hk => (h k hk).erase)
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h =>
      .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ (fun k hk => (h k hk).erase)
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h =>
      .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ (fun k hk => (h k hk).erase)
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc h =>
      .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc (fun k hk => (h k hk).erase)
  | .fnPtr he₀ he₁ hlen hs h => .fnPtr he₀ he₁ hlen (fun k hk => (hs k hk).erase) h.erase

theorem SubtypeVDTFH.erase {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} : SubtypeVDTFH D Δ n Γ q v w → SubtypeVDTF D Δ Γ q v w
  | .covariant h => .covariant h.erase
  | .contravariant h => .contravariant h.erase
  | .invariant h h' => .invariant h.erase h'.erase

theorem SharedDTFH.erase {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {v w : Value} : SharedDTFH D Δ n Γ v w → SharedDTF D Δ Γ v w
  | .refl he => .refl he
  | .literalValue he₀ he₁ => .literalValue he₀ he₁
  | .mutBorrow he₀ he₁ hl hp hc => .mutBorrow he₀ he₁ hl hp.erase hc.erase
  | .shrBorrow he₀ he₁ hl h => .shrBorrow he₀ he₁ hl h.erase
  | .mutLoan he₀ he₁ hl h => .mutLoan he₀ he₁ hl h.erase
  | .shrLoan he₀ he₁ h => .shrLoan he₀ he₁ h.erase
  | .resBorrow he₀ he₁ hα hβ hp hf => .resBorrow he₀ he₁ hα hβ hp.erase hf.erase
  | .resLoan he₀ he₁ hα hβ hp hc hf => .resLoan he₀ he₁ hα hβ hp hc.erase hf.erase
  | .symbolicLeft he h => .symbolicLeft he h.erase
  | .resBorrowLeft he hd h => .resBorrowLeft he hd h.erase
  | .resBorrowRightF he h => .resBorrowRightF he h.erase
  | .resLoanLeft he hpc hcf h => .resLoanLeft he hpc hcf h.erase
  | .resLoanRightF he hd hpc hcf h => .resLoanRightF he hd hpc hcf h.erase
  | .box he₀ he₁ h => .box he₀ he₁ h.erase
  | .tuple he₀ he₁ hlen h => .tuple he₀ he₁ hlen (fun i hi => (h i hi).erase)
  | .bot he₀ he₁ hc => .bot he₀ he₁ hc
  | .mutLoanDeadLeft he₀ he₁ hd h => .mutLoanDeadLeft he₀ he₁ hd h.erase
  | .shrLoanLeft he₀ he₁ h => .shrLoanLeft he₀ he₁ h.erase
  | .mutLoanRight he₀ he₁ h => .mutLoanRight he₀ he₁ h.erase
  | .shrLoanRight he₀ he₁ h => .shrLoanRight he₀ he₁ h.erase
  | .adt he₀ he₁ hd hlenα hα hlenτ hcal hsh =>
      .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj hc => (hcal j hj hc).erase)
        (fun j hj hc => (hsh j hj hc).erase)
  | .cons he₀ he₁ hlenτ hc hlenυ h =>
      .cons he₀ he₁ hlenτ hc hlenυ (fun k hk => (h k hk).erase)
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h =>
      .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ (fun k hk => (h k hk).erase)
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h =>
      .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ (fun k hk => (h k hk).erase)
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc h =>
      .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc (fun k hk => (h k hk).erase)
  | .fnPtr he₀ he₁ hlen hs h => .fnPtr he₀ he₁ hlen (fun k hk => (hs k hk).erase) h.erase
  | .symbolicElim he₀ he₁ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h => .symbolicSubtype he₀ he₁ h.erase
  | .ifThenElse he₀ he₁ h₀ h₁ => .ifThenElse he₀ he₁ h₀.erase h₁.erase

theorem SharedVDTFH.erase {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} : SharedVDTFH D Δ n Γ q v w → SharedVDTF D Δ Γ q v w
  | .covariant h => .covariant h.erase
  | .contravariant h => .contravariant h.erase
  | .invariant h h' => .invariant h.erase h'.erase

end

private theorem SubtypeDTFH.pos {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx} {Α : LftSet}
    {v w : Value} (h : SubtypeDTFH D Δ n Γ Α v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem SubtypeVDTFH.pos {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} (h : SubtypeVDTFH D Δ n Γ q v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem SharedDTFH.pos {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {v w : Value} (h : SharedDTFH D Δ n Γ v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem SharedVDTFH.pos {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} (h : SharedVDTFH D Δ n Γ q v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

/-! ### Transport — larger heights, weaker contexts, retargeted indices -/

mutual

theorem SubtypeDTFH.transport {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {Α : LftSet} {v w : Value} :
    SubtypeDTFH D Δ n Γ Α v w → ∀ {m : Nat} {Γ' : LftCtx} {Α' : LftSet}, n ≤ m →
      Ctx.Le Γ Γ' → AlphaRetarget Γ' Α Α' → SubtypeDTFH D Δ m Γ' Α' v w
  | h, 0, _, _, hn, _, _ => absurd hn (by have := h.pos; omega)
  | .refl he, _ + 1, _, _, _, _, _ => .refl he
  | .literalValue he₀ he₁, _ + 1, _, _, _, _, _ => .literalValue he₀ he₁
  | .symbolicElim he₀ he₁, _ + 1, _, _, _, _, _ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h, _ + 1, _, _, hn, hΓ, hΑ =>
      .symbolicSubtype he₀ he₁ (h.transport (by omega) hΓ hΑ)
  | .ifThenElse he₀ he₁ h₀ h₁, _ + 1, _, _, hn, hΓ, hΑ =>
      .ifThenElse he₀ he₁ (h₀.transport (by omega) hΓ hΑ) (h₁.transport (by omega) hΓ hΑ)
  | .symbolicLeft he h, _ + 1, _, _, hn, hΓ, hΑ =>
      .symbolicLeft he (h.transport (by omega) hΓ hΑ)
  | .mutBorrow he₀ he₁ hl hp hc, _ + 1, _, _, hn, hΓ, hΑ =>
      .mutBorrow he₀ he₁ (hΓ.lftLe hl) (hp.transport (by omega) hΓ AlphaRetarget.empty)
        (hc.transport (by omega) hΓ (AlphaRetarget.filterLe_ctxLe hΓ hΑ))
  | .shrBorrow he₀ he₁ hl h, _ + 1, _, _, hn, hΓ, _ =>
      .shrBorrow he₀ he₁ (hΓ.lftLe hl) (h.transport (by omega) hΓ)
  | .mutLoan he₀ he₁ hl h, _ + 1, _, _, hn, hΓ, hΑ =>
      .mutLoan he₀ he₁ (hΓ.lftLe hl) (h.transport (by omega) hΓ hΑ)
  | .shrLoan he₀ he₁ hl h, _ + 1, _, _, hn, hΓ, hΑ =>
      .shrLoan he₀ he₁ (hΓ.lftLe hl) (h.transport (by omega) hΓ (hΑ.insert_le (.refl rfl)))
  | .resLoan he₀ he₁ hα hβ hp hc hf, _ + 1, _, _, hn, hΓ, hΑ =>
      .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
        (hp.transport (by omega) hΓ AlphaRetarget.empty)
        (hc.transport (by omega) hΓ (AlphaRetarget.filterLe_ctxLe hΓ hΑ))
        (hf.transport (by omega) hΓ hΑ)
  | .resBorrow he₀ he₁ hα hβ hp hf, _ + 1, _, _, hn, hΓ, hΑ =>
      .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
        (hp.transport (by omega) hΓ (AlphaRetarget.filterLe_ctxLe hΓ hΑ))
        (hf.transport (by omega) hΓ AlphaRetarget.empty)
  | .resLoanLeft he hpc hcf hs hce hguard h, _ + 1, _, _, hn, hΓ, hΑ =>
      .resLoanLeft he hpc hcf ((hs.mono hΓ).retarget_alpha (AlphaRetarget.filterLe_ctxLe hΓ hΑ))
        hce (hguard.mono hΓ) (h.transport (by omega) hΓ hΑ)
  | .resBorrowLeft he hd h, _ + 1, _, _, hn, hΓ, hΑ =>
      .resBorrowLeft he (hΓ.lftDead hd) (h.transport (by omega) hΓ hΑ)
  | .resLoanRight he hd hpc hcf h, _ + 1, _, _, hn, hΓ, hΑ =>
      .resLoanRight he (hΓ.lftDead hd) hpc hcf (h.transport (by omega) hΓ hΑ)
  | .resBorrowRight he h, _ + 1, _, _, hn, hΓ, hΑ =>
      .resBorrowRight he (h.transport (by omega) hΓ hΑ)
  | .shrLoanSubsumed he₀ he₁ hm hl h, _ + 1, _, _, hn, hΓ, hΑ => by
      rcases hΑ _ hm with hd | ⟨β', hm', hle'⟩
      · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hd (hΓ.lftLe hl))
          (h.transport (by omega) hΓ hΑ)
      · exact .shrLoanSubsumed he₀ he₁ hm' (LftLe.trans (hΓ.lftLe hl) hle')
          (h.transport (by omega) hΓ hΑ)
  | .box he₀ he₁ h, _ + 1, _, _, hn, hΓ, hΑ => .box he₀ he₁ (h.transport (by omega) hΓ hΑ)
  | .tuple he₀ he₁ hlen h, _ + 1, _, _, hn, hΓ, hΑ =>
      .tuple he₀ he₁ hlen (fun i hi => (h i hi).transport (by omega) hΓ hΑ)
  | .bot he₀ he₁ hf hc, _ + 1, _, _, _, hΓ, hΑ =>
      .bot he₀ he₁ ((hf.mono hΓ).change_alpha hΑ.forgettable) hc
  | .mutLoanDeadLeft he₀ he₁ hd h, _ + 1, _, _, hn, hΓ, hΑ =>
      .mutLoanDeadLeft he₀ he₁ (hΓ.lftDead hd) (h.transport (by omega) hΓ hΑ)
  | .shrLoanDeadLeft he₀ he₁ hd h, _ + 1, _, _, hn, hΓ, hΑ =>
      .shrLoanDeadLeft he₀ he₁ (hΓ.lftDead hd) (h.transport (by omega) hΓ hΑ)
  | .mutLoanRight he₀ he₁ h hf, _ + 1, _, _, hn, hΓ, hΑ =>
      .mutLoanRight he₀ he₁ (h.transport (by omega) (hΓ.kill _) (hΑ.kill _))
        (hf.mono hΓ).change_alpha_inside
  | .mutLoanSame he₀ he₁ h, _ + 1, _, _, hn, hΓ, hΑ =>
      .mutLoanSame he₀ he₁ (h.transport (by omega) hΓ hΑ)
  | .shrLoanRight he₀ he₁ h, _ + 1, _, _, hn, hΓ, hΑ =>
      .shrLoanRight he₀ he₁ (h.transport (by omega) hΓ (hΑ.insert_le (.refl rfl)))
  | .adt he₀ he₁ hd hlenα hα hlenτ h, _ + 1, _, _, hn, hΓ, _ =>
      .adt he₀ he₁ hd hlenα (fun i hi => LftComp.mono hΓ (hα i hi)) hlenτ
        (fun j hj => (h j hj).transport (by omega) hΓ)
  | .cons he₀ he₁ hlenτ hc hlenυ h, _ + 1, _, _, hn, hΓ, hΑ =>
      .cons he₀ he₁ hlenτ hc hlenυ (fun k hk => (h k hk).transport (by omega) hΓ hΑ)
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hi hτf hlenυ h, _ + 1, _, _, hn, hΓ, hΑ =>
      .consAdt he₀ he₁ hd hlenα hlenτ hc hi hτf hlenυ
        (fun k hk => (h k hk).transport (by omega) hΓ hΑ)
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h, _ + 1, _, _, hn, hΓ, hΑ =>
      .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ
        (fun k hk => (h k hk).transport (by omega) hΓ hΑ)
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc h, _ + 1, _, _, hn, hΓ, hΑ =>
      .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc
        (fun k hk => (h k hk).transport (by omega) hΓ hΑ)
  | .fnPtr he₀ he₁ hlen hs h, _ + 1, _, _, hn, hΓ, _ =>
      .fnPtr he₀ he₁ hlen (fun k hk => (hs k hk).transport (by omega) hΓ AlphaRetarget.empty)
        (h.transport (by omega) hΓ AlphaRetarget.empty)

private theorem SubtypeVDTFH.transport {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} :
    SubtypeVDTFH D Δ n Γ q v w → ∀ {m : Nat} {Γ' : LftCtx}, n ≤ m → Ctx.Le Γ Γ' →
      SubtypeVDTFH D Δ m Γ' q v w
  | h, 0, _, hn, _ => absurd hn (by have := h.pos; omega)
  | .covariant h, _ + 1, _, hn, hΓ => .covariant (h.transport (by omega) hΓ AlphaRetarget.empty)
  | .contravariant h, _ + 1, _, hn, hΓ =>
      .contravariant (h.transport (by omega) hΓ AlphaRetarget.empty)
  | .invariant h h', _ + 1, _, hn, hΓ =>
      .invariant (h.transport (by omega) hΓ AlphaRetarget.empty)
        (h'.transport (by omega) hΓ AlphaRetarget.empty)

theorem SharedDTFH.transport {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {v w : Value} :
    SharedDTFH D Δ n Γ v w → ∀ {m : Nat} {Γ' : LftCtx}, n ≤ m → Ctx.Le Γ Γ' →
      SharedDTFH D Δ m Γ' v w
  | h, 0, _, hn, _ => absurd hn (by have := h.pos; omega)
  | .refl he, _ + 1, _, _, _ => .refl he
  | .literalValue he₀ he₁, _ + 1, _, _, _ => .literalValue he₀ he₁
  | .mutBorrow he₀ he₁ hl hp hc, _ + 1, _, hn, hΓ =>
      .mutBorrow he₀ he₁ (hΓ.lftLe hl) (hp.transport (by omega) hΓ) (hc.transport (by omega) hΓ)
  | .shrBorrow he₀ he₁ hl h, _ + 1, _, hn, hΓ =>
      .shrBorrow he₀ he₁ (hΓ.lftLe hl) (h.transport (by omega) hΓ)
  | .mutLoan he₀ he₁ hl h, _ + 1, _, hn, hΓ =>
      .mutLoan he₀ he₁ (hΓ.lftLe hl) (h.transport (by omega) hΓ)
  | .shrLoan he₀ he₁ h, _ + 1, _, hn, hΓ => .shrLoan he₀ he₁ (h.transport (by omega) hΓ)
  | .resBorrow he₀ he₁ hα hβ hp hf, _ + 1, _, hn, hΓ =>
      .resBorrow he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) (hp.transport (by omega) hΓ)
        (hf.transport (by omega) hΓ)
  | .resLoan he₀ he₁ hα hβ hp hc hf, _ + 1, _, hn, hΓ =>
      .resLoan he₀ he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ) hp (hc.transport (by omega) hΓ)
        (hf.transport (by omega) hΓ)
  | .symbolicLeft he h, _ + 1, _, hn, hΓ => .symbolicLeft he (h.transport (by omega) hΓ)
  | .resBorrowLeft he hd h, _ + 1, _, hn, hΓ =>
      .resBorrowLeft he (hΓ.lftDead hd) (h.transport (by omega) hΓ)
  | .resBorrowRightF he h, _ + 1, _, hn, hΓ => .resBorrowRightF he (h.transport (by omega) hΓ)
  | .resLoanLeft he hpc hcf h, _ + 1, _, hn, hΓ =>
      .resLoanLeft he hpc hcf (h.transport (by omega) hΓ)
  | .resLoanRightF he hd hpc hcf h, _ + 1, _, hn, hΓ =>
      .resLoanRightF he (hΓ.lftDead hd) hpc hcf (h.transport (by omega) hΓ)
  | .box he₀ he₁ h, _ + 1, _, hn, hΓ => .box he₀ he₁ (h.transport (by omega) hΓ)
  | .tuple he₀ he₁ hlen h, _ + 1, _, hn, hΓ =>
      .tuple he₀ he₁ hlen (fun i hi => (h i hi).transport (by omega) hΓ)
  | .bot he₀ he₁ hc, _ + 1, _, _, _ => .bot he₀ he₁ hc
  | .mutLoanDeadLeft he₀ he₁ hd h, _ + 1, _, hn, hΓ =>
      .mutLoanDeadLeft he₀ he₁ (hΓ.lftDead hd) (h.transport (by omega) hΓ)
  | .shrLoanLeft he₀ he₁ h, _ + 1, _, hn, hΓ => .shrLoanLeft he₀ he₁ (h.transport (by omega) hΓ)
  | .mutLoanRight he₀ he₁ h, _ + 1, _, hn, hΓ =>
      .mutLoanRight he₀ he₁ (h.transport (by omega) (hΓ.kill _))
  | .shrLoanRight he₀ he₁ h, _ + 1, _, hn, hΓ =>
      .shrLoanRight he₀ he₁ (h.transport (by omega) hΓ)
  | .adt he₀ he₁ hd hlenα hα hlenτ hcal hsh, _ + 1, _, hn, hΓ =>
      .adt he₀ he₁ hd hlenα (fun i hi => LftComp.mono hΓ (hα i hi)) hlenτ
        (fun j hj hc => (hcal j hj hc).transport (by omega) hΓ)
        (fun j hj hc => (hsh j hj hc).transport (by omega) hΓ)
  | .cons he₀ he₁ hlenτ hc hlenυ h, _ + 1, _, hn, hΓ =>
      .cons he₀ he₁ hlenτ hc hlenυ (fun k hk => (h k hk).transport (by omega) hΓ)
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hi hτf hlenυ h, _ + 1, _, hn, hΓ =>
      .consAdt he₀ he₁ hd hlenα hlenτ hc hi hτf hlenυ
        (fun k hk => (h k hk).transport (by omega) hΓ)
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h, _ + 1, _, hn, hΓ =>
      .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ
        (fun k hk => (h k hk).transport (by omega) hΓ)
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc h, _ + 1, _, hn, hΓ =>
      .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc
        (fun k hk => (h k hk).transport (by omega) hΓ)
  | .fnPtr he₀ he₁ hlen hs h, _ + 1, _, hn, hΓ =>
      .fnPtr he₀ he₁ hlen (fun k hk => (hs k hk).transport (by omega) hΓ AlphaRetarget.empty)
        (h.transport (by omega) hΓ AlphaRetarget.empty)
  | .symbolicElim he₀ he₁, _ + 1, _, _, _ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h, _ + 1, _, hn, hΓ =>
      .symbolicSubtype he₀ he₁ (h.transport (by omega) hΓ)
  | .ifThenElse he₀ he₁ h₀ h₁, _ + 1, _, hn, hΓ =>
      .ifThenElse he₀ he₁ (h₀.transport (by omega) hΓ) (h₁.transport (by omega) hΓ)

private theorem SharedVDTFH.transport {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} :
    SharedVDTFH D Δ n Γ q v w → ∀ {m : Nat} {Γ' : LftCtx}, n ≤ m → Ctx.Le Γ Γ' →
      SharedVDTFH D Δ m Γ' q v w
  | h, 0, _, hn, _ => absurd hn (by have := h.pos; omega)
  | .covariant h, _ + 1, _, hn, hΓ => .covariant (h.transport (by omega) hΓ)
  | .contravariant h, _ + 1, _, hn, hΓ => .contravariant (h.transport (by omega) hΓ)
  | .invariant h h', _ + 1, _, hn, hΓ =>
      .invariant (h.transport (by omega) hΓ) (h'.transport (by omega) hΓ)

end

private theorem SubtypeDTFH.widen {D : DeclCtx} {Δ : TyVarCtx} {n m : Nat} {Γ : LftCtx} {Α : LftSet}
    {v w : Value} (h : SubtypeDTFH D Δ n Γ Α v w) (hn : n ≤ m) : SubtypeDTFH D Δ m Γ Α v w :=
  h.transport hn (Ctx.Le.refl Γ) AlphaRetarget.same

theorem SubtypeDTFH.retarget {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {Α Α' : LftSet} {v w : Value} (h : SubtypeDTFH D Δ n Γ Α v w)
    (hΑ : AlphaRetarget Γ Α Α') : SubtypeDTFH D Δ n Γ Α' v w :=
  h.transport (Nat.le_refl n) (Ctx.Le.refl Γ) hΑ

private theorem SubtypeVDTFH.widen {D : DeclCtx} {Δ : TyVarCtx} {n m : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} (h : SubtypeVDTFH D Δ n Γ q v w) (hn : n ≤ m) :
    SubtypeVDTFH D Δ m Γ q v w :=
  h.transport hn (Ctx.Le.refl Γ)

private theorem SharedDTFH.widen {D : DeclCtx} {Δ : TyVarCtx} {n m : Nat} {Γ : LftCtx}
    {v w : Value} (h : SharedDTFH D Δ n Γ v w) (hn : n ≤ m) : SharedDTFH D Δ m Γ v w :=
  h.transport hn (Ctx.Le.refl Γ)

private theorem SharedVDTFH.widen {D : DeclCtx} {Δ : TyVarCtx} {n m : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} (h : SharedVDTFH D Δ n Γ q v w) (hn : n ≤ m) :
    SharedVDTFH D Δ m Γ q v w :=
  h.transport hn (Ctx.Le.refl Γ)

/-! ### Every derivation has a height certificate -/

/-- `finiteUniformBound`, with the existence premise first (it fixes `P`). -/
private theorem uniformBound {N : Nat} {P : Fin N → Nat → Prop} (h : ∀ i, ∃ n, P i n)
    (hmono : ∀ i n m, n ≤ m → P i n → P i m) : ∃ n, ∀ i, P i n :=
  finiteUniformBound hmono h

/-- A uniform bound for a family of guarded height certificates. -/
private theorem uniformBound_guarded {N : Nat} {c : Nat → Bool} {b : Bool}
    {P : (i : Nat) → i < N → Nat → Prop} (h : ∀ i (hi : i < N), c i = b → ∃ n, P i hi n)
    (hmono : ∀ i hi n m, n ≤ m → P i hi n → P i hi m) :
    ∃ n, ∀ i (hi : i < N), c i = b → P i hi n := by
  obtain ⟨n, hn⟩ := finiteUniformBound (N := N)
    (P := fun (i : Fin N) n => c i.val = b → P i.val i.isLt n)
    (fun i n m hnm hp hc => hmono _ _ n m hnm (hp hc))
    (fun i => if hc : c i.val = b then (h i.val i.isLt hc).elim fun n hn => ⟨n, fun _ => hn⟩
      else ⟨0, fun hc' => absurd hc' hc⟩)
  exact ⟨n, fun i hi hc => hn ⟨i, hi⟩ hc⟩

mutual

theorem SubtypeDTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v w : Value} : SubtypeDTF D Δ Γ Α v w → ∃ n, SubtypeDTFH D Δ n Γ Α v w
  | .refl he => ⟨1, .refl he⟩
  | .literalValue he₀ he₁ => ⟨1, .literalValue he₀ he₁⟩
  | .symbolicElim he₀ he₁ => ⟨1, .symbolicElim he₀ he₁⟩
  | .symbolicSubtype he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .symbolicSubtype he₀ he₁ h⟩
  | .ifThenElse he₀ he₁ h₀ h₁ =>
      have ⟨n₀, h₀⟩ := h₀.hasHeight
      have ⟨n₁, h₁⟩ := h₁.hasHeight
      ⟨max n₀ n₁ + 1, .ifThenElse he₀ he₁ (h₀.widen (Nat.le_max_left ..))
        (h₁.widen (Nat.le_max_right ..))⟩
  | .symbolicLeft he h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .symbolicLeft he h⟩
  | .mutBorrow he₀ he₁ hl hp hc =>
      have ⟨n₀, hp⟩ := hp.hasHeight
      have ⟨n₁, hc⟩ := hc.hasHeight
      ⟨max n₀ n₁ + 1, .mutBorrow he₀ he₁ hl (hp.widen (Nat.le_max_left ..))
        (hc.widen (Nat.le_max_right ..))⟩
  | .shrBorrow he₀ he₁ hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrBorrow he₀ he₁ hl h⟩
  | .mutLoan he₀ he₁ hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoan he₀ he₁ hl h⟩
  | .shrLoan he₀ he₁ hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoan he₀ he₁ hl h⟩
  | .resLoan he₀ he₁ hα hβ hp hc hf =>
      have ⟨np, hp⟩ := hp.hasHeight
      have ⟨nc, hc⟩ := hc.hasHeight
      have ⟨nf, hf⟩ := hf.hasHeight
      ⟨np + nc + nf + 1, .resLoan he₀ he₁ hα hβ (hp.widen (by omega)) (hc.widen (by omega))
        (hf.widen (by omega))⟩
  | .resBorrow he₀ he₁ hα hβ hp hf =>
      have ⟨np, hp⟩ := hp.hasHeight
      have ⟨nf, hf⟩ := hf.hasHeight
      ⟨np + nf + 1, .resBorrow he₀ he₁ hα hβ (hp.widen (by omega)) (hf.widen (by omega))⟩
  | .resLoanLeft he hpc hcf hs hce hguard h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resLoanLeft he hpc hcf hs hce hguard h⟩
  | .resBorrowLeft he hd h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resBorrowLeft he hd h⟩
  | .resLoanRight he hd hpc hcf h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resLoanRight he hd hpc hcf h⟩
  | .resBorrowRight he h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resBorrowRight he h⟩
  | .shrLoanSubsumed he₀ he₁ hm hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoanSubsumed he₀ he₁ hm hl h⟩
  | .box he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .box he₀ he₁ h⟩
  | .tuple he₀ he₁ hlen h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      ⟨n + 1, .tuple he₀ he₁ hlen (fun i hi => hs ⟨i, hi⟩)⟩
  | .bot he₀ he₁ hf hc => ⟨1, .bot he₀ he₁ hf hc⟩
  | .mutLoanDeadLeft he₀ he₁ hd h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoanDeadLeft he₀ he₁ hd h⟩
  | .shrLoanDeadLeft he₀ he₁ hd h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoanDeadLeft he₀ he₁ hd h⟩
  | .mutLoanRight he₀ he₁ h hf =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoanRight he₀ he₁ h hf⟩
  | .mutLoanSame he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoanSame he₀ he₁ h⟩
  | .shrLoanRight he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoanRight he₀ he₁ h⟩
  | .adt he₀ he₁ hd hlenα hα hlenτ h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeVDTFH.widen h hnm)
      ⟨n + 1, .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj => hs ⟨j, hj⟩)⟩
  | .cons he₀ he₁ hlenτ hc hlenυ h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      ⟨n + 1, .cons he₀ he₁ hlenτ hc hlenυ (fun k hk => hs ⟨k, hk⟩)⟩
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hi hτf hlenυ h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      ⟨n + 1, .consAdt he₀ he₁ hd hlenα hlenτ hc hi hτf hlenυ (fun k hk => hs ⟨k, hk⟩)⟩
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      ⟨n + 1, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ (fun k hk => hs ⟨k, hk⟩)⟩
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      ⟨n + 1, .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc (fun k hk => hs ⟨k, hk⟩)⟩
  | .fnPtr he₀ he₁ hlen hs h =>
      have ⟨n₀, hs⟩ := uniformBound (fun i => (hs i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      have ⟨n₁, h⟩ := h.hasHeight
      ⟨max n₀ n₁ + 1, .fnPtr he₀ he₁ hlen
        (fun k hk => (hs ⟨k, hk⟩).widen (Nat.le_max_left ..)) (h.widen (Nat.le_max_right ..))⟩

private theorem SubtypeVDTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {v w : Value} : SubtypeVDTF D Δ Γ q v w → ∃ n, SubtypeVDTFH D Δ n Γ q v w
  | .covariant h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .covariant h⟩
  | .contravariant h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .contravariant h⟩
  | .invariant h h' =>
      have ⟨n, h⟩ := h.hasHeight
      have ⟨n', h'⟩ := h'.hasHeight
      ⟨max n n' + 1, .invariant (h.widen (Nat.le_max_left ..)) (h'.widen (Nat.le_max_right ..))⟩

theorem SharedDTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} : SharedDTF D Δ Γ v w → ∃ n, SharedDTFH D Δ n Γ v w
  | .refl he => ⟨1, .refl he⟩
  | .literalValue he₀ he₁ => ⟨1, .literalValue he₀ he₁⟩
  | .mutBorrow he₀ he₁ hl hp hc =>
      have ⟨n₀, hp⟩ := hp.hasHeight
      have ⟨n₁, hc⟩ := hc.hasHeight
      ⟨max n₀ n₁ + 1, .mutBorrow he₀ he₁ hl (hp.widen (Nat.le_max_left ..))
        (hc.widen (Nat.le_max_right ..))⟩
  | .shrBorrow he₀ he₁ hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrBorrow he₀ he₁ hl h⟩
  | .mutLoan he₀ he₁ hl h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoan he₀ he₁ hl h⟩
  | .shrLoan he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoan he₀ he₁ h⟩
  | .resBorrow he₀ he₁ hα hβ hp hf =>
      have ⟨np, hp⟩ := hp.hasHeight
      have ⟨nf, hf⟩ := hf.hasHeight
      ⟨np + nf + 1, .resBorrow he₀ he₁ hα hβ (hp.widen (by omega)) (hf.widen (by omega))⟩
  | .resLoan he₀ he₁ hα hβ hp hc hf =>
      have ⟨nc, hc⟩ := hc.hasHeight
      have ⟨nf, hf⟩ := hf.hasHeight
      ⟨nc + nf + 1, .resLoan he₀ he₁ hα hβ hp (hc.widen (by omega)) (hf.widen (by omega))⟩
  | .symbolicLeft he h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .symbolicLeft he h⟩
  | .resBorrowLeft he hd h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resBorrowLeft he hd h⟩
  | .resBorrowRightF he h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resBorrowRightF he h⟩
  | .resLoanLeft he hpc hcf h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resLoanLeft he hpc hcf h⟩
  | .resLoanRightF he hd hpc hcf h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .resLoanRightF he hd hpc hcf h⟩
  | .box he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .box he₀ he₁ h⟩
  | .tuple he₀ he₁ hlen h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      ⟨n + 1, .tuple he₀ he₁ hlen (fun i hi => hs ⟨i, hi⟩)⟩
  | .bot he₀ he₁ hc => ⟨1, .bot he₀ he₁ hc⟩
  | .mutLoanDeadLeft he₀ he₁ hd h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoanDeadLeft he₀ he₁ hd h⟩
  | .shrLoanLeft he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoanLeft he₀ he₁ h⟩
  | .mutLoanRight he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .mutLoanRight he₀ he₁ h⟩
  | .shrLoanRight he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .shrLoanRight he₀ he₁ h⟩
  | .adt he₀ he₁ hd hlenα hα hlenτ hcal hsh =>
      have ⟨n₀, hcal⟩ := uniformBound_guarded (fun j hj hc => (hcal j hj hc).hasHeight)
        (fun _ _ _ _ hnm h => SubtypeVDTFH.widen h hnm)
      have ⟨n₁, hsh⟩ := uniformBound_guarded (fun j hj hc => (hsh j hj hc).hasHeight)
        (fun _ _ _ _ hnm h => SharedVDTFH.widen h hnm)
      ⟨max n₀ n₁ + 1, .adt he₀ he₁ hd hlenα hα hlenτ
        (fun j hj hc => (hcal j hj hc).widen (Nat.le_max_left ..))
        (fun j hj hc => (hsh j hj hc).widen (Nat.le_max_right ..))⟩
  | .cons he₀ he₁ hlenτ hc hlenυ h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      ⟨n + 1, .cons he₀ he₁ hlenτ hc hlenυ (fun k hk => hs ⟨k, hk⟩)⟩
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hi hτf hlenυ h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      ⟨n + 1, .consAdt he₀ he₁ hd hlenα hlenτ hc hi hτf hlenυ (fun k hk => hs ⟨k, hk⟩)⟩
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      ⟨n + 1, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ (fun k hk => hs ⟨k, hk⟩)⟩
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc h =>
      have ⟨n, hs⟩ := uniformBound (fun i => (h i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SharedDTFH.widen h hnm)
      ⟨n + 1, .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc (fun k hk => hs ⟨k, hk⟩)⟩
  | .fnPtr he₀ he₁ hlen hs h =>
      have ⟨n₀, hs⟩ := uniformBound (fun i => (hs i.val i.isLt).hasHeight)
        (fun _ _ _ hnm h => SubtypeDTFH.widen h hnm)
      have ⟨n₁, h⟩ := h.hasHeight
      ⟨max n₀ n₁ + 1, .fnPtr he₀ he₁ hlen
        (fun k hk => (hs ⟨k, hk⟩).widen (Nat.le_max_left ..)) (h.widen (Nat.le_max_right ..))⟩
  | .symbolicElim he₀ he₁ => ⟨1, .symbolicElim he₀ he₁⟩
  | .symbolicSubtype he₀ he₁ h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .symbolicSubtype he₀ he₁ h⟩
  | .ifThenElse he₀ he₁ h₀ h₁ =>
      have ⟨n₀, h₀⟩ := h₀.hasHeight
      have ⟨n₁, h₁⟩ := h₁.hasHeight
      ⟨max n₀ n₁ + 1, .ifThenElse he₀ he₁ (h₀.widen (Nat.le_max_left ..))
        (h₁.widen (Nat.le_max_right ..))⟩

private theorem SharedVDTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {v w : Value} : SharedVDTF D Δ Γ q v w → ∃ n, SharedVDTFH D Δ n Γ q v w
  | .covariant h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .covariant h⟩
  | .contravariant h =>
      have ⟨n, h⟩ := h.hasHeight
      ⟨n + 1, .contravariant h⟩
  | .invariant h h' =>
      have ⟨n, h⟩ := h.hasHeight
      have ⟨n', h'⟩ := h'.hasHeight
      ⟨max n n' + 1, .invariant (h.widen (Nat.le_max_left ..)) (h'.widen (Nat.le_max_right ..))⟩

end

/-! ### Consequences for the height-free judgements -/

private theorem SubtypeDTF.transport {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α Α' : LftSet}
    {v w : Value} (h : SubtypeDTF D Δ Γ Α v w) (hΓ : Ctx.Le Γ Γ')
    (hΑ : AlphaRetarget Γ' Α Α') : SubtypeDTF D Δ Γ' Α' v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transport (Nat.le_refl _) hΓ hΑ).erase

theorem SubtypeDTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {v w : Value} (h : SubtypeDTF D Δ Γ Α v w) (hΓ : Ctx.Le Γ Γ') :
    SubtypeDTF D Δ Γ' Α v w :=
  h.transport hΓ AlphaRetarget.same

theorem SubtypeDTF.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {v w : Value} (h : SubtypeDTF D Δ Γ Α v w) (hΑ : AlphaRetarget Γ Α Α') :
    SubtypeDTF D Δ Γ Α' v w :=
  h.transport (Ctx.Le.refl Γ) hΑ

theorem SubtypeVDTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {q : Variance}
    {v w : Value} (h : SubtypeVDTF D Δ Γ q v w) (hΓ : Ctx.Le Γ Γ') :
    SubtypeVDTF D Δ Γ' q v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transport (Nat.le_refl _) hΓ).erase

theorem SharedDTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v w : Value}
    (h : SharedDTF D Δ Γ v w) (hΓ : Ctx.Le Γ Γ') : SharedDTF D Δ Γ' v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transport (Nat.le_refl _) hΓ).erase

theorem SharedVDTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {q : Variance}
    {v w : Value} (h : SharedVDTF D Δ Γ q v w) (hΓ : Ctx.Le Γ Γ') :
    SharedVDTF D Δ Γ' q v w :=
  have ⟨_, h⟩ := h.hasHeight
  (h.transport (Nat.le_refl _) hΓ).erase

end BorrowCheck.BC

end
