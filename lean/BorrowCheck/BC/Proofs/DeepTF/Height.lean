/-
  BorrowCheck.BC.Proofs.DeepTF.Height — finite height certificates for the deep
  trans-free forms `SubtypeDTF` / `SharedDTF` (`DeepTF/Defs.lean`).

  This is the deep counterpart of `SubtypeTFHeight` (`TransFree.lean`): every
  premise, including those of `Subtype-FnPtr`, `Subtype-SharedBorrow` and the
  callable-marked arguments of `SharedSubtype-Adt`, sits one level below its
  conclusion. Cut elimination (`DeepTF/Cut.lean`) is by induction on these
  heights.

  Proved here: `erase` (a certificate is a derivation), `collapse` (heights may
  grow, the lifetimes may be collapsed along a morphism `LftMorph`, the shared-loan
  index may be retargeted) and its instance `transport` (the context may weaken).
  The renaming of certificates is `DeepTF/Rename.lean`, the transport along a
  weakening except on fresh lifetimes `DeepTF/TransportExcept.lean`, and
  `hasHeight` (every derivation has a certificate) `DeepTF/HeightExists.lean`.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Defs
public import BorrowCheck.BC.Proofs.DeepTF.Collapse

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
      Value.WellFormed D Δ τ'_p →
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
      Value.WellFormed D Δ τ'_p →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | resBorrow : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeDTFH D Δ n Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      SubtypeDTFH D Δ n Γ ∅ τ'_f τ_f →
      Value.WellFormed D Δ τ'_f →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | resLoanLeft : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f e : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ_c e → Compat D τ_c e →
      Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) →
      SubtypeDTFH D Δ n Γ Α (.mutLoan β τ_f) v₁ →
      Value.WellFormed D Δ τ_p →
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
      Value.WellFormed D Δ τ_p →
      Value.WellFormed D Δ τ_c →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | resBorrowRight : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeDTFH D Δ n Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      Value.WellFormed D Δ τ_f →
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
      Value.WellFormed D Δ τ_b →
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
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVDTFH D Δ n Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j] ∧ Value.Callable D Δ τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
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
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | consAdt : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl} {i : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T i τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      i < T_d.constructors.length →
      T_d.fieldTypes i αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeDTFH D Δ n Γ Α υs[k] τf[k]) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | adtStruct : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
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
      (∀ k (hk : k < τf.length), SubtypeDTFH D Δ n Γ Α τf[k] υs[k]) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | adtStructAdt : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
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
        SubtypeDTFH D Δ n Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      SubtypeDTFH D Δ (n + 1) Γ Α v₀ v₁
  | fnPtr : ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {m m' : Nat}
      {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value},
      v₀ = .fnPtr m C τs τ → v₁ = .fnPtr m' C' τs' τ' →
      Value.Callable D Δ v₀ → Value.Callable D Δ v₁ →
      (hlen : τs.length = τs'.length) →
      ∀ (L : Finset Lifetime) (ιf : Lifetime → List Lifetime → Lifetime → List Lifetime),
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh m' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        (ιf γ βs δ).length = m ∧
        (∀ ι ∈ ιf γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ι) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ).SatisfiesList
          (LftVarConstraint.openFree ((ιf γ βs δ).map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C))) →
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh m' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        ∀ k (hk : k < τs.length),
        SubtypeDTFH D Δ n (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ∅
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))) →
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh m' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        SubtypeDTFH D Δ n (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ∅
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))) →
      Value.WellFormed D Δ v₁ →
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
      Value.WellFormed D Δ τ'_p →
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
      Value.WellFormed D Δ τ'_f →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | resLoan : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      Compat D τ_p τ'_p →
      SharedDTFH D Δ n Γ τ_c τ'_c → SharedDTFH D Δ n Γ τ_f τ'_f →
      Value.WellFormed D Δ τ'_p →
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
      SharedDTFH D Δ n Γ (.mutLoan β τ_f) v₁ →
      (LftDead Γ α ∨ ∃ τ'_p, Compat D τ_p τ'_p ∧ Value.WellFormed D Δ τ'_p) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | resLoanRightF : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₁ = .resLoan α τ_p τ_c β τ_f → LftDead Γ α →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      SharedDTFH D Δ n Γ v₀ (.mutLoan β τ_f) →
      Value.WellFormed D Δ τ_p →
      Value.WellFormed D Δ τ_c →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | box : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ → v₁ = .box τ' → SharedDTFH D Δ n Γ τ τ' → SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | tuple : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs → v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), SharedDTFH D Δ n Γ τs[i] τs'[i]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | bot : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ τ τ_p : Value},
      v₀ = τ → v₁ = .bot τ_p → Compat D τ τ_p →
      Value.WellFormed D Δ τ_p →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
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
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SharedVDTFH D Δ n Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j] ∧ Value.Callable D Δ τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | cons : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {i : Nat}
      {τs τs' υs υs' : List Value},
      v₀ = .cons T i τs υs → v₁ = .cons T i τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SharedDTFH D Δ n Γ υs[k] υs'[k]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | consAdt : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {i : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T i τs υs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      i < T_d.constructors.length →
      T_d.fieldTypes i αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SharedDTFH D Δ n Γ υs[k] τf[k]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | adtStruct : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SharedDTFH D Δ n Γ τf[k] υs[k]) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | adtStructAdt : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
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
        SharedDTFH D Δ n Γ (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      SharedDTFH D Δ (n + 1) Γ v₀ v₁
  | fnPtr : ∀ {n : Nat} {Γ : LftCtx} {v₀ v₁ : Value} {m m' : Nat}
      {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value},
      v₀ = .fnPtr m C τs τ → v₁ = .fnPtr m' C' τs' τ' →
      Value.Callable D Δ v₀ → Value.Callable D Δ v₁ →
      (hlen : τs.length = τs'.length) →
      ∀ (L : Finset Lifetime) (ιf : Lifetime → List Lifetime → Lifetime → List Lifetime),
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh m' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C')) ∧
        (ιf γ βs δ).length = m ∧
        (∀ ι ∈ ιf γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ) ι) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C)) ∧
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ).SatisfiesList
          (LftVarConstraint.openFree ((ιf γ βs δ).map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C))) →
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh m' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        ∀ k (hk : k < τs.length),
        SharedDTFH D Δ n (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τs'[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs[k].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))) →
      (∀ γ, γ ∉ L ∪ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes → ∀ βs,
        Fresh m' βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes) →
        ∀ δ, δ ∉ L ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          v₀.allLifetimes ∪ v₁.allLifetimes →
        SharedDTFH D Δ n (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C'))).freshBelow δ)
          ((τ.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf γ βs δ).map some))
          ((τ'.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))) →
      Value.WellFormed D Δ v₁ →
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
  | .mutBorrow he₀ he₁ hl hp hc hw => .mutBorrow he₀ he₁ hl hp.erase hc.erase hw
  | .shrBorrow he₀ he₁ hl h => .shrBorrow he₀ he₁ hl h.erase
  | .mutLoan he₀ he₁ hl h => .mutLoan he₀ he₁ hl h.erase
  | .shrLoan he₀ he₁ hl h => .shrLoan he₀ he₁ hl h.erase
  | .resLoan he₀ he₁ hα hβ hp hc hf hw => .resLoan he₀ he₁ hα hβ hp.erase hc.erase hf.erase hw
  | .resBorrow he₀ he₁ hα hβ hp hf hw => .resBorrow he₀ he₁ hα hβ hp.erase hf.erase hw
  | .resLoanLeft he hpc hcf hs hce hguard h hw =>
      .resLoanLeft he hpc hcf hs hce hguard h.erase hw
  | .resBorrowLeft he hd h => .resBorrowLeft he hd h.erase
  | .resLoanRight he hd hpc hcf h hwp hwc => .resLoanRight he hd hpc hcf h.erase hwp hwc
  | .resBorrowRight he h hw => .resBorrowRight he h.erase hw
  | .shrLoanSubsumed he₀ he₁ hm hl h => .shrLoanSubsumed he₀ he₁ hm hl h.erase
  | .box he₀ he₁ h => .box he₀ he₁ h.erase
  | .tuple he₀ he₁ hlen h => .tuple he₀ he₁ hlen (fun i hi => (h i hi).erase)
  | .bot he₀ he₁ hf hc hw => .bot he₀ he₁ hf hc hw
  | .mutLoanDeadLeft he₀ he₁ hd h => .mutLoanDeadLeft he₀ he₁ hd h.erase
  | .shrLoanDeadLeft he₀ he₁ hd h => .shrLoanDeadLeft he₀ he₁ hd h.erase
  | .mutLoanRight he₀ he₁ h hf => .mutLoanRight he₀ he₁ h.erase hf
  | .mutLoanSame he₀ he₁ h => .mutLoanSame he₀ he₁ h.erase
  | .shrLoanRight he₀ he₁ h => .shrLoanRight he₀ he₁ h.erase
  | .adt he₀ he₁ hd hlenα hα hlenτ h hcall hw' hw =>
      .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj => (h j hj).erase) hcall hw' hw
  | .cons he₀ he₁ hlenτ hc hlenυ h hw' =>
      .cons he₀ he₁ hlenτ hc hlenυ (fun k hk => (h k hk).erase) hw'
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ h =>
      .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ (fun k hk => (h k hk).erase)
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h hcs hw hw' =>
      .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ (fun k hk => (h k hk).erase)
        hcs hw hw'
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcs₀ hw₀ =>
      .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf (fun k hk => (h k hk).erase)
        hcs₀ hw₀
  | .fnPtr he₀ he₁ hcs hcs' hlen L ιf hc hs h hw =>
      .fnPtr he₀ he₁ hcs hcs' hlen L ιf hc
        (fun γ hγ βs hfr δ hδ k hk => (hs γ hγ βs hfr δ hδ k hk).erase)
        (fun γ hγ βs hfr δ hδ => (h γ hγ βs hfr δ hδ).erase) hw

theorem SubtypeVDTFH.erase {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} : SubtypeVDTFH D Δ n Γ q v w → SubtypeVDTF D Δ Γ q v w
  | .covariant h => .covariant h.erase
  | .contravariant h => .contravariant h.erase
  | .invariant h h' => .invariant h.erase h'.erase

theorem SharedDTFH.erase {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {v w : Value} : SharedDTFH D Δ n Γ v w → SharedDTF D Δ Γ v w
  | .refl he => .refl he
  | .literalValue he₀ he₁ => .literalValue he₀ he₁
  | .mutBorrow he₀ he₁ hl hp hc hw => .mutBorrow he₀ he₁ hl hp.erase hc.erase hw
  | .shrBorrow he₀ he₁ hl h => .shrBorrow he₀ he₁ hl h.erase
  | .mutLoan he₀ he₁ hl h => .mutLoan he₀ he₁ hl h.erase
  | .shrLoan he₀ he₁ h => .shrLoan he₀ he₁ h.erase
  | .resBorrow he₀ he₁ hα hβ hp hf hw => .resBorrow he₀ he₁ hα hβ hp.erase hf.erase hw
  | .resLoan he₀ he₁ hα hβ hp hc hf hw => .resLoan he₀ he₁ hα hβ hp hc.erase hf.erase hw
  | .symbolicLeft he h => .symbolicLeft he h.erase
  | .resBorrowLeft he hd h => .resBorrowLeft he hd h.erase
  | .resBorrowRightF he h => .resBorrowRightF he h.erase
  | .resLoanLeft he hpc hcf h hw => .resLoanLeft he hpc hcf h.erase hw
  | .resLoanRightF he hd hpc hcf h hwp hwc => .resLoanRightF he hd hpc hcf h.erase hwp hwc
  | .box he₀ he₁ h => .box he₀ he₁ h.erase
  | .tuple he₀ he₁ hlen h => .tuple he₀ he₁ hlen (fun i hi => (h i hi).erase)
  | .bot he₀ he₁ hc hw => .bot he₀ he₁ hc hw
  | .mutLoanDeadLeft he₀ he₁ hd h => .mutLoanDeadLeft he₀ he₁ hd h.erase
  | .shrLoanLeft he₀ he₁ h => .shrLoanLeft he₀ he₁ h.erase
  | .mutLoanRight he₀ he₁ h => .mutLoanRight he₀ he₁ h.erase
  | .shrLoanRight he₀ he₁ h => .shrLoanRight he₀ he₁ h.erase
  | .adt he₀ he₁ hd hlenα hα hlenτ hsh hcall hw' hw =>
      .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj => (hsh j hj).erase) hcall hw' hw
  | .cons he₀ he₁ hlenτ hc hlenυ h hw' =>
      .cons he₀ he₁ hlenτ hc hlenυ (fun k hk => (h k hk).erase) hw'
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ h =>
      .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ (fun k hk => (h k hk).erase)
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h hcs hw hw' =>
      .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ (fun k hk => (h k hk).erase)
        hcs hw hw'
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcs₀ hw₀ =>
      .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf (fun k hk => (h k hk).erase)
        hcs₀ hw₀
  | .fnPtr he₀ he₁ hcs hcs' hlen L ιf hc hs h hw =>
      .fnPtr he₀ he₁ hcs hcs' hlen L ιf hc
        (fun γ hγ βs hfr δ hδ k hk => (hs γ hγ βs hfr δ hδ k hk).erase)
        (fun γ hγ βs hfr δ hδ => (h γ hγ βs hfr δ hδ).erase) hw
  | .symbolicElim he₀ he₁ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h => .symbolicSubtype he₀ he₁ h.erase
  | .ifThenElse he₀ he₁ h₀ h₁ => .ifThenElse he₀ he₁ h₀.erase h₁.erase

theorem SharedVDTFH.erase {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} : SharedVDTFH D Δ n Γ q v w → SharedVDTF D Δ Γ q v w
  | .covariant h => .covariant h.erase
  | .contravariant h => .contravariant h.erase
  | .invariant h h' => .invariant h.erase h'.erase

end

theorem SubtypeDTFH.pos {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx} {Α : LftSet}
    {v w : Value} (h : SubtypeDTFH D Δ n Γ Α v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

theorem SubtypeVDTFH.pos {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} (h : SubtypeVDTFH D Δ n Γ q v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

theorem SharedDTFH.pos {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {v w : Value} (h : SharedDTFH D Δ n Γ v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

theorem SharedVDTFH.pos {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} (h : SharedVDTFH D Δ n Γ q v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

/-! ### Transport — larger heights, weaker contexts, retargeted indices -/

/-- Lifetimes fresh for `L ∪ Γ.lifetimes ∪ Γ'.lifetimes ∪ …` are fresh for `L ∪ Γ.lifetimes ∪ …`. -/
theorem Fresh.mono_union_ctx {n : Nat} {βs : List Lifetime} {L A B G G' : Finset Lifetime}
    (h : Fresh n βs (L ∪ G ∪ G' ∪ A ∪ B)) : Fresh n βs (L ∪ G ∪ A ∪ B) :=
  h.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)

/-- Opening a binder at lifetimes fresh for `Γ` preserves a weakening. -/
theorem fnPtr_transport_ctx {Γ Γ' : LftCtx} (hΓ : Ctx.Le Γ Γ') {n : Nat} {βs : List Lifetime}
    {L A B : Finset Lifetime} (hfr : Fresh n βs (L ∪ Γ.lifetimes ∪ Γ'.lifetimes ∪ A ∪ B))
    (C : List LftOptConstraint) : Ctx.Le (Γ.extend βs C) (Γ'.extend βs C) :=
  hΓ.extend (fun β hβ hl => hfr.not_mem hβ (by
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr (LftCtx.live_sub_lifetimes Γ β hl)))))) C

/-- The side conditions of a function-pointer premise survive a weakening. -/
theorem fnPtr_transport_cond {Γ Γ' : LftCtx} (hΓ : Ctx.Le Γ Γ') {n : Nat} {βs : List Lifetime}
    {L A B : Finset Lifetime} {C C' : List LftVarConstraint}
    (hfr : Fresh n βs (L ∪ Γ.lifetimes ∪ Γ'.lifetimes ∪ A ∪ B))
    (hc : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
      (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
        (LftVarConstraint.openFree (βs.map some) C)) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
      (Γ'.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
        (LftVarConstraint.openFree (βs.map some) C) :=
  ⟨hc.1, hc.2.1, fun c hcm => (fnPtr_transport_ctx hΓ hfr _).lftLe (hc.2.2 c hcm)⟩

/-! ### Collapse — heights may grow, lifetimes are collapsed along a morphism -/

/-- The image of the empty index retargets to anything. -/
theorem AlphaRetarget.image_empty' {Ξ : LftCtx} {c : Option Lifetime → Option Lifetime}
    {Α : LftSet} : AlphaRetarget Ξ ((∅ : LftSet).image c) Α := by
  rw [Finset.image_empty]
  exact AlphaRetarget.empty

/-- The image of an index extended by a shared loan retargets to the extended target. -/
theorem AlphaRetarget.image_insert' {Ξ : LftCtx} {c : Option Lifetime → Option Lifetime}
    {Α Α' : LftSet} (hΑ : AlphaRetarget Ξ (Α.image c) Α') (β : Option Lifetime) :
    AlphaRetarget Ξ ((insert β Α).image c) (insert (c β) Α') := by
  rw [Finset.image_insert]
  exact hΑ.insert_le (.refl rfl)

/-- The lifetimes of `Γ.freshBelow γ` are those of `Γ` and `γ`. -/
theorem LftCtx.mem_lifetimes_freshBelow_cases {Γ : LftCtx} {γ x : Lifetime}
    (hx : x ∈ (Γ.freshBelow γ).lifetimes) : x = γ ∨ x ∈ Γ.lifetimes := by
  have hl := LftCtx.lifetimes_sub_live _ x hx
  simp only [LftCtx.freshBelow, Finset.mem_insert] at hl
  rcases hl with hl | hl
  · exact Or.inl hl
  · exact Or.inr (LftCtx.live_sub_lifetimes Γ x hl)

/-- The freshness side conditions of the function-pointer case of the collapse: an
    opening `(γ, β⃗)` of the collapsed pointers, fresh for the enlarged cofinite set, is an
    opening of the source pointers and avoids the support of the morphism. -/
theorem fnPtr_collapse_setup {Γ Ξ' : LftCtx} {L S X₀ X₁ Y₀ Y₁ : Finset Lifetime} {k : Nat}
    {γ : Lifetime} {βs : List Lifetime}
    (hγ : γ ∉ (L ∪ S ∪ Γ.lifetimes ∪ X₀ ∪ X₁) ∪ Ξ'.lifetimes ∪ Y₀ ∪ Y₁)
    (hfr : Fresh k βs ((L ∪ S ∪ Γ.lifetimes ∪ X₀ ∪ X₁) ∪ (Ξ'.freshBelow γ).lifetimes ∪ Y₀ ∪ Y₁)) :
    γ ∉ L ∪ Γ.lifetimes ∪ X₀ ∪ X₁ ∧ Fresh k βs (L ∪ (Γ.freshBelow γ).lifetimes ∪ X₀ ∪ X₁) ∧
      γ ∉ S ∧ γ ∉ Γ.live ∧ γ ∉ Ξ'.live ∧ (∀ β ∈ βs, β ∉ S) ∧ (∀ β ∈ βs, β ∉ Γ.live) ∧
      γ ∉ βs := by
  simp only [Finset.mem_union, not_or] at hγ
  obtain ⟨⟨⟨⟨⟨⟨⟨hγL, hγS⟩, hγΓ⟩, hγX₀⟩, hγX₁⟩, hγΞ⟩, -⟩, -⟩ := hγ
  have hβ : ∀ β ∈ βs, β ∉ L ∧ β ∉ S ∧ β ∉ Γ.lifetimes ∧ β ∉ X₀ ∧ β ∉ X₁ ∧ β ≠ γ := by
    intro β hβ
    have h := hfr.not_mem hβ
    simp only [Finset.mem_union, not_or] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hL, hS⟩, hΓ⟩, hX₀⟩, hX₁⟩, hfb⟩, -⟩, -⟩ := h
    exact ⟨hL, hS, hΓ, hX₀, hX₁, fun he => hfb (by rw [he]; exact LftCtx.mem_lifetimes_freshBelow Ξ' γ)⟩
  refine ⟨?_, ?_, hγS, fun hl => hγΓ (LftCtx.live_sub_lifetimes Γ γ hl),
    fun hl => hγΞ (LftCtx.live_sub_lifetimes Ξ' γ hl), fun β hb => (hβ β hb).2.1,
    fun β hb hl => (hβ β hb).2.2.1 (LftCtx.live_sub_lifetimes Γ β hl),
    fun hm => (hβ γ hm).2.2.2.2.2 rfl⟩
  · simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨hγL, hγΓ⟩, hγX₀⟩, hγX₁⟩
  · refine hfr.mono fun x hx => ?_
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with ((hx | hx) | hx) | hx
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))))
    · rcases LftCtx.mem_lifetimes_freshBelow_cases hx with rfl | hx
      · exact Or.inl (Or.inl (Or.inr (LftCtx.mem_lifetimes_freshBelow Ξ' x)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))

/-- The freshness side conditions of `δ` in the function-pointer case of the collapse: a
    `δ` fresh for the enlarged cofinite set and the collapsed premise context is fresh for
    the source premise context and avoids the support of the morphism. -/
theorem fnPtr_collapse_setupδ {Γ Ξ' : LftCtx} {L S X₀ X₁ Y₀ Y₁ : Finset Lifetime}
    {γ δ : Lifetime} {βs : List Lifetime} {E₀ : List LftOptConstraint}
    {C'₁ : List LftVarConstraint}
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
      (LftVarConstraint.mapFree (Ξ'.substDead γ) C'₁)))
    (hδ : δ ∉ (L ∪ S ∪ Γ.lifetimes ∪ X₀ ∪ X₁) ∪ ((Ξ'.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Ξ'.substDead γ) C'₁))).lifetimes ∪ Y₀ ∪ Y₁) :
    δ ∉ L ∪ ((Γ.freshBelow γ).extend βs E₀).lifetimes ∪ X₀ ∪ X₁ ∧ δ ∉ S ∧ δ ∉ Γ.live ∧
      δ ∉ Ξ'.live ∧ δ ≠ γ ∧ δ ∉ βs := by
  simp only [Finset.mem_union, not_or] at hδ
  obtain ⟨⟨⟨⟨⟨⟨⟨hL, hS⟩, hΓ⟩, hX₀⟩, hX₁⟩, hΞ⟩, -⟩, -⟩ := hδ
  have hΞl : δ ∉ (Ξ'.freshBelow γ).live ∧ δ ∉ βs := by
    refine ⟨fun hm => hΞ ?_, fun hm => hΞ ?_⟩
    · exact LftCtx.live_sub_lifetimes _ _ (LftCtx.mem_extend_replaced_live hcl (Or.inl hm))
    · exact LftCtx.live_sub_lifetimes _ _ (LftCtx.mem_extend_replaced_live hcl (Or.inr hm))
  have hδγ : δ ≠ γ := fun he => hΞl.1 (by rw [he]; exact Finset.mem_insert_self _ _)
  have hδΓl : δ ∉ Γ.live := fun hm => hΓ (LftCtx.live_sub_lifetimes Γ δ hm)
  refine ⟨?_, hS, hδΓl, fun hm => hΞl.1 (Finset.mem_insert_of_mem hm), hδγ, hΞl.2⟩
  simp only [Finset.mem_union, not_or]
  refine ⟨⟨⟨hL, fun hm => ?_⟩, hX₀⟩, hX₁⟩
  rcases LftCtx.mem_extend_live (LftCtx.mem_live_of_mem_lifetimes hm) with hm | hm
  · rcases Finset.mem_insert.mp hm with hm | hm
    · exact hδγ hm
    · exact hδΓl hm
  · exact hΞl.2 hm

/-- A function pointer after a lifetime substitution, constraints as a `mapFree`. -/
theorem Value.substLifetimes_fnPtr_mapFree (σ : Lifetime → Lifetime) (k : Nat)
    (C : List LftVarConstraint) (τs : List Value) (τ : Value) :
    (Value.fnPtr k C τs τ).substLifetimes σ = .fnPtr k
      (LftVarConstraint.mapFree (Option.map σ) C) (τs.map (Value.substLifetimes σ))
      (τ.substLifetimes σ) := by
  rw [Value.substLifetimes_fnPtr, LftVarConstraint.substLifetimes_eq_mapFree]

mutual

/-- **Height-preserving collapse (R2) of a deep certificate.** A certificate at `Γ`
    maps along a collapse morphism `LftMorph (Option.map σ) Γ Ξ'` to a certificate at
    `Ξ'`, at any larger height, for any retargeted index. With `σ = id` this is
    `transport`. Template: `SubtypeDTFH.rename`; the function-pointer case uses the
    source premise at the target's opening (`LftMorph.fnPtr_stepD`). -/
theorem SubtypeDTFH.collapse {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ : Lifetime → Lifetime} {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value},
    SubtypeDTFH D Δ n Γ Α v w → ∀ {m : Nat} {Ξ' : LftCtx} {Α' : LftSet}, n ≤ m →
      LftMorph (Option.map σ) Γ Ξ' → AlphaRetarget Ξ' (Α.image (Option.map σ)) Α' →
      SubtypeDTFH D Δ m Ξ' Α' (v.substLifetimes σ) (w.substLifetimes σ)
  | σ, _, _, _, _, _, h, 0, _, _, hnm, _, _ => absurd hnm (by have := h.pos; omega)
  | σ, _, _, _, _, _, .refl he, _ + 1, _, _, _, _, _ => by subst he; exact .refl rfl
  | σ, _, _, _, _, _, .literalValue (lit := l) he₀ he₁, m + 1, Ξ', Α', _, _, _ => by
      subst he₀ he₁
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (SubtypeDTFH.literalValue (D := D) (Δ := Δ) (n := m) (Γ := Ξ') (Α := Α') (lit := l)
          rfl rfl)
  | σ, _, _, _, _, _, .symbolicElim he₀ he₁, _ + 1, _, _, _, _, _ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .symbolicElim rfl rfl
  | σ, _, _, _, _, _, .symbolicSubtype he₀ he₁ h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      have ih := h.collapse (m := m) (by omega) hσ hΑ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  | σ, _, _, _, _, _, .ifThenElse he₀ he₁ h₀ h₁, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      have ih₀ := h₀.collapse (m := m) (by omega) hσ hΑ
      have ih₁ := h₁.collapse (m := m) (by omega) hσ hΑ
      simp only [Value.substLifetimes] at ih₀ ih₁ ⊢
      exact .ifThenElse rfl rfl ih₀ ih₁
  | σ, _, _, _, _, _, .symbolicLeft he h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he
      have ih := h.collapse (m := m) (by omega) hσ hΑ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicLeft rfl ih
  | σ, _, _, _, _, _, .mutBorrow (α := α) he₀ he₁ hl hp hc hw, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl (hσ.lftLe hl)
        (hp.collapse (m := m) (by omega) hσ AlphaRetarget.image_empty')
        (hc.collapse (m := m) (by omega) hσ (hσ.alphaRetarget_filterLe hΑ α)) (Value.WellFormed.substLifetimes σ hw)
  | σ, _, _, _, _, _, .shrBorrow he₀ he₁ hl h, m + 1, _, _, hnm, hσ, _ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl (hσ.lftLe hl) (h.collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, _, .mutLoan he₀ he₁ hl h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl (hσ.lftLe hl) (h.collapse (m := m) (by omega) hσ hΑ)
  | σ, _, _, _, _, _, .shrLoan (β := β) he₀ he₁ hl h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl rfl (hσ.lftLe hl)
        (h.collapse (m := m) (by omega) hσ (hΑ.image_insert' β))
  | σ, _, _, _, _, _, .resLoan (α := α) he₀ he₁ hα hβ hp hc hf hw, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (hσ.lftLe hα) (hσ.lftLe hβ)
        (hp.collapse (m := m) (by omega) hσ AlphaRetarget.image_empty')
        (hc.collapse (m := m) (by omega) hσ (hσ.alphaRetarget_filterLe hΑ α))
        (hf.collapse (m := m) (by omega) hσ hΑ) (Value.WellFormed.substLifetimes σ hw)
  | σ, _, _, _, _, _, .resBorrow (β := β) he₀ he₁ hα hβ hp hf hw, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (hσ.lftLe hα) (hσ.lftLe hβ)
        (hp.collapse (m := m) (by omega) hσ (hσ.alphaRetarget_filterLe hΑ β))
        (hf.collapse (m := m) (by omega) hσ AlphaRetarget.image_empty') (Value.WellFormed.substLifetimes σ hw)
  | σ, _, _, _, _, _, .resLoanLeft (α := α) he hpc hcf hs hce hguard h hw, m + 1, _, _, hnm, hσ,
      hΑ => by
      subst he
      have ih := h.collapse (m := m) (by omega) hσ hΑ
      have hs' := (hs.collapse hσ).retarget_alpha (hσ.alphaRetarget_filterLe hΑ α)
      have hg := hguard.collapse hσ
      simp only [Finset.image_empty, Value.substLifetimes] at hg
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resLoanLeft rfl (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf) hs'
        (Compat.substLifetimes σ hce) hg ih (Value.WellFormed.substLifetimes σ hw)
  | σ, _, _, _, _, _, .resBorrowLeft he hd h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he
      have ih := h.collapse (m := m) (by omega) hσ hΑ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowLeft rfl (hσ.lftDead hd) ih
  | σ, _, _, _, _, _, .resLoanRight he hd hpc hcf h hwp hwc, m + 1, _, _, hnm, hσ, hΑ => by
      subst he
      have ih := h.collapse (m := m) (by omega) hσ hΑ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resLoanRight rfl (hσ.lftDead hd) (Compat.substLifetimes σ hpc)
        (Compat.substLifetimes σ hcf) ih (Value.WellFormed.substLifetimes σ hwp)
        (Value.WellFormed.substLifetimes σ hwc)
  | σ, _, _, _, _, _, .resBorrowRight he h hw, m + 1, _, _, hnm, hσ, hΑ => by
      subst he
      have ih := h.collapse (m := m) (by omega) hσ hΑ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowRight rfl ih (Value.WellFormed.substLifetimes σ hw)
  | σ, _, _, _, _, _, .shrLoanSubsumed he₀ he₁ hmem hl h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      rcases hΑ _ (Finset.mem_image_of_mem _ hmem) with hd | ⟨β', hm', hle'⟩
      · exact .shrLoanDeadLeft rfl rfl (LftDead.leDead hd (hσ.lftLe hl))
          (h.collapse (m := m) (by omega) hσ hΑ)
      · exact .shrLoanSubsumed rfl rfl hm' (LftLe.trans (hσ.lftLe hl) hle')
          (h.collapse (m := m) (by omega) hσ hΑ)
  | σ, _, _, _, _, _, .box he₀ he₁ h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .box rfl rfl (h.collapse (m := m) (by omega) hσ hΑ)
  | σ, _, _, _, _, _, .tuple he₀ he₁ hlen h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
        simpa only [List.getElem_map] using
          (h i (by simpa using hi)).collapse (m := m) (by omega) hσ hΑ)
  | σ, _, _, _, _, _, .bot he₀ he₁ hf hc hw, _ + 1, _, _, _, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .bot rfl rfl ((hf.collapse hσ).change_alpha hΑ.forgettable)
        (Compat.substLifetimes σ hc) (Value.WellFormed.substLifetimes σ hw)
  | σ, _, _, _, _, _, .mutLoanDeadLeft he₀ he₁ hd h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeft rfl rfl (hσ.lftDead hd) (h.collapse (m := m) (by omega) hσ hΑ)
  | σ, _, _, _, _, _, .shrLoanDeadLeft he₀ he₁ hd h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanDeadLeft rfl rfl (hσ.lftDead hd) (h.collapse (m := m) (by omega) hσ hΑ)
  | σ, _, _, _, _, _, .mutLoanRight (α := α) he₀ he₁ h hf, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRight rfl rfl (h.collapse (m := m) (by omega) (hσ.kill α) (hΑ.kill _))
        (hf.collapse hσ).change_alpha_inside
  | σ, _, _, _, _, _, .mutLoanSame he₀ he₁ h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanSame rfl rfl (h.collapse (m := m) (by omega) hσ hΑ)
  | σ, _, _, _, _, _, .shrLoanRight (α := α) he₀ he₁ h, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRight rfl rfl (h.collapse (m := m) (by omega) hσ (hΑ.image_insert' α))
  | σ, _, _, _, _, _, .adt he₀ he₁ hd hlenα hα hlenτ h hcall hw' hw, m + 1, _, _, hnm, hσ, _ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adt rfl rfl hd (by simpa using hlenα)
        (fun i hi => by
          simpa only [List.getElem_map] using hσ.lftComp (hα i (by simpa using hi)))
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            (h j (by simpa using hj)).collapse (m := m) (by omega) hσ)
        (fun j hj hcj => by
          have hc := hcall j (by simpa using hj) hcj
          simp only [List.getElem_map]
          exact ⟨hc.1.substLifetimesMap σ, hc.2.substLifetimesMap σ⟩)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw' j (by simpa using hj))) (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw j (by simpa using hj)))
  | σ, _, _, _, _, _, .cons he₀ he₁ hlenτ hc hlenυ h hw', m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .cons rfl rfl (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j (by simpa using hj)))
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using
            (h k (by simpa using hk)).collapse (m := m) (by omega) hσ hΑ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw' j (by simpa using hj)))
  | σ, _, _, _, _, _, .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ h, m + 1, _, _,
      hnm, hσ, hΑ => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j (by simpa using hj)))
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs j (by simpa using hj) hcj).substLifetimesMap σ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hwf j (by simpa using hj)))
        hn (TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using
            (h k (by simpa using hk)).collapse (m := m) (by omega) hσ hΑ)
  | σ, _, _, _, _, _, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h hcs hw hw', m + 1, _, _,
      hnm, hσ, hΑ => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j (by simpa using hj)))
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using
            (h k (by simpa using hk)).collapse (m := m) (by omega) hσ hΑ)
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs j (by simpa using hj) hcj).substLifetimesMap σ) (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw j (by simpa using hj))) (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw' j (by simpa using hj)))
  | σ, _, _, _, _, _, .adtStructAdt (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcs₀ hw₀, m + 1, _, _, hnm, hσ, hΑ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStructAdt rfl rfl hd hone (by simpa using hlenα) (by simpa using hlenα')
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j (by simpa using hj)))
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs j (by simpa using hj) hcj).substLifetimesMap σ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hwf j (by simpa using hj)))
        (fun k hk => ?_) (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs₀ j (by simpa using hj) hcj).substLifetimesMap σ) (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw₀ j (by simpa using hj)))
      have e₀ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs) (τs := τs)
        (σ := σ) rfl
      have e₁ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs')
        (τs := τs') (σ := σ) rfl
      have hk' : k < (T_d.fieldTypes 0 αs τs).length := by simpa [e₀] using hk
      have ih := (h k hk').collapse (m := m) (by omega) hσ hΑ
      simp only [e₀, e₁, List.getElem_map]
      exact ih
  | σ, _, Γ, _, _, _, .fnPtr (m := k) (m' := k') (C := C) (C' := C') (τs := τs) (τs' := τs')
      (τ := τ) (τ' := τ') he₀ he₁ hcs hcs' hlen L ιf hc hs hr hw, m + 1, Ξ', _, hnm, hσ, _ => by
      subst he₀ he₁
      obtain ⟨S, hS⟩ := hσ.cofin
      refine .fnPtr (Value.substLifetimes_fnPtr_mapFree σ k C τs τ)
        (Value.substLifetimes_fnPtr_mapFree σ k' C' τs' τ') (hcs.substLifetimesMap σ)
        (hcs'.substLifetimesMap σ) (by simpa using hlen)
        (L ∪ S ∪ Γ.lifetimes ∪ (Value.fnPtr k C τs τ).allLifetimes ∪
          (Value.fnPtr k' C' τs' τ').allLifetimes)
        (fun γ βs δ => (ιf γ βs δ).map (LftMorph.toFun (LftMorph.nestMap (Option.map σ) Γ Ξ' γ)))
        (fun γ hγ βs hfr δ hδ => ?_) (fun γ hγ βs hfr δ hδ j hj => ?_)
        (fun γ hγ βs hfr δ hδ => ?_)
        (by simpa only [Value.substLifetimes_fnPtr_mapFree] using Value.WellFormed.substLifetimes σ hw)
      · obtain ⟨hsrc, hfrs, hγS, hγΓ, hγΞ, hβS, hβΓ, hγβ⟩ := fnPtr_collapse_setup hγ hfr
        obtain ⟨σ₁, rfl, -, hx, -, hcl⟩ := hσ.fnPtr_stepD hS hγS hγΓ hγΞ hβS hβΓ hγβ
        obtain ⟨δ₀, hδ₀⟩ := Infinite.exists_notMem_finset (L ∪ ((Γ.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          (Value.fnPtr k C τs τ).allLifetimes ∪ (Value.fnPtr k' C' τs' τ').allLifetimes)
        have hcl₀ := (hc γ hsrc βs hfrs δ₀ hδ₀).1
        obtain ⟨hδs, hδS, hδΓ, hδΞ, hδγ, hδβ⟩ := fnPtr_collapse_setupδ (hcl C' hcl₀) hδ
        obtain ⟨hm, hlive⟩ :=
          hσ.fnPtr_instD hS hγS hγΓ hγΞ hβS hβΓ hγβ hδS hδΓ hδΞ hδγ hδβ hcl₀
        obtain ⟨hx₂, hC⟩ := hσ.nestMap_substLifetimes (hS γ hγS) hγΓ
        obtain ⟨hc₁, hιlen, hιlive, hclι, hsat⟩ := hc γ hsrc βs hfrs δ hδs
        obtain ⟨hl', hcl', hsat'⟩ := LftMorph.fnInst_cond hm hlive (hC C) hιlive hclι hsat
        exact ⟨hcl C' hc₁, by simp [hιlen], hl', hcl', hsat'⟩
      · obtain ⟨hsrc, hfrs, hγS, hγΓ, hγΞ, hβS, hβΓ, hγβ⟩ := fnPtr_collapse_setup hγ hfr
        obtain ⟨σ₁, rfl, -, hx, -, hcl⟩ := hσ.fnPtr_stepD hS hγS hγΓ hγΞ hβS hβΓ hγβ
        obtain ⟨δ₀, hδ₀⟩ := Infinite.exists_notMem_finset (L ∪ ((Γ.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          (Value.fnPtr k C τs τ).allLifetimes ∪ (Value.fnPtr k' C' τs' τ').allLifetimes)
        have hcl₀ := (hc γ hsrc βs hfrs δ₀ hδ₀).1
        obtain ⟨hδs, hδS, hδΓ, hδΞ, hδγ, hδβ⟩ := fnPtr_collapse_setupδ (hcl C' hcl₀) hδ
        obtain ⟨hm, hlive⟩ :=
          hσ.fnPtr_instD hS hγS hγΓ hγΞ hβS hβΓ hγβ hδS hδΓ hδΞ hδγ hδβ hcl₀
        obtain ⟨hx₂, hC⟩ := hσ.nestMap_substLifetimes (hS γ hγS) hγΓ
        have hj' : j < τs.length := by simpa using hj
        have ih := (hs γ hsrc βs hfrs δ hδs j hj').collapse (m := m) (Α' := ∅) (by omega) hm AlphaRetarget.image_empty'
        rw [hx, Value.substLifetimes_openBody, hx₂] at ih
        simpa only [List.getElem_map] using ih
      · obtain ⟨hsrc, hfrs, hγS, hγΓ, hγΞ, hβS, hβΓ, hγβ⟩ := fnPtr_collapse_setup hγ hfr
        obtain ⟨σ₁, rfl, -, hx, -, hcl⟩ := hσ.fnPtr_stepD hS hγS hγΓ hγΞ hβS hβΓ hγβ
        obtain ⟨δ₀, hδ₀⟩ := Infinite.exists_notMem_finset (L ∪ ((Γ.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          (Value.fnPtr k C τs τ).allLifetimes ∪ (Value.fnPtr k' C' τs' τ').allLifetimes)
        have hcl₀ := (hc γ hsrc βs hfrs δ₀ hδ₀).1
        obtain ⟨hδs, hδS, hδΓ, hδΞ, hδγ, hδβ⟩ := fnPtr_collapse_setupδ (hcl C' hcl₀) hδ
        obtain ⟨hm, hlive⟩ :=
          hσ.fnPtr_instD hS hγS hγΓ hγΞ hβS hβΓ hγβ hδS hδΓ hδΞ hδγ hδβ hcl₀
        obtain ⟨hx₂, hC⟩ := hσ.nestMap_substLifetimes (hS γ hγS) hγΓ
        have ih := (hr γ hsrc βs hfrs δ hδs).collapse (m := m) (Α' := ∅) (by omega) hm AlphaRetarget.image_empty'
        rw [hx, Value.substLifetimes_openBody, hx₂] at ih
        exact ih

theorem SubtypeVDTFH.collapse {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ : Lifetime → Lifetime} {n : Nat} {Γ : LftCtx} {q : Variance} {v w : Value},
    SubtypeVDTFH D Δ n Γ q v w → ∀ {m : Nat} {Ξ' : LftCtx}, n ≤ m →
      LftMorph (Option.map σ) Γ Ξ' →
      SubtypeVDTFH D Δ m Ξ' q (v.substLifetimes σ) (w.substLifetimes σ)
  | σ, _, _, _, _, _, h, 0, _, hnm, _ => absurd hnm (by have := h.pos; omega)
  | σ, _, _, _, _, _, .covariant h, m + 1, _, hnm, hσ =>
      .covariant (h.collapse (m := m) (by omega) hσ AlphaRetarget.image_empty')
  | σ, _, _, _, _, _, .contravariant h, m + 1, _, hnm, hσ =>
      .contravariant (h.collapse (m := m) (by omega) hσ AlphaRetarget.image_empty')
  | σ, _, _, _, _, _, .invariant h h', m + 1, _, hnm, hσ =>
      .invariant (h.collapse (m := m) (by omega) hσ AlphaRetarget.image_empty')
        (h'.collapse (m := m) (by omega) hσ AlphaRetarget.image_empty')

theorem SharedDTFH.collapse {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ : Lifetime → Lifetime} {n : Nat} {Γ : LftCtx} {v w : Value},
    SharedDTFH D Δ n Γ v w → ∀ {m : Nat} {Ξ' : LftCtx}, n ≤ m →
      LftMorph (Option.map σ) Γ Ξ' →
      SharedDTFH D Δ m Ξ' (v.substLifetimes σ) (w.substLifetimes σ)
  | σ, _, _, _, _, h, 0, _, hnm, _ => absurd hnm (by have := h.pos; omega)
  | σ, _, _, _, _, .refl he, _ + 1, _, _, _ => by subst he; exact .refl rfl
  | σ, _, _, _, _, .literalValue (lit := l) he₀ he₁, m + 1, Ξ', _, _ => by
      subst he₀ he₁
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (SharedDTFH.literalValue (D := D) (Δ := Δ) (n := m) (Γ := Ξ') (lit := l) rfl rfl)
  | σ, _, _, _, _, .mutBorrow he₀ he₁ hl hp hc hw, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl (hσ.lftLe hl) (hp.collapse (m := m) (by omega) hσ)
        (hc.collapse (m := m) (by omega) hσ) (Value.WellFormed.substLifetimes σ hw)
  | σ, _, _, _, _, .shrBorrow he₀ he₁ hl h, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl (hσ.lftLe hl) (h.collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, .mutLoan he₀ he₁ hl h, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl (hσ.lftLe hl) (h.collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, .shrLoan he₀ he₁ h, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl rfl (h.collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, .resBorrow he₀ he₁ hα hβ hp hf hw, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (hσ.lftLe hα) (hσ.lftLe hβ) (hp.collapse (m := m) (by omega) hσ)
        (hf.collapse (m := m) (by omega) hσ) (Value.WellFormed.substLifetimes σ hw)
  | σ, _, _, _, _, .resLoan he₀ he₁ hα hβ hp hc hf hw, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (hσ.lftLe hα) (hσ.lftLe hβ) (Compat.substLifetimes σ hp)
        (hc.collapse (m := m) (by omega) hσ) (hf.collapse (m := m) (by omega) hσ) (Value.WellFormed.substLifetimes σ hw)
  | σ, _, _, _, _, .symbolicLeft he h, m + 1, _, hnm, hσ => by
      subst he
      have ih := h.collapse (m := m) (by omega) hσ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicLeft rfl ih
  | σ, _, _, _, _, .resBorrowLeft he hd h, m + 1, _, hnm, hσ => by
      subst he
      have ih := h.collapse (m := m) (by omega) hσ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowLeft rfl (hσ.lftDead hd) ih
  | σ, _, _, _, _, .resBorrowRightF he h, m + 1, _, hnm, hσ => by
      subst he
      have ih := h.collapse (m := m) (by omega) hσ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowRightF rfl ih
  | σ, _, _, _, _, .resLoanLeft he hpc hcf h hw, m + 1, _, hnm, hσ => by
      subst he
      have ih := h.collapse (m := m) (by omega) hσ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      refine .resLoanLeft rfl (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf) ih ?_
      rcases hw with hd | ⟨t, hpt, hwt⟩
      · exact .inl (hσ.lftDead hd)
      · exact .inr ⟨t.substLifetimes σ, Compat.substLifetimes σ hpt,
          Value.WellFormed.substLifetimes σ hwt⟩
  | σ, _, _, _, _, .resLoanRightF he hd hpc hcf h hwp hwc, m + 1, _, hnm, hσ => by
      subst he
      have ih := h.collapse (m := m) (by omega) hσ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resLoanRightF rfl (hσ.lftDead hd) (Compat.substLifetimes σ hpc)
        (Compat.substLifetimes σ hcf) ih (Value.WellFormed.substLifetimes σ hwp)
        (Value.WellFormed.substLifetimes σ hwc)
  | σ, _, _, _, _, .box he₀ he₁ h, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .box rfl rfl (h.collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, .tuple he₀ he₁ hlen h, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
        simpa only [List.getElem_map] using
          (h i (by simpa using hi)).collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, .bot he₀ he₁ hc hw, _ + 1, _, _, _ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .bot rfl rfl (Compat.substLifetimes σ hc) (Value.WellFormed.substLifetimes σ hw)
  | σ, _, _, _, _, .mutLoanDeadLeft he₀ he₁ hd h, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeft rfl rfl (hσ.lftDead hd) (h.collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, .shrLoanLeft he₀ he₁ h, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanLeft rfl rfl (h.collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, .mutLoanRight (α := α) he₀ he₁ h, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRight rfl rfl (h.collapse (m := m) (by omega) (hσ.kill α))
  | σ, _, _, _, _, .shrLoanRight he₀ he₁ h, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRight rfl rfl (h.collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, .adt he₀ he₁ hd hlenα hα hlenτ h hcall hw' hw, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adt rfl rfl hd (by simpa using hlenα)
        (fun i hi => by
          simpa only [List.getElem_map] using hσ.lftComp (hα i (by simpa using hi)))
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            (h j (by simpa using hj)).collapse (m := m) (by omega) hσ)
        (fun j hj hcj => by
          have hc := hcall j (by simpa using hj) hcj
          simp only [List.getElem_map]
          exact ⟨hc.1.substLifetimesMap σ, hc.2.substLifetimesMap σ⟩)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw' j (by simpa using hj))) (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw j (by simpa using hj)))
  | σ, _, _, _, _, .cons he₀ he₁ hlenτ hc hlenυ h hw', m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .cons rfl rfl (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j (by simpa using hj)))
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using
            (h k (by simpa using hk)).collapse (m := m) (by omega) hσ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw' j (by simpa using hj)))
  | σ, _, _, _, _, .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hτf hlenυ h, m + 1, _, hnm,
      hσ => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j (by simpa using hj)))
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs j (by simpa using hj) hcj).substLifetimesMap σ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hwf j (by simpa using hj)))
        hn (TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using
            (h k (by simpa using hk)).collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h hcs hw hw', m + 1, _,
      hnm, hσ => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j (by simpa using hj)))
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using
            (h k (by simpa using hk)).collapse (m := m) (by omega) hσ)
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs j (by simpa using hj) hcj).substLifetimesMap σ) (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw j (by simpa using hj))) (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw' j (by simpa using hj)))
  | σ, _, _, _, _, .adtStructAdt (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcs₀ hw₀, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStructAdt rfl rfl hd hone (by simpa using hlenα) (by simpa using hlenα')
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j (by simpa using hj)))
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs j (by simpa using hj) hcj).substLifetimesMap σ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hwf j (by simpa using hj)))
        (fun k hk => ?_) (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcs₀ j (by simpa using hj) hcj).substLifetimesMap σ) (fun j hj => by
          simpa only [List.getElem_map] using
            Value.WellFormed.substLifetimes σ (hw₀ j (by simpa using hj)))
      have e₀ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs) (τs := τs)
        (σ := σ) rfl
      have e₁ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs')
        (τs := τs') (σ := σ) rfl
      have hk' : k < (T_d.fieldTypes 0 αs τs).length := by simpa [e₀] using hk
      have ih := (h k hk').collapse (m := m) (by omega) hσ
      simp only [e₀, e₁, List.getElem_map]
      exact ih
  | σ, _, Γ, _, _, .fnPtr (m := k) (m' := k') (C := C) (C' := C') (τs := τs) (τs' := τs')
      (τ := τ) (τ' := τ') he₀ he₁ hcs hcs' hlen L ιf hc hs hr hw, m + 1, Ξ', hnm, hσ => by
      subst he₀ he₁
      obtain ⟨S, hS⟩ := hσ.cofin
      refine .fnPtr (Value.substLifetimes_fnPtr_mapFree σ k C τs τ)
        (Value.substLifetimes_fnPtr_mapFree σ k' C' τs' τ') (hcs.substLifetimesMap σ)
        (hcs'.substLifetimesMap σ) (by simpa using hlen)
        (L ∪ S ∪ Γ.lifetimes ∪ (Value.fnPtr k C τs τ).allLifetimes ∪
          (Value.fnPtr k' C' τs' τ').allLifetimes)
        (fun γ βs δ => (ιf γ βs δ).map (LftMorph.toFun (LftMorph.nestMap (Option.map σ) Γ Ξ' γ)))
        (fun γ hγ βs hfr δ hδ => ?_) (fun γ hγ βs hfr δ hδ j hj => ?_)
        (fun γ hγ βs hfr δ hδ => ?_)
        (by simpa only [Value.substLifetimes_fnPtr_mapFree] using Value.WellFormed.substLifetimes σ hw)
      · obtain ⟨hsrc, hfrs, hγS, hγΓ, hγΞ, hβS, hβΓ, hγβ⟩ := fnPtr_collapse_setup hγ hfr
        obtain ⟨σ₁, rfl, -, hx, -, hcl⟩ := hσ.fnPtr_stepD hS hγS hγΓ hγΞ hβS hβΓ hγβ
        obtain ⟨δ₀, hδ₀⟩ := Infinite.exists_notMem_finset (L ∪ ((Γ.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          (Value.fnPtr k C τs τ).allLifetimes ∪ (Value.fnPtr k' C' τs' τ').allLifetimes)
        have hcl₀ := (hc γ hsrc βs hfrs δ₀ hδ₀).1
        obtain ⟨hδs, hδS, hδΓ, hδΞ, hδγ, hδβ⟩ := fnPtr_collapse_setupδ (hcl C' hcl₀) hδ
        obtain ⟨hm, hlive⟩ :=
          hσ.fnPtr_instD hS hγS hγΓ hγΞ hβS hβΓ hγβ hδS hδΓ hδΞ hδγ hδβ hcl₀
        obtain ⟨hx₂, hC⟩ := hσ.nestMap_substLifetimes (hS γ hγS) hγΓ
        obtain ⟨hc₁, hιlen, hιlive, hclι, hsat⟩ := hc γ hsrc βs hfrs δ hδs
        obtain ⟨hl', hcl', hsat'⟩ := LftMorph.fnInst_cond hm hlive (hC C) hιlive hclι hsat
        exact ⟨hcl C' hc₁, by simp [hιlen], hl', hcl', hsat'⟩
      · obtain ⟨hsrc, hfrs, hγS, hγΓ, hγΞ, hβS, hβΓ, hγβ⟩ := fnPtr_collapse_setup hγ hfr
        obtain ⟨σ₁, rfl, -, hx, -, hcl⟩ := hσ.fnPtr_stepD hS hγS hγΓ hγΞ hβS hβΓ hγβ
        obtain ⟨δ₀, hδ₀⟩ := Infinite.exists_notMem_finset (L ∪ ((Γ.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          (Value.fnPtr k C τs τ).allLifetimes ∪ (Value.fnPtr k' C' τs' τ').allLifetimes)
        have hcl₀ := (hc γ hsrc βs hfrs δ₀ hδ₀).1
        obtain ⟨hδs, hδS, hδΓ, hδΞ, hδγ, hδβ⟩ := fnPtr_collapse_setupδ (hcl C' hcl₀) hδ
        obtain ⟨hm, hlive⟩ :=
          hσ.fnPtr_instD hS hγS hγΓ hγΞ hβS hβΓ hγβ hδS hδΓ hδΞ hδγ hδβ hcl₀
        obtain ⟨hx₂, hC⟩ := hσ.nestMap_substLifetimes (hS γ hγS) hγΓ
        have hj' : j < τs.length := by simpa using hj
        have ih := (hs γ hsrc βs hfrs δ hδs j hj').collapse (m := m) (by omega) hm
        rw [hx, Value.substLifetimes_openBody, hx₂] at ih
        simpa only [List.getElem_map] using ih
      · obtain ⟨hsrc, hfrs, hγS, hγΓ, hγΞ, hβS, hβΓ, hγβ⟩ := fnPtr_collapse_setup hγ hfr
        obtain ⟨σ₁, rfl, -, hx, -, hcl⟩ := hσ.fnPtr_stepD hS hγS hγΓ hγΞ hβS hβΓ hγβ
        obtain ⟨δ₀, hδ₀⟩ := Infinite.exists_notMem_finset (L ∪ ((Γ.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C'))).lifetimes ∪
          (Value.fnPtr k C τs τ).allLifetimes ∪ (Value.fnPtr k' C' τs' τ').allLifetimes)
        have hcl₀ := (hc γ hsrc βs hfrs δ₀ hδ₀).1
        obtain ⟨hδs, hδS, hδΓ, hδΞ, hδγ, hδβ⟩ := fnPtr_collapse_setupδ (hcl C' hcl₀) hδ
        obtain ⟨hm, hlive⟩ :=
          hσ.fnPtr_instD hS hγS hγΓ hγΞ hβS hβΓ hγβ hδS hδΓ hδΞ hδγ hδβ hcl₀
        obtain ⟨hx₂, hC⟩ := hσ.nestMap_substLifetimes (hS γ hγS) hγΓ
        have ih := (hr γ hsrc βs hfrs δ hδs).collapse (m := m) (by omega) hm
        rw [hx, Value.substLifetimes_openBody, hx₂] at ih
        exact ih
  | σ, _, _, _, _, .symbolicElim he₀ he₁, _ + 1, _, _, _ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .symbolicElim rfl rfl
  | σ, _, _, _, _, .symbolicSubtype he₀ he₁ h, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      have ih := h.collapse (m := m) (by omega) hσ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  | σ, _, _, _, _, .ifThenElse he₀ he₁ h₀ h₁, m + 1, _, hnm, hσ => by
      subst he₀ he₁
      have ih₀ := h₀.collapse (m := m) (by omega) hσ
      have ih₁ := h₁.collapse (m := m) (by omega) hσ
      simp only [Value.substLifetimes] at ih₀ ih₁ ⊢
      exact .ifThenElse rfl rfl ih₀ ih₁

theorem SharedVDTFH.collapse {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ : Lifetime → Lifetime} {n : Nat} {Γ : LftCtx} {q : Variance} {v w : Value},
    SharedVDTFH D Δ n Γ q v w → ∀ {m : Nat} {Ξ' : LftCtx}, n ≤ m →
      LftMorph (Option.map σ) Γ Ξ' →
      SharedVDTFH D Δ m Ξ' q (v.substLifetimes σ) (w.substLifetimes σ)
  | σ, _, _, _, _, _, h, 0, _, hnm, _ => absurd hnm (by have := h.pos; omega)
  | σ, _, _, _, _, _, .covariant h, m + 1, _, hnm, hσ =>
      .covariant (h.collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, _, .contravariant h, m + 1, _, hnm, hσ =>
      .contravariant (h.collapse (m := m) (by omega) hσ)
  | σ, _, _, _, _, _, .invariant h h', m + 1, _, hnm, hσ =>
      .invariant (h.collapse (m := m) (by omega) hσ) (h'.collapse (m := m) (by omega) hσ)

end

theorem SubtypeDTFH.transport {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {Α : LftSet} {v w : Value} :
    SubtypeDTFH D Δ n Γ Α v w → ∀ {m : Nat} {Γ' : LftCtx} {Α' : LftSet}, n ≤ m →
      Ctx.Le Γ Γ' → AlphaRetarget Γ' Α Α' → SubtypeDTFH D Δ m Γ' Α' v w := by
  intro h m Γ' Α' hn hΓ hΑ
  have := h.collapse (σ := id) hn (by rw [Option.map_id]; exact LftMorph.of_ctxLe hΓ)
    (by rw [Option.map_id, Finset.image_id]; exact hΑ)
  simpa only [Value.substLifetimes_id] using this

theorem SubtypeVDTFH.transport {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} :
    SubtypeVDTFH D Δ n Γ q v w → ∀ {m : Nat} {Γ' : LftCtx}, n ≤ m → Ctx.Le Γ Γ' →
      SubtypeVDTFH D Δ m Γ' q v w := by
  intro h m Γ' hn hΓ
  have := h.collapse (σ := id) hn (by rw [Option.map_id]; exact LftMorph.of_ctxLe hΓ)
  simpa only [Value.substLifetimes_id] using this

theorem SharedDTFH.transport {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {v w : Value} :
    SharedDTFH D Δ n Γ v w → ∀ {m : Nat} {Γ' : LftCtx}, n ≤ m → Ctx.Le Γ Γ' →
      SharedDTFH D Δ m Γ' v w := by
  intro h m Γ' hn hΓ
  have := h.collapse (σ := id) hn (by rw [Option.map_id]; exact LftMorph.of_ctxLe hΓ)
  simpa only [Value.substLifetimes_id] using this

theorem SharedVDTFH.transport {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} :
    SharedVDTFH D Δ n Γ q v w → ∀ {m : Nat} {Γ' : LftCtx}, n ≤ m → Ctx.Le Γ Γ' →
      SharedVDTFH D Δ m Γ' q v w := by
  intro h m Γ' hn hΓ
  have := h.collapse (σ := id) hn (by rw [Option.map_id]; exact LftMorph.of_ctxLe hΓ)
  simpa only [Value.substLifetimes_id] using this

theorem SubtypeDTFH.widen {D : DeclCtx} {Δ : TyVarCtx} {n m : Nat} {Γ : LftCtx} {Α : LftSet}
    {v w : Value} (h : SubtypeDTFH D Δ n Γ Α v w) (hn : n ≤ m) : SubtypeDTFH D Δ m Γ Α v w :=
  h.transport hn (Ctx.Le.refl Γ) AlphaRetarget.same

theorem SubtypeDTFH.retarget {D : DeclCtx} {Δ : TyVarCtx} {n : Nat} {Γ : LftCtx}
    {Α Α' : LftSet} {v w : Value} (h : SubtypeDTFH D Δ n Γ Α v w)
    (hΑ : AlphaRetarget Γ Α Α') : SubtypeDTFH D Δ n Γ Α' v w :=
  h.transport (Nat.le_refl n) (Ctx.Le.refl Γ) hΑ

theorem SubtypeVDTFH.widen {D : DeclCtx} {Δ : TyVarCtx} {n m : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} (h : SubtypeVDTFH D Δ n Γ q v w) (hn : n ≤ m) :
    SubtypeVDTFH D Δ m Γ q v w :=
  h.transport hn (Ctx.Le.refl Γ)

theorem SharedDTFH.widen {D : DeclCtx} {Δ : TyVarCtx} {n m : Nat} {Γ : LftCtx}
    {v w : Value} (h : SharedDTFH D Δ n Γ v w) (hn : n ≤ m) : SharedDTFH D Δ m Γ v w :=
  h.transport hn (Ctx.Le.refl Γ)

theorem SharedVDTFH.widen {D : DeclCtx} {Δ : TyVarCtx} {n m : Nat} {Γ : LftCtx}
    {q : Variance} {v w : Value} (h : SharedVDTFH D Δ n Γ q v w) (hn : n ≤ m) :
    SharedVDTFH D Δ m Γ q v w :=
  h.transport hn (Ctx.Le.refl Γ)

end BorrowCheck.BC

end
