/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedTransFreeCost — a proof-only cost certificate for the
  trans-free mixed subtyping (`SubtypeMixedTFP`), read by the backward transport
  (`TransportLiveSubtypeBackward.lean`, PMTF-5).

  `SubtypeMTFCost … c Γ Α τ τ'` is a `SubtypeMixedTFP` derivation (same constructors, same
  premises) carrying a cost `c`: the left-continuation rules (`symbolicLeft`, `resLoanLeft`,
  `resBorrowLeft`, `mutLoanDeadLeft`, `shrLoanDeadLeft`, `shrLoanSubsumed`) cost one more than
  their continuation, the proof-only `adtVia` costs `2 c_y + c_z + 1`, every other rule costs
  `0`. The transport's `adtVia` case commutes left-continuation rules out of the first leg and
  reassociates a nested first leg; both strictly decrease the cost, which is the third component
  of the transport's lexicographic measure. Not a rule of the reference.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransFree

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SubtypeMixed SubtypeMixedV SharedSubtypeMixed SharedSubtypeMixedV
  ForgettableMixed SubtypeMixedTFP SubtypeMixedVTFP)

/-- Proof-only: a trans-free derivation with its cost (see the module header). -/
inductive SubtypeMTFCost (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (G : Finset Lifetime)
    (ε : LLBCA.Polarity) :
    Nat → LLBCA.LftCtx → LftSet → Value → Value → Prop where
  | refl : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ τ : Value},
      v₀ = τ →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ τ
  | literalValue : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) → v₁ = lit.toType →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | symbolicElim : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | symbolicSubtype : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {s : SymbolId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (.lit τ_lit) (.lit τ'_lit) →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | ifThenElse : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value}
      {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ₀ τ'₀ → LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ₁ τ'₁ →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | symbolicLeft : ∀ {c : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v w : Value}
      {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (.lit τ_lit) w →
      SubtypeMTFCost D Δ G ε c Γ Α (.lit τ_lit) w →
      SubtypeMTFCost D Δ G ε (c + 1) Γ Α v w
  | mutBorrow : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ ∅ τ'_p τ_p →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | shrBorrow : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtypeMixed D Δ Γ G ε τ τ' →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | mutLoan : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | shrLoan : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ (insert β Α) τ τ' →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | resLoan : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ ∅ τ'_p τ_p →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ_f τ'_f →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | resBorrow : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ ∅ τ'_f τ_f →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | resLoanLeft : ∀ {c : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f e : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeMixed D Δ Γ G ε (LftSet.filterLe Γ α Α) τ_c e → Compat D τ_c e →
      ForgettableMixed D Δ Γ G ε ∅ false (.mutBorrow none τ_p e) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (.mutLoan β τ_f) v₁ →
      SubtypeMTFCost D Δ G ε c Γ Α (.mutLoan β τ_f) v₁ →
      SubtypeMTFCost D Δ G ε (c + 1) Γ Α v₀ v₁
  | resBorrowLeft : ∀ {c : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      SubtypeMTFCost D Δ G ε c Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      SubtypeMTFCost D Δ G ε (c + 1) Γ Α v₀ v₁
  | resLoanRight : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ (.mutLoan β τ_f) →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | resBorrowRight : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ_f : Value},
      v₁ = .resBorrow α τ_p β τ_f →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | shrLoanSubsumed : ∀ {c : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      β ∈ Α →
      LftLe Γ α β →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      SubtypeMTFCost D Δ G ε c Γ Α τ τ' →
      SubtypeMTFCost D Δ G ε (c + 1) Γ Α v₀ v₁
  | box : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | tuple : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τs[i] τs'[i]) →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | bot : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      ForgetEvidence D Δ Γ G ε Α false τ v₁ →
      Compat D τ_b τ →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | mutLoanDeadLeft : ∀ {c : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      SubtypeMTFCost D Δ G ε c Γ Α τ τ' →
      SubtypeMTFCost D Δ G ε (c + 1) Γ Α v₀ v₁
  | shrLoanDeadLeft : ∀ {c : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      SubtypeMTFCost D Δ G ε c Γ Α τ τ' →
      SubtypeMTFCost D Δ G ε (c + 1) Γ Α v₀ v₁
  | mutLoanRight : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε (Γ.kill α) Α τ τ' →
      ForgetEvidence D Δ Γ G ε Α true τ v₁ →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | mutLoanSame : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τ τ' →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | shrLoanRight : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ (insert α Α) τ τ' →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | adt : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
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
        LLBCA.SubtypeMixedVTFP D Δ G ε Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), ε ≠ .circ → LLBCA.TyParamGuarded D T_d j →
        SubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | cons : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), LLBCA.SubtypeMixedTFP D Δ G ε Γ Α υs[k] υs'[k]) →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | consAdt : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), LLBCA.SubtypeMixedTFP D Δ G ε Γ Α υs[k] τf[k]) →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | adtStruct : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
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
      (∀ k (hk : k < τf.length), LLBCA.SubtypeMixedTFP D Δ G ε Γ Α τf[k] υs[k]) →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | adtStructAdt : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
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
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | fnPtr : ∀ {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value},
      v₀ = .fnPtr n C τs τ → v₁ = .fnPtr n' C' τs' τ' →
      SubtypeMixed D Δ Γ G ε ∅ v₀ v₁ →
      SubtypeMTFCost D Δ G ε 0 Γ Α v₀ v₁
  | adtVia : ∀ {c c₂ : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      ε ≠ .circ →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α v₀ (.adt T (αs.map LftVar.ofOpt) τs) →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        LLBCA.SubtypeMixedVTFP D Δ G ε Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), LLBCA.TyParamGuarded D T_d j →
        SubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j]) →
      LLBCA.SubtypeMixedTFP D Δ G ε Γ Α (.adt T (αs'.map LftVar.ofOpt) τs') v₁ →
      SubtypeMTFCost D Δ G ε c Γ Α v₀ (.adt T (αs.map LftVar.ofOpt) τs) →
      SubtypeMTFCost D Δ G ε c₂ Γ Α (.adt T (αs'.map LftVar.ofOpt) τs') v₁ →
      SubtypeMTFCost D Δ G ε (2 * c + c₂ + 1) Γ Α v₀ v₁

/-- The derivation underlying a cost certificate. -/
theorem SubtypeMTFCost.toTFP {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime}
    {ε : LLBCA.Polarity} {c : Nat} {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : SubtypeMTFCost D Δ G ε c Γ Α v₀ v₁) : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁ := by
  cases h with
  | refl h1 => exact .refl h1
  | literalValue h1 h2 => exact .literalValue h1 h2
  | symbolicElim h1 h2 => exact .symbolicElim h1 h2
  | symbolicSubtype h1 h2 h3 => exact .symbolicSubtype h1 h2 h3
  | ifThenElse h1 h2 h3 h4 => exact .ifThenElse h1 h2 h3 h4
  | symbolicLeft h1 h2 _ => exact .symbolicLeft h1 h2
  | mutBorrow h1 h2 h3 h4 h5 => exact .mutBorrow h1 h2 h3 h4 h5
  | shrBorrow h1 h2 h3 h4 => exact .shrBorrow h1 h2 h3 h4
  | mutLoan h1 h2 h3 h4 => exact .mutLoan h1 h2 h3 h4
  | shrLoan h1 h2 h3 h4 => exact .shrLoan h1 h2 h3 h4
  | resLoan h1 h2 h3 h4 h5 h6 h7 => exact .resLoan h1 h2 h3 h4 h5 h6 h7
  | resBorrow h1 h2 h3 h4 h5 h6 => exact .resBorrow h1 h2 h3 h4 h5 h6
  | resLoanLeft h1 h2 h3 h4 h5 h6 h7 _ => exact .resLoanLeft h1 h2 h3 h4 h5 h6 h7
  | resBorrowLeft h1 h2 h3 _ => exact .resBorrowLeft h1 h2 h3
  | resLoanRight h1 h2 h3 h4 h5 => exact .resLoanRight h1 h2 h3 h4 h5
  | resBorrowRight h1 h2 => exact .resBorrowRight h1 h2
  | shrLoanSubsumed h1 h2 h3 h4 h5 _ => exact .shrLoanSubsumed h1 h2 h3 h4 h5
  | box h1 h2 h3 => exact .box h1 h2 h3
  | tuple h1 h2 h3 h4 => exact .tuple h1 h2 h3 h4
  | bot h1 h2 h3 h4 => exact .bot h1 h2 h3 h4
  | mutLoanDeadLeft h1 h2 h3 h4 _ => exact .mutLoanDeadLeft h1 h2 h3 h4
  | shrLoanDeadLeft h1 h2 h3 h4 _ => exact .shrLoanDeadLeft h1 h2 h3 h4
  | mutLoanRight h1 h2 h3 h4 => exact .mutLoanRight h1 h2 h3 h4
  | mutLoanSame h1 h2 h3 => exact .mutLoanSame h1 h2 h3
  | shrLoanRight h1 h2 h3 => exact .shrLoanRight h1 h2 h3
  | adt h1 h2 h3 h4 h5 h6 h7 h8 => exact .adt h1 h2 h3 h4 h5 h6 h7 h8
  | cons h1 h2 h3 h4 h5 h6 => exact .cons h1 h2 h3 h4 h5 h6
  | consAdt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .consAdt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | adtStruct h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .adtStruct h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | adtStructAdt h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .adtStructAdt h1 h2 h3 h4 h5 h6 h7 h8 h9
  | fnPtr h1 h2 h3 => exact .fnPtr h1 h2 h3
  | adtVia h1 h2 h3 h4 h5 h6 h7 h8 h9 _ _ => exact .adtVia h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- Every trans-free derivation has a cost certificate. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.toCost {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {G : Finset Lifetime} {ε : LLBCA.Polarity} {Γ : LLBCA.LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : SubtypeMixedTFP D Δ G ε Γ Α v₀ v₁) : ∃ c, SubtypeMTFCost D Δ G ε c Γ Α v₀ v₁ := by
  refine SubtypeMixedTFP.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => ∃ c, SubtypeMTFCost D Δ G ε c Γ Α v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?adtStructAdt ?fnPtr ?adtVia ?covariant ?contravariant ?invariant h
  case refl =>
    intros
    exact ⟨0, .refl (by assumption)⟩
  case literalValue =>
    intros
    exact ⟨0, .literalValue (by assumption) (by assumption)⟩
  case symbolicElim =>
    intros
    exact ⟨0, .symbolicElim (by assumption) (by assumption)⟩
  case symbolicSubtype =>
    intros
    exact ⟨0, .symbolicSubtype (by assumption) (by assumption) (by assumption)⟩
  case ifThenElse =>
    intros
    exact ⟨0, .ifThenElse (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case symbolicLeft =>
    intros
    rename_i ih
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, .symbolicLeft (by assumption) (by assumption) hc⟩
  case mutBorrow =>
    intros
    exact ⟨0, .mutBorrow (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case shrBorrow =>
    intros
    exact ⟨0, .shrBorrow (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case mutLoan =>
    intros
    exact ⟨0, .mutLoan (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case shrLoan =>
    intros
    exact ⟨0, .shrLoan (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case resLoan =>
    intros
    exact ⟨0, .resLoan (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case resBorrow =>
    intros
    exact ⟨0, .resBorrow (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case resLoanLeft =>
    intros
    rename_i ih
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, .resLoanLeft (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) hc⟩
  case resBorrowLeft =>
    intros
    rename_i ih
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, .resBorrowLeft (by assumption) (by assumption) (by assumption) hc⟩
  case resLoanRight =>
    intros
    exact ⟨0, .resLoanRight (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case resBorrowRight =>
    intros
    exact ⟨0, .resBorrowRight (by assumption) (by assumption)⟩
  case shrLoanSubsumed =>
    intros
    rename_i ih
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, .shrLoanSubsumed (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) hc⟩
  case box =>
    intros
    exact ⟨0, .box (by assumption) (by assumption) (by assumption)⟩
  case tuple =>
    intros
    exact ⟨0, .tuple (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case bot =>
    intros
    exact ⟨0, .bot (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case mutLoanDeadLeft =>
    intros
    rename_i ih
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, .mutLoanDeadLeft (by assumption) (by assumption) (by assumption) (by assumption) hc⟩
  case shrLoanDeadLeft =>
    intros
    rename_i ih
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, .shrLoanDeadLeft (by assumption) (by assumption) (by assumption) (by assumption) hc⟩
  case mutLoanRight =>
    intros
    exact ⟨0, .mutLoanRight (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case mutLoanSame =>
    intros
    exact ⟨0, .mutLoanSame (by assumption) (by assumption) (by assumption)⟩
  case shrLoanRight =>
    intros
    exact ⟨0, .shrLoanRight (by assumption) (by assumption) (by assumption)⟩
  case adt =>
    intros
    exact ⟨0, .adt (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case cons =>
    intros
    exact ⟨0, .cons (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case consAdt =>
    intros
    exact ⟨0, .consAdt (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case adtStruct =>
    intros
    exact ⟨0, .adtStruct (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case adtStructAdt =>
    intros
    exact ⟨0, .adtStructAdt (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case fnPtr =>
    intros
    exact ⟨0, .fnPtr (by assumption) (by assumption) (by assumption)⟩
  case adtVia =>
    intros
    rename_i ihy _ ihz
    obtain ⟨c, hc⟩ := ihy
    obtain ⟨c₂, hc₂⟩ := ihz
    exact ⟨2 * c + c₂ + 1, .adtVia (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) hc hc₂⟩
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

end BorrowCheck.BC

end
