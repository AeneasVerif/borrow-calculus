/-
  BorrowCheck.BC.Proofs.ExtTransFreeCut — cut elimination for trans-free regular-mode extended
  subtyping in `ext(Γ)` (`ExtSubtypeTF`), the extended counterpart of the cut of
  `BC/Proofs/TransFree.lean`: finite height certificates, the fused declared-field-type
  transport `ExtSubtypeTF.substDeclTrans`, and the focused lexicographic cut
  `ExtSubtypeTFHeight.cut`. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtTransFree

@[expose] public section

namespace BorrowCheck.BC

/-- `lcv_close`, with the closedness facts of the header `hdr` in scope (the bundles
    `ExtSubstHdrTF`/`ExtSubstHdrS` are not registered with `lcv_close`). -/
local syntax "lcv_closeE" : tactic

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| lcv_closeE) => `(tactic| first
      | (have _lcvE := hdr.shared.wf.toSubstWfOk; lcv_close)
      | lcv_close)
end

/-! ### Extended counterparts of the plain helpers -/

private theorem ExtSubtypeV.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {m : ExtSubtypeMode} {a b : Value} (h : ExtSubtypeV D Δ Γ m .covariant a b) :
    ExtSubtype D Δ Γ ∅ m a b := h.cov

private theorem ExtSubtypeV.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {m : ExtSubtypeMode} {a b : Value} (h : ExtSubtypeV D Δ Γ m .contravariant a b) :
    ExtSubtype D Δ Γ ∅ m b a := h.contra

private theorem ExtSubtypeV.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {m : ExtSubtypeMode} {a b : Value} (h : ExtSubtypeV D Δ Γ m .invariant a b) :
    ExtSubtype D Δ Γ ∅ m a b ∧ ExtSubtype D Δ Γ ∅ m b a := h.inv

/-- Trans-free extended subtyping relates closed values to closed values. -/
theorem ExtSubtypeTF.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : ExtSubtypeTF D Δ Γ Α v₀ v₁) :
    v₀.Closed ↔ v₁.Closed :=
  h.toExtSubtype.closed_iff hD

/-- A derivation in `ext(Γ)` at the empty index holds at every index. -/
private theorem ExtSubtype.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ (.ext Γ₀) ∅ m τ τ') : ExtSubtype D Δ (.ext Γ₀) Α m τ τ' :=
  h.of_empty_alpha_ext

/-- The guard of a focused reserved-loan activation survives relaxing the promise. -/
private theorem ExtForgettable.guardPre {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p p' e : Value} (hg : ExtForgettable D Δ (.ext Γ) none ∅ false (.mutBorrow none p' e))
    (hp : ExtSubtype D Δ (.ext Γ) ∅ .regular p' p) :
    ExtForgettable D Δ (.ext Γ) none ∅ false (.mutBorrow none p e) := by
  cases hg with
  | mutBorrow he hnf hs hf =>
      injection he
      subst_free
      refine .mutBorrow rfl hnf ?_ hf
      rw [ExtLftCtx.kill_ext] at hs ⊢
      exact ExtSubtype.trans_ext hs (by simpa [LftCtx.kill] using hp)
  | _ => rename_i he; cases he

/-- The `ExtSubtypeVTF` companion of `ExtSubtypeTF.mono`. -/
private theorem ExtSubtypeVTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {τ τ' : Value} (hD : D.WellFormed) (hΓΓ' : Ctx.Le Γ Γ')
    (hw : τ.WellFormed D Δ) (hw' : τ'.WellFormed D Δ)
    (h : ExtSubtypeVTF D Δ Γ q τ τ') : ExtSubtypeVTF D Δ Γ' q τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.mono hD hΓΓ' hw)
  | contravariant h => exact .contravariant (h.mono hD hΓΓ' hw')
  | invariant h h' => exact .invariant (h.mono hD hΓΓ' hw) (h'.mono hD hΓΓ' hw')

/-- The regular-mode binder hypothesis of the extended variance lemmas, from trans-free
    premises at the non-`Callable` type variables and `fnptr` premises at the `Callable`
    ones. -/
private theorem ExtVarHypR.ofTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X : Finset String}
    (hτ : ∀ j (hj : j < T_d.typeVars.length),
      ExtSubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hfn : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ T_d.callableVars →
      SubtypeMV D Δ Γ .fnptr (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))) :
    ExtVarHypR D Δ Γ T_d τs τs' X := by
  intro j hj _
  unfold TypeDecl.extAdtMode
  split
  case isTrue hc => exact (hfn j hj ⟨j, hj, rfl, hc⟩).toExtV
  case isFalse => exact (hτ j hj).toExtSubtypeV


/- Finite certificates count only auxiliary rule nodes. Core shared-subtyping
   and forgettability premises remain opaque leaves. Every recursive premise
   has the predecessor budget, including variance-companion premises. -/
mutual

private inductive ExtSubtypeTFHeight (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → LftSet → Value → Value → Prop where
  | refl {n Γ Α v₀ τ} :
      v₀ = τ → ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ τ
  | literalValue {n Γ Α v₀ v₁ lit} :
      v₀ = .lit (.val lit) → v₁ = lit.toType →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | symbolicElim {n Γ Α v₀ v₁ s τ_lit} :
      v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | symbolicSubtype {n Γ Α v₀ v₁ s τ_lit τ'_lit} :
      v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit →
      ExtSubtypeTFHeight D Δ n Γ Α (.lit τ_lit) (.lit τ'_lit) →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | ifThenElse {n Γ Α v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s} :
      v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ →
      ExtSubtypeTFHeight D Δ n Γ Α τ₀ τ'₀ → ExtSubtypeTFHeight D Δ n Γ Α τ₁ τ'₁ →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | symbolicLeft {n Γ Α v w s τ_lit} :
      v = .symbolic s τ_lit →
      ExtSubtypeTFHeight D Δ n Γ Α (.lit τ_lit) w →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v w
  | mutBorrow {n Γ Α v₀ v₁ τ_p τ'_p τ_c τ'_c} {α β : Option Lifetime} :
      v₀ = .mutBorrow α τ_p τ_c → v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      ExtSubtypeTFHeight D Δ n Γ ∅ τ'_p τ_p →
      ExtSubtypeTFHeight D Δ n Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      Value.WellFormed D Δ τ'_p →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrBorrow {n Γ Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .shrBorrow α τ → v₁ = .shrBorrow β τ' →
      Relation.TransGen (ExtShrStep D Δ Γ) (α, τ) (β, τ') →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoan {n Γ Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .mutLoan α τ → v₁ = .mutLoan β τ' →
      LftLe Γ α β → ExtSubtypeTFHeight D Δ n Γ Α τ τ' →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoan {n Γ Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .shrLoan α τ → v₁ = .shrLoan β τ' →
      LftLe Γ α β → ExtSubtypeTFHeight D Δ n Γ (insert β Α) τ τ' →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resLoan {n Γ Α v₀ v₁ τ_p τ'_p τ_c τ'_c τ_f τ'_f} {α α' β β' : Option Lifetime} :
      v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      ExtSubtypeTFHeight D Δ n Γ ∅ τ'_p τ_p →
      ExtSubtypeTFHeight D Δ n Γ (LftSet.filterLe Γ α Α) τ_c τ'_c →
      ExtSubtypeTFHeight D Δ n Γ Α τ_f τ'_f →
      Value.WellFormed D Δ τ'_p →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resBorrow {n Γ Α v₀ v₁ τ_p τ'_p τ_f τ'_f} {α α' β β' : Option Lifetime} :
      v₀ = .resBorrow α τ_p β τ_f → v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      ExtSubtypeTFHeight D Δ n Γ (LftSet.filterLe Γ β Α) τ_p τ'_p →
      ExtSubtypeTFHeight D Δ n Γ ∅ τ'_f τ_f →
      Value.WellFormed D Δ τ'_f →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resLoanLeft {n Γ Α v₀ v₁ τ_p τ_c τ_f e} {α β : Option Lifetime} :
      v₀ = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      ExtSubtype D Δ (.ext Γ) (LftSet.filterLe Γ α Α) .regular τ_c e → Compat D τ_c e →
      ExtForgettable D Δ (.ext Γ) none ∅ false (.mutBorrow none τ_p e) →
      ExtSubtypeTFHeight D Δ n Γ Α (.mutLoan β τ_f) v₁ →
      Value.WellFormed D Δ τ_p →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resBorrowLeft {n Γ Α v₀ v₁ τ_p τ_f} {α β : Option Lifetime} :
      v₀ = .resBorrow α τ_p β τ_f → LftDead Γ α →
      ExtSubtypeTFHeight D Δ n Γ Α (.mutBorrow β τ_f τ_p) v₁ →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resLoanRight {n Γ Α v₀ v₁ τ_p τ_c τ_f} {α β : Option Lifetime} :
      v₁ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f →
      ExtSubtypeTFHeight D Δ n Γ Α v₀ (.mutLoan β τ_f) →
      Value.WellFormed D Δ τ_p → Value.WellFormed D Δ τ_c →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | resBorrowRight {n Γ Α v₀ v₁ τ_p τ_f} {α β : Option Lifetime} :
      v₁ = .resBorrow α τ_p β τ_f →
      ExtSubtypeTFHeight D Δ n Γ Α v₀ (.mutBorrow β τ_f τ_p) →
      Value.WellFormed D Δ τ_f →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanSubsumed {n Γ Α v₀ v₁ τ τ'} {α β : Option Lifetime} :
      v₀ = .shrLoan α τ → v₁ = τ' → β ∈ Α → LftLe Γ α β →
      ExtSubtypeTFHeight D Δ n Γ Α τ τ' →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | box {n Γ Α v₀ v₁ τ τ'} :
      v₀ = .box τ → v₁ = .box τ' → ExtSubtypeTFHeight D Δ n Γ Α τ τ' →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | tuple {n Γ Α v₀ v₁ τs τs'} :
      v₀ = .tuple τs → v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), ExtSubtypeTFHeight D Δ n Γ Α τs[i] τs'[i]) →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | bot {n Γ Α v₀ v₁ τ τ_b} :
      v₀ = τ → v₁ = .bot τ_b → ExtForgettable D Δ (.ext Γ) none Α false τ → Compat D τ_b τ →
      Value.WellFormed D Δ τ_b →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanDeadLeft {n Γ Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = .mutLoan α τ → v₁ = τ' → LftDead Γ α →
      ExtSubtypeTFHeight D Δ n Γ Α τ τ' →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanDeadLeft {n Γ Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = .shrLoan α τ → v₁ = τ' → LftDead Γ α →
      ExtSubtypeTFHeight D Δ n Γ Α τ τ' →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanRight {n Γ Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = τ → v₁ = .mutLoan α τ' →
      ExtSubtypeTFHeight D Δ n (Γ.kill α) Α τ τ' → ExtForgettable D Δ (.ext Γ) none Α true τ →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | mutLoanSame {n Γ Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = τ → v₁ = .mutLoan α τ' → ExtSubtypeTFHeight D Δ n Γ Α τ τ' →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | shrLoanRight {n Γ Α v₀ v₁ τ τ'} {α : Option Lifetime} :
      v₀ = τ → v₁ = .shrLoan α τ' →
      ExtSubtypeTFHeight D Δ n Γ (insert α Α) τ τ' →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | adt {n Γ Α v₀ v₁ T T_d τs τs'} {αs αs' : List (Option Lifetime)} :
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        ExtSubtypeVTFHeight D Δ n Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | cons {n Γ Α v₀ v₁ T i τs τs' υs υs'} :
      v₀ = .cons T i τs υs → v₁ = .cons T i τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), ExtSubtypeTFHeight D Δ n Γ Α υs[k] υs'[k]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | consAdt {n Γ Α v₀ v₁ T T_d i τs τs' υs τf} {αs' : List (Option Lifetime)} :
      v₀ = .cons T i τs υs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      i < T_d.constructors.length → T_d.ctorExists i = [] → T_d.fieldTypes i αs' τs' [] = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), ExtSubtypeTFHeight D Δ n Γ Α υs[k] τf[k]) →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | adtStruct {n Γ Α v₀ v₁ T T_d τs τs' υs τf} {αs : List (Option Lifetime)} :
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .cons T 0 τs' υs → D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length → T_d.constructors.length = 1 → T_d.ctorExists 0 = [] →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      T_d.fieldTypes 0 αs τs [] = τf → (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), ExtSubtypeTFHeight D Δ n Γ Α τf[k] υs[k]) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | adtStructAdt {n Γ Α v₀ v₁ T T_d τs τs'} {αs αs' : List (Option Lifetime)} :
      v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 → T_d.ctorExists 0 = [] →
      αs.length = T_d.lifetimes.length → αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j]) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs []).length),
        ExtSubtypeTFHeight D Δ n Γ Α (T_d.fieldTypes 0 αs τs [])[k]
          ((T_d.fieldTypes 0 αs' τs' [])[k]'(by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) →
      (∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁
  | fnPtr {n Γ Α v₀ v₁ m m' C C' τs τs' τ τ'} :
      v₀ = .fnPtr m C τs τ → v₁ = .fnPtr m' C' τs' τ' →
      ExtSubtype D Δ (.ext Γ) ∅ .regular v₀ v₁ →
      ExtSubtypeTFHeight D Δ (n + 1) Γ Α v₀ v₁

private inductive ExtSubtypeVTFHeight (D : DeclCtx) (Δ : TyVarCtx) :
    Nat → LftCtx → Variance → Value → Value → Prop where
  | covariant {n Γ τ τ'} :
      ExtSubtypeTFHeight D Δ n Γ ∅ τ τ' →
      ExtSubtypeVTFHeight D Δ (n + 1) Γ .covariant τ τ'
  | contravariant {n Γ τ τ'} :
      ExtSubtypeTFHeight D Δ n Γ ∅ τ' τ →
      ExtSubtypeVTFHeight D Δ (n + 1) Γ .contravariant τ τ'
  | invariant {n Γ τ τ'} :
      ExtSubtypeTFHeight D Δ n Γ ∅ τ τ' → ExtSubtypeTFHeight D Δ n Γ ∅ τ' τ →
      ExtSubtypeVTFHeight D Δ (n + 1) Γ .invariant τ τ'

end


/-! ### Compatibility and well-formedness, routed through soundness -/

private theorem ExtSubtypeTFHeight.erase {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : ExtSubtypeTFHeight D Δ n Γ Α v w) : ExtSubtypeTF D Δ Γ Α v w := by
  refine ExtSubtypeTFHeight.rec
    (motive_1 := fun _ Γ Α v w _ => ExtSubtypeTF D Δ Γ Α v w)
    (motive_2 := fun _ Γ p v w _ => ExtSubtypeVTF D Δ Γ p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant h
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
    intros; rename_i he₀ he₁ hs
    exact .shrBorrow he₀ he₁ hs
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
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ hcall hwf hwS ih
    exact .adt he₀ he₁ hd hnα hl hnτ ih hcall hwf hwS
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ hwf ih
    exact .cons he₀ he₁ hnτ hc hnυ ih hwf
  case consAdt =>
    intros; rename_i he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ _ ih
    exact .consAdt he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ ih
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hnα hone hex hnτ hc hf hnυ _ hws hws' ih
    exact .adtStruct he₀ he₁ hd hnα hone hex hnτ hc hf hnυ ih hws hws'
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf _ hws₀ ih
    exact .adtStructAdt he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf ih hws₀
  case covariant => intros; rename_i _ ih; exact .covariant ih
  case contravariant => intros; rename_i _ ih; exact .contravariant ih
  case invariant => intros; rename_i _ _ ih ih'; exact .invariant ih ih'

private theorem ExtSubtypeTFHeight.pos {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : ExtSubtypeTFHeight D Δ n Γ Α v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem ExtSubtypeVTFHeight.pos {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {p : Variance} {v w : Value}
    (h : ExtSubtypeVTFHeight D Δ n Γ p v w) : 0 < n := by
  cases n with
  | zero => cases h
  | succ n => exact Nat.zero_lt_succ n

private theorem ExtSubtypeTFHeight.transport {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : ExtSubtypeTFHeight D Δ n Γ Α v w) :
    ∀ {m Α'}, n ≤ m → AlphaRetarget Γ Α Α' →
      ExtSubtypeTFHeight D Δ m Γ Α' v w := by
  refine ExtSubtypeTFHeight.rec
    (motive_1 := fun n Γ Α v w _ =>
      ∀ {m Α'}, n ≤ m → AlphaRetarget Γ Α Α' →
        ExtSubtypeTFHeight D Δ m Γ Α' v w)
    (motive_2 := fun n Γ p v w _ =>
      ∀ {m}, n ≤ m → ExtSubtypeVTFHeight D Δ m Γ p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant h
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ _ _ _ hwA ihp ihc ihf m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoan he₀ he₁ hα hβ
      (ihp (by omega) AlphaRetarget.empty)
      (ihc (by omega) (AlphaRetarget.filterLe_ctxLe (Ctx.Le.refl _) hΑ)) (ihf (by omega) hΑ) hwA
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ hwA ihp ihf m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrow he₀ he₁ hα hβ
      (ihp (by omega) (AlphaRetarget.filterLe_ctxLe (Ctx.Le.refl _) hΑ))
      (ihf (by omega) AlphaRetarget.empty) hwA
  case resLoanLeft =>
    intros; rename_i he hpc hcf hs hce hf _ hwA ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoanLeft he hpc hcf
      (ExtSubtype.retarget_alpha_ext hs (AlphaRetarget.filterLe_ctxLe (Ctx.Le.refl _) hΑ)) hce
      hf (ih (by omega) hΑ) hwA
  case resBorrowLeft =>
    intros; rename_i he hd _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrowLeft he hd (ih (by omega) hΑ)
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ hwA hwB ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resLoanRight he hd hpc hcf (ih (by omega) hΑ) hwA hwB
  case resBorrowRight =>
    intros; rename_i he _ hwA ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .resBorrowRight he (ih (by omega) hΑ) hwA
  case refl =>
    intro n Γ Α v τ he m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .refl he
  case literalValue =>
    intros; rename_i he₀ he₁ m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .literalValue he₀ he₁
  case fnPtr =>
    intros; rename_i he₀ he₁ h m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .fnPtr he₀ he₁ h
  case symbolicElim =>
    intros; rename_i he₀ he₁ m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .symbolicElim he₀ he₁
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ hs ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .symbolicSubtype he₀ he₁ (ih (by omega) hΑ)
  case ifThenElse =>
    intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .ifThenElse he₀ he₁ (ih₀ (by omega) hΑ) (ih₁ (by omega) hΑ)
  case symbolicLeft =>
    intros; rename_i he hs ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .symbolicLeft he (ih (by omega) hΑ)
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ hwA ihp ihc m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutBorrow he₀ he₁ hle
      (ihp (by omega) AlphaRetarget.empty)
      (ihc (by omega) (AlphaRetarget.filterLe_ctxLe (Ctx.Le.refl _) hΑ)) hwA
  case shrBorrow =>
    intros; rename_i he₀ he₁ hs m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrBorrow he₀ he₁ hs
  case mutLoan =>
    intros; rename_i he₀ he₁ hle _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoan he₀ he₁ hle (ih (by omega) hΑ)
  case shrLoan =>
    intros; rename_i he₀ he₁ hle _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrLoan he₀ he₁ hle
      (ih (by omega) (hΑ.insert_le (.refl rfl)))
  case shrLoanSubsumed =>
    intros; rename_i he₀ he₁ hm hle _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rcases hΑ _ hm with hd | ⟨β', hm', hle'⟩
    · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hd hle)
        (ih (by omega) hΑ)
    · exact .shrLoanSubsumed he₀ he₁ hm' (LftLe.trans hle hle')
        (ih (by omega) hΑ)
  case box =>
    intros; rename_i he₀ he₁ _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .box he₀ he₁ (ih (by omega) hΑ)
  case tuple =>
    intros; rename_i he₀ he₁ hlen _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .tuple he₀ he₁ hlen (fun i hi => ih i hi (by omega) hΑ)
  case bot =>
    intros; rename_i he₀ he₁ hf hc hwA m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .bot he₀ he₁ (hf.retarget_ext hΑ) hc hwA
  case mutLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanDeadLeft he₀ he₁ hd (ih (by omega) hΑ)
  case shrLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrLoanDeadLeft he₀ he₁ hd (ih (by omega) hΑ)
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ hf ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanRight he₀ he₁ (ih (by omega) (hΑ.kill _))
      hf.change_alpha_inside
  case mutLoanSame =>
    intros; rename_i he₀ he₁ _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .mutLoanSame he₀ he₁ (ih (by omega) hΑ)
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .shrLoanRight he₀ he₁ (ih (by omega) (hΑ.insert_le (.refl rfl)))
  case adt =>
    intros; rename_i he₀ he₁ hd hnα hl hnτ _ hcall hwA hwS ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adt he₀ he₁ hd hnα hl hnτ (fun j hj => ih j hj (by omega)) hcall hwA hwS
  case cons =>
    intros; rename_i he₀ he₁ hnτ hc hnυ _ hwA ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .cons he₀ he₁ hnτ hc hnυ (fun k hk => ih k hk (by omega) hΑ) hwA
  case consAdt =>
    intros; rename_i he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ _ ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .consAdt he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ (fun k hk => ih k hk (by omega) hΑ)
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hnα hone hex hnτ hc hf hnυ _ hwB hwC ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adtStruct he₀ he₁ hd hnα hone hex hnτ hc hf hnυ
      (fun k hk => ih k hk (by omega) hΑ) hwB hwC
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf _ hwB ih m Α' hn hΑ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .adtStructAdt he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf
      (fun k hk => ih k hk (by omega) hΑ) hwB
  case covariant =>
    intros; rename_i _ ih m hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .covariant (ih (by omega) AlphaRetarget.empty)
  case contravariant =>
    intros; rename_i _ ih m hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .contravariant (ih (by omega) AlphaRetarget.empty)
  case invariant =>
    intros; rename_i _ _ ih ih' m hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact .invariant (ih (by omega) AlphaRetarget.empty)
      (ih' (by omega) AlphaRetarget.empty)

private theorem ExtSubtypeTFHeight.retarget {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {Α Α' : LftSet} {v w : Value}
    (h : ExtSubtypeTFHeight D Δ n Γ Α v w) (hΑ : AlphaRetarget Γ Α Α') :
    ExtSubtypeTFHeight D Δ n Γ Α' v w :=
  h.transport (Nat.le_refl n) hΑ

private theorem ExtSubtypeTFHeight.widen {D : DeclCtx} {Δ : TyVarCtx}
    {n m : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value}
    (h : ExtSubtypeTFHeight D Δ n Γ Α v w) (hn : n ≤ m) :
    ExtSubtypeTFHeight D Δ m Γ Α v w :=
  h.transport hn AlphaRetarget.same

/-- Height-preserving context weakening of a trans-free certificate (well-formed source). -/
private theorem ExtSubtypeTFHeight.monoH {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {Γ Γ' : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (hD : D.WellFormed) (hΓΓ' : Ctx.Le Γ Γ')
    (hw : v₀.WellFormed D Δ) (h : ExtSubtypeTFHeight D Δ n Γ Α v₀ v₁) :
    ExtSubtypeTFHeight D Δ n Γ' Α v₀ v₁ := by
  refine ExtSubtypeTFHeight.rec
    (motive_1 := fun n Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → v₀.WellFormed D Δ →
      ExtSubtypeTFHeight D Δ n Γ' Α v₀ v₁)
    (motive_2 := fun n Γ q τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → τ.WellFormed D Δ →
      τ'.WellFormed D Δ → ExtSubtypeVTFHeight D Δ n Γ' q τ τ')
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
        ((ihc _ hΓ hwc).retarget
          (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ)))
        (ihf _ hΓ hwf') hwf
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ hwf ihp ihf _ hΓ hw
      subst he₀
      obtain ⟨-, hwp, -, -⟩ := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl he₁ (hΓ.lftLe hα) (hΓ.lftLe hβ)
        ((ihp _ hΓ hwp).retarget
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
  case refl => intro _ _ _ _ _ he₀ _ _ _; exact .refl he₀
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
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ _ hwf ihp ihc _ hΓ hw
      subst he₀
      obtain ⟨-, -, hwc, -⟩ := Value.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl he₁ (hΓ.lftLe hle) (ihp _ hΓ hwf)
        ((ihc _ hΓ hwc).retarget
          (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_ctxLe hΓ))) hwf
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ hch _ hΓ hw
      subst he₀
      obtain ⟨hwτ, -⟩ := Value.WellFormed.shrBorrow_iff.mp hw
      exact .shrBorrow rfl he₁ (ExtShrStep.chain_mono hD hΓ hch hwτ)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ hw
      subst he₀
      exact .mutLoan rfl he₁ (hΓ.lftLe hle) (ih _ hΓ (Value.WellFormed.mutLoan_iff.mp hw).1)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ hw
      subst he₀
      exact .shrLoan rfl he₁ (hΓ.lftLe hle) (ih _ hΓ (Value.WellFormed.shrLoan_iff.mp hw).1)
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih _ hΓ hw
      subst he₀
      exact .shrLoanSubsumed rfl he₁ hmem (hΓ.lftLe hle)
        (ih _ hΓ (Value.WellFormed.shrLoan_iff.mp hw).1)
  case box =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ hw
      subst he₀
      exact .box rfl he₁ (ih _ hΓ (Value.WellFormed.box_iff.mp hw))
  case tuple =>
      intro _ _ _ _ _ _ _ he₀ he₁ hlen _ ih _ hΓ hw
      subst he₀
      exact .tuple rfl he₁ hlen (fun i hi =>
        ih i hi _ hΓ (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem hi)))
  case bot =>
      intro _ _ _ _ _ _ _ he₀ he₁ hf hc hwf _ hΓ hw
      subst he₀
      exact .bot rfl he₁
        (ExtForgettable.mono (Γ := .ext _) (Γ' := .ext _) hD hΓ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hw hf)
        hc hwf
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hw
      subst he₀
      exact .mutLoanDeadLeft rfl he₁ (hΓ.lftDead hdead)
        (ih _ hΓ (Value.WellFormed.mutLoan_iff.mp hw).1)
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hw
      subst he₀
      exact .shrLoanDeadLeft rfl he₁ (hΓ.lftDead hdead)
        (ih _ hΓ (Value.WellFormed.shrLoan_iff.mp hw).1)
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ hf ih _ hΓ hw
      subst he₀
      exact .mutLoanRight rfl he₁ (ih _ (hΓ.kill _) hw)
        (ExtForgettable.mono (Γ := .ext _) (Γ' := .ext _) hD hΓ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hw hf)
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ hw
      exact .mutLoanSame he₀ he₁ (ih _ hΓ (he₀ ▸ hw))
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ hw
      exact .shrLoanRight he₀ he₁ (ih _ hΓ (he₀ ▸ hw))
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ hcall hwf hwS ih _ hΓ _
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
  case covariant => intro _ _ _ _ _ ih _ hΓ hw _; exact .covariant (ih _ hΓ hw)
  case contravariant => intro _ _ _ _ _ ih _ hΓ _ hw'; exact .contravariant (ih _ hΓ hw')
  case invariant =>
      intro _ _ _ _ _ _ ih ih' _ hΓ hw hw'; exact .invariant (ih _ hΓ hw) (ih' _ hΓ hw')


private theorem ExtSubtypeVTFHeight.widen {D : DeclCtx} {Δ : TyVarCtx}
    {n m : Nat} {Γ : LftCtx} {p : Variance} {v w : Value}
    (h : ExtSubtypeVTFHeight D Δ n Γ p v w) (hn : n ≤ m) :
    ExtSubtypeVTFHeight D Δ m Γ p v w := by
  have hm : m ≠ 0 := by have := h.pos; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  cases h with
  | covariant h => exact .covariant (h.widen (by omega))
  | contravariant h => exact .contravariant (h.widen (by omega))
  | invariant h h' => exact .invariant (h.widen (by omega)) (h'.widen (by omega))

private theorem ExtSubtypeTF.hasHeight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v w : Value} (h : ExtSubtypeTF D Δ Γ Α v w) :
    ∃ n, ExtSubtypeTFHeight D Δ n Γ Α v w := by
  refine ExtSubtypeTF.rec
    (motive_1 := fun Γ Α v w _ => ∃ n, ExtSubtypeTFHeight D Δ n Γ Α v w)
    (motive_2 := fun Γ p v w _ => ∃ n, ExtSubtypeVTFHeight D Δ n Γ p v w)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant h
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
    intros; rename_i he₀ he₁ hs
    exact ⟨1, .shrBorrow he₀ he₁ hs⟩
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
    intros; rename_i he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ _ ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .consAdt he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ (fun k hk => hs ⟨k, hk⟩)⟩
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hnα hone hex hnτ hc hf hnυ _ hwB hwC ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adtStruct he₀ he₁ hd hnα hone hex hnτ hc hf hnυ (fun k hk => hs ⟨k, hk⟩) hwB hwC⟩
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf _ hwB ih
    obtain ⟨n, hs⟩ := finiteUniformBound
      (fun _ _ _ hnm h => h.widen hnm) (fun i => ih i.val i.isLt)
    exact ⟨n + 1, .adtStructAdt he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf (fun k hk => hs ⟨k, hk⟩) hwB⟩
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
private theorem ExtSubtypeTF.toCompat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : ExtSubtypeTF D Δ Γ Α v₀ v₁)
    (h₀ : v₀.WellFormedL D Δ) (hc : v₀.Closed := by lcv_closeE) : Compat D v₀ v₁ :=
  h.toExtSubtype.toCompatRec hD h₀ hc

/-- `ExtSubtypeTF.toCompat` read from the target. -/
private theorem ExtSubtypeTF.toCompat_target {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : ExtSubtypeTF D Δ Γ Α v₀ v₁)
    (h₁ : v₁.WellFormedL D Δ) (hc : v₁.Closed := by lcv_closeE) : Compat D v₀ v₁ :=
  h.toExtSubtype.toCompatRec_target hD h₁ hc

/-- Trans-free subtyping preserves recursive well-formedness. -/
private theorem ExtSubtypeTF.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : ExtSubtypeTF D Δ Γ Α v₀ v₁)
    (hc : v₀.Closed := by lcv_closeE) :
    v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ :=
  h.toExtSubtype.wellFormedL_iff hD hc

/-! ### The composition package carried at variance-indexed premises

Mirror of `SharedSubtypeV.Comp`: at a variance-indexed premise `a ≤_q b` the
four one-sided compositions are recorded separately, each guarded by the
polarity that makes it available. This is the shape the `Subtype-Adt` case
composes. -/

/-- The composition package for a variance-indexed trans-free premise. The
    premise itself sits at the empty index — that is where `SubtypeV`'s three
    constructors put theirs — but the *partner* is arbitrary: composing against
    a derivation at `∅` imposes no constraint on the ambient index, since
    `AlphaRetarget Γ ∅ Α` holds for every `Α`. `ExtSubstHdrTF` needs that
    generality. A composition only needs the closedness of the composed types. -/
def ExtSubtypeVTF.Comp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Value}, Ctx.Le Γ Γ' →
      a.Closed → z.Closed → ExtSubtypeTF D Δ Γ' Α b z → ExtSubtypeTF D Δ Γ' Α a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      w.Closed → b.Closed → ExtSubtypeTF D Δ Γ' Α w a →
      ExtSubtypeTF D Δ Γ' Α w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Value}, Ctx.Le Γ Γ' →
      b.Closed → z.Closed → ExtSubtypeTF D Δ Γ' Α a z → ExtSubtypeTF D Δ Γ' Α b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      w.Closed → a.Closed → ExtSubtypeTF D Δ Γ' Α w b →
      ExtSubtypeTF D Δ Γ' Α w a)

/-- Compose the package on the left of a variance-indexed partner. -/
private theorem ExtSubtypeVTF.Comp.compL {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : ExtSubtypeVTF.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ') (ha : a.Closed) (hc : c.Closed)
    (g : ExtSubtypeVTF D Δ Γ' q b c) : ExtSubtypeVTF D Δ Γ' q a c := by
  cases g with
  | covariant g => exact .covariant (h.1 Variance.le_refl hΓ ha hc g)
  | contravariant g => exact .contravariant (h.2.2.2 Variance.le_refl hΓ hc ha g)
  | invariant g g' =>
      exact .invariant (h.1 Variance.le_invariant hΓ ha hc g)
        (h.2.2.2 Variance.le_invariant hΓ hc ha g')

/-- Compose the package on the right of a variance-indexed partner. -/
private theorem ExtSubtypeVTF.Comp.compR {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : ExtSubtypeVTF.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ') (hb : b.Closed) (hc : c.Closed)
    (g : ExtSubtypeVTF D Δ Γ' q c a) : ExtSubtypeVTF D Δ Γ' q c b := by
  cases g with
  | covariant g => exact .covariant (h.2.1 Variance.le_refl hΓ hc hb g)
  | contravariant g => exact .contravariant (h.2.2.1 Variance.le_refl hΓ hb hc g)
  | invariant g g' =>
      exact .invariant (h.2.1 Variance.le_invariant hΓ hc hb g)
        (h.2.2.1 Variance.le_invariant hΓ hb hc g')

/-! ### Variance-indexed smart constructors for `ExtSubtypeVTF`

Trans-free mirrors of the `SubtypeV.*` congruence combinators in
`BC/Proofs/Variance.lean`. These are the building blocks of the trans-free
declared-field-type transport `WfVariance.substDeclTF` below. -/

private theorem ExtSubtypeVTF.of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value}
    (hpq : p ≤ q) (h : ExtSubtypeVTF D Δ Γ q τ τ') : ExtSubtypeVTF D Δ Γ p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

private theorem ExtSubtypeVTF.of_reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : ExtSubtypeVTF D Δ Γ p.reverse τ τ') : ExtSubtypeVTF D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

private theorem SubtypeMV.of_reverseTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p : Variance} {τ τ' : Value}
    (h : SubtypeMV D Δ Γ m p.reverse τ τ') : SubtypeMV D Δ Γ m p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

private theorem SubtypeMV.of_leTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {p q : Variance} {τ τ' : Value}
    (hpq : p ≤ q) (h : SubtypeMV D Δ Γ m q τ τ') : SubtypeMV D Δ Γ m p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

private theorem ExtSubtypeVTF.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : ExtSubtypeVTF D Δ Γ .covariant τ τ') : ExtSubtypeTF D Δ Γ ∅ τ τ' := by
  cases h with | covariant h₀ => exact h₀

private theorem ExtSubtypeVTF.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : ExtSubtypeVTF D Δ Γ .contravariant τ τ') : ExtSubtypeTF D Δ Γ ∅ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

private theorem ExtSubtypeVTF.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : ExtSubtypeVTF D Δ Γ .invariant τ τ') :
    ExtSubtypeTF D Δ Γ ∅ τ τ' ∧ ExtSubtypeTF D Δ Γ ∅ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

private theorem ExtSubtypeVTF.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : ExtSubtypeTF D Δ Γ ∅ τ τ') (h' : ExtSubtypeTF D Δ Γ ∅ τ' τ) :
    ExtSubtypeVTF D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

private theorem ExtSubtypeVTF.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ : Value} : ExtSubtypeVTF D Δ Γ p τ τ :=
  ExtSubtypeVTF.of_both (.refl rfl) (.refl rfl)

private theorem ExtSubtypeVTF.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) (wa : a.WellFormed D Δ) (wb : b.WellFormed D Δ) :
    ExtSubtypeVTF D Δ Γ p (.bot a) (.bot b) :=
  ExtSubtypeVTF.of_both
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)) wb)
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc))) wa)

private theorem ExtSubtypeVTF.boxV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : ExtSubtypeVTF D Δ Γ p τ τ') :
    ExtSubtypeVTF D Δ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

private theorem ExtSubtypeVTF.tupleV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), ExtSubtypeVTF D Δ Γ p τs[i] τs'[i]) :
    ExtSubtypeVTF D Δ Γ p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

private theorem ExtSubtypeVTF.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : ExtSubtypeVTF D Δ Γ p.reverse τ_p τ'_p)
    (hc : ExtSubtypeVTF D Δ Γ p τ_c τ'_c)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    ExtSubtypeVTF D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov.of_empty_alpha wp')
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra.of_empty_alpha wp)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1.of_empty_alpha wp')
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2.of_empty_alpha wp)

private theorem ExtSubtypeVTF.resLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : ExtSubtypeVTF D Δ Γ p.reverse τ_p τ'_p)
    (hc : ExtSubtypeVTF D Δ Γ p τ_c τ'_c) (hf : ExtSubtypeVTF D Δ Γ p τ_f τ'_f)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    ExtSubtypeVTF D Δ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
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

private theorem ExtSubtypeVTF.resBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : ExtSubtypeVTF D Δ Γ p τ_p τ'_p) (hf : ExtSubtypeVTF D Δ Γ p.reverse τ_f τ'_f)
    (wf : τ_f.WellFormed D Δ) (wf' : τ'_f.WellFormed D Δ) :
    ExtSubtypeVTF D Δ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant =>
      exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov.of_empty_alpha hf.out_contra wf')
  | contravariant =>
      exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra.of_empty_alpha hf.out_cov wf)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1.of_empty_alpha hf.out_inv.2 wf')
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2.of_empty_alpha hf.out_inv.1 wf)

private theorem ExtSubtypeVTF.shrBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p α β)
    (h : ∀ ρ, ExtSubtypeV D Δ (.ext Γ) (.sharedExists ρ) p τ τ') :
    ExtSubtypeVTF D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  case covariant => exact .covariant (.shrBorrow rfl rfl (.single ⟨hlft, (h β).out_cov⟩))
  case contravariant =>
    exact .contravariant (.shrBorrow rfl rfl (.single ⟨hlft, (h α).out_contra⟩))
  case invariant =>
    exact .invariant (.shrBorrow rfl rfl (.single ⟨hlft.2, (h β).out_inv.1⟩))
      (.shrBorrow rfl rfl (.single ⟨hlft.1, (h α).out_inv.2⟩))

private theorem ExtSubtypeVTF.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : ExtSubtypeVTF D Δ Γ p τ τ') :
    ExtSubtypeVTF D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

private theorem ExtSubtypeVTF.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : ExtSubtypeVTF D Δ Γ p τ τ') :
    ExtSubtypeVTF D Δ Γ p (.shrLoan α τ) (.shrLoan β τ') := by
  /- `Subtype-SharedLoan` recurses under the *target*'s shared loan, so its
     premise sits at `insert β ∅`; `ExtSubtypeTF.of_empty_alpha` puts it there. -/
  cases p
  · exact .covariant (.shrLoan rfl rfl hlft h.out_cov.of_empty_alpha)
  · exact .contravariant (.shrLoan rfl rfl hlft h.out_contra.of_empty_alpha)
  · exact .invariant (.shrLoan rfl rfl hlft.1 h.out_inv.1.of_empty_alpha)
      (.shrLoan rfl rfl hlft.2 h.out_inv.2.of_empty_alpha)

private theorem ExtSubtypeVTF.adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeVTF D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), U_d.callable[j]? = some true →
      SubtypeMV D Δ Γ .fnptr (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    ExtSubtypeVTF D Δ Γ p (.adt U (αs.map LftVar.ofOpt) τs) (.adt U (αs'.map LftVar.ofOpt) τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ hcall w' w)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ ?_ w w')
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact ExtSubtypeVTF.of_reverse (hτ j (by omega))
    · intro j hj hc
      exact SubtypeMV.of_reverseTF (hcall j (by omega) hc)
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_ ?_ w' w)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ ?_ w w')
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => ExtSubtypeVTF.of_le Variance.le_invariant (hτ j hj)
    · exact fun j hj hc => SubtypeMV.of_leTF Variance.le_invariant (hcall j hj hc)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        ExtSubtypeVTF.of_reverse (p := U_d.tyVarVariance j)
          (ExtSubtypeVTF.of_le Variance.le_invariant (hτ j (by omega)))
    · exact fun j hj hc =>
        SubtypeMV.of_reverseTF (p := U_d.tyVarVariance j)
          (SubtypeMV.of_leTF Variance.le_invariant (hcall j (by omega) hc))

private theorem ExtSubtypeVTF.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat}
    {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), ExtSubtypeVTF D Δ Γ p υs[k] υs'[k])
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    ExtSubtypeVTF D Δ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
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

private theorem ExtSubtypeVTF.map_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ps : Nat → Variance} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeVTF D Δ Γ (ps j) τs[j] (τs'[j]'(by omega))) :
    τs.map Value.shape = τs'.map Value.shape := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₀ h₁ => ?_)
  simp only [List.length_map] at h₀ h₁
  simp only [List.getElem_map]
  exact (hτ i h₀).toExtSubtypeV.toShape

/-- The binder-indexed `fnptr` hypothesis of the core variance lemma, at type variables
    that are all `Callable`. -/
private theorem VarHyp.fnptrOfTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X : Finset String}
    (hfn : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ T_d.callableVars →
      SubtypeMV D Δ Γ .fnptr (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hX : ∀ a ∈ X, a ∈ T_d.callableVars) :
    VarHyp D Δ Γ T_d .fnptr τs τs' X := by
  intro j hj hm
  rw [TypeDecl.adtMode_fnptr]
  exact hfn j hj (hX _ hm)

/-! ### The trans-free declared-field-type transport

`WfVariance.substDeclTF` is the trans-free twin of `WfVariance.substDecl`
(`BC/Proofs/Variance.lean`). It is a **pure congruence over the declared type
`f`**: structural recursion on the `WfVariance` derivation, emitting a
`ExtSubtypeVTF` congruence rule at every node and returning the header
type-argument premise at a `.var` leaf. It never uses `Subtype-Trans` — no
composition happens here — so it does not depend on `ExtSubtypeTF.trans`. At the
positions compared in the `fnptr` mode (function pointers, `Callable` ADT
arguments), whose trans-free premises are core derivations, and under a shared
borrow, it wraps the core transport `WfVariance.substDeclM`; the type variables
there are `Callable`, whose arguments are related in the `fnptr` mode (`hfn`). -/
private theorem WfVariance.substDeclTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {p : Variance} {τ : Value}
    (h : WfVariance D p T_d τ) :
    ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      τs.map Value.shape = τs'.map Value.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      (∀ j (hj : j < T_d.typeVars.length),
        ExtSubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      (∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ T_d.callableVars →
        SubtypeMV D Δ Γ .fnptr (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      Value.fnVars D τ ⊆ T_d.callableVars →
      SubstWfOkC D T_d Δ τs τs' →
      τ.WellFormed D T_d.tyVarCtx →
      τ.ArityOk D →
      τ.noEmptyLifetime →
      ExtSubtypeVTF D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') := by
  induction h with
  | @resLoan _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' _ _ _ ihp ihc ihf =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hw ha hne
    rw [Value.WellFormed.resLoan_iff] at hw
    simp only [Value.noEmptyLifetime] at hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact ExtSubtypeVTF.resLoanV (hℓ.lftComp hα)
      (hℓ'.lftComp hα)
      (ihp hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.resLoanPromised rfl ha)) hok
        hw.2.2.1 ha.1 hne.2.2.1)
      (ihc hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.resLoanCurrent rfl ha)) hok
        hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
      (ihf hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.resLoanFuture rfl ha)) hok
        hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
      (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
  | @fnPtr _ _ _ n C fs f₀ βs heq hfr hfs hf₀ hC hCv _ _ =>
      /- The components of a function pointer are compared by the core transport
         (`WfVariance.substDeclM`), and `ExtSubtypeTF-FnPtr` accepts any subtyping
         between function pointers. -/
      have hW : WfVariance D _ _ _ := .fnPtr heq hfr hfs hf₀ hC hCv
      subst heq
      intro _ _ _ _ hs hα hτ hfn hfv hok hw ha hne
      have hV := hW.extSubstDeclRegular hfv hs hα (ExtVarHypR.ofTF hτ hfn) hok hw ha hne
      simp only [Value.substDecl] at hV ⊢
      cases hV with
      | covariant h => exact .covariant (.fnPtr rfl rfl h)
      | contravariant h => exact .contravariant (.fnPtr rfl rfl h)
      | invariant h₁ h₂ => exact .invariant (.fnPtr rfl rfl h₁) (.fnPtr rfl rfl h₂)
  | @resBorrow _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' _ _ ihp ihf =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hw ha hne
    rw [Value.WellFormed.resBorrow_iff] at hw
    simp only [Value.noEmptyLifetime] at hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact ExtSubtypeVTF.resBorrowV (hℓ.lftComp hα) (hℓ'.lftComp hα)
      (ihp hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.resBorrowPromised rfl ha)) hok
        hw.2.1 ha.1 hne.2.2.1)
      (ihf hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.resBorrowFuture rfl ha)) hok
        hw.2.2.1 ha.2 hne.2.2.2)
      (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact ExtSubtypeVTF.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ _
      rw [Value.WellFormed.bot_iff] at hwfτ
      simp only [Value.substDecl]
      exact ExtSubtypeVTF.botV (Value.compat_substDecl hok.toSubstWfOk hwfτ.toLayout.toBound)
        (hok.wfInst hwfτ) (hok.wfInst' hwfτ)
  | @var _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      intro _ _ _ _ _ _ hτ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact ExtSubtypeVTF.of_le hle (hτ i hi)
  | @tuple _ _ _ vs heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
      rw [Value.WellFormed.tuple_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl]
      refine ExtSubtypeVTF.tupleV (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.tuple rfl hi' ha)) hok
        (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi') (hne _ (List.getElem_mem hi'))
  | @box _ _ _ v₀ heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact ExtSubtypeVTF.boxV (ih hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.box rfl ha)) hok
        hwfτ haτ hne)
  | @mutBorrow _ _ _ ℓ τ_p τ_c heq hℓ _ _ ihp ihc =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    rw [Value.WellFormed.mutBorrow_iff] at hwfτ
    simp only [Value.noEmptyLifetime] at hne
    exact ExtSubtypeVTF.mutBorrowV (hℓ.lftComp hα)
      (ihp hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.mutBorrowPromised rfl ha)) hok
        hwfτ.2.1 haτ.1 hne.2.1)
      (ihc hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.mutBorrowCurrent rfl ha)) hok
        hwfτ.2.2.1 haτ.2 hne.2.2)
      (hok.wfInst hwfτ.2.1) (hok.wfInst' hwfτ.2.1)
  | @shrBorrow _ _ _ ℓ τ₀ heq hℓ hwf _ =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    rw [Value.WellFormed.shrBorrow_iff] at hwfτ
    simp only [Value.noEmptyLifetime] at hne
    exact ExtSubtypeVTF.shrBorrowV (hℓ.lftComp hα) (fun ρ =>
      hwf.extSubstDecl (fun a ha => hfv (Value.InFnVars.shrBorrow rfl ha))
        (ExtSubtypeMode.isShared_sharedExists ρ) hs hα (ExtVarHypR.ofTF hτ hfn).toShared hok
        hwfτ.1 haτ hne.2)
  | @mutLoan _ _ _ ℓ τ₀ heq hℓ _ ih =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    rw [Value.WellFormed.mutLoan_iff] at hwfτ
    simp only [Value.noEmptyLifetime] at hne
    exact ExtSubtypeVTF.mutLoanV (hℓ.lftComp hα)
      (ih hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.mutLoan rfl ha)) hok hwfτ.1 haτ hne.2)
  | @shrLoan _ _ _ ℓ τ₀ heq hℓ _ ih =>
    subst heq
    intro _ _ _ _ hs hα hτ hfn hfv hok hwfτ haτ hne
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    rw [Value.WellFormed.shrLoan_iff] at hwfτ
    simp only [Value.noEmptyLifetime] at hne
    exact ExtSubtypeVTF.shrLoanV (hℓ.lftComp hα)
      (ih hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.shrLoan rfl ha)) hok hwfτ.1 haτ hne.2)
  | @adt p T_d _ U U_d as ts heq hd _ _ hlftarg hwv ihf =>
      subst heq
      intro αs αs' τs τs' hs hα hτ hfn hfv hok hwfτ haτ hne
      rw [Value.WellFormed.adt_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨_, _, _, haτ⟩ := haτ
      obtain ⟨_, hwfArgs, hαLC⟩ := hwfτ
      have hfvj : ∀ j (hj : j < ts.length), Value.fnVars D ts[j] ⊆ T_d.callableVars := by
        intro j hj a ha
        by_cases hcj : U_d.callable[j]? = some true
        · exact hfv (Value.InFnVars.adtCallable rfl hd hj hcj (Value.InFnVars.mem_tyvars ha))
        · exact hfv (Value.InFnVars.adtNotCallable rfl hd hj hcj ha)
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine ExtSubtypeVTF.adt hd (by simp) ?_ (by simp) ?_ ?_ ?_ ?_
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
            (Value.InFnVars.adtCallable rfl hd hj' hcj ha))) hok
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
      rw [Value.WellFormed.cons_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨U_d, hd, hlend, haτs, haυs⟩ := haτ
      simp only [Value.substDecl]
      refine ExtSubtypeVTF.consV (by simp) ?_ (by simp) ?_ ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact Value.compat_substDecl hok.toSubstWfOk
          (hwfτ.1 _ (List.getElem_mem (by simpa using hj))).toLayout.toBound
      · intro k hk
        simp only [List.getElem_map]
        have hk' : k < υs.length := by simpa using hk
        exact ihf k hk' hs hα hτ hfn (fun a ha => hfv (Value.InFnVars.cons rfl hk' ha)) hok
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
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length),
      ExtSubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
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
    exact ExtSubtypeVTF.refl_self

/-- The positional `fnptr` premises at the `Callable` parameters, at the binders. -/
private theorem TypeDecl.tyArg_bridgeFnTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ T_d.callableVars →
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
    first-rule cases of `ExtSubtypeTF.trans` compose with their own field IHs. -/
private theorem TypeDecl.fieldTypes_subtypeTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D) (hcallc : T_d.WfCallable D)
    {n : Nat} (hex : T_d.ctorExists n = []) {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs []).length),
      ExtSubtypeTF D Δ Γ ∅ (T_d.fieldTypes n αs τs [])[k]
        ((T_d.fieldTypes n αs' τs' [])[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hshape : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toExtSubtypeV.toShape
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes_of_ctorExists_nil hex, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  exact (hwf.substDeclTF hshape
    (TypeDecl.lftArg_bridge hcons.2.2.2.2.2.1 hlenα hα)
    (TypeDecl.tyArg_bridgeTF hcons.2.2.2.2.2.2.1 hlenτ hτ)
    (TypeDecl.tyArg_bridgeFnTF hcons.2.2.2.2.2.2.1 hlenτ hcall)
    (hcallc.field (TypeDecl.ctor_mem hn) (List.getElem_mem hk))
    (SubstWfOkC.of_positional hok hargs hargs' hcons.2.2.2.2.2.2.1) hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov

/-! ### The fused trans-free substitution transport

`ExtSubtypeTF.substDeclTrans` composes an ADT header's variance transport onto one
side of an arbitrary partner derivation, by structural recursion on the
*partner*. It is the trans-free twin of `Subtype.substDeclTrans`
(`BC/Proofs/SubtypeTransport.lean`), but — mirroring `SharedSubtype.substDeclTrans`
(`BC/Proofs/VarianceTransport.lean`) — carries only the four directional clauses,
never the two-instantiation second component. It **never** calls
`ExtSubtypeTF.trans`, so the `Subtype-Adt` cross-instantiation sub-branches close
without circularity.

`ExtSubstHdrTF` is the header bundle it recurses under: the shared `SubstHdr` (reused
for the `Subtype-SharedBorrow` inner, and for `Compat`/shape/well-formedness
facts) together with the four directional `ExtSubtypeTF` type-argument transports. -/

/-- The header data of `ExtSubstHdrTF` beyond its type-argument transports: the
    well-formedness of the two argument lists, the lifetime comparisons, and the
    `Callable` arguments compared in the `fnptr` mode (the counterpart of `SubstHdr`
    without its shared-subtyping transports). Proof-only. -/
structure ExtSubstHdrS (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  wf : SubstWfOkC D T_d Δ τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  fn : ∀ j (hj : j < T_d.typeVars.length), T_d.callable[j]? = some true →
    ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' →
      SubtypeMV D Δ Γ' .fnptr (T_d.typeVars[j]).variance (tyD T_d τs j hj) (tyD T_d τs' j hj)

namespace ExtSubstHdrS

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value}

theorem shape (hdr : ExtSubstHdrS D Δ Γ T_d αs αs' τs τs') :
    τs.map Value.shape = τs'.map Value.shape :=
  hdr.wf.shape

theorem compat (hdr : ExtSubstHdrS D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  Value.compat_substDecl hdr.wf.toSubstWfOk hg.toLayoutBound

theorem wfInst (hdr : ExtSubstHdrS D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    (g.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedL D Δ :=
  Value.WellFormedL.substDecl hdr.wf.decls g αs τs hdr.wf.len hdr.wf.args hg.toLayoutBound.toL
    hdr.wf.closed (hg.closed g)

theorem wfInst' (hdr : ExtSubstHdrS D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    (g.substDecl T_d (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ :=
  Value.WellFormedL.substDecl hdr.wf.decls g αs' τs' hdr.wf.len' hdr.wf.args' hg.toLayoutBound.toL
    hdr.wf.closed' (hg.closed g)

theorem lftAt (hdr : ExtSubstHdrS D Δ Γ T_d αs αs' τs τs') {Γ' : LftCtx} (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ)

/-- The type arguments of the header are well formed. -/
theorem tyDTF_wf (hdr : ExtSubstHdrS D Δ Γ T_d αs αs' τs τs') {j : Nat}
    (hj : j < T_d.typeVars.length) :
    (tyDTF T_d τs j hj).WellFormed D Δ ∧ (tyDTF T_d τs' j hj).WellFormed D Δ := by
  have h₁ : j < τs.length := hdr.wf.len ▸ hj
  have h₂ : j < τs'.length := hdr.wf.len' ▸ hj
  simp only [tyDTF, TypeDecl.tyArg_getElem hdr.wf.nodup hj, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂, Option.getD_some]
  exact ⟨hdr.wf.argsWF _ (List.getElem_mem h₁), hdr.wf.argsWF' _ (List.getElem_mem h₂)⟩

end ExtSubstHdrS

/-- Header data relating the two instantiations `(αs, τs)` and `(αs', τs')` of
    `T_d`, trans-free version: the shared `SubstHdr` plus the four directional
    `ExtSubtypeTF` type-argument transports. -/
structure ExtSubstHdrTF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  shared : ExtSubstHdrS D Δ Γ T_d αs αs' τs τs'
  /- The raw type-argument comparison at binder position `j`. -/
  tyV : ∀ j (hj : j < T_d.typeVars.length),
    ExtSubtypeVTF D Δ Γ (T_d.typeVars[j]).variance (tyDTF T_d τs j hj) (tyDTF T_d τs' j hj)
  /- The compositions produce derivations between values closed outside
     their layout annotations, as the forgettability premises need. -/
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      w.Closed → (tyDTF T_d τs' j hj).Closed →
      ExtSubtypeTF D Δ Γ' Α w (tyDTF T_d τs j hj) →
      ExtSubtypeTF D Δ Γ' Α w (tyDTF T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      w.Closed → (tyDTF T_d τs j hj).Closed →
      ExtSubtypeTF D Δ Γ' Α w (tyDTF T_d τs' j hj) →
      ExtSubtypeTF D Δ Γ' Α w (tyDTF T_d τs j hj)
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      (tyDTF T_d τs j hj).Closed → w.Closed →
      ExtSubtypeTF D Δ Γ' Α (tyDTF T_d τs' j hj) w →
      ExtSubtypeTF D Δ Γ' Α (tyDTF T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      (tyDTF T_d τs' j hj).Closed → w.Closed →
      ExtSubtypeTF D Δ Γ' Α (tyDTF T_d τs j hj) w →
      ExtSubtypeTF D Δ Γ' Α (tyDTF T_d τs' j hj) w
  /- The arguments at the `Callable` type variables, by name, compared in the `fnptr`
     mode. -/
  fnN : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ T_d.callableVars →
    SubtypeMV D Δ Γ .fnptr (T_d.typeVars[j]).variance (tyDTF T_d τs j hj) (tyDTF T_d τs' j hj)

/-- The header's lifetime comparison at binder position `i`. -/
private theorem ExtSubstHdrTF.lftAt {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  hdr.shared.lftAt hΓ hi hq

/-- The two instantiations of any well-formed declared type are compatible. -/
private theorem ExtSubstHdrTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hdr.shared.compat hg

/-- `ExtSubstHdrTF.compat` for a declared well-formed layout (e.g. an annotation). -/
private theorem ExtSubstHdrTF.compatL {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormedLayout D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  Value.compat_substDecl hdr.shared.wf.toSubstWfOk hg.toBound

/-- Either instantiation of a well-formed declared type is well formed. -/
private theorem ExtSubstHdrTF.wfInst {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    (g.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedL D Δ :=
  hdr.shared.wfInst hg

/-- The second instantiation of a well-formed declared type is well formed. -/
private theorem ExtSubstHdrTF.wfInst' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    (g.substDecl T_d (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ :=
  hdr.shared.wfInst' hg

/-- The header's own variance transport: the two instantiations of a
    well-varianced declared type are related at the polarity `p`. This is
    `WfVariance.substDeclTF` fed the header premises. -/
private theorem ExtSubstHdrTF.transport {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D p T_d f) :
    ExtSubtypeVTF D Δ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hf.variance.substDeclTF hdr.shared.shape
    (fun l hl => (hdr.shared.lft l hl).mono hΓ)
    (fun j hj => (hdr.tyV j hj).mono hdr.shared.wf.decls hΓ (hdr.shared.tyDTF_wf hj).1
      (hdr.shared.tyDTF_wf hj).2)
    (fun j hj hm => (hdr.fnN j hj hm).ctxLe_fnptr hΓ)
    (fun a ha => hf.fnv a ha) hdr.shared.wf hf.wf hf.arity hf.noEmpty

/-- The header's variance transport in the shared modes, below a shared borrow. -/
private theorem ExtSubstHdrTF.transportS {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D p T_d f) (ρ : Option Lifetime) :
    ExtSubtypeV D Δ (.ext Γ') (.sharedExists ρ) p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hf.variance.extSubstDecl (fun a ha => hf.fnv a ha) (ExtSubtypeMode.isShared_sharedExists ρ)
    hdr.shared.shape (fun l hl => (hdr.shared.lft l hl).mono hΓ)
    (ExtVarHypR.ofTF (fun j hj => (hdr.tyV j hj).mono hdr.shared.wf.decls hΓ
        (hdr.shared.tyDTF_wf hj).1 (hdr.shared.tyDTF_wf hj).2)
      (fun j hj hm => (hdr.fnN j hj hm).ctxLe_fnptr hΓ)).toShared
    hdr.shared.wf hf.wf hf.arity hf.noEmpty

/-- The `f = .var a` case of the transport: no recursion, the composed header
    hypotheses are exactly the four statements. -/
private theorem ExtSubstHdrTF.varTrans {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D p T_d (.var a))
    {Α : LftSet} {v w : Value} (d : ExtSubtypeTF D Δ Γ' Α v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       v.Closed → ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
       ExtSubtypeTF D Δ Γ' Α v ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       v.Closed → ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
       ExtSubtypeTF D Δ Γ' Α v ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
       ExtSubtypeTF D Δ Γ' Α ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
       ExtSubtypeTF D Δ Γ' Α ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d (βs.map LftVar.ofOpt) ρs = tyDTF T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDTF, hname]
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
private theorem ExtSubstHdrTF.ofPositional {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (shared : ExtSubstHdrS D Δ Γ T_d αs αs' τs τs')
    (hlenτ : τs.length = τs'.length)
    (htyV : ∀ j (hj : j < τs.length),
      ExtSubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hpost : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        w.Closed → (τs'[j]'(by omega)).Closed →
        ExtSubtypeTF D Δ Γ' Α w τs[j] → ExtSubtypeTF D Δ Γ' Α w (τs'[j]'(by omega)))
    (hpostRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        w.Closed → τs[j].Closed →
        ExtSubtypeTF D Δ Γ' Α w (τs'[j]'(by omega)) → ExtSubtypeTF D Δ Γ' Α w τs[j])
    (hpre : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        τs[j].Closed → w.Closed →
        ExtSubtypeTF D Δ Γ' Α (τs'[j]'(by omega)) w → ExtSubtypeTF D Δ Γ' Α τs[j] w)
    (hpreRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        (τs'[j]'(by omega)).Closed → w.Closed →
        ExtSubtypeTF D Δ Γ' Α τs[j] w → ExtSubtypeTF D Δ Γ' Α (τs'[j]'(by omega)) w) :
    ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs' := by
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
      exact ExtSubtypeVTF.refl_self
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


private theorem ExtSubtypeVTF.fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {a b : Value} (h : ExtSubtypeVTF D Δ Γ q a b) (hq : Variance.covariant ≤ q) :
    ExtSubtype D Δ (.ext Γ) ∅ .regular a b := by
  cases h with
  | covariant h₀ => exact h₀.toExtSubtype
  | contravariant _ => exact absurd hq Variance.covariant_not_le_contravariant
  | invariant h₀ _ => exact h₀.toExtSubtype

private theorem ExtSubtypeVTF.bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {q : Variance}
    {a b : Value} (h : ExtSubtypeVTF D Δ Γ q a b) (hq : Variance.contravariant ≤ q) :
    ExtSubtype D Δ (.ext Γ) ∅ .regular b a := by
  cases h with
  | covariant _ => exact absurd hq Variance.contravariant_not_le_covariant
  | contravariant h₀ => exact h₀.toExtSubtype
  | invariant _ h₁ => exact h₁.toExtSubtype

/-- The Cons-Adt premise of an ADT instance `U<…, gs>` of a declared type, transported
    from one header instantiation to the other along the header's variance transport
    (`dir = true`: from `(αs, τs)` to `(αs', τs')`, at a covariant polarity; `dir = false`:
    backwards, at a contravariant one). The transport only gives a subtyping, so this goes
    through the forward preservation `Subtype.wf_fwd` along the direction of the
    transport. -/
private theorem ExtSubstHdrTF.consAdtArgs {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' : LftCtx} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ') {p : Variance}
    {U : String} {U_d : TypeDecl} {cs : List (Option Lifetime)} {gs : List Value}
    (hf : WfDeclTy D p T_d (.adt U (cs.map LftVar.ofOpt) gs))
    (hd : D.HasTypeDecl U U_d) (dir : Bool)
    (hp : (if dir then Variance.covariant else Variance.contravariant) ≤ p)
    (hwf : ∀ j (hj : j < (gs.map (Value.substDecl T_d
        ((if dir then αs else αs').map LftVar.ofOpt) (if dir then τs else τs'))).length),
      Value.WellFormed D Δ (gs.map (Value.substDecl T_d
        ((if dir then αs else αs').map LftVar.ofOpt) (if dir then τs else τs')))[j]) :
    ∀ j (hj : j < (gs.map (Value.substDecl T_d
        ((if dir then αs' else αs).map LftVar.ofOpt) (if dir then τs' else τs))).length),
      Value.WellFormed D Δ (gs.map (Value.substDecl T_d
        ((if dir then αs' else αs).map LftVar.ofOpt) (if dir then τs' else τs)))[j] := by
  obtain ⟨hlenc, -, hlenτ, -⟩ := hf.adt_inv hd
  have hsrc : ∀ (βs : List (Option Lifetime)) (σs : List Value),
      (∀ j (hj : j < (gs.map (Value.substDecl T_d (βs.map LftVar.ofOpt) σs)).length),
        Value.WellFormed D Δ (gs.map (Value.substDecl T_d (βs.map LftVar.ofOpt) σs))[j]) →
      ((Value.adt U (cs.map LftVar.ofOpt) gs).substDecl T_d (βs.map LftVar.ofOpt) σs).WellFormed
        D Δ := by
    intro βs σs hw
    simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
    exact Value.WellFormed.adt_of_consAdtArgs hd
      (by simpa only [List.length_map] using hlenc)
      (by simpa only [List.length_map] using hlenτ.symm) hw
  have htgt : ∀ (βs : List (Option Lifetime)) (σs : List Value),
      ((Value.adt U (cs.map LftVar.ofOpt) gs).substDecl T_d (βs.map LftVar.ofOpt) σs).WellFormed
        D Δ →
      (∀ j (hj : j < (gs.map (Value.substDecl T_d (βs.map LftVar.ofOpt) σs)).length),
        Value.WellFormed D Δ (gs.map (Value.substDecl T_d (βs.map LftVar.ofOpt) σs))[j]) := by
    intro βs σs hw
    simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at hw
    exact Value.WellFormed.consAdtArgs hw
  have htr := hdr.transport hΓ hf
  cases dir with
  | true =>
      exact htgt _ _ ((htr.fwd hp).wf_fwd hD (hsrc _ _ hwf))
  | false =>
      exact htgt _ _ ((htr.bwd hp).wf_fwd hD (hsrc _ _ hwf))

/-- Transitivity of the variance-indexed comparison, in every mode. -/
private theorem SubtypeMV.transTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : SubtypeMode} {q : Variance} {a b c : Value}
    (h₁ : SubtypeMV D Δ Γ m q a b) (h₂ : SubtypeMV D Δ Γ m q b c) :
    SubtypeMV D Δ Γ m q a c := by
  cases h₁ with
  | covariant h₁ =>
      cases h₂ with
      | covariant h₂ => exact .covariant (.transRule h₁ h₂)
  | contravariant h₁ =>
      cases h₂ with
      | contravariant h₂ => exact .contravariant (.transRule h₂ h₁)
  | invariant h₁ h₁' =>
      cases h₂ with
      | invariant h₂ h₂' => exact .invariant (.transRule h₁ h₂) (.transRule h₂' h₁')

/-- The header's variance transport in the `fnptr` mode, at a declared type all of whose
    type variables are `Callable`-marked. -/
private theorem ExtSubstHdrTF.transportFn {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D p T_d f)
    (hX : ∀ a ∈ f.tyvars, a ∈ T_d.callableVars) :
    SubtypeMV D Δ Γ' .fnptr p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hf.variance.substDeclM (fun a ha => hX a (Value.InFnVars.mem_tyvars ha)) .fnptr
    hdr.shared.shape (fun l hl => (hdr.shared.lft l hl).mono hΓ)
    (VarHyp.fnptrOfTF (fun j hj hm => (hdr.fnN j hj hm).ctxLe_fnptr hΓ) hX)
    hdr.shared.wf hf.wf hf.arity hf.noEmpty

/-- `ExtSubstHdrTF.transportFn` at a `Callable` argument of a declared ADT type. -/
private theorem ExtSubstHdrTF.adtArgFn {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {U : String} {U_d : TypeDecl} {cs : List (Option Lifetime)}
    {gs : List Value} (hf : WfDeclTy D p T_d (.adt U (cs.map LftVar.ofOpt) gs))
    (hd : D.HasTypeDecl U U_d) {j : Nat} (hj : j < gs.length)
    (hcj : U_d.callable[j]? = some true) :
    SubtypeMV D Δ Γ' .fnptr (p.compose (U_d.tyVarVariance j))
      (gs[j].substDecl T_d (αs.map LftVar.ofOpt) τs)
      (gs[j].substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hdr.transportFn hΓ ((hf.adt_inv hd).2.2.2 j hj)
    (fun a ha => hf.fnv a (Value.InFnVars.adtCallable rfl hd hj hcj ha))

private theorem ExtSubtypeTF.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {Α : LftSet} {v₀ w₀ : Value} (d : ExtSubtypeTF D Δ Γ₀ Α v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         v₀.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
         ExtSubtypeTF D Δ Γ₀ Α v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         v₀.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
         ExtSubtypeTF D Δ Γ₀ Α v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w₀.Closed →
         ExtSubtypeTF D Δ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w₀.Closed →
         ExtSubtypeTF D Δ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀) := by
  refine ExtSubtypeTF.rec
    (motive_1 := fun Γ' Α v w _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
        (.covariant ≤ p → w = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
           ExtSubtypeTF D Δ Γ' Α v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
        (.contravariant ≤ p → w = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
           ExtSubtypeTF D Δ Γ' Α v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (.covariant ≤ p → v = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
           ExtSubtypeTF D Δ Γ' Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
        (.contravariant ≤ p → v = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
           ExtSubtypeTF D Δ Γ' Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w))
    (motive_2 := fun Γ' q a b _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
        (q ≤ p → b = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           a.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
           ExtSubtypeVTF D Δ Γ' q a (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
        (q.reverse ≤ p → b = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           a.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
           ExtSubtypeVTF D Δ Γ' q a (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (q ≤ p → a = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → b.Closed →
           ExtSubtypeVTF D Δ Γ' q (f.substDecl T_d (αs.map LftVar.ofOpt) τs) b) ∧
        (q.reverse ≤ p → a = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
           (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → b.Closed →
           ExtSubtypeVTF D Δ Γ' q (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') b))
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant d
  case fnPtr =>
      intro Γ' Α v w _ _ _ _ _ _ _ _ he₀ he₁ h hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α v w := .fnPtr he₀ he₁ h
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | fnPtr m C fs f₀ =>
          have tr := hdr.transport hΓ hf
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · simp only [Value.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (ExtSubtype.trans_ext h (tr.fwd hp))
          · simp only [Value.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (ExtSubtype.trans_ext h (tr.bwd hp))
          · simp only [Value.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (ExtSubtype.trans_ext (tr.fwd hp) h)
          · simp only [Value.substDecl] at he tr ⊢
            rw [he] at h
            exact .fnPtr rfl rfl (ExtSubtype.trans_ext (tr.bwd hp) h)
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case symbolicLeft =>
      intro Γ' Α v w s l he hs ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α v w := .symbolicLeft he hs
      refine ⟨fun hp hw hlv hlw => .symbolicLeft he ((ih hΓ hf).1 hp hw (by lcv_closeE) (by
          lcv_close)),
        fun hp hw hlv hlw => .symbolicLeft he ((ih hΓ hf).2.1 hp hw (by lcv_closeE) (by lcv_closeE)),
            ?_⟩
      subst he
      cases f with
      | var a => exact (hdr.varTrans hΓ hf d).2.2
      | symbolic s' l' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case literalValue =>
      intro Γ' Α v w lit he₀ he₁ hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α v w := .literalValue he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | lit l =>
          simp only [Value.substDecl]
          exact ⟨fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d,
            fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d⟩
      | symbolic s l => exact hf.variance.staticHead.elim
      | ifThenElse s f₀ f₁ => exact hf.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Value.substDecl, Literal.Val.toType] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case symbolicElim =>
      intro Γ' Α v w s l he₀ he₁ hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α v w := .symbolicElim he₀ he₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | lit l' =>
          simp only [Value.substDecl]
          exact ⟨fun _ he _ _ => he ▸ d, fun _ he _ _ => he ▸ d,
            (fun _ he => by cases he), (fun _ he => by cases he)⟩
      | symbolic s' l' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case symbolicSubtype =>
      intro Γ' Α v w s l l' he₀ he₁ hs ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α v w := .symbolicSubtype he₀ he₁ hs
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l'' => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case ifThenElse =>
      intro Γ' Α v w τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ hs₀ hs₁ ih₀ ih₁ hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α v w := .ifThenElse he₀ he₁ hs₀ hs₁
      subst he₀; subst he₁
      cases f with
      | var a => exact hdr.varTrans hΓ hf d
      | symbolic s' l => exact hf.variance.staticHead.elim
      | ifThenElse s' f₀ f₁ => exact hf.variance.staticHead.elim
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _
      | bot _ | fnPtr _ _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case resLoanLeft =>
      intro Γ' Α₀ v w α β τp τc τf e he hpc₀ hcf₀ hsub hce hguard hs hwp ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .resLoanLeft he hpc₀ hcf₀ hsub hce hguard hs hwp
      subst he
      have hpre :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
            ExtSubtypeTF D Δ Γ' Α₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
            ExtSubtypeTF D Δ Γ' Α₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
            have hml : WfDeclTy D p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.variance,
                Value.WellFormed.mutLoan_iff.mpr ⟨hgf.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.lftScoped x),
                fun a ha => hgf.fnv a ha.mutLoan_inv⟩
            have hpc := (Value.WellFormed.resLoan_iff.mp hf.wf).1
            have hcf := hpc.symm.trans (Value.WellFormed.resLoan_iff.mp hf.wf).2.1
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              have hcv := ((hdr.transport hΓ hgc).toExtSubtypeV.of_le hp).out_cov
              have hpv := ((hdr.transport hΓ hgp).toExtSubtypeV.of_le
                (Variance.reverse_le_reverse hp)).out_contra
              apply ExtSubtypeTF.resLoanLeft rfl
                (hdr.shared.wf.compatSub₀ hpc hgp.wf hgc.wf) (hdr.shared.wf.compatSub₀ hcf hgc.wf hgf.wf)
                (ExtSubtype.trans_ext hcv.of_empty_alpha (ExtSubtype.retarget_alpha_ext hsub
                  (AlphaRetarget.filterLe_le (hdr.lftAt hΓ hi (Variance.le_trans hp hqα)))))
                ((hcv.toCompatRec hD (hdr.wfInst hgc.wf)).trans hce)
              · exact hguard.guardPre hpv
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).2.2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_closeE) (by lcv_closeE)
              · exact hdr.shared.wf.wfInst hgp.wf
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              have hcv := ((hdr.transport hΓ hgc).toExtSubtypeV.of_le hp).out_contra
              have hpv := ((hdr.transport hΓ hgp).toExtSubtypeV.of_le
                (Variance.reverse_le_reverse hp)).out_cov
              apply ExtSubtypeTF.resLoanLeft rfl
                ((by first | exact hdr.shared.wf.compatSub₀ hpc hgp.wf hgc.wf | exact hdr.shared.wf.compatSub₁ hpc hgp.wf hgc.wf)) ((by first | exact hdr.shared.wf.compatSub₀ hcf hgc.wf hgf.wf | exact hdr.shared.wf.compatSub₁ hcf hgc.wf hgf.wf))
                (ExtSubtype.trans_ext hcv.of_empty_alpha (ExtSubtype.retarget_alpha_ext hsub
                  (AlphaRetarget.filterLe_le (hdr.lftAt hΓ hi (Variance.le_trans hp hqα)))))
                ((hcv.toCompatRec hD (hdr.wfInst' hgc.wf)).trans hce)
              · exact hguard.guardPre hpv
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).2.2.2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_closeE) (by lcv_closeE)
              · exact hdr.shared.wf.wfInst' hgp.wf
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).1 hp he
          (by lcv_closeE) (by lcv_closeE)) hwp,
        fun hp he hlv hlw => .resLoanLeft rfl hpc₀ hcf₀ hsub hce hguard ((ih hΓ hf).2.1 hp he
            (by lcv_closeE) (by lcv_closeE)) hwp, hpre⟩
  case resBorrowLeft =>
      intro Γ' Α₀ v w α β τp τf he hd hs ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .resBorrowLeft he hd hs
      subst he
      have hpre :
          (.covariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
            ExtSubtypeTF D Δ Γ' Α₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
            ExtSubtypeTF D Δ Γ' Α₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
            have hw := Value.WellFormed.resBorrow_iff.mp hf.wf
            have hmb : WfDeclTy D p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.variance hgp.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.wf, hgp.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty, hgp.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.lftScoped x hx
                  · exact hgp.lftScoped x hx,
                fun a ha => ha.mutBorrow_inv.elim (hgf.fnv a) (hgp.fnv a)⟩
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply ExtSubtypeTF.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hmb).2.2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_closeE) (by lcv_closeE)
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply ExtSubtypeTF.resBorrowLeft rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hqα))
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hmb).2.2.2 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_closeE) (by lcv_closeE)
        | var a => exact ⟨(hdr.varTrans hΓ hf d).2.2.1, (hdr.varTrans hΓ hf d).2.2.2⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨fun hp he hlv hlw => .resBorrowLeft rfl hd ((ih hΓ hf).1 hp he (by lcv_closeE) (by
          lcv_close)),
        fun hp he hlv hlw => .resBorrowLeft rfl hd ((ih hΓ hf).2.1 hp he (by lcv_closeE) (by
            lcv_close)), hpre⟩
  case resLoanRight =>
      intro Γ' Α₀ v w α β τp τc τf he hd hpc hcf hs hwp hwc ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .resLoanRight he hd hpc hcf hs hwp hwc
      subst he
      have hpost :
          (.covariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            ExtSubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Value.resLoan α τp τc β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            ExtSubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
        cases f with
        | resLoan γ gp gc δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
            have hml : WfDeclTy D p T_d (.mutLoan (some (.free (T_d.lifetimes[j]).name)) gf) :=
              ⟨.mutLoan (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.variance,
                Value.WellFormed.mutLoan_iff.mpr ⟨hgf.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  exact hx.elim (TypeDecl.freeLifetimes_binder hj x) (hgf.lftScoped x),
                fun a ha => hgf.fnv a ha.mutLoan_inv⟩
            have hw := Value.WellFormed.resLoan_iff.mp hf.wf
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply ExtSubtypeTF.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact (by first | exact hdr.shared.wf.compatSub₀ hw.1 hgp.wf hgc.wf | exact hdr.shared.wf.compatSub₁ hw.1 hgp.wf hgc.wf)
              · exact (by first | exact hdr.shared.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.wf hgf.wf | exact hdr.shared.wf.compatSub₁ (hw.1.symm.trans hw.2.1) hgc.wf hgf.wf)
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_closeE) (by lcv_closeE)
              · exact hdr.shared.wf.wfInst' hgp.wf
              · exact hdr.shared.wf.wfInst' hgc.wf
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply ExtSubtypeTF.resLoanRight rfl
              · exact .leDead hd (hdr.lftAt hΓ hi (Variance.le_trans hp hqα))
              · exact hdr.shared.wf.compatSub₀ hw.1 hgp.wf hgc.wf
              · exact hdr.shared.wf.compatSub₀ (hw.1.symm.trans hw.2.1) hgc.wf hgf.wf
              · simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                  (ih hΓ hml).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt])
                      (by lcv_closeE) (by lcv_closeE)
              · exact hdr.shared.wf.wfInst hgp.wf
              · exact hdr.shared.wf.wfInst hgc.wf
        | var a =>
            exact ⟨fun hp he hl hl' => (hdr.varTrans hΓ hf d).1 hp he hl hl',
              fun hp he hl hl' => (hdr.varTrans hΓ hf d).2.1 hp he hl hl'⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resLoanRight rfl hd hpc hcf ((ih hΓ hf).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)) hwp hwc,
        fun hp he hlv hlw => .resLoanRight rfl hd hpc hcf ((ih hΓ hf).2.2.2 hp he (by lcv_closeE) (by lcv_closeE)) hwp hwc⟩
  case resBorrowRight =>
      intro Γ' Α₀ v w α β τp τf he hs hwf ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .resBorrowRight he hs hwf
      subst he
      have hpost :
          (.covariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            v.Closed → (f.substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
            ExtSubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
          (.contravariant ≤ p → Value.resBorrow α τp β τf = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            v.Closed → (f.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
            ExtSubtypeTF D Δ Γ' Α₀ v (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) := by
        cases f with
        | resBorrow γ gp δ gf =>
            obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
            have hw := Value.WellFormed.resBorrow_iff.mp hf.wf
            have hmb : WfDeclTy D p T_d (.mutBorrow (some (.free (T_d.lifetimes[j]).name)) gf gp) :=
              ⟨.mutBorrow (α := some (T_d.lifetimes[j]).name) rfl (Or.inr ⟨j, hj, rfl, hqβ⟩) hgf.variance hgp.variance,
                Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1.symm, hgf.wf, hgp.wf, by simp⟩,
                by simp only [Value.noEmptyLifetime]; exact ⟨by simp, hgf.noEmpty, hgp.noEmpty⟩,
                fun x hx => by
                  simp only [Value.allLifetimes, Finset.mem_union] at hx
                  rcases hx with (hx | hx) | hx
                  · exact TypeDecl.freeLifetimes_binder hj x hx
                  · exact hgf.lftScoped x hx
                  · exact hgp.lftScoped x hx,
                fun a ha => ha.mutBorrow_inv.elim (hgf.fnv a) (hgp.fnv a)⟩
            constructor
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply ExtSubtypeTF.resBorrowRight rfl
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                (ih hΓ hmb).1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_closeE) (by lcv_closeE)
              exact hdr.shared.wf.wfInst' hgf.wf
            · intro hp he hlv hlw
              simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt] at he ⊢
              injection he
              subst_free
              apply ExtSubtypeTF.resBorrowRight rfl
              simpa only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, TypeDecl.substLftVar_bind, LftVar.monadLift_some] using
                (ih hΓ hmb).2.1 hp (by simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]) (by lcv_closeE) (by lcv_closeE)
              exact hdr.shared.wf.wfInst hgf.wf
        | var a =>
            exact ⟨fun hp he hl hl' => (hdr.varTrans hΓ hf d).1 hp he hl hl',
              fun hp he hl hl' => (hdr.varTrans hΓ hf d).2.1 hp he hl hl'⟩
        | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
      exact ⟨hpost.1, hpost.2,
        fun hp he hlv hlw => .resBorrowRight rfl ((ih hΓ hf).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)) hwf,
        fun hp he hlv hlw => .resBorrowRight rfl ((ih hΓ hf).2.2.2 hp he (by lcv_closeE) (by lcv_closeE)) hwf⟩
  case resLoan =>
      intro Γ' Α₀ v w α α' β β' τp τ'p τc τ'c τf τ'f
        he0 he1 hα hβ hp hc hff hwp ihp ihc ihf hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .resLoan he0 he1 hα hβ hp hc hff hwp
      subst he0; subst he1
      cases f with
      | resLoan γ gp gc δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgc, hgf⟩ := hf.resLoan_invTF
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_,
            fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_⟩
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hpol) hep (by lcv_closeE) (by lcv_closeE))
              ((ihc hΓ hgc).1 hpol hec (by lcv_closeE) (by lcv_closeE)) ((ihf hΓ hgf).1 hpol hef
                  (by lcv_closeE) (by lcv_closeE)) (hdr.shared.wf.wfInst' hgp.wf)
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hpol) hep (by lcv_closeE) (by lcv_closeE))
              ((ihc hΓ hgc).2.1 hpol hec (by lcv_closeE) (by lcv_closeE)) ((ihf hΓ hgf).2.1 hpol hef
                  (by lcv_closeE) (by lcv_closeE)) (hdr.shared.wf.wfInst hgp.wf)
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hpol) hep (by lcv_closeE) (by lcv_closeE))
              (((ihc hΓ hgc).2.2.1 hpol hec (by lcv_closeE) (by lcv_closeE)).retarget_alpha
                (AlphaRetarget.filterLe_le (ha ▸ hdr.lftAt hΓ hi (Variance.le_trans hpol hqα))))
              ((ihf hΓ hgf).2.2.1 hpol hef (by lcv_closeE) (by lcv_closeE)) hwp
          · injection he with ha hep hec hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resLoan rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans hpol hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans (Variance.reverse_le_reverse hpol) hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hpol) hep (by lcv_closeE) (by lcv_closeE))
              (((ihc hΓ hgc).2.2.2 hpol hec (by lcv_closeE) (by lcv_closeE)).retarget_alpha
                (AlphaRetarget.filterLe_le (ha ▸ hdr.lftAt hΓ hi (Variance.le_trans hpol hqα))))
              ((ihf hΓ hgf).2.2.2 hpol hef (by lcv_closeE) (by lcv_closeE)) hwp
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case resBorrow =>
      intro Γ' Α₀ v w α α' β β' τp τ'p τf τ'f
        he0 he1 hα hβ hp hff hwf ihp ihf hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .resBorrow he0 he1 hα hβ hp hff hwf
      subst he0; subst he1
      cases f with
      | resBorrow γ gp δ gf =>
          obtain ⟨i, hi, j, hj, rfl, rfl, hqα, hqβ, hgp, hgf⟩ := hf.resBorrow_invTF
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt]
          refine ⟨fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_,
            fun hpol he hlv hlw => ?_, fun hpol he hlv hlw => ?_⟩
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).1 hpol hep (by lcv_closeE) (by lcv_closeE))
              ((ihf hΓ hgf).2.2.2 (Variance.reverse_le_reverse hpol) hef (by lcv_closeE) (by lcv_closeE))
              (hdr.shared.wf.wfInst' hgf.wf)
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (ha ▸ hα) (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)))
              (.trans (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)) (hb ▸ hβ))
              ((ihp hΓ hgp).2.1 hpol hep (by lcv_closeE) (by lcv_closeE))
              ((ihf hΓ hgf).2.2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_closeE) (by lcv_closeE))
              (hdr.shared.wf.wfInst hgf.wf)
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              (((ihp hΓ hgp).2.2.1 hpol hep (by lcv_closeE) (by lcv_closeE)).retarget_alpha
                (AlphaRetarget.filterLe_le (hb ▸ hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ))))
              ((ihf hΓ hgf).2.1 (Variance.reverse_le_reverse hpol) hef (by lcv_closeE) (by lcv_closeE)) hwf
          · injection he with ha hep hb hef
            rw [LftVar.monadLift_inj] at ha hb
            exact .resBorrow rfl rfl
              (.trans (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hpol) hqα)) (ha ▸ hα))
              (.trans (hb ▸ hβ) (hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ)))
              (((ihp hΓ hgp).2.2.2 hpol hep (by lcv_closeE) (by lcv_closeE)).retarget_alpha
                (AlphaRetarget.filterLe_le (hb ▸ hdr.lftAt hΓ hj (Variance.le_trans hpol hqβ))))
              ((ihf hΓ hgf).1 (Variance.reverse_le_reverse hpol) hef (by lcv_closeE) (by lcv_closeE)) hwf
      | var a => exact hdr.varTrans hΓ hf d
      | _ => exact ⟨fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he,
          fun _ he => by simp [Value.substDecl] at he⟩
  case refl =>
      intro Γ' Α₀ v w he₀ hΓ p f hf
      subst he₀
      exact ⟨fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he hlv hlw => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha⟩
  case mutBorrow =>
      intro Γ' Α₀ v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur hwp ihp ihc hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .mutBorrow he0 he1 hle hprom hcur hwp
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
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcov hp) (by subst hβ; exact hle))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hp) hgpe (by lcv_closeE) (by lcv_closeE))
              ((ihc hΓ hg).1 hp hgce (by lcv_closeE) (by lcv_closeE)) (hdr.shared.wf.wfInst' hgp.wf)
          · injection he with hβ hgpe hgce
            rw [LftVar.monadLift_inj] at hβ
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (by subst hβ; exact hle))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_closeE) (by lcv_closeE))
              ((ihc hΓ hg).2.1 hp hgce (by lcv_closeE) (by lcv_closeE)) (hdr.shared.wf.wfInst hgp.wf)
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (by subst hα; exact hle) (hcov hp))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hp) hgpe (by lcv_closeE) (by lcv_closeE))
              (((ihc hΓ hg).2.2.1 hp hgce (by lcv_closeE) (by lcv_closeE)).retarget_alpha
                (AlphaRetarget.filterLe_le (hα ▸ hcov hp))) hwp
          · injection he with hα hgpe hgce
            rw [LftVar.monadLift_inj] at hα
            exact .mutBorrow rfl rfl (LftLe.trans (by subst hα; exact hle) (hcon hp))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hp) hgpe (by lcv_closeE) (by lcv_closeE))
              (((ihc hΓ hg).2.2.2 hp hgce (by lcv_closeE) (by lcv_closeE)).retarget_alpha
                (AlphaRetarget.filterLe_le (hα ▸ hcon hp))) hwp
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrBorrow =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hch hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .shrBorrow he0 he1 hch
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
          have hS := hdr.transportS hΓ hg
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            subst hβ hge
            exact .shrBorrow rfl rfl (hch.tail ⟨hcov hp, ((hS _).of_le hp).out_cov⟩)
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            subst hβ hge
            exact .shrBorrow rfl rfl (hch.tail ⟨hcon hp, ((hS _).of_le hp).out_contra⟩)
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            subst hα hge
            exact .shrBorrow rfl rfl (Relation.TransGen.head ⟨hcov hp, ((hS _).of_le hp).out_cov⟩ hch)
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            subst hα hge
            exact .shrBorrow rfl rfl
              (Relation.TransGen.head ⟨hcon hp, ((hS _).of_le hp).out_contra⟩ hch)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case mutLoan =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .mutLoan he0 he1 hle hs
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
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .mutLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hfwd hp))
                ((ih hΓ hg).1 hp hge (by lcv_closeE) (by lcv_closeE))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .mutLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hbwd hp))
                ((ih hΓ hg).2.1 hp hge (by lcv_closeE) (by lcv_closeE))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoan rfl rfl (LftLe.trans (hfwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.1 hp hge (by lcv_closeE) (by lcv_closeE))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoan rfl rfl (LftLe.trans (hbwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.2 hp hge (by lcv_closeE) (by lcv_closeE))
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrLoan =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .shrLoan he0 he1 hle hs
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
          simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some]
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hfwd hp))
              (((ih hΓ hg).1 hp hge (by lcv_closeE) (by lcv_closeE)).relax_insert (LftLe.trans (LftLe.refl hβ) (hfwd hp)))
          · injection he with hβ hge
            rw [LftVar.monadLift_inj] at hβ
            exact .shrLoan rfl rfl (LftLe.trans (by subst hβ; exact hle) (hbwd hp))
              (((ih hΓ hg).2.1 hp hge (by lcv_closeE) (by lcv_closeE)).relax_insert (LftLe.trans
                  (LftLe.refl hβ) (hbwd hp)))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoan rfl rfl (LftLe.trans (hfwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.1 hp hge (by lcv_closeE) (by lcv_closeE))
          · injection he with hα hge
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoan rfl rfl (LftLe.trans (hbwd hp) (by subst hα; exact hle))
                ((ih hΓ hg).2.2.2 hp hge (by lcv_closeE) (by lcv_closeE))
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
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .shrLoanSubsumed he0 he1 hmem hle hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).1 hp he (by
          lcv_close) (by lcv_closeE)),
        fun hp he hlv hlw => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).2.1 hp he (by lcv_closeE)
            (by lcv_closeE)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (by subst hα; exact hle))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_closeE) (by lcv_closeE))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (by subst hα; exact hle))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_closeE) (by lcv_closeE))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
  case box =>
      intro Γ' Α₀ v w τ τ' he0 he1 hs ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .box he0 he1 hs
      subst he0; subst he1
      cases f with
      | box g =>
          have hg := hf.box_inv
          simp only [Value.substDecl]
          exact ⟨fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).1 hp (by injection he) (by lcv_closeE)
              (by lcv_closeE)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.1 hp (by injection he) (by lcv_closeE)
                (by lcv_closeE)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.2.1 hp (by injection he) (by lcv_closeE) (by lcv_closeE)),
            fun hp he hlv hlw => .box rfl rfl ((ih hΓ hg).2.2.2 hp (by injection he) (by lcv_closeE) (by lcv_closeE))⟩
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case tuple =>
      intro Γ' Α₀ v w as bs he0 he1 hlen hss ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .tuple he0 he1 hlen hss
      subst he0; subst he1
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1 hp (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).2.1 hp (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.1 hp
              (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.2 hp
              (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case bot =>
      intro Γ' Α₀ v w τ τb he0 he1 hforget hcompat hwb hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .bot he0 he1 hforget hcompat hwb
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .bot rfl rfl
          (ExtForgettable.of_extSubtype hD (hdr.shared.wf.wfInst hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toExtSubtype
            (fun _ h => absurd h (Finset.notMem_empty _)) (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) ((hdr.compat hf.wf).symm)) hwb,
        fun hp he hlv hlw => .bot rfl rfl
          (ExtForgettable.of_extSubtype hD (hdr.shared.wf.wfInst' hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toExtSubtype
            (fun _ h => absurd h (Finset.notMem_empty _)) (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) (hdr.compat hf.wf)) hwb⟩
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_closeE) (by lcv_closeE)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans ((hdr.compatL (Value.WellFormed.bot_iff.mp hf.wf).toLayout).symm) (hg ▸ hcompat))
              (hdr.shared.wf.wfInst' (Value.WellFormed.bot_iff.mp hf.wf))
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans (hdr.compatL (Value.WellFormed.bot_iff.mp hf.wf).toLayout) (hg ▸ hcompat))
              (hdr.shared.wf.wfInst (Value.WellFormed.bot_iff.mp hf.wf))
        | _ => simp [Value.substDecl] at he
  case mutLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .mutLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_closeE)
          (by lcv_closeE)),
        fun hp he hlv hlw => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_closeE) (by
            lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_closeE) (by lcv_closeE))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_closeE) (by lcv_closeE))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
  case shrLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .shrLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he (by lcv_closeE)
          (by lcv_closeE)),
        fun hp he hlv hlw => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he (by lcv_closeE) (by
            lcv_close)), ?_, ?_⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ (by lcv_closeE) (by lcv_closeE))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ
            rw [LftVar.monadLift_inj] at hα
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (by subst hα; exact hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ (by lcv_closeE) (by lcv_closeE))
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
  case mutLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs hforget ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .mutLoanRight he0 he1 hs hforget
      subst he0; subst he1
      have hkill : Ctx.Le Γ (Γ'.kill α) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' α)
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hkill hf).2.2.1 hp he (by lcv_closeE) (by lcv_closeE))
          (ExtForgettable.of_extSubtype hD (hdr.shared.wf.wfInst hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toExtSubtype
            (fun _ h => absurd h (Finset.notMem_empty _)) (he ▸ hforget)),
        fun hp he hlv hlw => .mutLoanRight rfl rfl ((ih hkill hf).2.2.2 hp he (by lcv_closeE) (by lcv_closeE))
          (ExtForgettable.of_extSubtype hD (hdr.shared.wf.wfInst' hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toExtSubtype
            (fun _ h => absurd h (Finset.notMem_empty _)) (he ▸ hforget))⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ'
            rw [LftVar.monadLift_inj] at hα
            subst hα
            have hX := (ih hkill hg).1 hp hτ' (by lcv_closeE) (by lcv_closeE)
            exact .mutLoanRight rfl rfl
              (hX.mono hD (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
                (hX.toExtSubtype.wf_bwd hD (hdr.shared.wf.wfInst' hg.wf)))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα hτ'
            rw [LftVar.monadLift_inj] at hα
            subst hα
            have hX := (ih hkill hg).2.1 hp hτ' (by lcv_closeE) (by lcv_closeE)
            exact .mutLoanRight rfl rfl
              (hX.mono hD (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
                (hX.toExtSubtype.wf_bwd hD (hdr.shared.wf.wfInst hg.wf)))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
  case mutLoanSame =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .mutLoanSame he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)),
        fun hp he hlv hlw => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.2 hp he (by lcv_closeE) (by lcv_closeE))⟩
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).1 hp hτ' (by lcv_closeE) (by lcv_closeE))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).2.1 hp hτ' (by lcv_closeE) (by lcv_closeE))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
  case shrLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .shrLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he hlv hlw => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)),
        fun hp he hlv hlw => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.2 hp he (by lcv_closeE) (by lcv_closeE))⟩
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα' hτ'
            rw [LftVar.monadLift_inj] at hα'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).1 hp hτ' (by lcv_closeE) (by lcv_closeE)).relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · intro hp he hlv hlw
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, TypeDecl.substLftVar, TypeDecl.lftArg_map_ofOpt, LftVar.monadLift_some] at he ⊢
            injection he with hα' hτ'
            rw [LftVar.monadLift_inj] at hα'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).2.1 hp hτ' (by lcv_closeE) (by lcv_closeE)).relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
  case adt =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hlenb hlft hlenσ hsv hcall hwσ hwsσ ihv hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .adt he0 he1 hd hlenb hlft hlenσ hsv hcall hwσ hwsσ
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.wf).2.2
          obtain ⟨⟨U'_d, hdU', _, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hf.wf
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
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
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
                (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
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
                (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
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
                (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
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
                (by lcv_closeE) (by lcv_closeE)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case cons =>
      intro Γ' Α₀ v w U n σs σs' us us' he0 he1 hlenσ hcompat hlenu hus hwσ ihus hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w := .cons he0 he1 hlenσ hcompat hlenu hus hwσ
      subst he0; subst he1
      cases f with
      | cons U' n' gs ws =>
          obtain ⟨hfa, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst'
                  ((Value.WellFormed.cons_iff.mp hf.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hg hw
            subst hU; subst hn; subst hg; subst hw
            refine .cons rfl rfl (by simpa only [List.length_map] using hlenσ) ?_
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst
                  ((Value.WellFormed.cons_iff.mp hf.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl] at he ⊢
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
                (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl] at he ⊢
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
                (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case consAdt =>
      intro Γ' Α₀ v w U U_d n bs' σs σs' us tf he0 he1 hd hlenb hlenσ hcompat hwf hn hex htf hlenu
        hus ihus hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w :=
        .consAdt he0 he1 hd hlenb hlenσ hcompat hwf hn hex htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he
          hlv hlw => ?_⟩
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl_nil hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs []).length := by
              rw [hlenu, ← htf, List.length_map]
            have hcw := hdr.consAdtArgs hD hΓ hf hd true hp hwf
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hcw hn hex
              (TypeDecl.fieldTypes_substDecl_nil hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              simp only [List.getElem_map]
              refine (ihus k hk hΓ (WfDeclTy.fieldType hD hd hf hex (by omega))).1 hp ?_
                (by lcv_closeE) (by lcv_closeE)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl_nil hD hd (n := n) hgl).symm] at htf
            have hlenf : us.length = (U_d.fieldTypes n cs gs []).length := by
              rw [hlenu, ← htf, List.length_map]
            have hcw := hdr.consAdtArgs hD hΓ hf hd false hp hwf
            refine .consAdt rfl rfl hd
              (by simpa only [List.length_map] using hlenb)
              (by simpa only [List.length_map] using hlenσ) ?_ hcw hn hex
              (TypeDecl.fieldTypes_substDecl_nil hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              simp only [List.getElem_map]
              refine (ihus k hk hΓ (WfDeclTy.fieldType hD hd hf hex (by omega))).2.1 hp ?_
                (by lcv_closeE) (by lcv_closeE)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hwf hn hex htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).trans hprev
            · intro k hk
              have htfl : Values.LCv [] tf := by
                rw [← htf]
                refine Values.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_closeE) k' hk'
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
                (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            refine .consAdt rfl rfl hd hlenb
              (by simpa only [List.length_map] using hlenσ) ?_ hwf hn hex htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compatL (hfa _ (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              have htfl : Values.LCv [] tf := by
                rw [← htf]
                refine Values.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_closeE) k' hk'
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
                (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
  case adtStruct =>
      intro Γ' Α₀ v w U U_d bs σs σs' us tf he0 he1 hd hlenb hcl hex hlenσ hcompat htf hlenu hus
        hws hws' ihus hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w :=
        .adtStruct he0 he1 hd hlenb hcl hex hlenσ hcompat htf hlenu hus hws hws'
      subst he0; subst he1
      refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he
          hlv hlw => ?_⟩
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            have hlenU : U_d.typeVars.length = σs.length := by
              obtain ⟨-, ⟨U₀, hd₀, hl₀, -⟩, -⟩ := Value.WellFormed.cons_iff.mp hf.wf
              obtain rfl := hd.unique hd₀
              simp only [List.length_map] at hlenσ
              omega
            refine .adtStruct rfl rfl hd hlenb hcl hex
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              hws
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst'
                  ((Value.WellFormed.cons_iff.mp hf.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              have htfl : Values.LCv [] tf := by
                rw [← htf]
                refine Values.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_closeE) k' hk'
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).1 hp
                (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hg hw
            subst hU; subst hn'; subst hg; subst hw
            have hlenU : U_d.typeVars.length = σs.length := by
              obtain ⟨-, ⟨U₀, hd₀, hl₀, -⟩, -⟩ := Value.WellFormed.cons_iff.mp hf.wf
              obtain rfl := hd.unique hd₀
              simp only [List.length_map] at hlenσ
              omega
            refine .adtStruct rfl rfl hd hlenb hcl hex
              (by simpa only [List.length_map] using hlenσ) ?_ htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
              hws
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst
                  ((Value.WellFormed.cons_iff.mp hf.wf).1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compatL (hfa _ (List.getElem_mem (by
                simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              have htfl : Values.LCv [] tf := by
                rw [← htf]
                refine Values.LCv_iff.mpr fun x hx => ?_
                obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hx
                exact TypeDecl.fieldTypes_LCv hD hd (by lcv_closeE) k' hk'
              simp only [List.getElem_map]
              exact (ihus k hk hΓ (hfw k (by
                simp only [List.length_map] at hlenu; omega))).2.1 hp
                (by simp only [List.getElem_map]) (by lcv_closeE) (by lcv_closeE)
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs []).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl hex
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst
                  ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
              hws'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
                (WfDeclTy.fieldType hD hd hf hex hk)).2.2.1 hp ?_
                (by lcv_closeE) (by lcv_closeE)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
              (Value.WellFormed.adt_iff.mp hf.wf).2.2
            simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl).symm] at htf
            have hlenf : (U_d.fieldTypes 0 cs gs []).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd
              (by simpa only [List.length_map] using hlenb) hcl hex
              (by simpa only [List.length_map] using hlenσ) ?_
              (TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst'
                  ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
              hws'
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              simp only [List.length_map] at hk
              simp only [List.getElem_map]
              refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
                (WfDeclTy.fieldType hD hd hf hex hk)).2.2.2 hp ?_
                (by lcv_closeE) (by lcv_closeE)
              simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he (by lcv_closeE) (by lcv_closeE)
        | _ => simp [Value.substDecl] at he
  case adtStructAdt =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hone hex hlenb hlenb' hlenσ hcompat hwf
        hus hws₀ ihus hΓ p f hf
      have d : ExtSubtypeTF D Δ Γ' Α₀ v w :=
        .adtStructAdt he0 he1 hd hone hex hlenb hlenb' hlenσ hcompat hwf hus hws₀
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨cs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed
            (Value.WellFormed.adt_iff.mp hf.wf).2.2
          refine ⟨fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp he hlv hlw => ?_, fun hp
              he hlv hlw => ?_⟩
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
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
            refine .adtStructAdt rfl rfl hd hone hex hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ hcw ?_ hws₀
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega))))
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs []).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hk hΓ (WfDeclTy.fieldType hD hd hf hex hkf)).1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) [])[k]'(by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs [])[k]).substDecl T_d (αs.map LftVar.ofOpt) τs := by
                simp only [← TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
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
            refine .adtStructAdt rfl rfl hd hone hex hlenb
              (by simpa only [List.length_map] using hlenb')
              (by simpa only [List.length_map] using hlenσ) ?_ hcw ?_ hws₀
            · intro j hj
              have hprev := hcompat j hj
              simp only [List.getElem_map] at hprev ⊢
              exact hprev.trans (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem (by simp only [List.length_map] at hlenσ; omega)))).symm
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs []).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hk hΓ (WfDeclTy.fieldType hD hd hf hex hkf)).2.1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')) [])[k]'(by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk) =
                  ((U_d.fieldTypes 0 cs gs [])[k]).substDecl T_d (αs'.map LftVar.ofOpt) τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone hex
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ hwf ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst
                  ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs []).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')) []).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hki hΓ (WfDeclTy.fieldType hD hd hf hex hkf)).2.2.1 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs')))
                  (gs.map (Value.substDecl T_d (αs'.map LftVar.ofOpt) τs')) [])[k] =
                  ((U_d.fieldTypes 0 cs gs [])[k]).substDecl T_d (αs'.map LftVar.ofOpt) τs' := by
                simp only [← TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_closeE) (by lcv_closeE)
          · simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at he ⊢
            injection he with hU hb hg
            rw [LftVar.map_ofOpt_inj] at hb
            subst hU; subst hb; subst hg
            have hgl : U_d.typeVars.length ≤ gs.length :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            refine .adtStructAdt rfl rfl hd hone hex
              (by simpa only [List.length_map] using hlenb) hlenb'
              (by simpa only [List.length_map] using hlenσ) ?_ hwf ?_
              (fun j (hj : j < _) => by
                simp only [List.getElem_map]
                exact hdr.shared.wf.wfInst'
                  ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _ (List.getElem_mem (by simpa using hj))))
            · intro j hj
              simp only [List.length_map] at hj
              have hprev := hcompat j (by simpa only [List.length_map] using hj)
              simp only [List.getElem_map] at hprev ⊢
              exact (hdr.compat ((Value.WellFormed.adt_iff.mp hf.wf).2.1 _
                (List.getElem_mem hj))).symm.trans hprev
            · intro k hk
              have hkf : k < (U_d.fieldTypes 0 cs gs []).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hki : k < (U_d.fieldTypes 0
                  (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) []).length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hfield := (ihus k hki hΓ (WfDeclTy.fieldType hD hd hf hex hkf)).2.2.2 hp
              have heq : (U_d.fieldTypes 0 (cs.map (fun b => b.bind (T_d.lftArg αs)))
                  (gs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) [])[k] =
                  ((U_d.fieldTypes 0 cs gs [])[k]).substDecl T_d (αs.map LftVar.ofOpt) τs := by
                simp only [← TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl,
                  List.getElem_map]
              simpa only [← TypeDecl.fieldTypes_substDecl_nil hD hd (n := 0) hgl,
                List.getElem_map] using hfield heq (by lcv_closeE) (by lcv_closeE)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case covariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he hlv hlw => .covariant ((ih hΓ hf).1 hp he (by lcv_closeE) (by lcv_closeE)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.1 hp he (by lcv_closeE) (by lcv_closeE)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)),
        fun hp he hlv hlw => .covariant ((ih hΓ hf).2.2.2 hp he (by lcv_closeE) (by lcv_closeE))⟩
  case contravariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.2.2 hp he (by lcv_closeE) (by
          lcv_close)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.2.1 hp he (by lcv_closeE) (by lcv_closeE)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).2.1 hp he (by lcv_closeE) (by lcv_closeE)),
        fun hp he hlv hlw => .contravariant ((ih hΓ hf).1 hp he (by lcv_closeE) (by lcv_closeE))⟩
  case invariant =>
      intro Γ' a b _ _ ih₀ ih₁ hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      exact ⟨fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).1 (hco hp) he (by lcv_closeE)
          (by lcv_closeE)) ((ih₁ hΓ hf).2.2.2 (hco hp) he (by lcv_closeE) (by lcv_closeE)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.1 (hco hp) he (by lcv_closeE) (by lcv_closeE))
            ((ih₁ hΓ hf).2.2.1 (hco hp) he (by lcv_closeE) (by lcv_closeE)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.2.1 (hco hp) he (by lcv_closeE)
            (by lcv_closeE)) ((ih₁ hΓ hf).2.1 (hco hp) he (by lcv_closeE) (by lcv_closeE)),
        fun hp he hlv hlw => .invariant ((ih₀ hΓ hf).2.2.2 (hco hp) he (by lcv_closeE)
            (by lcv_closeE)) ((ih₁ hΓ hf).1 (hco hp) he (by lcv_closeE) (by lcv_closeE))⟩

/-- Indexed well-formedness of a list, as membership well-formedness. -/
private theorem Values.wf_of_getElem {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value}
    (h : ∀ j (hj : j < τs.length), Value.WellFormed D Δ τs[j]) :
    ∀ v ∈ τs, v.WellFormed D Δ := fun v hv => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact h j hj

/- The distinguished height bounds the derivation whose two-sided cut property
   is being proved. Partners are unrestricted only in the induction hypothesis
   for strictly smaller distinguished heights. -/
private def ExtTFHeightComposable (D : DeclCtx) (Δ : TyVarCtx) (n : Nat) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {a b : Value},
    ExtSubtypeTFHeight D Δ n Γ Α a b →
    (a.WellFormedL D Δ → ∀ {c : Value}, a.Closed → c.Closed →
      ExtSubtypeTF D Δ Γ Α b c →
      ExtSubtypeTF D Δ Γ Α a c) ∧
    (b.WellFormedL D Δ → ∀ {c : Value}, c.Closed → b.Closed →
      ExtSubtypeTF D Δ Γ Α c a →
      ExtSubtypeTF D Δ Γ Α c b)

private theorem ExtSubtypeVTFHeight.comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, ExtTFHeightComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : ExtSubtypeVTFHeight D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) :
    ExtSubtypeVTF.Comp D Δ Γ q a b := by
  have hW : ∀ {x y : Value} {Γ₀ : LftCtx} {Α₀ : LftSet} {k' : Nat}
      (_ : ExtSubtypeTFHeight D Δ k' Γ₀ Α₀ x y), x.WellFormedL D Δ → (x.Closed ∨ y.Closed) →
      x.WellFormed D Δ := fun g hL hc =>
    Value.WellFormed.iff_closed_L.mpr ⟨hc.elim id (fun h => (g.erase.closed_iff hD).mpr h), hL⟩
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hla hlz hbz
      exact (ih _ (by omega) ((h.monoH hD hΓ (hW h hwa (Or.inl hla))).retarget AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w hΓ hlw hlb hwa'
      exact (ih _ (by omega) ((h.monoH hD hΓ (hW h hwa (Or.inr hlb))).retarget AlphaRetarget.empty)).2 hwb hlw hlb hwa'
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
      exact (ih _ (by omega) ((h.monoH hD hΓ (hW h hwb (Or.inl hlb))).retarget AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w hΓ hlw hla hwb'
      exact (ih _ (by omega) ((h.monoH hD hΓ (hW h hwb (Or.inr hla))).retarget AlphaRetarget.empty)).2 hwa hlw hla hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hla hlz hbz
      exact (ih _ (by omega) ((h.monoH hD hΓ (hW h hwa (Or.inl hla))).retarget AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w hΓ hlw hlb hwa'
      exact (ih _ (by omega) ((h.monoH hD hΓ (hW h hwa (Or.inr hlb))).retarget AlphaRetarget.empty)).2 hwb hlw hlb hwa'
    · intro hq Γ' Α z hΓ hlb hlz haz
      exact (ih _ (by omega) ((h'.monoH hD hΓ (hW h' hwb (Or.inl hlb))).retarget AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w hΓ hlw hla hwb'
      exact (ih _ (by omega) ((h'.monoH hD hΓ (hW h' hwb (Or.inr hla))).retarget AlphaRetarget.empty)).2 hwa hlw hla hwb'

private theorem ExtSubtypeVTFHeight.erase {D : DeclCtx} {Δ : TyVarCtx}
    {n : Nat} {Γ : LftCtx} {p : Variance} {a b : Value}
    (h : ExtSubtypeVTFHeight D Δ n Γ p a b) : ExtSubtypeVTF D Δ Γ p a b := by
  cases h with
  | covariant h => exact .covariant h.erase
  | contravariant h => exact .contravariant h.erase
  | invariant h h' => exact .invariant h.erase h'.erase

private theorem ExtSubtypeVTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : ExtSubtypeVTF D Δ Γ p a b)
    (hD : D.WellFormed) (hw : a.WellFormedL D Δ) (hc : a.Closed := by lcv_closeE) :
    Compat D a b := by
  cases h with
  | covariant h => exact h.toCompat hD hw
  | contravariant h => exact (h.toCompat_target hD hw).symm
  | invariant h h' => exact h.toCompat hD hw

private theorem ExtSubtypeTF.adt_args_wf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (_hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), ExtSubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (_hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_closeE) :
    SubstWfOk D T_d Δ τs τs' := by
  obtain ⟨⟨T₀, hd₀, _, hn₀⟩, ha⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  have hcτ : ∀ v ∈ τs, v.Closed := Values.LC_iff.mp hc.2
  have hcτ' : ∀ v ∈ τs', v.Closed := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj0 : j < τs.length := by omega
    have hcj := hcτ _ (List.getElem_mem hj0)
    have hs := (ht j hj0).toExtSubtypeV
    generalize T_d.tyVarVariance j = p at hs
    cases hs with
    | covariant h => exact (h.closed_iff hD).mp hcj
    | contravariant h => exact (h.closed_iff hD).mpr hcj
    | invariant h _ => exact (h.closed_iff hD).mp hcj
  have hb : ∀ v ∈ τs', v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj0 : j < τs.length := by omega
    have hs := (ht j hj0).toExtSubtypeV
    have hcj := hcτ _ (List.getElem_mem hj0)
    have hcj' := hcτ' _ (List.getElem_mem hj)
    have haj := ha _ (List.getElem_mem hj0)
    generalize T_d.tyVarVariance j = p at hs
    cases hs with
    | covariant h => exact (h.wellFormedL_iff hD hcj).mp haj
    | contravariant h => exact (h.wellFormedL_iff hD hcj').mpr haj
    | invariant h _ => exact (h.wellFormedL_iff hD hcj).mp haj
  exact ⟨hD, hn₀, by omega, ha, hb, ExtSubtypeVTF.map_shape hlenτ ht, hcτ, hcτ'⟩

private theorem ExtSubtypeTF.adt_fields {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), ExtSubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ)
    (i k : Nat) (hex : T_d.ctorExists i = []) (hk : k < (T_d.fieldTypes i αs τs []).length)
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_closeE) :
    ExtSubtypeTF D Δ Γ Α (T_d.fieldTypes i αs τs [])[k]
      ((T_d.fieldTypes i αs' τs' [])[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) :=
  (TypeDecl.fieldTypes_subtypeTF (hD.consistent hd) (hD.wfVarianceCond hd)
    (hD.wellFormedCtors hd) (hD.wfCallable hd) hex
    (ExtSubtypeTF.adt_args_wf hD hd hw hlenα hα hlenτ ht hcall)
    hlenα hα hlenτ ht hcall hwτ hwτ' k hk).of_empty_alpha

private theorem ExtSubstHdrTF.of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, ExtTFHeightComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeVTFHeight D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ)
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_closeE) :
    ExtSubstHdrTF D Δ Γ T_d αs αs' τs τs' := by
  have ht : ∀ j (hj : j < τs.length),
      ExtSubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).erase
  have hok := ExtSubtypeTF.adt_args_wf hD hd hw hlenα hα hlenτ ht hcall
  have hc : ∀ j (hj : j < τs.length),
      ExtSubtypeVTF.Comp D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).comp_of_smaller hD ih hk
      (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  have shared : ExtSubstHdrS D Δ Γ T_d αs αs' τs τs' :=
    ⟨⟨hok, hwτ, hwτ', (hD.consistent hd).2.2.2.2.2.2.1⟩,
      TypeDecl.lftArg_bridge (hD.consistent hd).2.2.2.2.2.1 hlenα hα,
      fun j hj hc Γ' hΓ => (TypeDecl.tyArg_bridgeAtM (hD.consistent hd).2.2.2.2.2.2.1 hlenτ
        (fun _ => .fnptr) hj (fun hlt => hcall j hlt hc)).ctxLe_fnptr hΓ⟩
  exact ExtSubstHdrTF.ofPositional (hD.consistent hd).2.2.2.2.2.2.1 shared hlenτ ht
    (fun j hj hq Γ' Α w hΓ hlw hlb h => (hc j hj).2.1 hq hΓ hlw hlb h)
    (fun j hj hq Γ' Α w hΓ hlw hla h => (hc j hj).2.2.2 hq hΓ hlw hla h)
    (fun j hj => (hc j hj).1) (fun j hj => (hc j hj).2.2.1)

private theorem ExtSubtypeTF.adt_comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, ExtTFHeightComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeVTFHeight D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ExtSubtypeVTF.Comp D Δ Γ .covariant (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
  obtain ⟨⟨T₀, hd₀, hnα, hnτ⟩, _⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  simp only [List.length_map] at hnα
  have hf := TypeDecl.headerTemplate_wf hd
  have he₀ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.2.2.1 (hD.consistent hd).2.2.2.2.2.2.1 hnα.symm hnτ.symm
  have hnα' : αs'.length = T_d.lifetimes.length := by omega
  have hnτ' : τs'.length = T_d.typeVars.length := by omega
  have he₁ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.2.2.1 (hD.consistent hd).2.2.2.2.2.2.1 hnα' hnτ'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' Α z hΓ hla hlz hz
    have hdr := ExtSubstHdrTF.of_smaller hD ih hk hd hw hlenα hα hlenτ hτ hcall hwτ hwτ'
    have ht := (hz.substDeclTrans hD hdr hΓ hf).2.2.1 Variance.le_refl he₁.symm
      (by rw [he₀]; exact hla) hlz
    simpa only [he₀] using ht
  · intro hq Γ' Α w hΓ hlw hlb hw'
    have hdr := ExtSubstHdrTF.of_smaller hD ih hk hd hw hlenα hα hlenτ hτ hcall hwτ hwτ'
      ((hw'.closed_iff hD).mp hlw)
    have ht := (hw'.substDeclTrans hD hdr hΓ hf).1 Variance.le_refl he₀.symm hlw
      (by rw [he₁]; exact hlb)
    simpa only [he₁] using ht
  · intro hq
    exfalso
    exact Variance.contravariant_not_le_covariant hq
  · intro hq
    exfalso
    exact Variance.contravariant_not_le_covariant hq

/- Focus selects the original certificate whose height is primary. The `small`
   callbacks compose a strictly smaller distinguished certificate with any
   finite partner. A manufactured field transport may therefore enlarge only
   the secondary component. Swapping mutable promises also flips focus.
   Ordinary wrapper commutations decrease one input and preserve the other.
   The Bot and MutableLoan-Right cases read forgettability backwards
   (`ExtForgettable.of_extSubtype`). -/
set_option maxHeartbeats 2000000 in
private theorem ExtSubtypeTFHeight.cut {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {n m : Nat} {Γ : LftCtx} {Α : LftSet} {a b c : Value}
    (h₀ : ExtSubtypeTFHeight D Δ n Γ Α a b) (h₁ : ExtSubtypeTFHeight D Δ m Γ Α b c)
    (hw : a.WellFormedL D Δ) (focus : Bool)
    (hlA : a.Closed := by lcv_closeE) (hlC : c.Closed := by lcv_closeE) :
    ExtSubtypeTF D Δ Γ Α a c := by
  have hlB : b.Closed := (h₀.erase.closed_iff hD).mp hlA
  have hWa : a.WellFormed D Δ := Value.WellFormed.iff_closed_L.mpr ⟨hlA, hw⟩
  have hWb : b.WellFormed D Δ :=
    Value.WellFormed.iff_closed_L.mpr ⟨hlB, (h₀.erase.wellFormedL_iff hD hlA).mp hw⟩
  have small : ∀ k < (if focus then n else m), ExtTFHeightComposable D Δ k := by
    intro k hk Γ' Α' x y hx
    constructor
    · intro hwx z hlx hlz hyz
      obtain ⟨r, hz⟩ := hyz.hasHeight
      exact ExtSubtypeTFHeight.cut hD hx hz hwx true hlx hlz
    · intro hwy z hlz hly hzx
      obtain ⟨r, hz⟩ := hzx.hasHeight
      have hlx := (hzx.closed_iff hD).mp hlz
      have hwx := (hx.erase.wellFormedL_iff hD hlx).mpr hwy
      have hwz := (hzx.wellFormedL_iff hD hlz).mpr hwx
      exact ExtSubtypeTFHeight.cut hD hz hx hwz false hlz hly
  have hright := h₁
  cases h₁ with
  | symbolicLeft he h =>
      subst he
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he₁ g =>
          cases he₁
          exact .symbolicLeft he₀ (ExtSubtypeTFHeight.cut hD g h (by simp) focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he₁ hm hl g =>
          subst he₀; subst he₁
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | symbolicElim he₀ he₁ =>
      subst he₀; subst he₁
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he₁ g =>
          cases he₁
          exact .symbolicLeft he₀ g.erase
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he₁ hd g =>
          subst he₀; subst he₁
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he₁ hm hl g =>
          subst he₀; subst he₁
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | symbolicSubtype he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | symbolicSubtype he₀ he g =>
          cases he
          exact .symbolicSubtype he₀ he₁ (ExtSubtypeTFHeight.cut hD g h (by simp) focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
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
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | symbolicSubtype _ he | ifThenElse _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | ifThenElse he₀ he₁ h₀' h₁' =>
      subst he₀
      cases h₀ with
      | refl he => subst he; exact hright.erase
      | ifThenElse he₀ he g₀ g₁ =>
          cases he
          subst he₀
          have hr := Value.WellFormedL.ifThenElse_iff.mp hw
          exact .ifThenElse rfl he₁
            (ExtSubtypeTFHeight.cut hD g₀ h₀' hr.2.1 focus)
            (ExtSubtypeTFHeight.cut hD g₁ h₁' hr.2.2 focus)
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | resLoanLeft he hp hc hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hp hc hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resBorrow _ he | resLoanRight he | resBorrowRight he
      | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he | mutLoanSame _ he | shrLoanRight _ he | adt _ he
      | cons _ he | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resLoanRight he hd hpc hcf g hwp hwc =>
      exact .resLoanRight he hd hpc hcf (ExtSubtypeTFHeight.cut hD h₀ g hw focus) hwp hwc
  | resBorrowRight he g hwf =>
      exact .resBorrowRight he (ExtSubtypeTFHeight.cut hD h₀ g hw focus) hwf
  | resLoanLeft he hpc₀ hcf₀ hsub hce hguard h =>
      subst he
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he hα hβ gp gc gf hwpb =>
          injection he
          subst_free
          have hr := Value.WellFormedL.resLoan_iff.mp hw
          have gc' := gc.erase.toExtSubtype
          refine .resLoanLeft rfl hr.1 (hr.1.symm.trans hr.2.1)
            (ExtSubtype.trans_ext gc' (ExtSubtype.retarget_alpha_ext hsub (AlphaRetarget.filterLe_le hα)))
            ((gc'.toCompatRec hD hr.2.2.2.1).trans hce) (hguard.guardPre gp.erase.toExtSubtype)
            (ExtSubtypeTFHeight.cut hD (.mutLoan rfl rfl hβ gf) h
              (Value.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2) focus)
            (gp.erase.toExtSubtype.wf_fwd hD hwpb)
      | resLoanRight he hd hpc hcf g =>
          injection he
          subst_free
          exact ExtSubtypeTFHeight.cut hD g h hw focus
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resBorrowLeft he hd h =>
      subst he
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he hα hβ gp gf hwfb =>
          injection he
          subst_free
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl (LftDead.leDead hd hα)
            (ExtSubtypeTFHeight.cut hD
              (.mutBorrow rfl rfl hβ gf gp hwfb) h
              (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | resBorrowRight he g =>
          injection he
          subst_free
          exact ExtSubtypeTFHeight.cut hD g h hw focus
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resLoan he₀ he₁ hα hβ hp hc hf hwpc =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have hfinal := (hright.erase.wellFormedL_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resLoan he₀ he gα gβ gp gc gf =>
          injection he
          subst_free
          have hr := Value.WellFormedL.resLoan_iff.mp hw
          have hz := Value.WellFormedL.resLoan_iff.mp hfinal
          exact .resLoan rfl rfl (.trans hα gα) (.trans gβ hβ)
            (ExtSubtypeTFHeight.cut hD hp gp hz.2.2.1 (!focus))
            (ExtSubtypeTFHeight.cut hD gc (hc.retarget (AlphaRetarget.filterLe_le gα))
              hr.2.2.2.1 focus)
            (ExtSubtypeTFHeight.cut hD gf hf hr.2.2.2.2 focus) hwpc
      | resLoanRight he hd hpc hcf g _ hwcb =>
          injection he
          subst_free
          have hz := Value.WellFormedL.resLoan_iff.mp hfinal
          exact .resLoanRight rfl (LftDead.leDead hd hα) hz.1 (hz.1.symm.trans hz.2.1)
            (ExtSubtypeTFHeight.cut hD g (.mutLoan rfl rfl hβ hf) hw focus) hwpc
            (hc.erase.toExtSubtype.wf_fwd hD hwcb)
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resBorrow _ he | resBorrowRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | resBorrow he₀ he₁ hα hβ hp hf hwfc =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have hfinal := (hright.erase.wellFormedL_iff hD).mp hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | refl he => subst he; exact hright.erase
      | resBorrow he₀ he gα gβ gp gf =>
          injection he
          subst_free
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          have hz := Value.WellFormedL.resBorrow_iff.mp hfinal
          exact .resBorrow rfl rfl (.trans gα hα) (.trans hβ gβ)
            (ExtSubtypeTFHeight.cut hD gp (hp.retarget (AlphaRetarget.filterLe_le gβ)) hr.2.1 focus)
            (ExtSubtypeTFHeight.cut hD hf gf hz.2.2 (!focus)) hwfc
      | resBorrowRight he g _ =>
          injection he
          subst_free
          exact .resBorrowRight rfl
            (ExtSubtypeTFHeight.cut hD g (.mutBorrow rfl rfl hβ hf hp hwfc) hw focus) hwfc
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutBorrow _ he | shrBorrow _ he | mutLoan _ he | shrLoan _ he
      | resLoan _ he | resLoanRight he | box _ he | tuple _ he | bot _ he
      | mutLoanRight _ he
      | mutLoanSame _ he | shrLoanRight _ he | adt _ he | cons _ he
      | consAdt _ he | adtStruct _ he | adtStructAdt _ he | fnPtr _ he => cases he
  | refl he =>
      subst he
      exact h₀.erase
  | mutBorrow he₀ he₁ hle hp hc hwpc =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      have right : ExtSubtypeTF D Δ Γ Α b c := .mutBorrow he₀ he₁ hle hp.erase hc.erase hwpc
      have hfinal := (right.wellFormedL_iff hD).mp hmid
      have hcompat := right.toCompat hD hmid
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow he₀ he hl gp gc =>
          injection he
          subst_free
          exact .mutBorrow rfl rfl (LftLe.trans hle hl)
            (ExtSubtypeTFHeight.cut hD hp gp (Value.WellFormedL.mutBorrow_iff.mp hfinal).2.1 (!focus))
            (ExtSubtypeTFHeight.cut hD gc (hc.retarget (AlphaRetarget.filterLe_le hl))
              (Value.WellFormedL.mutBorrow_iff.mp hw).2.2 focus) hwpc
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc hwpc)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc hwpc)
              (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g (.mutBorrow rfl he₁ hle hp hc hwpc)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrBorrow he₀ he₁ hs =>
      have right : ExtSubtypeTF D Δ Γ Α b c := .shrBorrow he₀ he₁ hs
      have hcompat := right.toCompat hD ((h₀.erase.wellFormedL_iff hD).mp hw)
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact right
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow he₀ he g =>
          injection he
          subst_free
          exact .shrBorrow rfl rfl (Relation.TransGen.trans g hs)
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright
              (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | mutLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan he₀ he hl g =>
          injection he
          subst_free
          exact .mutLoan rfl rfl (LftLe.trans hl hle)
            (ExtSubtypeTFHeight.cut hD g h (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight he₀ he g hf =>
          injection he
          subst_free
          exact .mutLoanRight rfl rfl
            (ExtSubtypeTFHeight.cut hD
              (g.monoH hD (Ctx.Le.kill_le hle) hWa)
              (h.monoH hD (Ctx.Le.kill_self Γ _) (Value.WellFormed.mutLoan_iff.mp hWb).1)
              hw focus) hf
      | mutLoanSame he₀ he g =>
          injection he
          subst_free
          exact .mutLoanSame rfl rfl (ExtSubtypeTFHeight.cut hD g h hw focus)
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoan he₀ he₁ hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoan rfl he₁ hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          injection he
          subst_free
          exact .shrLoan rfl rfl (LftLe.trans hl hle)
            (ExtSubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (AlphaRetarget.same.insert_le hle))
              h (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          injection he
          subst_free
          exact .shrLoanRight rfl rfl
            (ExtSubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (AlphaRetarget.same.insert_le hle))
              h hw focus)
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoanSubsumed he₀ he₁ hm hle h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanSubsumed rfl he₁ hm hle h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          injection he
          subst_free
          exact .shrLoanSubsumed rfl rfl hm (LftLe.trans hl hle)
            (ExtSubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (AlphaRetarget.same.insert_head (Or.inr ⟨_, hm, hle⟩)))
              h (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm' hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm' hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          injection he
          subst_free
          exact ExtSubtypeTFHeight.cut hD
            (g.transport (Nat.le_refl _) (AlphaRetarget.same.insert_head (Or.inr ⟨_, hm, hle⟩)))
            h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | box he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .box rfl he₁ h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hle g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hle
            (ExtSubtypeTFHeight.cut hD g (.box rfl he₁ h)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box he₀ he g =>
          cases he
          subst he₀
          exact .box rfl he₁
            (ExtSubtypeTFHeight.cut hD g h (Value.WellFormedL.box_iff.mp hw) focus)
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g (.box rfl he₁ h)
              (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g (.box rfl he₁ h)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | tuple he₀ he₁ hlen h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .tuple rfl he₁ hlen (fun i hi => (h i hi).erase)
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple he₀ he hn g =>
          cases he
          subst he₀
          exact .tuple rfl he₁ (hn.trans hlen) (fun i hi =>
            ExtSubtypeTFHeight.cut hD (g i hi) (h i (by omega))
              (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi)) focus)
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g (.tuple rfl he₁ hlen h)
              (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | fnPtr he₀ he₁ h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hsub hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hsub hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .fnPtr rfl he₁ h
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hle g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hle
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr he₀ he h' =>
          cases he
          subst he₀
          exact .fnPtr rfl he₁ (ExtSubtype.trans_ext h' h)
  | bot he₀ he₁ hf hc hwb =>
      subst he₀
      exact .bot rfl he₁ (ExtForgettable.of_extSubtype hD hWa h₀.erase.toExtSubtype
          (fun β hβ => Or.inr (Or.inr ⟨β, hβ, LftLe.refl rfl⟩)) hf)
        (hc.trans (h₀.erase.toCompat hD hw).symm) hwb
  | mutLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .mutLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan he₀ he hl g =>
          injection he
          subst_free
          exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hd hl)
            (ExtSubtypeTFHeight.cut hD g h (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight he₀ he g hf =>
          injection he
          subst_free
          exact ExtSubtypeTFHeight.cut hD
            (g.monoH hD (Ctx.Le.kill_dead hd) hWa) h hw focus
      | mutLoanSame he₀ he g =>
          injection he
          subst_free
          exact ExtSubtypeTFHeight.cut hD g h hw focus
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | shrLoanDeadLeft he₀ he₁ hd h =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact .shrLoanDeadLeft rfl he₁ hd h.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan he₀ he hl g =>
          injection he
          subst_free
          exact .shrLoanDeadLeft rfl rfl (LftDead.leDead hd hl)
            (ExtSubtypeTFHeight.cut hD
              (g.transport (Nat.le_refl _) (AlphaRetarget.same.insert_dead hd))
              h (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight he₀ he g =>
          injection he
          subst_free
          exact ExtSubtypeTFHeight.cut hD
            (g.transport (Nat.le_refl _) (AlphaRetarget.same.insert_dead hd))
            h hw focus
      | adt _ he _ _ _ _ _ => cases he
      | cons _ he _ _ _ _ => cases he
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | mutLoanRight he₀ he₁ h hf =>
      subst he₀
      exact .mutLoanRight rfl he₁
        (ExtSubtypeTFHeight.cut hD
          (h₀.monoH hD (Ctx.Le.kill_self Γ _) hWa)
          h hw focus)
        (ExtForgettable.of_extSubtype hD hWa h₀.erase.toExtSubtype
          (fun β hβ => Or.inr (Or.inr ⟨β, hβ, LftLe.refl rfl⟩)) hf)
  | mutLoanSame he₀ he₁ h =>
      subst he₀
      exact .mutLoanSame rfl he₁ (ExtSubtypeTFHeight.cut hD h₀ h hw focus)
  | shrLoanRight he₀ he₁ h =>
      subst he₀
      exact .shrLoanRight rfl he₁
        (ExtSubtypeTFHeight.cut hD
          (h₀.transport (Nat.le_refl _) (AlphaRetarget.same.insert_right _))
          h hw focus)
  | adt he₀ he₁ hd hnα hl hnτ hτ hcall hwT hwS =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀; subst he₁
      cases focus with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at small
          have hc := ExtSubtypeTF.adt_comp_of_smaller hD small (by omega)
            hd hmid hnα hl hnτ hτ hcall (Values.wf_of_getElem hwS) (Values.wf_of_getElem hwT)
          exact hc.2.1 Variance.le_refl (Ctx.Le.refl Γ) (by lcv_closeE) (by lcv_closeE) h₀.erase
      | true =>
          simp only [↓reduceIte] at small
          have hargs := (Value.WellFormedL.adt_iff.mp hmid).2
          cases h₀ with
          | symbolicLeft he g =>
              subst he
              exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) true)
          | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
          | ifThenElse _ he => cases he
          | resLoan _ he _ _ _ _ _ => cases he
          | resBorrow _ he _ _ _ _ => cases he
          | resLoanRight he _ _ _ _ => cases he
          | resBorrowRight he _ => cases he
          | fnPtr _ he _ => cases he
          | resLoanLeft he hpc hcf hs hce hf g hwL =>
              subst he
              exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
                (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) true) hwL
          | resBorrowLeft he hd g =>
              subst he
              have hr := Value.WellFormedL.resBorrow_iff.mp hw
              exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
                (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) true)
          | refl he => subst he; exact hright.erase
          | mutBorrow _ he _ _ _ => cases he
          | shrBorrow _ he _ => cases he
          | mutLoan _ he _ _ => cases he
          | shrLoan _ he _ _ => cases he
          | shrLoanSubsumed he₀ he hm hl' g =>
              subst he₀; subst he
              exact .shrLoanSubsumed rfl rfl hm hl'
                (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) true)
          | box _ he _ => cases he
          | tuple _ he _ _ => cases he
          | bot _ he _ _ => cases he
          | mutLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .mutLoanDeadLeft rfl rfl hd'
                (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) true)
          | shrLoanDeadLeft he₀ he hd' g =>
              subst he₀; subst he
              exact .shrLoanDeadLeft rfl rfl hd'
                (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) true)
          | mutLoanRight _ he _ _ => cases he
          | mutLoanSame _ he _ => cases he
          | shrLoanRight _ he _ => cases he
          | adt he₀ he hd' hnα' hl' hnσ g hcall' hwT₀ hwS₀ =>
              injection he
              subst_free
              have hc := ExtSubtypeTF.adt_comp_of_smaller hD small (by omega)
                hd' hw hnα' hl' hnσ g hcall' (Values.wf_of_getElem hwS₀) (Values.wf_of_getElem hwT₀)
              exact hc.1 Variance.le_refl (Ctx.Le.refl Γ) (by lcv_closeE) (by lcv_closeE) hright.erase
          | cons _ he _ _ _ _ => cases he
          | consAdt he₀ he hd' hnα' hnσ hc hwf₀ hi hex' hf hnυ g =>
              injection he
              subst_free
              obtain rfl := hd'.unique hd
              refine .consAdt rfl rfl hd (by omega) (hnσ.trans hnτ) ?_
                (fun j hj => hwT j (by omega)) hi (by assumption) rfl ?_ ?_
              · intro j hj
                exact (hc j hj).trans ((hτ j (by omega)).erase.compat hD
                  (hargs _ (List.getElem_mem (by omega))))
              · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
              · intro k hk
                exact (small _ (by omega) (g k hk)).1
                  ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) (by lcv_closeE) (by lcv_closeE)
                  (ExtSubtypeTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) hcall (Values.wf_of_getElem hwS)
                    (Values.wf_of_getElem hwT) _ k (by assumption) (by omega))
          | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
          | adtStructAdt he₀ he hd' hone hex' hnα₀ hnα₁ hnσ hc hwf₀ g hwsA =>
              injection he
              subst_free
              obtain rfl := hd'.unique hd
              refine .adtStructAdt rfl rfl hd hone (by assumption) hnα₀ (by omega) (hnσ.trans hnτ) ?_
                (fun j hj => hwT j (by omega)) ?_ hwsA
              · intro j hj
                exact (hc j hj).trans ((hτ j (by omega)).erase.compat hD
                  (hargs _ (List.getElem_mem (by omega))))
              · intro k hk
                exact (small _ (by omega) (g k hk)).1
                  (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) (by lcv_closeE) (by lcv_closeE)
                  (ExtSubtypeTF.adt_fields hD hd hmid hnα hl hnτ
                    (fun j hj => (hτ j hj).erase) hcall (Values.wf_of_getElem hwS)
                    (Values.wf_of_getElem hwT) 0 k (by assumption) (by
                      simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
  | cons he₀ he₁ hnτ hc hnυ hυ hwT =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .cons rfl he₁ (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => ExtSubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus) hwT
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct he₀ he hd hnα hone hex' hnσ hg htf hnᵥ g hwsA _ =>
        cases he
        subst he₀; subst htf
        exact .adtStruct rfl he₁ hd hnα hone (by assumption) (hnσ.trans hnτ)
          (fun j hj => (hg j hj).trans (hc j (by omega))) rfl (hnᵥ.trans hnυ)
          (fun k hk => ExtSubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus) hwsA hwT
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | consAdt he₀ he₁ hd hnα hnτ hc hwf hi hex hf hnυ hυ =>
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt _ he _ _ _ _ _ => cases he
      | cons he₀ he hnσ hg hnᵥ g =>
          cases he
          subst he₀
          exact .consAdt rfl he₁ hd hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) hwf hi (by assumption) hf (hnᵥ.trans hnυ)
            (fun k hk => ExtSubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus)
      | consAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | adtStruct he₀ he hd' hnα' hone hex' hnσ hg htf hnᵥ g hwsA _ =>
          cases he
          obtain rfl := hd'.unique hd
          subst he₀; subst htf; subst hf
          exact .adtStructAdt rfl he₁ hd hone (by assumption) hnα' hnα (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) hwf
            (fun k hk => ExtSubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus) hwsA
      | adtStructAdt _ he _ _ _ _ _ _ _ _ _ _ => cases he
      | fnPtr _ he _ => cases he
  | adtStruct he₀ he₁ hd hnα hone hex hnτ hc hf hnυ hυ hwsB hwT =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀; subst hf
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα' hl hnσ g hcall hwT₀ hwS₀ =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (ExtSubtypeTF.adt_comp_of_smaller hD small (by omega)
                hd hw hnα' hl hnσ g hcall (Values.wf_of_getElem hwS₀)
                (Values.wf_of_getElem hwT₀)).1 Variance.le_refl (Ctx.Le.refl Γ)
                  (by lcv_closeE) (by lcv_closeE) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStruct rfl rfl hd (by omega) hone (by assumption) (hnσ.trans hnτ) ?_ rfl ?_ ?_
                hwS₀ hwT
              · intro j hj
                exact ((g j hj).erase.compat hD
                  ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj))).trans
                  (hc j (by omega))
              · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedL_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedL hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
                exact (small _ (by omega) hfield).2 hwt (by lcv_closeE) (by lcv_closeE)
                  (ExtSubtypeTF.adt_fields hD hd hw hnα' hl hnσ
                    (fun j hj => (g j hj).erase) hcall (Values.wf_of_getElem hwS₀)
                    (Values.wf_of_getElem hwT₀) 0 k (by assumption) hk)
      | cons _ he _ _ _ _ => cases he
      | consAdt he₀ he hd' hnα' hnσ hg hwf₀ hi hex' htf hnᵥ g =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          exact .cons rfl rfl (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) (hnᵥ.trans hnυ)
            (fun k hk => ExtSubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus) hwT
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt he₀ he hd' hone' hex' hnα₀ hnα₁ hnσ hg hwf₀ g hwsA =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          refine .adtStruct rfl rfl hd hnα₀ hone (by assumption) (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) rfl ?_ ?_ hwsA hwT
          · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
          · intro k hk
            exact ExtSubtypeTFHeight.cut hD (g k hk) (hυ k (by
              simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus
  | adtStructAdt he₀ he₁ hd hone hex hnα hnα' hnτ hc hwf hυ hwsB =>
      have hmid := (h₀.erase.wellFormedL_iff hD).mp hw
      subst he₀
      cases h₀ with
      | symbolicLeft he g =>
          subst he
          exact .symbolicLeft rfl (ExtSubtypeTFHeight.cut hD g hright (by simp) focus)
      | literalValue _ he | symbolicElim _ he | symbolicSubtype _ he
      | ifThenElse _ he => cases he
      | resLoan _ he _ _ _ _ _ => cases he
      | resBorrow _ he _ _ _ _ => cases he
      | resLoanRight he _ _ _ _ => cases he
      | resBorrowRight he _ => cases he
      | fnPtr _ he _ => cases he
      | resLoanLeft he hpc hcf hs hce hf g hwL =>
          subst he
          exact .resLoanLeft rfl hpc hcf hs hce hf (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2) focus) hwL
      | resBorrowLeft he hd g =>
          subst he
          have hr := Value.WellFormedL.resBorrow_iff.mp hw
          exact .resBorrowLeft rfl hd (ExtSubtypeTFHeight.cut hD g hright
            (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) focus)
      | refl he => subst he; exact hright.erase
      | mutBorrow _ he _ _ _ => cases he
      | shrBorrow _ he _ => cases he
      | mutLoan _ he _ _ => cases he
      | shrLoan _ he _ _ => cases he
      | shrLoanSubsumed he₀ he hm hl g =>
          subst he₀; subst he
          exact .shrLoanSubsumed rfl rfl hm hl
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | box _ he _ => cases he
      | tuple _ he _ _ => cases he
      | bot _ he _ _ => cases he
      | mutLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .mutLoanDeadLeft rfl rfl hd'
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.mutLoan_iff.mp hw) focus)
      | shrLoanDeadLeft he₀ he hd' g =>
          subst he₀; subst he
          exact .shrLoanDeadLeft rfl rfl hd'
            (ExtSubtypeTFHeight.cut hD g hright (Value.WellFormedL.shrLoan_iff.mp hw) focus)
      | mutLoanRight _ he _ _ => cases he
      | mutLoanSame _ he _ => cases he
      | shrLoanRight _ he _ => cases he
      | adt he₀ he hd' hnα₀ hl hnσ g hcall hwT₀ hwS₀ =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          cases focus with
          | true =>
              simp only [↓reduceIte] at small
              exact (ExtSubtypeTF.adt_comp_of_smaller hD small (by omega)
                hd hw hnα₀ hl hnσ g hcall (Values.wf_of_getElem hwS₀)
                (Values.wf_of_getElem hwT₀)).1 Variance.le_refl (Ctx.Le.refl Γ)
                  (by lcv_closeE) (by lcv_closeE) hright.erase
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at small
              refine .adtStructAdt rfl rfl hd hone (by assumption) (by omega) hnα' (hnσ.trans hnτ) ?_ hwf ?_
                hwS₀
              · intro j hj
                exact ((g j hj).erase.compat hD
                  ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj))).trans
                  (hc j (by omega))
              · intro k hk
                have hfield := hυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
                have hwt := (hfield.erase.wellFormedL_iff hD).mp
                  (TypeDecl.fieldTypes_wellFormedL hD hd hmid k (by
                    simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
                exact (small _ (by omega) hfield).2 hwt (by lcv_closeE) (by lcv_closeE)
                  (ExtSubtypeTF.adt_fields hD hd hw hnα₀ hl hnσ
                    (fun j hj => (g j hj).erase) hcall (Values.wf_of_getElem hwS₀)
                    (Values.wf_of_getElem hwT₀) 0 k (by assumption) hk)
      | cons _ he _ _ _ _ => cases he
      | consAdt he₀ he hd' hnα₀ hnσ hg hwf₀ hi hex' htf hnυ g =>
          injection he
          subst_free
          obtain rfl := hd'.unique hd
          have hi0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hone ▸ hi))
          subst hi0
          refine .consAdt rfl rfl hd hnα' (hnσ.trans hnτ)
            (fun j hj => (hg j hj).trans (hc j (by omega))) hwf (by omega) (by assumption) rfl ?_ ?_
          · simpa only [TypeDecl.fieldTypes, List.length_map] using hnυ
          · intro k hk
            exact ExtSubtypeTFHeight.cut hD (g k hk) (hυ k (by omega))
              ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)) focus
      | adtStruct _ he _ _ _ _ _ _ _ _ => cases he
      | adtStructAdt he₀ he hd' hone' hex' hnα₀ hnα₁ hnσ hg hwf₀ g hwsA =>
        injection he
        subst_free
        obtain rfl := hd'.unique hd
        exact .adtStructAdt rfl rfl hd hone (by assumption) hnα₀ hnα' (hnσ.trans hnτ)
          (fun j hj => (hg j hj).trans (hc j (by omega))) hwf
          (fun k hk => ExtSubtypeTFHeight.cut hD (g k hk) (hυ k (by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk))
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk) focus) hwsA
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
private theorem ExtSubtypeTF.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ v₂ : Value} (hD : D.WellFormed) (hw₀ : v₀.WellFormed D Δ) (hl₂ : v₂.Closed)
    (h₀ : ExtSubtypeTF D Δ Γ Α v₀ v₁) (h₁ : ExtSubtypeTF D Δ Γ Α v₁ v₂) :
    ExtSubtypeTF D Δ Γ Α v₀ v₂ := by
  obtain ⟨n, h₀⟩ := h₀.hasHeight
  obtain ⟨m, h₁⟩ := h₁.hasHeight
  exact ExtSubtypeTFHeight.cut hD h₀ h₁ hw₀.toL true hw₀.closed hl₂

/-! ### Completeness — trans elimination in `ext(Γ)` -/

/-- A `fnptr`-mode variance-indexed comparison in `ext(Γ)` normalises to a trans-free one,
    through the plain trans elimination (`Subtype.toTransFreeRec`). -/
private theorem ExtSubtypeV.fnptr_toExtVTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (h : ExtSubtypeV D Δ (.ext Γ) .fnptr p a b) :
    ExtSubtypeVTF D Δ Γ p a b := by
  cases h.fnptr_toPlain with
  | covariant h =>
      exact .covariant (Subtype.toTransFreeRec hD hwa hwa.closed hwb.closed
        h.fnptr_toRegular).toExtTF
  | contravariant h =>
      exact .contravariant (Subtype.toTransFreeRec hD hwb hwb.closed hwa.closed
        h.fnptr_toRegular).toExtTF
  | invariant h₀ h₁ =>
      exact .invariant (Subtype.toTransFreeRec hD hwa hwa.closed hwb.closed
          h₀.fnptr_toRegular).toExtTF
        (Subtype.toTransFreeRec hD hwb hwb.closed hwa.closed h₁.fnptr_toRegular).toExtTF

set_option maxHeartbeats 1000000 in
/-- Trans elimination by induction on the extended derivation in a context which neither
    binds nor consumes a lifetime, at the regular mode; the cut `ExtSubtypeTF.trans` discharges
    ExtSubtype-Trans. -/
private theorem ExtSubtype.toExtTFAux {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {a b : Value}
    (h : ExtSubtype D Δ Γ Α m a b) :
    m = .regular → Γ.Plain → a.WellFormed D Δ → b.WellFormed D Δ →
      ExtSubtypeTF D Δ Γ.ctx Α a b := by
  apply ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ =>
      m = .regular → Γ.Plain → a.WellFormed D Δ → b.WellFormed D Δ →
        ExtSubtypeTF D Δ Γ.ctx Α a b)
    (motive_2 := fun Γ m p a b _ =>
      m = .regular → Γ.Plain → a.WellFormed D Δ → b.WellFormed D Δ →
        ExtSubtypeVTF D Δ Γ.ctx p a b)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ _ _
    subst he₀ he₁
    exact .refl rfl
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ _ ih₀ ih₁ hm hP hwa hwb
    have hw₁ := h₀.wf_fwd hD hwa
    exact ExtSubtypeTF.trans hD hwa hwb.closed (ih₀ hm hP.sealed hwa hw₁)
      (ih₁ hm hP.sealed hw₁ hwb)
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge _ _ _ ihp ihc hm hP hwa hwb
    subst he₀ he₁ hm
    rw [Value.WellFormed.mutBorrow_iff] at hwa hwb
    exact .mutBorrow rfl rfl hge (ihp rfl hP.sealed hwb.2.1 hwa.2.1)
      (ihc rfl hP hwa.2.2.1 hwb.2.2.1) hwb.2.1
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hge _ hs _ hm hP _ _
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    rw [ExtLftCtx.seal_ext] at hs
    exact .shrBorrow rfl rfl (.single ⟨hge, hs⟩)
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    rw [Value.WellFormed.mutLoan_iff] at hwa hwb
    exact .mutLoan rfl rfl hle (ih rfl hP.sealed hwa.1 hwb.1)
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hle hge _ _ _ ihp ihf hm hP hwa hwb
    subst he₀ he₁ hm
    rw [Value.WellFormed.resBorrow_iff] at hwa hwb
    exact .resBorrow rfl rfl hle hge (ihp rfl hP.sealed hwa.2.1 hwb.2.1)
      (ihf rfl hP.sealed hwb.2.2.1 hwa.2.2.1) hwb.2.2.1
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ hd _ _ _ _ _
    subst he₀ he₁
    exact .resBorrowLeft rfl hd (.refl rfl)
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ _ hwa _
    subst he₀ he₁
    exact .resBorrowRight rfl (.refl rfl) (Value.WellFormed.mutBorrow_iff.mp hwa).2.1
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hge hle _ _ _ _ ihp ihc ihf
      hm hP hwa hwb
    subst he₀ he₁ hm
    rw [Value.WellFormed.resLoan_iff] at hwa hwb
    exact .resLoan rfl rfl hge hle (ihp rfl hP.sealed hwb.2.2.1 hwa.2.2.1)
      (ihc rfl hP hwa.2.2.2.1 hwb.2.2.2.1) (ihf rfl hP.sealed hwa.2.2.2.2.1 hwb.2.2.2.2.1)
      hwb.2.2.1
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ hd hle _ hcf hguard _ _ ihf hm hP hwa
      hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    rw [Value.WellFormed.resLoan_iff] at hwa
    rw [Value.WellFormed.mutLoan_iff] at hwb
    refine .resLoanLeft rfl hwa.1 hcf (ExtSubtype.refl_ext _)
      (Compat.refl rfl) ?_
      (.mutLoan rfl rfl hle (ihf rfl hP.sealed hwa.2.2.2.2.1 hwb.1)) hwa.2.2.1
    cases hguard with
    | mutBorrow hv _ hs hfc =>
        injection hv
        subst_free
        refine .mutBorrow (β := none) rfl (ExtLftCtx.notForbidden_ext _ _) ?_
          (hfc.mu_plain ⟨rfl, rfl⟩ none).change_alpha_inside
        rw [ExtLftCtx.kill_ext] at hs ⊢
        rw [LftCtx.kill_eq_of_dead (show LftDead Γ₀ _ from hd)] at hs
        simpa [LftCtx.kill] using hs
    | _ => simp only [reduceCtorEq] at *
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ hd _ _ _ hpc hcf _ _ _ hwb
    subst he₀ he₁
    rw [Value.WellFormed.resLoan_iff] at hwb
    exact .resLoanRight rfl hd hpc hcf (.refl rfl) hwb.2.2.1 hwb.2.2.2.1
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    rw [Value.WellFormed.shrLoan_iff] at hwa hwb
    exact .shrLoan rfl rfl hle (ih rfl (hP.restrict α) hwa.1 hwb.1)
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ hmem hle _ _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    exact .shrLoanSubsumed rfl rfl hmem hle
      (ih rfl (hP.restrict α) (Value.WellFormed.shrLoan_iff.mp hwa).1 hwb)
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ _ ih hm hP hwa hwb
    subst he₀ he₁
    exact .box rfl rfl
      (ih hm hP (Value.WellFormed.box_iff.mp hwa) (Value.WellFormed.box_iff.mp hwb))
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ he₁ hforg hc _ _ _ hP _ hwb
    subst he₀ he₁
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    exact .bot rfl rfl hforg hc (Value.WellFormed.bot_iff.mp hwb)
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    exact .mutLoanDeadLeft rfl rfl hdead
      (ih rfl hP (Value.WellFormed.mutLoan_iff.mp hwa).1 hwb)
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    exact .shrLoanDeadLeft rfl rfl hdead
      (ih rfl (hP.restrict α) (Value.WellFormed.shrLoan_iff.mp hwa).1 hwb)
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ hforg ih _ hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    exact .mutLoanRight rfl rfl
      (ih rfl (hP.sealed.kill α) hwa (Value.WellFormed.mutLoan_iff.mp hwb).1) hforg
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    exact .mutLoanSame rfl rfl (ih rfl hP.sealed hwa (Value.WellFormed.mutLoan_iff.mp hwb).1)
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm hP hwa hwb
    subst he₀ he₁ hm
    exact .shrLoanRight rfl rfl
      (ih rfl (hP.restrict α) hwa (Value.WellFormed.shrLoan_iff.mp hwb).1)
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hm hP hwa hwb
    subst he₀ he₁
    refine .tuple rfl rfl hlen (fun i hi => ?_)
    have hi' : i < Γs.length := by omega
    have h₁ := ih i hi hm (hP.split hsplit i hi')
      (Value.WellFormed.tuple_iff.mp hwa _ (List.getElem_mem hi))
      (Value.WellFormed.tuple_iff.mp hwb _ (List.getElem_mem (by omega)))
    rwa [hsplit.ctx_eq i hi'] at h₁
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' Γs he₀ he₁ hlenτ hcompat hlenυ hsplit hlenΓ _ ih hm hP
      hwa hwb
    subst he₀ he₁
    obtain ⟨-, -, hwυ⟩ := Value.WellFormed.cons_iff.mp hwa
    obtain ⟨hwτ', -, hwυ'⟩ := Value.WellFormed.cons_iff.mp hwb
    refine .cons rfl rfl hlenτ hcompat hlenυ (fun k hk => ?_)
      (fun j hj => hwτ' _ (List.getElem_mem hj))
    have hk' : k < Γs.length := by omega
    have h₁ := ih k hk hm (hP.split hsplit k hk') (hwυ _ (List.getElem_mem hk))
      (hwυ' _ (List.getElem_mem (by omega)))
    rwa [hsplit.ctx_eq k hk'] at h₁
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hd hlenα hlenτ hcompat hn hlenγ
      hsub _ _ _ hf hlenυ hsplit hlenΓ _ ih hm hP hwa hwb
    subst he₀ he₁
    rw [hP.1] at hsub
    have hγs : γs = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun γ hγ => Finset.notMem_empty γ (hsub (List.mem_toFinset.mpr hγ)))
    subst hγs
    have hex : T_d.ctorExists n = [] := List.eq_nil_of_length_eq_zero hlenγ.symm
    have hP' := hP.withExists_diff ([] : List Lifetime).toFinset
    obtain ⟨-, -, hwυ⟩ := Value.WellFormed.cons_iff.mp hwa
    have hwτ' := (Value.WellFormed.adt_iff.mp hwb).2.1
    simp only [List.map_nil] at hf
    have hlenf : υs.length = τf.length := by
      rw [hlenυ, ← hf]
      simp [TypeDecl.fieldTypes]
    refine .consAdt rfl rfl hd hlenα hlenτ hcompat (fun j hj => hwτ' _ (List.getElem_mem hj))
      hn hex hf hlenf (fun k hk => ?_)
    have hk' : k < Γs.length := by omega
    have h₁ := ih k hk (by omega) hm (hP'.split hsplit k hk') (hwυ _ (List.getElem_mem hk))
      (by subst hf; exact TypeDecl.fieldTypes_wellFormed hD hd hwb k (by omega))
    rwa [hsplit.ctx_eq k hk'] at h₁
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hd hlenα hctor hlenτ hcompat hlenγ
      hsub _ _ _ hf hlenυ hsplit hlenΓ _ ih hm hP hwa hwb
    subst he₀ he₁
    rw [hP.1] at hsub
    have hγs : γs = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun γ hγ => Finset.notMem_empty γ (hsub (List.mem_toFinset.mpr hγ)))
    subst hγs
    have hex : T_d.ctorExists 0 = [] := List.eq_nil_of_length_eq_zero hlenγ.symm
    have hP' := hP.withExists_diff ([] : List Lifetime).toFinset
    obtain ⟨hwτ', -, hwυ'⟩ := Value.WellFormed.cons_iff.mp hwb
    have hwτ := (Value.WellFormed.adt_iff.mp hwa).2.1
    simp only [List.map_nil] at hf
    have hlenf : τf.length = υs.length := by
      rw [hlenυ, ← hf]
      simp [TypeDecl.fieldTypes]
    refine .adtStruct rfl rfl hd hlenα hctor hex hlenτ hcompat hf hlenf (fun k hk => ?_)
      (fun j hj => hwτ _ (List.getElem_mem hj)) (fun j hj => hwτ' _ (List.getElem_mem hj))
    have hk₀ : k < υs.length := by omega
    have hk' : k < Γs.length := by omega
    have h₁ := ih k hk₀ hk hm (hP'.split hsplit k hk')
      (by subst hf; exact TypeDecl.fieldTypes_wellFormed hD hd hwa k hk)
      (hwυ' _ (List.getElem_mem hk₀))
    rwa [hsplit.ctx_eq k hk'] at h₁
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ hcomp _ _ h ih hm hP hwa hwb
    subst he₀ he₁ hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    have hwτ := (Value.WellFormed.adt_iff.mp hwa).2.1
    have hwτ' := (Value.WellFormed.adt_iff.mp hwb).2.1
    have hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        SubtypeMV D Δ Γ₀ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j] := by
      intro j hj hc
      have hj' := h j hj
      rw [ExtLftCtx.seal_ext] at hj'
      unfold TypeDecl.extAdtMode at hj'
      rw [if_pos hc] at hj'
      exact hj'.fnptr_toPlain
    refine .adt rfl rfl hd hlenα hcomp hlenτ (fun j hj => ?_) hcall
      (fun j hj => hwτ' _ (List.getElem_mem hj)) (fun j hj => hwτ _ (List.getElem_mem hj))
    have hwj := hwτ _ (List.getElem_mem hj)
    have hwj' := hwτ' _ (List.getElem_mem (show j < τs'.length by omega))
    by_cases hc : T_d.callable[j]? = some true
    case pos =>
      have hj' := h j hj
      rw [ExtLftCtx.seal_ext] at hj'
      unfold TypeDecl.extAdtMode at hj'
      rw [if_pos hc] at hj'
      exact ExtSubtypeV.fnptr_toExtVTF hD hwj hwj' hj'
    case neg =>
      have hM : T_d.extAdtMode j ExtSubtypeMode.regular.strict = .regular := by
        unfold TypeDecl.extAdtMode
        rw [if_neg hc]
        rfl
      exact ih j hj hM ⟨rfl, rfl⟩ hwj hwj'
  case fnPtr =>
    intro Γ Γ' Γ'' Γ₃ Α m τ_fn τ'_fn γ δ n n' C C' τs τs' τ τ' βs ιs hnf hnf' hγ hΓ' hv₀ hv₁
      hlen hfr hC' hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ hm hP _ _
    subst hm
    obtain ⟨Γ₀, rfl⟩ : ∃ Γ₀, Γ = ExtLftCtx.ext Γ₀ := ⟨Γ.ctx, hP.eq_ext⟩
    have node : ExtSubtype D Δ (.ext Γ₀) ∅ .regular τ_fn τ'_fn :=
      .fnPtr hnf hnf' hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret
    unfold Value.replaceDead at hv₀ hv₁
    obtain ⟨_, _, _, hw₀⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
    obtain ⟨_, _, _, hw₁⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    exact .fnPtr hw₀ hw₁ node
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _
    exact .symbolicElim he₀ he₁
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀ he₁ _ _ ih hm hP _ _
    exact .symbolicSubtype he₀ he₁ (ih hm hP (Value.WellFormed.lit_iff.mpr trivial)
      (Value.WellFormed.lit_iff.mpr trivial))
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hm hP hwa hwb
    subst he₀ he₁
    rw [Value.WellFormed.ifThenElse_iff] at hwa hwb
    exact .ifThenElse rfl rfl (ih₀ hm hP hwa.2.1 hwb.2.1) (ih₁ hm hP hwa.2.2 hwb.2.2)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) h)
  case sharedBot =>
    intro _ _ _ _ _ _ _ _ _ hsh _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) h)
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) h)
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) h)
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ hm
    exact absurd hsh (fun h => ExtSubtypeMode.not_shared_of_regFn (Or.inl hm) h)
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
    exact (ExtSubtypeMode.ne_sharedExists_of_regFn (Or.inl hm) hmρ).elim
  case covariant =>
    intro _ _ _ _ _ ih hm hP hwa hwb
    exact .covariant (ih hm hP hwa hwb)
  case contravariant =>
    intro _ _ _ _ _ ih hm hP hwa hwb
    exact .contravariant (ih hm hP hwb hwa)
  case invariant =>
    intro _ _ _ _ _ _ ih ih' hm hP hwa hwb
    exact .invariant (ih hm hP hwa hwb) (ih' hm hP hwb hwa)
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fLit => intros; trivial
  case fShrBorrow => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fTuple => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fMutBorrow => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fConsExists => intros; trivial
  case fStruct => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- **Trans elimination for regular-mode extended subtyping in `ext(Γ)`**: every derivation
    with a well-formed source normalises to a trans-free one. -/
theorem ExtSubtype.toExtTransFreeRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ)
    (h : ExtSubtype D Δ (.ext Γ) Α .regular v₀ v₁) : ExtSubtypeTF D Δ Γ Α v₀ v₁ :=
  h.toExtTFAux hD rfl ⟨rfl, rfl⟩ hwf (h.wf_fwd hD hwf)


end BorrowCheck.BC
