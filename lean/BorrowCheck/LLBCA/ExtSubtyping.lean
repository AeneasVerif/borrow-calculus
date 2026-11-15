/-
  BorrowCheck.LLBCA.ExtSubtyping — the moded extended subtyping of LLBCα

  See `doc/Proofs/llbca.typ` (§ Subtyping of LLBCα values, "Moded extended subtyping"):
  the judgements `𝒟, Δ, Γ, Α, m ⊢^∃_μ τ ≤ τ'` and `𝒟, Δ, Γ, α^?, Α ⊢^{∃,μ}_inside τ ≤ ⊥`,
  with a mode `μ ∈ {strict, permissive}`, are defined by the rules of BC's extended
  subtyping and forgettability (`BC.ExtSubtype`, `BC.ExtSubtypeV`, `BC.ExtForgettable`),
  in which `seal_if_dead(Γ, α^?, β^?)` is replaced with `seal_if_dead_μ(Γ, α^?, β^?)`.
  They are judgements on BC types.
-/
module

public import BorrowCheck.BC.ExtSubtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

open BC

/-- The mode `μ` of the LLBCα extended subtyping. -/
inductive ExtMode where
  /-- `strict`: BC's judgement. -/
  | strict
  /-- `permissive`: the current types of dead borrows are compared in `Γ`. -/
  | permissive

attribute [typst "mstrict"] ExtMode.strict
attribute [typst "mpermissive"] ExtMode.permissive

/-- `seal_if_dead_strict(Γ, α^?, β^?) ::= seal_if_dead(Γ, α^?, β^?)` and
    `seal_if_dead_permissive(Γ, α^?, β^?) ::= Γ`. -/
@[typst "lxsealifdeadm" [true, true, true, true] false]
def ExtMode.sealIfDead (μ : ExtMode) (Γ : ExtLftCtx) (α β : Option Lifetime) : ExtLftCtx :=
  match μ with
  | .strict => Γ.sealIfDead α β
  | .permissive => Γ

/-! ### Judgements

`ExtSubtype μ`, `ExtSubtypeV μ` and `ExtForgettable μ` are `BC.ExtSubtype`, `BC.ExtSubtypeV`
and `BC.ExtForgettable` with `seal_if_dead_μ` for `seal_if_dead`. -/
mutual

/-- Extended subtyping `𝒟, Δ, Γ, Α, m ⊢^∃ τ ≤ τ'`, where `Γ` is an extended
    lifetime context. -/
@[typst "jxsubtypem" [true, true, true, true, true, true, true, true]]
inductive ExtSubtype (μ : ExtMode) :
    DeclCtx → BC.TyVarCtx → ExtLftCtx → LftSet → SubtypeMode → BC.Value → BC.Value → Prop where
  /-- ExtSubtype μ-Refl -/
  | refl : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ : BC.Value},
      v₀ = τ →
      v₁ = τ →
      Γ.NoForbidden τ →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Literal-BC.Value -/
  | literalValue : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) →
      v₁ = lit.toType →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Trans -/
  | transRule : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ v₂ : BC.Value},
      ExtSubtype μ D Δ Γ.seal Α m v₀ v₁ →
      ExtSubtype μ D Δ Γ.seal Α m v₁ v₂ →
      ExtSubtype μ D Δ Γ Α m v₀ v₂
  /-- ExtSubtype μ-MutableBorrow -/
  | mutBorrow : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype μ D Δ Γ.seal ∅ m τ'_p τ_p →
      ExtSubtype μ D Δ (μ.sealIfDead Γ α β) (LftSet.filterLe Γ.ctx α Α) m τ_c τ'_c →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-SharedBorrow -/
  | shrBorrow : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value}
      {α β : Option Lifetime} {τ τ' : BC.Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype μ D Δ Γ.seal ∅ m.share τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-MutableLoan -/
  | mutLoan : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value}
      {α β : Option Lifetime} {τ τ' : BC.Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype μ D Δ Γ.seal Α m τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-ReservedBorrow -/
  | resBorrow : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ.ctx α α' → LftGe Γ.ctx β β' →
      Γ.NotForbidden α ∧ Γ.NotForbidden α' ∧ Γ.NotForbidden β ∧ Γ.NotForbidden β' →
      ExtSubtype μ D Δ Γ.seal (LftSet.filterLe Γ.ctx β Α) m τ_p τ'_p →
      ExtSubtype μ D Δ Γ.seal ∅ m τ'_f τ_f →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-ReservedBorrow-Activate -/
  | resBorrowActivate : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .mutBorrow β τ_f τ_p →
      m ≠ .fnptr →
      LftDead Γ.ctx α →
      Γ.NotForbidden β →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-ReservedBorrow-Right -/
  | resBorrowRight : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α β : Option Lifetime} {τ_p τ_f : BC.Value},
      v₀ = .mutBorrow β τ_f τ_p →
      v₁ = .resBorrow α τ_p β τ_f →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-ReservedLoan -/
  | resLoan : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ.ctx α α' → LftLe Γ.ctx β β' →
      Γ.NotForbidden α ∧ Γ.NotForbidden α' ∧ Γ.NotForbidden β ∧ Γ.NotForbidden β' →
      ExtSubtype μ D Δ Γ.seal ∅ m τ'_p τ_p →
      ExtSubtype μ D Δ (μ.sealIfDead Γ α α') (LftSet.filterLe Γ.ctx α Α) m τ_c τ'_c →
      ExtSubtype μ D Δ Γ.seal Α m τ_f τ'_f →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-ReservedLoan-Activate -/
  | resLoanActivate : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α β β' : Option Lifetime}
      {τ_p τ_c τ_f τ'_f : BC.Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .mutLoan β' τ'_f →
      m ≠ .fnptr →
      LftDead Γ.ctx α →
      LftLe Γ.ctx β β' →
      Γ.NotForbidden β ∧ Γ.NotForbidden β' →
      BC.Compat D τ_c τ_f →
      ExtForgettable μ D Δ Γ none ∅ false (.mutBorrow α τ_p τ_c) →
      ExtSubtype μ D Δ Γ.seal Α m τ_f τ'_f →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-ReservedLoan-Dead-Right -/
  | resLoanDeadRight : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      v₀ = .mutLoan β τ_f →
      v₁ = .resLoan α τ_p τ_c β τ_f →
      m ≠ .fnptr →
      LftDead Γ.ctx α →
      Γ.NotForbidden β →
      Γ.NoForbidden τ_p →
      Γ.NoForbidden τ_c →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-SharedLoan -/
  | shrLoan : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value}
      {α β : Option Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype μ D Δ Γ.seal (insert β Α) m τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-SharedLoan-Subsumed -/
  | shrLoanSubsumed : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α β : Option Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      m ≠ .fnptr →
      β ∈ Α →
      LftLe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype μ D Δ Γ.seal Α m τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Box -/
  | box : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ τ' : BC.Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      ExtSubtype μ D Δ Γ Α m τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Bot -/
  | bot : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ τ_b : BC.Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      ExtForgettable μ D Δ Γ none Α false τ →
      BC.Compat D τ_b τ →
      (m = .fnptr → ∃ τ'', τ = .bot τ'') →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α : Option Lifetime} {τ τ' : BC.Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      m ≠ .fnptr →
      LftDead Γ.ctx α →
      ExtSubtype μ D Δ Γ Α m τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α : Option Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      m ≠ .fnptr →
      LftDead Γ.ctx α →
      ExtSubtype μ D Δ Γ.seal Α m τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-MutableLoan-Right -/
  | mutLoanRight : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α : Option Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      m ≠ .fnptr →
      Γ.NotForbidden α →
      ExtSubtype μ D Δ (Γ.seal.kill α) Α m τ τ' →
      ExtForgettable μ D Δ Γ none Α true τ →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-MutableLoan-Same -/
  | mutLoanSame : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α : Option Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Γ.NotForbidden α →
      ExtSubtype μ D Δ Γ.seal Α m τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-SharedLoan-Right -/
  | shrLoanRight : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α : Option Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      Γ.NotForbidden α →
      ExtSubtype μ D Δ Γ.seal (insert α Α) m τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Tuple -/
  | tuple : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {τs τs' : List BC.Value} {Γs : List ExtLftCtx},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      Γ.Split Γs →
      (hlenΓ : Γs.length = τs.length) →
      (∀ i (hi : i < τs.length),
        ExtSubtype μ D Δ Γs[i] Α m τs[i] τs'[i]) →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Adt -/
  | adt : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (hlenτ : τs.length = τs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ.ctx (T_d.lftVariance i) αs[i] αs'[i]) →
      (∀ i (hi : i < αs.length),
        Γ.NotForbidden αs[i] ∧ Γ.NotForbidden αs'[i]) →
      (∀ j (hj : j < τs.length),
        Γ.NoForbidden τs[j] ∧ Γ.NoForbidden τs'[j]) →
      (∀ j (hj : j < τs.length),
        ExtSubtypeV μ D Δ Γ.seal (T_d.adtMode j m) (T_d.tyVarVariance j)
          τs[j] τs'[j]) →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Cons -/
  | cons : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List BC.Value} {Γs : List ExtLftCtx},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      Γ.Split Γs →
      (hlenΓ : Γs.length = υs.length) →
      (∀ k (hk : k < υs.length), ExtSubtype μ D Δ Γs[k] Α m υs[k] υs'[k]) →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Cons-Adt: folding a constructor hides its existential lifetimes,
      bound to lifetimes `γ⃗` of `Γ.hide`. The substitution `σ` applied to the
      declared fields is `T_d.field_types n α'?⃗ τ'⃗ γ⃗` (`TypeDecl.fieldTypes`). -/
  | consAdt : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List BC.Value} {γs : List Lifetime}
      {Γs : List ExtLftCtx},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      γs.length = (T_d.ctorExists n).length →
      γs.toFinset ⊆ Γ.hide →
      γs.Nodup →
      (∀ i (hi : i < αs'.length), Γ.NotForbidden αs'[i]) →
      (∀ j (hj : j < τs'.length), Γ.NoForbidden τs'[j]) →
      T_d.fieldTypes n αs' τs' (γs.map some) = τf →
      υs.length = (T_d.ctor n).fields.length →
      (Γ.withHide (Γ.hide \ γs.toFinset)).Split Γs →
      (hlenΓ : Γs.length = υs.length) →
      (∀ k (hk : k < υs.length) (hk' : k < τf.length),
        ExtSubtype μ D Δ Γs[k] Α m υs[k] τf[k]) →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Adt-Struct: unfolding a structure reveals its existential
      lifetimes, bound to lifetimes `γ⃗` of `Γ.reveal`. The substitution `σ` applied
      to the declared fields is `T_d.field_types 0 α?⃗ τ⃗ γ⃗` (`TypeDecl.fieldTypes`). -/
  | adtStruct : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List BC.Value} {γs : List Lifetime}
      {Γs : List ExtLftCtx},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      γs.length = (T_d.ctorExists 0).length →
      γs.toFinset ⊆ Γ.reveal →
      γs.Nodup →
      (∀ i (hi : i < αs.length), Γ.NotForbidden αs[i]) →
      (∀ j (hj : j < τs.length), Γ.NoForbidden τs[j]) →
      T_d.fieldTypes 0 αs τs (γs.map some) = τf →
      υs.length = (T_d.ctor 0).fields.length →
      (Γ.withReveal (Γ.reveal \ γs.toFinset)).Split Γs →
      (hlenΓ : Γs.length = υs.length) →
      (∀ k (hk : k < υs.length) (hk' : k < τf.length),
        ExtSubtype μ D Δ Γs[k] Α m τf[k] υs[k]) →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-FnPtr: as Subtype-FnPtr, in the sealed context. The premises
      `closed(open(β⃗, 𝒞'))` and `closed(open(ι⃗, 𝒞))` are the same Lean-only
      artefacts as in Subtype-FnPtr. -/
  | fnPtr : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' Γ'' Γ''' : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {τ_fn τ'_fn : BC.Value} {γ δ : Lifetime} {n n' : Nat}
      {C C' : List LftVarConstraint} {τs τs' : List BC.Value} {τ τ' : BC.Value}
      {βs ιs : List Lifetime},
      Γ.NoForbidden τ_fn →
      Γ.NoForbidden τ'_fn →
      γ ∉ Γ.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes →
      Γ' = Γ.seal.freshBelow γ →
      BC.Value.replaceDead Γ.ctx γ τ_fn = .fnPtr n C τs τ →
      BC.Value.replaceDead Γ.ctx γ τ'_fn = .fnPtr n' C' τs' τ' →
      (hlen : τs.length = τs'.length) →
      Fresh n' βs (Γ'.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') →
      Γ'' = Γ'.extend βs (LftVarConstraint.openFree (βs.map some) C') →
      δ ∉ Γ''.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes →
      Γ''' = Γ''.freshBelow δ →
      ιs.length = n →
      (∀ ι ∈ ιs, LftLive Γ'''.ctx ι) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C) →
      Γ'''.ctx.SatisfiesList (LftVarConstraint.openFree (ιs.map some) C) →
      (∀ k (hk : k < τs.length),
        ExtSubtype μ D Δ Γ''' ∅ .fnptr (τs'[k].openBody (βs.map some))
          (τs[k].openBody (ιs.map some))) →
      ExtSubtype μ D Δ Γ''' ∅ .fnptr (τ.openBody (ιs.map some)) (τ'.openBody (βs.map some)) →
      ExtSubtype μ D Δ Γ Α m τ_fn τ'_fn
  /-- ExtSubtype μ-Symbolic-Elim -/
  | symbolicElim : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .lit τ_lit →
      m ≠ .fnptr →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-SymbolicSubtype -/
  | symbolicSubtype : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {s : SymbolId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .symbolic s τ'_lit →
      m ≠ .fnptr →
      ExtSubtype μ D Δ Γ Α m (.lit τ_lit) (.lit τ'_lit) →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-IfThenElse -/
  | ifThenElse : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ →
      v₁ = .ifThenElse s τ'₀ τ'₁ →
      ExtSubtype μ D Δ Γ Α m τ₀ τ'₀ →
      ExtSubtype μ D Δ Γ Α m τ₁ τ'₁ →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Shared-SharedLoan-Left -/
  | sharedShrLoanLeft : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α : Option Lifetime} {τ τ' : BC.Value},
      m = .shared →
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      ExtSubtype μ D Δ Γ.seal Α .shared τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Shared-Bot -/
  | sharedBot : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ τ τ_p : BC.Value},
      m = .shared →
      v₀ = τ →
      v₁ = .bot τ_p →
      BC.Compat D τ τ_p →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Shared-MutableLoan-Right -/
  | sharedMutLoanRight : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α : Option Lifetime} {τ τ' : BC.Value},
      m = .shared →
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Γ.NotForbidden α →
      ExtSubtype μ D Δ (Γ.seal.kill α) Α .shared τ τ' →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Shared-ReservedLoan -/
  | sharedResLoan : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value},
      m = .shared →
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ.ctx α α' → LftLe Γ.ctx β β' →
      Γ.NotForbidden α ∧ Γ.NotForbidden α' ∧ Γ.NotForbidden β ∧ Γ.NotForbidden β' →
      BC.Compat D τ_p τ'_p →
      ExtSubtype μ D Δ (μ.sealIfDead Γ α α') (LftSet.filterLe Γ.ctx α Α) .shared τ_c τ'_c →
      ExtSubtype μ D Δ Γ.seal Α .shared τ_f τ'_f →
      ExtSubtype μ D Δ Γ Α m v₀ v₁
  /-- ExtSubtype μ-Shared-ReservedLoan-Activate -/
  | sharedResLoanActivate : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : BC.Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value},
      m = .shared →
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .mutLoan β τ_f →
      LftDead Γ.ctx α →
      Γ.NotForbidden β →
      BC.Compat D τ_p τ_c →
      BC.Compat D τ_c τ_f →
      ExtSubtype μ D Δ Γ Α m v₀ v₁

/-- `ext_subtype(𝒟, Δ, Γ, m, variance, τ, τ')`: extended subtyping in mode `m`
    indexed by a variance, at `Α = ∅`.

    Deliberately absent from `documentSections` (`DocGen/Sections.lean`): the
    reference only introduces it as an abbreviation, not as a rule figure. -/
inductive ExtSubtypeV (μ : ExtMode) :
    DeclCtx → BC.TyVarCtx → ExtLftCtx → SubtypeMode → Variance → BC.Value → BC.Value → Prop where
  /-- ExtSubtypeV μ-Covariant -/
  | covariant : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
      {τ τ' : BC.Value},
      ExtSubtype μ D Δ Γ ∅ m τ τ' →
      ExtSubtypeV μ D Δ Γ m .covariant τ τ'
  /-- ExtSubtypeV μ-Contravariant -/
  | contravariant : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
      {τ τ' : BC.Value},
      ExtSubtype μ D Δ Γ ∅ m τ' τ →
      ExtSubtypeV μ D Δ Γ m .contravariant τ τ'
  /-- ExtSubtypeV μ-Invariant -/
  | invariant : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
      {τ τ' : BC.Value},
      ExtSubtype μ D Δ Γ ∅ m τ τ' →
      ExtSubtype μ D Δ Γ ∅ m τ' τ →
      ExtSubtypeV μ D Δ Γ m .invariant τ τ'

/-- The extended forgettable judgement `𝒟, Δ, Γ, α^?, Α ⊢^∃_inside τ ≤ ⊥`, where
    `α^?` is the lifetime of the innermost mutable borrow being forgotten. -/
@[typst "jxforgetm" [true, true, true, true, true, true, true, true]]
inductive ExtForgettable (μ : ExtMode) :
    DeclCtx → BC.TyVarCtx → ExtLftCtx → Option Lifetime → LftSet → Bool → BC.Value → Prop where
  /-- ExtForgettable μ-BC.Subtype -/
  | subtype : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ₁ Γ₂ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {τ τ' : BC.Value},
      Γ.Split [Γ₁, Γ₂] →
      ExtSubtype μ D Δ Γ₁ Α .regular τ τ' →
      ExtForgettable μ D Δ Γ₂ α Α inside τ' →
      ExtForgettable μ D Δ Γ α Α inside τ
  /-- ExtForgettable μ-Var -/
  | var : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet}
      {inside : Bool} {v : BC.Value} {a : String},
      v = .var a →
      BC.TyVarForget Δ a →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-Box -/
  | box : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet}
      {inside : Bool} {v τ : BC.Value},
      v = .box τ →
      ExtForgettable μ D Δ Γ α Α true τ →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-Literal -/
  | lit : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet}
      {inside : Bool} {v : BC.Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-SharedBorrow -/
  | shrBorrow : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {β : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow β τ →
      Γ.NoForbidden (.shrBorrow β τ) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-Bot -/
  | bot : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet}
      {inside : Bool} {v τ : BC.Value},
      v = .bot τ →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-FnPtr -/
  | fnPtr : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List BC.Value} {τ : BC.Value},
      v = .fnPtr n C τs τ →
      Γ.NoForbidden (.fnPtr n C τs τ) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-Tuple -/
  | tuple : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {τs : List BC.Value} {Γs : List ExtLftCtx},
      v = .tuple τs →
      Γ.Split Γs →
      (hlenΓ : Γs.length = τs.length) →
      (∀ i (hi : i < τs.length), ExtForgettable μ D Δ Γs[i] α Α inside τs[i]) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-MutableLoan -/
  | mutLoan : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {β : Option Lifetime} {τ : BC.Value},
      v = .mutLoan β τ →
      Γ.NotForbidden β →
      ExtForgettable μ D Δ Γ.seal α Α inside τ →
      (inside = true ∨ LftDead Γ.ctx β) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-SharedLoan -/
  | shrLoan : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {β : Option Lifetime} {τ : BC.Value},
      v = .shrLoan β τ →
      Γ.NotForbidden β →
      ExtForgettable μ D Δ Γ.seal α (insert β Α) inside τ →
      (inside = true ∨ LftDead Γ.ctx β ∨
        ∃ γ ∈ Α, Γ.NotForbidden γ ∧ LftLe Γ.ctx β γ) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-MutableBorrow: the kill-step `τ_c ≤ τ_p` is checked in the
      context `⟨kill(Γ, β^?).ctx, kill(Γ, β^?).hide, ∅, Γ.consumed ∪ Γ.reveal⟩`,
      which cannot reveal, sealed if `β^? = ∅`. -/
  | mutBorrow : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {β : Option Lifetime} {τ_p τ_c : BC.Value},
      v = .mutBorrow β τ_p τ_c →
      Γ.NotForbidden β →
      Γ.NoForbidden τ_p →
      ExtSubtype μ D Δ
        (μ.sealIfDead ⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ β β)
        ∅ .regular τ_c τ_p →
      ExtForgettable μ D Δ (μ.sealIfDead Γ β β) β (LftSet.filterLe Γ.ctx β Α) true τ_c →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-ReservedBorrow -/
  | resBorrow : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {α' β : Option Lifetime} {τ_p τ_f : BC.Value},
      v = .resBorrow α' τ_p β τ_f →
      ExtForgettable μ D Δ Γ α Α inside (.mutBorrow β τ_f τ_p) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-ReservedLoan -/
  | resLoan : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {α' β : Option Lifetime}
      {τ_p τ_c τ_f : BC.Value},
      v = .resLoan α' τ_p τ_c β τ_f →
      ExtForgettable μ D Δ Γ α Α inside (.mutBorrow α' τ_p τ_c) →
      ExtForgettable μ D Δ Γ α Α inside (.mutLoan β τ_f) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-Adt -/
  | adt : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {T : String} {T_d : TypeDecl}
      {αs' : List (Option Lifetime)} {τs : List BC.Value},
      v = .adt T (αs'.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hlenα : T_d.lifetimes.length = αs'.length) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (∀ i (hi : i < αs'.length), Γ.NotForbidden αs'[i]) →
      (∀ j (hj : j < τs.length), Γ.NoForbidden τs[j]) →
      AdtLftForgettable D Γ.ctx T αs' →
      (∀ j (hj : j < τs.length),
        T_d.forget[j]? = some true →
        ExtForgettable μ D Δ Γ.seal none ∅ false τs[j]) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-Cons -/
  | cons : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {τs υs : List BC.Value} {Γs : List ExtLftCtx},
      v = .cons T n τs υs →
      D.HasTypeDecl T T_d →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (hn : n < T_d.constructors.length) →
      (hlenυ : υs.length = (T_d.ctor n).fields.length) →
      Γ.Split Γs →
      (hlenΓ : Γs.length = υs.length) →
      (∀ k (hk : k < υs.length), ExtForgettable μ D Δ Γs[k] α Α inside υs[k]) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-Cons-Exists: the existential lifetimes `γ⃗` of the constructor,
      taken from `Γ.hide`, may be assumed to outlive `α^?`. -/
  | consExists : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {τs υs : List BC.Value} {γs : List Lifetime} {Γs : List ExtLftCtx},
      v = .cons T n τs υs →
      D.HasTypeDecl T T_d →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (hn : n < T_d.constructors.length) →
      (hlenυ : υs.length = (T_d.ctor n).fields.length) →
      γs.length = (T_d.ctorExists n).length →
      γs.toFinset ⊆ Γ.hide →
      γs.Nodup →
      Γ' = (Γ.withHide (Γ.hide \ γs.toFinset)).extendC (LftOptConstraint.leEach α γs) →
      Γ'.Split Γs →
      (hlenΓ : Γs.length = υs.length) →
      (∀ k (hk : k < υs.length), ExtForgettable μ D Δ Γs[k] α Α inside υs[k]) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-Struct. The substitution `σ` applied to the declared fields is
      `T_d.field_types 0 α'?⃗ τ⃗` (`TypeDecl.fieldTypes`, with no existential
      lifetime). -/
  | struct : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {T : String} {T_d : TypeDecl}
      {αs' : List (Option Lifetime)} {τs τf : List BC.Value} {Γs : List ExtLftCtx},
      v = .adt T (αs'.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hlenα : T_d.lifetimes.length = αs'.length) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      (∀ i (hi : i < αs'.length), Γ.NotForbidden αs'[i]) →
      (∀ j (hj : j < τs.length), Γ.NoForbidden τs[j]) →
      T_d.fieldTypes 0 αs' τs [] = τf →
      Γ.Split Γs →
      (hlenΓ : Γs.length = (T_d.ctor 0).fields.length) →
      (∀ k (hk : k < Γs.length) (hk' : k < τf.length),
        ExtForgettable μ D Δ Γs[k] α Α inside τf[k]) →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-Symbolic -/
  | symbolic : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : BC.Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      ExtForgettable μ D Δ Γ α Α inside v
  /-- ExtForgettable μ-IfThenElse -/
  | ifThenElse : ∀ {D : DeclCtx} {Δ : BC.TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v τ₀ τ₁ : BC.Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ →
      ExtForgettable μ D Δ Γ α Α inside τ₀ →
      ExtForgettable μ D Δ Γ α Α inside τ₁ →
      ExtForgettable μ D Δ Γ α Α inside v

end

end BorrowCheck.LLBCA

end
