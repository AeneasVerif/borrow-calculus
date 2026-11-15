/-
  BorrowCheck.BC.ExtSubtyping — Subtyping extended with self-referential types

  See `doc/BC/07-extended-subtyping.typ` for the canonical definitions: extended
  lifetime contexts, the extended subtyping and forgettable judgements, and
  extended environment subtyping.
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-! ### Extended lifetime contexts -/

/-- An extended lifetime context `⟨Γ₀, H, R, Y⟩`: a lifetime context `Γ.ctx = Γ₀`
    together with the finite sets `Γ.hide = H` of the lifetimes that may be hidden
    by a fold, `Γ.reveal = R` of the lifetimes that may be revealed by an unfold, and
    `Γ.consumed = Y` of the lifetimes hidden in another value.

    The reference writes `Γ ⊢ α^? ≤ β^?`, `Γ ⊢ dead(α^?)`, `Γ.live`, `Γ.frozen`,
    `filter_{Γ,α^?}(Α)`, `replace_dead(Γ, γ, τ)` and `adt_lft_forgettable(𝒟, Γ, T, α?⃗)`
    for the corresponding notions of `Γ.ctx`; the Lean states the projection
    `Γ.ctx`, which the generated document leaves implicit. -/
structure ExtLftCtx where
  /-- The underlying lifetime context. -/
  ctx : LftCtx
  /-- The lifetimes that may be hidden by a fold. -/
  hide : Finset Lifetime
  /-- The lifetimes that may be revealed by an unfold. -/
  reveal : Finset Lifetime
  /-- The lifetimes hidden in another value. -/
  consumed : Finset Lifetime

/-- `Γ.exists ::= Γ.hide ∪ Γ.reveal`: the lifetimes that may be bound. -/
@[typst "lxexists" [true] false]
def ExtLftCtx.«exists» (Γ : ExtLftCtx) : Finset Lifetime := Γ.hide ∪ Γ.reveal

/-- `ext(Γ₀) ::= ⟨Γ₀, ∅, ∅, ∅⟩`. -/
@[typst "lxext" [true] false]
def ExtLftCtx.ext (Γ₀ : LftCtx) : ExtLftCtx := ⟨Γ₀, ∅, ∅, ∅⟩

/-- `Γ.forbidden ::= Γ.exists ∪ Γ.consumed`. -/
@[typst "lforbidden" [true] false]
def ExtLftCtx.forbidden (Γ : ExtLftCtx) : Finset Lifetime := Γ.exists ∪ Γ.consumed

/-- The sealed context `seal(Γ) ::= ⟨Γ.ctx, ∅, ∅, Γ.forbidden⟩`. -/
@[typst "lxseal" [true] false]
def ExtLftCtx.seal (Γ : ExtLftCtx) : ExtLftCtx := ⟨Γ.ctx, ∅, ∅, Γ.forbidden⟩

/-- `seal_if_dead(Γ, α^?, β^?) ::= if α^? = ∅ ∨ β^? = ∅ then seal(Γ) else Γ`: the context
    of the current type of a mutable borrow. -/
@[typst "lxsealifdead" [true, true, true] false]
def ExtLftCtx.sealIfDead (Γ : ExtLftCtx) (α β : Option Lifetime) : ExtLftCtx :=
  if α = none ∨ β = none then Γ.seal else Γ

/-- `Γ[hide := X] ::= ⟨Γ.ctx, X, Γ.reveal, Γ.consumed⟩`. -/
@[typst "lxwithhide" [true, true] false]
def ExtLftCtx.withHide (Γ : ExtLftCtx) (X : Finset Lifetime) : ExtLftCtx :=
  ⟨Γ.ctx, X, Γ.reveal, Γ.consumed⟩

/-- `Γ[reveal := X] ::= ⟨Γ.ctx, Γ.hide, X, Γ.consumed⟩`. -/
@[typst "lxwithreveal" [true, true] false]
def ExtLftCtx.withReveal (Γ : ExtLftCtx) (X : Finset Lifetime) : ExtLftCtx :=
  ⟨Γ.ctx, Γ.hide, X, Γ.consumed⟩

/-- `kill(Γ, α^?) ::= ⟨Γ', Γ.hide ∩ Γ'.live, Γ.reveal ∩ Γ'.live, Γ.consumed⟩` where
    `Γ' = kill(Γ.ctx, α^?)` (`LftCtx.kill`). -/
@[typst "lkill" [true, true] false]
noncomputable def ExtLftCtx.kill (Γ : ExtLftCtx) (α : Option Lifetime) : ExtLftCtx :=
  let Γ' := Γ.ctx.kill α
  ⟨Γ', Γ.hide ∩ Γ'.live, Γ.reveal ∩ Γ'.live, Γ.consumed⟩

/-- `Γ ∪ {β⃗, 𝒞} ::= ⟨Γ', Γ.hide ∩ Γ'.live, Γ.reveal ∩ Γ'.live, Γ.consumed⟩` where
    `Γ' = Γ.ctx ∪ {β⃗, 𝒞}`. -/
@[typst "lextend" [true, true, true] false]
noncomputable def ExtLftCtx.extend (Γ : ExtLftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) : ExtLftCtx :=
  let Γ' := Γ.ctx.extend βs C
  ⟨Γ', Γ.hide ∩ Γ'.live, Γ.reveal ∩ Γ'.live, Γ.consumed⟩

/-- `Γ ∪ 𝒞 ::= Γ ∪ {[], 𝒞}`. -/
@[typst "lextendc" [true, true] false]
noncomputable def ExtLftCtx.extendC (Γ : ExtLftCtx) (C : List LftOptConstraint) :
    ExtLftCtx :=
  Γ.extend [] C

/-- `Γ ∪ {γ} ∪ {γ ≤ α | α ∈ Γ.live} ::=
    ⟨Γ.ctx ∪ {γ} ∪ {γ ≤ α | α ∈ Γ.live}, Γ.hide, Γ.reveal, Γ.consumed⟩`. -/
@[typst "lfreshbelow" [true, true] false]
def ExtLftCtx.freshBelow (Γ : ExtLftCtx) (γ : Lifetime) : ExtLftCtx :=
  ⟨Γ.ctx.freshBelow γ, Γ.hide, Γ.reveal, Γ.consumed⟩

/-- `lifetimes(Γ) ::= lifetimes(Γ.ctx) ∪ Γ.consumed`. -/
@[typst "plfts" [true] false]
def ExtLftCtx.lifetimes (Γ : ExtLftCtx) : Finset Lifetime :=
  Γ.ctx.lifetimes ∪ Γ.consumed

/-- An extended lifetime context is *well formed* when `Γ.ctx` is well formed
    (built into `LftCtx`) and `Γ.exists ⊆ Γ.live`, `Γ.exists ∩ Γ.frozen = ∅`,
    `Γ.exists ∩ Γ.consumed = ∅` and `Γ.hide ∩ Γ.reveal = ∅`. -/
def ExtLftCtx.WellFormed (Γ : ExtLftCtx) : Prop :=
  Γ.exists ⊆ Γ.ctx.live ∧
  Γ.exists ∩ Γ.ctx.frozen = ∅ ∧
  Γ.exists ∩ Γ.consumed = ∅ ∧
  Γ.hide ∩ Γ.reveal = ∅

/-- The split `Γ = ⊎ Γ⃗_k`: the contexts `Γ⃗_k` have the lifetime context of `Γ`
    and distribute some of the lifetimes of `Γ.hide` and of `Γ.reveal` among them;
    the lifetimes given to no context are consumed in all of them:
    `(∀ k. Γ_k.ctx = Γ.ctx) ∧ ⋃_k Γ_k.hide ⊆ Γ.hide ∧ ⋃_k Γ_k.reveal ⊆ Γ.reveal ∧
     (∀ k j. k ≠ j ⇒ Γ_k.exists ∩ Γ_j.exists = ∅) ∧
     (∀ k. Γ_k.consumed = Γ.consumed ∪ (Γ.exists ∖ Γ_k.exists))`. -/
@[typst "lxsplit" [true, true] false]
def ExtLftCtx.Split (Γ : ExtLftCtx) (Γs : List ExtLftCtx) : Prop :=
  (∀ k : Fin Γs.length, Γs[k].ctx = Γ.ctx) ∧
  Finset.univ.biUnion (fun k : Fin Γs.length => Γs[k].hide) ⊆ Γ.hide ∧
  Finset.univ.biUnion (fun k : Fin Γs.length => Γs[k].reveal) ⊆ Γ.reveal ∧
  (∀ k j : Fin Γs.length, k ≠ j → Γs[k].exists ∩ Γs[j].exists = ∅) ∧
  (∀ k : Fin Γs.length, Γs[k].consumed = Γ.consumed ∪ (Γ.exists \ Γs[k].exists))

/-- `α^? ∉ Γ.forbidden`: the optional lifetime `α^?` is not a forbidden lifetime
    (`∅` never is). Lean-only artefact: `Γ.forbidden` is a set of (non-empty)
    lifetimes, so the membership of an optional lifetime is stated on its
    non-empty case. -/
@[typst "pnotforbidden" [true, true] false]
def ExtLftCtx.NotForbidden (Γ : ExtLftCtx) (α : Option Lifetime) : Prop :=
  ∀ a, α = some a → a ∉ Γ.forbidden

/-- `no_forbidden(Γ, τ) ::= lifetimes_nl(τ) ∩ Γ.forbidden = ∅`. -/
@[typst "pnoforbidden" [true, true] false]
def ExtLftCtx.NoForbidden (Γ : ExtLftCtx) (τ : Value) : Prop :=
  τ.lifetimes ∩ Γ.forbidden = ∅

/-- `{α^? ≤ γ_l | l}`: the constraints placing every lifetime of `γ⃗` above `α^?`
    (ExtForgettable-Cons-Exists). -/
@[typst "lconstrsle" [true, true] false]
def LftOptConstraint.leEach (α : Option Lifetime) (γs : List Lifetime) :
    List LftOptConstraint :=
  γs.map (fun γ => ⟨α, some γ⟩)

/-! ### Judgements

Extended subtyping `𝒟, Δ, Γ, Α, m ⊢^∃ τ ≤ τ'` (`ExtSubtype`), its
variance-indexed version `ext_subtype(𝒟, Δ, Γ, m, variance, τ, τ')`
(`ExtSubtypeV`, used by ExtSubtype-Adt) and the extended forgettable judgement
`𝒟, Δ, Γ, α^?, Α ⊢^∃_inside τ ≤ ⊥` (`ExtForgettable`) are mutually defined. The
modes are those of subtyping (`SubtypeMode`), with the helpers `share(m)`
(`SubtypeMode.share`) and `adt_mode(T_d, j, m)` (`TypeDecl.adtMode`). As in
`SubtypeM`, the rules of the figure "Additional rules for extended shared
subtyping" conclude in the mode `shared` through the equality premise
`m = shared`. -/
mutual

/-- Extended subtyping `𝒟, Δ, Γ, Α, m ⊢^∃ τ ≤ τ'`, where `Γ` is an extended
    lifetime context. -/
@[rules "Extended subtyping rules (definition)", "ExtSubtype",
  typst "jxsubtype" [true, true, true, true, true, true, true]]
inductive ExtSubtype :
    DeclCtx → TyVarCtx → ExtLftCtx → LftSet → SubtypeMode → Value → Value → Prop where
  /-- ExtSubtype-Refl -/
  | refl : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ : Value},
      v₀ = τ →
      v₁ = τ →
      Γ.NoForbidden τ →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Literal-Value -/
  | literalValue : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) →
      v₁ = lit.toType →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Trans -/
  | transRule : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ v₂ : Value},
      ExtSubtype D Δ Γ.seal Α m v₀ v₁ →
      ExtSubtype D Δ Γ.seal Α m v₁ v₂ →
      ExtSubtype D Δ Γ Α m v₀ v₂
  /-- ExtSubtype-MutableBorrow -/
  | mutBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype D Δ Γ.seal ∅ m τ'_p τ_p →
      ExtSubtype D Δ (Γ.sealIfDead α β) (LftSet.filterLe Γ.ctx α Α) m τ_c τ'_c →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-SharedBorrow -/
  | shrBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype D Δ Γ.seal ∅ m.share τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-MutableLoan -/
  | mutLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype D Δ Γ.seal Α m τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-ReservedBorrow -/
  | resBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ.ctx α α' → LftGe Γ.ctx β β' →
      Γ.NotForbidden α ∧ Γ.NotForbidden α' ∧ Γ.NotForbidden β ∧ Γ.NotForbidden β' →
      ExtSubtype D Δ Γ.seal (LftSet.filterLe Γ.ctx β Α) m τ_p τ'_p →
      ExtSubtype D Δ Γ.seal ∅ m τ'_f τ_f →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-ReservedBorrow-Activate -/
  | resBorrowActivate : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .mutBorrow β τ_f τ_p →
      m ≠ .fnptr →
      LftDead Γ.ctx α →
      Γ.NotForbidden β →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-ReservedBorrow-Right -/
  | resBorrowRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .mutBorrow β τ_f τ_p →
      v₁ = .resBorrow α τ_p β τ_f →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-ReservedLoan -/
  | resLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ.ctx α α' → LftLe Γ.ctx β β' →
      Γ.NotForbidden α ∧ Γ.NotForbidden α' ∧ Γ.NotForbidden β ∧ Γ.NotForbidden β' →
      ExtSubtype D Δ Γ.seal ∅ m τ'_p τ_p →
      ExtSubtype D Δ (Γ.sealIfDead α α') (LftSet.filterLe Γ.ctx α Α) m τ_c τ'_c →
      ExtSubtype D Δ Γ.seal Α m τ_f τ'_f →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-ReservedLoan-Activate -/
  | resLoanActivate : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α β β' : Option Lifetime}
      {τ_p τ_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .mutLoan β' τ'_f →
      m ≠ .fnptr →
      LftDead Γ.ctx α →
      LftLe Γ.ctx β β' →
      Γ.NotForbidden β ∧ Γ.NotForbidden β' →
      Compat D τ_c τ_f →
      ExtForgettable D Δ Γ none ∅ false (.mutBorrow α τ_p τ_c) →
      ExtSubtype D Δ Γ.seal Α m τ_f τ'_f →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-ReservedLoan-Dead-Right -/
  | resLoanDeadRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₀ = .mutLoan β τ_f →
      v₁ = .resLoan α τ_p τ_c β τ_f →
      m ≠ .fnptr →
      LftDead Γ.ctx α →
      Γ.NotForbidden β →
      Γ.NoForbidden τ_p →
      Γ.NoForbidden τ_c →
      Compat D τ_p τ_c →
      Compat D τ_c τ_f →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-SharedLoan -/
  | shrLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype D Δ Γ.seal (insert β Α) m τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-SharedLoan-Subsumed -/
  | shrLoanSubsumed : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      m ≠ .fnptr →
      β ∈ Α →
      LftLe Γ.ctx α β →
      Γ.NotForbidden α ∧ Γ.NotForbidden β →
      ExtSubtype D Δ Γ.seal Α m τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Box -/
  | box : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      ExtSubtype D Δ Γ Α m τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Bot -/
  | bot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      ExtForgettable D Δ Γ none Α false τ →
      Compat D τ_b τ →
      (m = .fnptr → ∃ τ'', τ = .bot τ'') →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      m ≠ .fnptr →
      LftDead Γ.ctx α →
      ExtSubtype D Δ Γ Α m τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      m ≠ .fnptr →
      LftDead Γ.ctx α →
      ExtSubtype D Δ Γ.seal Α m τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      m ≠ .fnptr →
      Γ.NotForbidden α →
      ExtSubtype D Δ (Γ.seal.kill α) Α m τ τ' →
      ExtForgettable D Δ Γ none Α true τ →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-MutableLoan-Same -/
  | mutLoanSame : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Γ.NotForbidden α →
      ExtSubtype D Δ Γ.seal Α m τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      Γ.NotForbidden α →
      ExtSubtype D Δ Γ.seal (insert α Α) m τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Tuple -/
  | tuple : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {τs τs' : List Value} {Γs : List ExtLftCtx},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      Γ.Split Γs →
      (hlenΓ : Γs.length = τs.length) →
      (∀ i (hi : i < τs.length),
        ExtSubtype D Δ Γs[i] Α m τs[i] τs'[i]) →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Adt -/
  | adt : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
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
        ExtSubtypeV D Δ Γ.seal (T_d.adtMode j m) (T_d.tyVarVariance j)
          τs[j] τs'[j]) →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Cons -/
  | cons : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value} {Γs : List ExtLftCtx},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      Γ.Split Γs →
      (hlenΓ : Γs.length = υs.length) →
      (∀ k (hk : k < υs.length), ExtSubtype D Δ Γs[k] Α m υs[k] υs'[k]) →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Cons-Adt: folding a constructor hides its existential lifetimes,
      bound to lifetimes `γ⃗` of `Γ.hide`. The substitution `σ` applied to the
      declared fields is `T_d.field_types n α'?⃗ τ'⃗ γ⃗` (`TypeDecl.fieldTypes`). -/
  | consAdt : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value} {γs : List Lifetime}
      {Γs : List ExtLftCtx},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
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
        ExtSubtype D Δ Γs[k] Α m υs[k] τf[k]) →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Adt-Struct: unfolding a structure reveals its existential
      lifetimes, bound to lifetimes `γ⃗` of `Γ.reveal`. The substitution `σ` applied
      to the declared fields is `T_d.field_types 0 α?⃗ τ⃗ γ⃗` (`TypeDecl.fieldTypes`). -/
  | adtStruct : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Value} {γs : List Lifetime}
      {Γs : List ExtLftCtx},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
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
        ExtSubtype D Δ Γs[k] Α m τf[k] υs[k]) →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-FnPtr: as Subtype-FnPtr, in the sealed context. The premises
      `closed(open(β⃗, 𝒞'))` and `closed(open(ι⃗, 𝒞))` are the same Lean-only
      artefacts as in Subtype-FnPtr. -/
  | fnPtr : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ'' Γ''' : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {τ_fn τ'_fn : Value} {γ δ : Lifetime} {n n' : Nat}
      {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
      {βs ιs : List Lifetime},
      Γ.NoForbidden τ_fn →
      Γ.NoForbidden τ'_fn →
      γ ∉ Γ.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes →
      Γ' = Γ.seal.freshBelow γ →
      Value.replaceDead Γ.ctx γ τ_fn = .fnPtr n C τs τ →
      Value.replaceDead Γ.ctx γ τ'_fn = .fnPtr n' C' τs' τ' →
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
        ExtSubtype D Δ Γ''' ∅ .fnptr (τs'[k].openBody (βs.map some))
          (τs[k].openBody (ιs.map some))) →
      ExtSubtype D Δ Γ''' ∅ .fnptr (τ.openBody (ιs.map some)) (τ'.openBody (βs.map some)) →
      ExtSubtype D Δ Γ Α m τ_fn τ'_fn
  /-- ExtSubtype-Symbolic-Elim -/
  | symbolicElim : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .lit τ_lit →
      m ≠ .fnptr →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-SymbolicSubtype -/
  | symbolicSubtype : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {s : SymbolId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .symbolic s τ'_lit →
      m ≠ .fnptr →
      ExtSubtype D Δ Γ Α m (.lit τ_lit) (.lit τ'_lit) →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-IfThenElse -/
  | ifThenElse : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ →
      v₁ = .ifThenElse s τ'₀ τ'₁ →
      ExtSubtype D Δ Γ Α m τ₀ τ'₀ →
      ExtSubtype D Δ Γ Α m τ₁ τ'₁ →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Shared-SharedLoan-Left -/
  | sharedShrLoanLeft : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      m = .shared →
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      ExtSubtype D Δ Γ.seal Α .shared τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Shared-Bot -/
  | sharedBot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ τ τ_p : Value},
      m = .shared →
      v₀ = τ →
      v₁ = .bot τ_p →
      Compat D τ τ_p →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Shared-MutableLoan-Right -/
  | sharedMutLoanRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      m = .shared →
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Γ.NotForbidden α →
      ExtSubtype D Δ (Γ.seal.kill α) Α .shared τ τ' →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Shared-ReservedLoan -/
  | sharedResLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      m = .shared →
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ.ctx α α' → LftLe Γ.ctx β β' →
      Γ.NotForbidden α ∧ Γ.NotForbidden α' ∧ Γ.NotForbidden β ∧ Γ.NotForbidden β' →
      Compat D τ_p τ'_p →
      ExtSubtype D Δ (Γ.sealIfDead α α') (LftSet.filterLe Γ.ctx α Α) .shared τ_c τ'_c →
      ExtSubtype D Δ Γ.seal Α .shared τ_f τ'_f →
      ExtSubtype D Δ Γ Α m v₀ v₁
  /-- ExtSubtype-Shared-ReservedLoan-Activate -/
  | sharedResLoanActivate : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      m = .shared →
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .mutLoan β τ_f →
      LftDead Γ.ctx α →
      Γ.NotForbidden β →
      Compat D τ_p τ_c →
      Compat D τ_c τ_f →
      ExtSubtype D Δ Γ Α m v₀ v₁

/-- `ext_subtype(𝒟, Δ, Γ, m, variance, τ, τ')`: extended subtyping in mode `m`
    indexed by a variance, at `Α = ∅`.

    Deliberately absent from `documentSections` (`DocGen/Sections.lean`): the
    reference only introduces it as an abbreviation, not as a rule figure. -/
@[rules "Variance-indexed extended subtyping", "ExtSubtypeV",
  typst "vxsubtype" [true, true, true, true, true, true, true]]
inductive ExtSubtypeV :
    DeclCtx → TyVarCtx → ExtLftCtx → SubtypeMode → Variance → Value → Value → Prop where
  /-- ExtSubtypeV-Covariant -/
  | covariant : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
      {τ τ' : Value},
      ExtSubtype D Δ Γ ∅ m τ τ' →
      ExtSubtypeV D Δ Γ m .covariant τ τ'
  /-- ExtSubtypeV-Contravariant -/
  | contravariant : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
      {τ τ' : Value},
      ExtSubtype D Δ Γ ∅ m τ' τ →
      ExtSubtypeV D Δ Γ m .contravariant τ τ'
  /-- ExtSubtypeV-Invariant -/
  | invariant : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
      {τ τ' : Value},
      ExtSubtype D Δ Γ ∅ m τ τ' →
      ExtSubtype D Δ Γ ∅ m τ' τ →
      ExtSubtypeV D Δ Γ m .invariant τ τ'

/-- The extended forgettable judgement `𝒟, Δ, Γ, α^?, Α ⊢^∃_inside τ ≤ ⊥`, where
    `α^?` is the lifetime of the innermost mutable borrow being forgotten. -/
@[rules "Extended forgettable rules (definition)", "ExtForgettable",
  typst "jxforget" [true, true, true, true, true, true, true]]
inductive ExtForgettable :
    DeclCtx → TyVarCtx → ExtLftCtx → Option Lifetime → LftSet → Bool → Value → Prop where
  /-- ExtForgettable-Subtype -/
  | subtype : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ Γ₂ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {τ τ' : Value},
      Γ.Split [Γ₁, Γ₂] →
      ExtSubtype D Δ Γ₁ Α .regular τ τ' →
      ExtForgettable D Δ Γ₂ α Α inside τ' →
      ExtForgettable D Δ Γ α Α inside τ
  /-- ExtForgettable-Var -/
  | var : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet}
      {inside : Bool} {v : Value} {a : String},
      v = .var a →
      TyVarForget Δ a →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-Box -/
  | box : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet}
      {inside : Bool} {v τ : Value},
      v = .box τ →
      ExtForgettable D Δ Γ α Α true τ →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-Literal -/
  | lit : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet}
      {inside : Bool} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-SharedBorrow -/
  | shrBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .shrBorrow β τ →
      Γ.NoForbidden (.shrBorrow β τ) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-Bot -/
  | bot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet}
      {inside : Bool} {v τ : Value},
      v = .bot τ →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-FnPtr -/
  | fnPtr : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      Γ.NoForbidden (.fnPtr n C τs τ) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-Tuple -/
  | tuple : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {τs : List Value} {Γs : List ExtLftCtx},
      v = .tuple τs →
      Γ.Split Γs →
      (hlenΓ : Γs.length = τs.length) →
      (∀ i (hi : i < τs.length), ExtForgettable D Δ Γs[i] α Α inside τs[i]) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-MutableLoan -/
  | mutLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .mutLoan β τ →
      Γ.NotForbidden β →
      ExtForgettable D Δ Γ.seal α Α inside τ →
      (inside = true ∨ LftDead Γ.ctx β) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-SharedLoan -/
  | shrLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .shrLoan β τ →
      Γ.NotForbidden β →
      ExtForgettable D Δ Γ.seal α (insert β Α) inside τ →
      (inside = true ∨ LftDead Γ.ctx β ∨
        ∃ γ ∈ Α, Γ.NotForbidden γ ∧ LftLe Γ.ctx β γ) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-MutableBorrow: the kill-step `τ_c ≤ τ_p` is checked in the
      context `⟨kill(Γ, β^?).ctx, kill(Γ, β^?).hide, ∅, Γ.consumed ∪ Γ.reveal⟩`,
      which cannot reveal, sealed if `β^? = ∅`. -/
  | mutBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {β : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow β τ_p τ_c →
      Γ.NotForbidden β →
      Γ.NoForbidden τ_p →
      ExtSubtype D Δ
        (ExtLftCtx.sealIfDead ⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩ β β)
        ∅ .regular τ_c τ_p →
      ExtForgettable D Δ (Γ.sealIfDead β β) β (LftSet.filterLe Γ.ctx β Α) true τ_c →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-ReservedBorrow -/
  | resBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {α' β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α' τ_p β τ_f →
      ExtForgettable D Δ Γ α Α inside (.mutBorrow β τ_f τ_p) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-ReservedLoan -/
  | resLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {α' β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α' τ_p τ_c β τ_f →
      ExtForgettable D Δ Γ α Α inside (.mutBorrow α' τ_p τ_c) →
      ExtForgettable D Δ Γ α Α inside (.mutLoan β τ_f) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-Adt -/
  | adt : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {T : String} {T_d : TypeDecl}
      {αs' : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs'.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hlenα : T_d.lifetimes.length = αs'.length) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (∀ i (hi : i < αs'.length), Γ.NotForbidden αs'[i]) →
      (∀ j (hj : j < τs.length), Γ.NoForbidden τs[j]) →
      AdtLftForgettable D Γ.ctx T αs' →
      (∀ j (hj : j < τs.length),
        T_d.forget[j]? = some true →
        ExtForgettable D Δ Γ.seal none ∅ false τs[j]) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-Cons -/
  | cons : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {τs υs : List Value} {Γs : List ExtLftCtx},
      v = .cons T n τs υs →
      D.HasTypeDecl T T_d →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (hn : n < T_d.constructors.length) →
      (hlenυ : υs.length = (T_d.ctor n).fields.length) →
      Γ.Split Γs →
      (hlenΓ : Γs.length = υs.length) →
      (∀ k (hk : k < υs.length), ExtForgettable D Δ Γs[k] α Α inside υs[k]) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-Cons-Exists: the existential lifetimes `γ⃗` of the constructor,
      taken from `Γ.hide`, may be assumed to outlive `α^?`. -/
  | consExists : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {τs υs : List Value} {γs : List Lifetime} {Γs : List ExtLftCtx},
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
      (∀ k (hk : k < υs.length), ExtForgettable D Δ Γs[k] α Α inside υs[k]) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-Struct. The substitution `σ` applied to the declared fields is
      `T_d.field_types 0 α'?⃗ τ⃗` (`TypeDecl.fieldTypes`, with no existential
      lifetime). -/
  | struct : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {T : String} {T_d : TypeDecl}
      {αs' : List (Option Lifetime)} {τs τf : List Value} {Γs : List ExtLftCtx},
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
        ExtForgettable D Δ Γs[k] α Α inside τf[k]) →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-Symbolic -/
  | symbolic : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      ExtForgettable D Δ Γ α Α inside v
  /-- ExtForgettable-IfThenElse -/
  | ifThenElse : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime}
      {Α : LftSet} {inside : Bool} {v τ₀ τ₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ →
      ExtForgettable D Δ Γ α Α inside τ₀ →
      ExtForgettable D Δ Γ α Α inside τ₁ →
      ExtForgettable D Δ Γ α Α inside v

end

/-- Extended environment subtyping `𝒟, Δ, Γ ⊢^∃ Ω ≤ Ω'`: the environment is split
    between the bindings (`doc/BC/07-extended-subtyping.typ`), structurally as
    environment subtyping (`EnvSubtype`):
    `𝒟, Δ, Γ ⊢^∃ [] ≤ [] ::= true`,
    `𝒟, Δ, Γ ⊢^∃ (x ↦ τ :: Ω) ≤ (x' ↦ τ' :: Ω') ::= x = x' ∧ ∃ Γ₁ Γ₂. Γ = Γ₁ ⊎ Γ₂ ∧
      𝒟, Δ, Γ₁, ∅, regular ⊢^∃ τ ≤ τ' ∧ 𝒟, Δ, Γ₂ ⊢^∃ Ω ≤ Ω'`, and `false` otherwise. -/
@[typst "jxsubenv" [true, true, true, true, true]]
def ExtEnvSubtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (Ω Ω' : Env) : Prop :=
  match Ω, Ω' with
  | ⟨[]⟩, ⟨[]⟩ => True
  | ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩ =>
      x = x' ∧ ∃ Γ₁ Γ₂, Γ.Split [Γ₁, Γ₂] ∧
        ExtSubtype D Δ Γ₁ ∅ .regular τ τ' ∧ ExtEnvSubtype D Δ Γ₂ ⟨Ω⟩ ⟨Ω'⟩
  | _, _ => False

/-! ### DocGen annotations -/
attribute [typst "lxquad" [true, true, true, true] false] ExtLftCtx.mk
attribute [typst "lxctximplicit" [true] false] ExtLftCtx.ctx
attribute [docRule "Refl"] ExtSubtype.refl
attribute [docRule "Literal-Value"] ExtSubtype.literalValue
attribute [docRule "Trans"] ExtSubtype.transRule
attribute [docRule "MutableBorrow"] ExtSubtype.mutBorrow
attribute [docRule "SharedBorrow"] ExtSubtype.shrBorrow
attribute [docRule "MutableLoan"] ExtSubtype.mutLoan
attribute [docRule "ReservedBorrow"] ExtSubtype.resBorrow
attribute [docRule "ReservedBorrow-Activate"] ExtSubtype.resBorrowActivate
attribute [docRule "ReservedBorrow-Right"] ExtSubtype.resBorrowRight
attribute [docRule "ReservedLoan"] ExtSubtype.resLoan
attribute [docRule "ReservedLoan-Activate"] ExtSubtype.resLoanActivate
attribute [docRule "ReservedLoan-Dead-Right"] ExtSubtype.resLoanDeadRight
attribute [docRule "SharedLoan"] ExtSubtype.shrLoan
attribute [docRule "SharedLoan-Subsumed"] ExtSubtype.shrLoanSubsumed
attribute [docRule "Box"] ExtSubtype.box
attribute [docRule "Bot"] ExtSubtype.bot
attribute [docRule "MutableLoan-Dead-Left"] ExtSubtype.mutLoanDeadLeft
attribute [docRule "SharedLoan-Dead-Left"] ExtSubtype.shrLoanDeadLeft
attribute [docRule "MutableLoan-Right"] ExtSubtype.mutLoanRight
attribute [docRule "MutableLoan-Same"] ExtSubtype.mutLoanSame
attribute [docRule "SharedLoan-Right"] ExtSubtype.shrLoanRight
attribute [docRule "Tuple"] ExtSubtype.tuple
attribute [docRule "Adt"] ExtSubtype.adt
attribute [docRule "Cons"] ExtSubtype.cons
attribute [docRule "Cons-Adt"] ExtSubtype.consAdt
attribute [docRule "Adt-Struct"] ExtSubtype.adtStruct
attribute [docRule "FnPtr", docKeepEqualities] ExtSubtype.fnPtr
attribute [docRule "Symbolic-Elim"] ExtSubtype.symbolicElim
attribute [docRule "SymbolicSubtype"] ExtSubtype.symbolicSubtype
attribute [docRule "IfThenElse"] ExtSubtype.ifThenElse
-- The shared-mode rules must stay the last `docRule` registrations of `ExtSubtype`:
-- `docFigure` starts the figure at the first of them.
attribute [docRule "Shared-SharedLoan-Left",
  docFigure "Additional rules for extended shared subtyping"]
  ExtSubtype.sharedShrLoanLeft
attribute [docRule "Shared-Bot"] ExtSubtype.sharedBot
attribute [docRule "Shared-MutableLoan-Right"] ExtSubtype.sharedMutLoanRight
attribute [docRule "Shared-ReservedLoan"] ExtSubtype.sharedResLoan
attribute [docRule "Shared-ReservedLoan-Activate"] ExtSubtype.sharedResLoanActivate
attribute [docRule "Covariant"] ExtSubtypeV.covariant
attribute [docRule "Contravariant"] ExtSubtypeV.contravariant
attribute [docRule "Invariant"] ExtSubtypeV.invariant
attribute [docRule "Subtype"] ExtForgettable.subtype
attribute [docRule "Var"] ExtForgettable.var
attribute [docRule "Box"] ExtForgettable.box
attribute [docRule "Literal"] ExtForgettable.lit
attribute [docRule "SharedBorrow"] ExtForgettable.shrBorrow
attribute [docRule "Bot"] ExtForgettable.bot
attribute [docRule "FnPtr"] ExtForgettable.fnPtr
attribute [docRule "Tuple"] ExtForgettable.tuple
attribute [docRule "MutableLoan"] ExtForgettable.mutLoan
attribute [docRule "SharedLoan"] ExtForgettable.shrLoan
attribute [docRule "MutableBorrow"] ExtForgettable.mutBorrow
attribute [docRule "ReservedBorrow"] ExtForgettable.resBorrow
attribute [docRule "ReservedLoan"] ExtForgettable.resLoan
attribute [docRule "Adt"] ExtForgettable.adt
attribute [docRule "Cons"] ExtForgettable.cons
attribute [docRule "Cons-Exists"] ExtForgettable.consExists
attribute [docRule "Struct"] ExtForgettable.struct
attribute [docRule "Symbolic"] ExtForgettable.symbolic
attribute [docRule "IfThenElse"] ExtForgettable.ifThenElse

end BorrowCheck.BC

end
