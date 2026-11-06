module

public import BorrowCheck.BC.Compatibility
public import BorrowCheck.BC.TypeVariable
public import BorrowCheck.BC.Termination
public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- A set of optional free lifetimes (`doc/BC/06-subtyping.typ`).

    Used as the index `Α` of the subtyping judgement, where it records the
    lifetimes of the *target*-side shared loans enclosing the current position.
    Dereferencing a shared borrow, and the promised types of borrows and
    reserved borrows, reset it; the current value of a mutable borrow or of a
    reserved loan, and the reserved type of a reserved borrow (at its borrow
    lifetime), filter it (`LftSet.filterLe`). -/
abbrev LftSet := Finset (Option Lifetime)

open Classical in
/-- `filter_{Γ,α}(Α)`: the live lifetimes shorter than both `α` and a
    (non-empty) lifetime of `Α`, lifted to optional lifetimes; empty when `α` is
    empty. The current value of a mutable borrow or reserved loan of lifetime
    `α`, and the reserved type of a reserved borrow of borrow lifetime `α`, are
    subtyped under this set. -/
@[typst "plftfilter" [true, true, true] false]
noncomputable def LftSet.filterLe (Γ : LftCtx) (α : Option Lifetime) (Α : LftSet) : LftSet :=
  match α with
  | none => ∅
  | some α =>
      (Γ.live.filter (fun γ => LftLe Γ (some γ) (some α) ∧
        ∃ β, some β ∈ Α ∧ LftLe Γ (some γ) (some β))).image
        (fun γ => some γ)

open Classical in
/-- The members of `Α` that are valid (empty or live) in `Γ`. -/
@[typst "plftvalidset" [true, true] false]
noncomputable def LftSet.validIn (Γ : LftCtx) (Α : LftSet) : LftSet :=
  Α.filter (LftLiveOpt Γ)

/-- `lifetime_comp(Γ, variance, α?, β?)`: compare two optional lifetimes according
    to the variance declared for the corresponding binder of an ADT.

    A lifetime position is *covariant* when subtyping may only make the lifetime
    shorter — as for the lifetime of a borrow — and *contravariant* when it may
    only make it longer — as for the lifetime of a loan. This is the usual
    convention (the one Rust uses for the lifetime of a reference), and hence the
    opposite of `LftLe`, under which a dead lifetime is the smallest element. -/
@[typst "vlftcomp" [true, true, true, true] false]
def LftComp (Γ : LftCtx) : Variance → Option Lifetime → Option Lifetime → Prop
  | .covariant, α, β => LftGe Γ α β
  | .contravariant, α, β => LftLe Γ α β
  | .invariant, α, β => LftEq Γ α β

/-- `adt_lft_forgettable(𝒟, Γ, T, α?⃗)`: the ambient lifetime context entails every
    lifetime constraint declared by `T`, at the instantiated lifetime arguments. -/
@[typst "padtlftforgettable" [true, true, true, true] false]
def AdtLftForgettable (D : DeclCtx) (Γ : LftCtx) (T : String)
    (αs : List (Option Lifetime)) : Prop :=
  ∃ T_d : TypeDecl, D.HasTypeDecl T T_d ∧
    ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter)
        (T_d.lftArg αs c.longer)
/-- The mode `m ∈ {regular, shared, fnptr}` of the subtyping judgement
    (`doc/BC/06-subtyping.typ`). The shared mode compares the types seen through a
    shared borrow and admits the additional rules Subtype-Shared-*. The `fnptr`
    mode compares the types inside function pointers and the ADT arguments at
    `Call` parameters: it forbids the rules that read deadness or
    forgettability. -/
inductive SubtypeMode where
  /-- `regular` -/
  | regular
  /-- `shared` -/
  | shared
  /-- `fnptr` -/
  | fnptr
  deriving DecidableEq, Repr

attribute [typst "mregular"] SubtypeMode.regular
attribute [typst "mshared"] SubtypeMode.shared
attribute [typst "mfnptr"] SubtypeMode.fnptr

/-- `share(m)`: the mode under a shared borrow (`doc/BC/06-subtyping.typ`). -/
@[typst "pshare" [true] false]
def SubtypeMode.share (m : SubtypeMode) : SubtypeMode :=
  if m = .fnptr then .fnptr else .shared

/-- `adt_mode(T_d, j, m)`: the mode of the `j`-th type argument of an ADT
    (`doc/BC/06-subtyping.typ`). -/
@[typst "padtmode" [true, true, true] false]
def TypeDecl.adtMode (T_d : TypeDecl) (j : Nat) (m : SubtypeMode) : SubtypeMode :=
  if T_d.callClause j = true then .fnptr else m

/-! Subtyping `𝒟, Δ, Γ, Α, m ⊢ τ ≤ τ'` (`SubtypeM`), its variance-indexed version
`subtype(𝒟, Δ, Γ, m, variance, τ, τ')` (`SubtypeMV`, used by Subtype-Adt) and
forgettability `𝒟, Δ, Γ, Α ⊢_inside τ ≤ ⊥` (`Forgettable`, mode-free: its subtyping
premise is regular) are mutually defined.

The reference abbreviations are defined after the mutual block: regular subtyping
`Subtype` (`𝒟, Δ, Γ, Α ⊢ τ ≤ τ'`, mode `regular`), shared subtyping `SharedSubtype`
(`𝒟, Δ, Γ ⊢ τ ≤^& τ'`, mode `shared` at `Α = ∅`), and their variance-indexed
versions `SubtypeV` and `SharedSubtypeV`. Inside the mutual block they cannot be
used, so the premises written with them in the reference (`≤` in
Forgettable-MutableBorrow) are stated with their definitions; the document
generator renders them back through the abbreviations (`@[typstFold]`). -/
mutual

/-- Subtyping `𝒟, Δ, Γ, Α, m ⊢ τ ≤ τ'`. The mode `m` is an index: it is threaded
    through every subtyping premise, except the premise of Subtype-SharedBorrow (at
    `share(m)`), those of Subtype-Adt (at `adt_mode(T_d, j, m)`) and those of
    Subtype-FnPtr (at `fnptr`); the shared-only rules (`shared*`, figure "Additional rules
    for shared subtyping") take the equality premise `m = shared`. The constructors live
    in the `SubtypeM` namespace (not `Subtype`, which is the regular-mode abbreviation). -/
@[rules "Subtyping rules", "Subtype", typst "jmsubtype" [true, true, true, true, true, true, true]]
inductive SubtypeM :
    DeclCtx → TyVarCtx → LftCtx → LftSet → SubtypeMode → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ τ : Value},
      v₀ = τ →
      SubtypeM D Δ Γ Α m v₀ τ
  /-- Subtype-Trans -/
  | transRule : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ v₂ : Value},
      SubtypeM D Δ Γ Α m v₀ v₁ →
      SubtypeM D Δ Γ Α m v₁ v₂ →
      SubtypeM D Δ Γ Α m v₀ v₂
  | literalValue : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {lit : Literal.Val},
      v₀ = .lit (.val lit) →
      v₁ = lit.toType →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →            -- β ≤ α
      SubtypeM D Δ Γ ∅ m τ'_p τ_p →     -- τ'_p ≤ τ_p
      SubtypeM D Δ Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c → -- τ_c ≤ τ'_c
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-SharedBorrow (the inner types are compared at `Α = ∅` in the mode
      `share(m)`: shared subtyping `𝒟, Δ, Γ ⊢ τ ≤^& τ'` outside the `fnptr` mode) -/
  | shrBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SubtypeM D Δ Γ ∅ m.share τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      SubtypeM D Δ Γ (insert β Α) m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedBorrow -/
  | resBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeM D Δ Γ (LftSet.filterLe Γ β Α) m τ_p τ'_p →
      SubtypeM D Δ Γ ∅ m τ'_f τ_f →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedBorrow-Activate -/
  | resBorrowActivate : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .mutBorrow β τ_f τ_p →
      m ≠ .fnptr →
      LftDead Γ α →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedBorrow-Right -/
  | resBorrowRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v₀ = .mutBorrow β τ_f τ_p →
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedLoan -/
  | resLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeM D Δ Γ ∅ m τ'_p τ_p →
      SubtypeM D Δ Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c →
      SubtypeM D Δ Γ Α m τ_f τ'_f →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedLoan-Activate -/
  | resLoanActivate : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .mutLoan β τ_f →
      m ≠ .fnptr →
      LftDead Γ α →
      Compat D τ_c τ_f →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedLoan-Dead-Right -/
  | resLoanDeadRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v₀ = .mutLoan β τ_f →
      v₁ = .resLoan α τ_p τ_c β τ_f →
      m ≠ .fnptr →
      LftDead Γ α →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-SharedLoan-Subsumed: an enclosing shared loan of the *target*, of a
      longer lifetime, already accounts for this one, so it may be dropped. -/
  | shrLoanSubsumed : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      m ≠ .fnptr →
      β ∈ Α →
      LftLe Γ α β →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SubtypeM D Δ Γ Α m τs[i] τs'[i]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      Forgettable D Δ Γ Α false τ →
      Compat D τ_b τ →
      (m = .fnptr → ∃ τ'', τ = .bot τ'') →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      m ≠ .fnptr →
      LftDead Γ α →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      m ≠ .fnptr →
      LftDead Γ α →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-MutableLoan-RightForget -/
  | mutLoanRightForget : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      m ≠ .fnptr →
      SubtypeM D Δ (Γ.kill α) Α m τ τ' →
      Forgettable D Δ Γ Α true τ →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SubtypeM D Δ Γ (insert α Α) m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ_0 τ_p τ_c : Value},
      v₀ = τ_0 →
      v₁ = .mutBorrow α τ_p τ_c →
      m ≠ .fnptr →
      LftDead Γ α →
      Forgettable D Δ Γ Α false τ_0 →
      Compat D τ_p τ_c →
      Compat D τ_0 (.mutBorrow α τ_p τ_c) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ_0 τ : Value},
      v₀ = τ_0 →
      v₁ = .shrBorrow α τ →
      m ≠ .fnptr →
      LftDead Γ α →
      Forgettable D Δ Γ Α false τ_0 →
      Compat D τ_0 (.shrBorrow α τ) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Adt -/
  | adt : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      -- the argument lists keep their lengths; that they match the arity
      -- declared for `T` is given by the well-formedness of the value
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Cons -/
  | cons : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeM D Δ Γ Α m υs[k] υs'[k]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Cons-Adt -/
  | consAdt : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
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
      (∀ k (hk : k < υs.length), SubtypeM D Δ Γ Α m υs[k] τf[k]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Adt-Struct -/
  | adtStruct : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      -- the source is unfolded at its *own* arguments
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SubtypeM D Δ Γ Α m τf[k] υs[k]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-FnPtr: inputs are compared contravariantly and the output covariantly,
      at `Α = ∅` and mode `fnptr`,
      after replacing `∅` and every dead free lifetime of both
      types by one fresh `γ` (`Value.replaceDead`), with `Γ'` the extension of `Γ`
      with `γ` below its live lifetimes (`LftCtx.freshBelow`). The bound lifetimes of
      the target are opened with fresh `β⃗` (`Γ'' = Γ' ∪ {β⃗, open(β⃗, C')}`), those of
      the source are instantiated with lifetimes `ι⃗` live in `Γ'''`, `Γ''` extended
      with a fresh `δ` below its live lifetimes, in which the types are compared. The
      premises `closed(open(β⃗, C'))` and `closed(open(ι⃗, C))` are Lean-only artefacts:
      `Γ' ∪ {β⃗, open(β⃗, C')}` and `Γ''' ⊢ open(ι⃗, C)` are only defined on constraints between optional free lifetimes
      (`doc/BC/01-grammar.typ`, ⚠ Convention), to which `open` converts them
      (`LftVarConstraint.openFree`). -/
  | fnPtr : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ'' Γ''' : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {τ_fn τ'_fn : Value} {γ δ : Lifetime} {n n' : Nat} {C C' : List LftVarConstraint}
      {τs τs' : List Value} {τ τ' : Value} {βs ιs : List Lifetime},
      γ ∉ Γ.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes →
      Γ' = Γ.freshBelow γ →
      Value.replaceDead Γ γ τ_fn = .fnPtr n C τs τ →
      Value.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ' →
      (hlen : τs.length = τs'.length) →
      Fresh n' βs (Γ'.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') →
      Γ'' = Γ'.extend βs (LftVarConstraint.openFree (βs.map some) C') →
      δ ∉ Γ''.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes →
      Γ''' = Γ''.freshBelow δ →
      ιs.length = n →
      (∀ ι ∈ ιs, LftLive Γ''' ι) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C) →
      Γ'''.SatisfiesList (LftVarConstraint.openFree (ιs.map some) C) →
      (∀ k (hk : k < τs.length),
        SubtypeM D Δ Γ''' ∅ .fnptr (τs'[k].openBody (βs.map some))
          (τs[k].openBody (ιs.map some))) →
      SubtypeM D Δ Γ''' ∅ .fnptr (τ.openBody (ιs.map some)) (τ'.openBody (βs.map some)) →
      SubtypeM D Δ Γ Α m τ_fn τ'_fn
  | symbolicElim : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .lit τ_lit →
      m ≠ .fnptr →
      SubtypeM D Δ Γ Α m v₀ v₁
  | symbolicSubtype : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {s : SymbolId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .symbolic s τ'_lit →
      m ≠ .fnptr →
      SubtypeM D Δ Γ Α m (.lit τ_lit) (.lit τ'_lit) →
      SubtypeM D Δ Γ Α m v₀ v₁
  | ifThenElse : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      v₀ = .ifThenElse s τ₀ τ₁ →
      v₁ = .ifThenElse s τ'₀ τ'₁ →
      SubtypeM D Δ Γ Α m τ₀ τ'₀ →
      SubtypeM D Δ Γ Α m τ₁ τ'₁ →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Shared-SharedLoan-Left (no dead premise) -/
  | sharedShrLoanLeft : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      m = .shared →
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      SubtypeM D Δ Γ Α .shared τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Shared-Bot (no forgettability premise) -/
  | sharedBot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ τ_p : Value},
      m = .shared →
      v₀ = τ →
      v₁ = .bot τ_p →
      Compat D τ τ_p →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Shared-MutableBorrow-Dead-Right (no forgettability premise) -/
  | sharedMutBorrowDeadRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ_0 τ_p τ_c : Value},
      m = .shared →
      v₀ = τ_0 →
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Compat D τ_0 (.mutBorrow α τ_p τ_c) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Shared-SharedBorrow-Dead-Right (no forgettability premise) -/
  | sharedShrBorrowDeadRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ_0 τ : Value},
      m = .shared →
      v₀ = τ_0 →
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Compat D τ_0 (.shrBorrow α τ) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Shared-MutableLoan-Right (no forgettability premise) -/
  | sharedMutLoanRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α : Option Lifetime} {τ τ' : Value},
      m = .shared →
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeM D Δ (Γ.kill α) Α .shared τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Shared-ReservedLoan (the promised types are only compatible) -/
  | sharedResLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value},
      m = .shared →
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      Compat D τ_p τ'_p →
      SubtypeM D Δ Γ (LftSet.filterLe Γ α Α) .shared τ_c τ'_c →
      SubtypeM D Δ Γ Α .shared τ_f τ'_f →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Shared-ReservedLoan-Activate (no forgettability premise) -/
  | sharedResLoanActivate : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      m = .shared →
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .mutLoan β τ_f →
      LftDead Γ α →
      Compat D τ_p τ_c →
      Compat D τ_c τ_f →
      SubtypeM D Δ Γ Α m v₀ v₁

/-- `subtype(𝒟, Δ, Γ, m, variance, τ, τ')`: subtyping in mode `m` indexed by a
    variance, at `Α = ∅`. Invariance is the equivalence `𝒟, Δ, Γ, m ⊢ τ ≡ τ'`
    (`EquivTypeM`, spelled out: it cannot be used inside the mutual block).

    Deliberately absent from `documentSections` (`DocGen/Sections.lean`): the
    reference only introduces it as an abbreviation, not as a rule figure. -/
@[rules "Variance-indexed subtyping", "SubtypeV", typst "vmsubtype" [true, true, true, true, true, true, true]]
inductive SubtypeMV :
    DeclCtx → TyVarCtx → LftCtx → SubtypeMode → Variance → Value → Value → Prop where
  /-- SubtypeV-Covariant -/
  | covariant : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Value},
      SubtypeM D Δ Γ ∅ m τ τ' →
      SubtypeMV D Δ Γ m .covariant τ τ'
  /-- SubtypeV-Contravariant -/
  | contravariant : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Value},
      SubtypeM D Δ Γ ∅ m τ' τ →
      SubtypeMV D Δ Γ m .contravariant τ τ'
  /-- SubtypeV-Invariant -/
  | invariant : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Value},
      SubtypeM D Δ Γ ∅ m τ τ' →
      SubtypeM D Δ Γ ∅ m τ' τ →
      SubtypeMV D Δ Γ m .invariant τ τ'

@[rules "Forgettable rules", "Forgettable", typst "jforgetbc" [true, true, true, true, true, true]]
inductive Forgettable :
    DeclCtx → TyVarCtx → LftCtx → LftSet → Bool → Value → Prop where
  /-- Forgettable-Subtype -/
  | subtype : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {τ τ' : Value},
      SubtypeM D Δ Γ Α .regular τ τ' →
      Forgettable D Δ Γ Α inside τ' →
      Forgettable D Δ Γ Α inside τ
  /-- Forgettable-Var -/
  | var : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Value} {name : String},
      v = .var name →
      TyVarForget Δ name →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Box -/
  | box : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v τ : Value},
      v = .box τ →
      Forgettable D Δ Γ Α true τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Tuple -/
  | tuple : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length),
        Forgettable D Δ Γ Α inside τs[i]) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Literal -/
  | lit : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Value}
      {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-MutableBorrow -/
  | mutBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Value}
      {β : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow β τ_p τ_c →
      SubtypeM D Δ (Γ.kill β) ∅ .regular τ_c τ_p →
      Forgettable D Δ Γ (LftSet.filterLe Γ β Α) true τ_c →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Value}
      {β : Option Lifetime} {τ : Value},
      v = .shrBorrow β τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .mutLoan β τ →
      Forgettable D Δ Γ Α inside τ →
      (inside = true ∨ LftDead Γ β) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-SharedLoan.

      A shared loan is forgettable when we are inside a mutable borrow or a box, when its
      lifetime is dead, or when it is *subsumed* by an enclosing target-side
      shared loan recorded in `Α` — the same side condition as
      `Subtype-SharedLoan-Subsumed`. -/
  | shrLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .shrLoan β τ →
      Forgettable D Δ Γ (insert β Α) inside τ →
      (inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-ReservedBorrow -/
  | resBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      Forgettable D Δ Γ Α inside (.mutBorrow β τ_f τ_p) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-ReservedLoan -/
  | resLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      Forgettable D Δ Γ Α inside (.mutBorrow α τ_p τ_c) →
      Forgettable D Δ Γ Α inside (.mutLoan β τ_f) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Adt -/
  | adt : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      /- The value is applied at the declared arity. Substitution into a
         declared field type is positional, so without this the clause premise
         below would say nothing about the type variables left unsubstituted. -/
      (hlenα : T_d.lifetimes.length = αs.length) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      AdtLftForgettable D Γ T αs →
      (∀ j (hj : j < τs.length),
        T_d.forgetClause j = true →
        Forgettable D Δ Γ ∅ false τs[j]) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Cons -/
  | cons : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {τs υs : List Value},
      v = .cons T n τs υs →
      D.HasTypeDecl T T_d →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (hn : n < T_d.constructors.length) →
      (hlenυ : υs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < υs.length), Forgettable D Δ Γ Α inside υs[k]) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Struct -/
  | struct : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τf : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hlenα : T_d.lifetimes.length = αs.length) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      T_d.constructors.length = 1 →
      T_d.fieldTypes 0 αs τs = τf →
      (∀ k (hk : k < τf.length), Forgettable D Δ Γ Α inside τf[k]) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Bot -/
  | bot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v τ : Value},
      v = .bot τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-FnPtr -/
  | fnPtr : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      Forgettable D Δ Γ Α inside v
  | symbolic : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      Forgettable D Δ Γ Α inside v
  | ifThenElse : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v τ₀ τ₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ →
      Forgettable D Δ Γ Α inside τ₀ →
      Forgettable D Δ Γ Α inside τ₁ →
      Forgettable D Δ Γ Α inside v


end

/-- Regular subtyping `𝒟, Δ, Γ, Α ⊢ τ ≤ τ'` ::= `𝒟, Δ, Γ, Α, regular ⊢ τ ≤ τ'`. -/
@[typst "jsubtype" [true, true, true, true, true, true], typstFold]
abbrev Subtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (τ τ' : Value) : Prop :=
  SubtypeM D Δ Γ Α .regular τ τ'

/-- Shared subtyping `𝒟, Δ, Γ ⊢ τ ≤^& τ'` ::= `𝒟, Δ, Γ, ∅, shared ⊢ τ ≤ τ'`. -/
@[typst "jssubtype" [true, true, true, true, true], typstFold]
abbrev SharedSubtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ τ' : Value) : Prop :=
  SubtypeM D Δ Γ ∅ .shared τ τ'

/-- `subtype(𝒟, Δ, Γ, variance, τ, τ')` ::= `subtype(𝒟, Δ, Γ, regular, variance, τ, τ')`. -/
@[typst "vsubtype" [true, true, true, true, true, true], typstFold]
abbrev SubtypeV (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Variance) (τ τ' : Value) : Prop :=
  SubtypeMV D Δ Γ .regular v τ τ'

/-- `shared_subtype(𝒟, Δ, Γ, variance, τ, τ')` ::=
    `subtype(𝒟, Δ, Γ, shared, variance, τ, τ')`. -/
@[typst "vssubtype" [true, true, true, true, true, true], typstFold]
abbrev SharedSubtypeV (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Variance)
    (τ τ' : Value) : Prop :=
  SubtypeMV D Δ Γ .shared v τ τ'

/-- Type equivalence in mode `m`: `𝒟, Δ, Γ, m ⊢ τ ≡ τ'` ::=
    `𝒟, Δ, Γ, ∅, m ⊢ τ ≤ τ'` and `𝒟, Δ, Γ, ∅, m ⊢ τ' ≤ τ`. -/
@[typst "jmequiv" [true, true, true, true, true, true]]
def EquivTypeM (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : SubtypeMode) (τ τ' : Value) :
    Prop :=
  SubtypeM D Δ Γ ∅ m τ τ' ∧ SubtypeM D Δ Γ ∅ m τ' τ

/-- Type equivalence `𝒟, Δ, Γ ⊢ τ ≡ τ'` ::= `𝒟, Δ, Γ, regular ⊢ τ ≡ τ'`. -/
@[typst "jequiv" [true, true, true, true, true], typstFold]
def EquivType (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ₁ τ₂ : Value) : Prop :=
  EquivTypeM D Δ Γ .regular τ₁ τ₂

/-- Shared type equivalence `𝒟, Δ, Γ ⊢ τ ≡^& τ'` ::= `𝒟, Δ, Γ, shared ⊢ τ ≡ τ'`. -/
@[typst "jsequiv" [true, true, true, true, true], typstFold]
def SharedEquivType (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ τ' : Value) : Prop :=
  EquivTypeM D Δ Γ .shared τ τ'



/-- `Γ ⊢ valid(C)`: the endpoints of the lifetime constraints `C` are valid
    (`doc/BC/04-lifetimes.typ`, *Definition (valid lifetimes constraints)*).
    The quantification `∀ (α? ≤ β?) ∈ C` ranges over constraints between
    optional *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention): every
    constraint of `C` must be one (`LftVarConstraint` also allows bound
    endpoints), whose endpoints are valid. -/
@[typst "jallvalid" [true, true]]
def LftVarConstraint.AllValid (Γ : LftCtx) (C : List LftVarConstraint) : Prop :=
  ∀ c ∈ C, ∃ α β : Option Lifetime, c = ⟨α, β⟩ ∧ LftLiveOpt Γ α ∧ LftLiveOpt Γ β

/-- `Γ ⊢ live(C)`: the endpoints of the lifetime constraints `C` are live
    (`doc/BC/04-lifetimes.typ`, § Liveness, validity, and types with all-valid
    lifetimes). As for `LftVarConstraint.AllValid`, the endpoints range over
    optional free lifetimes. -/
@[typst "jalllive" [true, true]]
def LftVarConstraint.AllLive (Γ : LftCtx) (C : List LftVarConstraint) : Prop :=
  ∀ c ∈ C, ∃ α β : Option Lifetime, c = ⟨α, β⟩ ∧ LftLiveNonempty Γ α ∧ LftLiveNonempty Γ β

/-- `Γ ⊢ valid(τ)` — every lifetime occurring in `τ` is empty or live under `Γ`.
    Bottom and unfolded constructor layout annotations are ignored. The binder of
    a function pointer is opened with fresh lifetimes, made live.
    See `doc/BC/04-lifetimes.typ`, *Definition (all lifetimes are valid)*.

    The reference defines `valid` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). -/
@[rules "Types with all-valid lifetimes", "Valid", typst "jallvalid" [true, true]]
inductive Value.AllValidLifetimes : LftCtx → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      AllValidLifetimes Γ v
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      AllValidLifetimes Γ v
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), AllValidLifetimes Γ τs[i]) →
      AllValidLifetimes Γ v
  | mutBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftLiveOpt Γ α →
      AllValidLifetimes Γ τ_p →
      AllValidLifetimes Γ τ_c →
      AllValidLifetimes Γ v
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftLiveOpt Γ α →
      AllValidLifetimes Γ τ →
      AllValidLifetimes Γ v
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      LftLiveOpt Γ α →
      AllValidLifetimes Γ τ →
      AllValidLifetimes Γ v
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      LftLiveOpt Γ α →
      AllValidLifetimes Γ τ →
      AllValidLifetimes Γ v
  | resBorrow : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLiveOpt Γ α →
      LftLiveOpt Γ β →
      AllValidLifetimes Γ τ_p →
      AllValidLifetimes Γ τ_f →
      AllValidLifetimes Γ v
  | resLoan : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLiveOpt Γ α →
      LftLiveOpt Γ β →
      AllValidLifetimes Γ τ_p →
      AllValidLifetimes Γ τ_c →
      AllValidLifetimes Γ τ_f →
      AllValidLifetimes Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      AllValidLifetimes Γ τ →
      AllValidLifetimes Γ v
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (∀ i (hi : i < αs.length), LftLiveOpt Γ αs[i]) →
      (∀ j (hj : j < τs.length), AllValidLifetimes Γ τs[j]) →
      AllValidLifetimes Γ v
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), AllValidLifetimes Γ υs[k]) →
      AllValidLifetimes Γ v
  | bot : ∀ {Γ : LftCtx} {v τ : Value},
      v = .bot τ →
      AllValidLifetimes Γ v
  | symbolic : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      AllValidLifetimes Γ v
  | ifThenElse : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      AllValidLifetimes Γ τ₀ →
      AllValidLifetimes Γ τ₁ →
      AllValidLifetimes Γ v
  | fnPtr : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.lifetimes) →
      LftVarConstraint.AllValid (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C) →
      (∀ i (hi : i < τs.length),
        AllValidLifetimes (Γ.addLives βs) (τs[i].openBody (βs.map some))) →
      AllValidLifetimes (Γ.addLives βs) (τ.openBody (βs.map some)) →
      AllValidLifetimes Γ v

/-- `Γ ⊢ valid(τ⃗)`: `Γ ⊢ valid(τ)` lifted pointwise to lists of types
    (`doc/BC/04-lifetimes.typ`). -/
@[typst "jallvalid" [true, true]]
def Values.AllValidLifetimes (Γ : LftCtx) (τs : List Value) : Prop :=
  ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ

/-- `Γ ⊢ live(τ)` — like `Value.AllValidLifetimes`, except that every lifetime
    occurring in `τ` must be *live* (in particular, not `∅`) under `Γ`, including
    the lifetimes of the constraints of function pointers.
    See `doc/BC/04-lifetimes.typ`. The reference only spells out the
    function-pointer case and defines the others "similarly to `valid`": there is
    one constructor per equation of `valid`, liveness replacing validity. -/
@[rules "Types with all-live lifetimes", "Live", typst "jalllive" [true, true]]
inductive Value.AllLiveLifetimes : LftCtx → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      AllLiveLifetimes Γ v
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      AllLiveLifetimes Γ v
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), AllLiveLifetimes Γ τs[i]) →
      AllLiveLifetimes Γ v
  | mutBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftLiveNonempty Γ α →
      AllLiveLifetimes Γ τ_p →
      AllLiveLifetimes Γ τ_c →
      AllLiveLifetimes Γ v
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftLiveNonempty Γ α →
      AllLiveLifetimes Γ τ →
      AllLiveLifetimes Γ v
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      LftLiveNonempty Γ α →
      AllLiveLifetimes Γ τ →
      AllLiveLifetimes Γ v
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      LftLiveNonempty Γ α →
      AllLiveLifetimes Γ τ →
      AllLiveLifetimes Γ v
  | resBorrow : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLiveNonempty Γ α →
      LftLiveNonempty Γ β →
      AllLiveLifetimes Γ τ_p →
      AllLiveLifetimes Γ τ_f →
      AllLiveLifetimes Γ v
  | resLoan : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLiveNonempty Γ α →
      LftLiveNonempty Γ β →
      AllLiveLifetimes Γ τ_p →
      AllLiveLifetimes Γ τ_c →
      AllLiveLifetimes Γ τ_f →
      AllLiveLifetimes Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      AllLiveLifetimes Γ τ →
      AllLiveLifetimes Γ v
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (∀ i (hi : i < αs.length), LftLiveNonempty Γ αs[i]) →
      (∀ j (hj : j < τs.length), AllLiveLifetimes Γ τs[j]) →
      AllLiveLifetimes Γ v
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), AllLiveLifetimes Γ υs[k]) →
      AllLiveLifetimes Γ v
  | bot : ∀ {Γ : LftCtx} {v τ : Value},
      v = .bot τ →
      AllLiveLifetimes Γ v
  | symbolic : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      AllLiveLifetimes Γ v
  | ifThenElse : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      AllLiveLifetimes Γ τ₀ →
      AllLiveLifetimes Γ τ₁ →
      AllLiveLifetimes Γ v
  | fnPtr : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.lifetimes) →
      LftVarConstraint.AllLive (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C) →
      (∀ i (hi : i < τs.length),
        AllLiveLifetimes (Γ.addLives βs) (τs[i].openBody (βs.map some))) →
      AllLiveLifetimes (Γ.addLives βs) (τ.openBody (βs.map some)) →
      AllLiveLifetimes Γ v

/-- `Γ ⊢ live(τ⃗)`: `Γ ⊢ live(τ)` lifted pointwise to lists of types. -/
@[typst "jalllive" [true, true]]
def Values.AllLiveLifetimes (Γ : LftCtx) (τs : List Value) : Prop :=
  ∀ τ ∈ τs, Value.AllLiveLifetimes Γ τ

/-- `frozen_lifetimes(Γ, τ)` — every lifetime occurrence of `τ` is empty or
    *frozen* in `Γ`, i.e. `τ` has all-valid lifetimes in the context whose live
    set is `Γ`'s frozen set.

    See `doc/Proofs/llbca.typ` (§ Environments). -/
@[typst "pfrozenlfts" [true, true] false]
def Value.FrozenLifetimes (Γ : LftCtx) (τ : Value) : Prop :=
  Value.AllValidLifetimes Γ.frozenOnly τ

/-! ### DocGen annotations -/
attribute [typst "borelse" [true, true] false] Bool.or
attribute [typst "bandalso" [true, true] false] Bool.and
attribute [docRule "Refl"] SubtypeM.refl
attribute [docRule "Trans"] SubtypeM.transRule
attribute [docRule "Literal-Value"] SubtypeM.literalValue
attribute [docRule "MutableBorrow"] SubtypeM.mutBorrow
attribute [docRule "SharedBorrow"] SubtypeM.shrBorrow
attribute [docRule "MutableLoan"] SubtypeM.mutLoan
attribute [docRule "SharedLoan"] SubtypeM.shrLoan
attribute [docRule "ReservedBorrow"] SubtypeM.resBorrow
attribute [docRule "ReservedBorrow-Activate"] SubtypeM.resBorrowActivate
attribute [docRule "ReservedBorrow-Right"] SubtypeM.resBorrowRight
attribute [docRule "ReservedLoan"] SubtypeM.resLoan
attribute [docRule "ReservedLoan-Activate"] SubtypeM.resLoanActivate
attribute [docRule "ReservedLoan-Dead-Right"] SubtypeM.resLoanDeadRight
attribute [docRule "SharedLoan-Subsumed"] SubtypeM.shrLoanSubsumed
attribute [docRule "Box"] SubtypeM.box
attribute [docRule "Tuple"] SubtypeM.tuple
attribute [docRule "Bot"] SubtypeM.bot
attribute [docRule "MutableLoan-Dead-Left"] SubtypeM.mutLoanDeadLeft
attribute [docRule "SharedLoan-Dead-Left"] SubtypeM.shrLoanDeadLeft
attribute [docRule "MutableLoan-RightForget"] SubtypeM.mutLoanRightForget
attribute [docRule "MutableLoan-Right"] SubtypeM.mutLoanRight
attribute [docRule "SharedLoan-Right"] SubtypeM.shrLoanRight
attribute [docRule "MutableBorrow-Dead-Right"] SubtypeM.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] SubtypeM.shrBorrowDeadRight
attribute [docRule "Adt"] SubtypeM.adt
attribute [docRule "Cons"] SubtypeM.cons
attribute [docRule "Cons-Adt"] SubtypeM.consAdt
attribute [docRule "Adt-Struct"] SubtypeM.adtStruct
attribute [docRule "FnPtr", docKeepEqualities] SubtypeM.fnPtr
attribute [docRule "Symbolic-Elim"] SubtypeM.symbolicElim
attribute [docRule "SymbolicSubtype"] SubtypeM.symbolicSubtype
attribute [docRule "IfThenElse"] SubtypeM.ifThenElse
-- The shared-only rules must stay the last `docRule` registrations of `SubtypeM`:
-- `docFigure` starts the figure at the first of them.
attribute [docRule "Shared-SharedLoan-Left",
  docFigure "Additional rules for shared subtyping"] SubtypeM.sharedShrLoanLeft
attribute [docRule "Shared-Bot"] SubtypeM.sharedBot
attribute [docRule "Shared-MutableBorrow-Dead-Right"] SubtypeM.sharedMutBorrowDeadRight
attribute [docRule "Shared-SharedBorrow-Dead-Right"] SubtypeM.sharedShrBorrowDeadRight
attribute [docRule "Shared-MutableLoan-Right"] SubtypeM.sharedMutLoanRight
attribute [docRule "Shared-ReservedLoan"] SubtypeM.sharedResLoan
attribute [docRule "Shared-ReservedLoan-Activate"] SubtypeM.sharedResLoanActivate
attribute [docRule "Covariant"] SubtypeMV.covariant
attribute [docRule "Contravariant"] SubtypeMV.contravariant
attribute [docRule "Invariant"] SubtypeMV.invariant
attribute [docRule "Subtype"] Forgettable.subtype
attribute [docRule "Box"] Forgettable.box
attribute [docRule "Var"] Forgettable.var
attribute [docRule "Tuple"] Forgettable.tuple
attribute [docRule "Literal"] Forgettable.lit
attribute [docRule "MutableBorrow"] Forgettable.mutBorrow
attribute [docRule "SharedBorrow"] Forgettable.shrBorrow
attribute [docRule "MutableLoan"] Forgettable.mutLoan
attribute [docRule "SharedLoan"] Forgettable.shrLoan
attribute [docRule "ReservedBorrow"] Forgettable.resBorrow
attribute [docRule "ReservedLoan"] Forgettable.resLoan
attribute [docRule "Adt"] Forgettable.adt
attribute [docRule "Cons"] Forgettable.cons
attribute [docRule "Struct"] Forgettable.struct
attribute [docRule "Bot"] Forgettable.bot
attribute [docRule "FnPtr"] Forgettable.fnPtr
attribute [docRule "Symbolic"] Forgettable.symbolic
attribute [docRule "IfThenElse"] Forgettable.ifThenElse
attribute [docRule "Literal"] Value.AllValidLifetimes.lit
attribute [docRule "Var"] Value.AllValidLifetimes.var
attribute [docRule "Tuple"] Value.AllValidLifetimes.tuple
attribute [docRule "MutBorrow"] Value.AllValidLifetimes.mutBorrow
attribute [docRule "SharedBorrow"] Value.AllValidLifetimes.shrBorrow
attribute [docRule "MutLoan"] Value.AllValidLifetimes.mutLoan
attribute [docRule "SharedLoan"] Value.AllValidLifetimes.shrLoan
attribute [docRule "ReservedBorrow"] Value.AllValidLifetimes.resBorrow
attribute [docRule "ReservedLoan"] Value.AllValidLifetimes.resLoan
attribute [docRule "Box"] Value.AllValidLifetimes.box
attribute [docRule "Adt"] Value.AllValidLifetimes.adt
attribute [docRule "Cons"] Value.AllValidLifetimes.cons
attribute [docRule "Bottom"] Value.AllValidLifetimes.bot
attribute [docRule "Symbolic"] Value.AllValidLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.AllValidLifetimes.ifThenElse
attribute [docRule "FnPtr"] Value.AllValidLifetimes.fnPtr
attribute [docRule "Literal"] Value.AllLiveLifetimes.lit
attribute [docRule "Var"] Value.AllLiveLifetimes.var
attribute [docRule "Tuple"] Value.AllLiveLifetimes.tuple
attribute [docRule "MutBorrow"] Value.AllLiveLifetimes.mutBorrow
attribute [docRule "SharedBorrow"] Value.AllLiveLifetimes.shrBorrow
attribute [docRule "MutLoan"] Value.AllLiveLifetimes.mutLoan
attribute [docRule "SharedLoan"] Value.AllLiveLifetimes.shrLoan
attribute [docRule "ReservedBorrow"] Value.AllLiveLifetimes.resBorrow
attribute [docRule "ReservedLoan"] Value.AllLiveLifetimes.resLoan
attribute [docRule "Box"] Value.AllLiveLifetimes.box
attribute [docRule "Adt"] Value.AllLiveLifetimes.adt
attribute [docRule "Cons"] Value.AllLiveLifetimes.cons
attribute [docRule "Bottom"] Value.AllLiveLifetimes.bot
attribute [docRule "Symbolic"] Value.AllLiveLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.AllLiveLifetimes.ifThenElse
attribute [docRule "FnPtr"] Value.AllLiveLifetimes.fnPtr

end BorrowCheck.BC

end
