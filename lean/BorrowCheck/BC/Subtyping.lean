/-
  BorrowCheck.BC.Subtyping — Subtyping and forgettability

  See `doc/BC/06-subtyping.typ`.
-/
module

public import BorrowCheck.BC.Compatibility
public import BorrowCheck.BC.TypeVariable
public import BorrowCheck.BC.Termination
public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.ValidLifetimes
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

/-- `adt_lft_forgettable(𝒟, Γ, T, αs)`: the ambient lifetime context entails every
    lifetime constraint declared by `T`, at the instantiated lifetime arguments:
    `σ = {T_d.lifetimes[i] ↦ α?_i}` is `T_d.substParams αs []` (no type
    argument: `σ` leaves the type variables unchanged). -/
@[typst "padtlftforgettable" [true, true, true, true] false]
def AdtLftForgettable (D : DeclCtx) (Γ : LftCtx) (T : String)
    (αs : List (Option Lifetime)) : Prop :=
  ∃ T_d : TypeDecl, D.HasTypeDecl T T_d ∧
    let σ := T_d.substParams αs []
    ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (σ.lftVars c.shorter) (σ.lftVars c.longer)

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

/-- `share(m)`: the mode under a shared borrow (`doc/BC/06-subtyping.typ`). -/
@[typst "pshare" [true] false]
def SubtypeMode.share (m : SubtypeMode) : SubtypeMode :=
  if m = .fnptr then .fnptr else .shared

/-- `adt_mode(T_d, j, m)`: the mode of the `j`-th type argument of an ADT
    (`doc/BC/06-subtyping.typ`). -/
@[typst "padtmode" [true, true, true] false]
def TypeDecl.adtMode (T_d : TypeDecl) (j : Nat) (m : SubtypeMode) : SubtypeMode :=
  if T_d.varIsCall j = true then .fnptr else m

/-- `Γ ∪ {γ} ∪ {γ ≤ α | α ∈ Γ.live}`: `Γ` extended with a fresh live lifetime `γ`
    placed below every live lifetime of `Γ` (the context `Γ'` of Subtype-FnPtr,
    `doc/BC/06-subtyping.typ`). -/
@[typst "lfreshbelow" [true, true] false]
def LftCtx.freshBelow (Γ : LftCtx) (γ : Lifetime) : LftCtx where
  live := insert γ Γ.live
  frozen := Γ.frozen
  constraints := Γ.constraints ∪ Γ.live.image (fun l => (⟨γ, l⟩ : LftConstraint))
  frozenLive := fun _ hα => Finset.mem_insert_of_mem (Γ.frozenLive hα)
  liveValid := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨Finset.mem_insert_of_mem (Γ.liveValid c hc).1,
        Finset.mem_insert_of_mem (Γ.liveValid c hc).2⟩
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hl⟩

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
inductive SubtypeM (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → LftSet → SubtypeMode → Ty → Ty → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ : Ty},
      SubtypeM D Δ Γ Α m τ τ
  /-- Subtype-Trans -/
  | trans : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {τ₀ τ₁ τ₂ : Ty},
      SubtypeM D Δ Γ Α m τ₀ τ₁ →
      SubtypeM D Δ Γ Α m τ₁ τ₂ →
      SubtypeM D Δ Γ Α m τ₀ τ₂
  /-- Subtype-Literal-Value -/
  | literalValue : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {lit : Literal.Val},
      v₀ = .lit (.val lit) →
      v₁ = lit.toType →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Ty},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →            -- α ≥ β
      SubtypeM D Δ Γ ∅ m τ'_p τ_p →     -- τ'_p ≤ τ_p
      SubtypeM D Δ Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c → -- τ_c ≤ τ'_c
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-SharedBorrow (the inner types are compared at `Α = ∅` in the mode
      `share(m)`: shared subtyping `𝒟, Δ, Γ ⊢ τ ≤^& τ'` outside the `fnptr` mode) -/
  | shrBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ τ' : Ty},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SubtypeM D Δ Γ ∅ m.share τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedBorrow -/
  | resBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Ty},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .resBorrow α' τ'_p β' τ'_f →
      LftLe Γ α α' → LftGe Γ β β' →
      SubtypeM D Δ Γ (LftSet.filterLe Γ β Α) m τ_p τ'_p →
      SubtypeM D Δ Γ ∅ m τ'_f τ_f →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedBorrow-Activate -/
  | resBorrowActivate : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v₀ = .resBorrow α τ_p β τ_f →
      v₁ = .mutBorrow β τ_f τ_p →
      m ≠ .fnptr →
      LftDead Γ α →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedBorrow-Right -/
  | resBorrowRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v₀ = .mutBorrow β τ_f τ_p →
      v₁ = .resBorrow α τ_p β τ_f →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ τ' : Ty},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty}
      {α β : Option Lifetime} {τ τ' : Ty},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      SubtypeM D Δ Γ (Α ∪ {β}) m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-SharedLoan-Subsumed: an enclosing shared loan of the *target*, of a
      longer lifetime, already accounts for this one, so it may be dropped. -/
  | shrLoanSubsumed : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ : Ty} {α β : Option Lifetime} {τ τ' : Ty},
      v₀ = .shrLoan α τ →
      m ≠ .fnptr →
      β ∈ Α →
      LftLe Γ α β →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ τ'
  /-- Subtype-ReservedLoan -/
  | resLoan : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      SubtypeM D Δ Γ ∅ m τ'_p τ_p →
      SubtypeM D Δ Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c →
      SubtypeM D Δ Γ Α m τ_f τ'_f →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedLoan-Activate -/
  | resLoanActivate : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .mutLoan β τ_f →
      m ≠ .fnptr →
      LftDead Γ α →
      Compat D τ_c τ_f →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-ReservedLoan-Dead-Right -/
  | resLoanDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v₀ = .mutLoan β τ_f →
      v₁ = .resLoan α τ_p τ_c β τ_f →
      m ≠ .fnptr →
      LftDead Γ α →
      Compat D τ_p τ_c → Compat D τ_c τ_f →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ τ' : Ty},
      v₀ = .box τ →
      v₁ = .box τ' →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₁ τ τ_b : Ty},
      v₁ = .bot τ_b →
      Forgettable D Δ Γ Α false τ →
      Compat D τ_b τ →
      (m = .fnptr → ∃ τ'', τ = .bot τ'') →
      SubtypeM D Δ Γ Α m τ v₁
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ_p τ_c : Ty},
      v₁ = .mutBorrow α τ_p τ_c →
      m ≠ .fnptr →
      LftDead Γ α →
      Forgettable D Δ Γ Α false τ₀ →
      Compat D τ_p τ_c →
      Compat D τ₀ (.mutBorrow α τ_p τ_c) →
      SubtypeM D Δ Γ Α m τ₀ v₁
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ : Ty},
      v₁ = .shrBorrow α τ →
      m ≠ .fnptr →
      LftDead Γ α →
      Forgettable D Δ Γ Α false τ₀ →
      Compat D τ₀ (.shrBorrow α τ) →
      SubtypeM D Δ Γ Α m τ₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ : Ty}
      {α : Option Lifetime} {τ τ' : Ty},
      v₀ = .mutLoan α τ →
      m ≠ .fnptr →
      LftDead Γ α →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ τ'
  /-- Subtype-MutableLoan-RightForget -/
  | mutLoanRightForget : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₁ : Ty}
      {α : Option Lifetime} {τ τ' : Ty},
      v₁ = .mutLoan α τ' →
      m ≠ .fnptr →
      SubtypeM D Δ (Γ.killOpt α) Α m τ τ' →
      Forgettable D Δ Γ Α true τ →
      SubtypeM D Δ Γ Α m τ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₁ : Ty}
      {α : Option Lifetime} {τ τ' : Ty},
      v₁ = .mutLoan α τ' →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m τ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ : Ty}
      {α : Option Lifetime} {τ τ' : Ty},
      v₀ = .shrLoan α τ →
      m ≠ .fnptr →
      LftDead Γ α →
      SubtypeM D Δ Γ Α m τ τ' →
      SubtypeM D Δ Γ Α m v₀ τ'
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₁ : Ty}
      {α : Option Lifetime} {τ τ' : Ty},
      v₁ = .shrLoan α τ' →
      SubtypeM D Δ Γ (Α ∪ {α}) m τ τ' →
      SubtypeM D Δ Γ Α m τ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {τs τs' : List Ty},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SubtypeM D Δ Γ Α m τs[i] τs'[i]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Adt -/
  | adt : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      -- the argument lists keep their lengths; that they match the arity
      -- declared for `T` is given by the well-formedness of the value
      (hlenα : αs.length = αs'.length) →
      (hlenτ : τs.length = τs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (∀ j (hj : j < τs.length),
        SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Cons -/
  | cons : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty}
      {T : String} {n : Nat}
      {τs τs' υs υs' : List Ty},
      v₀ = .cons T n τs υs →
      v₁ = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeM D Δ Γ Α m υs[k] υs'[k]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Cons-Adt -/
  | consAdt : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty}
      {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs : List Ty} {σ : Subst},
      v₀ = .cons T n τs υs →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      τs'.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      T_d.ctorExists n = [] →
      σ = T_d.substParams αs' τs' →
      (hlenυ : υs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < υs.length),
        SubtypeM D Δ Γ Α m υs[k] (Ty.subst σ (T_d.ctor n).fields[k])) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Adt-Struct -/
  | adtStruct : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty}
      {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs τs' υs : List Ty} {σ : Subst},
      v₀ = .adt T (αs.map LftVar.ofOpt) τs →
      v₁ = .cons T 0 τs' υs →
      D.HasTypeDecl T T_d →
      αs.length = T_d.lifetimes.length →
      T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      (hlenτ : τs.length = τs'.length) →
      τs'.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      -- the source is unfolded at its *own* arguments
      σ = T_d.substParams αs τs →
      (hlenυ : υs.length = (T_d.ctor 0).fields.length) →
      (∀ k (hk : k < υs.length),
        SubtypeM D Δ Γ Α m (Ty.subst σ (T_d.ctor 0).fields[k]) υs[k]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-FnPtr: inputs are compared contravariantly and the output covariantly,
      at `Α = ∅` and mode `fnptr`,
      after replacing `∅` and every dead free lifetime of both
      types by one fresh `γ` (`Ty.replaceDead`), with `Γ'` the extension of `Γ`
      with `γ` below its live lifetimes (`LftCtx.freshBelow`). The bound lifetimes of
      the target are opened with fresh `βs` (`Γ'' = Γ' ∪ {βs, open(βs, C')}`), those of
      the source are instantiated with lifetimes `ιs` live in `Γ'''`, `Γ''` extended
      with a fresh `δ` below its live lifetimes, in which the types are compared.
      `Γ' ∪ {βs, open(βs, C')}` and `Γ''' ⊢ open(ιs, C)` are only defined on
      constraints between optional free lifetimes (`doc/BC/01-grammar.typ`,
      ⚠ Convention): the opened constraints are the coercions
      (`LftOptConstraint.toVar`) of such constraints `C'_o` and `C_o`, which the
      rule uses instead (coercion artefacts `open(βs, C') = ↑C'_o` and
      `open(ιs, C) = ↑C_o`); the rule does not apply when `open` leaves a bound
      lifetime. -/
  | fnPtr : ∀ {Γ Γ' Γ'' Γ''' : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {τ_fn τ'_fn : Ty} {γ δ : Lifetime} {n n' : Nat} {C C' : List LftVarConstraint}
      {C_o C'_o : List LftOptConstraint}
      {τs τs' : List Ty} {τ τ' : Ty} {βs ιs : List Lifetime},
      γ ∉ Γ.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes →
      Γ' = Γ.freshBelow γ →
      Ty.replaceDead Γ γ τ_fn = .fnPtr n C τs τ →
      Ty.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ' →
      (hlen : τs.length = τs'.length) →
      Fresh n' βs (Γ'.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes) →
      LftVarConstraint.open (βs.map some) 0 C' = C'_o.map LftOptConstraint.toVar →
      Γ'' = Γ'.extend βs C'_o →
      δ ∉ Γ''.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes →
      Γ''' = Γ''.freshBelow δ →
      ιs.length = n →
      (∀ i (hi : i < ιs.length), LftLive Γ''' ιs[i]) →
      LftVarConstraint.open (ιs.map some) 0 C = C_o.map LftOptConstraint.toVar →
      Γ'''.SatisfiesList C_o →
      (∀ k (hk : k < τs.length),
        SubtypeM D Δ Γ''' ∅ .fnptr (τs'[k].open (βs.map some))
          (τs[k].open (ιs.map some))) →
      SubtypeM D Δ Γ''' ∅ .fnptr (τ.open (ιs.map some)) (τ'.open (βs.map some)) →
      SubtypeM D Δ Γ Α m τ_fn τ'_fn
  /-- Subtype-Symbolic-Elim -/
  | symbolicElim : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .lit τ_lit →
      m ≠ .fnptr →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-SymbolicSubtype -/
  | symbolicSubtype : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {s : SymbolicId} {τ_lit τ'_lit : Literal.Ty},
      v₀ = .symbolic s τ_lit →
      v₁ = .symbolic s τ'_lit →
      m ≠ .fnptr →
      SubtypeM D Δ Γ Α m (.lit τ_lit) (.lit τ'_lit) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId},
      v₀ = .ifThenElse s τ₀ τ₁ →
      v₁ = .ifThenElse s τ'₀ τ'₁ →
      SubtypeM D Δ Γ Α m τ₀ τ'₀ →
      SubtypeM D Δ Γ Α m τ₁ τ'₁ →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Variants. The bounds `hk'` are Lean-only: they follow from the
      preceding length premises. -/
  | variants : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {τs τs' : List Ty}
      {V V' : List (Option (List Ty))} {σ : Subst},
      v₀ = .variants T τs V →
      v₁ = .variants T τs' V' →
      D.HasTypeDecl T T_d →
      (hlenτ : τs.length = τs'.length) →
      τs'.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      V.length = V'.length →
      V'.length = T_d.constructors.length →
      (∀ n, Variants.lookup V n ≠ none → Variants.lookup V' n ≠ none) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        υs.length = υs'.length) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
          SubtypeM D Δ Γ Α m υs[k] υs'[k]) →
      σ = T_d.substParams T_d.emptyLftArgs τs' →
      (∀ n υs', Variants.lookup V n = none ∧ Variants.lookup V' n = some υs' →
        υs'.length = (T_d.ctor n).fields.length) →
      (∀ n υs', Variants.lookup V n = none ∧ Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs'.length) (hk' : k < (T_d.ctor n).fields.length),
          Compat D (Ty.subst σ (T_d.ctor n).fields[k]) υs'[k]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Cons-Variants -/
  | consVariants : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : Nat} {τs υs : List Ty}
      {V : List (Option (List Ty))},
      v₀ = .cons T n τs υs →
      v₁ = .variants T τs V →
      D.HasTypeDecl T T_d →
      V.length = T_d.constructors.length →
      Variants.lookup V n = some υs →
      (∀ n', n' ≠ n → Variants.lookup V n' = none) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Variants-Cons: a singleton set of variants is below its constructor. -/
  | variantsCons : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : Nat} {τs τs' υs υs' : List Ty}
      {V : List (Option (List Ty))},
      v₀ = .variants T τs V →
      v₁ = .cons T n τs' υs' →
      D.HasTypeDecl T T_d →
      V.length = T_d.constructors.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      Variants.lookup V n = some υs →
      (∀ n', n' ≠ n → Variants.lookup V n' = none) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeM D Δ Γ Α m υs[k] υs'[k]) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Variants-Adt. The bound `hk'` is Lean-only: it follows from the
      preceding length premise. As for `Subtype-Cons-Adt`, the constructors of
      the set have no existential lifetime (constructors with existential
      lifetimes are folded by `Reorg-Fold`). -/
  | variantsAdt : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
      {αs' : List (Option Lifetime)} {τs τs' : List Ty}
      {V : List (Option (List Ty))} {σ : Subst},
      v₀ = .variants T τs V →
      v₁ = .adt T (αs'.map LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      τs'.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      V.length = T_d.constructors.length →
      (∀ n υs, Variants.lookup V n = some υs → T_d.ctorExists n = []) →
      σ = T_d.substParams αs' τs' →
      (∀ n υs, Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length) →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
          SubtypeM D Δ Γ Α m υs[k] (Ty.subst σ (T_d.ctor n).fields[k])) →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Shared-Bot (no forgettability premise) -/
  | sharedBot : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₁ τ τ_p : Ty},
      m = .shared →
      v₁ = .bot τ_p →
      Compat D τ τ_p →
      SubtypeM D Δ Γ Α m τ v₁
  /-- Subtype-Shared-MutableBorrow-Dead-Right (no forgettability premise) -/
  | sharedMutBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ_p τ_c : Ty},
      m = .shared →
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Compat D τ₀ (.mutBorrow α τ_p τ_c) →
      SubtypeM D Δ Γ Α m τ₀ v₁
  /-- Subtype-Shared-SharedBorrow-Dead-Right (no forgettability premise) -/
  | sharedShrBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ : Ty},
      m = .shared →
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Compat D τ₀ (.shrBorrow α τ) →
      SubtypeM D Δ Γ Α m τ₀ v₁
  /-- Subtype-Shared-MutableLoan-Right (no forgettability premise) -/
  | sharedMutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty},
      m = .shared →
      v₁ = .mutLoan α τ' →
      SubtypeM D Δ (Γ.killOpt α) Α .shared τ τ' →
      SubtypeM D Δ Γ Α m τ v₁
  /-- Subtype-Shared-SharedLoan-Left (no dead premise) -/
  | sharedShrLoanLeft : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
      {v₀ : Ty} {α : Option Lifetime} {τ τ' : Ty},
      m = .shared →
      v₀ = .shrLoan α τ →
      SubtypeM D Δ Γ Α .shared τ τ' →
      SubtypeM D Δ Γ Α m v₀ τ'
  /-- Subtype-Shared-ReservedLoan (the promised types are only compatible) -/
  | sharedResLoan : ∀ {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty},
      m = .shared →
      v₀ = .resLoan α τ_p τ_c β τ_f →
      v₁ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftGe Γ α α' → LftLe Γ β β' →
      Compat D τ_p τ'_p →
      SubtypeM D Δ Γ (LftSet.filterLe Γ α Α) .shared τ_c τ'_c →
      SubtypeM D Δ Γ Α .shared τ_f τ'_f →
      SubtypeM D Δ Γ Α m v₀ v₁
  /-- Subtype-Shared-ReservedLoan-Activate (no forgettability premise) -/
  | sharedResLoanActivate : ∀ {Γ : LftCtx} {Α : LftSet}
      {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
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
inductive SubtypeMV (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → SubtypeMode → Variance → Ty → Ty → Prop where
  /-- SubtypeV-Covariant -/
  | covariant : ∀ {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Ty},
      SubtypeM D Δ Γ ∅ m τ τ' →
      SubtypeMV D Δ Γ m .covariant τ τ'
  /-- SubtypeV-Contravariant -/
  | contravariant : ∀ {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Ty},
      SubtypeM D Δ Γ ∅ m τ' τ →
      SubtypeMV D Δ Γ m .contravariant τ τ'
  /-- SubtypeV-Invariant -/
  | invariant : ∀ {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Ty},
      SubtypeM D Δ Γ ∅ m τ τ' →
      SubtypeM D Δ Γ ∅ m τ' τ →
      SubtypeMV D Δ Γ m .invariant τ τ'

/-- Forgettability `𝒟, Δ, Γ, Α ⊢_inside τ ≤ ⊥`: `τ` can be removed from the
    context (replaced by `⊥`) without losing information. `inside` records
    whether `τ` appears inside a mutable borrow or a box. -/
@[rules "Forgettable rules", "Forgettable", typst "jforgetbc" [true, true, true, true, true, true]]
inductive Forgettable (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → LftSet → Bool → Ty → Prop where
  /-- Forgettable-Subtype -/
  | subtype : ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {τ τ' : Ty},
      SubtypeM D Δ Γ Α .regular τ τ' →
      Forgettable D Δ Γ Α inside τ' →
      Forgettable D Δ Γ Α inside τ
  /-- Forgettable-Var -/
  | var : ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Ty} {a : String},
      v = .var a →
      TyVarForget Δ a →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Box -/
  | box : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v τ : Ty},
      v = .box τ →
      Forgettable D Δ Γ Α true τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Literal -/
  | lit : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Ty}
      {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Bot -/
  | bot : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v τ : Ty},
      v = .bot τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-FnPtr -/
  | fnPtr : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty},
      v = .fnPtr n C τs τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ i (hi : i < τs.length),
        Forgettable D Δ Γ Α inside τs[i]) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Ty}
      {β : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow β τ_p τ_c →
      SubtypeM D Δ (Γ.killOpt β) ∅ .regular τ_c τ_p →
      Forgettable D Δ Γ (LftSet.filterLe Γ β Α) true τ_c →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Ty}
      {β : Option Lifetime} {τ : Ty},
      v = .shrBorrow β τ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-ReservedBorrow -/
  | resBorrow : ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      Forgettable D Δ Γ Α inside (.mutBorrow β τ_f τ_p) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty},
      v = .mutLoan β τ →
      Forgettable D Δ Γ Α inside τ →
      (inside = true ∨ LftDead Γ β) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-SharedLoan.

      A shared loan is forgettable when we are inside a mutable borrow or a box, when its
      lifetime is dead, or when it is *subsumed* by an enclosing target-side
      shared loan recorded in `Α` — the same side condition as
      `Subtype-SharedLoan-Subsumed`. -/
  | shrLoan : ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty},
      v = .shrLoan β τ →
      Forgettable D Δ Γ (Α ∪ {β}) inside τ →
      (inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-ReservedLoan -/
  | resLoan : ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      Forgettable D Δ Γ Α inside (.mutBorrow α τ_p τ_c) →
      Forgettable D Δ Γ Α inside (.mutLoan β τ_f) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Adt -/
  | adt : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Ty} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      /- The value is applied at the declared arity. Substitution into a
         declared field type is positional, so without this the clause premise
         below would say nothing about the type variables left unsubstituted. -/
      (hlenα : T_d.lifetimes.length = αs.length) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      AdtLftForgettable D Γ T αs →
      (∀ j (hj : j < τs.length),
        T_d.varIsForget j = true →
        Forgettable D Δ Γ ∅ false τs[j]) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Cons -/
  | cons : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Ty} {T : String} {T_d : TypeDecl} {n : Nat}
      {τs υs : List Ty},
      v = .cons T n τs υs →
      D.HasTypeDecl T T_d →
      (hlenτ : T_d.typeVars.length = τs.length) →
      (hn : n < T_d.constructors.length) →
      (hlenυ : υs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < υs.length), Forgettable D Δ Γ Α inside υs[k]) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Struct -/
  | struct : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Ty} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Ty} {σ : Subst},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hlenα : T_d.lifetimes.length = αs.length) →
      (hlenτ : T_d.typeVars.length = τs.length) →
      T_d.constructors.length = 1 →
      T_d.ctorExists 0 = [] →
      σ = T_d.substParams αs τs →
      (∀ k (hk : k < (T_d.ctor 0).fields.length),
        Forgettable D Δ Γ Α inside (Ty.subst σ (T_d.ctor 0).fields[k])) →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {Α : LftSet}
      {inside : Bool} {v τ₀ τ₁ : Ty} {s : SymbolicId},
      v = .ifThenElse s τ₀ τ₁ →
      Forgettable D Δ Γ Α inside τ₀ →
      Forgettable D Δ Γ Α inside τ₁ →
      Forgettable D Δ Γ Α inside v
  /-- Forgettable-Variants -/
  | variants : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}
      {v : Ty} {T : String} {T_d : TypeDecl} {τs : List Ty}
      {V : List (Option (List Ty))},
      v = .variants T τs V →
      D.HasTypeDecl T T_d →
      T_d.typeVars.length = τs.length →
      V.length = T_d.constructors.length →
      (∀ n υs, Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length) →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length), Forgettable D Δ Γ Α inside υs[k]) →
      Forgettable D Δ Γ Α inside v

end

/-- Regular subtyping `𝒟, Δ, Γ, Α ⊢ τ ≤ τ'` ::= `𝒟, Δ, Γ, Α, regular ⊢ τ ≤ τ'`. -/
@[typst "jsubtype" [true, true, true, true, true, true], typstFold]
abbrev Subtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (τ τ' : Ty) : Prop :=
  SubtypeM D Δ Γ Α .regular τ τ'

/-- Shared subtyping `𝒟, Δ, Γ ⊢ τ ≤^& τ'` ::= `𝒟, Δ, Γ, ∅, shared ⊢ τ ≤ τ'`. -/
@[typst "jssubtype" [true, true, true, true, true], typstFold]
abbrev SharedSubtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ τ' : Ty) : Prop :=
  SubtypeM D Δ Γ ∅ .shared τ τ'

/-- `subtype(𝒟, Δ, Γ, variance, τ, τ')` ::= `subtype(𝒟, Δ, Γ, regular, variance, τ, τ')`. -/
@[typst "vsubtype" [true, true, true, true, true, true], typstFold]
abbrev SubtypeV (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Variance) (τ τ' : Ty) : Prop :=
  SubtypeMV D Δ Γ .regular v τ τ'

/-- `shared_subtype(𝒟, Δ, Γ, variance, τ, τ')` ::=
    `subtype(𝒟, Δ, Γ, shared, variance, τ, τ')`. -/
@[typst "vssubtype" [true, true, true, true, true, true], typstFold]
abbrev SharedSubtypeV (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Variance)
    (τ τ' : Ty) : Prop :=
  SubtypeMV D Δ Γ .shared v τ τ'

/-- Type equivalence in mode `m`: `𝒟, Δ, Γ, m ⊢ τ ≡ τ'` ::=
    `𝒟, Δ, Γ, ∅, m ⊢ τ ≤ τ'` and `𝒟, Δ, Γ, ∅, m ⊢ τ' ≤ τ`. -/
@[typst "jmequiv" [true, true, true, true, true, true]]
def EquivTypeM (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : SubtypeMode) (τ τ' : Ty) :
    Prop :=
  SubtypeM D Δ Γ ∅ m τ τ' ∧ SubtypeM D Δ Γ ∅ m τ' τ

/-- Type equivalence `𝒟, Δ, Γ ⊢ τ ≡ τ'` ::= `𝒟, Δ, Γ, regular ⊢ τ ≡ τ'`. -/
@[typst "jequiv" [true, true, true, true, true], typstFold]
def EquivType (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ τ' : Ty) : Prop :=
  EquivTypeM D Δ Γ .regular τ τ'

/-- Shared type equivalence `𝒟, Δ, Γ ⊢ τ ≡^& τ'` ::= `𝒟, Δ, Γ, shared ⊢ τ ≡ τ'`. -/
@[typst "jsequiv" [true, true, true, true, true], typstFold]
def SharedEquivType (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ τ' : Ty) : Prop :=
  EquivTypeM D Δ Γ .shared τ τ'

/-- Environment subtyping `𝒟, Δ, Γ ⊢ Ω ≤ Ω'`, lifted pointwise, by the equations
    of `doc/BC/06-subtyping.typ` (§ Environment subtyping). BC subtyping carries
    no loan set, so there is nothing to accumulate, unlike the LLBCα
    counterpart. -/
@[typst "jsubenv" [true, true, true, true, true]]
def Env.Subtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Env → Env → Prop
  | ⟨[]⟩, ⟨[]⟩ => True
  | ⟨(x, τ) :: Ω⟩, ⟨(x', τ') :: Ω'⟩ =>
      x = x' ∧ BC.Subtype D Δ Γ ∅ τ τ' ∧ Env.Subtype D Δ Γ ⟨Ω⟩ ⟨Ω'⟩
  | _, _ => False

/-! ### DocGen annotations -/
attribute [typst "mregular"] SubtypeMode.regular
attribute [typst "mshared"] SubtypeMode.shared
attribute [typst "mfnptr"] SubtypeMode.fnptr
attribute [docRule "Refl"] SubtypeM.refl
attribute [docRule "Trans"] SubtypeM.trans
attribute [docRule "Literal-Value"] SubtypeM.literalValue
attribute [docRule "MutableBorrow"] SubtypeM.mutBorrow
attribute [docRule "SharedBorrow"] SubtypeM.shrBorrow
attribute [docRule "ReservedBorrow"] SubtypeM.resBorrow
attribute [docRule "ReservedBorrow-Activate"] SubtypeM.resBorrowActivate
attribute [docRule "ReservedBorrow-Right"] SubtypeM.resBorrowRight
attribute [docRule "MutableLoan"] SubtypeM.mutLoan
attribute [docRule "SharedLoan"] SubtypeM.shrLoan
attribute [docRule "SharedLoan-Subsumed"] SubtypeM.shrLoanSubsumed
attribute [docRule "ReservedLoan"] SubtypeM.resLoan
attribute [docRule "ReservedLoan-Activate"] SubtypeM.resLoanActivate
attribute [docRule "ReservedLoan-Dead-Right"] SubtypeM.resLoanDeadRight
attribute [docRule "Box"] SubtypeM.box
attribute [docRule "Bot"] SubtypeM.bot
attribute [docRule "MutableBorrow-Dead-Right"] SubtypeM.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] SubtypeM.shrBorrowDeadRight
attribute [docRule "MutableLoan-Dead-Left"] SubtypeM.mutLoanDeadLeft
attribute [docRule "MutableLoan-RightForget"] SubtypeM.mutLoanRightForget
attribute [docRule "MutableLoan-Right"] SubtypeM.mutLoanRight
attribute [docRule "SharedLoan-Dead-Left"] SubtypeM.shrLoanDeadLeft
attribute [docRule "SharedLoan-Right"] SubtypeM.shrLoanRight
attribute [docRule "Tuple"] SubtypeM.tuple
attribute [docRule "Adt"] SubtypeM.adt
attribute [docRule "Cons"] SubtypeM.cons
attribute [docRule "Cons-Adt"] SubtypeM.consAdt
attribute [docRule "Adt-Struct"] SubtypeM.adtStruct
attribute [docRule "FnPtr", docKeepEqualities] SubtypeM.fnPtr
attribute [docRule "Symbolic-Elim"] SubtypeM.symbolicElim
attribute [docRule "SymbolicSubtype"] SubtypeM.symbolicSubtype
attribute [docRule "IfThenElse"] SubtypeM.ifThenElse
attribute [docRule "Variants"] SubtypeM.variants
attribute [docRule "Cons-Variants"] SubtypeM.consVariants
attribute [docRule "Variants-Cons"] SubtypeM.variantsCons
attribute [docRule "Variants-Adt"] SubtypeM.variantsAdt
-- The shared-only rules must stay the last `docRule` registrations of `SubtypeM`:
-- `docFigure` starts the figure at the first of them.
attribute [docRule "Shared-Bot",
  docFigure "Additional rules for shared subtyping"] SubtypeM.sharedBot
attribute [docRule "Shared-MutableBorrow-Dead-Right"] SubtypeM.sharedMutBorrowDeadRight
attribute [docRule "Shared-SharedBorrow-Dead-Right"] SubtypeM.sharedShrBorrowDeadRight
attribute [docRule "Shared-MutableLoan-Right"] SubtypeM.sharedMutLoanRight
attribute [docRule "Shared-SharedLoan-Left"] SubtypeM.sharedShrLoanLeft
attribute [docRule "Shared-ReservedLoan"] SubtypeM.sharedResLoan
attribute [docRule "Shared-ReservedLoan-Activate"] SubtypeM.sharedResLoanActivate
attribute [docRule "Covariant"] SubtypeMV.covariant
attribute [docRule "Contravariant"] SubtypeMV.contravariant
attribute [docRule "Invariant"] SubtypeMV.invariant
attribute [docRule "Subtype"] Forgettable.subtype
attribute [docRule "Var"] Forgettable.var
attribute [docRule "Box"] Forgettable.box
attribute [docRule "Literal"] Forgettable.lit
attribute [docRule "Bot"] Forgettable.bot
attribute [docRule "FnPtr"] Forgettable.fnPtr
attribute [docRule "Tuple"] Forgettable.tuple
attribute [docRule "MutableBorrow"] Forgettable.mutBorrow
attribute [docRule "SharedBorrow"] Forgettable.shrBorrow
attribute [docRule "ReservedBorrow"] Forgettable.resBorrow
attribute [docRule "MutableLoan"] Forgettable.mutLoan
attribute [docRule "SharedLoan"] Forgettable.shrLoan
attribute [docRule "ReservedLoan"] Forgettable.resLoan
attribute [docRule "Adt"] Forgettable.adt
attribute [docRule "Cons"] Forgettable.cons
attribute [docRule "Struct"] Forgettable.struct
attribute [docRule "Symbolic"] Forgettable.symbolic
attribute [docRule "IfThenElse"] Forgettable.ifThenElse
attribute [docRule "Variants"] Forgettable.variants

end BorrowCheck.BC

end
