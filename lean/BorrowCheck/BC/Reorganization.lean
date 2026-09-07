module

public import BorrowCheck.BC.Path
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- Membership of an optional lifetime in a set means that it is non-empty and
    its contained lifetime belongs to the set. -/
@[typst "jlftmem"]
def LftMem (α : Option Lifetime) (Alpha : Finset Lifetime) : Prop :=
  match α with
  | none => False
  | some β => β ∈ Alpha

instance (α : Option Lifetime) (Alpha : Finset Lifetime) :
    Decidable (LftMem α Alpha) := by
  cases α with
  | none =>
      change Decidable False
      exact isFalse id
  | some β =>
      change Decidable (β ∈ Alpha)
      exact inferInstance

def LftConstraint.mentions (c : LftConstraint)
    (Alpha : Finset Lifetime) : Prop :=
  c.shorter ∈ Alpha ∨ c.longer ∈ Alpha

def LftConstraint.substLifetimes
    (σ : Lifetime → Lifetime) (c : LftConstraint) : LftConstraint :=
  ⟨σ c.shorter, σ c.longer⟩

@[typst "lsubst" [true, true] false]
def LftCtx.substLifetimes
    (σ : Lifetime → Lifetime) (Γ : LftCtx) : LftCtx :=
  { live := σ '' Γ.live
    frozen := σ '' Γ.frozen
    constraints := LftConstraint.substLifetimes σ '' Γ.constraints }

@[typst "lsubst" [true, true] false]
def Value.substLifetimes (σ : Lifetime → Lifetime) : Value → Value
  | .lit l => .lit l
  | .var name => .var name
  | .tuple τs => .tuple (τs.map (Value.substLifetimes σ))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map σ)
        (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
  | .shrBorrow α τ =>
      .shrBorrow (α.map σ) (τ.substLifetimes σ)
  | .mutLoan α τ =>
      .mutLoan (α.map σ) (τ.substLifetimes σ)
  | .shrLoan α τ =>
      .shrLoan (α.map σ) (τ.substLifetimes σ)
  | .box τ => .box (τ.substLifetimes σ)
  | .adt T αs τs =>
      .adt T (αs.map (fun α => α.map σ)) (τs.map (Value.substLifetimes σ))
  | .cons T n αs τs υs =>
      .cons T n (αs.map (fun α => α.map σ)) (τs.map (Value.substLifetimes σ))
        (υs.map (Value.substLifetimes σ))
  | .bot τ => .bot (τ.substLifetimes σ)

@[typst "lsubst" [true, true] false]
def Env.substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { bindings := Ω.bindings.map
      (fun (x, τ) => (x, τ.substLifetimes σ)) }

/-- Kill `Alpha` and discard constraints mentioning an ended lifetime. -/
@[typst "lend" [true, true] false]
def LftCtx.endLifetimes (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  { Γ.killSet Alpha with
    constraints := Γ.constraints \ { c | c.mentions Alpha } }

@[typst "pnolft" [true, true] false]
def Value.noLifetimeFor (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => ∀ τ ∈ τs, τ.noLifetimeFor Alpha
  | .mutBorrow α τ_p τ_c =>
      ¬ LftMem α Alpha ∧
        τ_p.noLifetimeFor Alpha ∧ τ_c.noLifetimeFor Alpha
  | .shrBorrow α τ => ¬ LftMem α Alpha ∧ τ.noLifetimeFor Alpha
  | .mutLoan α τ => ¬ LftMem α Alpha ∧ τ.noLifetimeFor Alpha
  | .shrLoan α τ => ¬ LftMem α Alpha ∧ τ.noLifetimeFor Alpha
  | .box τ => τ.noLifetimeFor Alpha
  -- The lifetime parameters of an ADT designate no loan or borrow, so no
  -- reorganization rule eliminates them; `End-Adt`/`End-Cons` do, by replacing
  -- every parameter of `Alpha` with the empty lifetime. They are therefore
  -- listed here, exactly like the lifetime of a loan or of a borrow: this
  -- predicate records the occurrences of `Alpha` that the lifetime-ending
  -- judgement still has to rewrite, which is what makes that judgement
  -- reflexive on values that have none (`EndLifetimes.refl_of_noLifetime`).
  | .adt _ αs τs =>
      (∀ α ∈ αs, ¬ LftMem α Alpha) ∧ ∀ τ ∈ τs, τ.noLifetimeFor Alpha
  | .cons _ _ αs τs υs =>
      (∀ α ∈ αs, ¬ LftMem α Alpha) ∧
      (∀ τ ∈ τs, τ.noLifetimeFor Alpha) ∧ (∀ υ ∈ υs, υ.noLifetimeFor Alpha)
  | .bot _ => True

/-- Ending the lifetime arguments of an ADT: every argument that belongs to
    `Alpha` becomes the empty lifetime, the others are unchanged. -/
@[typst "endlftargs" [true, true] false]
def endLftArgs (Alpha : Finset Lifetime) (αs : List (Option Lifetime)) :
    List (Option Lifetime) :=
  αs.map (fun α => if LftMem α Alpha then none else α)

@[rules "BC lifetime-ending rules", "End", typst "jend" [true, true, true, true]]
inductive Value.EndLifetimes (D : DeclCtx) (Alpha : Finset Lifetime) :
    Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      EndLifetimes D Alpha τ τ'
  | var : ∀ {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      EndLifetimes D Alpha τ τ'
  | tuple : ∀ {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        EndLifetimes D Alpha τs[i] τs'[i]) →
      EndLifetimes D Alpha τ τ'
  | adt : ∀ {τ τ' : Value} {T : String}
      {αs : List (Option Lifetime)} {τs τs' : List Value},
      τ = .adt T αs τs →
      τ' = .adt T (endLftArgs Alpha αs) τs' →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), EndLifetimes D Alpha τs[j] τs'[j]) →
      EndLifetimes D Alpha τ τ'
  | cons : ∀ {τ τ' : Value} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {τs τs' υs υs' : List Value},
      τ = .cons T n αs τs υs →
      τ' = .cons T n (endLftArgs Alpha αs) τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), EndLifetimes D Alpha τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Alpha υs[k] υs'[k]) →
      EndLifetimes D Alpha τ τ'
  | mutBorrowDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow none τ'_p τ'_c →
      LftMem α Alpha →
      EndLifetimes D Alpha τ_p τ'_p →
      EndLifetimes D Alpha τ_c τ'_c →
      EndLifetimes D Alpha τ τ'
  | mutBorrowLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      ¬ LftMem α Alpha →
      EndLifetimes D Alpha τ_p τ'_p →
      EndLifetimes D Alpha τ_c τ'_c →
      EndLifetimes D Alpha τ τ'
  | shrBorrowDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow none τ'₀ →
      LftMem α Alpha →
      EndLifetimes D Alpha τ₀ τ'₀ →
      EndLifetimes D Alpha τ τ'
  | shrBorrowLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      ¬ LftMem α Alpha →
      EndLifetimes D Alpha τ₀ τ'₀ →
      EndLifetimes D Alpha τ τ'
  | mutLoanDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan none τ'₀ →
      LftMem α Alpha →
      EndLifetimes D Alpha τ₀ τ'₀ →
      EndLifetimes D Alpha τ τ'
  | mutLoanLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      ¬ LftMem α Alpha →
      EndLifetimes D Alpha τ₀ τ'₀ →
      EndLifetimes D Alpha τ τ'
  | shrLoanDead : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan none τ'₀ →
      LftMem α Alpha →
      EndLifetimes D Alpha τ₀ τ'₀ →
      EndLifetimes D Alpha τ τ'
  | shrLoanLive : ∀ {τ τ' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      ¬ LftMem α Alpha →
      EndLifetimes D Alpha τ₀ τ'₀ →
      EndLifetimes D Alpha τ τ'
  | box : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      EndLifetimes D Alpha τ₀ τ'₀ →
      EndLifetimes D Alpha τ τ'
  /-- End-Bottom: a bottom's annotation is only a memory-layout witness, so
      ending may replace it by any compatible type — in particular by the one
      obtained by rewriting the lifetimes of `Alpha` inside it. -/
  | bot : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .bot τ₀ →
      τ' = .bot τ'₀ →
      Compat D τ₀ τ'₀ →
      EndLifetimes D Alpha τ τ'

/-- Strong lifetime ending removes dead loans and replaces dead borrows with
    compatible bottom values. -/
@[rules "BC strong lifetime-ending rules", "StrongEnd", typst "jstrongend" [true, true, true, true]]
inductive Value.StrongEndLifetimes (D : DeclCtx) (Alpha : Finset Lifetime) :
    Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      StrongEndLifetimes D Alpha τ τ'
  | var : ∀ {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      StrongEndLifetimes D Alpha τ τ'
  | tuple : ∀ {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        StrongEndLifetimes D Alpha
          τs[i]
          τs'[i]) →
      StrongEndLifetimes D Alpha τ τ'
  | box : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      StrongEndLifetimes D Alpha τ₀ τ'₀ →
      StrongEndLifetimes D Alpha τ τ'
  | adt : ∀ {τ τ' : Value} {T : String}
      {αs : List (Option Lifetime)} {τs τs' : List Value},
      τ = .adt T αs τs →
      τ' = .adt T (endLftArgs Alpha αs) τs' →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), StrongEndLifetimes D Alpha τs[j] τs'[j]) →
      StrongEndLifetimes D Alpha τ τ'
  | cons : ∀ {τ τ' : Value} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {τs τs' υs υs' : List Value},
      τ = .cons T n αs τs υs →
      τ' = .cons T n (endLftArgs Alpha αs) τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), StrongEndLifetimes D Alpha τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), StrongEndLifetimes D Alpha υs[k] υs'[k]) →
      StrongEndLifetimes D Alpha τ τ'
  | mutBorrowDead : ∀ {τ τ' τ_p τ_c τ_b : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .bot τ_b →
      (α = none ∨ LftMem α Alpha) →
      Compat D τ_b (.mutBorrow α τ_p τ_c) →
      StrongEndLifetimes D Alpha τ τ'
  | mutBorrowLive : ∀ {τ τ' τ_p τ_c τ'_p τ'_c : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      α ≠ none →
      ¬ LftMem α Alpha →
      StrongEndLifetimes D Alpha τ_p τ'_p →
      StrongEndLifetimes D Alpha τ_c τ'_c →
      StrongEndLifetimes D Alpha τ τ'
  | shrBorrowDead : ∀ {τ τ' τ₀ τ_b : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .bot τ_b →
      (α = none ∨ LftMem α Alpha) →
      Compat D τ_b (.shrBorrow α τ₀) →
      StrongEndLifetimes D Alpha τ τ'
  | shrBorrowLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      α ≠ none →
      ¬ LftMem α Alpha →
      StrongEndLifetimes D Alpha τ₀ τ'₀ →
      StrongEndLifetimes D Alpha τ τ'
  | mutLoanDead : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = τ'₀ →
      (α = none ∨ LftMem α Alpha) →
      StrongEndLifetimes D Alpha τ₀ τ'₀ →
      StrongEndLifetimes D Alpha τ τ'
  | mutLoanLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      α ≠ none →
      ¬ LftMem α Alpha →
      StrongEndLifetimes D Alpha τ₀ τ'₀ →
      StrongEndLifetimes D Alpha τ τ'
  | shrLoanDead : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = τ'₀ →
      (α = none ∨ LftMem α Alpha) →
      StrongEndLifetimes D Alpha τ₀ τ'₀ →
      StrongEndLifetimes D Alpha τ τ'
  | shrLoanLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      α ≠ none →
      ¬ LftMem α Alpha →
      StrongEndLifetimes D Alpha τ₀ τ'₀ →
      StrongEndLifetimes D Alpha τ τ'
  /-- StrongEnd-Bottom: as for `End-Bottom`, the annotation may be replaced by
      any compatible type. -/
  | bot : ∀ {τ τ' τ_b τ'_b : Value},
      τ = .bot τ_b →
      τ' = .bot τ'_b →
      Compat D τ_b τ'_b →
      StrongEndLifetimes D Alpha τ τ'

@[typst "jend" [true, true, true, true]]
def Env.EndLifetimes (D : DeclCtx) (Alpha : Finset Lifetime)
    (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Alpha p.2 p'.2)
    Ω.bindings Ω'.bindings

@[typst "jstrongend" [true, true, true, true]]
def Env.StrongEndLifetimes (D : DeclCtx) (Alpha : Finset Lifetime) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' =>
      p.1 = p'.1 ∧ Value.StrongEndLifetimes D Alpha p.2 p'.2)
    Ω.bindings Ω'.bindings

/-- `adt_lft_pending(Alpha, α?⃗)`: at least one of the lifetime arguments an ADT
    is applied to has to end. This is the guard shared by `AdtLftOk` and by the
    forgettability conjunct of `Value.Endable`'s ADT case: an ADT with nothing to
    end promises nothing.

    The bound `i < α?⃗.length` is load-bearing: an out-of-range lookup defaults
    to `∅`, so an unbounded existential would be satisfied by every ADT. -/
@[typst "padtlftpending" [true, true] false]
def AdtLftPending (Alpha : Finset Lifetime)
    (αs : List (Option Lifetime)) : Prop :=
  ∃ i, ∃ _ : i < αs.length, αs[i] = none ∨ LftMem αs[i] Alpha

/-- `adt_lft_ok(𝒟, Γ, A, T⟨α?⃗, τ⃗⟩)`: ending the lifetime arguments of the ADT
    that belong to `A` is compatible with the lifetime constraints declared by
    the ADT.

    As soon as *some* lifetime argument has to end, `Γ` must entail every
    declared constraint, instantiated at the arguments the ADT is applied to.
    That is the point at which ending has to replay the declaration's own
    reasoning at `Γ` — it is literally the hypothesis `LftSubstOk.of_entailed`
    consumes, hence what lets a declaration's field types be instantiated.

    Three things are deliberate.

    *The lookup.*  The `𝒟[T] = T_d` premise is **unguarded**: an undeclared `T`
    is never `adt_lft_ok`, even when no lifetime argument is pending. Ending an
    ADT has to read the constraints its declaration imposes, so declaredness is
    required outright; only the *entailment* is guarded.

    *The guard.*  Without it a frozen ADT would stop being endable: frozen
    lifetimes need not be related in `Γ`, yet none of them is pending, so
    nothing has to be replayed. See `BCValueAllFrozenDeep.endable` — which
    accordingly needs the ADT to be declared as well.

    *The direct reading.*  The entailment is required at `α?⃗` itself, not at
    some variance-compatible witness as in `AdtLftForgettable`. The witness form
    is too weak here: every lifetime argument may be weakened to `∅`, which is
    dead and so below everything, making the instantiated constraints collapse
    to `∅ ≤ ∅`. `BorrowCheck/BC/Proofs/Counterexamples.lean` proves that
    `AdtLftForgettable` holds at an instantiation this condition rejects.

    This subsumes the weaker reading — "if a constraint's longer
    lifetime must end then `Γ` knows the shorter one is below it" — because
    `σ(c.longer)` is always one of the `α?⃗`, so a pending `σ(c.longer)` fires
    the guard. Transitive chains are covered a second way too:
    `IsEndableLftGroup` forces anything below a pending lifetime to be dead or
    pending in turn. -/
@[typst "padtlftok" [true, true, true, true, true, true] false]
def AdtLftOk (D : DeclCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (T : String) (αs : List (Option Lifetime)) (_τs : List Value) : Prop :=
  ∃ T_d, D.HasTypeDecl T T_d ∧
    (AdtLftPending Alpha αs →
      ∀ c ∈ T_d.lifetimeConstraints,
        LftLe Γ (T_d.lftArg αs c.shorter)
          (T_d.lftArg αs c.longer))

/-- `polarity_ok(variance, p, q)`: the polarities `q` at which a `variance`
    position sitting inside a `p`-position has to be checked. A covariant
    position keeps the polarity, a contravariant one reverses it, and an
    invariant one has to be checked at both. -/
@[typst "ppolarityok" [true, true, true] false,
  equations "Polarity of a position inside a variance"]
def Variance.PolarityOk : (v : Variance) → (p q : Polarity) → Prop
  | .covariant, p, q => q = p
  | .contravariant, p, q => q = p.flip
  | .invariant, _, _ => True

/-- Recursive strong endability of a BC value, tracking the polarity of the
    current position. -/
@[typst "pstrongendable" [true, true, true, true, true, true] false,
  equations "Strong endability of a BC type"]
def Value.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime)
    (p : Polarity) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs =>
      ∀ τ ∈ τs, τ.StrongEndable D Δ Γ Alpha p
  /- A mutable borrow that is being ended is replaced by a bottom, so nothing
     below it is ever used and the recursion stops. What is required instead is
     that the borrow be forgettable once `Alpha` is dead — that is exactly what
     makes the regularly ended borrow a subtype of that bottom. Only positive
     polarity is constrained: at negative polarity the goal is
     `⊥ ≤ &∅ mut (τ'_p | τ'_c)`, which `Subtype-MutableBorrow-Dead-Right`
     discharges without it, since `⊥` is forgettable, `∅` is dead, and both
     compatibility premises follow from well-formedness. -/
  | .mutBorrow α τ_p τ_c =>
      if α = none ∨ LftMem α Alpha then
        p = .positive →
          Forgettable D Δ (Γ.killSet Alpha) ∅ false (.mutBorrow α τ_p τ_c)
      else
        τ_p.StrongEndable D Δ Γ Alpha p.flip ∧
        τ_c.StrongEndable D Δ Γ Alpha p
  | .shrBorrow _ _ => True
  | .mutLoan _ τ => τ.StrongEndable D Δ Γ Alpha p
  | .shrLoan _ τ => τ.StrongEndable D Δ Γ Alpha p
  | .box τ => τ.StrongEndable D Δ Γ Alpha p
  | .adt T αs τs =>
      AdtLftOk D Γ Alpha T αs τs ∧
        ∃ T_d, D.HasTypeDecl T T_d ∧
          (∀ j (hj : j < τs.length) (q : Polarity),
            (T_d.tyVarVariance j).PolarityOk p q →
            τs[j].StrongEndable D Δ Γ Alpha q)
  -- as for `Subtype-Cons`, the lifetime and type arguments of a constructor
  -- application are checked by delegating to the folded ADT
  | .cons T _ αs τs υs =>
      (Value.adt T αs τs).StrongEndable D Δ Γ Alpha p ∧
        ∀ υ ∈ υs, υ.StrongEndable D Δ Γ Alpha p
  | .bot _ => True
termination_by τ => sizeOf τ
decreasing_by
  all_goals
    first
      | (have hmem := List.sizeOf_lt_of_mem (by assumption)
         simp only [Value.tuple.sizeOf_spec, Value.cons.sizeOf_spec]
         omega)
      | (have hmem := List.sizeOf_lt_of_mem (List.getElem_mem (by assumption))
         simp only [Value.adt.sizeOf_spec]
         omega)
      | (simp only [Value.mutBorrow.sizeOf_spec, Value.mutLoan.sizeOf_spec,
           Value.shrLoan.sizeOf_spec, Value.box.sizeOf_spec,
           Value.adt.sizeOf_spec, Value.cons.sizeOf_spec]
         omega)
      -- the `.cons` clause delegates to the folded ADT, which is smaller
      -- because a constructor application also stores its field values
      | (have hpos : 0 < sizeOf υs := by
           cases υs with
           | nil => simp
           | cons a l => simp; omega
         simp only [Value.adt.sizeOf_spec, Value.cons.sizeOf_spec]
         omega)

/-- Pointwise strong endability of a BC environment, at positive polarity. -/
@[typst "pstrongendableenv" [true, true, true, true, true] false]
def Env.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime)
    (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.StrongEndable D Δ Γ Alpha .positive)

def Value.isBorrowFor (Alpha : Finset Lifetime) : Value → Prop
  | .mutBorrow α _ _ => LftMem α Alpha
  | .shrBorrow α _ => LftMem α Alpha
  | _ => False

@[typst "pisendlftgroup"]
def IsEndableLftGroup (Γ : LftCtx) (Alpha : Finset Lifetime) : Prop :=
  (∀ α ∈ Alpha, LftLive Γ α) ∧
  (∀ α ∈ Alpha, α ∉ Γ.frozen) ∧
  (∀ α ∈ Alpha, ∀ β, LftLe Γ (some β) (some α) →
    LftDead Γ (some β) ∨ β ∈ Alpha)

@[typst "pwellformedlftctx"]
def LftCtx.WellFormed (Γ : LftCtx) : Prop :=
  ∀ c ∈ Γ.constraints,
    LftLive Γ c.shorter ∧ LftLive Γ c.longer

mutual

/-- Recursive endability of a BC value. Pending mutable borrows are checked
    directly; other mutable borrows recurse into their current type. -/
@[typst "pendable" [true, true, true, true, true] false]
def Value.Endable
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) :
    Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.EndableAll D Δ Γ Alpha τs
  /- The recursion into `τ_c` is *unconditional*: skipping it for a borrow that
     is being ended would let an obligation nested inside the current type
     escape the check, which is what breaks preservation of forgettability and
     subtyping under lifetime ending. -/
  | .mutBorrow α τ_p τ_c =>
      ((α = none ∨ LftMem α Alpha) → Subtype D Δ (Γ.killSet Alpha) ∅ τ_c τ_p) ∧
      τ_c.Endable D Δ Γ Alpha
  | .shrBorrow _ _ => True
  | .mutLoan _ τ => τ.Endable D Δ Γ Alpha
  | .shrLoan _ τ => τ.Endable D Δ Γ Alpha
  | .box τ => τ.Endable D Δ Γ Alpha
  -- Only the type parameters that the declaration's endability clause selects
  -- have to be endable. `wf_endable` guarantees this is enough: no declared
  -- field of `T` can reach a non-selected parameter in a position that ending
  -- has to explore (see `WfEndable`'s `.var` case).
  | .adt T αs τs =>
      AdtLftOk D Γ Alpha T αs τs ∧
        ∃ T_d, D.HasTypeDecl T T_d ∧
        Values.EndableSel D Δ Γ Alpha τs T_d.«end» ∧
        -- The type arguments that `T`'s forget clause constrains must be
        -- forgettable, exactly as `Forgettable-Adt` requires them to be.
        -- Instantiating a declared field type of `T` goes through `SubstOk`,
        -- whose type-variable component is precisely this; without it the field
        -- types of an endable ADT are not endable
        -- (`TypeDecl.fieldTypes_endable`). It is stated in the *killed*
        -- context, which is where ending has to reason, and its *body* is
        -- guarded exactly as `AdtLftOk`'s is, so that a declared frozen ADT
        -- stays endable (`BCValueAllFrozenDeep.endable`). The `𝒟[T] = T_d`
        -- premise itself is not guarded: reading `T`'s endability and forget
        -- clauses requires `T` to be declared outright.
        (AdtLftPending Alpha αs →
          ∀ C, T_d.forget = some C →
            ∀ j (hj : j < τs.length) (inside_j : Bool),
              C.vars[j]? = some (some inside_j) →
              Forgettable D Δ (Γ.killSet Alpha) ∅ inside_j τs[j])
  | .cons _ _ _ _ υs => Values.EndableAll D Δ Γ Alpha υs
  | .bot _ => True

def Values.EndableAll
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) :
    List Value → Prop
  | [] => True
  | τ :: τs => τ.Endable D Δ Γ Alpha ∧ Values.EndableAll D Δ Γ Alpha τs

/-- Endability of the type parameters selected by an endability clause. The two
    lists are walked in lockstep; surplus type parameters impose no condition,
    as for `Values.isMoveableSel`. -/
def Values.EndableSel
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) :
    List Value → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => True
  | τ :: τs, b :: bs =>
      (b = true → τ.Endable D Δ Γ Alpha) ∧
        Values.EndableSel D Δ Γ Alpha τs bs

end

abbrev Values.Endable
    (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.Endable D Δ Γ Alpha

/-- Pointwise recursive endability of a BC environment. -/
@[typst "pendable" [true, true, true, true, true] false]
def Endable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.Endable D Δ Γ Alpha

/-- Environment subtyping, lifted pointwise at `Α = ∅`.

    `List.Forall₂` on `Env.bindings` is exactly the reference's element-by-element
    recursion: BC environments are plain binding lists, so equal length plus a
    pointwise relation is the same statement. BC subtyping carries no loan set, so
    there is nothing to accumulate — unlike the LLBCα counterpart.

    See `doc/BC/06-subtyping.typ` (§ Environment subtyping). -/
@[typst "jsubenv" [true, true, true, true, true]]
def EnvSubtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Subtype D Δ Γ ∅ p.2 p'.2)
    Ω.bindings Ω'.bindings

@[typst "jallvalid" [true, true]]
def Env.AllValidLifetimes (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllValidLifetimes Γ p.2

@[typst "pfresh"]
def LftCtx.fresh (Γ : LftCtx) (α : Lifetime) : Prop :=
  α ∉ Γ.live ∧ α ∉ Γ.frozen ∧
  ∀ c ∈ Γ.constraints,
    c.shorter ≠ α ∧ c.longer ≠ α

@[typst "laddlive" [true, true] false]
def LftCtx.addLive (Γ : LftCtx) (α : Lifetime) : LftCtx :=
  { Γ with live := insert α Γ.live }

@[typst "laddconstraint" [true, true] false]
def LftCtx.addConstraint (Γ : LftCtx) (c : LftConstraint) : LftCtx :=
  { Γ with constraints := insert c Γ.constraints }

@[typst "lremoveconstraint" [true, true] false]
def LftCtx.removeConstraint (Γ : LftCtx) (c : LftConstraint) : LftCtx :=
  { Γ with constraints := Γ.constraints \ {c} }

/-- The reorganization judgement without reflexivity and transivity - see `Reorg` below for the full judgement -/
@[rules "BC reorganization rules (without reflexivity and transitivity)", "Reorg", typst "jreorg" [true, true, true, true, true, true]]
inductive DirectReorg (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  | subtype :
      Γ' = Γ →
      EnvSubtype D Δ Γ Ω Ω' →
      Env.AllValidLifetimes Γ Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshLifetime : ∀ {α : Lifetime},
      Γ.fresh α →
      Γ' = Γ.addLive α →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addConstraint : ∀ {α β : Lifetime},
      LftLive Γ α →
      LftLive Γ β →
      Γ' = Γ.addConstraint ⟨α, β⟩ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /- `Reorg-CollapseLifetimes`. Unlike `substLifetimes`, `σ` is *not* injective:
     it merges the lifetimes of `Alpha` into the representative `α₀`. Two
     premises keep that sound. `α₀ ∈ Alpha` keeps the collapse inside `Alpha`,
     so that, together with the equivalence premise, a live lifetime is never
     collapsed onto a dead one and revives it. `∀ α ∈ Γ.frozen, σ α = α` is the
     guard `substLifetimes` states verbatim: frozen lifetimes are identified by
     name in the function signature, so they may not be renamed.

     The frozen guard does not forbid a frozen lifetime in `Alpha`; it forces
     any such lifetime to *be* `α₀`, since `σ` maps it both to itself and to
     `α₀`. So `Alpha` holds at most one frozen lifetime, and an equivalence
     class containing one collapses onto it.

     Note for the soundness proof: the dead-revival argument needs
     `LftCtx.WellFormed Γ` (every stored constraint relates two live
     lifetimes). Without it, `Γ ⊢ α = α₀` can hold with `α` live and `α₀`
     dead — take `Γ.live = {α}` and `Γ.constraints = {α ≤ α₀}`, where
     `LftDead.mem` and `LftLe.deadLe` supply the missing direction — and
     collapsing then makes `α₀` live again. -/
  | collapseLifetimes : ∀ {σ : Lifetime → Lifetime} {Alpha : Finset Lifetime}
      {α₀ : Lifetime},
      (∀ α ∈ Alpha, ∀ β ∈ Alpha, LftEq Γ (some α) (some β)) →
      (∀ α ∈ Γ.frozen, σ α = α) →
      α₀ ∈ Alpha →
      (∀ α ∈ Alpha, σ α = α₀) →
      (∀ α ∉ Alpha, σ α = α) →
      Γ' = LftCtx.substLifetimes σ Γ →
      Ω' = Env.substLifetimes σ Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      Function.Injective σ →
      (∀ α ∈ Γ.frozen, σ α = α) →
      LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Alpha : Finset Lifetime},
      IsEndableLftGroup Γ Alpha →
      Endable D Δ Γ Alpha Ω →
      Env.EndLifetimes D Alpha Ω Ω' →
      Γ' = Γ.endLifetimes Alpha →
      DirectReorg D Δ Γ Ω Γ' Ω'

/-- The full reorganization judgement `𝒟, Δ ⊢ (Γ, Ω) ⟹ (Γ', Ω')`.

    The reference states `Reorg-Refl` and `Reorg-Trans` as rules of the
    judgement itself. Here the judgement is instead the reflexive-transitive
    closure of the *direct* rules above, so those two have no constructor
    of their own and do not appear in the generated document. The two
    presentations are equivalent. -/
@[typst "jreorg" [true, true, true, true, true, true]]
def Reorg (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop :=
  Relation.ReflTransGen
    (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2)
    (Γ, Ω) (Γ', Ω')

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.EndLifetimes.lit
attribute [docRule "Var"] Value.EndLifetimes.var
attribute [docRule "Tuple"] Value.EndLifetimes.tuple
attribute [docRule "Box"] Value.EndLifetimes.box
attribute [docRule "MutBorrow-Dead"] Value.EndLifetimes.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Value.EndLifetimes.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Value.EndLifetimes.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Value.EndLifetimes.shrBorrowLive
attribute [docRule "MutLoan-Dead"] Value.EndLifetimes.mutLoanDead
attribute [docRule "MutLoan-Live"] Value.EndLifetimes.mutLoanLive
attribute [docRule "SharedLoan-Dead"] Value.EndLifetimes.shrLoanDead
attribute [docRule "SharedLoan-Live"] Value.EndLifetimes.shrLoanLive
attribute [docRule "Bottom"] Value.EndLifetimes.bot
attribute [docRule "Adt"] Value.EndLifetimes.adt
attribute [docRule "Cons"] Value.EndLifetimes.cons
attribute [docRule "Literal"] Value.StrongEndLifetimes.lit
attribute [docRule "Var"] Value.StrongEndLifetimes.var
attribute [docRule "Tuple"] Value.StrongEndLifetimes.tuple
attribute [docRule "Box"] Value.StrongEndLifetimes.box
attribute [docRule "MutBorrow-Dead"] Value.StrongEndLifetimes.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Value.StrongEndLifetimes.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Value.StrongEndLifetimes.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Value.StrongEndLifetimes.shrBorrowLive
attribute [docRule "MutLoan-Dead"] Value.StrongEndLifetimes.mutLoanDead
attribute [docRule "MutLoan-Live"] Value.StrongEndLifetimes.mutLoanLive
attribute [docRule "SharedLoan-Dead"] Value.StrongEndLifetimes.shrLoanDead
attribute [docRule "SharedLoan-Live"] Value.StrongEndLifetimes.shrLoanLive
attribute [docRule "Bottom"] Value.StrongEndLifetimes.bot
attribute [docRule "Adt"] Value.StrongEndLifetimes.adt
attribute [docRule "Cons"] Value.StrongEndLifetimes.cons
attribute [docRule "EndLifetimes"] DirectReorg.endLifetimes
attribute [docKeepEqualities] DirectReorg.endLifetimes
attribute [docRule "Subtype"] DirectReorg.subtype
attribute [docRule "FreshLifetime"] DirectReorg.freshLifetime
attribute [docRule "AddConstraint"] DirectReorg.addConstraint
attribute [docRule "CollapseLifetimes"] DirectReorg.collapseLifetimes
attribute [docRule "SubstLifetimes"] DirectReorg.substLifetimes

end BorrowCheck.BC

end
