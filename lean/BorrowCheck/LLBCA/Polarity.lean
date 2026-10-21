module

public import BorrowCheck.BC.Declarations
public import BorrowCheck.LLBCA.LftCtx
public import BorrowCheck.DocGen.Attr

@[expose] public section

/-!
# Polarity of the mixed judgements and output lifetimes

`doc/Proofs/llbca.typ`, § Lifetime contexts and ghost lifetimes, *Mixed judgements*,
paragraph *Polarity*: the mixed judgements carry, next to `G`, a polarity
`ε ::= ∘ | +Γ_b | ±Γ_b | −Γ_b`, where `Γ_b` (an LLBCα lifetime context) is the protection
context; it is never an opened context (top-level uses start with the context of the
judgement, and the rules for function pointers pass it down unchanged). Paragraph *Output lifetimes*: `lifetimes⁺(𝒟, τ)` is the set of the free output lifetimes,
defined by the judgement `pos_lifetime` (`PosLifetime`). Paragraph *Protected output lifetimes*:
`protected_{Γ_b,G}(𝒟, Γ, τ)` (`Protected`), the protection premise of
`SubtypeMixed-FnPtr-Neg-Kill` and `SharedSubtypeMixed-FnPtr-Neg-Kill`, asks that every output
occurrence (`pos_occurrence`, `PosOccurrence`), free or bound, be safe (`safe`, `Safe`).
Paragraph *Definition (pure types)*: `pure_type(τ)` (`PureType`), their purity premise (RC-14).
-/

namespace BorrowCheck.LLBCA

/-- The polarity `ε ::= ∘ | +Γ_b | ±Γ_b | −Γ_b` of the mixed judgements: `∘` is the reading of
    the whole function-pointer comparison in `kill(Γ, G)` (not written in the reference), `+Γ_b`
    the reading of the outputs of the function-pointer comparisons (`-FnPtr-Pos`), `±Γ_b` the
    reading of the pins of function pointers (RC-19), of the links between a value given back
    and a future type and of the views of values reached by a shared view (RC-18), and `−Γ_b`
    the reading of the negative leaves, protected in the protection context `Γ_b`. -/
inductive Polarity where
  /-- `∘` -/
  | circ
  /-- `+Γ_b` -/
  | pos (Γ_b : LftCtx)
  /-- `±Γ_b` -/
  | pm (Γ_b : LftCtx)
  /-- `−Γ_b` -/
  | neg (Γ_b : LftCtx)

attribute [typst "polcirc"] Polarity.circ
attribute [typst "polpos" [true] false] Polarity.pos
attribute [typst "polpm" [true] false] Polarity.pm
attribute [typst "polneg" [true] false] Polarity.neg

/-- `pos_lifetime(𝒟, variance, τ, α)` (`doc/Proofs/llbca.typ`, *Output lifetimes*,
    `fig-llbca-poslft`): the free lifetime `α` occurs in the BC type `τ` at a position which,
    relative to an enclosing position of variance `variance`, is not contravariant. The
    variance is reversed at each parameter of a function-pointer type, composed with the
    declared variance at each ADT argument, and becomes invariant under the promise and the
    current type of a mutable borrow; the lifetime of a borrow and the lifetime arguments of an
    ADT take the current variance, as do the fields of a constructor value (`PosLifetime-Cons`;
    its type arguments are not read); both branches of a conditional type `if s then τ_0 else τ_1`
    are read at the current variance (`PosLifetime-IfThenElse`). The lifetimes of the
    where-clauses and the bound lifetimes
    are not included (the free lifetime `α` is coerced into an optional lifetime of a type,
    `LftVar.ofOpt (some α)`), and no rule applies to the other BC types. -/
@[rules "Lifetimes of a BC type at a non-contravariant position", "PosLifetime",
  typst "pposlft" [true, true, true, true]]
inductive PosLifetime : BC.DeclCtx → BC.Variance → BC.Value → BC.Lifetime → Prop where
  /-- PosLifetime-SharedBorrow-Lft -/
  | shrBorrowLft : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ τ : BC.Value}
      {α : BC.Lifetime},
      v₀ = .shrBorrow (BC.LftVar.ofOpt (some α)) τ →
      variance ≠ .contravariant →
      PosLifetime D variance v₀ α
  /-- PosLifetime-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ τ : BC.Value}
      {κ : Option BC.LftVar} {α : BC.Lifetime},
      v₀ = .shrBorrow κ τ →
      PosLifetime D variance τ α →
      PosLifetime D variance v₀ α
  /-- PosLifetime-MutableBorrow-Lft -/
  | mutBorrowLft : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ τ_p τ_c : BC.Value}
      {α : BC.Lifetime},
      v₀ = .mutBorrow (BC.LftVar.ofOpt (some α)) τ_p τ_c →
      variance ≠ .contravariant →
      PosLifetime D variance v₀ α
  /-- PosLifetime-MutableBorrow-Promise -/
  | mutBorrowPromise : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ τ_p τ_c : BC.Value}
      {κ : Option BC.LftVar} {α : BC.Lifetime},
      v₀ = .mutBorrow κ τ_p τ_c →
      PosLifetime D .invariant τ_p α →
      PosLifetime D variance v₀ α
  /-- PosLifetime-MutableBorrow-Current -/
  | mutBorrowCurrent : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ τ_p τ_c : BC.Value}
      {κ : Option BC.LftVar} {α : BC.Lifetime},
      v₀ = .mutBorrow κ τ_p τ_c →
      PosLifetime D .invariant τ_c α →
      PosLifetime D variance v₀ α
  /-- PosLifetime-Box -/
  | box : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ τ : BC.Value} {α : BC.Lifetime},
      v₀ = .box τ →
      PosLifetime D variance τ α →
      PosLifetime D variance v₀ α
  /-- PosLifetime-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ : BC.Value} {τs : List BC.Value}
      {α : BC.Lifetime},
      v₀ = .tuple τs →
      ∀ i (hi : i < τs.length),
      PosLifetime D variance τs[i] α →
      PosLifetime D variance v₀ α
  /-- PosLifetime-Adt-Lft -/
  | adtLft : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ : BC.Value} {T : String}
      {T_d : BC.TypeDecl} {κs : List (Option BC.LftVar)} {τs : List BC.Value}
      {α : BC.Lifetime},
      v₀ = .adt T κs τs →
      ∀ i (hi : i < κs.length),
      D.HasTypeDecl T T_d →
      κs[i] = BC.LftVar.ofOpt (some α) →
      variance.compose (T_d.lftVariance i) ≠ .contravariant →
      PosLifetime D variance v₀ α
  /-- PosLifetime-Adt-Arg -/
  | adtArg : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ : BC.Value} {T : String}
      {T_d : BC.TypeDecl} {κs : List (Option BC.LftVar)} {τs : List BC.Value}
      {α : BC.Lifetime},
      v₀ = .adt T κs τs →
      ∀ j (hj : j < τs.length),
      D.HasTypeDecl T T_d →
      PosLifetime D (variance.compose (T_d.tyVarVariance j)) τs[j] α →
      PosLifetime D variance v₀ α
  /-- PosLifetime-Cons -/
  | cons : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ : BC.Value} {T : String} {n : Nat}
      {τs υs : List BC.Value} {α : BC.Lifetime},
      v₀ = .cons T n τs υs →
      ∀ k (hk : k < υs.length),
      PosLifetime D variance υs[k] α →
      PosLifetime D variance v₀ α
  /-- PosLifetime-FnPtr-Param -/
  | fnPtrParam : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ τ_o : BC.Value} {n : Nat}
      {C : List BC.LftVarConstraint} {τs : List BC.Value} {α : BC.Lifetime},
      v₀ = .fnPtr n C τs τ_o →
      ∀ k (hk : k < τs.length),
      PosLifetime D variance.reverse τs[k] α →
      PosLifetime D variance v₀ α
  /-- PosLifetime-FnPtr-Out -/
  | fnPtrOut : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ τ_o : BC.Value} {n : Nat}
      {C : List BC.LftVarConstraint} {τs : List BC.Value} {α : BC.Lifetime},
      v₀ = .fnPtr n C τs τ_o →
      PosLifetime D variance τ_o α →
      PosLifetime D variance v₀ α
  /-- PosLifetime-IfThenElse -/
  | ifThenElse : ∀ {D : BC.DeclCtx} {variance : BC.Variance} {v₀ τ τ₀ τ₁ : BC.Value}
      {s : BC.SymbolId} {α : BC.Lifetime},
      v₀ = .ifThenElse s τ₀ τ₁ →
      τ = τ₀ ∨ τ = τ₁ →
      PosLifetime D variance τ α →
      PosLifetime D variance v₀ α

attribute [docRule "SharedBorrow-Lft"] PosLifetime.shrBorrowLft
attribute [docRule "SharedBorrow"] PosLifetime.shrBorrow
attribute [docRule "MutableBorrow-Lft"] PosLifetime.mutBorrowLft
attribute [docRule "MutableBorrow-Promise"] PosLifetime.mutBorrowPromise
attribute [docRule "MutableBorrow-Current"] PosLifetime.mutBorrowCurrent
attribute [docRule "Box"] PosLifetime.box
attribute [docRule "Tuple"] PosLifetime.tuple
attribute [docRule "Adt-Lft"] PosLifetime.adtLft
attribute [docRule "Adt-Arg"] PosLifetime.adtArg
attribute [docRule "Cons"] PosLifetime.cons
attribute [docRule "FnPtr-Param"] PosLifetime.fnPtrParam
attribute [docRule "FnPtr-Out"] PosLifetime.fnPtrOut
attribute [docRule "IfThenElse"] PosLifetime.ifThenElse

/-- `lifetimes⁺(𝒟, τ) ::= {α | pos_lifetime(𝒟, +, τ, α)}` (`doc/Proofs/llbca.typ`, *Output
    lifetimes*): the free output lifetimes of a BC type. -/
@[typst "plftspos" [true, true] false]
def posLifetimes (D : BC.DeclCtx) (τ : BC.Value) : Set BC.Lifetime :=
  {α | PosLifetime D .covariant τ α}

/-- `stored(C)` (`doc/Proofs/llbca.typ`, *Protected output lifetimes*): the constraints
    `α ≤ β` between two lifetimes of a list `C` of optional constraints. -/
@[typst "pstored" [true] false]
def storedConstraints (C : List BC.LftOptConstraint) : Finset BC.LftConstraint :=
  (C.filterMap (fun c =>
    match c.shorter, c.longer with
    | some γ, some γ' => some (⟨γ, γ'⟩ : BC.LftConstraint)
    | _, _ => none)).toFinset

/-- `r ≤*_K o` (`doc/Proofs/llbca.typ`, *Protected output lifetimes*): a path of stored
    constraints of `K` from `r` to `o` (reflexive-transitive closure, without _Lft-Dead-Le_). -/
@[typst "ppath" [true, true, true] false]
def LftPath (K : Finset BC.LftConstraint) (r o : BC.Lifetime) : Prop :=
  Relation.ReflTransGen (fun x y => (⟨x, y⟩ : BC.LftConstraint) ∈ K) r o

/-- `pos_occurrence_{Γ_b,G}(𝒟, Γ, K, B, variance, τ, Γ', K', B', o)` (`doc/Proofs/llbca.typ`,
    *Protected output lifetimes*, `fig-llbca-posocc`): the lifetime `o` occurs in the BC type
    `τ` at a position which, relative to an enclosing position of variance `variance`, is not
    contravariant, read in the context `Γ'` obtained from `Γ` by opening the binders of the
    function-pointer types of `τ` enclosing the position. `K'` extends the stored constraints
    `K` with the where-clauses of these binders (`stored(open(β⃗, C))`, unaffected by the
    lifetimes that opening ends); `B'` extends `B` with the binders of the function-pointer
    types at non-contravariant positions (RC-6). Mirrors `PosLifetime`, except that the rules
    for function pointers open the binders `β⃗`, fresh for
    `lifetimes(Γ) ∪ lifetimes(K) ∪ lifetimes(Γ_b) ∪ G ∪ lifetimes(τ)`, and continue in
    `Γ ∪ {β⃗, open(β⃗, C)}`. -/
@[rules "Output occurrences of a BC type, with the binders opened", "PosOccurrence",
  typst "pposocc" [true, true, true, true, true, true, true, true, true, true, true, true]]
inductive PosOccurrence : LftCtx → Finset BC.Lifetime → BC.DeclCtx → LftCtx →
    Finset BC.LftConstraint → List BC.Lifetime → BC.Variance → BC.Value → LftCtx →
    Finset BC.LftConstraint → List BC.Lifetime → BC.Lifetime → Prop where
  /-- PosOccurrence-SharedBorrow-Lft -/
  | shrBorrowLft : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ τ : BC.Value} {α : BC.Lifetime},
      v₀ = .shrBorrow (BC.LftVar.ofOpt (some α)) τ →
      Γ' = Γ →
      K' = K →
      B' = B →
      variance ≠ .contravariant →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' α
  /-- PosOccurrence-SharedBorrow -/
  | shrBorrow : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ τ : BC.Value}
      {κ : Option BC.LftVar} {o : BC.Lifetime},
      v₀ = .shrBorrow κ τ →
      PosOccurrence Γ_b G D Γ K B variance τ Γ' K' B' o →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' o
  /-- PosOccurrence-MutableBorrow-Lft -/
  | mutBorrowLft : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ τ_p τ_c : BC.Value}
      {α : BC.Lifetime},
      v₀ = .mutBorrow (BC.LftVar.ofOpt (some α)) τ_p τ_c →
      Γ' = Γ →
      K' = K →
      B' = B →
      variance ≠ .contravariant →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' α
  /-- PosOccurrence-MutableBorrow-Promise -/
  | mutBorrowPromise : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx}
      {Γ Γ' : LftCtx} {K K' : Finset BC.LftConstraint} {B B' : List BC.Lifetime}
      {variance : BC.Variance}
      {v₀ τ_p τ_c : BC.Value} {κ : Option BC.LftVar} {o : BC.Lifetime},
      v₀ = .mutBorrow κ τ_p τ_c →
      PosOccurrence Γ_b G D Γ K B .invariant τ_p Γ' K' B' o →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' o
  /-- PosOccurrence-MutableBorrow-Current -/
  | mutBorrowCurrent : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx}
      {Γ Γ' : LftCtx} {K K' : Finset BC.LftConstraint} {B B' : List BC.Lifetime}
      {variance : BC.Variance}
      {v₀ τ_p τ_c : BC.Value} {κ : Option BC.LftVar} {o : BC.Lifetime},
      v₀ = .mutBorrow κ τ_p τ_c →
      PosOccurrence Γ_b G D Γ K B .invariant τ_c Γ' K' B' o →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' o
  /-- PosOccurrence-Box -/
  | box : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ τ : BC.Value} {o : BC.Lifetime},
      v₀ = .box τ →
      PosOccurrence Γ_b G D Γ K B variance τ Γ' K' B' o →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' o
  /-- PosOccurrence-Tuple -/
  | tuple : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ : BC.Value}
      {τs : List BC.Value} {o : BC.Lifetime},
      v₀ = .tuple τs →
      ∀ i (hi : i < τs.length),
      PosOccurrence Γ_b G D Γ K B variance τs[i] Γ' K' B' o →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' o
  /-- PosOccurrence-Adt-Lft -/
  | adtLft : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ : BC.Value} {T : String}
      {T_d : BC.TypeDecl} {κs : List (Option BC.LftVar)} {τs : List BC.Value}
      {α : BC.Lifetime},
      v₀ = .adt T κs τs →
      Γ' = Γ →
      K' = K →
      B' = B →
      ∀ i (hi : i < κs.length),
      D.HasTypeDecl T T_d →
      κs[i] = BC.LftVar.ofOpt (some α) →
      variance.compose (T_d.lftVariance i) ≠ .contravariant →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' α
  /-- PosOccurrence-Adt-Arg -/
  | adtArg : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ : BC.Value} {T : String}
      {T_d : BC.TypeDecl} {κs : List (Option BC.LftVar)} {τs : List BC.Value}
      {o : BC.Lifetime},
      v₀ = .adt T κs τs →
      ∀ j (hj : j < τs.length),
      D.HasTypeDecl T T_d →
      PosOccurrence Γ_b G D Γ K B (variance.compose (T_d.tyVarVariance j)) τs[j] Γ' K' B' o →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' o
  /-- PosOccurrence-Cons -/
  | cons : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ : BC.Value} {T : String} {n : Nat}
      {τs υs : List BC.Value} {o : BC.Lifetime},
      v₀ = .cons T n τs υs →
      ∀ k (hk : k < υs.length),
      PosOccurrence Γ_b G D Γ K B variance υs[k] Γ' K' B' o →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' o
  /-- PosOccurrence-FnPtr-Param -/
  | fnPtrParam : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ τ_o : BC.Value} {n : Nat}
      {C : List BC.LftVarConstraint} {τs : List BC.Value} {βs B₁ : List BC.Lifetime}
      {o : BC.Lifetime},
      v₀ = .fnPtr n C τs τ_o →
      ∀ k (hk : k < τs.length),
      BC.Fresh n βs (Γ.lifetimes ∪ BC.LftConstraint.lifetimes K ∪ Γ_b.lifetimes ∪ G ∪
        v₀.allLifetimes) →
      B₁ = (if variance = .contravariant then B else B ++ βs) →
      PosOccurrence Γ_b G D (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C))
        (K ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)) B₁
        variance.reverse (τs[k].openBody (βs.map some)) Γ' K' B' o →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' o
  /-- PosOccurrence-FnPtr-Out -/
  | fnPtrOut : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ τ_o : BC.Value} {n : Nat}
      {C : List BC.LftVarConstraint} {τs : List BC.Value} {βs B₁ : List BC.Lifetime}
      {o : BC.Lifetime},
      v₀ = .fnPtr n C τs τ_o →
      BC.Fresh n βs (Γ.lifetimes ∪ BC.LftConstraint.lifetimes K ∪ Γ_b.lifetimes ∪ G ∪
        v₀.allLifetimes) →
      B₁ = (if variance = .contravariant then B else B ++ βs) →
      PosOccurrence Γ_b G D (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C))
        (K ∪ storedConstraints (BC.LftVarConstraint.openFree (βs.map some) C)) B₁
        variance (τ_o.openBody (βs.map some)) Γ' K' B' o →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' o
  /-- PosOccurrence-IfThenElse -/
  | ifThenElse : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {D : BC.DeclCtx} {Γ Γ' : LftCtx}
      {K K' : Finset BC.LftConstraint}
      {B B' : List BC.Lifetime} {variance : BC.Variance} {v₀ τ τ₀ τ₁ : BC.Value}
      {s : BC.SymbolId} {o : BC.Lifetime},
      v₀ = .ifThenElse s τ₀ τ₁ →
      τ = τ₀ ∨ τ = τ₁ →
      PosOccurrence Γ_b G D Γ K B variance τ Γ' K' B' o →
      PosOccurrence Γ_b G D Γ K B variance v₀ Γ' K' B' o

attribute [docRule "SharedBorrow-Lft"] PosOccurrence.shrBorrowLft
attribute [docRule "SharedBorrow"] PosOccurrence.shrBorrow
attribute [docRule "MutableBorrow-Lft"] PosOccurrence.mutBorrowLft
attribute [docRule "MutableBorrow-Promise"] PosOccurrence.mutBorrowPromise
attribute [docRule "MutableBorrow-Current"] PosOccurrence.mutBorrowCurrent
attribute [docRule "Box"] PosOccurrence.box
attribute [docRule "Tuple"] PosOccurrence.tuple
attribute [docRule "Adt-Lft"] PosOccurrence.adtLft
attribute [docRule "Adt-Arg"] PosOccurrence.adtArg
attribute [docRule "Cons"] PosOccurrence.cons
attribute [docRule "FnPtr-Param"] PosOccurrence.fnPtrParam
attribute [docRule "FnPtr-Out"] PosOccurrence.fnPtrOut
attribute [docRule "IfThenElse"] PosOccurrence.ifThenElse

/-- `safe_{Γ_b,G}(Γ, K, B, o)` (`doc/Proofs/llbca.typ`, *Protected output lifetimes*,
    `fig-llbca-safe`), read in the opened context `Γ`: the occurrence `o` is anchored below,
    through a path of stored constraints of `K`, by a lifetime `r` frozen in `Γ_b`, an anchor of
    `Γ_b` for every ghost of `G` (RC-11, RC-22: `(g, r) ∈ anchors(Γ_b)`) and live in
    `kill(Γ_b, G)` (`Safe-Anchor`), or such an `r` has a path of `K` to a lifetime dead in `Γ`
    (`Safe-Dead`, RC-7: the function pointer can then not be called), or `o` is one of the
    binders `B` whose upper bounds in `K` are all safe (`Safe-Bound`). -/
@[rules "Safe output occurrences", "Safe",
  typst "psafe" [true, true, true, true, true, true]]
inductive Safe : LftCtx → Finset BC.Lifetime → LftCtx → Finset BC.LftConstraint →
    List BC.Lifetime → BC.Lifetime → Prop where
  /-- Safe-Anchor -/
  | anchor : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {Γ : LftCtx}
      {K : Finset BC.LftConstraint} {B : List BC.Lifetime} {o r : BC.Lifetime},
      r ∈ Γ_b.frozen →
      (∀ g ∈ G, (g, r) ∈ Γ_b.anchors) →
      BC.LftLive (Γ_b.toLftCtx.killSet G) r →
      LftPath K r o →
      Safe Γ_b G Γ K B o
  /-- Safe-Dead -/
  | dead : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {Γ : LftCtx}
      {K : Finset BC.LftConstraint} {B : List BC.Lifetime} {o r d : BC.Lifetime},
      r ∈ Γ_b.frozen →
      (∀ g ∈ G, (g, r) ∈ Γ_b.anchors) →
      BC.LftLive (Γ_b.toLftCtx.killSet G) r →
      LftPath K r d →
      BC.LftDead Γ.toLftCtx (some d) →
      Safe Γ_b G Γ K B o
  /-- Safe-Bound -/
  | bound : ∀ {Γ_b : LftCtx} {G : Finset BC.Lifetime} {Γ : LftCtx}
      {K : Finset BC.LftConstraint} {B : List BC.Lifetime} {o : BC.Lifetime},
      o ∈ B →
      (∀ γ, ⟨o, γ⟩ ∈ K → Safe Γ_b G Γ K B γ) →
      Safe Γ_b G Γ K B o

attribute [docRule "Anchor"] Safe.anchor
attribute [docRule "Dead"] Safe.dead
attribute [docRule "Bound"] Safe.bound

/-- `pure_type(τ)` (`doc/Proofs/llbca.typ`, *Definition (pure types)*, RC-14): the BC type `τ`
    contains no `⊥`, loan, reserved borrow or loan, symbolic value or conditional type, at any
    depth (inside nested function-pointer types too), except in the type arguments of a
    constructor value. The purity premise of `SubtypeMixed-FnPtr-Neg-Kill` and
    `SharedSubtypeMixed-FnPtr-Neg-Kill`, on their right-hand side.

    The reference defines it by equations; it is mechanized as an inductive predicate with one
    constructor per equation whose right-hand side is not `false`. As in the reference, the
    optional lifetimes `κ^?` are free, bound or `∅`, and the parameters and the output of a
    function-pointer type are read without opening its binders. -/
@[rules "Pure types", "PureType", typst "ppuretype" [true] false]
inductive PureType : BC.Value → Prop where
  | lit : ∀ {v : BC.Value} {τ_lit : BC.Literal.Ty},
      v = .lit τ_lit →
      PureType v
  | var : ∀ {v : BC.Value} {a : String},
      v = .var a →
      PureType v
  | tuple : ∀ {v : BC.Value} {τs : List BC.Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), PureType τs[i]) →
      PureType v
  | mutBorrow : ∀ {v : BC.Value} {κ : Option BC.LftVar} {τ_p τ_c : BC.Value},
      v = .mutBorrow κ τ_p τ_c →
      PureType τ_p →
      PureType τ_c →
      PureType v
  | shrBorrow : ∀ {v : BC.Value} {κ : Option BC.LftVar} {τ : BC.Value},
      v = .shrBorrow κ τ →
      PureType τ →
      PureType v
  | box : ∀ {v τ : BC.Value},
      v = .box τ →
      PureType τ →
      PureType v
  | adt : ∀ {v : BC.Value} {T : String} {κs : List (Option BC.LftVar)} {τs : List BC.Value},
      v = .adt T κs τs →
      (∀ j (hj : j < τs.length), PureType τs[j]) →
      PureType v
  | cons : ∀ {v : BC.Value} {T : String} {n : Nat} {τs υs : List BC.Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), PureType υs[k]) →
      PureType v
  | fnPtr : ∀ {v : BC.Value} {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
      {τ : BC.Value},
      v = .fnPtr n C τs τ →
      (∀ k (hk : k < τs.length), PureType τs[k]) →
      PureType τ →
      PureType v

attribute [docRule "Literal"] PureType.lit
attribute [docRule "Var"] PureType.var
attribute [docRule "Tuple"] PureType.tuple
attribute [docRule "MutBorrow"] PureType.mutBorrow
attribute [docRule "SharedBorrow"] PureType.shrBorrow
attribute [docRule "Box"] PureType.box
attribute [docRule "Adt"] PureType.adt
attribute [docRule "Cons"] PureType.cons
attribute [docRule "FnPtr"] PureType.fnPtr

/-- `guarded_tyvar(𝒟, b, τ, a)` (`doc/Proofs/llbca.typ`, *Definition (guarded type
    parameters)*, `fig-llbca-tyguarded`, RC-15): the type variable `a` occurs in the declared
    type `τ` below a function-pointer type or in a give-back position (the promise and current
    type of a mutable borrow, the promise and future of a reserved borrow, the promise and
    current type of a reserved loan, when these two endpoints differ; RC-17, RC-17b), directly
    or in a type argument that the declaration of an ADT places at such a position
    (`GuardedTyVar-Adt-Guarded`); `b` records that the position is already one. With equal
    endpoints, the borrowed type is read at `b` (`GuardedTyVar-MutableBorrow-Refl`,
    `-ReservedBorrow-Refl`, `-ReservedLoan-Refl`). Every position substituted by `Value.substDecl` is read (constructor type
    arguments, bottoms and conditional types included). The premise
    `j < T_d.typeVars.length` of `GuardedTyVar-Adt-Guarded` is a Lean-only indexing artefact. -/
@[rules "Type variables of a declared type below a function-pointer type or a give-back",
  "GuardedTyVar",
  typst "ptyguarded" [true, true, true, true]]
inductive GuardedTyVar : BC.DeclCtx → Bool → BC.Value → String → Prop where
  | var : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {a : String},
      b = true →
      v = .var a →
      GuardedTyVar D b v a
  | box : ∀ {D : BC.DeclCtx} {b : Bool} {v τ : BC.Value} {a : String},
      v = .box τ →
      GuardedTyVar D b τ a →
      GuardedTyVar D b v a
  | tuple : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {τs : List BC.Value} {a : String}
      {i : Nat},
      v = .tuple τs →
      (hi : i < τs.length) →
      GuardedTyVar D b τs[i] a →
      GuardedTyVar D b v a
  | mutBorrowPromise : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ : Option BC.LftVar}
      {τ_p τ_c : BC.Value} {a : String},
      v = .mutBorrow κ τ_p τ_c →
      τ_p ≠ τ_c →
      GuardedTyVar D true τ_p a →
      GuardedTyVar D b v a
  | mutBorrowCurrent : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ : Option BC.LftVar}
      {τ_p τ_c : BC.Value} {a : String},
      v = .mutBorrow κ τ_p τ_c →
      τ_p ≠ τ_c →
      GuardedTyVar D true τ_c a →
      GuardedTyVar D b v a
  | mutBorrowRefl : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ : Option BC.LftVar}
      {τ : BC.Value} {a : String},
      v = .mutBorrow κ τ τ →
      GuardedTyVar D b τ a →
      GuardedTyVar D b v a
  | shrBorrow : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ : Option BC.LftVar}
      {τ : BC.Value} {a : String},
      v = .shrBorrow κ τ →
      GuardedTyVar D b τ a →
      GuardedTyVar D b v a
  | mutLoan : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ : Option BC.LftVar}
      {τ : BC.Value} {a : String},
      v = .mutLoan κ τ →
      GuardedTyVar D b τ a →
      GuardedTyVar D b v a
  | shrLoan : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ : Option BC.LftVar}
      {τ : BC.Value} {a : String},
      v = .shrLoan κ τ →
      GuardedTyVar D b τ a →
      GuardedTyVar D b v a
  | resBorrowPromise : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ κ' : Option BC.LftVar}
      {τ_p τ_f : BC.Value} {a : String},
      v = .resBorrow κ τ_p κ' τ_f →
      τ_p ≠ τ_f →
      GuardedTyVar D true τ_p a →
      GuardedTyVar D b v a
  | resBorrowFuture : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ κ' : Option BC.LftVar}
      {τ_p τ_f : BC.Value} {a : String},
      v = .resBorrow κ τ_p κ' τ_f →
      τ_p ≠ τ_f →
      GuardedTyVar D true τ_f a →
      GuardedTyVar D b v a
  | resBorrowRefl : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ κ' : Option BC.LftVar}
      {τ : BC.Value} {a : String},
      v = .resBorrow κ τ κ' τ →
      GuardedTyVar D b τ a →
      GuardedTyVar D b v a
  | resLoanPromise : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ κ' : Option BC.LftVar}
      {τ_p τ_c τ_f : BC.Value} {a : String},
      v = .resLoan κ τ_p τ_c κ' τ_f →
      τ_p ≠ τ_c →
      GuardedTyVar D true τ_p a →
      GuardedTyVar D b v a
  | resLoanCurrent : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ κ' : Option BC.LftVar}
      {τ_p τ_c τ_f : BC.Value} {a : String},
      v = .resLoan κ τ_p τ_c κ' τ_f →
      τ_p ≠ τ_c →
      GuardedTyVar D true τ_c a →
      GuardedTyVar D b v a
  | resLoanRefl : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ κ' : Option BC.LftVar}
      {τ τ_f : BC.Value} {a : String},
      v = .resLoan κ τ τ κ' τ_f →
      GuardedTyVar D b τ a →
      GuardedTyVar D b v a
  | resLoanFuture : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {κ κ' : Option BC.LftVar}
      {τ_p τ_c τ_f : BC.Value} {a : String},
      v = .resLoan κ τ_p τ_c κ' τ_f →
      GuardedTyVar D b τ_f a →
      GuardedTyVar D b v a
  | adtArg : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {T : String}
      {κs : List (Option BC.LftVar)} {τs : List BC.Value} {a : String} {j : Nat},
      v = .adt T κs τs →
      (hj : j < τs.length) →
      GuardedTyVar D b τs[j] a →
      GuardedTyVar D b v a
  | adtGuarded : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {T : String}
      {κs : List (Option BC.LftVar)} {τs : List BC.Value} {a : String} {j : Nat}
      {T_d : BC.TypeDecl} {C : BC.Constructor} {φ : BC.Value},
      v = .adt T κs τs →
      (hj : j < τs.length) →
      D.HasTypeDecl T T_d →
      C ∈ T_d.constructors →
      φ ∈ C.fields →
      (hj' : j < T_d.typeVars.length) →
      GuardedTyVar D false φ (T_d.typeVars[j]).name →
      GuardedTyVar D true τs[j] a →
      GuardedTyVar D b v a
  | consArg : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {T : String} {n : Nat}
      {τs υs : List BC.Value} {a : String} {j : Nat},
      v = .cons T n τs υs →
      (hj : j < τs.length) →
      GuardedTyVar D b τs[j] a →
      GuardedTyVar D b v a
  | cons : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {T : String} {n : Nat}
      {τs υs : List BC.Value} {a : String} {k : Nat},
      v = .cons T n τs υs →
      (hk : k < υs.length) →
      GuardedTyVar D b υs[k] a →
      GuardedTyVar D b v a
  | bot : ∀ {D : BC.DeclCtx} {b : Bool} {v τ : BC.Value} {a : String},
      v = .bot τ →
      GuardedTyVar D b τ a →
      GuardedTyVar D b v a
  | ifThenElseThen : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {s : BC.SymbolId}
      {τ₀ τ₁ : BC.Value} {a : String},
      v = .ifThenElse s τ₀ τ₁ →
      GuardedTyVar D b τ₀ a →
      GuardedTyVar D b v a
  | ifThenElseElse : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {s : BC.SymbolId}
      {τ₀ τ₁ : BC.Value} {a : String},
      v = .ifThenElse s τ₀ τ₁ →
      GuardedTyVar D b τ₁ a →
      GuardedTyVar D b v a
  | fnPtrParam : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {n : Nat}
      {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ_o : BC.Value} {a : String} {k : Nat},
      v = .fnPtr n C τs τ_o →
      (hk : k < τs.length) →
      GuardedTyVar D true τs[k] a →
      GuardedTyVar D b v a
  | fnPtrOut : ∀ {D : BC.DeclCtx} {b : Bool} {v : BC.Value} {n : Nat}
      {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ_o : BC.Value} {a : String},
      v = .fnPtr n C τs τ_o →
      GuardedTyVar D true τ_o a →
      GuardedTyVar D b v a

attribute [docRule "Var"] GuardedTyVar.var
attribute [docRule "Box"] GuardedTyVar.box
attribute [docRule "Tuple"] GuardedTyVar.tuple
attribute [docRule "MutableBorrow-Promise"] GuardedTyVar.mutBorrowPromise
attribute [docRule "MutableBorrow-Current"] GuardedTyVar.mutBorrowCurrent
attribute [docRule "MutableBorrow-Refl"] GuardedTyVar.mutBorrowRefl
attribute [docRule "SharedBorrow"] GuardedTyVar.shrBorrow
attribute [docRule "MutableLoan"] GuardedTyVar.mutLoan
attribute [docRule "SharedLoan"] GuardedTyVar.shrLoan
attribute [docRule "ReservedBorrow-Promise"] GuardedTyVar.resBorrowPromise
attribute [docRule "ReservedBorrow-Future"] GuardedTyVar.resBorrowFuture
attribute [docRule "ReservedBorrow-Refl"] GuardedTyVar.resBorrowRefl
attribute [docRule "ReservedLoan-Promise"] GuardedTyVar.resLoanPromise
attribute [docRule "ReservedLoan-Current"] GuardedTyVar.resLoanCurrent
attribute [docRule "ReservedLoan-Refl"] GuardedTyVar.resLoanRefl
attribute [docRule "ReservedLoan-Future"] GuardedTyVar.resLoanFuture
attribute [docRule "Adt-Arg"] GuardedTyVar.adtArg
attribute [docRule "Adt-Guarded"] GuardedTyVar.adtGuarded
attribute [docRule "Cons-Arg"] GuardedTyVar.consArg
attribute [docRule "Cons"] GuardedTyVar.cons
attribute [docRule "Bottom"] GuardedTyVar.bot
attribute [docRule "IfThenElse-Then"] GuardedTyVar.ifThenElseThen
attribute [docRule "IfThenElse-Else"] GuardedTyVar.ifThenElseElse
attribute [docRule "FnPtr-Param"] GuardedTyVar.fnPtrParam
attribute [docRule "FnPtr-Out"] GuardedTyVar.fnPtrOut

/-- `guarded(𝒟, T_d, j) ::= ∃ C ∈ T_d.constructors, φ ∈ C.fields.
    guarded_tyvar(𝒟, false, φ, T_d.typeVars[j].name)` (`doc/Proofs/llbca.typ`, *Definition
    (guarded type parameters)*, RC-15): the `j`-th type parameter of `T_d` occurs below a
    function-pointer type or in a give-back position with different endpoints (RC-17, RC-17b)
    in a field of one of its constructors. The premise
    `j < T_d.typeVars.length` is a Lean-only indexing artefact. At the polarities other than
    `∘`, guardedness tightens two rules: `SubtypeMixed-Adt` also compares the type arguments at
    these positions in `Γ` (RC-15), and `ForgettableMixed-Adt` also asks the forget-marked ones
    to be forgettable in `Γ` by BC's forgettability (RC-16). -/
@[typst "ptyparamguarded" [true, true, true] false]
def Guarded (D : BC.DeclCtx) (T_d : BC.TypeDecl) (j : Nat) : Prop :=
  ∃ C ∈ T_d.constructors, ∃ φ ∈ C.fields, ∃ hj : j < T_d.typeVars.length,
    GuardedTyVar D false φ (T_d.typeVars[j]).name

/-- `protected_{Γ_b,G}(𝒟, Γ, τ) ::= ∀ Γ' K' B' o.
    pos_occurrence_{Γ_b,G}(𝒟, Γ, Γ.constraints, ∅, +, τ, Γ', K', B', o) ∧ Γ' ⊢ o ⇒
    safe_{Γ_b,G}(Γ', K', B', o)` (`doc/Proofs/llbca.typ`, *Protected output lifetimes*): every live
    output occurrence of `τ`, free or bound, is safe. The protection premise of
    `SubtypeMixed-FnPtr-Neg-Kill` and `SharedSubtypeMixed-FnPtr-Neg-Kill`. -/
@[typst "pprotected" [true, true, true, true, true] false]
def Protected (Γ_b : LftCtx) (G : Finset BC.Lifetime) (D : BC.DeclCtx) (Γ : LftCtx)
    (τ : BC.Value) : Prop :=
  ∀ Γ' K' B' o, PosOccurrence Γ_b G D Γ Γ.constraints [] .covariant τ Γ' K' B' o ∧
    BC.LftLive Γ'.toLftCtx o → Safe Γ_b G Γ' K' B' o

end BorrowCheck.LLBCA

end
