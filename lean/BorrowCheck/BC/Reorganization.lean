module

public import BorrowCheck.BC.Path
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Endable
public import BorrowCheck.BC.Substitution
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

def LftConstraint.mentions (c : LftConstraint)
    (Alpha : Finset Lifetime) : Prop :=
  c.shorter ∈ Alpha ∨ c.longer ∈ Alpha

@[grind =]
def LftConstraint.substLifetimes
    (σ : Lifetime → Lifetime) (c : LftConstraint) : LftConstraint :=
  ⟨σ c.shorter, σ c.longer⟩

@[typst "lsubst" [true, true] false]
def LftCtx.substLifetimes
    (σ : Lifetime → Lifetime) (Γ : LftCtx) : LftCtx :=
  { live := Γ.live.image σ
    frozen := Γ.frozen.image σ
    constraints := Γ.constraints.image (LftConstraint.substLifetimes σ)
    frozenLive := by grind
    liveValid := by grind }

/-- `σ(τ)`: map `σ` over every free lifetime stored in `τ`, including the free
    endpoints of the constraints of its function pointers. Bound lifetimes are
    left unchanged. -/
@[typst "lsubst" [true, true] false]
def Value.substLifetimes (σ : Lifetime → Lifetime) : Value → Value
  | .lit l => .lit l
  | .var name => .var name
  | .tuple τs => .tuple (τs.map (Value.substLifetimes σ))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (α.map (LftVar.rename σ))
        (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
  | .shrBorrow α τ =>
      .shrBorrow (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .mutLoan α τ =>
      .mutLoan (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .shrLoan α τ =>
      .shrLoan (α.map (LftVar.rename σ)) (τ.substLifetimes σ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (α.map (LftVar.rename σ)) (τ_p.substLifetimes σ)
        (β.map (LftVar.rename σ)) (τ_f.substLifetimes σ)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (α.map (LftVar.rename σ)) (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        (β.map (LftVar.rename σ)) (τ_f.substLifetimes σ)
  | .box τ => .box (τ.substLifetimes σ)
  | .adt T αs τs =>
      .adt T (αs.map (fun α => α.map (LftVar.rename σ))) (τs.map (Value.substLifetimes σ))
  | .cons T n τs υs =>
      .cons T n (τs.map (Value.substLifetimes σ))
        (υs.map (Value.substLifetimes σ))
  | .bot τ => .bot (τ.substLifetimes σ)
  | .fnPtr n C τs τ =>
      .fnPtr n (C.map (fun c =>
          ⟨c.shorter.map (LftVar.rename σ), c.longer.map (LftVar.rename σ)⟩))
        (τs.map (Value.substLifetimes σ)) (τ.substLifetimes σ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ =>
      .ifThenElse s (τ₀.substLifetimes σ) (τ₁.substLifetimes σ)

@[typst "lsubst" [true, true] false]
def Env.substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { bindings := Ω.bindings.map
      (fun (x, τ) => (x, τ.substLifetimes σ)) }

/-- Lifetime ending selects exactly the killed target context. -/
@[typst "lend" [true, true] false]
noncomputable def LftCtx.endLifetimes (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  Γ.killSet Alpha

/-- `no_lifetime_for(Γ, τ)`: every lifetime inspected in `τ` is empty or live in
    `Γ`. Like `Value.AllValidLifetimes`, the binders of function pointers are not
    opened: `A` collects the arities of the enclosing binders, and a bound
    lifetime is valid if and only if it refers to one of them
    (`doc/Proofs/llbca.typ`). -/
@[typst "pnolft" [true, true] false]
def Value.noLifetimeFor (Γ : LftCtx) : Value → (A : List Nat := []) → Prop
  | .lit _, _ => True
  | .var _, _ => True
  | .tuple τs, A => ∀ τ ∈ τs, τ.noLifetimeFor Γ A
  | .mutBorrow α τ_p τ_c, A =>
      LftValidOrBound Γ α A ∧
        τ_p.noLifetimeFor Γ A ∧ τ_c.noLifetimeFor Γ A
  | .shrBorrow α τ, A => LftValidOrBound Γ α A ∧ τ.noLifetimeFor Γ A
  | .mutLoan α τ, A => LftValidOrBound Γ α A ∧ τ.noLifetimeFor Γ A
  | .shrLoan α τ, A => LftValidOrBound Γ α A ∧ τ.noLifetimeFor Γ A
  | .resBorrow α τ_p β τ_f, A =>
      LftValidOrBound Γ α A ∧ LftValidOrBound Γ β A ∧
        τ_p.noLifetimeFor Γ A ∧ τ_f.noLifetimeFor Γ A
  | .resLoan α τ_p τ_c β τ_f, A =>
      LftValidOrBound Γ α A ∧ LftValidOrBound Γ β A ∧
        τ_p.noLifetimeFor Γ A ∧ τ_c.noLifetimeFor Γ A ∧ τ_f.noLifetimeFor Γ A
  | .box τ, A => τ.noLifetimeFor Γ A
  /- BC ADT lifetime arguments are inspected; unlike LLBCα runtime cleanup,
     there is no subsequent layer of embedded BC metadata to handle them. -/
  | .adt _ αs τs, A =>
      (∀ α ∈ αs, LftValidOrBound Γ α A) ∧ ∀ τ ∈ τs, τ.noLifetimeFor Γ A
  | .cons _ _ _ υs, A => ∀ υ ∈ υs, υ.noLifetimeFor Γ A
  | .bot _, _ => True
  | .fnPtr n C τs τ, A =>
      (∀ α ∈ LftVarConstraint.lifetimes C, LftLive Γ α) ∧
        (∀ c ∈ C, LftVar.LC (n :: A) c.shorter ∧ LftVar.LC (n :: A) c.longer) ∧
        (∀ τ' ∈ τs, τ'.noLifetimeFor Γ (n :: A)) ∧ τ.noLifetimeFor Γ (n :: A)
  | .symbolic _ _, _ => True
  | .ifThenElse _ τ₀ τ₁, A => τ₀.noLifetimeFor Γ A ∧ τ₁.noLifetimeFor Γ A

/-- Normalize ADT lifetime arguments that are dead in the target context. -/
@[typst "endlftargs" [true, true] false]
noncomputable def endLftArgs (Γ : LftCtx) (αs : List (Option LftVar)) :
    List (Option LftVar) :=
  αs.map (fun α => if LftDead Γ α then none else α)

/-- `endLftArgs` on lists of optional free lifetimes (the lifetime arguments of
    LLBCα ADT values, which are never bound). -/
@[typst "endlftargs" [true, true] false]
noncomputable def endLftArgsFree (Γ : LftCtx) (αs : List (Option Lifetime)) :
    List (Option Lifetime) :=
  αs.map (fun α => if LftDead Γ (LftVar.ofOpt α) then none else α)

/-- `{β ↦ ∅ | Γ ⊢ dead(β)}(τ)`: replace every lifetime of `τ` that is dead in
    `Γ` with `∅`, leaving the rest of `τ` unchanged. The substitution is not
    applied inside the layout annotations (the type carried by a bottom, the
    type arguments of a constructor application). Used by `EndValue-FnPtr`
    (`doc/Proofs/llbca.typ`) on the type arguments of a function pointer. -/
@[typst "tenddead" [true, true] false]
noncomputable def Value.endDeadLifetimes (Γ : LftCtx) (τ : Value) : Value :=
  τ.mapOptLifetimesNoLayout (fun α => if LftDead Γ α then none else α)

@[rules "BC lifetime-ending rules", "End", typst "jend" [true, true, true, true]]
inductive Value.EndLifetimes (D : DeclCtx) (Γ : LftCtx) :
    Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      EndLifetimes D Γ τ τ'
  | var : ∀ {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      EndLifetimes D Γ τ τ'
  | tuple : ∀ {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ τ τ'
  | adt : ∀ {τ τ' : Value} {T : String}
      {αs : List (Option LftVar)} {τs τs' : List Value},
      τ = .adt T αs τs →
      τ' = .adt T (endLftArgs Γ αs) τs' →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), EndLifetimes D Γ τs[j] τs'[j]) →
      EndLifetimes D Γ τ τ'
  | cons : ∀ {τ τ' : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      τ = .cons T n τs υs →
      τ' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Γ υs[k] υs'[k]) →
      EndLifetimes D Γ τ τ'
  | mutBorrowDead : ∀ {τ τ' : Value} {α : Option LftVar}
      {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow none τ'_p τ'_c →
      LftDead Γ α →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ τ τ'
  | mutBorrowLive : ∀ {τ τ' : Value} {α : Option LftVar}
      {τ_p τ_c τ'_p τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      ¬ LftDead Γ α →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ τ τ'
  | shrBorrowDead : ∀ {τ τ' : Value} {α : Option LftVar}
      {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow none τ'₀ →
      LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | shrBorrowLive : ∀ {τ τ' : Value} {α : Option LftVar}
      {τ₀ τ'₀ : Value},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      ¬ LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | mutLoanDead : ∀ {τ τ' : Value} {α : Option LftVar}
      {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan none τ'₀ →
      LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | mutLoanLive : ∀ {τ τ' : Value} {α : Option LftVar}
      {τ₀ τ'₀ : Value},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      ¬ LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | shrLoanDead : ∀ {τ τ' : Value} {α : Option LftVar}
      {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan none τ'₀ →
      LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | shrLoanLive : ∀ {τ τ' : Value} {α : Option LftVar}
      {τ₀ τ'₀ : Value},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      ¬ LftDead Γ α →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | resBorrow : ∀ {τ τ' τ_p τ'_p τ_f τ'_f : Value}
      {α α' β β' : Option LftVar},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .resBorrow α' τ'_p β' τ'_f →
      α' = (if LftDead Γ α then none else α) →
      β' = (if LftDead Γ β then none else β) →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_f τ'_f →
      EndLifetimes D Γ τ τ'
  | resLoan : ∀ {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α α' β β' : Option LftVar},
      τ = .resLoan α τ_p τ_c β τ_f →
      τ' = .resLoan α' τ'_p τ'_c β' τ'_f →
      α' = (if LftDead Γ α then none else α) →
      β' = (if LftDead Γ β then none else β) →
      EndLifetimes D Γ τ_p τ'_p →
      EndLifetimes D Γ τ_c τ'_c →
      EndLifetimes D Γ τ_f τ'_f →
      EndLifetimes D Γ τ τ'
  | box : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  /-- End-Bottom: a bottom's annotation is only a memory-layout witness, so
      ending may replace it by any compatible type — in particular by the one
      obtained by normalizing its dead lifetimes. -/
  | bot : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .bot τ₀ →
      τ' = .bot τ'₀ →
      Compat D τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  /-- End-FnPtr: bound lifetimes are neither dead nor live, so the "live" rules
      leave them unchanged; the constraints are ended with `endConstraints`. -/
  | fnPtr : ∀ {τ τ' τ₀ τ'₀ : Value} {n : Nat} {C : List LftVarConstraint}
      {τs τs' : List Value},
      τ = .fnPtr n C τs τ₀ →
      τ' = .fnPtr n (endConstraints Γ C) τs' τ'₀ →
      (hlen : τs.length = τs'.length) →
      (∀ k (hk : k < τs.length), EndLifetimes D Γ τs[k] τs'[k]) →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ τ'
  | symbolic : ∀ {τ τ' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      τ = .symbolic s τ_lit →
      τ' = .symbolic s τ_lit →
      EndLifetimes D Γ τ τ'
  | ifThenElse : ∀ {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      τ = .ifThenElse s τ₀ τ₁ →
      τ' = .ifThenElse s τ'₀ τ'₁ →
      EndLifetimes D Γ τ₀ τ'₀ →
      EndLifetimes D Γ τ₁ τ'₁ →
      EndLifetimes D Γ τ τ'

/-- `has_dead_borrow(Γ, τ)`: `τ` may use a lifetime dead in `Γ`, through a borrow or
    as an ADT lifetime argument (ADTs are opaque, so their lifetime arguments
    are conservatively treated as if they were used by a borrow). Loan
    lifetimes are ignored, and so are the activation lifetime `α?` of a
    reserved borrow (ending it activates the borrow) and the lifetimes of a
    reserved loan.

    The bound `i < α?⃗.length` in the ADT case is load-bearing, as for
    `AdtLftPending`: an out-of-range lookup defaults to `∅`. -/
@[typst "phasdeadborrow" [true, true] false,
  equations "Types that may use a dead lifetime"]
def Value.HasDeadBorrow (Γ : LftCtx) : Value → Prop
  | .lit _ => False
  | .var _ => False
  | .tuple τs => ∃ i, ∃ _ : i < τs.length, τs[i].HasDeadBorrow Γ
  | .adt _ αs τs =>
      (∃ i, ∃ _ : i < αs.length, LftDead Γ αs[i]) ∨
        ∃ j, ∃ _ : j < τs.length, τs[j].HasDeadBorrow Γ
  | .cons _ _ _ υs => ∃ k, ∃ _ : k < υs.length, υs[k].HasDeadBorrow Γ
  | .box τ => τ.HasDeadBorrow Γ
  | .mutBorrow α τ_p τ_c => LftDead Γ α ∨ τ_p.HasDeadBorrow Γ ∨ τ_c.HasDeadBorrow Γ
  | .shrBorrow α τ => LftDead Γ α ∨ τ.HasDeadBorrow Γ
  | .mutLoan _ τ => τ.HasDeadBorrow Γ
  | .shrLoan _ τ => τ.HasDeadBorrow Γ
  | .bot _ => False
  | .fnPtr _ C τs τ =>
      (∃ k, ∃ _ : k < τs.length, τs[k].HasDeadBorrow Γ) ∨ τ.HasDeadBorrow Γ ∨
        ∃ c ∈ C, LftDead Γ c.longer
  | .resBorrow _ τ_p β τ_f => LftDead Γ β ∨ τ_p.HasDeadBorrow Γ ∨ τ_f.HasDeadBorrow Γ
  | .resLoan α τ_p τ_c _ τ_f =>
      if LftDead Γ α then τ_f.HasDeadBorrow Γ
      else τ_p.HasDeadBorrow Γ ∨ τ_c.HasDeadBorrow Γ ∨ τ_f.HasDeadBorrow Γ
  | .symbolic _ _ => False
  | .ifThenElse _ τ₀ τ₁ => τ₀.HasDeadBorrow Γ ∨ τ₁.HasDeadBorrow Γ
termination_by τ => sizeOf τ
decreasing_by
  all_goals
    first
      | (have hmem := List.sizeOf_lt_of_mem (List.getElem_mem (by assumption))
         simp only [Value.tuple.sizeOf_spec, Value.cons.sizeOf_spec, Value.adt.sizeOf_spec,
           Value.fnPtr.sizeOf_spec]
         omega)
      | (simp only [Value.mutBorrow.sizeOf_spec, Value.shrBorrow.sizeOf_spec, Value.mutLoan.sizeOf_spec,
           Value.shrLoan.sizeOf_spec, Value.box.sizeOf_spec,
           Value.resLoan.sizeOf_spec, Value.resBorrow.sizeOf_spec,
           Value.ifThenElse.sizeOf_spec, Value.fnPtr.sizeOf_spec]
         omega)

noncomputable instance (Γ : LftCtx) (τ : Value) : Decidable (τ.HasDeadBorrow Γ) :=
  Classical.propDecidable _

/-- Strong lifetime ending removes dead loans and replaces with compatible
    bottom values the outermost borrows and ADTs that may use a lifetime dead
    in `Γ` (`has_dead_borrow`). -/
@[rules "BC strong lifetime-ending rules", "StrongEnd", typst "jstrongend" [true, true, true, true]]
inductive Value.StrongEndLifetimes (D : DeclCtx) (Γ : LftCtx) :
    Value → Value → Prop where
  | lit : ∀ {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      StrongEndLifetimes D Γ τ τ'
  | var : ∀ {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      StrongEndLifetimes D Γ τ τ'
  | tuple : ∀ {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        StrongEndLifetimes D Γ
          τs[i]
          τs'[i]) →
      StrongEndLifetimes D Γ τ τ'
  | box : ∀ {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  /-- StrongEnd-Adt-Dead: as for borrows, an ADT that may use a dead lifetime
      is replaced by a compatible bottom. -/
  | adtDead : ∀ {τ τ' τ_b : Value} {T : String}
      {αs : List (Option LftVar)} {τs : List Value},
      τ = .adt T αs τs →
      τ' = .bot τ_b →
      (Value.adt T αs τs).HasDeadBorrow Γ →
      Compat D τ_b (.adt T αs τs) →
      StrongEndLifetimes D Γ τ τ'
  | adt : ∀ {τ τ' : Value} {T : String}
      {αs : List (Option LftVar)} {τs τs' : List Value},
      τ = .adt T αs τs →
      τ' = .adt T αs τs' →
      ¬ (Value.adt T αs τs).HasDeadBorrow Γ →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), StrongEndLifetimes D Γ τs[j] τs'[j]) →
      StrongEndLifetimes D Γ τ τ'
  | cons : ∀ {τ τ' : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      τ = .cons T n τs υs →
      τ' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), StrongEndLifetimes D Γ υs[k] υs'[k]) →
      StrongEndLifetimes D Γ τ τ'
  | mutBorrowDead : ∀ {τ τ' τ_p τ_c τ_b : Value}
      {α : Option LftVar},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .bot τ_b →
      (Value.mutBorrow α τ_p τ_c).HasDeadBorrow Γ →
      Compat D τ_b (.mutBorrow α τ_p τ_c) →
      StrongEndLifetimes D Γ τ τ'
  | mutBorrowLive : ∀ {τ τ' τ_p τ_c τ'_p τ'_c : Value}
      {α : Option LftVar},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      ¬ (Value.mutBorrow α τ_p τ_c).HasDeadBorrow Γ →
      StrongEndLifetimes D Γ τ_p τ'_p →
      StrongEndLifetimes D Γ τ_c τ'_c →
      StrongEndLifetimes D Γ τ τ'
  | shrBorrowDead : ∀ {τ τ' τ₀ τ_b : Value}
      {α : Option LftVar},
      τ = .shrBorrow α τ₀ →
      τ' = .bot τ_b →
      (Value.shrBorrow α τ₀).HasDeadBorrow Γ →
      Compat D τ_b (.shrBorrow α τ₀) →
      StrongEndLifetimes D Γ τ τ'
  | shrBorrowLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option LftVar},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      ¬ (Value.shrBorrow α τ₀).HasDeadBorrow Γ →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | mutLoanDead : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option LftVar},
      τ = .mutLoan α τ₀ →
      τ' = τ'₀ →
      LftDead Γ α →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | mutLoanLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option LftVar},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      ¬ LftDead Γ α →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | shrLoanDead : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option LftVar},
      τ = .shrLoan α τ₀ →
      τ' = τ'₀ →
      LftDead Γ α →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | shrLoanLive : ∀ {τ τ' τ₀ τ'₀ : Value}
      {α : Option LftVar},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      ¬ LftDead Γ α →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | resBorrowActivate : ∀ {τ τ' τ_p τ_f : Value} {α β : Option LftVar},
      τ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Γ (.mutBorrow β τ_f τ_p) τ' →
      StrongEndLifetimes D Γ τ τ'
  /-- StrongEnd-ReservedBorrow-Dead: a reserved borrow whose activation
      lifetime is live but that may use a dead lifetime is replaced by a
      compatible bottom. -/
  | resBorrowDead : ∀ {τ τ' τ_p τ_f τ_b : Value} {α β : Option LftVar},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .bot τ_b →
      ¬ LftDead Γ α →
      (Value.resBorrow α τ_p β τ_f).HasDeadBorrow Γ →
      Compat D τ_b (.resBorrow α τ_p β τ_f) →
      StrongEndLifetimes D Γ τ τ'
  | resBorrowLive : ∀ {τ τ' τ_p τ'_p τ_f τ'_f : Value}
      {α β : Option LftVar},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .resBorrow α τ'_p β τ'_f →
      ¬ LftDead Γ α →
      ¬ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow Γ →
      StrongEndLifetimes D Γ τ_p τ'_p →
      StrongEndLifetimes D Γ τ_f τ'_f →
      StrongEndLifetimes D Γ τ τ'
  | resLoanActivate : ∀ {τ τ' τ_p τ_c τ_f : Value} {α β : Option LftVar},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Γ (.mutLoan β τ_f) τ' →
      StrongEndLifetimes D Γ τ τ'
  | resLoanLive : ∀ {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α β : Option LftVar},
      τ = .resLoan α τ_p τ_c β τ_f →
      τ' = .resLoan α τ'_p τ'_c β τ'_f →
      ¬ LftDead Γ α →
      StrongEndLifetimes D Γ τ_p τ'_p →
      StrongEndLifetimes D Γ τ_c τ'_c →
      StrongEndLifetimes D Γ τ_f τ'_f →
      StrongEndLifetimes D Γ τ τ'
  /-- StrongEnd-Bottom: as for `End-Bottom`, the annotation may be replaced by
      any compatible type. -/
  | bot : ∀ {τ τ' τ_b τ'_b : Value},
      τ = .bot τ_b →
      τ' = .bot τ'_b →
      Compat D τ_b τ'_b →
      StrongEndLifetimes D Γ τ τ'
  /-- StrongEnd-FnPtr-Dead: a function pointer that may use a dead lifetime is
      replaced by a compatible bottom. -/
  | fnPtrDead : ∀ {τ τ' τ₀ τ_b : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value},
      τ = .fnPtr n C τs τ₀ →
      τ' = .bot τ_b →
      (Value.fnPtr n C τs τ₀).HasDeadBorrow Γ →
      Compat D τ_b (.fnPtr n C τs τ₀) →
      StrongEndLifetimes D Γ τ τ'
  /-- StrongEnd-FnPtr-Live -/
  | fnPtrLive : ∀ {τ τ' τ₀ τ'₀ : Value} {n : Nat} {C : List LftVarConstraint}
      {τs τs' : List Value},
      τ = .fnPtr n C τs τ₀ →
      τ' = .fnPtr n (endConstraints Γ C) τs' τ'₀ →
      ¬ (Value.fnPtr n C τs τ₀).HasDeadBorrow Γ →
      (hlen : τs.length = τs'.length) →
      (∀ k (hk : k < τs.length), StrongEndLifetimes D Γ τs[k] τs'[k]) →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ τ'
  | symbolic : ∀ {τ τ' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      τ = .symbolic s τ_lit →
      τ' = .symbolic s τ_lit →
      StrongEndLifetimes D Γ τ τ'
  | ifThenElse : ∀ {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      τ = .ifThenElse s τ₀ τ₁ →
      τ' = .ifThenElse s τ'₀ τ'₁ →
      StrongEndLifetimes D Γ τ₀ τ'₀ →
      StrongEndLifetimes D Γ τ₁ τ'₁ →
      StrongEndLifetimes D Γ τ τ'

@[typst "jend" [true, true, true, true]]
def Env.EndLifetimes (D : DeclCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

@[typst "jstrongend" [true, true, true, true]]
def Env.StrongEndLifetimes (D : DeclCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' =>
      p.1 = p'.1 ∧ Value.StrongEndLifetimes D Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

/-- Recursive strong endability of a BC value in the supplied target context.
    The outermost borrow or ADT that may use a dead lifetime is replaced by a
    bottom when strongly ending, so it must be forgettable in `Γ` — that is
    exactly what makes the regularly ended value a subtype of that bottom.
    Because the replaced value is the outermost one that may use a dead
    lifetime, replacements only happen at positive positions, so no polarity
    is tracked; the only exception would be the promised type `τ_p` of a
    reserved loan, for which `¬ has_dead_borrow(Γ, τ_p)` is required.
    A function pointer is handled like an ADT, except that a replaced one
    imposes no condition (`true`). -/
@[typst "pstrongendable" [true, true, true, true] false,
  equations "Strong endability of a BC type"]
def Value.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs =>
      ∀ τ ∈ τs, τ.StrongEndable D Δ Γ
  | .adt T αs τs =>
      if (Value.adt T αs τs).HasDeadBorrow Γ then
        Forgettable D Δ Γ ∅ false (.adt T αs τs)
      else
        ∀ j (hj : j < τs.length), τs[j].StrongEndable D Δ Γ
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.StrongEndable D Δ Γ
  | .box τ => τ.StrongEndable D Δ Γ
  | .mutBorrow α τ_p τ_c =>
      if (Value.mutBorrow α τ_p τ_c).HasDeadBorrow Γ then
        Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c)
      else
        τ_p.StrongEndable D Δ Γ ∧ τ_c.StrongEndable D Δ Γ
  | .shrBorrow α τ =>
      if (Value.shrBorrow α τ).HasDeadBorrow Γ then
        Forgettable D Δ Γ ∅ false (.shrBorrow α τ)
      else
        τ.StrongEndable D Δ Γ
  | .mutLoan _ τ => τ.StrongEndable D Δ Γ
  | .shrLoan _ τ => τ.StrongEndable D Δ Γ
  | .bot _ => True
  | .fnPtr n C τs τ =>
      if (Value.fnPtr n C τs τ).HasDeadBorrow Γ then
        True
      else
        (∀ τ_k ∈ τs, τ_k.StrongEndable D Δ Γ) ∧ τ.StrongEndable D Δ Γ
  | .resBorrow α τ_p β τ_f =>
      LftLe Γ α β ∧
        if LftDead Γ α then
          (Value.mutBorrow β τ_f τ_p).StrongEndable D Δ Γ
        else if (Value.resBorrow α τ_p β τ_f).HasDeadBorrow Γ then
          Forgettable D Δ Γ ∅ false (.resBorrow α τ_p β τ_f)
        else
          τ_p.StrongEndable D Δ Γ ∧ τ_f.StrongEndable D Δ Γ
  | .resLoan α τ_p τ_c β τ_f =>
      LftLe Γ α β ∧
        if LftDead Γ α then
          Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) ∧
            (Value.mutLoan β τ_f).StrongEndable D Δ Γ
        else
          ¬ τ_p.HasDeadBorrow Γ ∧ τ_p.StrongEndable D Δ Γ ∧
            τ_c.StrongEndable D Δ Γ ∧ τ_f.StrongEndable D Δ Γ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      τ₀.StrongEndable D Δ Γ ∧ τ₁.StrongEndable D Δ Γ
termination_by τ => sizeOf τ
decreasing_by
  all_goals
    first
      | (have hmem := List.sizeOf_lt_of_mem (by assumption)
         simp only [Value.tuple.sizeOf_spec, Value.cons.sizeOf_spec, Value.fnPtr.sizeOf_spec]
         omega)
      | (have hmem := List.sizeOf_lt_of_mem (List.getElem_mem (by assumption))
         simp only [Value.adt.sizeOf_spec]
         omega)
      | (simp only [Value.mutBorrow.sizeOf_spec, Value.shrBorrow.sizeOf_spec, Value.mutLoan.sizeOf_spec,
           Value.shrLoan.sizeOf_spec, Value.box.sizeOf_spec,
           Value.resLoan.sizeOf_spec, Value.resBorrow.sizeOf_spec,
           Value.ifThenElse.sizeOf_spec, Value.fnPtr.sizeOf_spec]
         omega)
      | (have hα : ∀ a : Option LftVar, 0 < sizeOf a := by
           intro a
           cases a with
           | none => simp
           | some _ => simp only [Option.some.sizeOf_spec]; omega
         simp only [Value.mutBorrow.sizeOf_spec, Value.mutLoan.sizeOf_spec,
           Value.resLoan.sizeOf_spec, Value.resBorrow.sizeOf_spec]
         have := hα α
         omega)

/-- Pointwise strong endability of a BC environment. -/
@[typst "pstrongendableenv" [true, true, true, true] false]
def Env.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.StrongEndable D Δ Γ)

/-- Killing the seeds does not kill any frozen lifetime. The seeds need not
    themselves be live or downward closed. -/
@[typst "pendablelifetimectx" [true, true] false]
def EndableLifetimeCtx (Γ : LftCtx) (Alpha : Finset Lifetime) : Prop :=
  ¬ ∃ α, α ∈ Γ.frozen ∧ LftDead (Γ.killSet Alpha) (some α)


/-- Pointwise recursive endability of a BC environment. -/
@[typst "pendable" [true, true, true, true] false]
def Endable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.Endable D Δ Γ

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

/-- `Γ ⊢ valid(Ω)` — every binding type has only valid lifetime occurrences. -/
@[typst "jallvalid" [true, true]]
def Env.AllValidLifetimes (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllValidLifetimes Γ p.2

/-- `α` is fresh for `Γ`: neither live nor frozen, and absent from every
    constraint (the side condition on the fresh `γ` in `doc/Proofs/llbca.typ`,
    § Function pointers). -/
@[typst "pfresh"]
def LftCtx.fresh (Γ : LftCtx) (α : Lifetime) : Prop :=
  α ∉ Γ.live ∧ α ∉ Γ.frozen ∧
  ∀ c ∈ Γ.constraints,
    c.shorter ≠ α ∧ c.longer ≠ α

/-- `Γ` extended with a fresh live lifetime `γ` placed below every live
    lifetime of `Γ` (`doc/Proofs/llbca.typ`, § Function pointers and
    `Eval-CallPtr-Body-Return`). -/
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

@[typst "laddlive" [true, true] false]
def LftCtx.addLive (Γ : LftCtx) (α : Lifetime) : LftCtx :=
  { Γ with
    live := insert α Γ.live
    frozenLive := by grind
    liveValid := by grind }

@[typst "laddconstraint" [true, true, false, false] false]
def LftCtx.addConstraint (Γ : LftCtx) (c : LftConstraint)
    (hshorter : c.shorter ∈ Γ.live := by grind)
    (hlonger : c.longer ∈ Γ.live := by grind) : LftCtx :=
  { Γ with
    constraints := insert c Γ.constraints
    liveValid := by grind }

@[typst "lremoveconstraint" [true, true] false]
def LftCtx.removeConstraint (Γ : LftCtx) (c : LftConstraint) : LftCtx :=
  { Γ with
    constraints := Γ.constraints \ {c}
    liveValid := by grind }

/-- The reorganization judgement without reflexivity and transivity - see `Reorg` below for the full judgement -/
@[rules "BC reorganization rules (without reflexivity and transitivity)", "Reorg",
  typst "jreorg" [true, true, true, true, true, true]]
inductive DirectReorg (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  | endLifetimes : ∀ {Alpha : Finset Lifetime},
      EndableLifetimeCtx Γ Alpha →
      Endable D Δ (Γ.killSet Alpha) Ω →
      Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω' →
      Γ' = Γ.killSet Alpha →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | equiv :
      LftCtx.Le Γ Γ' →
      LftCtx.Le Γ' Γ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshLifetime : ∀ {α : Lifetime},
      (hfresh : Γ.fresh α) →
      Γ' = Γ.addLive α →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addConstraint : ∀ {α β : Lifetime},
      (hα : LftLive Γ α) →
      (hβ : LftLive Γ β) →
      Γ' = Γ.addConstraint ⟨α, β⟩ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | collapseLifetimes : ∀ {σ : Lifetime → Lifetime} {α β : Lifetime},
      (hmap : σ α = β) →
      (heq : LftEq Γ (some α) (some β)) →
      α ∉ Γ.frozen →
      (hfixed : ∀ α' ≠ α, σ α' = α') →
      Γ' = LftCtx.substLifetimes σ Γ →
      Ω' = Env.substLifetimes σ Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      (hinj : Function.Injective σ) →
      (hfixed : ∀ α ∈ Γ.frozen, σ α = α) →
      LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | subtype :
      Γ' = Γ →
      EnvSubtype D Δ Γ Ω Ω' →
      Env.AllValidLifetimes Γ Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshSymbolic : ∀ {s : SymbolId} {p : Place} {π : Path} {τ_lit : Literal.Ty},
      s ∉ Ω.symbols →
      EnvAccess Γ Ω p .mut (.lit τ_lit) π →
      EnvWrite Ω π (.symbolic s τ_lit) Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addIfThenElseTrue : ∀ {s : SymbolId} {p p' : Place} {π π' : Path} {τ τ' : Value},
      EnvAccess Γ Ω p .immut (.symbolic s (.val (.bool true))) π →
      EnvAccess Γ Ω p' .mut τ π' →
      Compat D τ τ' →
      τ'.AllValidLifetimes Γ →
      τ'.WellFormed D Δ →
      EnvWrite Ω π' (.ifThenElse s τ τ') Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addIfThenElseFalse : ∀ {s : SymbolId} {p p' : Place} {π π' : Path} {τ τ' : Value},
      EnvAccess Γ Ω p .immut (.symbolic s (.val (.bool false))) π →
      EnvAccess Γ Ω p' .mut τ π' →
      Compat D τ τ' →
      τ'.AllValidLifetimes Γ →
      τ'.WellFormed D Δ →
      EnvWrite Ω π' (.ifThenElse s τ' τ) Ω' →
      Γ' = Γ →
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
attribute [docRule "ReservedBorrow"] Value.EndLifetimes.resBorrow
attribute [docRule "ReservedLoan"] Value.EndLifetimes.resLoan
attribute [docRule "Bottom"] Value.EndLifetimes.bot
attribute [docRule "FnPtr"] Value.EndLifetimes.fnPtr
attribute [docRule "Adt"] Value.EndLifetimes.adt
attribute [docRule "Cons"] Value.EndLifetimes.cons
attribute [docRule "Symbolic"] Value.EndLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.EndLifetimes.ifThenElse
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
attribute [docRule "ReservedBorrow-Activate"] Value.StrongEndLifetimes.resBorrowActivate
attribute [docRule "ReservedBorrow-Dead"] Value.StrongEndLifetimes.resBorrowDead
attribute [docRule "ReservedBorrow-Live"] Value.StrongEndLifetimes.resBorrowLive
attribute [docRule "ReservedLoan-Activate"] Value.StrongEndLifetimes.resLoanActivate
attribute [docRule "ReservedLoan-Live"] Value.StrongEndLifetimes.resLoanLive
attribute [docRule "Bottom"] Value.StrongEndLifetimes.bot
attribute [docRule "FnPtr-Dead"] Value.StrongEndLifetimes.fnPtrDead
attribute [docRule "FnPtr-Live"] Value.StrongEndLifetimes.fnPtrLive
attribute [docRule "Adt-Dead"] Value.StrongEndLifetimes.adtDead
attribute [docRule "Adt"] Value.StrongEndLifetimes.adt
attribute [docRule "Cons"] Value.StrongEndLifetimes.cons
attribute [docRule "Symbolic"] Value.StrongEndLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.StrongEndLifetimes.ifThenElse
attribute [docRule "EndLifetimes"] DirectReorg.endLifetimes
attribute [docKeepEqualities] DirectReorg.endLifetimes
attribute [docRule "Equiv"] DirectReorg.equiv
attribute [docRule "FreshLifetime"] DirectReorg.freshLifetime
attribute [docRule "AddConstraint"] DirectReorg.addConstraint
attribute [docRule "CollapseLifetimes"] DirectReorg.collapseLifetimes
attribute [docRule "SubstLifetimes"] DirectReorg.substLifetimes
attribute [docRule "Subtype"] DirectReorg.subtype
attribute [docRule "FreshSymbolic"] DirectReorg.freshSymbolic
attribute [docRule "AddIfThenElse-True"] DirectReorg.addIfThenElseTrue
attribute [docRule "AddIfThenElse-False"] DirectReorg.addIfThenElseFalse

end BorrowCheck.BC

end
