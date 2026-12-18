/- BC definitions moved verbatim from LLBCα modules, so that the BC library no
   longer imports LLBCα. -/
module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.Substitution
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

open Classical in
/-- The members of `Α` that are valid (empty or live) in `Γ`. -/
@[typst "plftvalidset" [true, true] false]
noncomputable def LftSet.validIn (Γ : LftCtx) (Α : LftSet) : LftSet :=
  Α.filter (LftValid Γ)

/-- `no_lifetime_for(Γ, τ)`: every lifetime inspected in `τ` is empty or live in
    `Γ` (`doc/Proofs/llbca.typ`, § Reorganizations). The binder of a function
    pointer is opened with fresh lifetimes, made live.

    The reference defines `no_lifetime_for` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). -/
@[rules "BC types without lifetimes for the ended lifetimes", "NoLifetimeFor",
  typst "pnolft" [true, true] false]
inductive Ty.NoLifetimeFor : LftCtx → Ty → Prop where
  | lit : ∀ {Γ : LftCtx} {v : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      NoLifetimeFor Γ v
  | var : ∀ {Γ : LftCtx} {v : Ty} {a : String},
      v = .var a →
      NoLifetimeFor Γ v
  | tuple : ∀ {Γ : LftCtx} {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), NoLifetimeFor Γ τs[i]) →
      NoLifetimeFor Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Ty},
      v = .box τ →
      NoLifetimeFor Γ τ →
      NoLifetimeFor Γ v
  | mutBorrow : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      LftValid Γ α →
      NoLifetimeFor Γ τ_p →
      NoLifetimeFor Γ τ_c →
      NoLifetimeFor Γ v
  | shrBorrow : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      LftValid Γ α →
      NoLifetimeFor Γ τ →
      NoLifetimeFor Γ v
  | resBorrow : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      LftValid Γ α →
      LftValid Γ β →
      NoLifetimeFor Γ τ_p →
      NoLifetimeFor Γ τ_f →
      NoLifetimeFor Γ v
  | mutLoan : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      LftValid Γ α →
      NoLifetimeFor Γ τ →
      NoLifetimeFor Γ v
  | shrLoan : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      LftValid Γ α →
      NoLifetimeFor Γ τ →
      NoLifetimeFor Γ v
  | resLoan : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      LftValid Γ α →
      LftValid Γ β →
      NoLifetimeFor Γ τ_p →
      NoLifetimeFor Γ τ_c →
      NoLifetimeFor Γ τ_f →
      NoLifetimeFor Γ v
  | adt : ∀ {Γ : LftCtx} {v : Ty} {T : String} {αs : List (Option Lifetime)}
      {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (∀ i (hi : i < αs.length), LftValid Γ αs[i]) →
      (∀ j (hj : j < τs.length), NoLifetimeFor Γ τs[j]) →
      NoLifetimeFor Γ v
  | cons : ∀ {Γ : LftCtx} {v : Ty} {T : String} {n : Nat} {τs υs : List Ty},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), NoLifetimeFor Γ υs[k]) →
      NoLifetimeFor Γ v
  | bot : ∀ {Γ : LftCtx} {v τ : Ty},
      v = .bot τ →
      NoLifetimeFor Γ v
  | symbolic : ∀ {Γ : LftCtx} {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      NoLifetimeFor Γ v
  | ifThenElse : ∀ {Γ : LftCtx} {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      NoLifetimeFor Γ τ₀ →
      NoLifetimeFor Γ τ₁ →
      NoLifetimeFor Γ v
  /-- NoLifetimeFor-Variants: the type arguments of a set of variants record
      layout only. -/
  | variants : ∀ {Γ : LftCtx} {v : Ty} {T : String} {τs : List Ty}
      {V : List (Option (List Ty))},
      v = .variants T τs V →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length), NoLifetimeFor Γ υs[k]) →
      NoLifetimeFor Γ v
  | fnPtr : ∀ {Γ : LftCtx} {v : Ty} {n : Nat} {C : List LftVarConstraint}
      {τs : List Ty} {τ : Ty} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.lifetimes) →
      LftVarConstraint.AllValid (Γ.addLives βs) (LftVarConstraint.open (βs.map some) 0 C) →
      (∀ k (hk : k < τs.length),
        NoLifetimeFor (Γ.addLives βs) (τs[k].open (βs.map some))) →
      NoLifetimeFor (Γ.addLives βs) (τ.open (βs.map some)) →
      NoLifetimeFor Γ v

/-- `{β ↦ ∅ | Γ ⊢ dead(β)}(τ)`: replace every lifetime of `τ` that is dead in
    `Γ` with `∅`, leaving the rest of `τ` unchanged. The substitution is not
    applied inside the layout annotations (the type carried by a bottom, the
    type arguments of a constructor application). Used by `EndValue-FnPtr`
    (`doc/Proofs/llbca.typ`) on the type arguments of a function pointer. -/
@[typst "tenddead" [true, true] false]
noncomputable def Ty.endDeadLifetimes (Γ : LftCtx) (τ : Ty) : Ty :=
  τ.mapOptLifetimesNoLayout (fun α => if LftDead Γ α then none else α)

open Classical in
/-- The frozen context `Γ_fr`: retain every derivable ordering between frozen
    lifetimes. See `doc/Proofs/llbca.typ`, § Local consistency of a binding. -/
noncomputable def LftCtx.frozenOnly (Γ : LftCtx) : LftCtx :=
  { live := Γ.frozen
    frozen := Γ.frozen
    constraints :=
      ((Γ.frozen.product Γ.frozen).image (fun (α, β) => (⟨α, β⟩ : LftConstraint))).filter
        (fun c => LftLe Γ (some c.shorter) (some c.longer))
    frozenLive := by grind
    liveValid := by grind only [Finset.mem_filter, LftConstraint.mem_endpointPairs] }

/-- `K_Γ(α?)`: the lifetime is nonempty and frozen.
    See `doc/Proofs/llbca.typ`, § Local consistency of a binding. -/
def LftFrozenOpt (Γ : LftCtx) : Option Lifetime → Prop
  | none => False
  | some α => α ∈ Γ.frozen

/-- `τ` with every lifetime erased (replaced by `∅`): two types are equal
    *up to lifetimes* when their erasures are equal. -/
@[typst "terase" [true] false]
def Ty.eraseLifetimes (τ : Ty) : Ty :=
  τ.mapOptLifetimes (fun _ => none)

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Ty.NoLifetimeFor.lit
attribute [docRule "Var"] Ty.NoLifetimeFor.var
attribute [docRule "Tuple"] Ty.NoLifetimeFor.tuple
attribute [docRule "Box"] Ty.NoLifetimeFor.box
attribute [docRule "MutBorrow"] Ty.NoLifetimeFor.mutBorrow
attribute [docRule "SharedBorrow"] Ty.NoLifetimeFor.shrBorrow
attribute [docRule "ReservedBorrow"] Ty.NoLifetimeFor.resBorrow
attribute [docRule "MutLoan"] Ty.NoLifetimeFor.mutLoan
attribute [docRule "SharedLoan"] Ty.NoLifetimeFor.shrLoan
attribute [docRule "ReservedLoan"] Ty.NoLifetimeFor.resLoan
attribute [docRule "Adt"] Ty.NoLifetimeFor.adt
attribute [docRule "Cons"] Ty.NoLifetimeFor.cons
attribute [docRule "Bottom"] Ty.NoLifetimeFor.bot
attribute [docRule "Symbolic"] Ty.NoLifetimeFor.symbolic
attribute [docRule "IfThenElse"] Ty.NoLifetimeFor.ifThenElse
attribute [docRule "Variants"] Ty.NoLifetimeFor.variants
attribute [docRule "FnPtr"] Ty.NoLifetimeFor.fnPtr

end BorrowCheck.BC

end
