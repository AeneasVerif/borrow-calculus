module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.LLBCA.Anchors
public import BorrowCheck.BC.Substitution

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

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

@[typst "pnolft" [true, true] false]
def Value.noLifetimeFor (Γ : LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.noLifetimeFor Γ
  | .tuple vs => ∀ v ∈ vs, v.noLifetimeFor Γ
  | .mutLoan _ _ α_s α _ _ => LftLive Γ α_s ∧ LftLive Γ α
  | .mutBorrow _ α₀ α _ _ v =>
      LftLive Γ α₀ ∧ BC.LftValid Γ α ∧ v.noLifetimeFor Γ
  | .deadMutBorrow α _ _ _ _ none => BC.LftValid Γ α
  | .deadMutBorrow α _ _ _ _ (some v) => BC.LftValid Γ α ∧ v.noLifetimeFor Γ
  | .cyclicMutLoan _ _ _ α _ _ => BC.LftValid Γ α
  | .cyclicMutBorrow _ _ β _ _ _ _ v =>
      BC.LftValid Γ β ∧ v.noLifetimeFor Γ
  | .pinnedMutBorrow _ α₀ β _ _ _ v =>
      LftLive Γ α₀ ∧ BC.LftValid Γ β ∧ v.noLifetimeFor Γ
  | .virtualMutLoan α_s α v _ _ =>
      LftLive Γ α_s ∧ LftLive Γ α ∧ v.noLifetimeFor Γ
  | .fakeMutLoan α v =>
      BC.LftValid Γ α ∧ v.noLifetimeFor Γ
  | .shrLoan _ _ α v => BC.LftValid Γ α ∧ v.noLifetimeFor Γ
  | .shrBorrow _ α₀ _ α _ =>
      LftLive Γ α₀ ∧ BC.LftValid Γ α
  | .deadShrBorrow α _ _ none => BC.LftValid Γ α
  | .deadShrBorrow α _ _ (some v) => BC.LftValid Γ α ∧ v.noLifetimeFor Γ
  | .resBorrow _ _ α₀ α _ _ β₀ β _ _ =>
      LftLive Γ α₀ ∧ LftLive Γ α ∧ LftLive Γ β₀ ∧ BC.LftValid Γ β
  | .activatedResBorrow α _ β _ v_b =>
      BC.LftValid Γ α ∧ BC.LftValid Γ β ∧ v_b.noLifetimeFor Γ
  | .cyclicResBorrow _ _ β₀ β _ _ _ _ =>
      LftLive Γ β₀ ∧ BC.LftValid Γ β
  | .resLoan _ _ α₀ α _ v_c _ β₀ β _ _ =>
      LftLive Γ α₀ ∧ BC.LftValid Γ α ∧
        LftLive Γ β₀ ∧ BC.LftValid Γ β ∧ v_c.noLifetimeFor Γ
  | .activatedResLoan α _ _ β _ v_l =>
      BC.LftValid Γ α ∧ BC.LftValid Γ β ∧ v_l.noLifetimeFor Γ
  | .cyclicResLoan _ _ _ β₀ β _ _ v_c =>
      LftLive Γ β₀ ∧ LftLive Γ β ∧ v_c.noLifetimeFor Γ
  | .box v => v.noLifetimeFor Γ
  -- The lifetime parameters of an ADT designate no loan or borrow, so the
  -- reorganization rules cannot eliminate them: they are ignored here and
  -- eliminated by the lifetime-ending judgement instead.
  | .adt _ _ _ _ _ vs _ _ _ => ∀ v ∈ vs, v.noLifetimeFor Γ
  -- As for the BC types stored in the other values, the field types of the
  -- other variants are cleaned by the lifetime-ending judgement.
  | .variants _ _ _ vs _ => ∀ v ∈ vs, v.noLifetimeFor Γ
  | .bot none _ => True
  | .bot (some v) _ => v.noLifetimeFor Γ
  -- As for ADTs, the lifetimes of the instantiation of a function pointer are
  -- ignored here and eliminated by the lifetime-ending judgement
  -- (`EndValue-FnPtr`).
  | .fnPtr .. => True
  | .ifThenElse _ _ v _ _ => v.noLifetimeFor Γ

/-- `closed_cycles(Ω)`: every cyclic mutable loan lies inside its matching
    cyclic mutable borrow, and every cyclic reserved borrow lies inside its
    matching cyclic reserved loan's retained current value.

    `ReorgEnd-MutableBorrow-Cyclic` creates a cyclic pair with the loan inside
    the borrow, so the property holds by construction at that point. The cycle
    is *broken* when some intervening borrow is ended and moves the loan back
    out, and `ReorgEnd-CyclicMutableBorrow` then dissolves the pair. Between
    those two moments the property fails.

    This is the simulation-invariant conjunct and the exit condition of the
    individual-loan-ending subphase in `Reorg-EndLifetimes`. Ordinary
    reorganization preserves it from an invariant input. -/
@[typst "pclosedcycles" [true] false]
def Env.ClosedCycles (Ω : Env) : Prop :=
  (∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty},
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) (v_c : Value),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
      Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l) ∧
  (∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β_b : Option Lifetime}
    {τ_b_0 τ_b τ_p : BC.Ty} {τs : List BC.Ty},
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs) →
    ∃ (π_l : Path) (vis : Bool) (β : Lifetime) (τ_f : BC.Ty)
      (τs' : List BC.Ty) (v_c : Value),
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs' v_c) ∧
      Path.IsPrefix (π_l ++ [PathElem.loan]) π_b)

/-- `π` is *visible* in `Ω`: it lies in a named binding and every value strictly above it
    along `π` converts, through `toBC`, the child value that `π` enters
    (`doc/Proofs/llbca.typ`, § Self-referential values, *Visible positions*). -/
def Env.VisiblePath (Ω : Env) (π : Path) : Prop :=
  ∃ x v, Ω.bindings[π.pos]? = some (BC.Binder.named x, v) ∧ v.VisibleAlong π.projs

/-- `v.VisibleAlongUpToFolded Π`: as `Value.VisibleAlong`, except that `Π` may also enter
    fields of folded ADT values (`doc/Proofs/llbca.typ`, § Self-referential values,
    *Visible positions*). -/
def Value.VisibleAlongUpToFolded : Value → PathElems → Prop
  | _, [] => True
  | .tuple vs, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.VisibleAlongUpToFolded Pi
  | .mutBorrow _ _ _ _ _ v, .deref :: Pi => v.VisibleAlongUpToFolded Pi
  | .fakeMutLoan _ v, .loan :: Pi => v.VisibleAlongUpToFolded Pi
  | .shrLoan _ _ _ v, .loan :: Pi => v.VisibleAlongUpToFolded Pi
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan :: Pi => v.VisibleAlongUpToFolded Pi
  | .box v, .deref :: Pi => v.VisibleAlongUpToFolded Pi
  | .adt _ _ _ _ _ vs _ _ _, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.VisibleAlongUpToFolded Pi
  | .variants _ _ _ vs _, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.VisibleAlongUpToFolded Pi
  | .ifThenElse _ _ v _ _, .ifThenElse :: Pi => v.VisibleAlongUpToFolded Pi
  | _, _ :: _ => False

/-- `no_borrow_loan_path(v, Π)`: `Π` goes through boxes, tuple fields and fields of constructor
    applications only, as BC's borrow-free paths (`doc/Proofs/llbca.typ`, § Self-referential
    values, Reorg-Forget-MutableBorrow). -/
@[typst "pnoborrowloanpath" [true, true] false]
def Value.NoBorrowLoanPath : Value → PathElems → Prop
  | _, [] => True
  | .box v, .deref :: Pi => v.NoBorrowLoanPath Pi
  | .tuple vs, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.NoBorrowLoanPath Pi
  | .adt _ _ true _ _ vs _ _ _, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.NoBorrowLoanPath Pi
  /- No step into a set of variants, as BC's `NoBorrowLoanPath`. -/
  | _, _ :: _ => False

/-- `π` is *visible up to folded values* in `Ω` (`doc/Proofs/llbca.typ`, § Self-referential
    values, *Visible positions*). -/
def Env.VisiblePathUpToFolded (Ω : Env) (π : Path) : Prop :=
  ∃ x v, Ω.bindings[π.pos]? = some (BC.Binder.named x, v) ∧ v.VisibleAlongUpToFolded π.projs

/-- `v.RevealableAlong Π`: as `Value.VisibleAlongUpToFolded`, except that `Π` may also enter the
    content of an activated reserved borrow (`doc/Proofs/llbca.typ`, § Self-referential values,
    *Visible positions*). -/
def Value.RevealableAlong : Value → PathElems → Prop
  | _, [] => True
  | .tuple vs, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.RevealableAlong Pi
  | .mutBorrow _ _ _ _ _ v, .deref :: Pi => v.RevealableAlong Pi
  | .fakeMutLoan _ v, .loan :: Pi => v.RevealableAlong Pi
  | .shrLoan _ _ _ v, .loan :: Pi => v.RevealableAlong Pi
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan :: Pi => v.RevealableAlong Pi
  | .box v, .deref :: Pi => v.RevealableAlong Pi
  | .adt _ _ _ _ _ vs _ _ _, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.RevealableAlong Pi
  | .variants _ _ _ vs _, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.RevealableAlong Pi
  | .ifThenElse _ _ v _ _, .ifThenElse :: Pi => v.RevealableAlong Pi
  | .activatedResBorrow _ _ _ _ v, .loan :: Pi => v.RevealableAlong Pi
  | _, _ :: _ => False

/-- `π` is *revealable* in `Ω` (`doc/Proofs/llbca.typ`, § Self-referential values,
    *Visible positions*). -/
def Env.RevealablePath (Ω : Env) (π : Path) : Prop :=
  ∃ x v, Ω.bindings[π.pos]? = some (BC.Binder.named x, v) ∧ v.RevealableAlong π.projs

/-- `π` lies inside a folded value of `Ω` hiding `α₀`: a strict prefix of `π` reads a folded
    ADT value whose hidden lifetimes contain `α₀` (`doc/Proofs/llbca.typ`, § Self-referential
    values, *Frozen kill-steps*). -/
def Env.InsideFoldedHiding (Ω : Env) (π : Path) (α₀ : Lifetime) : Prop :=
  ∃ (π_f : Path) (e : PathElem) (S : List PathElem) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    π_f.pos = π.pos ∧ π.projs = π_f.projs ++ e :: S ∧
    EnvRead Ω π_f (.adt Tau n false αs τs υs ηs ζ φ) ∧ α₀ ∈ ηs

/-- `π` lies inside a folded value of `Ω` hiding `α₀` or a lifetime of the anchor chain of `α₀`
    (`Env.chain`) (`doc/Proofs/llbca.typ`, § Self-referential values, *Frozen kill-steps*). -/
def Env.InsideFoldedHidingChain (Ω : Env) (π : Path) (α₀ : Lifetime) : Prop :=
  ∃ (π_f : Path) (e : PathElem) (S : List PathElem) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    π_f.pos = π.pos ∧ π.projs = π_f.projs ++ e :: S ∧
    EnvRead Ω π_f (.adt Tau n false αs τs υs ηs ζ φ) ∧ (α₀ ∈ ηs ∨ ∃ η ∈ ηs, η ∈ Env.chain Ω α₀)

/-- `π` is visible in a folded value of `Ω` not hiding `α₀`: a strict prefix of `π`, visible in
    `Ω` up to folded values, reads a folded ADT value whose hidden lifetimes do not contain
    `α₀`, and the rest of `π` is a field
    `k` followed by a visible position of the `k`-th field (`doc/Proofs/llbca.typ`,
    § Self-referential values, *Frozen kill-steps*). -/
def Env.InsideFoldedNotHiding (Ω : Env) (π : Path) (α₀ : Lifetime) : Prop :=
  ∃ (π_f : Path) (k : Nat) (S : List PathElem) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (υ : Value),
    π_f.pos = π.pos ∧ π.projs = π_f.projs ++ .field k :: S ∧ Ω.VisiblePathUpToFolded π_f ∧
    EnvRead Ω π_f (.adt Tau n false αs τs υs ηs ζ φ) ∧ α₀ ∉ ηs ∧ υs[k]? = some υ ∧
    υ.VisibleAlong S

/-- `π` lies outside the current frame of `Ω`. -/
def Env.OutsideCurFrame (Ω : Env) (π : Path) : Prop :=
  Ω.curFrame.bindings.length ≤ π.pos

/-- `pinned_links(𝒟, Δ, Γ, Ω)`: every pinned mutable borrow has a matching mutable loan, whose
    base future type types its content (`doc/Proofs/llbca.typ`, § Self-referential values,
    *Pinned links*). -/
@[typst "ppinnedlinks" [true, true, true, true] false]
def Env.PinnedLinks (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime) (τ_p_0 τ_p τ_c : BC.Ty)
    (v_c : Value),
    EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    ∃ (π_l : Path) (vis : Bool) (α_l : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ_p τ_f ∧
      HasType D Δ (Env.hctx Γ Ω) ∅ v_c τ_f

abbrev Values.noLifetimeFor
    (Γ : LftCtx) (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.noLifetimeFor Γ

@[rules "LLBCα lifetime-ending rules", "EndValue", typst "jend" [true, true, true, true]]
inductive Value.EndLifetimes (D : BC.DeclCtx) (Γ : LftCtx) :
    Value → Value → Prop where
  | lit : ∀ {v v' : Value} {q : Option (SymbolicId × Bool)} {l : Literal},
      v = .lit q l →
      v' = .lit q l →
      EndLifetimes D Γ v v'
  | var : ∀ {v v' v_inner v'_inner : Value} {name : String},
      v = .var name v_inner →
      v' = .var name v'_inner →
      EndLifetimes D Γ v_inner v'_inner →
      EndLifetimes D Γ v v'
  | mutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Ty}
      {τs τs' : List BC.Ty},
      v = .mutLoan vis ℓ α₀ α τ_f τs →
      v' = .mutLoan vis ℓ α₀ α τ'_f τs' →
      τ_f.EndLifetimes D Γ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Ty.EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v v'
  | cyclicMutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f τ'_f : BC.Ty}
      {τs τs' : List BC.Ty},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      v' = .cyclicMutLoan vis ℓ (BC.LftSet.validIn Γ Α_c) α τ'_f τs' →
      τ_f.EndLifetimes D Γ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Ty.EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v v'
  | fakeMutLoan : ∀ {v v' v₀ v'₀ : Value}
      {α : Option Lifetime},
      v = .fakeMutLoan α v₀ →
      v' = .fakeMutLoan α v'₀ →
      EndLifetimes D Γ v₀ v'₀ →
      EndLifetimes D Γ v v'
  | shrLoan : ∀ {v v' v₀ v'₀ : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime},
      v = .shrLoan vis ℓ α v₀ →
      v' = .shrLoan vis ℓ α v'₀ →
      EndLifetimes D Γ v₀ v'₀ →
      EndLifetimes D Γ v v'
  | shrBorrow : ∀ {v v' : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ₀ τ'₀ τ τ' : BC.Ty},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      v' = .shrBorrow ℓ α₀ τ'₀ α τ' →
      τ₀.EndLifetimes D Γ τ'₀ →
      τ.EndLifetimes D Γ τ' →
      EndLifetimes D Γ v v'
  | deadShrBorrowNone : ∀ {v v' : Value} {α : Option Lifetime}
      {τ₀ τ'₀ τ τ' : BC.Ty},
      v = .deadShrBorrow α τ₀ τ none →
      v' = .deadShrBorrow α τ'₀ τ' none →
      τ₀.EndLifetimes D Γ τ'₀ →
      τ.EndLifetimes D Γ τ' →
      EndLifetimes D Γ v v'
  | deadShrBorrowSome : ∀ {v v' v₀ v'₀ : Value} {α : Option Lifetime}
      {τ₀ τ'₀ τ τ' : BC.Ty},
      v = .deadShrBorrow α τ₀ τ (some v₀) →
      v' = .deadShrBorrow α τ'₀ τ' (some v'₀) →
      τ₀.EndLifetimes D Γ τ'₀ →
      τ.EndLifetimes D Γ τ' →
      EndLifetimes D Γ v₀ v'₀ →
      EndLifetimes D Γ v v'
  | resBorrow : ∀ {v v' : Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {τ_p τ'_p τ_f_0 τ'_f_0 τ_f τ'_f : BC.Ty}
      {τs τs' : List BC.Ty},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      v' = .resBorrow res ℓ α₀ α τ'_p τs' β₀ β τ'_f_0 τ'_f →
      τ_p.EndLifetimes D Γ τ'_p →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), BC.Ty.EndLifetimes D Γ τs[i] τs'[i]) →
      τ_f_0.EndLifetimes D Γ τ'_f_0 →
      τ_f.EndLifetimes D Γ τ'_f →
      EndLifetimes D Γ v v'
  | activatedResBorrow : ∀ {v v' v_b v'_b : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Ty},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      v' = .activatedResBorrow α τ'_p β τ'_f v'_b →
      τ_p.EndLifetimes D Γ τ'_p → τ_f.EndLifetimes D Γ τ'_f →
      EndLifetimes D Γ v_b v'_b →
      EndLifetimes D Γ v v'
  | cyclicResBorrow : ∀ {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ'_f_0 τ_f τ'_f τ_p τ'_p : BC.Ty}
      {τs τs' : List BC.Ty},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      v' = .cyclicResBorrow ℓ (BC.LftSet.validIn Γ Α_c) β₀ β τ'_f_0 τ'_f τ'_p τs' →
      τ_p.EndLifetimes D Γ τ'_p →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), BC.Ty.EndLifetimes D Γ τs[i] τs'[i]) →
      τ_f_0.EndLifetimes D Γ τ'_f_0 →
      τ_f.EndLifetimes D Γ τ'_f →
      EndLifetimes D Γ v v'
  | resLoan : ∀ {v v' v_c v'_c : Value} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Ty} {τs τs' : List BC.Ty},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      v' = .resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τs' →
      τ_p.EndLifetimes D Γ τ'_p → EndLifetimes D Γ v_c v'_c →
      τ_f.EndLifetimes D Γ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), BC.Ty.EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v v'
  | activatedResLoan : ∀ {v v' v_l v'_l : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Ty},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      v' = .activatedResLoan α τ'_p τ'_c β τ'_f v'_l →
      τ_p.EndLifetimes D Γ τ'_p → τ_c.EndLifetimes D Γ τ'_c →
      τ_f.EndLifetimes D Γ τ'_f → EndLifetimes D Γ v_l v'_l →
      EndLifetimes D Γ v v'
  | cyclicResLoan : ∀ {v v' v_c v'_c : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {τ_f τ'_f : BC.Ty} {τs τs' : List BC.Ty},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      v' = .cyclicResLoan vis ℓ (BC.LftSet.validIn Γ Α_c) β₀ β τ'_f τs' v'_c →
      τ_f.EndLifetimes D Γ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), BC.Ty.EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v_c v'_c →
      EndLifetimes D Γ v v'
  | box : ∀ {v v' v₀ v'₀ : Value},
      v = .box v₀ →
      v' = .box v'₀ →
      EndLifetimes D Γ v₀ v'₀ →
      EndLifetimes D Γ v v'
  /-- EndValue-Bottom-None: as in BC, the stored BC type is only a
      memory-layout witness, so it may be replaced by any compatible type. -/
  | botNone : ∀ {v v' : Value} {τ τ' : BC.Ty},
      v = .bot none τ →
      v' = .bot none τ' →
      BC.Compat D τ τ' →
      EndLifetimes D Γ v v'
  /-- EndValue-Bottom-Some -/
  | botSome : ∀ {v v' v₀ v'₀ : Value} {τ τ' : BC.Ty},
      v = .bot (some v₀) τ →
      v' = .bot (some v'₀) τ' →
      EndLifetimes D Γ v₀ v'₀ →
      BC.Compat D τ τ' →
      EndLifetimes D Γ v v'
  | tuple : ∀ {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        EndLifetimes D Γ vs[i] vs'[i]) →
      EndLifetimes D Γ v v'
  | mutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Ty},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      v' = .mutBorrow ℓ α₀ α τ'_p_0 τ'_p v'_c →
      τ_p_0.EndLifetimes D Γ τ'_p_0 →
      τ_p.EndLifetimes D Γ τ'_p →
      EndLifetimes D Γ v_c v'_c →
      EndLifetimes D Γ v v'
  | deadMutBorrowNone : ∀ {v v' : Value} {α : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c : BC.Ty},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none →
      v' = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c none →
      τ_p_0.EndLifetimes D Γ τ'_p_0 →
      τ_p.EndLifetimes D Γ τ'_p →
      τ_c_0.EndLifetimes D Γ τ'_c_0 →
      τ_c.EndLifetimes D Γ τ'_c →
      EndLifetimes D Γ v v'
  | deadMutBorrowSome : ∀ {v v' v₀ v'₀ : Value} {α : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c : BC.Ty},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v₀) →
      v' = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c (some v'₀) →
      τ_p_0.EndLifetimes D Γ τ'_p_0 →
      τ_p.EndLifetimes D Γ τ'_p →
      τ_c_0.EndLifetimes D Γ τ'_c_0 →
      τ_c.EndLifetimes D Γ τ'_c →
      EndLifetimes D Γ v₀ v'₀ →
      EndLifetimes D Γ v v'
  | cyclicMutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c : BC.Ty},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      v' = .cyclicMutBorrow ℓ (BC.LftSet.validIn Γ Α_c) α τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c →
      τ_p_0.EndLifetimes D Γ τ'_p_0 →
      τ_p.EndLifetimes D Γ τ'_p →
      τ_c_0.EndLifetimes D Γ τ'_c_0 →
      τ_c.EndLifetimes D Γ τ'_c →
      EndLifetimes D Γ v_c v'_c →
      EndLifetimes D Γ v v'
  | pinnedMutBorrow : ∀ {v v' v_c v'_c : Value} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p τ_c τ'_c : BC.Ty},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c →
      v' = .pinnedMutBorrow ℓ α₀ β τ'_p_0 τ'_p τ'_c v'_c →
      τ_p_0.EndLifetimes D Γ τ'_p_0 →
      τ_p.EndLifetimes D Γ τ'_p →
      τ_c.EndLifetimes D Γ τ'_c →
      EndLifetimes D Γ v_c v'_c →
      EndLifetimes D Γ v v'
  | virtualMutLoan : ∀ {v v' v₀ v'₀ : Value}
      {α₀ α : Lifetime} {τ_f τ'_f : BC.Ty}
      {τs τs' : List BC.Ty},
      v = .virtualMutLoan α₀ α v₀ τ_f τs →
      v' = .virtualMutLoan α₀ α v'₀ τ'_f τs' →
      EndLifetimes D Γ v₀ v'₀ →
      τ_f.EndLifetimes D Γ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        BC.Ty.EndLifetimes D Γ τs[i] τs'[i]) →
      EndLifetimes D Γ v v'
  | adt : ∀ {v v' : Value} {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {θ₀ θ'₀ : BC.Ty} {τs ρs : List BC.Ty}
      {υs υs' : List Value} {ηs : List Lifetime} {ζ ζ' : Option Lifetime} {φ : Bool},
      v = .adt T n false (some (αs, θ₀)) τs υs ηs ζ φ →
      v' = .adt T n false (some (αs', θ'₀)) ρs υs' ηs ζ' φ →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i]) →
      (hlenτ : τs.length = ρs.length) →
      (∀ j (hj : j < τs.length), BC.Ty.EndLifetimes D Γ τs[j] ρs[j]) →
      BC.Ty.EndLifetimes D Γ θ₀ θ'₀ →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Γ υs[k] υs'[k]) →
      ζ' = Γ.endLft ζ →
      EndLifetimes D Γ v v'
  | cons : ∀ {v v' : Value} {T : String} {n : Nat}
      {τs ρs : List BC.Ty} {υs υs' : List Value},
      v = .adt T n true none τs υs [] none false →
      v' = .adt T n true none ρs υs' [] none false →
      (hlenτ : τs.length = ρs.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] ρs[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Γ υs[k] υs'[k]) →
      EndLifetimes D Γ v v'
  /-- EndValue-Variants: the fields of the actual constructor are ended, and the
      set `T⟨τs⟩.V` of the other variants is ended with BC's `End-Variants`. -/
  | variants : ∀ {v v' : Value} {T : String} {n : Nat} {τs ρs : List BC.Ty}
      {υs υs' : List Value} {V V' : List (Option (List BC.Ty))},
      v = .variants T n τs υs V →
      v' = .variants T n ρs υs' V' →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), EndLifetimes D Γ υs[k] υs'[k]) →
      BC.Ty.EndLifetimes D Γ (.variants T τs V) (.variants T ρs V') →
      EndLifetimes D Γ v v'
  /-- EndValue-FnPtr: the dead lifetimes of the type arguments are replaced by
      `∅` (the type arguments only change through their lifetimes), and the
      visible type and the pinned initial visible type are ended. -/
  | fnPtr : ∀ {v v' : Value} {f : String}
      {τs τs' : List BC.Ty} {τ_fn τ'_fn τ_fn_0 τ'_fn_0 : BC.Ty},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      v' = .fnPtr f τs' τ'_fn τ'_fn_0 →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), τs'[j] = τs[j].endDeadLifetimes Γ) →
      BC.Ty.EndLifetimes D Γ τ_fn τ'_fn →
      BC.Ty.EndLifetimes D Γ τ_fn_0 τ'_fn_0 →
      EndLifetimes D Γ v v'

  | ifThenElse : ∀ {source target v v' : Value} {s : SymbolicId} {b : Bool}
      {τ_i_0 τ'_i_0 τ τ' : BC.Ty},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v' τ'_i_0 τ' →
      EndLifetimes D Γ v v' →
      BC.Ty.EndLifetimes D Γ τ_i_0 τ'_i_0 →
      BC.Ty.EndLifetimes D Γ τ τ' →
      EndLifetimes D Γ source target

@[typst "pnolft" [true, true] false]
def Env.noLifetimeFor (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.noLifetimeFor (Env.hctx Γ Ω)

/-- The frame shape of an environment: `true` at a `Frame`, `false` at a binding.

    Two environments with the same shape and pointwise-related bindings are
    related element by element, which is how the reference lifts a value relation
    to environments (`doc/Proofs/llbca.typ`, § Reorganizations). Stating the
    lifting this way, rather than as a `Forall₂` over `Env.elems`, keeps every
    consumer phrased in terms of `Env.bindings`. -/
def Env.frames (Ω : Env) : List Bool :=
  Ω.elems.map fun e =>
    match e with
    | .frame => true
    | .binding _ _ => false

@[typst "jend" [true, true, true, true]]
def Env.EndLifetimes (D : BC.DeclCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  Ω.frames = Ω'.frames ∧
  List.Forall₂
    (fun p p' =>
      p.1 = p'.1 ∧
      Value.EndLifetimes D (Env.hctx Γ Ω) p.2 p'.2)
    Ω.bindings Ω'.bindings ∧
  Ω'.upConstraints = Ω.upConstraints

@[typst "lsubst" [true, true] false]
def Value.substLifetimes (σ : Lifetime → Lifetime) : Value → Value
  | .lit q l => .lit q l
  | .var name v => .var name (v.substLifetimes σ)
  | .tuple vs => .tuple (vs.map (Value.substLifetimes σ))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ (σ α₀) (σ α)
        (τ_f.substLifetimes σ) (τs.map (BC.Ty.substLifetimes σ))
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ (σ α₀) (α.map σ) (τ_p_0.substLifetimes σ)
        (τ_p.substLifetimes σ) (v.substLifetimes σ)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none =>
      .deadMutBorrow (α.map σ)
        (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ)
        (τ_c_0.substLifetimes σ) (τ_c.substLifetimes σ) none
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow (α.map σ)
        (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ)
        (τ_c_0.substLifetimes σ) (τ_c.substLifetimes σ) (some (v.substLifetimes σ))
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ (Α_c.image (Option.map σ)) (α.map σ)
        (τ_f.substLifetimes σ) (τs.map (BC.Ty.substLifetimes σ))
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ (Α_c.image (Option.map σ)) (β.map σ)
        (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ)
        (τ_c_0.substLifetimes σ) (τ_c.substLifetimes σ) (v.substLifetimes σ)
  | .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ (σ α₀) (β.map σ) (τ_p_0.substLifetimes σ) (τ_p.substLifetimes σ)
        (τ_c.substLifetimes σ) (v.substLifetimes σ)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan (σ α₀) (σ α) (v.substLifetimes σ)
        (τ_f.substLifetimes σ) (τs.map (BC.Ty.substLifetimes σ))
  | .fakeMutLoan α v =>
      .fakeMutLoan (α.map σ) (v.substLifetimes σ)
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ (α.map σ) (v.substLifetimes σ)
  | .shrBorrow ℓ α₀ τ₀ α τ =>
      .shrBorrow ℓ (σ α₀) (τ₀.substLifetimes σ)
        (α.map σ) (τ.substLifetimes σ)
  | .deadShrBorrow α τ₀ τ none =>
      .deadShrBorrow (α.map σ) (τ₀.substLifetimes σ) (τ.substLifetimes σ) none
  | .deadShrBorrow α τ₀ τ (some v) =>
      .deadShrBorrow (α.map σ) (τ₀.substLifetimes σ) (τ.substLifetimes σ)
        (some (v.substLifetimes σ))
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      .resBorrow res ℓ (σ α₀) (σ α) (τ_p.substLifetimes σ)
        (τs.map (BC.Ty.substLifetimes σ)) (σ β₀) (β.map σ)
        (τ_f_0.substLifetimes σ) (τ_f.substLifetimes σ)
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow (α.map σ) (τ_p.substLifetimes σ) (β.map σ)
        (τ_f.substLifetimes σ) (v_b.substLifetimes σ)
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ (Α_c.image (Option.map σ)) (σ β₀) (β.map σ)
        (τ_f_0.substLifetimes σ) (τ_f.substLifetimes σ) (τ_p.substLifetimes σ)
        (τs.map (BC.Ty.substLifetimes σ))
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ (σ α₀) (α.map σ) (τ_p.substLifetimes σ)
        (v_c.substLifetimes σ) vis (σ β₀) (β.map σ) (τ_f.substLifetimes σ)
        (τs.map (BC.Ty.substLifetimes σ))
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      .activatedResLoan (α.map σ) (τ_p.substLifetimes σ) (τ_c.substLifetimes σ)
        (β.map σ) (τ_f.substLifetimes σ) (v_l.substLifetimes σ)
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ (Α_c.image (Option.map σ)) (σ β₀) (σ β)
        (τ_f.substLifetimes σ) (τs.map (BC.Ty.substLifetimes σ))
        (v_c.substLifetimes σ)
  | .box v => .box (v.substLifetimes σ)
  | .adt T n cons αs? τs vs ηs ζ φ =>
      .adt T n cons (αs?.map (fun (αs, θ₀) => (αs.map (fun α => α.map σ), θ₀.substLifetimes σ)))
        (τs.map (BC.Ty.substLifetimes σ))
        (vs.map (Value.substLifetimes σ)) (ηs.map σ) (ζ.map σ) φ
  | .variants T n τs vs V =>
      .variants T n (τs.map (BC.Ty.substLifetimes σ)) (vs.map (Value.substLifetimes σ))
        (V.map fun υs? => match _ : υs? with
          | none => none
          | some υs => some (υs.map (BC.Ty.substLifetimes σ)))
  | .bot none τ =>
      .bot none (τ.substLifetimes σ)
  | .bot (some v) τ =>
      .bot (some (v.substLifetimes σ)) (τ.substLifetimes σ)
  | .fnPtr f τs τ_fn τ_fn_0 =>
      .fnPtr f (τs.map (BC.Ty.substLifetimes σ)) (τ_fn.substLifetimes σ)
        (τ_fn_0.substLifetimes σ)
  | .ifThenElse s b v τ_i_0 τ =>
      .ifThenElse s b (v.substLifetimes σ) (τ_i_0.substLifetimes σ) (τ.substLifetimes σ)

@[typst "lsubst" [true, true] false]
def Env.substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { elems := Ω.elems.map (fun e =>
      match e with
      | .binding b v => .binding b (v.substLifetimes σ)
      | .frame => .frame)
    upConstraints := Ω.upConstraints.image (BC.LftConstraint.substLifetimes σ) }

/-- `ρ · τ` on a BC type stored in an LLBCα value: `ρ(τ)` except that the layout annotations
    (the type inside a bottom, the type arguments of a constructor application) are left
    unchanged (`doc/Proofs/llbca.typ`, § Self-referential values). -/
@[typst "prename" [true, true] false]
def renameBC (ρ : Lifetime → Lifetime) (τ : BC.Ty) : BC.Ty :=
  τ.mapOptLifetimesNoLayout (Option.map ρ)

/-- `ρ · v`: `ρ(v)` (`Value.substLifetimes`), except that the layout annotations (the type
    of a bottom and the type arguments of a constructor application), including those of the
    BC types stored in `v` (`renameBC`), are left unchanged
    (`doc/Proofs/llbca.typ`, § Self-referential values). -/
@[typst "prename" [true, true] false]
def Value.rename (ρ : Lifetime → Lifetime) : Value → Value
  | .lit q l => .lit q l
  | .var name v => .var name (v.rename ρ)
  | .tuple vs => .tuple (vs.map (Value.rename ρ))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ (ρ α₀) (ρ α)
        (renameBC ρ τ_f) (τs.map (renameBC ρ))
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ (ρ α₀) (α.map ρ) (renameBC ρ τ_p_0)
        (renameBC ρ τ_p) (v.rename ρ)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none =>
      .deadMutBorrow (α.map ρ)
        (renameBC ρ τ_p_0) (renameBC ρ τ_p)
        (renameBC ρ τ_c_0) (renameBC ρ τ_c) none
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow (α.map ρ)
        (renameBC ρ τ_p_0) (renameBC ρ τ_p)
        (renameBC ρ τ_c_0) (renameBC ρ τ_c) (some (v.rename ρ))
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ (Α_c.image (Option.map ρ)) (α.map ρ)
        (renameBC ρ τ_f) (τs.map (renameBC ρ))
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ (Α_c.image (Option.map ρ)) (β.map ρ)
        (renameBC ρ τ_p_0) (renameBC ρ τ_p)
        (renameBC ρ τ_c_0) (renameBC ρ τ_c) (v.rename ρ)
  | .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ (ρ α₀) (β.map ρ) (renameBC ρ τ_p_0) (renameBC ρ τ_p)
        (renameBC ρ τ_c) (v.rename ρ)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan (ρ α₀) (ρ α) (v.rename ρ)
        (renameBC ρ τ_f) (τs.map (renameBC ρ))
  | .fakeMutLoan α v =>
      .fakeMutLoan (α.map ρ) (v.rename ρ)
  | .shrLoan vis ℓ α v =>
      .shrLoan vis ℓ (α.map ρ) (v.rename ρ)
  | .shrBorrow ℓ α₀ τ₀ α τ =>
      .shrBorrow ℓ (ρ α₀) (renameBC ρ τ₀)
        (α.map ρ) (renameBC ρ τ)
  | .deadShrBorrow α τ₀ τ none =>
      .deadShrBorrow (α.map ρ) (renameBC ρ τ₀) (renameBC ρ τ) none
  | .deadShrBorrow α τ₀ τ (some v) =>
      .deadShrBorrow (α.map ρ) (renameBC ρ τ₀) (renameBC ρ τ) (some (v.rename ρ))
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      .resBorrow res ℓ (ρ α₀) (ρ α) (renameBC ρ τ_p)
        (τs.map (renameBC ρ)) (ρ β₀) (β.map ρ)
        (renameBC ρ τ_f_0) (renameBC ρ τ_f)
  | .activatedResBorrow α τ_p β τ_f v_b =>
      .activatedResBorrow (α.map ρ) (renameBC ρ τ_p) (β.map ρ)
        (renameBC ρ τ_f) (v_b.rename ρ)
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ (Α_c.image (Option.map ρ)) (ρ β₀) (β.map ρ)
        (renameBC ρ τ_f_0) (renameBC ρ τ_f) (renameBC ρ τ_p)
        (τs.map (renameBC ρ))
  | .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      .resLoan res ℓ (ρ α₀) (α.map ρ) (renameBC ρ τ_p)
        (v_c.rename ρ) vis (ρ β₀) (β.map ρ) (renameBC ρ τ_f)
        (τs.map (renameBC ρ))
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      .activatedResLoan (α.map ρ) (renameBC ρ τ_p) (renameBC ρ τ_c)
        (β.map ρ) (renameBC ρ τ_f) (v_l.rename ρ)
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      .cyclicResLoan vis ℓ (Α_c.image (Option.map ρ)) (ρ β₀) (ρ β)
        (renameBC ρ τ_f) (τs.map (renameBC ρ))
        (v_c.rename ρ)
  | .box v => .box (v.rename ρ)
  | .adt T n true none τs vs ηs ζ φ =>
      .adt T n true none τs (vs.map (Value.rename ρ)) (ηs.map ρ) (ζ.map ρ) φ
  | .adt T n cons αs? τs vs ηs ζ φ =>
      .adt T n cons (αs?.map (fun (αs, θ₀) => (αs.map (fun α => α.map ρ), renameBC ρ θ₀)))
        (τs.map (renameBC ρ))
        (vs.map (Value.rename ρ)) (ηs.map ρ) (ζ.map ρ) φ
  | .variants T n τs vs V =>
      .variants T n τs (vs.map (Value.rename ρ)) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map (renameBC ρ)))
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (v.rename ρ)) τ
  | .fnPtr f τs τ_fn τ_fn_0 =>
      .fnPtr f (τs.map (renameBC ρ)) (renameBC ρ τ_fn)
        (renameBC ρ τ_fn_0)
  | .ifThenElse s b v τ_i_0 τ =>
      .ifThenElse s b (v.rename ρ) (renameBC ρ τ_i_0) (renameBC ρ τ)

/-- `ρ · Ω`: `ρ · v` applied to every binding of `Ω` and pointwise to `Ω.up`. -/
@[typst "prename" [true, true] true]
def Env.rename (ρ : Lifetime → Lifetime) (Ω : Env) : Env :=
  { elems := Ω.elems.map (fun e =>
      match e with
      | .binding b v => .binding b (v.rename ρ)
      | .frame => .frame)
    upConstraints := Ω.upConstraints.image (BC.LftConstraint.substLifetimes ρ) }

/-- `sub_env(𝒟, Δ, Γ, Λ, Ω, Ω')` — the auxiliary of environment subtyping,
    carrying the loan set.

    The two element lists must have the same *shape*: a binding faces a binding
    and a `Frame` faces a `Frame`. `Λ` is seeded with the loans of the source
    environment and grown, at each binding, with the loans of the target just
    produced, exactly as `Subtype-Tuple` threads its own loan set across sibling
    fields; without that accumulation two bindings could invent the same fresh
    loan identifier.

    See `doc/Proofs/llbca.typ` (§ Environment subtyping). -/
@[typst "psubenvaux" [true, true, true, true, true, true] false]
def EnvSubtypeAux (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Finset LoanId → List EnvElem → List EnvElem → Prop
  | _, [], [] => True
  | Λ, .binding b v :: el, .binding b' v' :: el' =>
      b = b' ∧ Subtype D Δ Γ ∅ Λ v v' ∧
        EnvSubtypeAux D Δ Γ (Λ ∪ v'.loanSet) el el'
  | Λ, .frame :: el, .frame :: el' => EnvSubtypeAux D Δ Γ Λ el el'
  | _, _, _ => False

@[typst "jsubenv" [true, true, true, true, true]]
def EnvSubtype (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  EnvSubtypeAux D Δ (Env.hctx Γ Ω) Ω.loanSet Ω.elems Ω'.elems ∧
  Ω'.upConstraints = Ω.upConstraints

/-- `inst_forgettable(𝒟, Δ, Γ, τ)`: `τ` instantiates a type forgettable in a type
    declaration, or in the context of one of its constructors (the field types of a folded
    value), at lifetime arguments that are not dead and with endable forget-selected arguments
    (`doc/Proofs/llbca.typ`, § Reorganizations). The context may be extended by fresh lifetimes
    `gs`, added in turn below its live lifetimes (`LftCtx.freshBelow`), instantiated by lifetimes
    `δs` that are not dead (the existential lifetimes of nested folded values); the binders are
    then extended by `gs` (an invariant variance, unobserved by the substitution). The declaration's
    lifetime context `lifetimes ∪ lifetimeConstraints` is `T_d.lftCtx hc`, and the constructor's
    `lifetimes ∪ C_n.exists ∪ lifetimeConstraints` is `T_d.ctorLftCtx n hc`, which need the
    consistency proof `hc`. -/
@[typst "pinstforgettable" [true, true, true, true] false]
def InstForgettable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : BC.Ty) : Prop :=
  (∃ (T : String) (T_d : BC.TypeDecl) (τ_d : BC.Ty) (Α_d : BC.LftSet) (inside : Bool)
    (αs : List (Option Lifetime)) (τs : List BC.Ty) (gs δs : List Lifetime),
    D.HasTypeDecl T T_d ∧
    T_d.lifetimes.length = αs.length ∧ T_d.typeVars.length = τs.length ∧
    gs.length = δs.length ∧
    gs.Nodup ∧ (∀ m (hm : m < gs.length), gs[m] ∉ T_d.boundLifetimes) ∧
    (∃ hc : T_d.Consistent,
      BC.Forgettable D T_d.tyVarCtx (gs.foldl LftCtx.freshBelow (T_d.lftCtx hc)) Α_d inside τ_d) ∧
    (∀ i (hi : i < αs.length), ¬ LftDead Γ αs[i]) ∧
    (∀ m (hm : m < δs.length), ¬ LftDead Γ (some δs[m])) ∧
    (∀ j (hj : j < τs.length), T_d.varIsForget j = true →
      BC.Ty.Endable D Δ.toBC Γ τs[j]) ∧
    τ = BC.Ty.subst
      (BC.Subst.ofParams (T_d.lifetimes.map BC.LftBinder.name ++ gs)
        (T_d.typeVars.map BC.TyVarBinder.name) (αs ++ δs.map some) τs) τ_d) ∨
  (∃ (T : String) (T_d : BC.TypeDecl) (n : Nat) (τ_d : BC.Ty) (Α_d : BC.LftSet)
    (inside : Bool) (αs : List (Option Lifetime)) (τs : List BC.Ty) (γs gs δs : List Lifetime),
    D.HasTypeDecl T T_d ∧
    T_d.lifetimes.length = αs.length ∧ T_d.typeVars.length = τs.length ∧
    (T_d.ctorExists n).length = γs.length ∧ gs.length = δs.length ∧
    gs.Nodup ∧
      (∀ m (hm : m < gs.length), gs[m] ∉ T_d.boundLifetimes ∪ (T_d.ctorExists n).toFinset) ∧
    (∃ hc : T_d.Consistent,
      BC.Forgettable D T_d.tyVarCtx (gs.foldl LftCtx.freshBelow (T_d.ctorLftCtx n hc)) Α_d
        inside τ_d) ∧
    (∀ i (hi : i < αs.length), ¬ LftDead Γ αs[i]) ∧
    (∀ l (hl : l < γs.length), ¬ LftDead Γ (some γs[l])) ∧
    (∀ m (hm : m < δs.length), ¬ LftDead Γ (some δs[m])) ∧
    (∀ j (hj : j < τs.length), T_d.varIsForget j = true →
      BC.Ty.Endable D Δ.toBC Γ τs[j]) ∧
    τ = BC.Ty.subst
      (BC.Subst.ofParams (T_d.lifetimes.map BC.LftBinder.name ++ T_d.ctorExists n ++ gs)
        (T_d.typeVars.map BC.TyVarBinder.name) (αs ++ γs.map some ++ δs.map some) τs) τ_d)

/-- `endable_source(𝒟, Δ, Γ, Α, τ)`: the BC type `τ` has an endable, forgettable or
    instantiated forgettable supertype, forgettable at `inside = true` as in the
    premise of `Subtype-MutableLoan-RightForget` (`doc/Proofs/llbca.typ`, § Reorganizations). -/
@[typst "pendablesource" [true, true, true, true, true] false]
def EndableSource (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (τ : BC.Ty) : Prop :=
  (∃ τ', BC.Subtype D Δ.toBC Γ Α τ τ' ∧
    (BC.Ty.Endable D Δ.toBC Γ τ' ∨ BC.Forgettable D Δ.toBC Γ Α true τ')) ∨
  (∃ Α' τ', BC.Subtype D Δ.toBC Γ Α' τ τ' ∧ InstForgettable D Δ Γ τ')

mutual
/-- `endable_dying(𝒟, Δ, Γ, Α, v)`: every borrow of `v` whose concrete
    lifetime is dead in `Γ` can give back (`doc/Proofs/llbca.typ`,
    § Reorganizations). `Α` is threaded as in `Value.WellFormed`; BC types are
    never entered. -/
@[typst "pendabledying" [true, true, true, true, true] false]
def Value.EndableDying (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v : Value) : Prop :=
  match v with
  | .lit _ _ => True
  | .var _ v => v.EndableDying D Δ Γ Α
  | .tuple vs => Values.EndableDying D Δ Γ Α vs
  | .mutBorrow _ α₀ _ _ τ_p v_c =>
      (LftDead Γ (some α₀) → BC.Subtype D Δ.toBC Γ ∅ v_c.toBC τ_p) ∧
      v_c.EndableDying D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α)
  | .deadMutBorrow _ _ _ _ _ none => True
  | .deadMutBorrow _ _ _ _ _ (some v) => v.EndableDying D Δ Γ Α
  | .cyclicMutBorrow _ Α_c _ _ _ _ _ v_c => v_c.EndableDying D Δ Γ Α_c
  | .pinnedMutBorrow _ α₀ _ _ _ _ v_c =>
      v_c.EndableDying D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α)
  | .mutLoan _ _ α₀ _ τ_f τs =>
      LftDead Γ (some α₀) → EndableSource D Δ Γ Α (latestFuture τ_f τs)
  | .cyclicMutLoan .. => True
  | .virtualMutLoan _ _ v _ _ => v.EndableDying D Δ Γ Α
  | .fakeMutLoan _ v => v.EndableDying D Δ Γ Α
  | .shrLoan vis _ α v =>
      v.EndableDying D Δ Γ (if vis then insert α Α else Α)
  | .shrBorrow .. => True
  | .deadShrBorrow _ _ _ none => True
  | .deadShrBorrow _ _ _ (some v) => v.EndableDying D Δ Γ Α
  | .resBorrow _ _ α₀ _ τ_p τs β₀ _ _ τ_f =>
      (LftDead Γ (some α₀) →
        EndableSource D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α)
          (latestFuture τ_p τs)) ∧
      (LftDead Γ (some β₀) → BC.Subtype D Δ.toBC Γ ∅ (latestFuture τ_p τs) τ_f)
  | .activatedResBorrow _ _ _ _ v_b => v_b.EndableDying D Δ Γ Α
  | .cyclicResBorrow _ _ β₀ _ _ τ_f τ_p τs =>
      LftDead Γ (some β₀) →
        BC.Subtype D Δ.toBC Γ ∅ (latestFuture τ_p τs) τ_f ∧
        EndableSource D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α)
          (latestFuture τ_p τs)
  | .resLoan res _ α₀ _ τ_p v_c _ β₀ _ τ_f τs =>
      (res = true ∧ LftDead Γ (some α₀) →
        BC.Subtype D Δ.toBC Γ ∅ v_c.toBC τ_p ∧ Forgettable D Δ Γ ∅ true v_c) ∧
      (LftDead Γ (some β₀) → EndableSource D Δ Γ Α (latestFuture τ_f τs)) ∧
      v_c.EndableDying D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α)
  | .activatedResLoan _ _ _ _ _ v_l => v_l.EndableDying D Δ Γ Α
  | .cyclicResLoan _ _ Α_c β₀ _ τ_f τs v_c =>
      (LftDead Γ (some β₀) → EndableSource D Δ Γ Α (latestFuture τ_f τs)) ∧
      v_c.EndableDying D Δ Γ Α_c
  | .box v => v.EndableDying D Δ Γ Α
  | .bot none _ => True
  | .bot (some v) _ => v.EndableDying D Δ Γ Α
  | .fnPtr .. => True
  | .adt _ _ _ _ _ υs _ _ _ => Values.EndableDying D Δ Γ Α υs
  | .variants _ _ _ υs _ => Values.EndableDying D Δ Γ Α υs
  | .ifThenElse _ _ v _ _ => v.EndableDying D Δ Γ Α

/-- Pointwise `endable_dying` of a list of values. -/
def Values.EndableDying (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (vs : List Value) : Prop :=
  match vs with
  | [] => True
  | v :: tl => v.EndableDying D Δ Γ Α ∧ Values.EndableDying D Δ Γ Α tl
end

/-- `endable_dying(𝒟, Δ, Γ, Ω)`: every binding of `Ω`, named and anonymous, in
    every frame, satisfies `endable_dying` at `Α = ∅`
    (`doc/Proofs/llbca.typ`, § Reorganizations). -/
@[typst "pendabledyingenv" [true, true, true, true] false]
def Env.EndableDying (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.EndableDying D Δ (Env.hctx Γ Ω) ∅

@[rules "LLBCα rules for ending individual loans and borrows (without reflexivity and transitivity)", "ReorgEnd",
  typst "jreorgend" [true, true, true, true, true]]
inductive DirectReorgEnd (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop where
  | deadMutBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value},
      EnvRead Ω π (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?) →
      EnvWrite Ω π (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v?) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-PinnedMutableBorrow-Reset: reset the dead current view of a pinned mutable
      borrow. -/
  | pinnedMutBorrowReset : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value},
      EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
      LftDead Γ β →
      EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v_c) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | deadShrBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ₀ τ : BC.Ty} {v? : Option Value},
      EnvRead Ω π (.deadShrBorrow α τ₀ τ v?) →
      EnvWrite Ω π (.deadShrBorrow none τ₀ τ v?) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | shrBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime}
      {τ : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      LftDead Γ α →
      LftLive Γ α₀ →
      EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ none τ) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | shrBorrowKill : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime}
      {τ : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      LftDead Γ (some α₀) →
      EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | shrLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan vis ℓ α v) →
      LftDead Γ α →
      EnvWrite Ω π (.shrLoan vis ℓ none v) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | mutBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
      LftDead Γ α →
      LftLive Γ α₀ →
      EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | mutBorrowKill : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId}
      {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
      {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
      EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      /- A hidden loan is absent from the BC view and a fake mutable loan is not,
         so giving one back would introduce a mutable loan into that view. In
         that case the bare value is written instead, leaving the BC view
         unchanged: `v_f` converts to exactly the hidden loan's own BC image. -/
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | virtualMutLoan : ∀ {π_l π_src : Path} {α₀ α : Lifetime}
      {α' : Option Lifetime} {v v_f v_src : Value}
      {τ_f : BC.Ty} {τs : List BC.Ty}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_l (.virtualMutLoan α₀ α v τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α ∧ α' = some α) ∨
        (LftDead Γ (some α) ∧ α' = none)) →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v (τ_f :: τs) v_f →
      EnvWrite Ω π_l (.fakeMutLoan α' v_f) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | fakeMutLoan : ∀ {π : Path} {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.fakeMutLoan α v) →
      LftDead Γ α →
      EnvWrite Ω π (.fakeMutLoan none v) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-CyclicMutableBorrow-Keep: a cyclic mutable borrow is a dead
      borrow, so — exactly like `ReorgEnd-DeadMutableBorrow` — its retained
      lifetime may be dropped to `∅`. -/
  | cyclicMutBorrowKeep : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) →
      EnvWrite Ω π (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      LftDead Γ α →
      EnvWrite Ω π (.cyclicMutLoan vis ℓ Α_c none τ_f τs) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-MutableBorrow-Cyclic: the loan sits *inside* its own borrow, so
      the borrowed value cannot be given back. The pair becomes cyclic instead;
      the future snapshots are consumed later, by `cyclicMutBorrow`. The set
      `Α_c` stored in both halves of the new pair is chosen freely. -/
  | mutBorrowCyclic : ∀ {π_b : Path} {π_l : PathElems}
      {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
      {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty}
      {v_c v'_c : Value},
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
      EnvRead Ω (π_b ++ (PathElem.deref :: π_l))
        (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
      /- Store the rebuilt value's conversion; later conversion of the cyclic
         borrow observes this stored type, not the retained value itself. The
         pinned initial current view is the shared core of the *original*
         borrowed value. -/
      EnvWrite Ω π_b
        (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-PinnedMutableBorrow-Kill: `mutBorrowKill` on a pinned mutable borrow; the
      dead borrow keeps the stored view `τ_c`. -/
  | pinnedMutBorrowKill : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId}
      {α₀ α_l : Lifetime} {β : Option Lifetime} {α'_l : Option Lifetime}
      {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
      EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-PinnedMutableBorrow-Cyclic: `mutBorrowCyclic` on a pinned mutable borrow; the
      cyclic borrow keeps the stored view `τ_c`. -/
  | pinnedMutBorrowCyclic : ∀ {π_b : Path} {π_l : PathElems}
      {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α₀ α_l : Lifetime} {β : Option Lifetime} {α'_l : Option Lifetime}
      {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty}
      {v_c v'_c : Value},
      EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
      EnvRead Ω (π_b ++ (PathElem.deref :: π_l))
        (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      LftDead Γ (some α₀) →
      ((LftLive Γ α_l ∧ α'_l = some α_l) ∨
        (LftDead Γ (some α_l) ∧ α'_l = none)) →
      Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
      EnvWrite Ω π_b
        (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-CyclicMutableBorrow: `mutBorrowKill` transposed to a cyclic pair,
      applicable once the cycle has been broken. -/
  | cyclicMutBorrow : ∀ {π_b π_l π_src : Path} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α_l β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
      {v_c v_f v_src : Value} {Ω₁ : Env}
      {Α_l : BC.LftSet} {P_src : Projs},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      EnvRead Ω π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) →
      Path.Disjoint π_b π_l →
      /- The stored types are exactly the dead borrow's, so the BC view of `π_b`
         does not move at all. -/
      EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁ →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_c (τ_f :: τs) v_f →
      EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | resBorrowKeep : ∀ {π : Path} {res : Bool} {ℓ : LoanId}
      {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) →
      LftDead Γ β → LftLive Γ β₀ →
      EnvWrite Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | resBorrowActivate : ∀ {π_l π_b π_src : Path} {res_l res_b vis vis' : Bool} {ℓ : LoanId}
      {α₀ α_b β₀ β'_l : Lifetime} {α_l β_b β_l : Option Lifetime}
      {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
      {v_c v_p v_b v'_b v_l v'_l v''_l v_src : Value} {Ω₁ : Env}
      {P_src : Projs} {Α_b : BC.LftSet},
      EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      LftDead Γ (some α₀) → Path.Disjoint π_l π_b →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b →
      subtypedValSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α_b) Ω.loanSet
        v_c (τ_p_b :: τ_s_b) v_p →
      v_b = .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p →
      v'_b = (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b v_b
        else v_b) →
      β'_l = β_l.getD β₀ →
      vis' = (vis && β_l.isSome) →
      v_l = .mutLoan vis' ℓ β₀ β'_l τ_f_l τ_s_l →
      v'_l = (if vis && β_l.isNone then .fakeMutLoan none v_l else v_l) →
      v''_l = (if res_l then
        .activatedResLoan α_l τ_p_l v_c.toBC β_l
          (latestFuture τ_f_l τ_s_l) v'_l else v'_l) →
      EnvWrite Ω π_l v''_l Ω₁ →
      EnvWrite Ω₁ π_b v'_b Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | resBorrowCyclic : ∀ {π_l : Path} {Pi_b : PathElems} {res_l res_b vis vis' : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet}
      {α₀ α_b β₀ β'_l : Lifetime} {α_l β_b β_l : Option Lifetime}
      {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
      {v_c v'_c v_b v'_b v_l v'_l v''_l : Value},
      EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      LftDead Γ (some α₀) →
      v_b = .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b →
      v'_b = (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b v_b
        else v_b) →
      Write v_c Pi_b v'_b v'_c →
      β'_l = β_l.getD β₀ →
      vis' = (vis && β_l.isSome) →
      v_l = .cyclicResLoan vis' ℓ Α_c β₀ β'_l τ_f_l τ_s_l v'_c →
      v'_l = (if vis && β_l.isNone then .fakeMutLoan none v_l else v_l) →
      v''_l = (if res_l then
        .activatedResLoan α_l τ_p_l v'_c.toBC β_l
          (latestFuture τ_f_l τ_s_l) v'_l else v'_l) →
      EnvWrite Ω π_l v''_l Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | cyclicResBorrow : ∀ {π_l π_b π_src : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
      {τs τs' : List BC.Ty} {v_c v_p v_src : Value} {Ω₁ : Env}
      {P_src : Projs} {Α_b : BC.LftSet},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
      Path.Disjoint π_l π_b →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b →
      subtypedValSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α_b) Ω.loanSet
        v_c (τ_p :: τs') v_p →
      EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁ →
      EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | cyclicResBorrowMutReturn : ∀ {π_l π_src : Path} {Pi_b : PathElems}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {β_b β'_l : Option Lifetime}
      {τ_f τ_b_0 τ_b τ_p : BC.Ty} {τs τs' : List BC.Ty}
      {v_c v'_c v_p v_f v'_f v_src : Value} {P_src : Projs} {Α_l : BC.LftSet},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) →
      Read v_c Pi_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
      LftDead Γ (some β₀) →
      Write v_c Pi_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs') none) v'_c →
      subtypedValSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α_c) Ω.loanSet
        v'_c (τ_p :: τs') v_p →
      EnvRead Ω π_src v_src →
      OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π_l →
      subtypedValSequence D Δ Γ Α_l Ω.loanSet v_p (τ_f :: τs) v_f →
      β'_l = Γ.endLft (some β_l) →
      v'_f = (if vis then .fakeMutLoan β'_l v_f else v_f) →
      EnvWrite Ω π_l v'_f Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | cyclicResBorrowKeep : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) →
      LftDead Γ β → LftLive Γ β₀ →
      EnvWrite Ω π (.cyclicResBorrow ℓ Α_c β₀ none τ_f_0 τ_f τ_p τs) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | activatedResBorrow : ∀ {π : Path} {α α' β β' : Option Lifetime}
      {τ_p τ_f : BC.Ty} {v_b : Value},
      EnvRead Ω π (.activatedResBorrow α τ_p β τ_f v_b) →
      α' = Γ.endLft α →
      β' = Γ.endLft β →
      EnvWrite Ω π (.activatedResBorrow α' τ_p β' τ_f v_b) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | resLoanKeep : ∀ {π : Path} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value},
      EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) →
      LftDead Γ α → LftLive Γ α₀ →
      EnvWrite Ω π (.resLoan res ℓ α₀ none τ_p v_c vis β₀ β τ_f τs) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  | activatedResLoan : ∀ {π : Path} {α α' β β' : Option Lifetime}
      {τ_p τ_c τ_f : BC.Ty} {v_l : Value},
      EnvRead Ω π (.activatedResLoan α τ_p τ_c β τ_f v_l) →
      α' = Γ.endLft α →
      β' = Γ.endLft β →
      EnvWrite Ω π (.activatedResLoan α' τ_p τ_c β' τ_f v_l) Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'
  /-- ReorgEnd-EnlargeCyclicSets: enlarge the sets stored in cyclic values while
      ending lifetimes. -/
  | enlargeCyclicSets :
      EnlargeCyclicSets Γ Ω Ω' →
      DirectReorgEnd D Δ Γ Ω Ω'

/-- Runtime lifetime cleanup in the supplied target context `Γ`.

    The reference states reflexivity and transitivity as rules of the
    judgement; here the judgement is the reflexive-transitive closure of the
    direct rules above. -/
@[typst "jreorgend" [true, true, true, true, true]]
def ReorgEnd (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (DirectReorgEnd D Δ Γ) Ω Ω'

/-- `{η⃗ ↦ γ⃗}`: the renaming mapping every `η_l` to `γ_l` and fixing every other
    lifetime. -/
@[typst "prenamemap" [true, true] false]
def renameMap (ηs γs : List Lifetime) : Lifetime → Lifetime :=
  fun α => ((ηs.zip γs).lookup α).getD α

/-- `𝒟, Δ, Γ ⊢_ζ? v ↝^fold_γ⃗ v'`: BC's `Fold-Cons` on LLBC^α values; the fields are
    typed in `kill(Γ, ζ?)` and `ζ?` becomes the fold anchor
    (`doc/Proofs/llbca.typ`, § Self-referential values). -/
@[rules "Folding an LLBCα value", "Fold",
  typst "jfoldv" [true, true, true, true, true, true, true]]
inductive FoldValue (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (ζ : Option Lifetime)
    (γs : List Lifetime) (v₀ v₁ : Value) : Prop where
  | value : ∀ {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' τf : List BC.Ty} {υs : List Value}
      {φ : Bool},
      v₀ = .adt T n true none τs υs [] none false →
      v₁ = .adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs ζ φ →
      D.HasTypeDecl T T_d →
      n < T_d.constructors.length →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      γs.length = (T_d.ctorExists n).length →
      γs.Nodup →
      T_d.fieldTypesExists n αs' τs' (γs.map some) = τf →
      υs.length = (T_d.ctor n).fields.length →
      (∀ k (hk : k < υs.length) (hk' : k < τf.length), HasType D Δ (Γ.killOpt ζ) ∅ υs[k] τf[k]) →
      (φ = true ↔ ζ ≠ none) →
      FoldValue D Δ Γ ζ γs v₀ v₁

/-- `Γ ∪ {γs, U}`: extend `Γ` with lifetimes `γs` and non-empty constraints `U`. -/
@[typst "lextend" [true, true, true] false]
noncomputable def extendUp (Γ : LftCtx) (γs : List Lifetime)
    (U : Finset BC.LftConstraint) : LftCtx :=
  Γ.extend γs (U.toList.map fun c => ⟨some c.shorter, some c.longer⟩)

/-- The reorganization judgement `𝒟, Δ ⊢ Γ, Ω ⇛ Γ', Ω'` (`doc/Proofs/llbca.typ`). -/
@[rules "LLBCα reorganization rules", "Reorg",
  typst "jreorg" [true, true, true, true, true, true]]
inductive Reorg (D : BC.DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Env → LftCtx → Env → Prop where
  /-- Reorg-Refl -/
  | refl : ∀ {Γ : LftCtx} {Ω : Env},
      Reorg D Δ Γ Ω Γ Ω
  /-- Reorg-Trans -/
  | trans : ∀ {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env},
      Reorg D Δ Γ Ω Γ₁ Ω₁ →
      Reorg D Δ Γ₁ Ω₁ Γ' Ω' →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Equiv: a lifetime context may be replaced by an equivalent one,
      the environment being left untouched. -/
  | equiv : ∀ {Γ Γ' : LftCtx} {Ω : Env},
      BC.LftCtx.Le Γ Γ' →
      BC.LftCtx.Le Γ' Γ →
      Reorg D Δ Γ Ω Γ' Ω
  /-- Reorg-FreshLifetime -/
  | freshLifetime : ∀ {Γ : LftCtx} {Ω : Env} {α : Lifetime},
      (hfresh : α ∉ Γ) →
      Reorg D Δ Γ Ω (Γ.addLive α) Ω
  /-- Reorg-AddConstraint -/
  | addConstraint : ∀ {Γ : LftCtx} {Ω : Env} {α β : Lifetime},
      (hα : LftLive Γ α) →
      (hβ : LftLive Γ β) →
      Reorg D Δ Γ Ω (Γ.addConstraint ⟨α, β⟩) Ω
  /-- Reorg-CollapseLifetimes. See `BC.Reorg.collapseLifetimes`: `σ`
      collapses the single non-frozen lifetime `α` onto `β` and fixes every
      other lifetime, `Γ ⊢ α = β` keeping the collapse sound. Neither `α` nor
     `β` is hidden, which keeps the hidden lifetimes pairwise distinct. -/
  | collapseLifetimes : ∀ {Γ : LftCtx} {Ω : Env} {σ : Lifetime → Lifetime}
      {α β : Lifetime},
      (hmap : σ α = β) →
      (heq : BC.LftEq Γ (some α) (some β)) →
      α ∉ Γ.frozen →
      (hfixed : ∀ α' ≠ α, σ α' = α') →
      α ∉ Ω.hidden →
      β ∉ Ω.hidden →
      Reorg D Δ Γ Ω (BC.LftCtx.substLifetimes σ Γ) (Env.substLifetimes σ Ω)
  /-- Reorg-SubstLifetimes -/
  | substLifetimes : ∀ {Γ Γ' : LftCtx} {Ω Ω' : Env} {σ : Lifetime → Lifetime},
      (hinj : Function.Injective σ) →
      (hfixed : ∀ α ∈ Γ.frozen, σ α = α) →
      BC.LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Subtype -/
  | subtype : ∀ {Γ : LftCtx} {Ω Ω' : Env},
      EnvSubtype D Δ Γ Ω Ω' →
      Env.AllValidLifetimes Γ Ω' →
      Env.VariantsValid Γ Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-EnlargeCyclicSets -/
  | enlargeCyclicSets : ∀ {Γ : LftCtx} {Ω Ω' : Env},
      EnlargeCyclicSets Γ Ω Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-EndLifetimes -/
  | endLifetimes : ∀ {Γ Γ' : LftCtx} {Ω Ω' : Env} {Α : Finset Lifetime} {Ω_e : Env},
      BC.NoOutliveFrozen Γ Α →
      Env.EndableDying D Δ (Γ.kill Α) Ω →
      Γ' = Γ.kill Α →
      ReorgEnd D Δ (Env.hctx (Γ.kill Α) Ω) Ω Ω_e →
      Ω_e.noLifetimeFor (Γ.kill Α) →
      /- Phase-exit condition: no cycle may be left broken when the phase ends,
         which is exactly the simulation invariant's own requirement. -/
      Ω_e.ClosedCycles →
      Env.EndLifetimes D (Γ.kill Α) Ω_e Ω' →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-FreshSymbolic -/
  | freshSymbolic : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p : BC.Place} {π : Path}
      {q : Option (SymbolicId × Bool)} {v_lit : Literal},
      s ∉ Ω.symbolicIds →
      Place Γ Ω p .mut (.lit q v_lit) π →
      (q = none ∨ ∃ s₀, q = some (s₀, false)) →
      EnvWrite Ω π (.lit (some (s, true)) v_lit) Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-AddIfThenElse-True -/
  | addIfThenElseTrue : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p p' : BC.Place}
      {π π' : Path} {v : Value} {τ' : BC.Ty} {vis transparent : Bool},
      Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, .bool true⟩) π →
      Place Γ Ω p' .mut v π' →
      BC.Compat D v.toBC τ' →
      τ'.ValidLifetimes Γ →
      τ'.WellFormed D Δ.toBC →
      EnvWrite Ω π' (.ifThenElse s true v τ' τ') Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-AddIfThenElse-False -/
  | addIfThenElseFalse : ∀ {Γ : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {p p' : BC.Place}
      {π π' : Path} {v : Value} {τ' : BC.Ty} {vis transparent : Bool},
      Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, .bool false⟩) π →
      Place Γ Ω p' .mut v π' →
      BC.Compat D v.toBC τ' →
      τ'.ValidLifetimes Γ →
      τ'.WellFormed D Δ.toBC →
      EnvWrite Ω π' (.ifThenElse s false v τ' τ') Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-Fold: fold the constructor application at a place reached with `mut`,
      hiding the lifetimes `γs`, which are removed from `Γ` with outgoing constraints
      moved to `Ω'.up`. -/
  | fold : ∀ {Γ Γ' : LftCtx} {Ω Ω_w Ω' : Env} {p : BC.Place} {π : Path} {v v' : Value}
      {γs : List Lifetime} {U : Finset BC.LftConstraint},
      Place Γ Ω p .mut v π →
      FoldValue D Δ Γ none γs v v' →
      γs.toFinset ⊆ Γ.live →
      γs.toFinset ∩ Γ.frozen = ∅ →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ γs.toFinset) →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ γs.toFinset) →
      EnvWrite Ω π v' Ω_w →
      U = Γ.constraints.filter (fun c => c.shorter ∈ γs.toFinset ∧ c.longer ≠ c.shorter) →
      Ω' = Ω_w.withUp (Ω.upConstraints ∪ U) →
      Γ' = Γ.kill γs.toFinset →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Unfold: unfold a structure at a place reached with `mut`, revealing its
      hidden lifetimes under the fresh names `γs`, renamed in all of `Ω` and restoring
      their upward hidden constraints into `Γ'`. -/
  | unfold : ∀ {Γ Γ' : LftCtx} {Ω Ω_w Ω' : Env} {p : BC.Place} {π : Path} {T : String}
      {T_d : BC.TypeDecl}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
      {ηs γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {ρ : Lifetime → Lifetime} {U : Finset BC.LftConstraint},
      Place Γ Ω p .mut (.adt T 0 false (some (αs, θ₀)) τs υs ηs ζ φ) π →
      LftDead (Env.hctx Γ Ω) ζ →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      BC.Fresh ηs.length γs (Γ.lifetimes ∪ (Ω.lifetimesNl \ ηs.toFinset)) →
      ρ = renameMap ηs γs →
      U = (Ω.rename ρ).upConstraints.filter (fun c => c.shorter ∈ γs.toFinset) →
      Γ' = extendUp Γ γs U →
      EnvWrite (Ω.rename ρ) π
        (.adt T 0 true none τs (υs.map (Value.rename ρ)) [] none false) Ω_w →
      Ω' = Ω_w.withUp ((Ω.rename ρ).upConstraints \ U) →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Forget-MutableBorrow: forget a live mutable borrow, whose kill-step may
      fold `n` constructor applications with existential lifetimes of its current value,
      at the value paths `Π_k`, hiding the lifetimes `H`, moving outgoing constraints
      into `Ω'.up`, and adding the anchor shortcuts `β ≤ α` into `Γ'`. The lists `vs`
      (`v_0, …, v_n`), `us` and `us'` and the lengths `n + 1`, `n` and `n` are Lean-only
      artefacts for the indexed families of the reference. -/
  | forgetMutBorrow : ∀ {Γ Γ' : LftCtx} {Ω Ω_w Ω' : Env} {p : BC.Place} {π : Path} {ℓ : LoanId}
      {β₀ β : Lifetime}
      {τ_p_0 τ_p : BC.Ty} {v₀ : Value} {n : Nat}
      {Pis : List PathElems} {γss : List (List Lifetime)} {vs us us' : List Value}
      {H : Finset Lifetime} {U : Finset BC.LftConstraint},
      Place Γ Ω p .mut (.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p v₀) π →
      (hlenPi : Pis.length = γss.length) →
      (hlenγ : γss.length = n) →
      H = γss.flatten.toFinset →
      (hlenv : vs.length = n + 1) →
      (hlenu : us.length = n) →
      (hlenu' : us'.length = n) →
      vs[0] = v₀ →
      (∀ k (hk : k < n),
        vs[k].NoBorrowLoanPath Pis[k] ∧
        Read vs[k] Pis[k] us[k] ∧
        FoldValue D Δ Γ (some β) γss[k] us[k] us'[k] ∧
        Write vs[k] Pis[k] us'[k] vs[k + 1]) →
      (∀ k (hk : k < n), γss[k] ≠ []) →
      γss.flatten.Nodup →
      H ⊆ Γ.live →
      H ∩ Γ.frozen = ∅ →
      β ∉ H →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ H) →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ H) →
      EnvWrite Ω π
        (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vs[n]))
          (.mutBorrow (some β) τ_p v₀.toBC)) Ω_w →
      U = Γ.constraints.filter (fun c => c.shorter ∈ H ∧ c.longer ≠ c.shorter) →
      Ω' = Ω_w.withUp (Ω.upConstraints ∪ U) →
      Γ' = (Γ.kill H).extendConstraints (U.image (fun c => (⟨β, c.longer⟩ : BC.LftConstraint))) →
      Reorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-RenameHidden: rename, in all of `Ω`, lifetimes that BC does not see, away
      from the names BC is about to choose. -/
  | renameHidden : ∀ {Γ : LftCtx} {Ω Ω' : Env} {ρ : Lifetime → Lifetime},
      Function.Injective ρ →
      (∀ α ∈ Γ.lifetimes, ρ α = α) →
      (∀ x v α, (BC.Binder.named x, v) ∈ Ω.bindings →
        α ∈ v.toBC.lifetimes → ρ α = α) →
      Ω' = Ω.rename ρ →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-EndDeadSharedBorrow: end a shared borrow that BC sees as dead (`&∅ τ`)
      without changing its BC view. -/
  | endDeadShrBorrow : ∀ {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
      {τ₀ τ : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ none τ) →
      EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω' →
      Reorg D Δ Γ Ω Γ Ω'
  /-- Reorg-PinDeadMutableBorrow: turn a dead mutable borrow whose kill-step holds into a
      pinned one. -/
  | pinDeadMutBorrow : ∀ {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
      {τ_p_0 τ_p : BC.Ty} {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p →
      EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω' →
      Reorg D Δ Γ Ω Γ Ω'


/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.EndLifetimes.lit
attribute [docRule "Var"] Value.EndLifetimes.var
attribute [docRule "MutLoan"] Value.EndLifetimes.mutLoan
attribute [docRule "CyclicMutLoan"] Value.EndLifetimes.cyclicMutLoan
attribute [docRule "FakeMutableLoan"] Value.EndLifetimes.fakeMutLoan
attribute [docRule "SharedLoan"] Value.EndLifetimes.shrLoan
attribute [docRule "SharedBorrow"] Value.EndLifetimes.shrBorrow
attribute [docRule "DeadSharedBorrow-None"] Value.EndLifetimes.deadShrBorrowNone
attribute [docRule "DeadSharedBorrow-Some"] Value.EndLifetimes.deadShrBorrowSome
attribute [docRule "ReservedBorrow"] Value.EndLifetimes.resBorrow
attribute [docRule "ActivatedReservedBorrow"] Value.EndLifetimes.activatedResBorrow
attribute [docRule "CyclicReservedBorrow"] Value.EndLifetimes.cyclicResBorrow
attribute [docRule "ReservedLoan"] Value.EndLifetimes.resLoan
attribute [docRule "ActivatedReservedLoan"] Value.EndLifetimes.activatedResLoan
attribute [docRule "CyclicReservedLoan"] Value.EndLifetimes.cyclicResLoan
attribute [docRule "Box"] Value.EndLifetimes.box
attribute [docRule "Bottom-None"] Value.EndLifetimes.botNone
attribute [docRule "Bottom-Some"] Value.EndLifetimes.botSome
attribute [docRule "Tuple"] Value.EndLifetimes.tuple
attribute [docRule "MutBorrow"] Value.EndLifetimes.mutBorrow
attribute [docRule "DeadMutBorrow-None"] Value.EndLifetimes.deadMutBorrowNone
attribute [docRule "DeadMutBorrow-Some"] Value.EndLifetimes.deadMutBorrowSome
attribute [docRule "CyclicMutBorrow"] Value.EndLifetimes.cyclicMutBorrow
attribute [docRule "PinnedMutBorrow"] Value.EndLifetimes.pinnedMutBorrow
attribute [docRule "VirtualMutLoan"] Value.EndLifetimes.virtualMutLoan
attribute [docRule "Adt"] Value.EndLifetimes.adt
attribute [docRule "Cons"] Value.EndLifetimes.cons
attribute [docRule "Variants"] Value.EndLifetimes.variants
attribute [docRule "FnPtr"] Value.EndLifetimes.fnPtr
attribute [docRule "IfThenElse"] Value.EndLifetimes.ifThenElse

attribute [docRule "DeadMutableBorrow"] DirectReorgEnd.deadMutBorrow
attribute [docRule "PinnedMutableBorrow-Reset"] DirectReorgEnd.pinnedMutBorrowReset
attribute [docRule "DeadSharedBorrow"] DirectReorgEnd.deadShrBorrow
attribute [docRule "SharedBorrow-Keep"] DirectReorgEnd.shrBorrowKeep
attribute [docRule "SharedBorrow-Kill"] DirectReorgEnd.shrBorrowKill
attribute [docRule "SharedLoan"] DirectReorgEnd.shrLoan
attribute [docRule "MutableBorrow-Keep"] DirectReorgEnd.mutBorrowKeep
attribute [docRule "MutableBorrow-Kill"] DirectReorgEnd.mutBorrowKill
attribute [docRule "VirtualMutLoan"] DirectReorgEnd.virtualMutLoan
attribute [docRule "FakeMutableLoan"] DirectReorgEnd.fakeMutLoan
attribute [docRule "CyclicMutableBorrow-Keep"] DirectReorgEnd.cyclicMutBorrowKeep
attribute [docRule "CyclicMutableLoan"] DirectReorgEnd.cyclicMutLoan
attribute [docRule "MutableBorrow-Cyclic"] DirectReorgEnd.mutBorrowCyclic
attribute [docRule "PinnedMutableBorrow-Kill"] DirectReorgEnd.pinnedMutBorrowKill
attribute [docRule "PinnedMutableBorrow-Cyclic"] DirectReorgEnd.pinnedMutBorrowCyclic
attribute [docRule "CyclicMutableBorrow"] DirectReorgEnd.cyclicMutBorrow
attribute [docRule "ReservedBorrow-Keep"] DirectReorgEnd.resBorrowKeep
attribute [docRule "ReservedBorrow-Activate", docKeepEqualities] DirectReorgEnd.resBorrowActivate
attribute [docRule "ReservedBorrow-Cyclic", docKeepEqualities] DirectReorgEnd.resBorrowCyclic
attribute [docRule "CyclicReservedBorrow"] DirectReorgEnd.cyclicResBorrow
attribute [docRule "CyclicReservedBorrow-MutableReturn"] DirectReorgEnd.cyclicResBorrowMutReturn
attribute [docRule "CyclicReservedBorrow-Keep"] DirectReorgEnd.cyclicResBorrowKeep
attribute [docRule "ActivatedReservedBorrow"] DirectReorgEnd.activatedResBorrow
attribute [docRule "ReservedLoan-Keep"] DirectReorgEnd.resLoanKeep
attribute [docRule "ActivatedReservedLoan"] DirectReorgEnd.activatedResLoan
attribute [docRule "EnlargeCyclicSets"] DirectReorgEnd.enlargeCyclicSets

attribute [docRule "Refl"] Reorg.refl
attribute [docRule "Trans"] Reorg.trans
attribute [docRule "Equiv"] Reorg.equiv
attribute [docRule "FreshLifetime"] Reorg.freshLifetime
attribute [docRule "AddConstraint"] Reorg.addConstraint
attribute [docRule "CollapseLifetimes"] Reorg.collapseLifetimes
attribute [docRule "SubstLifetimes"] Reorg.substLifetimes
attribute [docRule "Subtype"] Reorg.subtype
attribute [docRule "EnlargeCyclicSets"] Reorg.enlargeCyclicSets
attribute [docRule "EndLifetimes"] Reorg.endLifetimes
attribute [docRule "FreshSymbolic"] Reorg.freshSymbolic
attribute [docRule "AddIfThenElse-True"] Reorg.addIfThenElseTrue
attribute [docRule "AddIfThenElse-False"] Reorg.addIfThenElseFalse
attribute [docRule "Fold", docKeepEqualities] Reorg.fold
attribute [docRule "Unfold", docKeepEqualities] Reorg.unfold
attribute [docRule "Forget-MutableBorrow", docKeepEqualities] Reorg.forgetMutBorrow
attribute [docRule "RenameHidden"] Reorg.renameHidden
attribute [docRule "EndDeadSharedBorrow"] Reorg.endDeadShrBorrow
attribute [docRule "PinDeadMutableBorrow"] Reorg.pinDeadMutBorrow
attribute [docRule "Value"] FoldValue.value

end BorrowCheck.LLBCA

end
