/-
  BorrowCheck.LLBCA.EvalRvalue — Operand and rvalue evaluation for LLBC^α

  Unlike BC (whose evaluation produces *types*), LLBC^α evaluation produces *values*: the
  environment `Ω` holds LLBC^α values, and operand/rvalue evaluation yields an LLBC^α value.
  Explicit BC comparisons use the total conversion `v.toBC`. Shared subtyping
  remains its own judgement and need not coincide with conversion-based typing.
-/
module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.EnlargeCyclicSets
public import BorrowCheck.LLBCA.Overwritable
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.PL.Literal

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftGe Operand Rvalue BinOp UnOp)

/-! ### Loan freshness

A loan identifier is *fresh* for an environment when it does not occur anywhere in it. -/

/-- `ℓ` is fresh for `Ω`: it occurs in no binding of `Ω`. -/
@[typst "efresh" [true, true] false]
def Env.FreshLoan (Ω : Env) (ℓ : LoanId) : Prop :=
  ℓ ∉ Ω.loans

/-! ### Structural value predicates

`moveable` inspects concrete and retained payloads while keeping mutable-borrow,
shared-borrow, reserved-borrow, cyclic-borrow, and box boundaries opaque.
A shared loan must have an empty lifetime and no shared
borrowers in the environment. It is the LLBC^α counterpart of BC's
`Value.isMoveable`, but it reads a type variable value through the concrete value it
carries rather than through the `Move` constraint, which BC has no access to. -/

@[rules "LLBCα moveability rules", "Moveable", typst "pamoveable" [true, true, true, true] false]
inductive Moveable : BC.DeclCtx → TyVarCtx → Env → Value → Prop where
  /-- Moveable-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {q : Option (SymbolicId × Bool)} {lv : Literal},
      v = .lit q lv → Moveable D Δ Ω v
  /-- Moveable-Var: an LLBCα type variable value carries the concrete value it
      stands for, so moveability looks at that value rather than at the `Move`
      constraint (which is all BC has access to). -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_inner : Value}
      {name : String},
      v = .var name v_inner →
      Moveable D Δ Ω v_inner →
      Moveable D Δ Ω v
  /-- Moveable-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value} {vs : List Value},
      v = .tuple vs →
      (∀ w ∈ vs, Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  /-- Moveable-Adt -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value} {T : String}
      {n : Nat} {cons : Bool} {αs? : Option AdtHeader}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
      {φ : Bool},
      v = .adt T n cons αs? τs vs ηs ζ φ →
      (∀ w ∈ vs, Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  /-- Moveable-Variants -/
  | variants : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value} {T : String}
      {n : Nat} {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))},
      v = .variants T n τs vs V →
      (∀ w ∈ vs, Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  /-- Moveable-MutableBorrow -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_c : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c → Moveable D Δ Ω v
  /-- Moveable-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? →
      (∀ w, v? = some w → Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  /-- Moveable-CyclicMutableBorrow: the borrow boundary remains opaque. -/
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_c : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c → Moveable D Δ Ω v
  /-- Moveable-PinnedMutableBorrow -/
  | pinnedMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_c : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c → Moveable D Δ Ω v
  /-- Moveable-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α : Option Lifetime} {τ : BC.Ty},
      v = .shrBorrow ℓ α₀ τ₀ α τ → Moveable D Δ Ω v
  /-- Moveable-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {α : Option Lifetime} {τ₀ τ : BC.Ty} {v? : Option Value},
      v = .deadShrBorrow α τ₀ τ v? →
      (∀ w, v? = some w → Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f → Moveable D Δ Ω v
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
      {v v_b : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Ty},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      Moveable D Δ Ω v_b → Moveable D Δ Ω v
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs → Moveable D Δ Ω v
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
      {v v_l : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      Moveable D Δ Ω v_l → Moveable D Δ Ω v
  /-- Moveable-Box -/
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_inner : Value},
      v = .box v_inner → Moveable D Δ Ω v
  /-- Moveable-Bottom -/
  | bot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
      {v? : Option Value} {τ : BC.Ty},
      v = .bot v? τ →
      (∀ w, v? = some w → Moveable D Δ Ω w) →
      Moveable D Δ Ω v
  /-- Moveable-FakeMutableLoan: the lifetime must be empty and the retained
      payload must itself be moveable. -/
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_inner : Value}
      {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      α = none →
      Moveable D Δ Ω v_inner →
      Moveable D Δ Ω v
  /-- Moveable-CyclicMutableLoan: a cyclic mutable loan stores no value — the
      value that belongs at its place lives in the matching cyclic mutable
      borrow, so moveability has to look there. To keep the judgement well
      founded in the presence of a genuine cycle, the loan is first replaced by a
      bottom in the environment, so every such step strictly decreases the number
      of cyclic mutable loans. -/
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env}
      {v v_c : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {β_b : Option Lifetime}
      {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {τs : List BC.Ty} {π_l π_b : Path},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      α = none →
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      EnvWrite Ω π_l (.bot none τ_f) Ω' →
      EnvRead Ω' π_b (.cyclicMutBorrow ℓ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c) →
      Moveable D Δ Ω' v_c →
      Moveable D Δ Ω v
  /-- Moveable-SharedLoan -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v v_inner : Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner →
      α = none →
      Ω.NoSharedBorrowFor ℓ →
      Moveable D Δ Ω v_inner →
      Moveable D Δ Ω v
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
      {source v : Value} {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty},
      source = .ifThenElse s b v τ_i_0 τ →
      Moveable D Δ Ω v →
      Moveable D Δ Ω source
  /-- Moveable-FnPtr -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value} {f : String}
      {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty},
      v = .fnPtr f τs τ_fn τ_fn_0 → Moveable D Δ Ω v

/-- A concrete mutable loan and a virtual mutable loan are never moveable: the
    former always carries a non-empty lifetime, the latter hides a value that is
    still owed to a borrow. There is deliberately no rule for either. -/
abbrev valuesMoveable (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (vs : List Value) : Prop :=
  ∀ v ∈ vs, Moveable D Δ Ω v

/-! ### Copy -/

@[rules "Copy rules", "Copy", typst "jacopy" [true, true, true, true, true]]
inductive Copy : BC.DeclCtx → TyVarCtx → LftCtx → Value → Value → Prop where
  /-- Copy-Var -/
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' v_inner v'_inner : Value}
      {name : String},
      v = .var name v_inner →
      v' = .var name v'_inner →
      TyVarCopy Δ name →
      Copy D Δ Γ v_inner v'_inner →
      Copy D Δ Γ v v'
  /-- Copy-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' : Value} {q : Option (SymbolicId × Bool)} {lv : Literal},
      v = .lit q lv → v' = .lit q lv → Copy D Δ Γ v v'
  | literalValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' : Value} {q q' : Option (SymbolicId × Bool)} {lit : BC.Literal.Val}
      {transparent transparent' vis vis' : Bool} {s : SymbolicId},
      v = .lit q ⟨transparent, lit⟩ →
      v' = .lit q' ⟨transparent', lit⟩ →
      ((q = none ∧ q' = none) ∨
        (q = some (s, vis) ∧ q' = some (s, vis'))) →
      Copy D Δ Γ v v'
  /-- Copy-SharedBorrow -/
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
      {ℓ : LoanId} {α₀ β : Lifetime}
      {α : Option Lifetime} {τ₀ τ τ' : BC.Ty},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      v' = .shrBorrow ℓ β τ' (some β) τ' →
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ' →
      LftGe Γ α₀ β →
      Copy D Δ Γ v v'
  /-- Copy-Tuple -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
      {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        Copy D Δ Γ vs[i] vs'[i]) →
      Copy D Δ Γ v v'
  /-- Copy-Adt: the copy may get any well-formed header justified by the
      copied fields (BC may copy an ADT through a shared view whose
      annotations differ from the value's); a folded copy is pinned at that
      header. The `let σ = {…} in` of the
      reference is the hypothesis `σ = T_d.substParams αs' τs'`; the bound
      `k < |T_d.C_n.fields|` is a Lean-only index bound. -/
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
      {T : String} {T_d : BC.TypeDecl} {n : Nat} {cons cons' : Bool}
      {αs? αs'? : Option AdtHeader}
      {τs τs' : List BC.Ty} {υs υs' : List Value} {φ φ' : Bool},
      v = .adt T n cons αs? τs υs [] none φ →
      v' = .adt T n cons' αs'? τs' υs' [] none φ' →
      (hlen : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length),
        Copy D Δ Γ υs[k] υs'[k]) →
      D.HasTypeDecl T T_d →
      (cons' = true ↔ αs'? = none) →
      (cons ≠ cons' → T_d.ctorExists n = []) →
      φ' = (φ && !cons') →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (cons' = false →
        ∃ αs', αs'? = some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs') ∧
        αs'.length = T_d.lifetimes.length ∧
        n < T_d.constructors.length ∧
        BC.Ty.ValidLifetimes Γ (.adt T (αs'.map BC.LftVar.ofOpt) τs') ∧
        ∀ σ, σ = T_d.substParams αs' τs' →
          ∀ k (hk : k < υs'.length) (hk' : k < (T_d.ctor n).fields.length),
            HasType D Δ Γ ∅ υs'[k] (BC.Ty.subst σ (T_d.ctor n).fields[k])) →
      Copy D Δ Γ v v'
  /-- Copy-Adt-Variants: as for `Copy-Adt`, the copy of an ADT may be a set of
      variants (BC may copy an ADT through a shared view which is a set of
      variants), whose other variants need only have the declared layout. The
      `σ = {…}` of the reference is the hypothesis
      `σ = T_d.substParams T_d.emptyLftArgs τs'`; the bounds `hl'` are
      Lean-only: they follow from the preceding length premise. As for `Copy-Adt`,
      the copied value has no hidden list and no fold anchor, and a folded
      value is only unfolded when its constructor has no existential
      lifetime. -/
  | adtVariants : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
      {T : String} {T_d : BC.TypeDecl} {n : Nat} {cons : Bool}
      {αs? : Option AdtHeader} {τs τs' : List BC.Ty}
      {υs υs' : List Value} {V' : List (Option (List BC.Ty))} {σ : BC.Subst} {φ : Bool},
      v = .adt T n cons αs? τs υs [] none φ →
      v' = .variants T n τs' υs' V' →
      (hlen : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length),
        Copy D Δ Γ υs[k] υs'[k]) →
      D.HasTypeDecl T T_d →
      (cons = false → T_d.ctorExists n = []) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      V'.length = T_d.constructors.length →
      BC.Variants.lookup V' n = none →
      σ = T_d.substParams T_d.emptyLftArgs τs' →
      (∀ m μs, BC.Variants.lookup V' m = some μs →
        μs.length = (T_d.ctor m).fields.length) →
      (∀ m μs, BC.Variants.lookup V' m = some μs →
        ∀ l (hl : l < μs.length) (hl' : l < (T_d.ctor m).fields.length),
          BC.Compat D (BC.Ty.subst σ (T_d.ctor m).fields[l]) μs[l]) →
      /- `Copy` is evaluated in `hctx Γ Ω` (`EvalOp.copy`): the validity of the
         other variants `V'` in the restricted context is checked by `Op-Copy`
         (`Value.VariantsValid`). -/
      BC.Ty.ValidLifetimes Γ (.variants T τs' V') →
      Copy D Δ Γ v v'
  /-- Copy-Variants-Skip: a set of variants is copied as its actual constructor
      (which `Copy-Adt` and `Copy-Adt-Variants` may then copy at any header). -/
  | variantsSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
      {T : String} {n : Nat} {τs : List BC.Ty} {υs : List Value}
      {V : List (Option (List BC.Ty))},
      v = .variants T n τs υs V →
      Copy D Δ Γ (.adt T n true none τs υs [] none false) v' →
      Copy D Δ Γ v v'
  /-- Copy-SharedLoan -/
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' v_inner : Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α v_inner → Copy D Δ Γ v_inner v' → Copy D Δ Γ v v'
  | virtualMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' v_inner : Value}
      {α₀ α : Lifetime} {τ_f : BC.Ty} {τ_seq : List BC.Ty},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      Copy D Δ Γ v_inner v' → Copy D Δ Γ v v'
  | fakeMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' v_inner : Value}
      {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      Copy D Δ Γ v_inner v' → Copy D Δ Γ v v'
  | activatedResBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' v_b : Value} {α β : Option Lifetime} {τ_p τ_f : BC.Ty},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      Copy D Δ Γ v_b v' → Copy D Δ Γ v v'
  | activatedResLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' v_l : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      Copy D Δ Γ v_l v' → Copy D Δ Γ v v'
  | botSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' v_inner : Value}
      {τ : BC.Ty},
      v = .bot (some v_inner) τ → Copy D Δ Γ v_inner v' → Copy D Δ Γ v v'
  /-- Copy-DeadMutableBorrow-Skip -/
  | deadMutBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' v_inner : Value}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v_inner) →
      Copy D Δ Γ v_inner v' → Copy D Δ Γ v v'
  /-- Copy-DeadSharedBorrow-Skip -/
  | deadShrBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' v_inner : Value}
      {α : Option Lifetime} {τ₀ τ : BC.Ty},
      v = .deadShrBorrow α τ₀ τ (some v_inner) →
      Copy D Δ Γ v_inner v' → Copy D Δ Γ v v'
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {v v' : Value} {s : SymbolicId} {vis : Bool} {v_lit v'_lit : Literal},
      v = .lit (some (s, vis)) v_lit →
      v' = .lit none v'_lit →
      Copy D Δ Γ (.lit none v_lit) (.lit none v'_lit) →
      Copy D Δ Γ v v'
  | ifThenElseSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {source v v' : Value} {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty},
      source = .ifThenElse s b v τ_i_0 τ →
      Copy D Δ Γ v v' →
      Copy D Δ Γ source v'
  | ifThenElse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {source target v v' : Value} {s : SymbolicId} {b : Bool} {τ_i_0 τ τ' : BC.Ty},
      source = .ifThenElse s b v τ_i_0 τ →
      target = .ifThenElse s b v' τ' τ' →
      Copy D Δ Γ v v' →
      BC.Compat D τ τ' →
      BC.Ty.ValidLifetimes Γ τ' →
      Copy D Δ Γ source target
  /-- Copy-FnPtr: the copy may be re-annotated with any function pointer type
      above its pinned initial visible type by shared subtyping (BC may copy a
      function pointer through a shared borrow, at the type given by the shared
      view, which is anchored on the pinned type). The copy keeps the pinned
      initial visible type. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value} {f : String}
      {τs : List BC.Ty} {τ_fn τ'_fn τ' τ_fn_0 : BC.Ty}
      {n : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Ty},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      v' = .fnPtr f τs τ'_fn τ_fn_0 →
      τ'_fn = .fnPtr n C' τs' τ' →
      BC.SharedSubtype D Δ.toBC Γ τ_fn_0 τ'_fn →
      BC.Ty.ValidLifetimes Γ τ'_fn →
      Copy D Δ Γ v v'

/-- `Γ ⊢ valid_variants(v)`: the other variants (all but the actual constructor `n`) of
    every set of variants at a visible position of `v` have valid lifetimes in `Γ`. The rules which create sets of variants
    (`Copy-Adt-Variants`, `Subtype-Variants`) are evaluated in the hidden extension `Γ^Ω`,
    which would let the other variants mention hidden lifetimes; the rules which use them
    (`Op-Copy`, `Reorg-Subtype`, the loop, call and match rules) check this predicate in
    the restricted context `Γ` (`doc/Proofs/llbca.typ`, § Sets of variants). -/
@[typst "pvariantsvalid" [true, true] false]
def Value.VariantsValid (Γ : LftCtx) (v : Value) : Prop :=
  ∀ (P : PathElems) (T : String) (n : Nat) (τs : List BC.Ty) (vs : List Value)
    (V : List (Option (List BC.Ty))),
    v.VisibleAlong P → Read v P (.variants T n τs vs V) →
      BC.Ty.ValidLifetimes Γ (.variants T τs (V.set n none))

/-- `Γ ⊢ valid_variants(Ω)`: `Γ ⊢ valid_variants(v)` for every named binding `(x, v)` of
    `Ω`. -/
@[typst "pvariantsvalid" [true, true] false]
def Env.VariantsValid (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (x : String) (v : Value), (BC.Binder.named x, v) ∈ Ω.bindings → v.VariantsValid Γ

/-! ### Operand evaluation

`Γ, Ω ⊢ op ⇓ (v, Ω')`. -/

@[rules "Operand evaluation rules", "Op", typst "jevalop" [true, true, true, true, true, true, true]]
inductive EvalOp : BC.DeclCtx → TyVarCtx → LftCtx → Env → Operand → Value → Env → Prop where
  /-- Op-Move -/
  | move : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω op v Ω' p π τ_bot},
      op = .move p →
      Place Γ Ω p .mut v π →
      Moveable D Δ Ω v →
      BC.Compat D v.toBC τ_bot →
      EnvWrite Ω π (.bot none τ_bot) Ω' →
      EvalOp D Δ Γ Ω op v Ω'
  /-- Op-Copy (read capability) -/
  | copy : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω op v v' Ω' p π},
      op = .copy p →
      Place Γ Ω p .immut v π →
      Copy D Δ (Env.hctx Γ Ω) v v' →
      Ω' = Ω →
      v'.VariantsValid Γ →
      EvalOp D Δ Γ Ω op v' Ω'
  /-- Op-Literal -/
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω op v Ω' lv},
      op = .lit lv →
      v = .lit none ⟨false, lv⟩ →
      Ω' = Ω →
      EvalOp D Δ Γ Ω op v Ω'
  | literalValue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω op v Ω'}
      {lit : BC.Literal.Val},
      op = .lit lit →
      v = .lit none ⟨true, lit⟩ →
      Ω' = Ω →
      EvalOp D Δ Γ Ω op v Ω'
  /-- Op-Tuple. Previously evaluated components are held in anonymous
      bindings while later components are evaluated. -/
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω op v Ω'} {ops : List Operand}
      {vs : List Value} {Ωs : List Env},
      op = .tuple ops →
      v = .tuple vs →
      (henvs : Ωs.length = ops.length + 1) →
      Ωs[0] = Ω →
      Ωs[ops.length] = Ω' →
      (hvalues : vs.length = ops.length) →
      (∀ i (hi : i < ops.length),
        EvalOp D Δ Γ
          (Env.consAnonList (vs.take i).reverse
            Ωs[i])
          ops[i]
          vs[i]
          (Env.consAnonList (vs.take i).reverse
            Ωs[i + 1])) →
      EvalOp D Δ Γ Ω op v Ω'
  /-- Op-Cons. As for tuples, previously evaluated fields are held in
      anonymous bindings while later fields are evaluated. -/
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω op v Ω'} {T : String} {n : Nat}
      {τargs : List BC.Ty}
      {ops : List Operand} {υs : List Value} {Ωs : List Env}
      {T_d : BC.TypeDecl} {σ : BC.Subst},
      op = .cons T n τargs ops →
      v = .adt T n true none τargs υs [] none false →
      (henvs : Ωs.length = ops.length + 1) →
      Ω = Ωs[0] →
      D.HasTypeDecl T T_d →
      -- `n` is a real constructor index, which the *total* `T_d.ctor n` lookup
      -- below does not imply on its own
      n < T_d.constructors.length →
      -- the type arguments have the arity declared for `T`, so that the
      -- instantiation `σ` below really substitutes every type binder
      T_d.typeVars.length = τargs.length →
      -- The type arguments record layout only. They are well formed: nothing
      -- else in this rule constrains a type argument that the selected
      -- constructor never mentions, so without this premise the value built
      -- here need not be well formed
      (∀ j (hj : j < τargs.length), BC.Ty.WellFormed D Δ.toBC τargs[j]) →
      σ = T_d.substParams T_d.emptyLftArgs τargs →
      -- the field values are compatible with the declared (instantiated)
      -- field types of the constructor
      (hlenf : υs.length = (T_d.ctor n).fields.length) →
      (∀ k (hk : k < υs.length),
        CompatType D υs[k] (BC.Ty.subst σ (T_d.ctor n).fields[k])) →
      (hvalues : υs.length = ops.length) →
      (∀ k (hk : k < ops.length),
        EvalOp D Δ Γ
          (Env.consAnonList (υs.take k).reverse
            Ωs[k])
          ops[k]
          υs[k]
          (Env.consAnonList (υs.take k).reverse
            Ωs[k + 1])) →
      Ωs[ops.length] = Ω' →
      EvalOp D Δ Γ Ω op v Ω'

/-! ### Rvalue evaluation

`Γ, Ω ⊢ rv ⇓ (v, Ω')`. -/

@[rules "Rvalue evaluation rules", "Rv", typst "jevalrv" [true, true, true, true, true, true, true]]
inductive EvalRv : BC.DeclCtx → TyVarCtx → LftCtx → Env → Rvalue → Value → Env → Prop where
  /-- An operand is an rvalue.

      The reference uses one and the same judgement for operands and rvalues, so
      it states no rule here. This mechanization keeps the two judgements
      separate, and this constructor is the injection of an operand evaluation
      into an rvalue evaluation. The two presentations are equivalent. -/
  | op : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω' o},
      rv = .op o →
      EvalOp D Δ Γ Ω o v Ω' →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-MutableBorrow. The accessed value `v_c` becomes the current value of the new mutable
      borrow; the promise type `τ_p` must be compatible with `v_c`'s type. -/
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω' p v_c τ_p π ℓ} {α β : Lifetime},
      rv = .mutBorrow p →
      Place Γ Ω p .mut v_c π →
      BC.Compat D τ_p v_c.toBC →
      BC.Ty.ValidLifetimes Γ τ_p →
      LftLive Γ β →
      LftGe Γ α β →
      Ω.FreshLoan ℓ →
      EnvWrite Ω π (.mutLoan true ℓ α α τ_p []) Ω' →
      v = .mutBorrow ℓ α (some β) τ_p τ_p v_c →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-SharedBorrow-Fresh. The accessed value itself is stored in the new shared loan,
      and the shared subtyping is taken directly from it, exactly as in
      `Rv-SharedBorrow-Borrow` and `Rv-SharedBorrow-Loan`. To create the loan at a
      strictly larger value, raise it at the place with `Reorg-Subtype` first. The new
      loan identifier is fresh for the whole environment (`ℓ ∉ Ω`); since `v_a` is read
      out of `Ω`, that already gives `ℓ ∉ v_a`. -/
  | shrBorrowFresh : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω' p v_a τ_c π ℓ}
      {α β : Lifetime},
      rv = .shrBorrow p →
      Place Γ Ω p .noShrDeref v_a π →
      LftLive Γ β →
      LftGe Γ α β →
      SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_a τ_c →
      BC.Ty.ValidLifetimes Γ τ_c →
      Ω.FreshLoan ℓ →
      EnvWrite Ω π (.shrLoan true ℓ (some α) v_a) Ω' →
      v = .shrBorrow ℓ β τ_c (some β) τ_c →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-SharedBorrow-Borrow: reborrow a sub-value of an existing shared borrow. The
      borrow's stored view `τ₀` is *not* projected: BC has no projection into a folded
      ADT, so the rule looks up the shared loan `ℓ` the borrow points to and projects the
      shared value it holds. The reached value is wrapped in a fresh hidden shared loan
      `ℓ'`, which the new borrow points to. -/
  | shrBorrowBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx}
      {Γ Ω rv v Ω' Ω₁ p τ₀ τ v_l v_a τ_c π_b π_l π' ℓ ℓ' P}
      {vis_l : Bool} {α₀ β : Lifetime} {α α_l : Option Lifetime},
      rv = .shrBorrow (p ++ .deref :: P) →
      EnlargeCyclicSets Γ Ω Ω₁ →
      Place Γ Ω₁ p .immut (.shrBorrow ℓ α₀ τ₀ α τ) π_b →
      EnvRead Ω₁ π_l (.shrLoan vis_l ℓ α_l v_l) →
      LftLive Γ β →
      LftGe (Env.hctx Γ Ω₁) α₀ β →
      PlaceEval (Env.hctx Γ Ω₁) Ω₁ (π_l ++ [PathElem.loan]) v_l P (.deref β) v_a π' →
      SharedSubtypeVT D Δ (Env.hctx Γ Ω₁) v_a τ_c →
      BC.Ty.ValidLifetimes Γ τ_c →
      Ω₁.FreshLoan ℓ' →
      EnvWrite Ω₁ π' (.shrLoan false ℓ' (some β) v_a) Ω' →
      v = .shrBorrow ℓ' β τ_c (some β) τ_c →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-SharedBorrow-Loan: borrow a sub-value of an existing shared loan. The reached
      value is wrapped in a fresh hidden shared loan `ℓ'`, which the new borrow points
      to. -/
  | shrBorrowLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx}
      {Γ Ω rv v Ω' Ω₁ p v_l v_a τ_c π π' α β ℓ ℓ' P},
      rv = .shrBorrow (p ++ P) →
      EnlargeCyclicSets Γ Ω Ω₁ →
      Place Γ Ω₁ p .noShrDeref (.shrLoan true ℓ (some α) v_l) π →
      LftLive Γ β →
      LftGe Γ α β →
      PlaceEval (Env.hctx Γ Ω₁) Ω₁ (π ++ [PathElem.loan]) v_l P (.deref β) v_a π' →
      SharedSubtypeVT D Δ (Env.hctx Γ Ω₁) v_a τ_c →
      BC.Ty.ValidLifetimes Γ τ_c →
      Ω₁.FreshLoan ℓ' →
      EnvWrite Ω₁ π' (.shrLoan false ℓ' (some β) v_a) Ω' →
      v = .shrBorrow ℓ' β τ_c (some β) τ_c →
      EvalRv D Δ Γ Ω rv v Ω'
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx}
      {Γ Ω rv v Ω' p v_c τ_p τ_f π ℓ} {α β : Lifetime},
      rv = .resBorrow p →
      Place Γ Ω p .mut v_c π →
      Ω.FreshLoan ℓ →
      LftLive Γ α → LftLive Γ β → BC.LftLe Γ (some α) (some β) →
      BC.Compat D τ_p v_c.toBC → BC.Compat D τ_p τ_f →
      τ_p.ValidLifetimes Γ → τ_f.ValidLifetimes Γ →
      EnvWrite Ω π (.resLoan true ℓ α (some α) τ_p v_c true β (some β) τ_f []) Ω' →
      v = .resBorrow true ℓ α α τ_p [] β (some β) τ_f τ_f →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-BoolNot (computes the negated boolean value via `bool_neg`) -/
  | boolNot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω' o b}
      {q : Option (SymbolicId × Bool)},
      rv = .unOp .not o →
      EvalOp D Δ Γ Ω o (.lit q ⟨false, .bool b⟩) Ω' →
      (Value.lit q ⟨false, .bool b⟩).toBC = .lit .bool →
      v = .lit none ⟨false, BC.Literal.boolNeg b⟩ →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-BinOp-Arith (computes the result via `arith`, defined on non-transparent
      literals; `arith_abort` on non-transparent literals is `arith_abort` on the
      underlying literals) -/
  | binOpArith : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω₂ o₁ o₂ Ω₁}
      {«⊙_arith» : BC.ArithOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width}
      {q₀ q₁ : Option (SymbolicId × Bool)},
      rv = .binOp (.arith «⊙_arith») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .int τ_int n⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .int τ_int n⟩).toBC = .lit (.int τ_int) →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .int τ_int m⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .int τ_int m⟩).toBC = .lit (.int τ_int) →
      ¬ BC.Literal.arithAbort «⊙_arith» τ_int n m →
      v = .lit none ⟨false, BC.Literal.arith «⊙_arith» τ_int n m⟩ →
      EvalRv D Δ Γ Ω rv v Ω₂
  /-- Rv-BinOp-Cmp (computes the result via `cmp`, defined on non-transparent
      literals) -/
  | binOpCmp : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω₂ o₁ o₂ Ω₁}
      {«⊙_cmp» : BC.CmpOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width}
      {q₀ q₁ : Option (SymbolicId × Bool)},
      rv = .binOp (.cmp «⊙_cmp») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .int τ_int n⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .int τ_int n⟩).toBC = .lit (.int τ_int) →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .int τ_int m⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .int τ_int m⟩).toBC = .lit (.int τ_int) →
      v = .lit none ⟨false, BC.Literal.cmp «⊙_cmp» τ_int n m⟩ →
      EvalRv D Δ Γ Ω rv v Ω₂
  /-- Rv-BinOp-BoolCmp (computes the result via `cmp`, defined on non-transparent
      literals) -/
  | binOpBoolCmp : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω₂ o₁ o₂ Ω₁}
      {«⊙_cmp» : BC.CmpOp} {b b' : Bool}
      {q₀ q₁ : Option (SymbolicId × Bool)},
      rv = .binOp (.cmp «⊙_cmp») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .bool b⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .bool b⟩).toBC = .lit .bool →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .bool b'⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .bool b'⟩).toBC = .lit .bool →
      v = .lit none ⟨false, BC.Literal.cmpBool «⊙_cmp» b b'⟩ →
      EvalRv D Δ Γ Ω rv v Ω₂
  /-- Rv-IntNot (computes the result via `not`, defined on non-transparent
      literals) -/
  | intNot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω' o}
      {τ_int : BC.IntTy} {n : BitVec τ_int.width} {q : Option (SymbolicId × Bool)},
      rv = .unOp .not o →
      EvalOp D Δ Γ Ω o (.lit q ⟨false, .int τ_int n⟩) Ω' →
      (Value.lit q ⟨false, .int τ_int n⟩).toBC = .lit (.int τ_int) →
      v = .lit none ⟨false, BC.Literal.intNot τ_int n⟩ →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-IntNeg (computes the result via `neg`, defined on non-transparent
      literals) -/
  | intNeg : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω' o}
      {τ_int : BC.IntTy} {n : BitVec τ_int.width} {q : Option (SymbolicId × Bool)},
      rv = .unOp .neg o →
      EvalOp D Δ Γ Ω o (.lit q ⟨false, .int τ_int n⟩) Ω' →
      (Value.lit q ⟨false, .int τ_int n⟩).toBC = .lit (.int τ_int) →
      τ_int.signed →
      v = .lit none ⟨false, BC.Literal.neg τ_int n⟩ →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-BinOp-Bit (computes the result via `bit`, defined on non-transparent
      literals) -/
  | binOpBit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω₂ o₁ o₂ Ω₁}
      {«⊙_bit» : BC.BitOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width}
      {q₀ q₁ : Option (SymbolicId × Bool)},
      rv = .binOp (.bit «⊙_bit») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .int τ_int n⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .int τ_int n⟩).toBC = .lit (.int τ_int) →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .int τ_int m⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .int τ_int m⟩).toBC = .lit (.int τ_int) →
      v = .lit none ⟨false, BC.Literal.bit «⊙_bit» τ_int n m⟩ →
      EvalRv D Δ Γ Ω rv v Ω₂
  /-- Rv-BinOp-BoolBit (computes the result via `bit`, defined on
      non-transparent literals) -/
  | binOpBoolBit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω₂ o₁ o₂ Ω₁}
      {«⊙_bit» : BC.BitOp} {b b' : Bool}
      {q₀ q₁ : Option (SymbolicId × Bool)},
      rv = .binOp (.bit «⊙_bit») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .bool b⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .bool b⟩).toBC = .lit .bool →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .bool b'⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .bool b'⟩).toBC = .lit .bool →
      v = .lit none ⟨false, BC.Literal.bitBool «⊙_bit» b b'⟩ →
      EvalRv D Δ Γ Ω rv v Ω₂
  /-- Rv-BinOp-Shift (computes the result via `shift`, defined on
      non-transparent literals) -/
  | binOpShift : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω₂ o₁ o₂ Ω₁}
      {«⊙_shift» : BC.ShiftOp} {τ_int τ'_int : BC.IntTy}
      {n : BitVec τ_int.width} {m : BitVec τ'_int.width}
      {q₀ q₁ : Option (SymbolicId × Bool)},
      rv = .binOp (.shift «⊙_shift») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .int τ_int n⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .int τ_int n⟩).toBC = .lit (.int τ_int) →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .int τ'_int m⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .int τ'_int m⟩).toBC = .lit (.int τ'_int) →
      v = .lit none ⟨false, BC.Literal.shift «⊙_shift» τ_int n τ'_int m⟩ →
      EvalRv D Δ Γ Ω rv v Ω₂
  /-- Rv-IntCast (computes the result via `cast`, defined on non-transparent
      literals) -/
  | intCast : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω' o}
      {τ_int τ'_int : BC.IntTy} {n : BitVec τ'_int.width} {q : Option (SymbolicId × Bool)},
      rv = .cast o τ_int →
      EvalOp D Δ Γ Ω o (.lit q ⟨false, .int τ'_int n⟩) Ω' →
      (Value.lit q ⟨false, .int τ'_int n⟩).toBC = .lit (.int τ'_int) →
      v = .lit none ⟨false, BC.Literal.cast τ_int τ'_int n⟩ →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-BoolCast (computes the result via `cast`, defined on non-transparent
      literals) -/
  | boolCast : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω' o}
      {τ_int : BC.IntTy} {b : Bool} {q : Option (SymbolicId × Bool)},
      rv = .cast o τ_int →
      EvalOp D Δ Γ Ω o (.lit q ⟨false, .bool b⟩) Ω' →
      (Value.lit q ⟨false, .bool b⟩).toBC = .lit .bool →
      v = .lit none ⟨false, BC.Literal.castBool τ_int b⟩ →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-New -/
  | new : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv v Ω' o v_inner},
      rv = .new o →
      EvalOp D Δ Γ Ω o v_inner Ω' →
      v = .box v_inner →
      EvalRv D Δ Γ Ω rv v Ω'
  /-- Rv-FnPtr: as in BC, the binder of the pointer type is opened with fresh
      lifetimes `βs`, the lifetime arguments `κs`, opened, must be live, and the
      forget clauses are checked assuming the constraints recorded in the
      pointer type. The function pointer records the function, its type
      instantiation and its visible type (also pinned as its initial visible
      type), but not the lifetime arguments. As in BC's `Rv-FnPtr`, the opened
      lifetime arguments are seen as optional free lifetimes
      (`BC.LftVar.openFreeList`, `BC.LftVar.openFree`), which is exact, and the
      opened constraints are the coercion (`BC.LftOptConstraint.toVar`) of
      constraints `C_o` between optional free lifetimes, with which `Γ` is
      extended (coercion artefact `open(βs, C) = ↑C_o` of the ⚠ Convention),
      which does not restrict the rule. -/
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω rv v Ω'} {f : String}
      {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Ty}
      {βs : List Lifetime} {τ_fn : BC.Ty} {C : List BC.LftVarConstraint}
      {C_o : List BC.LftOptConstraint} {τs' : List BC.Ty} {τ' : BC.Ty},
      rv = .fnPtr f n κs τs →
      D.HasFunDecl f f_d →
      κs.length = f_d.lifetimes.length →
      τs.length = f_d.typeVars.length →
      BC.Fresh n βs (Γ.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Tys.lifetimes τs) →
      τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs →
      τ_fn = .fnPtr n C τs' τ' →
      (∀ κ ∈ κs, BC.LftLiveOpt (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κ)) →
      BC.LftVarConstraint.open (βs.map some) 0 C = C_o.map BC.LftOptConstraint.toVar →
      Γ' = Γ.extend βs C_o →
      (∀ τ_j ∈ τs, BC.Ty.LiveLifetimes Γ τ_j) →
      (∀ τ_j ∈ τs, BC.Ty.WellFormed D Δ.toBC τ_j) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.varIsMove j = true →
        τ_j.Moveable D Δ.toBC) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.varIsCopy j = true →
        BC.Copyable D Δ.toBC τ_j) →
      (∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
        BC.Forgettable D Δ.toBC Γ' ∅ false τ_j) →
      (∀ τ_j ∈ τs, τ_j.symbolicIds = ∅) →
      v = .fnPtr f τs τ_fn τ_fn →
      Ω' = Ω →
      EvalRv D Δ Γ Ω rv v Ω'

/-- `𝒟, Δ, Γ, Ω ⊢ rv ⇓ abort`: the second conclusion form of rvalue evaluation,
    which gives back `abort`. -/
@[rules_ext EvalRv "Rv" 8, typst "jevalabort" [true, true, true, true, true]]
inductive EvalRvAbort : BC.DeclCtx → TyVarCtx → LftCtx → Env → Rvalue → Prop where
  /-- Rv-BinOp-Abort (`arith_abort` is defined on non-transparent literals, through
      `arith_abort` on the underlying literals) -/
  | binOpAbort : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ω rv o₁ o₂ Ω₁ Ω₂}
      {«⊙_arith» : BC.ArithOp} {τ_int : BC.IntTy} {n m : BitVec τ_int.width}
      {q₀ q₁ : Option (SymbolicId × Bool)},
      rv = .binOp (.arith «⊙_arith») o₁ o₂ →
      EvalOp D Δ Γ Ω o₁ (.lit q₀ ⟨false, .int τ_int n⟩) Ω₁ →
      (Value.lit q₀ ⟨false, .int τ_int n⟩).toBC = .lit (.int τ_int) →
      EvalOp D Δ Γ Ω₁ o₂ (.lit q₁ ⟨false, .int τ_int m⟩) Ω₂ →
      (Value.lit q₁ ⟨false, .int τ_int m⟩).toBC = .lit (.int τ_int) →
      BC.Literal.arithAbort «⊙_arith» τ_int n m →
      EvalRvAbort D Δ Γ Ω rv

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Moveable.lit
attribute [docRule "Var"] Moveable.var
attribute [docRule "Tuple"] Moveable.tuple
attribute [docRule "Adt"] Moveable.adt
attribute [docRule "Variants"] Moveable.variants
attribute [docRule "MutableBorrow"] Moveable.mutBorrow
attribute [docRule "DeadMutableBorrow"] Moveable.deadMutBorrow
attribute [docRule "CyclicMutableBorrow"] Moveable.cyclicMutBorrow
attribute [docRule "PinnedMutableBorrow"] Moveable.pinnedMutBorrow
attribute [docRule "SharedBorrow"] Moveable.shrBorrow
attribute [docRule "DeadSharedBorrow"] Moveable.deadShrBorrow
attribute [docRule "ReservedBorrow"] Moveable.resBorrow
attribute [docRule "ActivatedReservedBorrow"] Moveable.activatedResBorrow
attribute [docRule "CyclicReservedBorrow"] Moveable.cyclicResBorrow
attribute [docRule "ActivatedReservedLoan"] Moveable.activatedResLoan
attribute [docRule "Box"] Moveable.box
attribute [docRule "Bottom"] Moveable.bot
attribute [docRule "FakeMutableLoan"] Moveable.fakeMutLoan
attribute [docRule "CyclicMutableLoan"] Moveable.cyclicMutLoan
attribute [docRule "SharedLoan"] Moveable.shrLoan
attribute [docRule "IfThenElse"] Moveable.ifThenElse
attribute [docRule "FnPtr"] Moveable.fnPtr
attribute [docRule "Var"] Copy.var
attribute [docRule "Literal"] Copy.lit
attribute [docRule "Literal-Value"] Copy.literalValue
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"] Copy.tuple
attribute [docRule "Adt"] Copy.adt
attribute [docRule "Adt-Variants"] Copy.adtVariants
attribute [docRule "Variants-Skip"] Copy.variantsSkip
attribute [docRule "SharedLoan"] Copy.shrLoan
attribute [docRule "VirtualMutableLoan-Skip"] Copy.virtualMutLoanSkip
attribute [docRule "FakeMutableLoan-Skip"] Copy.fakeMutLoanSkip
attribute [docRule "ActivatedReservedBorrow-Skip"] Copy.activatedResBorrowSkip
attribute [docRule "ActivatedReservedLoan-Skip"] Copy.activatedResLoanSkip
attribute [docRule "Bottom-Skip"] Copy.botSkip
attribute [docRule "DeadMutableBorrow-Skip"] Copy.deadMutBorrowSkip
attribute [docRule "DeadSharedBorrow-Skip"] Copy.deadShrBorrowSkip
attribute [docRule "Symbolic-Elim"] Copy.symbolicElim
attribute [docRule "IfThenElse-Skip"] Copy.ifThenElseSkip
attribute [docRule "IfThenElse"] Copy.ifThenElse
attribute [docRule "FnPtr"] Copy.fnPtr
attribute [docRule "Move"] EvalOp.move
attribute [docRule "Copy"] EvalOp.copy
attribute [docRule "Literal"] EvalOp.lit
attribute [docRule "Literal-Value"] EvalOp.literalValue
attribute [docRule "Tuple"] EvalOp.tuple
attribute [docRule "Cons"] EvalOp.cons
attribute [docRule "Op"] EvalRv.op
attribute [docRule "MutableBorrow"] EvalRv.mutBorrow
attribute [docRule "SharedBorrow-Fresh"] EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"] EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"] EvalRv.shrBorrowLoan
attribute [docRule "ReservedBorrow"] EvalRv.resBorrow
attribute [docRule "BoolNot"] EvalRv.boolNot
attribute [docRule "BinOp-Arith"] EvalRv.binOpArith
attribute [docRule "BinOp-Cmp"] EvalRv.binOpCmp
attribute [docRule "BinOp-BoolCmp"] EvalRv.binOpBoolCmp
attribute [docRule "IntNot"] EvalRv.intNot
attribute [docRule "IntNeg"] EvalRv.intNeg
attribute [docRule "BinOp-Bit"] EvalRv.binOpBit
attribute [docRule "BinOp-BoolBit"] EvalRv.binOpBoolBit
attribute [docRule "BinOp-Shift"] EvalRv.binOpShift
attribute [docRule "IntCast"] EvalRv.intCast
attribute [docRule "BoolCast"] EvalRv.boolCast
attribute [docRule "New"] EvalRv.new
attribute [docRule "FnPtr"] EvalRv.fnPtr
attribute [docRule "BinOp-Abort"] EvalRvAbort.binOpAbort

end BorrowCheck.LLBCA

end
