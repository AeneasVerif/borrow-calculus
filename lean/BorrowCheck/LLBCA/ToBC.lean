/-
  BorrowCheck.LLBCA.ToBC — Conversion from LLBC^α values to BC types
-/
module

public import BorrowCheck.LLBCA.Env
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Deterministic conversion of an LLBC^α value to its BC type.

    The function is total, the `ToBC` judgement is not: `ToBc-Adt` requires
    `cons = false` and `ToBc-Cons` requires `n? = some n`, so
    `Adt T ∅ true (α?⃗) (τ⃗) (υ⃗)` — a value flagged as a constructor application
    but recording no constructor index — has no `ToBC` rule while `toBC` still
    answers `Adt T (α?⃗) (τ⃗)`. That case is unreachable: `Value.WellFormed`
    (`LLBCA/Proofs/WellFormed.lean`) requires `∃ n, n? = some n` of *every* ADT
    value, so no well-formed value takes it. -/
def Value.toBC : Value → BC.Value
  | .lit lv => lv.toType
  | .var name _ => .var name
  | .tuple vs => .tuple (vs.map Value.toBC)
  | .mutLoan true _ _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .mutLoan false _ _ _ τ_f τs => latestFuture τ_f τs
  | .mutBorrow _ _ α τ_p v_c => .mutBorrow α τ_p v_c.toBC
  | .deadMutBorrow α τ_p τ_c _ => .mutBorrow α τ_p τ_c
  | .cyclicMutLoan true _ α τ_f τs => .mutLoan α (latestFuture τ_f τs)
  | .cyclicMutLoan false _ _ τ_f τs => latestFuture τ_f τs
  | .cyclicMutBorrow _ β τ_p τ_c _ => .mutBorrow β τ_p τ_c
  | .virtualMutLoan _ α _ τ_f τs => .mutLoan (some α) (latestFuture τ_f τs)
  | .fakeMutLoan α v => .mutLoan α v.toBC
  | .shrLoan true _ α v => .shrLoan α v.toBC
  | .shrLoan false _ _ v => v.toBC
  | .shrBorrow _ _ _ _ α τ => .shrBorrow α τ
  | .deadShrBorrow α τ _ => .shrBorrow α τ
  | .box v => .box v.toBC
  -- `cons = true`: the constructor application over the converted fields;
  -- otherwise: the folded ADT at its type arguments.
  | .adt T (some n) true αs τs vs =>
      .cons T n αs τs (vs.map Value.toBC)
  | .adt T _ _ αs τs _ => .adt T αs τs
  | .bot _ τ => .bot τ

/-- Convert a binding list: anonymous bindings are discarded and named values are converted. -/
def bindingsToBC (bindings : List (TypedBinder × Value)) : List (String × BC.Value) :=
  bindings.filterMap fun (b, v) =>
    match b.binder with
    | .named x => some (x, v.toBC)
    | .anon => none

/-- Exact conversion of an LLBC^α environment: the bindings of the *current
    frame* only, so BC never sees anything beyond the first `Frame`.
    Typed-binder annotations are ignored.

    See `doc/Proofs/llbca.typ` (§ Conversion from LLBC^α to BC). -/
@[typst "envtobc" [false]]
def Env.toBC (Ω : Env) : BC.Env :=
  ⟨bindingsToBC Ω.curFrame.bindings⟩

/-- Conversion judgement: `⊢ v ⇝ τ`
    Converts an LLBC^α value to its corresponding BC type. -/
@[rules "Conversion to BC", "ToBc", typst "jtobc" [true, true]]
inductive ToBC : Value → BC.Value → Prop where
  | lit : ∀ {v : Value} {τ : BC.Value} {lv : BC.Literal.Val},
      v = .lit lv →
      τ = lv.toType →
      ToBC v τ
  | var : ∀ {v : Value} {τ : BC.Value} {name : String}
      {v_inner : Value},
      v = .var name v_inner →
      τ = .var name →
      ToBC v τ
  | tuple : ∀ {v : Value} {τ : BC.Value}
      {vs : List Value} {τs : List BC.Value},
      v = .tuple vs →
      τ = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length),
        ToBC vs[i] τs[i]) →
      ToBC v τ
  /-- ToBc-MutLoan-Visible -/
  | mutLoanVisible : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan true ℓ α₀ α τ_f τ_seq →
      τ = .mutLoan α (latestFuture τ_f τ_seq) →
      ToBC v τ
  /-- ToBc-MutLoan-Hidden: a hidden loan is invisible to BC, which sees only its
      future view. `Value.WellFormed` forces such a loan's current lifetime to be
      dead, so hidden loans occur only during reorganization. -/
  | mutLoanHidden : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α₀ α : Lifetime} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan false ℓ α₀ α τ_f τ_seq →
      τ = latestFuture τ_f τ_seq →
      ToBC v τ
  | mutBorrow : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v_c : Value} {τ_c : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      ToBC v_c τ_c →
      τ = .mutBorrow α τ_p τ_c →
      ToBC v τ
  | adt : ∀ {v : Value} {τ : BC.Value} {T : String} {n? : Option Nat}
      {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value},
      v = .adt T n? false αs τs vs →
      τ = .adt T αs τs →
      ToBC v τ
  | cons : ∀ {v : Value} {τ : BC.Value} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {τs : List BC.Value}
      {vs : List Value} {μs : List BC.Value},
      v = .adt T (some n) true αs τs vs →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), ToBC vs[k] μs[k]) →
      τ = .cons T n αs τs μs →
      ToBC v τ
  | deadMutBorrow : ∀ {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value} {v_inner : Option Value},
      v = .deadMutBorrow α τ_p τ_c v_inner →
      τ = .mutBorrow α τ_p τ_c →
      ToBC v τ
  | virtualMutLoan : ∀ {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime}
      {v_inner : Value} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      τ = .mutLoan (some α) (latestFuture τ_f τ_seq) →
      ToBC v τ
  /-- ToBc-CyclicMutLoan-Visible -/
  | cyclicMutLoanVisible : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α : Option Lifetime} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .cyclicMutLoan true ℓ α τ_f τ_seq →
      τ = .mutLoan α (latestFuture τ_f τ_seq) →
      ToBC v τ
  /-- ToBc-CyclicMutLoan-Hidden -/
  | cyclicMutLoanHidden : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α : Option Lifetime} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .cyclicMutLoan false ℓ α τ_f τ_seq →
      τ = latestFuture τ_f τ_seq →
      ToBC v τ
  /-- ToBc-CyclicMutBorrow: the borrow has ended, so BC sees a mutable borrow at
      its stored (always dead) lifetime, built from the *stored* types. The
      retained value `v_c` is hidden from BC, exactly as for a dead mutable
      borrow. -/
  | cyclicMutBorrow : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {β : Option Lifetime} {τ_p τ_c : BC.Value} {v_c : Value},
      v = .cyclicMutBorrow ℓ β τ_p τ_c v_c →
      τ = .mutBorrow β τ_p τ_c →
      ToBC v τ
  | fakeMutLoan : ∀ {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {v_inner : Value} {τ_inner : BC.Value},
      v = .fakeMutLoan α v_inner →
      ToBC v_inner τ_inner →
      τ = .mutLoan α τ_inner →
      ToBC v τ
  /-- ToBc-SharedLoan-Visible -/
  | shrLoanVisible : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α : Option Lifetime}
      {v_inner : Value} {τ_inner : BC.Value},
      v = .shrLoan true ℓ α v_inner →
      ToBC v_inner τ_inner →
      τ = .shrLoan α τ_inner →
      ToBC v τ
  /-- ToBc-SharedLoan-Hidden: BC does not see a hidden shared loan at all. -/
  | shrLoanHidden : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId}
      {α : Option Lifetime}
      {v_inner : Value} {τ_inner : BC.Value},
      v = .shrLoan false ℓ α v_inner →
      ToBC v_inner τ_inner →
      τ = τ_inner →
      ToBC v τ
  -- ToBc-SharedBorrow. The reference names the borrow's stored type plain `τ`, but that name
  -- is the judgement's result index here, so the stored type is named `τ_b`.
  | shrBorrow : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ_b : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ_b →
      τ = .shrBorrow α τ_b →
      ToBC v τ
  | deadShrBorrow : ∀ {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ_b : BC.Value} {v_inner : Option Value},
      v = .deadShrBorrow α τ_b v_inner →
      τ = .shrBorrow α τ_b →
      ToBC v τ
  | box : ∀ {v : Value} {τ : BC.Value} {v_inner : Value} {τ_inner : BC.Value},
      v = .box v_inner →
      ToBC v_inner τ_inner →
      τ = .box τ_inner →
      ToBC v τ
  | bot : ∀ {v : Value} {τ : BC.Value} {v_inner : Option Value} {τ_inner : BC.Value},
      v = .bot v_inner τ_inner →
      τ = .bot τ_inner →
      ToBC v τ

/-! ### DocGen annotations -/
attribute [docRule "Literal"] ToBC.lit
attribute [docRule "Var"] ToBC.var
attribute [docRule "Tuple"] ToBC.tuple
attribute [docRule "MutLoan-Visible"] ToBC.mutLoanVisible
attribute [docRule "MutLoan-Hidden"] ToBC.mutLoanHidden
attribute [docRule "MutBorrow"] ToBC.mutBorrow
attribute [docRule "DeadMutBorrow"] ToBC.deadMutBorrow
attribute [docRule "VirtualMutLoan"] ToBC.virtualMutLoan
attribute [docRule "CyclicMutLoan-Visible"] ToBC.cyclicMutLoanVisible
attribute [docRule "CyclicMutLoan-Hidden"] ToBC.cyclicMutLoanHidden
attribute [docRule "CyclicMutBorrow"] ToBC.cyclicMutBorrow
attribute [docRule "FakeMutableLoan"] ToBC.fakeMutLoan
attribute [docRule "SharedLoan-Visible"] ToBC.shrLoanVisible
attribute [docRule "SharedLoan-Hidden"] ToBC.shrLoanHidden
attribute [docRule "SharedBorrow"] ToBC.shrBorrow
attribute [docRule "DeadSharedBorrow"] ToBC.deadShrBorrow
attribute [docRule "Adt"] ToBC.adt
attribute [docRule "Cons"] ToBC.cons
attribute [docRule "Box"] ToBC.box
attribute [docRule "Bottom"] ToBC.bot

end BorrowCheck.LLBCA

end
