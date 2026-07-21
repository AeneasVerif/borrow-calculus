/-
  BorrowCheck.LLBCA.Proofs.Sim.Invariant — Auxiliary definitions for the LLBC^α ⇔ BC simulation.

  These formalize the invariant used to relate an LLBC^α state to a BC (Borrow Calculus) state.
  The core specification (`Env.WellFormed`) and the shapes below follow the user's hand-written
  specification for the simulation.

  ⚠ INFERRED / TO CONFIRM: the user supplied only the mutable-borrow case of `WellTyped`, and
  described `LftCtx.WellFormed`, `relatedMutb`, `Value.AllLive`, `Env.AllLive`, and
  `Env.WellFormed` informally. The non-mutable-borrow cases of `WellTyped` and a few small
  representation choices (documented inline) are the mechanizer's best-effort reading and should
  be confirmed on review.
-/
import BorrowCheck.LLBCA.EvalRvalue
import BorrowCheck.LLBCA.Typing
import BorrowCheck.LLBCA.Compatibility
import BorrowCheck.LLBCA.Proofs.Path
import BorrowCheck.BC.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLe Path)

/-! ### Lifetime-context well-formedness -/

/-- `LftCtx.WellFormed Γ`: the frozen lifetimes are a subset of the live ones, and the live set
    is closed under outliving (`Γ ⊢ α`, `Γ ⊢ α ≤ β` ⇒ `Γ ⊢ β`). In particular, renaming the
    variables gives the rvalue-rule form `Γ ⊢ β`, `Γ ⊢ α ≥ β` ⇒ `Γ ⊢ α`. -/
def LftCtxWellFormed (Γ : LftCtx) : Prop :=
  Γ.frozen ⊆ Γ.live ∧ (∀ α β : Lifetime, LftLive Γ α → LftLe Γ α β → LftLive Γ β)

/-- If `β` is live and `α` outlives `β`, then `α` is live. -/
theorem LftCtxWellFormed.live_of_ge {Γ : LftCtx} (hwf : LftCtxWellFormed Γ)
    {α β : Lifetime} (hβ : LftLive Γ β) (hαβ : BorrowCheck.BC.LftGe Γ α β) :
    LftLive Γ α :=
  hwf.2 β α hβ hαβ

/-! ### Liveness of the lifetimes occurring in values

`AllLive` walks a value (both promised and current types), requiring every lifetime it mentions
to be live. Lifetimes buried in *bottom* types are ignored (they do not count). -/

/-- Every lifetime occurring in a BC type is live under `Γ` (bottom types are ignored). -/
def BCValueAllLive (Γ : LftCtx) : BC.Value → Prop
  | .lit _ => True
  | .pair a b => BCValueAllLive Γ a ∧ BCValueAllLive Γ b
  | .mutBorrow α τ_p τ_c => LftLive Γ α ∧ BCValueAllLive Γ τ_p ∧ BCValueAllLive Γ τ_c
  | .shrBorrow α τ => LftLive Γ α ∧ BCValueAllLive Γ τ
  | .mutLoan α τ => LftLive Γ α ∧ BCValueAllLive Γ τ
  | .shrLoan α τ => LftLive Γ α ∧ BCValueAllLive Γ τ
  | .box τ => BCValueAllLive Γ τ
  | .bot _ => True

/-- Every lifetime occurring in an LLBC^α value is live under `Γ` (bottom types are ignored). -/
def Value.AllLive (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .pair v₁ v₂ => Value.AllLive Γ v₁ ∧ Value.AllLive Γ v₂
  | .mutLoan _ α τ => LftLive Γ α ∧ BCValueAllLive Γ τ
  | .mutBorrow _ α τ_p v_cur => LftLive Γ α ∧ BCValueAllLive Γ τ_p ∧ Value.AllLive Γ v_cur
  | .virtualMutLoan α v τ => LftLive Γ α ∧ Value.AllLive Γ v ∧ BCValueAllLive Γ τ
  | .shrLoan _ α v => LftLive Γ α ∧ Value.AllLive Γ v
  | .shrBorrow _ _ α τ => LftLive Γ α ∧ BCValueAllLive Γ τ
  | .box v => Value.AllLive Γ v
  | .bot none _ => True
  | .bot (some v) _ => Value.AllLive Γ v

/-- Every binding value in the environment satisfies `Value.AllLive`. -/
def Env.AllLive (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, Value.AllLive Γ p.2

/-! ### Relation between a mutable loan and its mutable borrow -/

/-- `relatedMutb Γ α τ β τ_p τ_c`: the promise type `τ_p` is a subtype of the loan type `τ`,
    the current type `τ_c` is compatible with `τ_p`, the borrow lifetime `β` is shorter than the
    loan lifetime `α` (`Γ ⊢ β ≤ α`), and `β` is live. -/
def relatedMutb (Γ : LftCtx) (α : Lifetime) (τ : BC.Value) (β : Lifetime) (τ_p τ_c : BC.Value) :
    Prop :=
  BC.Subtype Γ τ_p τ ∧ BC.Compat τ_c τ_p ∧ LftLe Γ β α ∧ LftLive Γ β

/-! ### Value shared-subtyping against a BC type -/

/-- `Γ ⊢ v ≤ˢ τ`: the LLBC^α value `v` shared-subtypes the BC type `τ` (convert `v` and use
    BC shared subtyping). -/
def SharedSubtypeVT (Γ : LftCtx) (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ_v : BC.Value, ToBC v τ_v ∧ BC.SharedSubtype Γ τ_v τ


/-! ### Well-typedness of a value

`WellTyped Γ v` walks a value checking internal consistency. The mutable-borrow case (given by
the user) requires the current value to have a type compatible with the promise type. The other
cases are structural (INFERRED — see the file header). Shared loan/borrow *consistency* is
handled by `Env.WellFormed`, not here. -/
inductive WellTyped (Γ : LftCtx) : Value → Prop where
  | lit : ∀ {v : Value} {lv : Literal}, v = .lit lv → WellTyped Γ v
  | pair : ∀ {v v₁ v₂ : Value}, v = .pair v₁ v₂ → WellTyped Γ v₁ → WellTyped Γ v₂ → WellTyped Γ v
  | mutLoan : ∀ {v : Value} {ℓ : LoanId} {α : Lifetime} {τ : BC.Value},
      v = .mutLoan ℓ α τ → WellTyped Γ v
  /-- The interesting case: `Γ ⊢ v_cur ≤ τ_c` and `τ_c ~ τ_p`. -/
  | mutBorrow : ∀ {v v_cur : Value} {ℓ : LoanId} {α : Lifetime} {τ_p τ_c : BC.Value},
      v = .mutBorrow ℓ α τ_p v_cur →
      HasType Γ v_cur τ_c →
      BC.Compat τ_c τ_p →
      WellTyped Γ v_cur →
      WellTyped Γ v
  | virtualMutLoan : ∀ {v v_inner : Value} {α : Lifetime} {τ : BC.Value},
      v = .virtualMutLoan α v_inner τ →
      WellTyped Γ v_inner →
      WellTyped Γ v
  | shrLoan : ∀ {v v_inner : Value} {ℓ : LoanId} {α : Lifetime},
      v = .shrLoan ℓ α v_inner → WellTyped Γ v_inner → WellTyped Γ v
  | shrBorrow : ∀ {v : Value} {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ P α τ → WellTyped Γ v
  | box : ∀ {v v_inner : Value}, v = .box v_inner → WellTyped Γ v_inner → WellTyped Γ v
  | bot : ∀ {v : Value} {v_inner : Option Value} {τ : BC.Value},
      v = .bot v_inner τ → (∀ w ∈ v_inner, WellTyped Γ w) → WellTyped Γ v

/-! ### Environment well-formedness (the simulation invariant)

`Env.WellFormed Γ Ω` bundles all state invariants. Loans/borrows are located by reading the
environment at a path (`EnvRead Ω π (…)`); two such paths being *disjoint* (`Path.Disjoint`)
means the loan and borrow occupy distinct, non-nested locations. -/

/-- Interpret a place projection as a path projection, so a shared borrow's stored projection
    can be followed into the shared loan's value via `Read`. (INFERRED modeling of the
    reference's informal `v[proj]`.) -/
def projToPathElem : BC.Proj → BC.PathElem
  | .deref => .deref
  | .fst => .fst
  | .snd => .snd

structure Env.WellFormed (Γ : LftCtx) (Ω : Env) : Prop where
  /-- The lifetime context is well-formed. -/
  lftWf : LftCtxWellFormed Γ
  /-- Every binding value is well-typed. -/
  bindingsWt : ∀ p ∈ Ω.bindings, WellTyped Γ p.2
  /-- Every mutable loan has a matching, disjoint mutable borrow (`relatedMutb`). -/
  mlToMb : ∀ {π_l : Path} {ℓ : LoanId} {α : Lifetime} {τ : BC.Value},
      EnvRead Ω π_l (.mutLoan ℓ α τ) →
      ∃ (π_b : Path) (β : Lifetime) (τ_p : BC.Value) (v_cur : Value) (τ_c : BC.Value),
        EnvRead Ω π_b (.mutBorrow ℓ β τ_p v_cur) ∧ ToBC v_cur τ_c ∧
        BC.Path.Disjoint π_l π_b ∧ relatedMutb Γ α τ β τ_p τ_c
  /-- Every mutable borrow has a matching, disjoint mutable loan (`relatedMutb`). -/
  mbToMl : ∀ {π_b : Path} {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value} {v_cur : Value},
      EnvRead Ω π_b (.mutBorrow ℓ β τ_p v_cur) →
      ∃ (π_l : Path) (α : Lifetime) (τ τ_c : BC.Value),
        EnvRead Ω π_l (.mutLoan ℓ α τ) ∧ ToBC v_cur τ_c ∧
        BC.Path.Disjoint π_l π_b ∧ relatedMutb Γ α τ β τ_p τ_c
  /-- For every mutable borrow, the promise type is compatible with the current type. -/
  borrowPromiseCompat : ∀ {π : Path} {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value} {v_cur : Value},
      EnvRead Ω π (.mutBorrow ℓ β τ_p v_cur) →
      ∃ τ_c : BC.Value, ToBC v_cur τ_c ∧ BC.Compat τ_p τ_c
  /-- All lifetimes used in the environment are live. -/
  allLive : Env.AllLive Γ Ω
  /-- Mutable loans are unique per loan id. -/
  mlUnique : ∀ {π π' : Path} {ℓ : LoanId} {α α' : Lifetime} {τ τ' : BC.Value},
      EnvRead Ω π (.mutLoan ℓ α τ) → EnvRead Ω π' (.mutLoan ℓ α' τ') → π' = π
  /-- Mutable borrows are unique per loan id. -/
  mbUnique : ∀ {π π' : Path} {ℓ : LoanId} {β β' : Lifetime} {τ_p τ_p' : BC.Value} {v v' : Value},
      EnvRead Ω π (.mutBorrow ℓ β τ_p v) → EnvRead Ω π' (.mutBorrow ℓ β' τ_p' v') → π' = π
  /-- Every shared borrow has a corresponding, disjoint shared loan; following the borrow's
      projection into the loan value yields a value that shared-subtypes the borrow's type. -/
  sbToSl : ∀ {π_b : Path} {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ_b : BC.Value},
      EnvRead Ω π_b (.shrBorrow ℓ P α τ_b) →
      ∃ (π_l : Path) (β : Lifetime) (v_l v' : Value),
        EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧ BC.Path.Disjoint π_l π_b ∧
        LftLe Γ α β ∧ Read v_l (P.map projToPathElem) v' ∧ SharedSubtypeVT Γ v' τ_b

/-- Persistent anonymous bindings must be droppable. Held tuple intermediates are represented by
    a separate prefix and are intentionally excluded from this predicate. -/
def Env.AnonDroppable (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {b : TypedBinder} {v : Value}, (b, v) ∈ Ω.bindings → b.binder = .anon →
    ∃ τ : BC.Value, HasType Γ v (.bot τ)

/-- Every reachable virtual mutable loan contains a value of its announced type under the killed
    loan lifetime. Operational place evaluation is opaque to VML, so operational writes preserve
    this predicate without needing a typing premise on the raw `Write` rule. -/
def Env.VmlTyped (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π : Path} {α : Lifetime} {v : Value} {τ : BC.Value},
    EnvRead Ω π (.virtualMutLoan α v τ) → HasType (Γ.kill α) v τ

/-- Full simulation invariant. `held` is a distinguished prefix of intermediate operand results;
    only anonymous bindings in the persistent base `Ω` must be droppable. -/
def Env.SimInvariant (Γ : LftCtx) (held : List Value) (Ω : Env) : Prop :=
  Env.WellFormed Γ (Env.consAnonList held Ω) ∧
  Env.VmlTyped Γ (Env.consAnonList held Ω) ∧
  Env.AnonDroppable Γ Ω

/-! ### Well-formedness of a value paired with an environment

`(v, Ω)` is well-formed iff the environment extended with an anonymous binding `_ ↦ v` is
well-formed (`Env.consAnon`, defined in `Env.lean`). The anonymous binder's type annotation is
immaterial to `Env.WellFormed` (whose conditions read binding *values*, not their annotations). -/

/-- `Γ ⊢ wellFormed (v, Ω)`. -/
def WellFormedVal (Γ : LftCtx) (v : Value) (Ω : Env) : Prop :=
  Env.WellFormed Γ (Env.consAnon v Ω)

end BorrowCheck.LLBCA
