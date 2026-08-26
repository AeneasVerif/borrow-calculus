/-
  BorrowCheck.LLBCA.Proofs.Sim.Invariant — Auxiliary definitions for the LLBC^α ⇔ BC simulation.

  These formalize the invariant used to relate an LLBC^α state to a BC (Borrow Calculus) state.
  The core specification (`Env.WellFormed`) and the shapes below follow the user's hand-written
  specification for the simulation.

  Value-local consistency is expressed by `Value.WellFormed`; this file only
  retains cross-value and environment-level obligations.
-/
import BorrowCheck.LLBCA.EvalRvalue
import BorrowCheck.LLBCA.Proofs.Reorganization
import BorrowCheck.LLBCA.Typing
import BorrowCheck.LLBCA.Compatibility
import BorrowCheck.LLBCA.Proofs.WellFormed
import BorrowCheck.LLBCA.Proofs.Lifetime
import BorrowCheck.LLBCA.Proofs.HasNoVariable
import BorrowCheck.BC.Subtyping
import BorrowCheck.BC.DeclWellFormed

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLe Path)

/-! ### Relation between a mutable loan and its mutable borrow -/

/-- Cross-value relation between a mutable loan and its matching mutable borrow. -/
def relatedMutb (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (α_l₀ α_b₀ : Lifetime)
    (τ_f τ_p : BC.Value) : Prop :=
  α_l₀ = α_b₀ ∧ BC.Subtype D Δ.toBC Γ τ_p τ_f

/-- Every concrete mutable loan inside `v` satisfies its regular/shared future contracts. -/
def Value.MutLoanLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value},
    Read v Q (.mutLoan vis ℓ α₀ α τ_f τs) →
    BC.LftLe Γ (some α₀) (some α) ∧ subtypeSequence D Δ Γ τ_f τs

def Value.MutBorrowLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId} {α_b₀ : Lifetime}
    {α_b : Option Lifetime} {τ_p : BC.Value} {v_c : Value},
    Read v Q (.mutBorrow ℓ α_b₀ α_b τ_p v_c) →
    ∃ (π_l : BC.Path) (vis : Bool) (α_l₀ α_l : Lifetime)
      (τ_f : BC.Value) (τs : List BC.Value),
      EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) ∧
      relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p

def Value.SharedBorrowLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
    {τ : BC.Value},
    Read v Q (.shrBorrow ℓ P α₀ τ₀ α τ) →
    ∃ (π_l π' : BC.Path) (β : Option Lifetime) (v_l v' : Value),
      EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧
      BC.LftLe Γ (some α₀) β ∧
      PlaceEval Γ Ω (π_l ++ [BC.PathElem.loan])
        v_l P (.deref α₀) v' π' ∧
      SharedSubtypeVT D Δ Γ v' τ₀

/-- Deprecated compatibility predicate. VML typing is a direct consequence of
    `Value.WellFormed`; use `Value.WellFormed.vmlTyped` to query a reachable
    virtual mutable loan. -/
def Value.VmlTyped (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value) : Prop :=
  ∀ {P : BC.PathElems} {α₀ α : Lifetime} {w : Value}
    {τ_f : BC.Value} {τs : List BC.Value},
    Read v P (.virtualMutLoan α₀ α w τ_f τs) →
    HasType D Δ (Γ.kill (some α₀)) w τ_f

/-! ### Environment well-formedness (the simulation invariant)

`Env.WellFormed D Δ Γ Ω` contains structural cross-value obligations;
`Env.WellFormedAndLive D Δ Γ Ω` additionally carries lifetime-context
well-formedness and validity. Loans/borrows are located by reading the
environment at a path (`EnvRead Ω π (…)`); two such paths being *disjoint*
(`Path.Disjoint`) means the loan and borrow occupy distinct, non-nested
locations. -/

/-- Interpret a place projection as a path projection, so a shared borrow's stored projection
    can be followed into the shared loan's value via `Read`. (INFERRED modeling of the
    reference's informal `v[proj]`.) -/
def projToPathElem : BC.Proj → BC.PathElem
  | .deref => .deref
  | .field i => .field i

structure Env.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop where
  /-- Every type declaration of the declaration context is well formed. -/
  declsWf : D.WellFormed
  /-- Every concretization is a concrete BC type. -/
  tyVarsConcrete : ∀ {name : String} {τ : BC.Value},
    Δ.types name = some τ → τ.hasNoVariable
  /-- Every lifetime visible in a concretization is nonempty and frozen. -/
  tyVarsFrozen : ∀ {name : String} {τ : BC.Value},
    Δ.types name = some τ → τ.AllFrozen Γ
  /-- Copy constraints agree with their concretizations. -/
  tyVarsCopy : ∀ {name : String},
    TyVarCopy Δ name →
    ∃ τ, Δ.types name = some τ ∧ BC.Copyable BC.TyVarCtx.empty τ
  /-- Move constraints agree with their concretizations. -/
  tyVarsMove : ∀ {name : String},
    TyVarMove Δ name →
    ∃ τ, Δ.types name = some τ ∧ τ.isMoveable D BC.TyVarCtx.empty
  /-- Forget constraints agree under the frozen lifetime context: a constraint
      `a : Forget_inside` requires the concretization to be forgettable at the
      indirection level `inside`. -/
  tyVarsForget : ∀ {name : String} {inside : Bool},
    TyVarForget Δ name inside →
    ∃ τ, Δ.types name = some τ ∧
      BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly inside τ
  /-- Every binding value is well-formed. -/
  bindingsWf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ
  /-- Every mutable loan has a matching, disjoint mutable borrow (`relatedMutb`).
      The obligation is imposed on visible and hidden loans alike: hiding a loan
      only removes it from the BC view, it does not remove it from the LLBCα
      environment. -/
  mlToMb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {α_l₀ α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) →
      ∃ (π_b : Path) (α_b₀ : Lifetime) (α_b : Option Lifetime)
        (τ_p : BC.Value) (v_cur : Value),
        EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p v_cur) ∧
        BC.Path.Disjoint π_l π_b ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p
  /-- Every mutable borrow has a matching, disjoint mutable loan (`relatedMutb`). -/
  mbToMl : ∀ {π_b : Path} {ℓ : LoanId} {α_b₀ : Lifetime}
      {α_b : Option Lifetime} {τ_p : BC.Value} {v_cur : Value},
      EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p v_cur) →
      ∃ (π_l : Path) (vis : Bool) (α_l₀ α_l : Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) ∧
        BC.Path.Disjoint π_l π_b ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p
  /-- Mutable loans are unique per loan id, irrespective of visibility. -/
  mlUnique : ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs) →
      EnvRead Ω π' (.mutLoan vis' ℓ α'₀ α' τ'_f τs') → π' = π
  /-- Mutable borrows are unique per loan id. -/
  mbUnique : ∀ {π π' : Path} {ℓ : LoanId}
      {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
      {τ_p τ_p' : BC.Value} {v v' : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) →
      EnvRead Ω π' (.mutBorrow ℓ α'₀ α' τ_p' v') → π' = π
  /-- Shared loans are unique per loan id. Shared borrows themselves need not be unique. -/
  slUnique : ∀ {π π' : Path} {ℓ : LoanId}
      {α α' : Option Lifetime} {v v' : Value},
      EnvRead Ω π (.shrLoan ℓ α v) →
      EnvRead Ω π' (.shrLoan ℓ α' v') → π' = π
  /-- Every shared borrow has a corresponding shared loan; following the borrow's place
      projections into the loan value yields a value that shared-subtypes the borrow's type.
      The borrow may be nested inside its matching loan. Place evaluation is used here because
      it is insensitive to explicit retargeting wrappers such as shared loans and virtual
      bottoms. -/
  sbToSl : ∀ {π_b : Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π_b (.shrBorrow ℓ P α₀ τ₀ α τ) →
      ∃ (π_l π' : Path) (β : Option Lifetime) (v_l v' : Value),
        EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧ LftLe Γ (some α₀) β ∧
        PlaceEval Γ Ω (π_l ++ [BC.PathElem.loan])
          v_l P (.deref α₀) v' π' ∧
        SharedSubtypeVT D Δ Γ v' τ₀

/-- Environment well-formedness together with the lifetime validity assumptions
    required by execution and simulation proofs. -/
structure Env.WellFormedAndLive (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop extends Env.WellFormed D Δ Γ Ω where
  /-- The lifetime context is well-formed. -/
  lftWf : LftCtxWellFormed Γ
  /-- All lifetimes stored in the environment are valid. -/
  allLive : Env.AllValidLifetimes Γ Ω

theorem Env.virtualBottomForgettable_of_bindingsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ)
    {π : Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) :
    Forgettable D Δ Γ false v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨p, hp, hv⟩ := Option.map_eq_some_iff.mp hlook
      have hroot := hwf p (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact (hroot.read hr).1

theorem Env.WellFormed.virtualBottomForgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : Env.WellFormed D Δ Γ Ω)
    {π : Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) :
    Forgettable D Δ Γ false v :=
  Env.virtualBottomForgettable_of_bindingsWf h.bindingsWf hread

/-- Persistent anonymous bindings must be droppable. Held tuple intermediates are represented by
    a separate prefix and are intentionally excluded from this predicate. -/
def Env.AnonDroppable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {b : TypedBinder} {v : Value}, (b, v) ∈ Ω.bindings → b.binder = .anon →
    Forgettable D Δ Γ false v

/-- Deprecated compatibility predicate. Use
    `Env.WellFormed.vmlLinked` on the relevant environment read. -/
def Env.VmlLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π : Path} {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
    BC.LftLe Γ (some α₀) (some α) ∧ subtypeSequence D Δ Γ τ_f τs

/-- Deprecated compatibility predicate. Use
    `Env.WellFormed.vmlTyped` on the relevant environment read. -/
def Env.VmlTyped (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π : Path} {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
    HasType D Δ (Γ.kill (some α₀)) v τ_f

theorem Value.WellFormed.vmlLinked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} (hwf : v.WellFormed D Δ Γ) :
    ∀ {P : BC.PathElems} {α₀ α : Lifetime} {w : Value}
      {τ_f : BC.Value} {τs : List BC.Value},
      Read v P (.virtualMutLoan α₀ α w τ_f τs) →
      BC.LftLe Γ (some α₀) (some α) ∧ subtypeSequence D Δ Γ τ_f τs := by
  intro P α₀ α w τ_f τs hread
  have htarget := hwf.read hread
  exact ⟨htarget.2.1, htarget.2.2.2.1⟩

theorem Value.WellFormed.vmlTyped {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} (hwf : v.WellFormed D Δ Γ)
    {P : BC.PathElems} {α₀ α : Lifetime} {w : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : Read v P (.virtualMutLoan α₀ α w τ_f τs)) :
    HasType D Δ (Γ.kill (some α₀)) w τ_f := by
  exact (hwf.read hread).2.2.1

theorem Env.WellFormed.vmlLinked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Ω.WellFormed D Δ Γ)
    {π : Path} {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs)) :
    BC.LftLe Γ (some α₀) (some α) ∧ subtypeSequence D Δ Γ τ_f τs := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hvalue⟩ := Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf p (List.mem_of_getElem? hp)
      rw [hvalue] at hroot
      exact hroot.vmlLinked hinner

theorem Env.WellFormed.vmlTyped {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Ω.WellFormed D Δ Γ)
    {π : Path} {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs)) :
    HasType D Δ (Γ.kill (some α₀)) v τ_f := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hvalue⟩ := Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf p (List.mem_of_getElem? hp)
      rw [hvalue] at hroot
      exact hroot.vmlTyped hinner

attribute [deprecated Value.WellFormed.vmlTyped (since := "2026-08-05")]
  Value.VmlTyped
attribute [deprecated Env.WellFormed.vmlLinked (since := "2026-08-05")]
  Env.VmlLinked
attribute [deprecated Env.WellFormed.vmlTyped (since := "2026-08-05")]
  Env.VmlTyped

/-- One direct mutable-borrow dependency edge. -/
inductive DirectBorrowDep (Ω : Env) (source target : LoanId) : Prop where
  | mutLoan : ∀ {π : Path} {Q : BC.PathElems} {vis : Bool} {ℓ ℓ' : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {α'₀ α' : Lifetime} {τ_p τ'_f : BC.Value}
      {τs' : List BC.Value} {v : Value},
      source = ℓ →
      target = ℓ' →
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) →
      Read v Q (.mutLoan vis ℓ' α'₀ α' τ'_f τs') →
      DirectBorrowDep Ω source target
  | mutBorrow : ∀ {π : Path} {Q : BC.PathElems} {ℓ ℓ' : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p : BC.Value} {v v' : Value},
      source = ℓ →
      target = ℓ' →
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) →
      Read v Q (.mutBorrow ℓ' β₀ β τ'_p v') →
      DirectBorrowDep Ω source target

/-- Transitive borrow dependency `Ω ⊢ ℓ ↢ ℓ'`. -/
def BorrowDep (Ω : Env) : LoanId → LoanId → Prop :=
  Relation.TransGen (DirectBorrowDep Ω)

namespace BorrowDep

theorem trans {Ω : Env} {ℓ ℓ₀ ℓ' : LoanId}
    (h₀ : BorrowDep Ω ℓ ℓ₀) (h₁ : BorrowDep Ω ℓ₀ ℓ') :
    BorrowDep Ω ℓ ℓ' :=
  Relation.TransGen.trans h₀ h₁

theorem mutLoan {Ω : Env} {π : Path} {Q : BC.PathElems}
    {vis : Bool} {ℓ ℓ' : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {α'₀ α' : Lifetime} {τ_p τ'_f : BC.Value}
    {τs' : List BC.Value} {v : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v))
    (hinner : Read v Q (.mutLoan vis ℓ' α'₀ α' τ'_f τs')) :
    BorrowDep Ω ℓ ℓ' :=
  Relation.TransGen.single (.mutLoan rfl rfl hread hinner)

theorem mutBorrow {Ω : Env} {π : Path} {Q : BC.PathElems}
    {ℓ ℓ' : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ'_p : BC.Value}
    {v v' : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v))
    (hinner : Read v Q (.mutBorrow ℓ' β₀ β τ'_p v')) :
    BorrowDep Ω ℓ ℓ' :=
  Relation.TransGen.single (.mutBorrow rfl rfl hread hinner)

end BorrowDep

/-- The transitive borrow-dependency graph has no cycle. -/
def Env.BorrowAcyclic (Ω : Env) : Prop :=
  ∀ ℓ ∈ Ω.loanSet, ¬ BorrowDep Ω ℓ ℓ

/-- The structural simulation invariant, excluding borrow-graph acyclicity. `held` is a
    distinguished prefix of intermediate operand results; only anonymous bindings in the
    persistent base `Ω` must be droppable. -/
def Env.CoreSimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop :=
  Env.WellFormedAndLive D Δ Γ (Env.consAnonList held Ω) ∧
  Env.AnonDroppable D Δ Γ Ω

/-- Full simulation invariant: the core invariant plus an acyclic borrow graph. -/
def Env.SimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop :=
  Env.CoreSimInvariant D Δ Γ held Ω ∧
  Env.BorrowAcyclic (Env.consAnonList held Ω)

/-- Invariant maintained while simulating `Reorg-EndLifetimes`.
    `Ω'_r` is the final BC environment fixed by the source derivation. -/
def Env.ReorgInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω'_r : BC.Env) (Ω : Env) : Prop :=
  LftCtxWellFormed Γ ∧
  BC.IsEndableLftGroup Γ Alpha ∧
  Endable D Δ Γ Alpha Ω ∧
  Env.AllValidLifetimes Γ Ω ∧
  (∃ Ω' : BC.Env,
    Ω.toBC = Ω' ∧ BC.Env.EndLifetimes D Alpha Ω' Ω'_r) ∧
  Env.WellFormed D Δ (Γ.killSet Alpha) Ω ∧
  Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω ∧
  Env.BorrowAcyclic Ω

/-- Every value reachable in a well-formed environment is well-formed. -/
theorem Env.WellFormed.readValue {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Env.WellFormed D Δ Γ Ω)
    {π : BC.Path} {v : Value} (hread : EnvRead Ω π v) :
    v.WellFormed D Δ Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hv⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf p
        (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact hroot.read hinner

theorem Env.WellFormedAndLive.wellFormed_of_envRead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : BC.Path} {v : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hread : EnvRead Ω ρ v) :
    v.WellFormed D Δ Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨binding, hget, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf binding
        (List.mem_of_getElem? hget)
      rw [hvalue] at hroot
      exact hroot.read hinner

theorem Env.WellFormed.wellFormed_read {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormed D Δ Γ Ω)
    {π : BC.Path} {v : Value} (hread : EnvRead Ω π v) :
    v.WellFormed D Δ Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hv⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf p
        (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact hroot.read hinner

theorem Env.AllValidLifetimes.read
    {Γ : LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω)
    {π : BC.Path} {v : Value} (hread : EnvRead Ω π v) :
    v.AllValidLifetimes Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hv⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := h p (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact hroot.read hinner

/-! ### Well-formedness of a value paired with an environment

`(v, Ω)` is well-formed iff the environment extended with an anonymous binding `_ ↦ v` is
well-formed (`Env.consAnon`, defined in `Env.lean`). The anonymous binder's type annotation is
immaterial to `Env.WellFormed` (whose conditions read binding *values*, not their annotations). -/

/-- `Γ ⊢ wellFormed (v, Ω)`. -/
def WellFormedVal (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (v : Value) (Ω : Env) : Prop :=
  Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω)

end BorrowCheck.LLBCA
