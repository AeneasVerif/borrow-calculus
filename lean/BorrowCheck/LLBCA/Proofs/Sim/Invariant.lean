/-
  BorrowCheck.LLBCA.Proofs.Sim.Invariant — Auxiliary definitions for the LLBC^α ⇔ BC simulation.

  These formalize the invariant used to relate an LLBC^α state to a BC (Borrow Calculus) state.
  The core specification (`Env.WellFormed`) and the shapes below follow the user's hand-written
  specification for the simulation.

  Value-local consistency is expressed by `Value.WellFormed`; this file only
  retains cross-value and environment-level obligations.
-/
module

public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.LLBCA.Proofs.HasNoVariable
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.DeclWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLe)

/-! ### Relation between a mutable loan and its mutable borrow -/

/-- Cross-value relation between a mutable loan and its matching mutable borrow. -/
def relatedMutb (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (α_l₀ α_b₀ : Lifetime)
    (τ_f τ_p : BC.Value) : Prop :=
  α_l₀ = α_b₀ ∧ BC.Subtype D Δ.toBC Γ ∅ τ_p τ_f

/-- Every concrete mutable loan inside `v` satisfies its regular/shared future contracts.

    The future sequence is quantified existentially over the enclosing
    shared-loan set: reading into `v` resets that set at every borrow and grows
    it at every visible shared loan, so no fixed index describes a loan found at
    an arbitrary depth. -/
def Value.MutLoanLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value) : Prop :=
  ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value},
    Read v Q (.mutLoan vis ℓ α₀ α τ_f τs) →
    BC.LftLe Γ (some α₀) (some α) ∧ ∃ Α : BC.LftSet, subtypeSequence D Δ Γ Α τ_f τs

def Value.MutBorrowLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : PathElems} {ℓ : LoanId} {α_b₀ : Lifetime}
    {α_b : Option Lifetime} {τ_p : BC.Value} {v_c : Value},
    Read v Q (.mutBorrow ℓ α_b₀ α_b τ_p v_c) →
    ∃ (π_l : Path) (vis : Bool) (α_l₀ α_l : Lifetime)
      (τ_f : BC.Value) (τs : List BC.Value),
      EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) ∧
      relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p

def Value.SharedBorrowLinked (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : PathElems} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
    {τ : BC.Value},
    Read v Q (.shrBorrow ℓ P α₀ τ₀ α τ) →
    ∃ (π_l π' : Path) (vis : Bool) (β : Option Lifetime) (v_l v' : Value),
      EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧
      BC.LftLe Γ (some α₀) β ∧
      PlaceEval Γ Ω (π_l ++ [PathElem.loan])
        v_l P (.deref α₀) v' π' ∧
      SharedSubtypeVT D Δ Γ v' τ₀

/-! ### Environment well-formedness (the simulation invariant)

`Env.WellFormed D Δ Γ Ω` contains structural cross-value obligations;
`Env.WellFormedAndLive D Δ Γ Ω` additionally carries lifetime-context
well-formedness and validity. Loans/borrows are located by reading the
environment at a path (`EnvRead Ω π (…)`); two such paths being *disjoint*
(`Path.Disjoint`) means the loan and borrow occupy distinct, non-nested
locations. -/

/-- Interpret a place projection as a path projection, so a shared borrow's stored projection
    can be followed into the shared loan's value via `Read`. -/
def projToPathElem : BC.Proj → PathElem
  | .deref => .deref
  | .field i => .field i

structure Env.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (allowDead : Bool := false) : Prop where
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
      BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ
  /-- Every binding value is well-formed. A top-level binding has no enclosing
      shared loan, so its index is `∅`. -/
  bindingsWf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead
  /-- Every mutable loan has a matching mutable borrow (`relatedMutb`).
      The obligation is imposed on visible and hidden loans alike: hiding a loan
      only removes it from the BC view, it does not remove it from the LLBCα
      environment.

      Because ADT declarations may be recursive, the borrow graph need not be
      acyclic and the loan may sit *inside* its own borrow, so no disjointness
      is claimed here. What does hold — and is a general fact about paths, not
      an invariant — is that the two paths are either disjoint or the loan lies
      under the borrow, since a mutable loan is a leaf. -/
  mlToMb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {α_l₀ α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) →
      ∃ (π_b : Path) (α_b₀ : Lifetime) (α_b : Option Lifetime)
        (τ_p : BC.Value) (v_cur : Value),
        EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p v_cur) ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p
  /-- Every mutable borrow has a matching mutable loan (`relatedMutb`). -/
  mbToMl : ∀ {π_b : Path} {ℓ : LoanId} {α_b₀ : Lifetime}
      {α_b : Option Lifetime} {τ_p : BC.Value} {v_cur : Value},
      EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p v_cur) →
      ∃ (π_l : Path) (vis : Bool) (α_l₀ α_l : Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.mutLoan vis ℓ α_l₀ α_l τ_f τs) ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p
  /-- Every cyclic mutable loan has a matching cyclic mutable borrow, whose
      content is typed at the loan's *base future type*. A cyclic mutable
      borrow is a dead borrow, so `Value.WellFormed` deliberately does not relate
      its content to its own promise type `τ_p`; this cross-value link is what
      `ReorgEnd-CyclicMutableBorrow` consumes to build its `subtypedValSequence`,
      exactly as `relatedMutb` serves `ReorgEnd-MutableBorrow-Kill`.

      Under `Env.ClosedCycles` the loan additionally lies inside that borrow;
      during lifetime-ending reorganization that containment is deliberately
      dropped, because breaking the cycle is exactly what moves the loan out. -/
  cmlToCmb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs) →
      ∃ (π_b : Path) (β : Option Lifetime) (τ_p τ_c : BC.Value) (v_c : Value),
        EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c) ∧
        HasType D Δ Γ ∅ v_c τ_f
  /-- Every cyclic mutable borrow has a matching cyclic mutable loan. -/
  cmbToCml : ∀ {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c) →
      ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs) ∧
        HasType D Δ Γ ∅ v_c τ_f
  /-- UNICITY (loans): a loan identifier designates at most one loan, of at most
      one kind. Mutable, cyclic mutable and shared loans share one namespace. -/
  loanUnique : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π
  /-- UNICITY (borrows): a loan identifier designates at most one mutable
      borrow, ordinary or cyclic. Shared borrows are not unique, but cannot
      share an identifier with a mutable borrow, since both would then have to
      own a loan of their own kind at the same place. -/
  borrowUnique : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π
  /-- Every shared borrow has a corresponding shared loan; following the borrow's place
      projections into the loan value yields a value that shared-subtypes the borrow's type.
      The borrow may be nested inside its matching loan. Place evaluation is used here because
      it is insensitive to explicit retargeting wrappers such as shared loans and virtual
      bottoms. -/
  sbToSl : ∀ {π_b : Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π_b (.shrBorrow ℓ P α₀ τ₀ α τ) →
      ∃ (π_l π' : Path) (vis : Bool) (β : Option Lifetime) (v_l v' : Value),
        EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧ LftLe Γ (some α₀) β ∧
        PlaceEval Γ Ω (π_l ++ [PathElem.loan])
          v_l P (.deref α₀) v' π' ∧
        SharedSubtypeVT D Δ Γ v' τ₀

/-- Environment well-formedness together with the lifetime validity assumptions
    required by execution and simulation proofs. -/
structure Env.WellFormedAndLive (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (allowDead : Bool := false) : Prop
    extends Env.WellFormed D Δ Γ Ω allowDead where
  /-- The lifetime context is well-formed. -/
  lftWf : LftCtxWellFormed Γ
  /-- All lifetimes stored in the environment are valid. -/
  allLive : Env.AllValidLifetimes Γ Ω

/-- **The permissive mode is weaker, environment-wide.** `allowDead` reaches
    `Env.WellFormed` only through `bindingsWf`, so this is
    `Value.WellFormed.mono_allowDead` applied binding by binding. It is the step
    taken on entry into `Reorg-EndLifetimes`, where `Env.ReorgInvariant`
    demands the permissive mode. -/
theorem Env.WellFormed.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.WellFormed D Δ Γ Ω false) :
    Env.WellFormed D Δ Γ Ω true where
  declsWf := h.declsWf
  tyVarsConcrete := h.tyVarsConcrete
  tyVarsFrozen := h.tyVarsFrozen
  tyVarsCopy := h.tyVarsCopy
  tyVarsMove := h.tyVarsMove
  tyVarsForget := h.tyVarsForget
  bindingsWf := fun p hp => (h.bindingsWf p hp).mono_allowDead
  mlToMb := h.mlToMb
  mbToMl := h.mbToMl
  cmlToCmb := h.cmlToCmb
  cmbToCml := h.cmbToCml
  loanUnique := h.loanUnique
  borrowUnique := h.borrowUnique
  sbToSl := h.sbToSl

/-- The `Env.WellFormedAndLive` counterpart of `Env.WellFormed.mono_allowDead`. -/
theorem Env.WellFormedAndLive.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : Env.WellFormedAndLive D Δ Γ Ω false) :
    Env.WellFormedAndLive D Δ Γ Ω true where
  toWellFormed := h.toWellFormed.mono_allowDead
  lftWf := h.lftWf
  allLive := h.allLive

private theorem Env.virtualBottomForgettable_of_bindingsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅)
    {π : Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) :
    ∃ Α : BC.LftSet, Forgettable D Δ Γ Α false v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨p, hp, hv⟩ := Option.map_eq_some_iff.mp hlook
      have hroot := hwf p (List.mem_of_getElem? hp)
      rw [hv] at hroot
      obtain ⟨Α, hbot⟩ := hroot.read hr
      exact ⟨Α, hbot.1⟩

private theorem Env.WellFormed.virtualBottomForgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : Env.WellFormed D Δ Γ Ω)
    {π : Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) :
    ∃ Α : BC.LftSet, Forgettable D Δ Γ Α false v :=
  Env.virtualBottomForgettable_of_bindingsWf h.bindingsWf hread

/-- Persistent anonymous bindings must be droppable. Held tuple intermediates are represented by
    a separate prefix and are intentionally excluded from this predicate. -/
def Env.AnonDroppable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {b : TypedBinder} {v : Value}, (b, v) ∈ Ω.bindings → b.binder = .anon →
    Forgettable D Δ Γ ∅ false v

private theorem Value.WellFormed.vmlLinked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} (hwf : v.WellFormed D Δ Γ Α) :
    ∀ {P : PathElems} {α₀ α : Lifetime} {w : Value}
      {τ_f : BC.Value} {τs : List BC.Value},
      Read v P (.virtualMutLoan α₀ α w τ_f τs) →
      BC.LftLe Γ (some α₀) (some α) ∧
        ∃ Α' : BC.LftSet, subtypeSequence D Δ Γ Α' τ_f τs := by
  intro P α₀ α w τ_f τs hread
  obtain ⟨Α', htarget⟩ := hwf.read hread
  exact ⟨htarget.2.1, Α', htarget.2.2.2.1⟩

private theorem Value.WellFormed.vmlTyped {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} (hwf : v.WellFormed D Δ Γ Α)
    {P : PathElems} {α₀ α : Lifetime} {w : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : Read v P (.virtualMutLoan α₀ α w τ_f τs)) :
    ∃ Α' : BC.LftSet, HasType D Δ (Γ.kill (some α₀)) Α' w τ_f := by
  obtain ⟨Α', htarget⟩ := hwf.read hread
  exact ⟨Α', htarget.2.2.1⟩

private theorem Env.WellFormed.vmlLinked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Ω.WellFormed D Δ Γ)
    {π : Path} {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs)) :
    BC.LftLe Γ (some α₀) (some α) ∧
      ∃ Α : BC.LftSet, subtypeSequence D Δ Γ Α τ_f τs := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hvalue⟩ := Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf p (List.mem_of_getElem? hp)
      rw [hvalue] at hroot
      exact hroot.vmlLinked hinner

private theorem Env.WellFormed.vmlTyped {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Ω.WellFormed D Δ Γ)
    {π : Path} {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs)) :
    ∃ Α : BC.LftSet, HasType D Δ (Γ.kill (some α₀)) Α v τ_f := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hvalue⟩ := Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf p (List.mem_of_getElem? hp)
      rw [hvalue] at hroot
      exact hroot.vmlTyped hinner

/-! ### UNICITY, derived per-kind forms

The merged `loanUnique`/`borrowUnique` fields imply the per-kind statements the
proofs use; a value has exactly one constructor, so two different kinds of loan
at the same path is already a contradiction. -/

namespace Env.WellFormed

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
  {allowDead : Bool}

/-- Mutable loans are unique per loan id, irrespective of visibility. -/
theorem mlUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {vis vis' : Bool}
    {ℓ : LoanId} {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (h₁ : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs))
    (h₂ : EnvRead Ω π' (.mutLoan vis' ℓ α'₀ α' τ'_f τs')) : π' = π :=
  h.loanUnique h₁ h₂ rfl rfl

/-- Cyclic mutable loans are unique per loan id. -/
theorem cmlUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {vis vis' : Bool}
    {ℓ : LoanId} {α α' : Option Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (h₁ : EnvRead Ω π (.cyclicMutLoan vis ℓ α τ_f τs))
    (h₂ : EnvRead Ω π' (.cyclicMutLoan vis' ℓ α' τ'_f τs')) : π' = π :=
  h.loanUnique h₁ h₂ rfl rfl

/-- Shared loans are unique per loan id. Shared borrows themselves need not be unique. -/
theorem slUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {vis vis' : Bool}
    {ℓ : LoanId} {α α' : Option Lifetime} {v v' : Value}
    (h₁ : EnvRead Ω π (.shrLoan vis ℓ α v))
    (h₂ : EnvRead Ω π' (.shrLoan vis' ℓ α' v')) : π' = π :=
  h.loanUnique h₁ h₂ rfl rfl

/-- Mutable borrows are unique per loan id. -/
theorem mbUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {ℓ : LoanId}
    {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p τ_p' : BC.Value} {v v' : Value}
    (h₁ : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v))
    (h₂ : EnvRead Ω π' (.mutBorrow ℓ α'₀ α' τ_p' v')) : π' = π :=
  h.borrowUnique h₁ h₂ rfl rfl

/-- Cyclic mutable borrows are unique per loan id. -/
theorem cmbUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {ℓ : LoanId}
    {β β' : Option Lifetime} {τ_p τ_c τ_p' τ_c' : BC.Value} {v v' : Value}
    (h₁ : EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c v))
    (h₂ : EnvRead Ω π' (.cyclicMutBorrow ℓ β' τ_p' τ_c' v')) : π' = π :=
  h.borrowUnique h₁ h₂ rfl rfl

end Env.WellFormed

/-! ### Shape inversion for the merged UNICITY fields

`loanUnique` and `borrowUnique` are stated over *arbitrary* values through
`Value.loanId` / `Value.mutBorrowId`. At an `Env.WellFormed` construction site
the surrounding proof usually knows how to relate reads of a *concrete* shape;
these two lemmas turn the merged hypothesis into exactly that case split, and
back. Discharging a merged field then reduces to the three (resp. two) old
per-kind arguments, with no new mathematics. -/

theorem Value.loanId_eq_some_iff {v : Value} {ℓ : LoanId} :
    v.loanId = some ℓ ↔
      (∃ vis α₀ α τ_f τs, v = .mutLoan vis ℓ α₀ α τ_f τs) ∨
      (∃ vis α τ_f τs, v = .cyclicMutLoan vis ℓ α τ_f τs) ∨
      (∃ vis α w, v = .shrLoan vis ℓ α w) := by
  cases v <;> simp [Value.loanId, eq_comm]

theorem Value.mutBorrowId_eq_some_iff {v : Value} {ℓ : LoanId} :
    v.mutBorrowId = some ℓ ↔
      (∃ α₀ α τ_p w, v = .mutBorrow ℓ α₀ α τ_p w) ∨
      (∃ β τ_p τ_c w, v = .cyclicMutBorrow ℓ β τ_p τ_c w) := by
  cases v <;> simp [Value.mutBorrowId, eq_comm]

/-- The structural simulation invariant, excluding the cycle-containment
    obligation. `held` is a distinguished prefix of intermediate operand
    results; only anonymous bindings in the persistent base `Ω` must be
    droppable. -/
def Env.CoreSimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop :=
  Env.WellFormedAndLive D Δ Γ (Env.consAnonList held Ω) ∧
  Env.AnonDroppable D Δ Γ Ω

/-- Full simulation invariant: the core invariant plus WF-CYCLE
    (`Env.ClosedCycles`, defined in `LLBCA/Reorganization.lean`). -/
def Env.SimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop :=
  Env.CoreSimInvariant D Δ Γ held Ω ∧
  Env.ClosedCycles (Env.consAnonList held Ω)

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
  Env.WellFormed D Δ (Γ.killSet Alpha) Ω true ∧
  Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω

/-- Every value reachable in a well-formed environment is well-formed. -/
theorem Env.WellFormed.readValue {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hv⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf p
        (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact hroot.read hinner

theorem Env.WellFormedAndLive.wellFormed_of_envRead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path} {v : Value} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hread : EnvRead Ω ρ v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨binding, hget, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf binding
        (List.mem_of_getElem? hget)
      rw [hvalue] at hroot
      exact hroot.read hinner

theorem Env.WellFormed.wellFormed_read {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true := by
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
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.AllValidLifetimes Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hv⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := h p (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact hroot.read hinner

theorem Env.WellFormedAndLive.allLive_read {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead) (hread : EnvRead Ω π v) :
    Value.AllValidLifetimes Γ v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨q, hq, hval⟩ := Option.map_eq_some_iff.mp hlook
      have hal := hwf.allLive q (List.mem_of_getElem? hq)
      rw [hval] at hal
      exact hal.read hr

/-! ### Well-formedness of a value paired with an environment

`(v, Ω)` is well-formed iff the environment extended with an anonymous binding `_ ↦ v` is
well-formed (`Env.consAnon`, defined in `Env.lean`). The anonymous binder's type annotation is
immaterial to `Env.WellFormed` (whose conditions read binding *values*, not their annotations). -/

/-- `Γ ⊢ wellFormed (v, Ω)`. -/
def WellFormedVal (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (v : Value) (Ω : Env) : Prop :=
  Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω)

end BorrowCheck.LLBCA

end
