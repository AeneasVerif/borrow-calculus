/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant — Auxiliary definitions for the LLBC^α ⇔ BC simulation.

  These formalize the invariant used to relate an LLBC^α state to a BC (Borrow Calculus) state.
  The core specification (`Env.WellFormed`) and the shapes below follow the user's hand-written
  specification for the simulation.

  Value-local consistency is expressed by `Value.WellFormed`; this file only
  retains cross-value and environment-level obligations.
-/
module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.LLBCA.Proofs.Linkage
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NoSelfList
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenListsWf
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.LLBCA.Proofs.HasNoVariable
public import BorrowCheck.LLBCA.Proofs.TyVarCtx
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Defs
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftLive LftLe)

/-! ### Relation between a mutable loan and its mutable borrow -/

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

/-! ### Environment well-formedness (the simulation invariant)

`Env.WellFormed D Δ Γ Ω` contains structural cross-value obligations;
`Env.WellFormedAndLive D Δ Γ Ω` additionally requires every lifetime stored
in the environment to be valid. Lifetime-context well-formedness is intrinsic
to `Γ`. Loans/borrows are located by reading the
environment at a path (`EnvRead Ω π (…)`); two such paths being *disjoint*
(`Path.Disjoint`) means the loan and borrow occupy distinct, non-nested
locations. -/

structure Env.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (allowDead : Bool := false) : Prop where
  /-- Every type declaration of the declaration context is well formed. -/
  declsWf : D.WellFormed
  /-- Concretizations and all type-variable constraints are well formed. -/
  tyVarsWf : TyVarCtx.WellFormed D Δ Γ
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
        (τ_p_0 τ_p : BC.Value) (v_cur : Value),
        EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_cur) ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p
  /-- Every mutable borrow has a matching mutable loan (`relatedMutb`). -/
  mbToMl : ∀ {π_b : Path} {ℓ : LoanId} {α_b₀ : Lifetime}
      {α_b : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_cur : Value},
      EnvRead Ω π_b (.mutBorrow ℓ α_b₀ α_b τ_p_0 τ_p v_cur) →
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
      dropped, because breaking the cycle is exactly what moves the loan out.
      What survives the whole phase is the weaker
      `Env.CyclicPairsSameFrame`: the pair stays in one frame.

      Both halves of the pair store the same lifetime set `Α_c`. -/
  cmlToCmb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (v_c : Value),
        EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
        HasType D Δ Γ ∅ v_c τ_f
  /-- Every cyclic mutable borrow has a matching cyclic mutable loan, storing
      the same lifetime set `Α_c`. -/
  cmbToCml : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
        HasType D Δ Γ ∅ v_c τ_f
  /-- Pending reservations agree on both real lifetimes and both base contracts. -/
  rlToRb : ∀ {π_l : Path} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
      {τ_p_l τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      ∃ (π_b : Path) (res_b : Bool) (α_b : Lifetime) (β_b : Option Lifetime)
        (τ_p_b τ_f_b_0 τ_f_b : BC.Value) (τ_s_b : List BC.Value),
        EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) ∧
        BC.Subtype D Δ.toBC Γ ∅ τ_p_l τ_p_b ∧
        BC.Subtype D Δ.toBC Γ ∅ τ_f_b τ_f_l
  rbToRl : ∀ {π_b : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Value} {τ_s_b : List BC.Value},
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      ∃ (π_l : Path) (res vis : Bool) (α_l β_l : Option Lifetime)
        (τ_p_l τ_f_l : BC.Value) (τ_s_l : List BC.Value) (v_c : Value),
        EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
        BC.Subtype D Δ.toBC Γ ∅ τ_p_l τ_p_b ∧
        BC.Subtype D Δ.toBC Γ ∅ τ_f_b τ_f_l
  /-- CRB is the whole borrow; CRL retains its current value at the base snapshot type.
      Both halves of the pair store the same lifetime set `Α_c`. -/
  crlToCrb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β_l : Lifetime} {τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) →
      ∃ (π_b : Path) (β_b : Option Lifetime) (τ_f_b_0 τ_f_b τ_p : BC.Value)
        (τ_s_b : List BC.Value),
        EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) ∧
        HasType D Δ Γ ∅ v_c τ_p ∧
        BC.Subtype D Δ.toBC Γ ∅ τ_f_b τ_f_l
  crbToCrl : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_f_b_0 τ_f_b τ_p : BC.Value} {τ_s_b : List BC.Value},
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) →
      ∃ (π_l : Path) (vis : Bool) (β_l : Lifetime) (τ_f_l : BC.Value)
        (τ_s_l : List BC.Value) (v_c : Value),
        EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) ∧
        HasType D Δ Γ ∅ v_c τ_p ∧
        BC.Subtype D Δ.toBC Γ ∅ τ_f_b τ_f_l
  /-- UNICITY (loans): a loan identifier designates at most one loan, of at most
      one kind. Mutable, shared, reserved, and cyclic loans share one namespace. -/
  loanUnique : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π
  /-- UNICITY (borrows): a loan identifier designates at most one mutable
      borrow, ordinary, reserved, or cyclic. Shared borrows are not unique, but cannot
      share an identifier with a mutable borrow, since both would then have to
      own a loan of their own kind at the same place. -/
  borrowUnique : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π
  /-- Every shared borrow has a corresponding shared loan, whose value shared-subtypes the
      borrow's initial type. The borrow may be nested inside its matching loan. -/
  sbToSl : ∀ {π_b : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ (π_l : Path) (vis : Bool) (β : Option Lifetime) (v_l : Value),
        EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧ LftLe Γ (some α₀) β ∧
        SharedSubtypeVT D Δ Γ v_l τ₀
  /-- Physical symbolic tags agree on their concrete value, regardless of flags. -/
  symbolicAgreement : ∀ {π π' : Path} {s : SymbolId} {vis vis' : Bool}
      {v_lit v'_lit : Literal},
      EnvRead Ω π (.lit (some (s, vis)) v_lit) →
      EnvRead Ω π' (.lit (some (s, vis')) v'_lit) →
      v_lit.lit = v'_lit.lit
  /-- A conditional's selected payload agrees with any physical occurrence of its flag. -/
  symbolicConditionalAgreement : ∀ {π π' : Path} {s : SymbolId} {v_lit : Literal}
      {vis b : Bool} {v : Value} {τ_i_0 τ : BC.Value},
      EnvRead Ω π (.lit (some (s, vis)) v_lit) →
      EnvRead Ω π' (.ifThenElse s b v τ_i_0 τ) →
      v_lit.lit = .bool b
  /-- Every physical occurrence of a guard records the same selected branch. -/
  conditionalAgreement : ∀ {π π' : Path} {s : SymbolId} {b b' : Bool}
      {v v' : Value} {τ_i_0 τ τ'_i_0 τ' : BC.Value},
      EnvRead Ω π (.ifThenElse s b v τ_i_0 τ) →
      EnvRead Ω π' (.ifThenElse s b' v' τ'_i_0 τ') →
      b = b'

/-- Environment well-formedness together with the lifetime validity assumptions
    required by execution and simulation proofs. -/
structure Env.WellFormedAndLive (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (allowDead : Bool := false) : Prop
    extends Env.WellFormed D Δ Γ Ω allowDead where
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
  tyVarsWf := h.tyVarsWf
  bindingsWf := fun p hp => (h.bindingsWf p hp).mono_allowDead h.declsWf
  mlToMb := h.mlToMb
  mbToMl := h.mbToMl
  cmlToCmb := h.cmlToCmb
  cmbToCml := h.cmbToCml
  rlToRb := h.rlToRb
  rbToRl := h.rbToRl
  crlToCrb := h.crlToCrb
  crbToCrl := h.crbToCrl
  loanUnique := h.loanUnique
  borrowUnique := h.borrowUnique
  sbToSl := h.sbToSl
  symbolicAgreement := h.symbolicAgreement
  symbolicConditionalAgreement := h.symbolicConditionalAgreement
  conditionalAgreement := h.conditionalAgreement

/-- The `Env.WellFormedAndLive` counterpart of `Env.WellFormed.mono_allowDead`. -/
theorem Env.WellFormedAndLive.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : Env.WellFormedAndLive D Δ Γ Ω false) :
    Env.WellFormedAndLive D Δ Γ Ω true where
  toWellFormed := h.toWellFormed.mono_allowDead
  allLive := h.allLive

private theorem Env.virtualBottomForgettable_of_bindingsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅)
    {π : Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) (hD : D.WellFormed := by assumption) :
    ∃ Α : BC.LftSet, Forgettable D Δ Γ Α false v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf (b, _) hmem
      obtain ⟨Α, hbot⟩ := hroot.read hr
      exact ⟨Α, hbot.1⟩

private theorem Env.WellFormed.virtualBottomForgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : Env.WellFormed D Δ Γ Ω)
    {π : Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) :
    ∃ Α : BC.LftSet, Forgettable D Δ Γ Α false v :=
  Env.virtualBottomForgettable_of_bindingsWf h.bindingsWf hread h.declsWf

/-- Persistent anonymous bindings must be droppable. Held tuple intermediates are represented by
    a separate prefix and are intentionally excluded from this predicate. -/
def Env.AnonDroppable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {b : Binder} {v : Value}, (b, v) ∈ Ω.bindings → b = .anon →
    Forgettable D Δ Γ ∅ false v

private theorem Value.WellFormed.vmlLinked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} (hwf : v.WellFormed D Δ Γ Α) :
    ∀ {P : PathElems} {α₀ α : Lifetime} {w : Value}
      {τ_f : BC.Value} {τs : List BC.Value},
      Read v P (.virtualMutLoan α₀ α w τ_f τs) → D.WellFormed →
      BC.LftLe Γ (some α₀) (some α) ∧
        ∃ Α' : BC.LftSet, subtypeSequence D Δ Γ Α' τ_f τs := by
  intro P α₀ α w τ_f τs hread hD
  obtain ⟨Α', htarget⟩ := hwf.read hread
  exact ⟨htarget.2.1, Α', htarget.2.2.2.1⟩

private theorem Value.WellFormed.vmlTyped {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} (hwf : v.WellFormed D Δ Γ Α)
    {P : PathElems} {α₀ α : Lifetime} {w : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : Read v P (.virtualMutLoan α₀ α w τ_f τs)) (hD : D.WellFormed) :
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
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      exact hroot.vmlLinked hinner hwf.declsWf

private theorem Env.WellFormed.vmlTyped {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Ω.WellFormed D Δ Γ)
    {π : Path} {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs)) :
    ∃ Α : BC.LftSet, HasType D Δ (Γ.kill (some α₀)) Α v τ_f := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      exact hroot.vmlTyped hinner hwf.declsWf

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
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {α α' : Option Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (h₁ : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (h₂ : EnvRead Ω π' (.cyclicMutLoan vis' ℓ Α'_c α' τ'_f τs')) : π' = π :=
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
    {τ_p₀ τ_p τ_p₀' τ_p' : BC.Value} {v v' : Value}
    (h₁ : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p₀ τ_p v))
    (h₂ : EnvRead Ω π' (.mutBorrow ℓ α'₀ α' τ_p₀' τ_p' v')) : π' = π :=
  h.borrowUnique h₁ h₂ rfl rfl

/-- Cyclic mutable borrows are unique per loan id. -/
theorem cmbUnique (h : Env.WellFormed D Δ Γ Ω allowDead) {π π' : Path} {ℓ : LoanId}
    {Α_c Α'_c : BC.LftSet} {β β' : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_p'_0 τ_p' τ_c'_0 τ_c' : BC.Value}
    {v v' : Value}
    (h₁ : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v))
    (h₂ : EnvRead Ω π' (.cyclicMutBorrow ℓ Α'_c β' τ_p'_0 τ_p' τ_c'_0 τ_c' v')) : π' = π :=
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
      (∃ vis Α_c α τ_f τs, v = .cyclicMutLoan vis ℓ Α_c α τ_f τs) ∨
      (∃ vis α w, v = .shrLoan vis ℓ α w) ∨
      (∃ res α₀ α τ_p v_c vis β₀ β τ_f τs,
        v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) ∨
      (∃ vis Α_c β₀ β τ_f τs v_c,
        v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) := by
  cases v with
  | lit => simp [Value.loanId]
  | ifThenElse => simp [Value.loanId]
  | var => simp [Value.loanId]
  | tuple => simp [Value.loanId]
  | mutLoan => simp [Value.loanId, eq_comm]
  | mutBorrow => simp [Value.loanId]
  | deadMutBorrow => simp [Value.loanId]
  | cyclicMutLoan => simp [Value.loanId, eq_comm]
  | cyclicMutBorrow => simp [Value.loanId]
  | virtualMutLoan => simp [Value.loanId]
  | fakeMutLoan => simp [Value.loanId]
  | shrLoan => simp [Value.loanId, eq_comm]
  | shrBorrow => simp [Value.loanId]
  | deadShrBorrow => simp [Value.loanId]
  | box => simp [Value.loanId]
  | adt => simp [Value.loanId]
  | bot => simp [Value.loanId]
  | fnPtr => simp [Value.loanId]
  | resLoan => simp [Value.loanId, eq_comm]
  | cyclicResLoan => simp [Value.loanId, eq_comm]
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow =>
      simp [Value.loanId]

theorem Value.mutBorrowId_eq_some_iff {v : Value} {ℓ : LoanId} :
    v.mutBorrowId = some ℓ ↔
      (∃ α₀ α τ_p₀ τ_p w, v = .mutBorrow ℓ α₀ α τ_p₀ τ_p w) ∨
      (∃ Α_c β τ_p_0 τ_p τ_c_0 τ_c w, v = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w) ∨
      (∃ res_b α₀ α τ_p τs β₀ β τ_f₀ τ_f,
        v = .resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f₀ τ_f) ∨
      (∃ Α_c β₀ β τ_f₀ τ_f τ_p τs, v = .cyclicResBorrow ℓ Α_c β₀ β τ_f₀ τ_f τ_p τs) := by
  cases v with
  | lit => simp [Value.mutBorrowId]
  | ifThenElse => simp [Value.mutBorrowId]
  | var => simp [Value.mutBorrowId]
  | tuple => simp [Value.mutBorrowId]
  | mutLoan => simp [Value.mutBorrowId]
  | mutBorrow => simp [Value.mutBorrowId, eq_comm]
  | deadMutBorrow => simp [Value.mutBorrowId]
  | cyclicMutLoan => simp [Value.mutBorrowId]
  | cyclicMutBorrow => simp [Value.mutBorrowId, eq_comm]
  | virtualMutLoan => simp [Value.mutBorrowId]
  | fakeMutLoan => simp [Value.mutBorrowId]
  | shrLoan => simp [Value.mutBorrowId]
  | shrBorrow => simp [Value.mutBorrowId]
  | deadShrBorrow => simp [Value.mutBorrowId]
  | box => simp [Value.mutBorrowId]
  | adt => simp [Value.mutBorrowId]
  | bot => simp [Value.mutBorrowId]
  | fnPtr => simp [Value.mutBorrowId]
  | resBorrow => simp [Value.mutBorrowId, eq_comm]
  | cyclicResBorrow => simp [Value.mutBorrowId, eq_comm]
  | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan =>
      simp [Value.mutBorrowId]

/-- Held values are anonymous: they add no named binding. -/
theorem Env.consAnonList_named_mem {held : List Value} {Ω : Env} {x : String} {v : Value} :
    (BC.Binder.named x, v) ∈ (Env.consAnonList held Ω).bindings ↔
      (BC.Binder.named x, v) ∈ Ω.bindings := by
  induction held with
  | nil => rfl
  | cons w held ih =>
      simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq,
        reduceCtorEq, false_and, false_or]
      exact ih

/-- `hidden_wf(Γ, Ω)` transfers to an environment `Ω'` whose reads are reads of
    `Ω` along an injective path map `g`, and whose named bindings are named
    bindings of `Ω`. -/
theorem Env.HiddenWf.transfer {Γ : LftCtx} {Ω Ω' : Env} (g : Path → Path)
    (hg : Function.Injective g) (h : Env.HiddenWf Γ Ω)
    (hread : ∀ {π v}, EnvRead Ω' π v → EnvRead Ω (g π) v)
    (hnamed : ∀ x v, (BC.Binder.named x, v) ∈ Ω'.bindings →
      (BC.Binder.named x, v) ∈ Ω.bindings) :
    Env.HiddenWf Γ Ω' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · intro π T n cons αs τs υs ηs τ_h_0? hr
    obtain ⟨hsub, hnd, hdis⟩ := h2 _ _ _ _ _ _ _ _ _ (hread hr)
    refine ⟨hsub, hnd, ?_⟩
    intro π' T' n' cons' αs' τs' υs' ηs' τ'_h_0? hr' hne
    exact hdis _ _ _ _ _ _ _ _ _ (hread hr') (fun he => hne (hg he))
  · intro x v hm
    exact h3 x v (hnamed x v hm)

/-- `hidden_wf` only depends on the hidden lists read in the environment (and on the
    named bindings): it transfers along any map of the ADT reads that keeps the hidden
    lists and is injective on the paths of these reads. -/
theorem Env.HiddenWf.transferLists {Γ : LftCtx} {Ω Ω' : Env} (g : Path → Path)
    (h : Env.HiddenWf Γ Ω)
    (hread : ∀ {π : Path} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value},
      EnvRead Ω' π (.adt T n cons αs? τs υs ηs τ_h_0?) →
      ∃ T₀ n₀ cons₀ αs₀ τs₀ υs₀ τ₀, EnvRead Ω (g π) (.adt T₀ n₀ cons₀ αs₀ τs₀ υs₀ ηs τ₀))
    (hg : ∀ {π π' : Path} {T T' : String} {n n' : Nat} {c c' : Bool}
      {a a' : Option (List (Option Lifetime))} {t t' : List BC.Value} {u u' : List Value}
      {η η' : List Lifetime} {p p' : Option BC.Value},
      EnvRead Ω' π (.adt T n c a t u η p) → EnvRead Ω' π' (.adt T' n' c' a' t' u' η' p') →
      g π = g π' → π = π')
    (hnamed : ∀ x v, (BC.Binder.named x, v) ∈ Ω'.bindings →
      v.toBC.lifetimes ∩ Γ.hidden = ∅) :
    Env.HiddenWf Γ Ω' := by
  obtain ⟨h1, h2, -⟩ := h
  refine ⟨h1, ?_, hnamed⟩
  intro π T n cons αs τs υs ηs τ_h_0? hr
  obtain ⟨T₀, n₀, c₀, a₀, t₀, u₀, p₀, hr₀⟩ := hread hr
  obtain ⟨hsub, hnd, hdis⟩ := h2 _ _ _ _ _ _ _ _ _ hr₀
  refine ⟨hsub, hnd, ?_⟩
  intro π' T' n' cons' αs' τs' υs' ηs' τ'_h_0? hr' hne
  obtain ⟨T₁, n₁, c₁, a₁, t₁, u₁, p₁, hr₁⟩ := hread hr'
  exact hdis _ _ _ _ _ _ _ _ _ hr₁ (fun he => hne (hg hr' hr he))

/-- A write of a value containing no ADT preserves `hidden_wf`, provided the named bindings
    still mention no hidden lifetime in BC. -/
theorem Env.HiddenWf.write_noAdt {Γ : LftCtx} {Ω Ω' : Env} {p : Path} {new : Value}
    (h : Env.HiddenWf Γ Ω) (hw : EnvWrite Ω p new Ω')
    (hnew : ∀ S T n cons αs? τs υs ηs τ_h_0?,
      ¬ Read new S (.adt T n cons αs? τs υs ηs τ_h_0?))
    (hnamed : ∀ x v, (BC.Binder.named x, v) ∈ Ω'.bindings →
      v.toBC.lifetimes ∩ Γ.hidden = ∅) :
    Env.HiddenWf Γ Ω' := by
  refine h.transferLists id ?_ (fun _ _ he => he) hnamed
  intro π T n cons αs? τs υs ηs τ_h_0? hr
  rcases hw.read_cases hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, -, hS, old, hold, hwold⟩
  · exact ⟨_, _, _, _, _, _, _, hr₀⟩
  · exact absurd hS (hnew _ _ _ _ _ _ _ _ _)
  · obtain ⟨υs₀, rfl⟩ := hwold.adt_out_inv hS rfl
    exact ⟨_, _, _, _, _, _, _, hold⟩

/-- Pushing an anonymous value containing no ADT preserves `hidden_wf`. -/
theorem Env.HiddenWf.consAnon {Γ : LftCtx} {Ω : Env} {w : Value}
    (h : Env.HiddenWf Γ Ω)
    (hw : ∀ S T n cons αs? τs υs ηs τ_h_0?,
      ¬ Read w S (.adt T n cons αs? τs υs ηs τ_h_0?)) :
    Env.HiddenWf Γ (Env.consAnon w Ω) := by
  refine h.transferLists (fun π => ⟨π.pos - 1, π.projs⟩) ?_ ?_ ?_
  · intro π T n cons αs? τs υs ηs τ_h_0? hr
    cases hr with
    | base hl hr =>
        rcases π with ⟨_ | k, P⟩
        · simp only [Env.lookup, Env.consAnon] at hl
          cases hl
          exact absurd hr (hw _ _ _ _ _ _ _ _ _)
        · refine ⟨_, _, _, _, _, _, _, .base ?_ hr⟩
          change ((Env.consAnon w Ω).bindings[k + 1]?).map Prod.snd = _ at hl
          rw [Env.bindings_consAnon, List.getElem?_cons_succ] at hl
          exact hl
  · intro π π' T n c a t u η p T' n' c' a' t' u' η' p' hr hr' he
    have hpos : ∀ {π : Path} {T : String} {n : Nat} {c : Bool}
        {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
        {η : List Lifetime} {p : Option BC.Value},
        EnvRead (Env.consAnon w Ω) π (.adt T n c a t u η p) → π.pos ≠ 0 := by
      intro π T n c a t u η p hr h0
      cases hr with
      | base hl hr =>
          rw [h0] at hl
          simp only [Env.lookup, Env.bindings_consAnon, List.getElem?_cons_zero,
            Option.map_some, Option.some.injEq] at hl
          subst hl
          exact hw _ _ _ _ _ _ _ _ _ hr
    have h1 := hpos hr
    have h2 := hpos hr'
    obtain ⟨pos, P⟩ := π
    obtain ⟨pos', P'⟩ := π'
    dsimp only at h1 h2
    simp only [Path.mk.injEq] at he ⊢
    exact ⟨by omega, he.2⟩
  · intro x v hm
    rw [Env.bindings_consAnon] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact h.2.2 x v hm

/-- Pushing an anonymous leaf value that is not an ADT preserves `hidden_wf`. -/
theorem Env.HiddenWf.consAnon_leaf {Γ : LftCtx} {Ω : Env} {w : Value}
    (h : Env.HiddenWf Γ Ω) (hleaf : ∀ e, w.childAt e = none)
    (hna : ∀ T n c a t u η p, w ≠ .adt T n c a t u η p) :
    Env.HiddenWf Γ (Env.consAnon w Ω) := by
  refine h.consAnon ?_
  intro S T n c a t u η p hr
  cases S with
  | nil => exact hna _ _ _ _ _ _ _ _ (hr.det (.base rfl rfl)).symm
  | cons e S =>
      rw [Read.cons_iff] at hr
      obtain ⟨child, hchild, -⟩ := hr
      rw [hleaf e] at hchild
      cases hchild

private theorem Read.bot_none_not_adt {τ : BC.Value} {S : PathElems} {T : String} {n : Nat}
    {c : Bool} {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
    {η : List Lifetime} {p : Option BC.Value} :
    ¬ Read (.bot none τ) S (.adt T n c a t u η p) := by
  intro hr
  cases S with
  | nil => cases hr.det (.base rfl rfl)
  | cons e S =>
      rw [Read.cons_iff] at hr
      obtain ⟨child, hchild, -⟩ := hr
      cases e with
      | var | deref | loan | bot | cycle | field _ | ifThenElse =>
        simp [Value.childAt] at hchild

/-- Moving the value at `π` out (leaving `⊥` there) and pushing it as an anonymous
    value preserves `hidden_wf`: the hidden lists move with the value. -/
theorem Env.HiddenWf.move {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {v : Value} {τ : BC.Value}
    (h : Env.HiddenWf Γ Ω) (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.bot none τ) Ω') :
    Env.HiddenWf Γ (Env.consAnon v Ω') := by
  obtain ⟨pos, P⟩ := π
  -- an ADT read of `Ω'` is an ADT read of `Ω` with the same hidden list
  have hback : ∀ {π' : Path} {T : String} {n : Nat} {c : Bool}
      {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
      {η : List Lifetime} {p : Option BC.Value},
      EnvRead Ω' π' (.adt T n c a t u η p) →
      ∃ u₀, EnvRead Ω π' (.adt T n c a t u₀ η p) := by
    intro π' T n c a t u η p hr'
    rcases hw.read_cases hr' with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, -, hS, old, hold, hwold⟩
    · exact ⟨_, hr₀⟩
    · exact absurd hS Read.bot_none_not_adt
    · obtain ⟨u₀, rfl⟩ := hwold.adt_out_inv hS rfl
      exact ⟨u₀, hold⟩
  -- no ADT is read at or below `π` in `Ω'`
  have hbelow : ∀ {S : PathElems} {T : String} {n : Nat} {c : Bool}
      {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
      {η : List Lifetime} {p : Option BC.Value},
      ¬ EnvRead Ω' ⟨pos, P ++ S⟩ (.adt T n c a t u η p) :=
    fun hr' => Read.bot_none_not_adt ((hw.read_append).mp hr')
  refine h.transferLists
    (fun π' => if π'.pos = 0 then ⟨pos, P ++ π'.projs⟩ else ⟨π'.pos - 1, π'.projs⟩)
    ?_ ?_ ?_
  · intro π' T n c a t u η p hr'
    cases hr' with
    | base hl hr' =>
        rcases π' with ⟨_ | k, S⟩
        · simp only [Env.lookup, Env.consAnon] at hl
          cases hl
          exact ⟨_, _, _, _, _, _, _, by simpa using hr.append hr'⟩
        · have hr'' : EnvRead Ω' ⟨k, S⟩ (.adt T n c a t u η p) := by
            refine .base ?_ hr'
            change ((Env.consAnon v Ω').bindings[k + 1]?).map Prod.snd = _ at hl
            rw [Env.bindings_consAnon, List.getElem?_cons_succ] at hl
            exact hl
          obtain ⟨u₀, hr₀⟩ := hback hr''
          exact ⟨_, _, _, _, _, _, _, by simpa using hr₀⟩
  · intro π₁ π₂ T n c a t u η p T' n' c' a' t' u' η' p' hr₁ hr₂ he
    have hpos : ∀ {k : Nat} {S : PathElems} {T : String} {n : Nat} {c : Bool}
        {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
        {η : List Lifetime} {p : Option BC.Value},
        EnvRead (Env.consAnon v Ω') ⟨k + 1, S⟩ (.adt T n c a t u η p) →
        EnvRead Ω' ⟨k, S⟩ (.adt T n c a t u η p) := by
      intro k S T n c a t u η p hr'
      cases hr' with
      | base hl hr' =>
          refine .base ?_ hr'
          change ((Env.consAnon v Ω').bindings[k + 1]?).map Prod.snd = _ at hl
          rw [Env.bindings_consAnon, List.getElem?_cons_succ] at hl
          exact hl
    rcases π₁ with ⟨_ | k₁, S₁⟩
    · rcases π₂ with ⟨_ | k₂, S₂⟩
      · simp only [↓reduceIte, Path.mk.injEq, List.append_cancel_left_eq, true_and] at he
        rw [he]
      · simp only [↓reduceIte, Nat.add_one_ne_zero, Path.mk.injEq] at he
        obtain ⟨hk, hS⟩ := he
        have h₂ := hpos hr₂
        simp only [Nat.add_sub_cancel] at hk
        rw [← hk, ← hS] at h₂
        exact (hbelow h₂).elim
    · rcases π₂ with ⟨_ | k₂, S₂⟩
      · simp only [↓reduceIte, Nat.add_one_ne_zero, Path.mk.injEq] at he
        obtain ⟨hk, hS⟩ := he
        have h₁ := hpos hr₁
        simp only [Nat.add_sub_cancel] at hk
        rw [hk, hS] at h₁
        exact (hbelow h₁).elim
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Path.mk.injEq] at he
        rw [he.1, he.2]
  · intro x w hm
    rw [Env.bindings_consAnon] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · cases hw with
      | @base root out hl hwrite hΩ =>
          subst hΩ
          obtain ⟨q, hq, hroot⟩ := Option.map_eq_some_iff.mp hl
          obtain ⟨binder, root'⟩ := q
          change root' = root at hroot
          subst root'
          rw [Env.bindings_update _ _ _ hq] at hm
          rcases List.mem_or_eq_of_mem_set hm with hm | he
          · exact h.2.2 x w hm
          · cases he
            have hread : Read root P v := by
              cases hr with
              | base hl' hr' =>
                  rw [hl] at hl'
                  cases hl'
                  exact hr'
            have hsub := hwrite.toBC_lifetimes_subset hread
            have hnew : (Value.bot none τ).toBC.lifetimes = ∅ := by
              simp [Value.toBC, BC.Value.lifetimes]
            rw [hnew, Finset.union_empty] at hsub
            refine Finset.subset_empty.mp ?_
            rw [← h.2.2 x root (List.mem_of_getElem? hq)]
            exact Finset.inter_subset_inter_right hsub

/-- `hidden_wf` only depends on the context through its first point and the
    hidden set. -/
theorem Env.HiddenWf.ctx {Γ Γ' : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    (h1 : Γ'.hidden ⊆ Γ'.live ∧ Γ'.hidden ∩ Γ'.frozen = ∅ ∧
      ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ'.constraints →
        α ∉ Γ'.hidden ∧ β ∉ Γ'.hidden)
    (hhid : Γ'.hidden = Γ.hidden) :
    Env.HiddenWf Γ' Ω := by
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · rw [hhid]
    exact h2
  · rw [hhid]
    exact h3

/-- A live lifetime that is the shorter end of no constraint outlives no other
    lifetime: `η ≤ β` forces `β = η`. -/
theorem LftCtx.le_eq_of_unconstrained {Γ : LftCtx} {η : Lifetime}
    (hlive : η ∈ Γ.live)
    (hfree : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ≠ η)
    {β : Option Lifetime} (h : BC.LftLe Γ (some η) β) : β = some η := by
  suffices key : ∀ a b, BC.LftLe Γ a b → a = some η → b = some η from key _ _ h rfl
  intro a b hab
  induction hab with
  | refl he =>
      intro ha
      rw [← he, ha]
  | assum hc =>
      intro ha
      cases ha
      exact absurd rfl (hfree _ _ hc)
  | trans _ _ ih₁ ih₂ =>
      intro ha
      exact ih₂ (ih₁ ha)
  | deadLe hd =>
      intro ha
      subst ha
      cases hd with
      | mem hn => exact absurd hlive hn

/-- Under points 1–2 of `hidden_wf`, killing a set of lifetimes disjoint from the hidden
    set keeps every hidden lifetime live: hidden lifetimes are live and unconstrained. -/
theorem Env.HiddenListsWf.hidden_live_killSet {Γ : LftCtx} {Ω : Env}
    (h : Env.HiddenListsWf Γ Ω) {Alpha : Finset Lifetime} (hdisj : Alpha ∩ Γ.hidden = ∅) :
    ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η := by
  intro η hη
  have hlive : η ∈ Γ.live := h.1.1 hη
  simp only [BC.LftLive, BC.LftCtx.killSet, Finset.mem_filter]
  refine ⟨hlive, ?_⟩
  rintro ⟨α, hα, hle⟩
  have heq := LftCtx.le_eq_of_unconstrained hlive
    (fun a b hc he => (h.1.2.2 a b hc).1 (he ▸ hη)) hle
  cases heq
  have hmem : η ∈ Alpha ∩ Γ.hidden := Finset.mem_inter.mpr ⟨hα, hη⟩
  simp [hdisj] at hmem

/-- Under `hidden_wf`, killing a set of lifetimes disjoint from the hidden set
    keeps every hidden lifetime live: hidden lifetimes are live and
    unconstrained. -/
theorem Env.HiddenWf.hidden_live_killSet {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    {Alpha : Finset Lifetime} (hdisj : Alpha ∩ Γ.hidden = ∅) :
    ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η :=
  h.listsWf.hidden_live_killSet hdisj

/-- Points 1–2 of `hidden_wf` survive `kill(Γ, Α)` when `Α` contains no hidden lifetime:
    the hidden set is unchanged. -/
theorem Env.HiddenListsWf.killSet {Γ : LftCtx} {Ω : Env} (h : Env.HiddenListsWf Γ Ω)
    {Alpha : Finset Lifetime} (hdisj : Alpha ∩ Γ.hidden = ∅) :
    Env.HiddenListsWf (Γ.killSet Alpha) Ω ∧ (Γ.killSet Alpha).hidden = Γ.hidden := by
  have hlive := h.hidden_live_killSet hdisj
  have hhid : (Γ.killSet Alpha).hidden = Γ.hidden :=
    Finset.inter_eq_left.mpr fun η hη => hlive η hη
  refine ⟨⟨⟨Finset.inter_subset_right, ?_, ?_⟩, hhid ▸ h.2⟩, hhid⟩
  · rw [hhid, Finset.eq_empty_iff_forall_notMem]
    intro η hη
    obtain ⟨hηh, hηf⟩ := Finset.mem_inter.mp hη
    simp only [LftCtx.killSet, BC.LftCtx.killSet, Finset.mem_filter] at hηf
    have he : η ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hηh, hηf.1⟩
    simp [h.1.2.1] at he
  · intro α β hc
    simp only [LftCtx.killSet, BC.LftCtx.killSet, Finset.mem_filter] at hc
    rw [hhid]
    exact h.1.2.2 α β hc.1

/-- `hidden_wf` survives `kill(Γ, Α)` when `Α` contains no hidden lifetime
    (Reorg-EndLifetimes): the hidden set is unchanged. -/
theorem Env.HiddenWf.killSet {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω)
    {Alpha : Finset Lifetime} (hdisj : Alpha ∩ Γ.hidden = ∅) :
    Env.HiddenWf (Γ.killSet Alpha) Ω := by
  obtain ⟨h12, hhid⟩ := h.listsWf.killSet hdisj
  exact h12.hiddenWf (by rw [hhid]; exact h.2.2)

/-- The structural simulation invariant, excluding cycle containment and
    counted acyclicity, carried as **named fields**. `held` is a distinguished prefix of
    intermediate operand results; only anonymous bindings in the persistent base
    `Ω` must be droppable. The last two fields are the *outer frames are frozen*
    invariant (`doc/Proofs/llbca.typ`, § Environments) and `hidden_wf`
    (§ Lifetime contexts). -/
structure Env.CoreSimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  /-- The environment, with the held prefix, is well-formed and live. -/
  wellFormedAndLive : Env.WellFormedAndLive D Δ Γ (Env.consAnonList held Ω)
  /-- Persistent anonymous bindings are droppable. -/
  anonDroppable : Env.AnonDroppable D Δ Γ Ω
  /-- The *outer frames are frozen* invariant. -/
  outerFrozen : Env.OuterFramesFrozen Γ Ω
  /-- `hidden_wf(Γ, Ω)`: the hidden lifetimes are well formed
      (`doc/Proofs/llbca.typ`, § Lifetime contexts), the conjunct of `sim_inv`
      the reference states; the held values are included, as for
      `wellFormedAndLive`. -/
  hiddenWf : Env.HiddenWf Γ (Env.consAnonList held Ω)

/-- Full simulation invariant: the core invariant, WF-CYCLE
    (`Env.ClosedCycles`), and counted borrow-dependency acyclicity over the
    environment together with its held intermediate values. With no held
    values, this is the reference's `sim_inv` (`doc/Proofs/llbca.typ`,
    § Simulation of BC), which the reference names without stating. -/
structure Env.SimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  /-- The structural part of the invariant. -/
  core : Env.CoreSimInvariant D Δ Γ held Ω
  /-- WF-CYCLE: every cyclic mutable loan lies inside its partner borrow. -/
  closedCycles : Env.ClosedCycles (Env.consAnonList held Ω)
  /-- Every borrow-dependency cycle crosses a pointer indirection. -/
  borrowDepAcyclic : (Env.consAnonList held Ω).BorrowDepAcyclic

/-- **A cyclic mutable borrow and its matching cyclic mutable loan always live
    in the same frame.**

    `Env.ClosedCycles` puts the loan *inside* its borrow, hence in the same
    *binding*, so this holds at the entry of `Reorg-EndLifetimes`
    (`Env.SimInvariant.toReorgInvariant`). The phase deliberately drops
    `Env.ClosedCycles` — breaking a cycle is what moves the loan out of its
    borrow — but every step that moves a value is an environment write, and
    `Env.CyclicPairsSameFrame.envWrite` shows that a write can never separate a
    pair: loan and borrow identifiers are unique, so the partner found on the
    untouched side of the written binding is *the* partner.

    Only the current-frame/outer-frames dichotomy is recorded, which is what
    the *outer frames are frozen* invariant needs
    (`doc/Proofs/llbca.typ`, § Environments): it is what lets
    `ReorgEnd-CyclicMutableBorrow` conclude that when the loan's place lies
    outside the current frame the borrow's retained value is frozen. -/
def Env.CyclicPairsSameFrame (Ω : Env) : Prop :=
  (∀ ⦃π_l π_b : Path⦄ {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
    {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value}
    {v_c : Value},
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_l α τ_f τs) →
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_b β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    (π_l.pos < Ω.curFrame.bindings.length ↔
      π_b.pos < Ω.curFrame.bindings.length)) ∧
  (∀ ⦃π_l π_b : Path⦄ {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
    {β_l₀ β_l β_b₀ : Lifetime} {β_b : Option Lifetime}
    {τ_f_l τ_f_b₀ τ_f_b τ_p : BC.Value} {τ_s_l τ_s_b : List BC.Value} {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_l β_l₀ β_l τ_f_l τ_s_l v_c) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_b β_b₀ β_b τ_f_b₀ τ_f_b τ_p τ_s_b) →
    (π_l.pos < Ω.curFrame.bindings.length ↔
      π_b.pos < Ω.curFrame.bindings.length))

/-- Actual cyclic reserved partners agree on whether their physical read paths
    enter a type-variable wrapper, independently of frame membership. -/
def Env.CyclicResPairsUnderVar (Ω : Env) : Prop :=
  ∀ {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {τ_f_l τ_f_b₀ τ_f_b τ_p : BC.Value} {τ_s_l τ_s_b : List BC.Value} {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_l β₀ β_l τ_f_l τ_s_l v_c) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_b β₀ β_b τ_f_b₀ τ_f_b τ_p τ_s_b) →
    (PathElem.var ∈ π_l.projs ↔ PathElem.var ∈ π_b.projs)

/-- **A step that leaves one side of the frame boundary untouched cannot
    separate a cyclic pair.**

    “Untouched side” is a predicate `S` on binding positions that respects the
    boundary and along which reads transfer both ways. Take the member of the
    pair that lies on that side: its read transfers back to the source
    environment, its partner *there* is on the same side by the incoming
    invariant, so that partner's read transfers forward — and UNICITY of cyclic
    mutable loans and borrows in the target environment identifies it with the
    partner we were given. -/
private theorem Env.cyclicPairsSameFrame_side {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {allowDead : Bool} {S : Nat → Prop}
    (h : Env.CyclicPairsSameFrame Ω)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf' : Env.WellFormed D Δ Γ Ω' allowDead)
    (hresp : ∀ {i j : Nat},
      (i < Ω.curFrame.bindings.length ↔
        j < Ω.curFrame.bindings.length) → (S i ↔ S j))
    (htransfer : ∀ {π : Path} {v : Value},
      S π.pos → (EnvRead Ω' π v ↔ EnvRead Ω π v))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
    {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value} {v_c : Value}
    (hloan' : EnvRead Ω' π_l (.cyclicMutLoan vis ℓ Α_l α τ_f τs))
    (hborrow' : EnvRead Ω' π_b (.cyclicMutBorrow ℓ Α_b β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    (S π_l.pos → S π_b.pos) ∧ (S π_b.pos → S π_l.pos) := by
  constructor
  · intro hπ_l
    obtain ⟨π_b₀, β₀, τ_p₀_0, τ_p₀, τ_c₀_0, τ_c₀, v_c₀, hborrow₀, _⟩ :=
      hwf.cmlToCmb ((htransfer hπ_l).mp hloan')
    have hπ_b₀ : S π_b₀.pos :=
      (hresp (h.1 ((htransfer hπ_l).mp hloan') hborrow₀)).mp hπ_l
    have hpath : π_b₀ = π_b :=
      hwf'.cmbUnique hborrow' ((htransfer hπ_b₀).mpr hborrow₀)
    exact hpath ▸ hπ_b₀
  · intro hπ_b
    obtain ⟨π_l₀, vis₀, α₀, τ_f₀, τs₀, hloan₀, _⟩ :=
      hwf.cmbToCml ((htransfer hπ_b).mp hborrow')
    have hπ_l₀ : S π_l₀.pos :=
      (hresp (h.1 hloan₀ ((htransfer hπ_b).mp hborrow'))).mpr hπ_b
    have hpath : π_l₀ = π_l :=
      hwf'.cmlUnique hloan' ((htransfer hπ_l₀).mpr hloan₀)
    exact hpath ▸ hπ_l₀

private theorem Env.cyclicReservedPairsSameFrame_side {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {allowDead : Bool} {S : Nat → Prop}
    (h : Env.CyclicPairsSameFrame Ω)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf' : Env.WellFormed D Δ Γ Ω' allowDead)
    (hresp : ∀ {i j : Nat},
      (i < Ω.curFrame.bindings.length ↔ j < Ω.curFrame.bindings.length) → (S i ↔ S j))
    (htransfer : ∀ {π : Path} {v : Value},
      S π.pos → (EnvRead Ω' π v ↔ EnvRead Ω π v))
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet}
    {β_l₀ β_l β_b₀ : Lifetime} {β_b : Option Lifetime}
    {τ_f_l τ_f_b₀ τ_f_b τ_p : BC.Value} {τ_s_l τ_s_b : List BC.Value} {v_c : Value}
    (hloan' : EnvRead Ω' π_l (.cyclicResLoan vis ℓ Α_l β_l₀ β_l τ_f_l τ_s_l v_c))
    (hborrow' : EnvRead Ω' π_b (.cyclicResBorrow ℓ Α_b β_b₀ β_b τ_f_b₀ τ_f_b τ_p τ_s_b)) :
    (S π_l.pos → S π_b.pos) ∧ (S π_b.pos → S π_l.pos) := by
  constructor
  · intro hπ_l
    obtain ⟨π_b₀, β₀, τ_f₀₀, τ_f₀, τ_p₀, τs₀, hborrow₀, _⟩ :=
      hwf.crlToCrb ((htransfer hπ_l).mp hloan')
    have hπ_b₀ : S π_b₀.pos :=
      (hresp (h.2 ((htransfer hπ_l).mp hloan') hborrow₀)).mp hπ_l
    have hpath : π_b₀ = π_b :=
      hwf'.borrowUnique hborrow' ((htransfer hπ_b₀).mpr hborrow₀) rfl rfl
    exact hpath ▸ hπ_b₀
  · intro hπ_b
    obtain ⟨π_l₀, vis₀, β₀, τ_f₀, τs₀, v₀, hloan₀, _⟩ :=
      hwf.crbToCrl ((htransfer hπ_b).mp hborrow')
    have hπ_l₀ : S π_l₀.pos :=
      (hresp (h.2 hloan₀ ((htransfer hπ_b).mp hborrow'))).mpr hπ_b
    have hpath : π_l₀ = π_l :=
      hwf'.loanUnique hloan' ((htransfer hπ_l₀).mpr hloan₀) rfl rfl
    exact hpath ▸ hπ_l₀

/-- **A step that rewrites only one side of the frame boundary preserves
    `Env.CyclicPairsSameFrame`.**

    Every step of `Reorg-EndLifetimes` rewrites one or two bindings, and by the
    frame dichotomy (`Env.lt_curFrame_of_envRead_mutBorrow`) or by this very
    invariant those bindings all lie on the same side of the boundary; reads on
    the other side are then untouched, which is all
    `Env.cyclicPairsSameFrame_side` needs. -/
theorem Env.CyclicPairsSameFrame.of_untouchedSide {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {allowDead : Bool}
    (h : Env.CyclicPairsSameFrame Ω)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf' : Env.WellFormed D Δ Γ Ω' allowDead)
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (huntouched :
      (∀ {π : Path} {v : Value},
        ¬ π.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω' π v ↔ EnvRead Ω π v)) ∨
      (∀ {π : Path} {v : Value},
        π.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω' π v ↔ EnvRead Ω π v))) :
    Env.CyclicPairsSameFrame Ω' := by
  constructor
  · intro π_l π_b vis ℓ Α_l Α_b α β τ_f τ_p_0 τ_p τ_c_0 τ_c τs v_c hloan' hborrow'
    rw [hlen]
    rcases huntouched with htransfer | htransfer
    case inl =>
      obtain ⟨hfwd, hbwd⟩ :=
        Env.cyclicPairsSameFrame_side
          (S := fun i => ¬ i < Ω.curFrame.bindings.length)
          h hwf hwf' (fun hiff => not_congr hiff) htransfer hloan' hborrow'
      exact not_iff_not.mp ⟨hfwd, hbwd⟩
    case inr =>
      obtain ⟨hfwd, hbwd⟩ :=
        Env.cyclicPairsSameFrame_side
          (S := fun i => i < Ω.curFrame.bindings.length)
          h hwf hwf' (fun hiff => hiff) htransfer hloan' hborrow'
      exact ⟨hfwd, hbwd⟩
  · intro π_l π_b vis ℓ Α_l Α_b β_l₀ β_l β_b₀ β_b τ_f_l τ_f_b₀ τ_f_b τ_p τ_s_l τ_s_b v_c
      hloan' hborrow'
    rw [hlen]
    rcases huntouched with htransfer | htransfer
    case inl =>
      obtain ⟨hfwd, hbwd⟩ :=
        Env.cyclicReservedPairsSameFrame_side
          (S := fun i => ¬ i < Ω.curFrame.bindings.length)
          h hwf hwf' (fun hiff => not_congr hiff) htransfer hloan' hborrow'
      exact not_iff_not.mp ⟨hfwd, hbwd⟩
    case inr =>
      obtain ⟨hfwd, hbwd⟩ :=
        Env.cyclicReservedPairsSameFrame_side
          (S := fun i => i < Ω.curFrame.bindings.length)
          h hwf hwf' (fun hiff => hiff) htransfer hloan' hborrow'
      exact ⟨hfwd, hbwd⟩

/-- **No environment write can separate a cyclic pair.** The written binding
    lies on one side of the frame boundary; reads on the other side survive the
    write in both directions. -/
theorem Env.CyclicPairsSameFrame.envWrite {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {allowDead : Bool} {π : Path} {new : Value}
    (h : Env.CyclicPairsSameFrame Ω)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf' : Env.WellFormed D Δ Γ Ω' allowDead)
    (hwrite : EnvWrite Ω π new Ω') :
    Env.CyclicPairsSameFrame Ω' := by
  have hlen := hwrite.curFrame_bindings_length
  have huntouched :
      (∀ {ρ : Path} {w : Value},
        ¬ ρ.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω' ρ w ↔ EnvRead Ω ρ w)) ∨
      (∀ {ρ : Path} {w : Value},
        ρ.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω' ρ w ↔ EnvRead Ω ρ w)) := by
    by_cases hπ : π.pos < Ω.curFrame.bindings.length
    case pos =>
      exact Or.inl (fun {ρ _} hρ =>
        hwrite.read_disjoint
          (Path.disjoint_of_pos_ne (fun heq => hρ (heq ▸ hπ))))
    case neg =>
      exact Or.inr (fun {ρ _} hρ =>
        hwrite.read_disjoint
          (Path.disjoint_of_pos_ne (fun heq => hπ (heq ▸ hρ))))
  exact Env.CyclicPairsSameFrame.of_untouchedSide h hwf hwf' hlen huntouched

/-- **The two-write form.** `ReorgEnd-MutableBorrow-Kill` and
    `ReorgEnd-CyclicMutableBorrow` rewrite a borrow and its loan; the hypothesis
    records that the two places lie on the same side of the frame boundary —
    for the give-back because both carry a pending lifetime of `Α` and the frame
    dichotomy applies, for the dissolve because that is exactly what
    `Env.CyclicPairsSameFrame` says of the pair being dissolved. -/
theorem Env.CyclicPairsSameFrame.envWrite₂ {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env} {allowDead : Bool}
    {π₀ π₁ : Path} {new₀ new₁ : Value}
    (h : Env.CyclicPairsSameFrame Ω)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hwf₂ : Env.WellFormed D Δ Γ Ω₂ allowDead)
    (hwrite₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hwrite₁ : EnvWrite Ω₁ π₁ new₁ Ω₂)
    (hside :
      (π₀.pos < Ω.curFrame.bindings.length ∧
        π₁.pos < Ω.curFrame.bindings.length) ∨
      (¬ π₀.pos < Ω.curFrame.bindings.length ∧
        ¬ π₁.pos < Ω.curFrame.bindings.length)) :
    Env.CyclicPairsSameFrame Ω₂ := by
  have hlen₁ := hwrite₀.curFrame_bindings_length
  have hlen₂ := hwrite₁.curFrame_bindings_length
  have huntouched :
      (∀ {ρ : Path} {w : Value},
        ¬ ρ.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω₂ ρ w ↔ EnvRead Ω ρ w)) ∨
      (∀ {ρ : Path} {w : Value},
        ρ.pos < Ω.curFrame.bindings.length →
        (EnvRead Ω₂ ρ w ↔ EnvRead Ω ρ w)) := by
    rcases hside with ⟨hπ₀, hπ₁⟩ | ⟨hπ₀, hπ₁⟩
    case inl =>
      exact Or.inl (fun {ρ _} hρ =>
        Iff.trans
          (hwrite₁.read_disjoint
            (Path.disjoint_of_pos_ne
              (fun heq => hρ (heq ▸ hπ₁))))
          (hwrite₀.read_disjoint
            (Path.disjoint_of_pos_ne (fun heq => hρ (heq ▸ hπ₀)))))
    case inr =>
      exact Or.inr (fun {ρ _} hρ =>
        Iff.trans
          (hwrite₁.read_disjoint
            (Path.disjoint_of_pos_ne
              (fun heq => hπ₁ (heq ▸ hρ))))
          (hwrite₀.read_disjoint
            (Path.disjoint_of_pos_ne (fun heq => hπ₀ (heq ▸ hρ)))))
  exact Env.CyclicPairsSameFrame.of_untouchedSide h hwf hwf₂
    (hlen₂.trans hlen₁) huntouched

/-- The head of `v` has no hard lifetime dead in `Γ`: the clauses of
    `Value.NoHardPendingIn` on the node itself, without its children. -/
def Value.HardHeadLive (Γ : LftCtx) : Value → Prop
  | .mutLoan _ _ α₀ α _ _ => BC.LftLive Γ α₀ ∧ BC.LftLive Γ α
  | .mutBorrow _ α₀ _ _ _ _ => BC.LftLive Γ α₀
  | .cyclicMutLoan _ _ _ α _ _ => BC.LftLiveOpt Γ α
  | .virtualMutLoan α₀ α _ _ _ => BC.LftLive Γ α₀ ∧ BC.LftLive Γ α
  | .shrBorrow _ α₀ _ _ _ => BC.LftLive Γ α₀
  | .resLoan _ _ α₀ _ _ _ _ β₀ _ _ _ => BC.LftLive Γ α₀ ∧ BC.LftLive Γ β₀
  | .resBorrow _ _ α₀ α _ _ β₀ _ _ _ =>
      BC.LftLive Γ α₀ ∧ BC.LftLive Γ α ∧ BC.LftLive Γ β₀
  | .cyclicResLoan _ _ _ β₀ β _ _ _ => BC.LftLive Γ β₀ ∧ BC.LftLive Γ β
  | .cyclicResBorrow _ _ β₀ _ _ _ _ _ => BC.LftLive Γ β₀
  | _ => True

/-- Every node of `v` whose head has a hard lifetime dead in `Γ` lies below a node
    whose BC view is a subtype of an endable type with valid lifetimes (an endable
    source). The value written at the destination of `Eval-CallPtr-Body-Return`
    has this shape: it is below the visible output type, all of whose lifetimes
    are live. -/
inductive Value.HardCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop
  | source : ∀ {v : Value} {T : BC.Value},
      BC.Subtype D Δ.toBC Γ ∅ v.toBC T →
      T.Endable D Δ.toBC Γ →
      T.AllValidLifetimes Γ →
      HardCovered D Δ Γ v
  | node : ∀ {v : Value},
      v.HardHeadLive Γ →
      (∀ e c, v.childAt e = some c → HardCovered D Δ Γ c) →
      HardCovered D Δ Γ v

theorem Value.NoHardPendingIn.hardHeadLive {Γ : LftCtx} {v : Value}
    (h : v.NoHardPendingIn Γ) : v.HardHeadLive Γ := by
  cases v with
  | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow =>
      simpa only [Value.NoHardPendingIn, Value.HardHeadLive] using h
  | mutBorrow =>
      simp only [Value.NoHardPendingIn] at h
      exact h.1
  | virtualMutLoan | resLoan | cyclicResLoan =>
      simp only [Value.NoHardPendingIn] at h
      exact ⟨h.1, h.2.1⟩
  | lit | var | tuple | deadMutBorrow | cyclicMutBorrow | fakeMutLoan | shrLoan
  | deadShrBorrow | activatedResLoan | activatedResBorrow | box | adt | bot | fnPtr
  | ifThenElse =>
      trivial

theorem Value.NoHardPendingIn.childAt {Γ : LftCtx} {v c : Value} {e : PathElem}
    (h : v.NoHardPendingIn Γ) (hc : v.childAt e = some c) : c.NoHardPendingIn Γ :=
  h.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

theorem Value.NoHardPendingIn.hardCovered {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} (h : v.NoHardPendingIn Γ) : v.HardCovered D Δ Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      subst hsize
      exact .node h.hardHeadLive fun e c hc =>
        ih (sizeOf c) (Value.sizeOf_childAt hc) (h.childAt hc) rfl

/-- A rewrite of the head of a node that keeps its children and the liveness of its
    hard lifetimes keeps it covered through its children. -/
theorem Value.HardCovered.of_head {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {old new : Value} (hhead : old.HardHeadLive Γ → new.HardHeadLive Γ)
    (hch : ∀ e c, new.childAt e = some c → old.childAt e = some c) :
    old.HardHeadLive Γ → (∀ e c, old.childAt e = some c → c.HardCovered D Δ Γ) →
      new.HardCovered D Δ Γ :=
  fun hh hc => .node (hhead hh) fun e c h => hc e c (hch e c h)

/-- The relaxed endability of the lifetime-ending pipeline: every named binding
    of the current frame is either endable (the reference's `endable`, which is
    what a BC ending provides), or has no *hard* head at all (no borrow or loan
    whose concrete lifetime dies), so that the ending never needs a give-back
    fact inside it, or has each dying hard head below an endable source
    (`Value.HardCovered`). The last two options are used when ending the fresh
    lifetime of `Eval-CallPtr-Body-Return`, where caller memory need not be
    endable: the binding receiving the output is covered by the output's BC
    supertype, the visible output type. -/
def Env.EndableOrNoHard (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {x : String} {v : Value},
    (.named x, v) ∈ Ω.curFrame.bindings →
      v.Endable D Δ Γ ∨ v.NoHardPendingIn Γ ∨ v.HardCovered D Δ Γ

theorem Endable.endableOrNoHard {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Endable D Δ Γ Ω) : Env.EndableOrNoHard D Δ Γ Ω :=
  fun hmem => Or.inl (h hmem)

/-- Invariant maintained while simulating `Reorg-EndLifetimes`.
    `Ω'_r` is the final BC environment fixed by the source derivation.

    The conditions are carried as **named fields**, in the order below.

    `endable` is the reference's own `endable(D, Δ, Γ.kill Α, Ω)`
    (`doc/Proofs/llbca.typ`, § Reorganizations), relaxed root by root to
    `NoHardPendingIn` (`Env.EndableOrNoHard`), and looks at the named
    bindings of the *current frame* only. Nothing more is needed: by
    `outerFrozen` a value outside the current frame has only `∅` or frozen
    lifetimes, while `group` keeps every frozen lifetime live after killing
    the predecessors of `Α`. Thus every borrow or loan whose concrete initial
    lifetime is dead in that target context lives in the current frame
    (`Env.lt_curFrame_of_envRead_mutBorrow`).

    `cyclicPairsSameFrame` is *derived*, not assumed: at phase entry it follows
    from `Env.ClosedCycles`, which the phase then drops, and it is what
    `outerFrozen` needs to survive `ReorgEnd-CyclicMutableBorrow` — see
    `Env.ReorgInvariant.restore_cyclicMutBorrow_at`. -/
structure Env.ReorgInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Alpha : Finset Lifetime) (Ω'_r : BC.Env) (Ω : Env) : Prop where
  /-- The hidden lifetimes of `Γ` are live (first point of `hidden_wf`). -/
  hiddenLive : Γ.hidden ⊆ Γ.live
  /-- The hidden lifetimes of `Γ` survive the killing of `Α` (they are unconstrained, and
      Reorg-EndLifetimes only ends visible lifetimes). -/
  hiddenKillLive : ∀ η ∈ Γ.hidden, BC.LftLive (Γ.toLftCtx.killSet Alpha) η
  /-- Killing the predecessors of `Α` preserves every frozen lifetime of `Γ`. -/
  group : BC.NoOutliveFrozen Γ Alpha
  /-- The reference's `endable(D, Δ, Γ.kill Α, Ω)`, relaxed root by root to
      "no hard head" (`Env.EndableOrNoHard`). -/
  endable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω
  /-- Every lifetime stored in the environment is valid. -/
  allValid : Env.AllValidLifetimes Γ Ω
  /-- The *outer frames are frozen* invariant. -/
  outerFrozen : Env.OuterFramesFrozen Γ Ω
  /-- The BC image of `Ω` still ends `Α` into the pinned `Ω'_r`. -/
  bcEnd : ∃ Ω' : BC.Env,
    Ω.toBC = Ω' ∧ BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω' Ω'_r
  /-- Environment well-formedness, at the permissive mode, under `Γ.killSet Α`. -/
  wellFormed : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true
  /-- Persistent anonymous bindings are droppable. -/
  anonDroppable : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω
  /-- A cyclic loan and its borrow stay in the same frame. -/
  cyclicPairsSameFrame : Env.CyclicPairsSameFrame Ω
  /-- Matching CRL and CRB reads agree on whether they are under a variable
      wrapper, separately from their current-frame/outer-frame parity. -/
  cyclicResPairsUnderVar : Env.CyclicResPairsUnderVar Ω
  /-- Every borrow-dependency cycle crosses a pointer indirection. -/
  borrowDepAcyclic : Ω.BorrowDepAcyclic
  /-- Points 1–2 of `hidden_wf(Γ, Ω)`: the hidden lifetimes are live, not frozen and
      unconstrained, and the hidden lists of `Ω` hold distinct hidden lifetimes
      (Lean-only, as `hiddenLive`). -/
  hiddenListsWf : Env.HiddenListsWf Γ Ω

/-- The lifetimes of the hidden lists of the environment stay live in `kill(Γ, Α)`: they are
    hidden (point 2 of `hidden_wf`) and hidden lifetimes survive the killing. -/
theorem Env.ReorgInvariant.listsLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω : Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {π : Path} {T : String} {n : Nat}
    {c : Bool} {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
    {ηs : List Lifetime} {p : Option BC.Value} (hr : EnvRead Ω π (.adt T n c a t u ηs p)) :
    ∀ η ∈ ηs, BC.LftLive (Γ.killSet Alpha) η := fun η hη =>
  hinv.hiddenKillLive η ((hinv.hiddenListsWf.2 _ _ _ _ _ _ _ _ _ hr).1 (List.mem_toFinset.mpr hη))

/-- The hidden lists of a value read in the environment are live in `kill(Γ, Α)`. -/
theorem Env.ReorgInvariant.hiddenLists_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω : Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {π : Path} {v : Value}
    (hr : EnvRead Ω π v) : ∀ η ∈ v.hiddenLists, BC.LftLive (Γ.killSet Alpha) η := fun η hη =>
  hinv.hiddenKillLive η ((hinv.hiddenListsWf.2.read hr).2 hη)

open Classical in
/-- The lifetimes of the hidden lists of a value read in the environment are unconstrained in
    `kill(Γ, Α)`. -/
theorem Env.ReorgInvariant.listsUnconstrained {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω : Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {π : Path} {v : Value}
    (hr : EnvRead Ω π v) : v.ListsUnconstrained (Γ.toLftCtx.killSet Alpha) := by
  intro x hx
  have hxh : x ∈ Γ.hidden := (hinv.hiddenListsWf.2.read hr).2 hx
  refine ⟨hinv.hiddenKillLive x hxh, fun c hc heq => ?_⟩
  exact (hinv.hiddenListsWf.1.2.2 c.shorter c.longer (Finset.mem_filter.mp hc).1).1 (heq ▸ hxh)

/-- Every value reachable in a well-formed environment is well-formed. -/
theorem Env.WellFormed.readValue {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      exact hroot.read hinner hwf.declsWf

theorem Env.WellFormed.crlCurrentForgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c)) :
    Forgettable D Δ Γ ∅ true v_c := by
  obtain ⟨Α, hw⟩ := hwf.readValue hread
  exact hw.2.2.2.2.1

theorem Env.WellFormedAndLive.wellFormed_of_envRead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : Path} {v : Value} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    (hread : EnvRead Ω ρ v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      exact hroot.read hinner hwf.declsWf

theorem Env.WellFormed.wellFormed_read {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      exact hroot.read hinner hwf.declsWf

theorem Env.AllValidLifetimes.read
    {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.AllValidLifetimes Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := h (b_mem, _) h_mem
      exact hroot.read hinner

theorem Env.WellFormedAndLive.allLive_read {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead) (hread : EnvRead Ω π v) :
    Value.AllValidLifetimes Γ v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hal := hwf.allLive (b_mem, _) h_mem
      exact hal.read hr

/-! ### Well-formedness of a value paired with an environment

`(v, Ω)` is well-formed iff the environment extended with an anonymous binding `_ ↦ v` is
well-formed (`Env.consAnon`, defined in `Env.lean`). The anonymous binder's type annotation is
immaterial to `Env.WellFormed` (whose conditions read binding *values*, not their annotations). -/

/-- `Γ ⊢ wellFormed (v, Ω)`. -/
def WellFormedVal (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (v : Value) (Ω : Env) : Prop :=
  Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω)

/-- Strong lifetime validity forbids an SB for a shared loan at the empty lifetime. -/
theorem Env.WellFormedAndLive.no_sharedBorrow_for_emptyLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {v : Value}
    (hinv : Env.WellFormedAndLive D Δ Γ Ω) (hl : EnvRead Ω π_l (.shrLoan vis ℓ none v)) :
    ∀ {π_b : Path} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      ¬ EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ) := by
  intro π_b α₀ τ₀ α τ hb
  obtain ⟨π_l', vis', β, v_l, hloan, hle, htype⟩ := hinv.sbToSl hb
  have hpos : π_l' = π_l := hinv.loanUnique hl hloan rfl rfl
  subst π_l'
  have heq := EnvRead.det hloan hl
  have hβ : β = none := by
    have he := congrArg (fun v : Value =>
      match v with | .shrLoan _ _ a _ => a | _ => none) heq
    exact he
  rw [hβ] at hle
  exact BC.LftLe.not_le_none (hinv.allLive.read hb).1 hle

end BorrowCheck.LLBCA

end
