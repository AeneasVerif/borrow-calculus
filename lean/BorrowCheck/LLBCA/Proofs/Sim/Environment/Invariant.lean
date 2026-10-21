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
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.LLBCA.Proofs.HasNoVariable
public import BorrowCheck.LLBCA.Proofs.TyVarCtx
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Defs
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLe)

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
        HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v_c τ_f
  /-- Every cyclic mutable borrow has a matching cyclic mutable loan, storing
      the same lifetime set `Α_c`. -/
  cmbToCml : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
        HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v_c τ_f
  /-- Pending reservations agree on both real lifetimes and both base contracts. -/
  rlToRb : ∀ {π_l : Path} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
      {τ_p_l τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      ∃ (π_b : Path) (res_b : Bool) (α_b : Lifetime) (β_b : Option Lifetime)
        (τ_p_b τ_f_b_0 τ_f_b : BC.Value) (τ_s_b : List BC.Value),
        EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_p_l τ_p_b ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_f_b τ_f_l
  rbToRl : ∀ {π_b : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Value} {τ_s_b : List BC.Value},
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      ∃ (π_l : Path) (res vis : Bool) (α_l β_l : Option Lifetime)
        (τ_p_l τ_f_l : BC.Value) (τ_s_l : List BC.Value) (v_c : Value),
        EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_p_l τ_p_b ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_f_b τ_f_l
  /-- CRB is the whole borrow; CRL retains its current value at the base snapshot type.
      Both halves of the pair store the same lifetime set `Α_c`. -/
  crlToCrb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β_l : Lifetime} {τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) →
      ∃ (π_b : Path) (β_b : Option Lifetime) (τ_f_b_0 τ_f_b τ_p : BC.Value)
        (τ_s_b : List BC.Value),
        EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) ∧
        HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v_c τ_p ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_f_b τ_f_l
  crbToCrl : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_f_b_0 τ_f_b τ_p : BC.Value} {τ_s_b : List BC.Value},
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) →
      ∃ (π_l : Path) (vis : Bool) (β_l : Lifetime) (τ_f_l : BC.Value)
        (τ_s_l : List BC.Value) (v_c : Value),
        EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) ∧
        HasTypeGhostPol D Δ Γ (.pm Γ) ∅ v_c τ_p ∧
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ_f_b τ_f_l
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
  bindingsWf := fun p hp => (h.bindingsWf p hp).mono_allowDead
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
    {Γ : LLBCA.LftCtx} {Ω : Env}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅)
    {π : Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) :
    ∃ Α : BC.LftSet, Forgettable D Δ Γ Α false v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf (b, _) hmem
      obtain ⟨Α, hbot⟩ := hroot.read hr
      exact ⟨Α, hbot.1.pkill⟩

private theorem Env.WellFormed.virtualBottomForgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : Env.WellFormed D Δ Γ Ω)
    {π : Path} {v : Value} {τ : BC.Value}
    (hread : EnvRead Ω π (.bot (some v) τ)) :
    ∃ Α : BC.LftSet, Forgettable D Δ Γ Α false v :=
  Env.virtualBottomForgettable_of_bindingsWf h.bindingsWf hread

/-- Persistent anonymous bindings must be droppable. Held tuple intermediates are represented by
    a separate prefix and are intentionally excluded from this predicate. -/
def Env.AnonDroppable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {b : Binder} {v : Value}, (b, v) ∈ Ω.bindings → b = .anon →
    ForgettablePol D Δ Γ (.pm Γ) ∅ false v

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
    ∃ Α' : BC.LftSet, HasTypeGhost D Δ (Γ.kill (some α₀)) Α' w τ_f := by
  obtain ⟨Α', htarget⟩ := hwf.read hread
  exact ⟨Α', SubtypeMixed.pkill htarget.2.2.1⟩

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
      exact hroot.vmlLinked hinner

private theorem Env.WellFormed.vmlTyped {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hwf : Ω.WellFormed D Δ Γ)
    {π : Path} {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs)) :
    ∃ Α : BC.LftSet, HasTypeGhost D Δ (Γ.kill (some α₀)) Α v τ_f := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      exact hroot.vmlTyped hinner

/-! ### UNICITY, derived per-kind forms

The merged `loanUnique`/`borrowUnique` fields imply the per-kind statements the
proofs use; a value has exactly one constructor, so two different kinds of loan
at the same path is already a contradiction. -/

namespace Env.WellFormed

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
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

/-- The structural simulation invariant, excluding cycle containment and
    counted acyclicity, carried as **named fields**. `held` is a distinguished prefix of
    intermediate operand results; only anonymous bindings in the persistent base
    `Ω` must be droppable. The last field is the *outer frames are frozen*
    invariant (`doc/Proofs/llbca.typ`, § Environments). -/
structure Env.CoreSimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  /-- The environment, with the held prefix, is well-formed and live. -/
  wellFormedAndLive : Env.WellFormedAndLive D Δ Γ (Env.consAnonList held Ω)
  /-- Persistent anonymous bindings are droppable. -/
  anonDroppable : Env.AnonDroppable D Δ Γ Ω
  /-- The *outer frames are frozen* invariant. -/
  outerFrozen : Env.OuterFramesFrozen Γ Ω

/-- Full simulation invariant: the core invariant, WF-CYCLE
    (`Env.ClosedCycles`), and counted borrow-dependency acyclicity over the
    environment together with its held intermediate values. -/
structure Env.SimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  /-- The structural part of the invariant. -/
  core : Env.CoreSimInvariant D Δ Γ held Ω
  /-- WF-CYCLE: every cyclic mutable loan lies inside its partner borrow. -/
  closedCycles : Env.ClosedCycles (Env.consAnonList held Ω)
  /-- Every borrow-dependency cycle crosses a pointer indirection. -/
  borrowDepAcyclic : (Env.consAnonList held Ω).BorrowDepAcyclic
  /-- Every ghost is frozen (`ghosts_frozen(Γ)`). -/
  ghostsFrozen : Γ.GhostsFrozen

/-- `ghosts_frozen(Γ)` implies `returned_ghost_min(Γ)`: no ghost is not frozen. -/
theorem LftCtx.GhostsFrozen.returnedGhostMin {Γ : LLBCA.LftCtx} (h : Γ.GhostsFrozen) :
    Γ.ReturnedGhostMin := by
  intro g hg
  exact absurd (h (Finset.mem_sdiff.mp hg).1) (Finset.mem_sdiff.mp hg).2

/-- The derived `returned_ghost_min(Γ)` of the simulation invariant. -/
theorem Env.SimInvariant.returnedGhostMin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) : Γ.ReturnedGhostMin :=
  h.ghostsFrozen.returnedGhostMin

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

/-- Proof-only: the endability evidence a subvalue `u` can provide for the hard
    heads below it: `u` is endable, or its BC view is below an endable type with
    valid lifetimes (an *endable source*). -/
def Value.EndableAnchor (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (u : Value) : Prop :=
  u.Endable D Δ Γ ∨
    ∃ τ' : BC.Value, BC.Subtype D Δ.toBC Γ ∅ u.toBC τ' ∧ τ'.Endable D Δ.toBC Γ ∧
      τ'.AllValidLifetimes Γ

/-- Proof-only (RC-23): every subvalue of `v` whose head is hard in `Γ` (a
    borrow or loan whose concrete lifetime is not live) lies below a subvalue
    that is an `EndableAnchor`. An endable value is its own anchor, and a value
    with no hard head pending needs none. -/
def Value.EndableOrNoHardDeep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (v : Value) : Prop :=
  ∀ ⦃P : PathElems⦄ ⦃w : Value⦄, Read v P w → ¬ w.HeadLive Γ →
    ∃ Q R u, P = Q ++ R ∧ Read v Q u ∧ u.EndableAnchor D Δ Γ

theorem Value.EndableOrNoHardDeep.of_anchor {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} (h : v.EndableAnchor D Δ Γ) :
    v.EndableOrNoHardDeep D Δ Γ :=
  fun P _ _ _ => ⟨[], P, v, rfl, Read.base rfl rfl, h⟩

theorem Value.EndableOrNoHardDeep.of_endable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} (h : v.Endable D Δ Γ) :
    v.EndableOrNoHardDeep D Δ Γ :=
  Value.EndableOrNoHardDeep.of_anchor (Or.inl h)

theorem Value.EndableOrNoHardDeep.of_noHard {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v : Value} (h : v.NoHardPendingIn Γ) :
    v.EndableOrNoHardDeep D Δ Γ :=
  fun _ _ hread hhard => absurd (h.read hread).headLive hhard

/-- A write below the head keeps the head, hence its hard lifetimes. -/
theorem Write.headLive_iff {Γ : BC.LftCtx} {v n out : Value} {e : PathElem}
    {P : PathElems} (h : Write v (e :: P) n out) : out.HeadLive Γ ↔ v.HeadLive Γ := by
  cases h with
  | base hP => cases hP
  | var hv _ ho | derefBox hv _ ho | derefMutBorrow hv _ ho | cyclicMutBorrow hv _ ho
  | virtualMutLoan hv _ ho | fakeMutLoan hv _ ho | bot hv _ ho | shrLoan hv _ ho
  | activatedResBorrow hv _ ho | resLoan hv _ ho | activatedResLoan hv _ ho
  | cyclicResLoan hv _ ho | ifThenElse hv _ ho =>
      subst hv ho
      exact Iff.rfl
  | fieldTuple hv _ _ ho | fieldAdt hv _ _ ho =>
      subst hv ho
      exact Iff.rfl

/-- The anchor of a hard head above or at the write position moves with the write. -/
private theorem Value.EndableOrNoHardDeep.transport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {root target new u : Value} {W Q R : PathElems}
    (hwrite : Write root W new target) (hW : W = Q ++ R) (hu : Read root Q u)
    (hanchor : ∀ {Q R : PathElems} {u u' : Value}, W = Q ++ R → Read root Q u →
      Write u R new u' → u.EndableAnchor D Δ Γ → u'.EndableAnchor D Δ Γ)
    (ha : u.EndableAnchor D Δ Γ) :
    ∃ u', Read target Q u' ∧ u'.EndableAnchor D Δ Γ := by
  rw [hW] at hwrite
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hwrite
  have heq : v₁ = u := Read.det hr₁ hu
  subst heq
  exact ⟨v₁', Write.readback hw₀, hanchor hW hr₁ hw₁ ha⟩

/-- **The deep endability survives a write**, provided the anchors above the write
    position survive it (`hanchor`), and the written value is deeply endable whenever
    the overwritten one is, has a live head, and has no anchor above it (`hnew`). -/
theorem Value.EndableOrNoHardDeep.write {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {root target old new : Value} {W : PathElems}
    (hsrc : root.EndableOrNoHardDeep D Δ Γ)
    (hread : Read root W old) (hwrite : Write root W new target)
    (hanchor : ∀ {Q R : PathElems} {u u' : Value}, W = Q ++ R → Read root Q u →
      Write u R new u' → u.EndableAnchor D Δ Γ → u'.EndableAnchor D Δ Γ)
    (hnew : old.HeadLive Γ → old.EndableOrNoHardDeep D Δ Γ →
      new.EndableOrNoHardDeep D Δ Γ) :
    target.EndableOrNoHardDeep D Δ Γ := by
  intro P w hr hhard
  rcases Write.read_cases hwrite hr with ⟨hdisj, hr₀⟩ | ⟨S, rfl, hrS⟩ |
      ⟨S, hWS, hS, old', hrold', hwold'⟩
  · obtain ⟨Q, R, u, rfl, hu, ha⟩ := hsrc hr₀ hhard
    by_cases hQW : Q <+: W
    · obtain ⟨R', hR'⟩ := hQW
      obtain ⟨u', hu', ha'⟩ := Value.EndableOrNoHardDeep.transport hwrite hR'.symm hu hanchor ha
      exact ⟨Q, R, u', rfl, hu', ha'⟩
    · have hWQ : ¬ W <+: Q := fun h => hdisj.1 (h.trans (List.prefix_append Q R))
      exact ⟨Q, R, u, rfl, (Write.read_disjoint_value hwrite ⟨hWQ, hQW⟩).mpr hu, ha⟩
  · by_cases hA : ∃ Q R u, W = Q ++ R ∧ Read root Q u ∧ u.EndableAnchor D Δ Γ
    · obtain ⟨Q, R, u, hQR, hu, ha⟩ := hA
      obtain ⟨u', hu', ha'⟩ := Value.EndableOrNoHardDeep.transport hwrite hQR hu hanchor ha
      exact ⟨Q, R ++ S, u', by rw [hQR, List.append_assoc], hu', ha'⟩
    · have hhead : old.HeadLive Γ := by
        by_contra hh
        exact hA (hsrc hread hh)
      have hold : old.EndableOrNoHardDeep D Δ Γ := by
        intro S' x hx hxh
        obtain ⟨Q, R, u, hQR, hu, ha⟩ := hsrc (Read.append hread hx) hxh
        rcases List.append_eq_append_iff.mp hQR with ⟨a', hQ, hS'⟩ | ⟨c', hW, hR⟩
        · obtain ⟨y, hy, hyu⟩ := Read.split (hQ ▸ hu)
          have hyo : y = old := Read.det hy hread
          subst hyo
          exact ⟨a', R, u, hS', hyu, ha⟩
        · exact absurd ⟨Q, c', u, hW, hu, ha⟩ hA
      obtain ⟨Q', R', u, hQR', hu, ha⟩ := hnew hhead hold hrS hhard
      exact ⟨W ++ Q', R', u, by rw [hQR', List.append_assoc],
        Read.append (Write.readback hwrite) hu, ha⟩
  · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hS
    have hhard' : ¬ old'.HeadLive Γ := fun h => hhard ((Write.headLive_iff hwold').mpr h)
    obtain ⟨Q, R, u, rfl, hu, ha⟩ := hsrc hrold' hhard'
    obtain ⟨u', hu', ha'⟩ := Value.EndableOrNoHardDeep.transport hwrite
      (by rw [hWS, List.append_assoc]) hu hanchor ha
    exact ⟨Q, R, u', rfl, hu', ha'⟩

/-- Writing a deeply endable value into a value without hard heads pending yields a
    deeply endable value. -/
theorem Value.EndableOrNoHardDeep.write_of_noHard {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {root target new : Value} {W : PathElems}
    (hsrc : root.NoHardPendingIn Γ) (hwrite : Write root W new target)
    (hnew : new.EndableOrNoHardDeep D Δ Γ) :
    target.EndableOrNoHardDeep D Δ Γ := by
  intro P w hr hhard
  rcases Write.read_cases hwrite hr with ⟨_, hr₀⟩ | ⟨S, rfl, hrS⟩ |
      ⟨S, _, hS, old', hrold', hwold'⟩
  · exact absurd (hsrc.read hr₀).headLive hhard
  · obtain ⟨Q', R', u, hQR', hu, ha⟩ := hnew hrS hhard
    exact ⟨W ++ Q', R', u, by rw [hQR', List.append_assoc],
      Read.append (Write.readback hwrite) hu, ha⟩
  · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hS
    exact absurd ((Write.headLive_iff hwold').mpr (hsrc.read hrold').headLive) hhard

/-- A value with the same children as a deeply endable value, a live head whenever the
    latter has one, and a BC view below it, is deeply endable. -/
theorem Value.EndableOrNoHardDeep.of_childAt_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {old new : Value}
    (hchild : ∀ e : PathElem, old.childAt e = new.childAt e)
    (hhead : old.HeadLive Γ → new.HeadLive Γ)
    (hend : old.Endable D Δ Γ → new.Endable D Δ Γ)
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hold : old.EndableOrNoHardDeep D Δ Γ) :
    new.EndableOrNoHardDeep D Δ Γ := by
  have hanchor : old.EndableAnchor D Δ Γ → new.EndableAnchor D Δ Γ := by
    rintro (h | ⟨τ', hsub, hτ, hτv⟩)
    · exact Or.inl (hend h)
    · exact Or.inr ⟨τ', .transRule hback hsub, hτ, hτv⟩
  intro P w hr hhard
  cases P with
  | nil =>
      have hw : w = new := Read.det hr (Read.base rfl rfl)
      subst hw
      obtain ⟨Q, R, u, hQR, hu, ha⟩ := hold (Read.base rfl rfl) (fun h => hhard (hhead h))
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hQR.symm
      have hu' : u = old := Read.det hu (Read.base rfl rfl)
      subst hu'
      exact ⟨[], [], w, rfl, Read.base rfl rfl, hanchor ha⟩
  | cons e S =>
      obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hr
      obtain ⟨Q, R, u, hQR, hu, ha⟩ :=
        hold (Read.cons_iff.mpr ⟨c, (hchild e).trans hc, hcS⟩) hhard
      cases Q with
      | nil =>
          have hu' : u = old := Read.det hu (Read.base rfl rfl)
          subst hu'
          exact ⟨[], e :: S, new, rfl, Read.base rfl rfl, hanchor ha⟩
      | cons e' Q' =>
          obtain ⟨c', hc', hc'Q⟩ := Read.cons_iff.mp hu
          exact ⟨e' :: Q', R, u, hQR,
            Read.cons_iff.mpr ⟨c', (hchild e').symm.trans hc', hc'Q⟩, ha⟩

/-- The relaxed endability of the lifetime-ending pipeline: every named binding
    of the current frame is deeply endable (`Value.EndableOrNoHardDeep`): each of
    its hard heads (a borrow or loan whose concrete lifetime dies) lies below an
    endable subvalue or an endable source. An endable binding (the reference's
    `endable`, which is what a BC ending provides) and a binding without hard
    heads are deeply endable. The relaxation is used when ending the fresh
    lifetime of `Eval-CallPtr-Body-Return`, where caller memory need not be
    endable and the written output is anchored by the visible output type. -/
def Env.EndableOrNoHard (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ {x : String} {v : Value},
    (.named x, v) ∈ Ω.curFrame.bindings → v.EndableOrNoHardDeep D Δ Γ

theorem Endable.endableOrNoHard {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Endable D Δ Γ Ω) : Env.EndableOrNoHard D Δ Γ Ω :=
  fun hmem => Value.EndableOrNoHardDeep.of_endable (h hmem)

/-- Invariant maintained while simulating `Reorg-EndLifetimes`.
    `Ω'_r` is the final BC environment fixed by the source derivation.

    The ten conditions are carried as **named fields**, in the order below.

    `endable` is the reference's own `endable(D, Δ, Γ.kill Α, Ω)`
    (`doc/Proofs/llbca.typ`, § Reorganizations), relaxed root by root to
    deep endability (`Env.EndableOrNoHard`, RC-23), and looks at the named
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
structure Env.ReorgInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx)
    (Alpha : Finset Lifetime) (Ω'_r : BC.Env) (Ω : Env) : Prop where
  /-- Killing the predecessors of `Α` preserves every frozen lifetime of `Γ`. -/
  group : BC.EndableLifetimeCtx Γ Alpha
  /-- The reference's `endable(D, Δ, Γ.kill Α, Ω)`, relaxed root by root to
      deep endability (`Env.EndableOrNoHard`). -/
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
      exact hroot.read hinner

theorem Env.WellFormed.crlCurrentForgettable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c)) :
    ForgettablePol D Δ Γ (.pm Γ) ∅ true v_c := by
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
      exact hroot.read hinner

theorem Env.WellFormed.wellFormed_read {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, v.WellFormed D Δ Γ Α true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b, _) hmem
      exact hroot.read hinner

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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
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
