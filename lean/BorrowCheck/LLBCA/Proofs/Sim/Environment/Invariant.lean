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
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ShcClosed
public import BorrowCheck.LLBCA.Proofs.HiddenRB
public import BorrowCheck.LLBCA.Proofs.Typing.ViewSat
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.LLBCA.Proofs.Linkage
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.LLBCA.Proofs.HasNoVariable
public import BorrowCheck.LLBCA.Proofs.TyVarCtx
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Defs
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport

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
    BC.LftLe Γ (some α₀) (some α) ∧ ∃ Α : BC.LftSet, subtypeSequence D Δ (.ext Γ) Α τ_f τs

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
      *current* type `τ_c` is compatible with the loan's *base future type* `τ_f`.

      Lean-only pairing clause (Re-review 10). The borrow's content is typed at
      its current type `τ_c` by its own `Value.WellFormed` clause, which
      `Subtype-CyclicMutableBorrow` re-establishes through its typing premise;
      the content is *not* typed at `τ_f`: subtyping the content may leave `τ_f`
      behind, and current-below-future is BC's end-time endability check
      (`ReorgEnd-CyclicMutableBorrow` builds its `subtypedValSequence` from the
      content), not a standing invariant. The link to `τ_f` is compatibility,
      which ignores lifetimes and is symmetric, so `τ_c ≤ τ'_c` preserves it.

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
        BC.Compat D τ_c τ_f
  /-- Every cyclic mutable borrow has a matching cyclic mutable loan, storing
      the same lifetime set `Α_c`, whose base future type is compatible with the
      borrow's current type (see `cmlToCmb`). -/
  cmbToCml : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
        BC.Compat D τ_c τ_f
  /-- Pending reservations agree on both real lifetimes and both base contracts. -/
  rlToRb : ∀ {π_l : Path} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
      {τ_p_l τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
      ∃ (π_b : Path) (res_b : Bool) (α_b : Lifetime) (β_b : Option Lifetime)
        (τ_p_b τ_f_b_0 τ_f_b : BC.Value) (τ_s_b : List BC.Value),
        EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ_p_l τ_p_b ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ_f_b τ_f_l
  rbToRl : ∀ {π_b : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Value} {τ_s_b : List BC.Value},
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
      ∃ (π_l : Path) (res vis : Bool) (α_l β_l : Option Lifetime)
        (τ_p_l τ_f_l : BC.Value) (τ_s_l : List BC.Value) (v_c : Value),
        EnvRead Ω π_l (.resLoan res ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ_p_l τ_p_b ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ_f_b τ_f_l
  /-- CRB is the whole borrow; CRL retains its current value, typed at some type
      compatible with the borrow's promised type `τ_p`.

      Lean-only pairing clause (Re-review 10, D-CRL), shaped as the mutable one
      (`cmlToCmb`): `Subtype-CyclicReservedLoan` subtypes the retained value
      without a typing premise, so the value is not kept typed at `τ_p`. Every
      value is typed at its own image (`HasType.refl`), and compatibility ignores
      lifetimes, so the clause survives content subtyping steps
      (`Value.ContentRel.weak_compat`).

      Both halves of the pair store the same lifetime set `Α_c`. -/
  crlToCrb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β_l : Lifetime} {τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) →
      ∃ (π_b : Path) (β_b : Option Lifetime) (τ_f_b_0 τ_f_b τ_p : BC.Value)
        (τ_s_b : List BC.Value),
        EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) ∧
        (∃ τ_c, HasType D Δ Γ ∅ v_c τ_c ∧ BC.Compat D τ_c τ_p) ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ_f_b τ_f_l
  crbToCrl : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_f_b_0 τ_f_b τ_p : BC.Value} {τ_s_b : List BC.Value},
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) →
      ∃ (π_l : Path) (vis : Bool) (β_l : Lifetime) (τ_f_l : BC.Value)
        (τ_s_l : List BC.Value) (v_c : Value),
        EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) ∧
        (∃ τ_c, HasType D Δ Γ ∅ v_c τ_c ∧ BC.Compat D τ_c τ_p) ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ_f_b τ_f_l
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
      borrow's initial type. The borrow may be nested inside its matching loan.

      Lean-only: the shared view is required *up to the saturation of the hidden constraints*
      (`SharedSubtypeVT.UpToSat`): in every extension of `Γ` by orderings of a lifetime not
      hidden below a hidden one in which the hidden constraints justified inside the loan's
      value, below the lifetimes not hidden under `α₀`, hold (`Value.SatBelow`). A give-back below a live shared loan (ReorgEnd-MutableBorrow-Kill) and
      `shc_close` create views that need hidden constraints only Reorg-AddHiddenConstraint
      steps add; at a saturated context the view holds in `Γ` itself
      (`SharedSubtypeVTB.UpToSat.here`).

      Lean-only: the view is bounded (`SharedSubtypeVTB U`): its SharedSubtype-Lower nodes
      are bounded by the lifetime of an enclosing shared loan and the initial lifetimes crossed
      in between, all of which outlive `α₀`; the logical read from the enclosing loan ends at
      the loan itself (`Value.BoundAtLoan Ω U (SL(ℓ, β, v_l))`, positional, so that it can be
      transported along environment changes); the saturation is also required below those
      bounds (`Value.SatBelowBound`). -/
  sbToSl : ∀ {π_b : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ (π_l : Path) (vis : Bool) (β : Option Lifetime) (v_l : Value),
        EnvRead Ω π_l (.shrLoan vis ℓ β v_l) ∧ LftLe Γ (some α₀) β ∧
        ∃ U : List (Option Lifetime), (∀ u ∈ U, LftLe Γ (some α₀) u) ∧
          Value.BoundAtLoan Ω U (.shrLoan vis ℓ β v_l) ∧
          SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v_l τ₀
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
  /-- Lean-only (P-SHV): the retained value of a cyclic mutable borrow is typed at
      the base future type `τ_f` of its cyclic mutable loan, hence shared-subtypes
      every future view of that loan (`HasType.sharedView`).

      `cmbToCml` only links the borrow's current type to `τ_f` by compatibility,
      because `Subtype-CyclicMutableBorrow` may subtype the retained value away
      from `τ_f`. The simulation never takes such a content step: its
      `Reorg-Subtype` case keeps the retained value
      (`Env.CyclicContentsTransport`), so the retained value stays below the
      loan's views. -/
  cmbContent : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
        HasType D Δ Γ ∅ v_c τ_f
  /-- Lean-only (P-SHV): the retained value of a cyclic reserved loan is typed at
      the promised type `τ_p` of its cyclic reserved borrow. `crlToCrb` only
      types it at some type compatible with `τ_p`, because
      `Subtype-CyclicReservedLoan` may subtype it; the simulation keeps it (see
      `cmbContent`). -/
  crlContent : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β_l : Lifetime} {τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) →
      ∃ (π_b : Path) (β_b : Option Lifetime) (τ_f_b_0 τ_f_b τ_p : BC.Value)
        (τ_s_b : List BC.Value),
        EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) ∧
        HasType D Δ Γ ∅ v_c τ_p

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
  cmbContent := h.cmbContent
  crlContent := h.crlContent

/-- The two Lean-only content conjuncts of `Env.WellFormed` (P-SHV): `cmbContent` and
    `crlContent`, stated on their own so that a step can take them as a separate obligation. -/
def Env.CyclicContents (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  (∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (π_l : Path) (vis : Bool) (α : Option Lifetime)
        (τ_f : BC.Value) (τs : List BC.Value),
        EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
        HasType D Δ Γ ∅ v_c τ_f) ∧
  (∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β_l : Lifetime} {τ_f_l : BC.Value} {τ_s_l : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c) →
      ∃ (π_b : Path) (β_b : Option Lifetime) (τ_f_b_0 τ_f_b τ_p : BC.Value)
        (τ_s_b : List BC.Value),
        EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b) ∧
        HasType D Δ Γ ∅ v_c τ_p)

/-- A step from `Ω` to `Ω'` keeps the retained values of the cyclic families up to typing:
    every cyclic mutable borrow (cyclic reserved loan) of `Ω'` comes from one of `Ω` with the
    same identifier and cycle set (and fixed lifetime), whose retained value types the new one at
    every type. This is how a `Reorg-Subtype` step that never subtypes a retained value
    (`Subtype-CyclicMutableBorrow` / `-CyclicReservedLoan` with an identity content step)
    preserves the content conjuncts `Env.WellFormed.cmbContent` / `crlContent` (P-SHV). -/
def Env.CyclicContentsKept (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  (∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c' : Value},
      EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c') →
      ∃ (π₀ : Path) (β₀ : Option Lifetime) (σ_p_0 σ_p σ_c_0 σ_c : BC.Value) (c : Value),
        EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c β₀ σ_p_0 σ_p σ_c_0 σ_c c) ∧
        ∀ {τ : BC.Value}, HasType D Δ Γ ∅ c τ → HasType D Δ Γ ∅ c' τ) ∧
  (∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {c' : Value},
      EnvRead Ω' π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c') →
      ∃ (π₀ : Path) (vis₀ : Bool) (β' : Lifetime) (σ_f : BC.Value) (σs : List BC.Value)
        (c : Value),
        EnvRead Ω π₀ (.cyclicResLoan vis₀ ℓ Α_c β₀ β' σ_f σs c) ∧
        ∀ {τ : BC.Value}, HasType D Δ Γ ∅ c τ → HasType D Δ Γ ∅ c' τ)

theorem Env.WellFormed.cyclicContents {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead) :
    Ω.CyclicContents D Δ Γ :=
  ⟨h.cmbContent, h.crlContent⟩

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
    ∃ Α : BC.LftSet, Forgettable₀ D Δ (.ext Γ) Α false v := by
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
    ∃ Α : BC.LftSet, Forgettable₀ D Δ (.ext Γ) Α false v :=
  Env.virtualBottomForgettable_of_bindingsWf h.bindingsWf hread h.declsWf

/-- Persistent anonymous bindings must be droppable. Held tuple intermediates are represented by
    a separate prefix and are intentionally excluded from this predicate. -/
def Env.AnonDroppable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {b : Binder} {v : Value}, (b, v) ∈ Ω.bindings → b = .anon →
    Forgettable₀ D Δ (.ext Γ) ∅ false v

private theorem Value.WellFormed.vmlLinked {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} (hwf : v.WellFormed D Δ Γ Α) :
    ∀ {P : PathElems} {α₀ α : Lifetime} {w : Value}
      {τ_f : BC.Value} {τs : List BC.Value},
      Read v P (.virtualMutLoan α₀ α w τ_f τs) → D.WellFormed →
      BC.LftLe Γ (some α₀) (some α) ∧
        ∃ Α' : BC.LftSet, subtypeSequence D Δ (.ext Γ) Α' τ_f τs := by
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
      ∃ Α : BC.LftSet, subtypeSequence D Δ (.ext Γ) Α τ_f τs := by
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
  | resBorrow | activatedResLoan | ghost | activatedResBorrow | cyclicResBorrow =>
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
  | resLoan | activatedResLoan | ghost | activatedResBorrow | cyclicResLoan =>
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
    (`Env.ClosedCycles`), counted borrow-dependency acyclicity, and the
    well-formedness of the hidden lifetimes, validity and closure of the hidden
    constraints and coverage of the cyclic sets, over the environment together
    with its held intermediate values. With no held values, this is the
    reference's `sim_inv` (`doc/Proofs/llbca.typ`, § Simulation of BC), which
    the reference names without stating, apart from its conjuncts
    `hidden_wf(Γ, Ω)`, `hidden_constraints_valid(Γ, Ω)`, `shc_closed(Γ, Ω)` and
    `cyclic_sets_covered(Γ, Ω)`. -/
structure Env.SimInvariant (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  /-- The structural part of the invariant. -/
  core : Env.CoreSimInvariant D Δ Γ held Ω
  /-- WF-CYCLE: every cyclic mutable loan lies inside its partner borrow. -/
  closedCycles : Env.ClosedCycles (Env.consAnonList held Ω)
  /-- Every borrow-dependency cycle crosses a pointer indirection. -/
  borrowDepAcyclic : (Env.consAnonList held Ω).BorrowDepAcyclic
  /-- The hidden lifetimes are well formed: `hidden_wf(Γ, Ω)`
      (`doc/Proofs/llbca.typ`, § Lifetime contexts). -/
  hiddenWf : HiddenWf D Γ (Env.consAnonList held Ω)
  /-- The hidden constraints are valid: `hidden_constraints_valid(Γ, Ω)`
      (`doc/Proofs/llbca.typ`, § Lifetime contexts). -/
  hiddenConstraintsValid : HiddenConstraintsValid Γ (Env.consAnonList held Ω)
  /-- The sets of the cyclic pairs are covered: `cyclic_sets_covered(Γ, Ω)`
      (`doc/Proofs/llbca.typ`, § Lifetime contexts). -/
  cyclicSetsCovered : CyclicSetsCovered Γ (Env.consAnonList held Ω)
  /-- The hidden constraints are closed: `shc_closed(Γ, Ω)`
      (`doc/Proofs/llbca.typ`, § Lifetime contexts). The reference lists it before
      `cyclic_sets_covered(Γ, Ω)`; it comes last here so that the positional patterns of the
      other fields are unchanged. -/
  shcClosed : ShcClosed Γ (Env.consAnonList held Ω)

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
  | deadShrBorrow | activatedResLoan | ghost | activatedResBorrow | box | adt | bot | fnPtr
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

/-- Lean-only: the stored set `Α_c` of a cyclic pair is *covered* by the anchor index
    `Α_l`: every member is dead, kept in `Α_l`, or below a member of `Α_l` that BC sees
    (`reports/exadt-cyclic-pair.md` §3, the clause of `cyclic_sets_covered(Γ, Ω)` at one
    anchor set). -/
def CyclicSetCoveredBy (Γ : LftCtx) (Α_c Α_l : BC.LftSet) : Prop :=
  ∀ γ ∈ Α_c, BC.LftDead Γ γ ∨ γ ∈ Α_l ∨
    ∃ x, some x ∈ Α_l ∧ BC.LftLe Γ γ (some x) ∧ x ∈ Γ.toBC.live

/-- Lean-only: the cyclic sets are covered at the anchor index the well-formedness descent
    reaches (`Env.alphaAt`): the cyclic loan's own place for a cyclic mutable pair, the
    `filter_{Γ,β₀}` of the cyclic borrow's place for a cyclic reserved pair. It is the form
    of `cyclic_sets_covered(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Lifetime contexts) at the
    canonical anchor sets, the ones the cyclic restorations write at. -/
def Env.CyclicSetsCoveredAt (Γ : LftCtx) (Ω : Env) : Prop :=
  (∀ ⦃π_b π_l : Path⦄ {ℓ : LoanId} {Α_c : BC.LftSet} {β α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c : Value} {vis : Bool},
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    CyclicSetCoveredBy Γ Α_c (Ω.alphaAt Γ π_l)) ∧
  (∀ ⦃π_l π_b : Path⦄ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Value} {τs τs' : List BC.Value}
      {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') →
    CyclicSetCoveredBy Γ Α_c (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b)))

/-- Lean-only: the BC types of every backward sequence transport the lifetime-ending phase
    runs (the transported value's own BC view and the stored target views of its partner)
    do not mention the hidden lifetimes of the transported value. The pairs are those of
    the restorations: a mutable borrow's retained value with its loan's future views, a
    virtual mutable loan's value with its own future views, a cyclic mutable borrow's
    retained value with its loan's future views, the current value of a reserved (resp.
    cyclic reserved) loan with its borrow's promised views, and the current value of a
    cyclic reserved loan with its own future views (the second transport of the nested
    reserved return). The last clause records the same for a (non-cyclic) reserved loan's
    future views, which become the stored views of the mutable (resp. cyclic) pair its
    activation (resp. cyclic cut) creates. -/
def Env.TransportHiddenFree (Ω : Env) : Prop :=
  (∀ ⦃π_b π_l : Path⦄ {ℓ : LoanId} {α₀ α₀' α_l : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c : Value} {vis : Bool},
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead Ω π_l (.mutLoan vis ℓ α₀' α_l τ_f τs) →
    ∀ σ ∈ v_c.toBC :: τ_f :: τs, Disjoint σ.lifetimes v_c.hiddenAdt) ∧
  (∀ ⦃π : Path⦄ {α₀ α : Lifetime} {v : Value} {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
    ∀ σ ∈ v.toBC :: τ_f :: τs, Disjoint σ.lifetimes v.hiddenAdt) ∧
  (∀ ⦃π_b π_l : Path⦄ {ℓ : LoanId} {Α_c Α_c' : BC.LftSet} {β α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c : Value} {vis : Bool},
    EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c' α τ_f τs) →
    ∀ σ ∈ v_c.toBC :: τ_f :: τs, Disjoint σ.lifetimes v_c.hiddenAdt) ∧
  (∀ ⦃π_l π_b : Path⦄ {res res_b vis : Bool} {ℓ : LoanId} {α₀ α₀' β₀ β₀' α_b : Lifetime}
      {α β β_b : Option Lifetime} {τ_p τ_f p f_0 f : BC.Value} {τs ts : List BC.Value}
      {current : Value},
    EnvRead Ω π_l (.resLoan res ℓ α₀ α τ_p current vis β₀ β τ_f τs) →
    EnvRead Ω π_b (.resBorrow res_b ℓ α₀' α_b p ts β₀' β_b f_0 f) →
    ∀ σ ∈ current.toBC :: p :: ts, Disjoint σ.lifetimes current.hiddenAdt) ∧
  (∀ ⦃π_l π_b : Path⦄ {vis : Bool} {ℓ : LoanId} {Α_c Α_c' : BC.LftSet} {β₀ β₀' β : Lifetime}
      {β_b : Option Lifetime} {τ_f f_0 f p : BC.Value} {τs ts : List BC.Value}
      {current : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs current) →
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c' β₀' β_b f_0 f p ts) →
    ∀ σ ∈ current.toBC :: p :: ts, Disjoint σ.lifetimes current.hiddenAdt) ∧
  (∀ ⦃π : Path⦄ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {current : Value},
    EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs current) →
    ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes current.hiddenAdt) ∧
  (∀ ⦃π : Path⦄ {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value} {τs : List BC.Value} {current : Value},
    EnvRead Ω π (.resLoan res ℓ α₀ α τ_p current vis β₀ β τ_f τs) →
    ∀ σ ∈ τ_f :: τs, Disjoint σ.lifetimes current.hiddenAdt)

/-- Lean-only conjuncts of the reorganization invariant about the hidden lifetimes and the
    cyclic sets (main-agent decisions in `reports/exadt-proof-progress.md`, "cyclic-pair (P)
    sites" items 2–3 and "after transport session" item 1). -/
structure Env.ReorgHiddenInv (Γ : LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop where
  /-- `hidden(Ω) ⊆ hidden(Γ)` (a conjunct of `hidden_wf`; as sets, retained lists
      included). -/
  hiddenSub : Ω.hiddenOf.toFinset ⊆ Γ.hidden
  /-- The ADT hidden lists of `Ω` are pairwise distinct (the distinctness conjuncts of
      `hidden_wf`). -/
  hiddenDistinct : Ω.HiddenListsDistinct
  /-- The cyclic sets are covered at their canonical anchor indices. -/
  cyclicCover : Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω
  /-- The BC types of the restorations' transports are free of the transported value's
      hidden lifetimes. -/
  transportFree : Env.TransportHiddenFree Ω
  /-- The reserved-borrow conjunct of `hidden_wf` (L-RB, `HiddenWf.rbs`) for the reserved
      borrows of `Ω`, in the ending context `kill(Γ, Α)` (where the restorations' subtyping
      steps run, so that their orderings compose). -/
  hiddenRBs : Env.HiddenRBs (Γ.killSet Alpha) Ω
  /-- The future-view conjunct of `hidden_wf` (`HiddenWf.futureViews`) for the stored contents
      of `Ω` and every one of their views, in the ending context `kill(Γ, Α)` (where the
      restorations along these views run). -/
  futureViews : Env.HiddenFutureViews (Γ.killSet Alpha) Ω

private theorem subset_foldl_union {α : Type} (f : α → Finset Lifetime) (l : List α)
    (s : Finset Lifetime) : s ⊆ l.foldl (fun acc a => acc ∪ f a) s := by
  induction l generalizing s with
  | nil => exact subset_refl _
  | cons u us ih => exact Finset.subset_union_left.trans (ih _)

private theorem mem_subset_foldl_union {α : Type} (f : α → Finset Lifetime) {l : List α}
    {a : α} (ha : a ∈ l) (s : Finset Lifetime) : f a ⊆ l.foldl (fun acc a => acc ∪ f a) s := by
  induction l generalizing s with
  | nil => cases ha
  | cons u us ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Finset.subset_union_right.trans (subset_foldl_union f _ _)
      · exact ih ha _

/-- The hidden lifetimes of a value read inside `v` are hidden in `v`. -/
theorem Read.hiddenAdt_subset {v w : Value} {P : PathElems} (h : Read v P w) :
    w.hiddenAdt ⊆ v.hiddenAdt := by
  induction h with
  | base _ hv => subst hv; exact subset_refl _
  | var hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | derefBox hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | derefMutBorrow hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | cyclicMutBorrow hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | virtualMutLoan hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | fakeMutLoan hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | bot hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | shrLoan hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | activatedResBorrow hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | resLoan hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | activatedResLoan hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | ghost hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | cyclicResLoan hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih
  | fieldTuple hv hi _ _ ih =>
      subst hv
      simp only [Value.hiddenAdt]
      exact ih.trans (mem_subset_foldl_union Value.hiddenAdt (List.mem_of_getElem? hi) _)
  | fieldAdt hv hi _ _ ih =>
      subst hv
      simp only [Value.hiddenAdt]
      exact ih.trans ((mem_subset_foldl_union Value.hiddenAdt (List.mem_of_getElem? hi) _).trans
        Finset.subset_union_left)
  | ifThenElse hv _ _ ih => subst hv; simpa only [Value.hiddenAdt] using ih

/-- The hidden lifetimes of a value read in `Ω` are hidden in `Ω`. -/
theorem EnvRead.hiddenAdt_subset {Ω : Env} {π : Path} {w : Value} (h : EnvRead Ω π w) :
    w.hiddenAdt ⊆ Ω.hiddenAdt := by
  cases h with
  | base hlook hread =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      exact hread.hiddenAdt_subset.trans
        (mem_subset_foldl_union (fun bv : Binder × Value => bv.2.hiddenAdt) hmem ∅)

private theorem retained_le_foldl_values {vs : List Value} {w : Value} (hw : w ∈ vs)
    (acc : Multiset Lifetime) :
    w.retained ≤ vs.foldl (fun acc v => acc + v.retained) acc := by
  have hge : ∀ (us : List Value) (a : Multiset Lifetime),
      a ≤ us.foldl (fun acc v => acc + v.retained) a := by
    intro us
    induction us with
    | nil => intro a; exact le_refl _
    | cons u us ih => intro a; exact (Multiset.le_add_right _ _).trans (ih _)
  induction vs generalizing acc with
  | nil => cases hw
  | cons u us ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (Multiset.le_add_left _ _).trans (hge _ _)
      · exact ih hw _

/-- The retained lifetimes of a value read inside `v` are retained in `v`. -/
theorem Read.retained_le {v w : Value} {P : PathElems} (h : Read v P w) :
    w.retained ≤ v.retained := by
  induction h with
  | base _ hv => subst hv; exact le_refl _
  | var hv _ _ ih | derefBox hv _ _ ih | derefMutBorrow hv _ _ ih | cyclicMutBorrow hv _ _ ih
  | virtualMutLoan hv _ _ ih | fakeMutLoan hv _ _ ih | bot hv _ _ ih | shrLoan hv _ _ ih
  | activatedResBorrow hv _ _ ih | resLoan hv _ _ ih | cyclicResLoan hv _ _ ih
  | ifThenElse hv _ _ ih =>
      subst hv
      simpa only [Value.retained] using ih
  | activatedResLoan hv _ _ ih | ghost hv _ _ ih =>
      subst hv
      simp only [Value.retained]
      exact ih.trans (Multiset.le_add_right _ _)
  | fieldTuple hv hi _ _ ih | fieldAdt hv hi _ _ ih =>
      subst hv
      simp only [Value.retained]
      exact ih.trans (retained_le_foldl_values (List.mem_of_getElem? hi) _)

/-- The hidden lifetimes of a value read inside `v` are hidden in `v`. -/
theorem Read.hiddenOf_le {v w : Value} {P : PathElems} (h : Read v P w) :
    w.hiddenOf ≤ v.hiddenOf :=
  add_le_add (Finset.val_le_iff.mpr h.hiddenAdt_subset) h.retained_le

private theorem mem_foldl_add_hiddenOf {x : Lifetime} :
    ∀ (l : List (Binder × Value)) (acc : Multiset Lifetime),
      x ∈ l.foldl (fun acc bv => acc + bv.2.hiddenOf) acc ↔
        x ∈ acc ∨ ∃ bv ∈ l, x ∈ bv.2.hiddenOf
  | [], acc => by simp
  | bv :: l, acc => by
      rw [List.foldl_cons, mem_foldl_add_hiddenOf l, Multiset.mem_add]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

/-- A lifetime of `hidden(Ω)` is hidden in one of the bound values. -/
theorem Env.mem_hiddenOf {Ω : Env} {x : Lifetime} :
    x ∈ Ω.hiddenOf ↔ ∃ i v, Ω.lookup i = some v ∧ x ∈ v.hiddenOf := by
  unfold Env.hiddenOf
  rw [mem_foldl_add_hiddenOf]
  constructor
  · rintro (h | ⟨bv, hm, hx⟩)
    · simp at h
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      exact ⟨i, bv.2, by simp only [Env.lookup, hi, Option.map_some], hx⟩
  · rintro ⟨i, v, hl, hx⟩
    obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
    exact Or.inr ⟨(b, v), hb, hx⟩

/-- A lifetime of `hidden(Ω)` is hidden in one of the bindings. -/
theorem Env.mem_hiddenOf_bindings {Ω : Env} {x : Lifetime} :
    x ∈ Ω.hiddenOf ↔ ∃ bv ∈ Ω.bindings, x ∈ bv.2.hiddenOf := by
  unfold Env.hiddenOf
  rw [mem_foldl_add_hiddenOf]
  simp

private theorem mem_foldl_union_hiddenAdt {x : Lifetime} :
    ∀ (l : List (Binder × Value)) (acc : Finset Lifetime),
      x ∈ l.foldl (fun acc bv => acc ∪ bv.2.hiddenAdt) acc →
        x ∈ acc ∨ ∃ bv ∈ l, x ∈ bv.2.hiddenAdt
  | [], _, hx => Or.inl hx
  | bv :: l, acc, hx => by
      rcases mem_foldl_union_hiddenAdt l _ hx with hx | ⟨bv', hm, hx'⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨bv, List.mem_cons_self, hx⟩
      · exact Or.inr ⟨bv', List.mem_cons_of_mem _ hm, hx'⟩

/-- `hidden_adt(Ω) ⊆ hidden(Ω)` (as sets). -/
theorem Env.hiddenAdt_subset_hiddenOf (Ω : Env) : Ω.hiddenAdt ⊆ Ω.hiddenOf.toFinset := by
  intro x hx
  rcases mem_foldl_union_hiddenAdt Ω.bindings ∅ hx with hx | ⟨bv, hm, hxv⟩
  · exact absurd hx (Finset.notMem_empty _)
  · exact Multiset.mem_toFinset.mpr (Env.mem_hiddenOf_bindings.mpr
      ⟨bv, hm, Multiset.mem_add.mpr (Or.inl hxv)⟩)

/-- `hidden(Ω) ⊆ S` (as sets) holds binding by binding. -/
theorem Env.hiddenOf_toFinset_subset_iff {Ω : Env} {S : Finset Lifetime} :
    Ω.hiddenOf.toFinset ⊆ S ↔ ∀ i v, Ω.lookup i = some v → v.hiddenOf.toFinset ⊆ S := by
  constructor
  · intro h i v hl x hx
    exact h (Multiset.mem_toFinset.mpr (Env.mem_hiddenOf.mpr
      ⟨i, v, hl, Multiset.mem_toFinset.mp hx⟩))
  · intro h x hx
    obtain ⟨i, v, hl, hxv⟩ := Env.mem_hiddenOf.mp (Multiset.mem_toFinset.mp hx)
    exact h i v hl (Multiset.mem_toFinset.mpr hxv)

/-- The hidden lifetimes of a value read in `Ω` are hidden in `Ω` (as sets). -/
theorem EnvRead.hiddenOf_subset {Ω : Env} {π : Path} {w : Value} (h : EnvRead Ω π w) :
    w.hiddenOf.toFinset ⊆ Ω.hiddenOf.toFinset := by
  cases h with
  | base hlook hread =>
      intro x hx
      exact Multiset.mem_toFinset.mpr (Env.mem_hiddenOf.mpr ⟨_, _, hlook,
        Multiset.mem_of_le hread.hiddenOf_le (Multiset.mem_toFinset.mp hx)⟩)

/-- Under `hidden_wf`, the hidden lifetimes of a value read in `Ω` are hidden in `Γ`. -/
theorem HiddenWf.hiddenOf_hidden {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {π : Path} {w : Value}
    (h : HiddenWf D Γ Ω) (hr : EnvRead Ω π w) : ∀ a ∈ w.hiddenOf, a ∈ Γ.hidden :=
  fun _ ha => h.2.1.2.2 (hr.hiddenOf_subset (Multiset.mem_toFinset.mpr ha))

/-- Under `hidden_wf`, the hidden lifetimes of a binding of `Ω` are hidden in `Γ`. -/
theorem HiddenWf.hiddenOf_hidden_of_mem {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env}
    {p : Binder × Value} (h : HiddenWf D Γ Ω) (hp : p ∈ Ω.bindings) :
    ∀ a ∈ p.2.hiddenOf, a ∈ Γ.hidden :=
  fun _ ha => h.2.1.2.2 (Multiset.mem_toFinset.mpr (Env.mem_hiddenOf_bindings.mpr ⟨p, hp, ha⟩))

/-- Under the reorganization invariant, the hidden lifetimes of a value read in `Ω` are
    hidden in `Γ`. -/
theorem Env.ReorgHiddenInv.hiddenOf_hidden {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    {π : Path} {w : Value} (h : Env.ReorgHiddenInv Γ Alpha Ω) (hr : EnvRead Ω π w) :
    ∀ a ∈ w.hiddenOf, a ∈ Γ.hidden :=
  fun _ ha => h.hiddenSub (hr.hiddenOf_subset (Multiset.mem_toFinset.mpr ha))

/-- Containment of hidden lifetimes descends along reads. -/
theorem Read.hiddenOf_mem {H : Finset Lifetime} {v w : Value} {P : PathElems}
    (h : ∀ a ∈ v.hiddenOf, a ∈ H) (hr : Read v P w) : ∀ a ∈ w.hiddenOf, a ∈ H :=
  fun a ha => h a (Multiset.mem_of_le hr.hiddenOf_le ha)

/-- A value with the ADT hidden lists of `v` and retained lifetimes among the hidden lifetimes
    of `v` has its hidden lifetimes in every set containing those of `v`. -/
theorem Value.hiddenOf_mem_of_hiddenAdtM_eq {H : Finset Lifetime} {v w : Value}
    (hM : w.hiddenAdtM = v.hiddenAdtM) (hret : ∀ a ∈ w.retained, a ∈ v.hiddenOf)
    (h : ∀ a ∈ v.hiddenOf, a ∈ H) : ∀ a ∈ w.hiddenOf, a ∈ H := by
  intro a ha
  rw [Value.hiddenOf, Multiset.mem_add] at ha
  rcases ha with ha | ha
  case inl =>
    apply h a
    rw [Value.hiddenOf, Multiset.mem_add, Finset.mem_val, ← Value.mem_hiddenAdtM, ← hM,
      Value.mem_hiddenAdtM]
    exact Or.inl (Finset.mem_val.mp ha)
  case inr => exact h a (hret a ha)

/-- The non-layout lifetimes of a value read inside `v` occur in `v`. -/
theorem Read.lifetimesNL_subset {v w : Value} {P : PathElems} (h : Read v P w) :
    w.lifetimesNL ⊆ v.lifetimesNL := by
  induction h with
  | base _ hv => subst hv; exact subset_refl _
  | var hv _ _ ih | derefBox hv _ _ ih =>
      subst hv
      simpa only [Value.lifetimesNL] using ih
  | derefMutBorrow hv _ _ ih | cyclicMutBorrow hv _ _ ih | virtualMutLoan hv _ _ ih
  | fakeMutLoan hv _ _ ih | bot hv _ _ ih | shrLoan hv _ _ ih | activatedResBorrow hv _ _ ih
  | resLoan hv _ _ ih | activatedResLoan hv _ _ ih | ghost hv _ _ ih | cyclicResLoan hv _ _ ih
  | ifThenElse hv _ _ ih =>
      subst hv
      intro x hx
      have hx' := ih hx
      simp only [Value.lifetimesNL, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
  | fieldTuple hv hi _ _ ih =>
      subst hv
      simp only [Value.lifetimesNL]
      exact ih.trans (mem_subset_foldl_union Value.lifetimesNL (List.mem_of_getElem? hi) _)
  | fieldAdt hv hi _ _ ih =>
      subst hv
      simp only [Value.lifetimesNL]
      exact ih.trans ((mem_subset_foldl_union Value.lifetimesNL (List.mem_of_getElem? hi) _).trans
        (Finset.subset_union_right.trans Finset.subset_union_left))

/-- The non-layout lifetimes of a value read in `Ω` occur in `lifetimes_nl(Ω)`. -/
theorem EnvRead.lifetimesNL_subset {Ω : Env} {π : Path} {w : Value} (h : EnvRead Ω π w) :
    w.lifetimesNL ⊆ Ω.lifetimesNL := by
  cases h with
  | base hlook hread =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      exact hread.lifetimesNL_subset.trans
        (mem_subset_foldl_union (fun bv : Binder × Value => bv.2.lifetimesNL) hmem ∅)

/-- The non-layout lifetimes of a binding of `Ω` occur in `lifetimes_nl(Ω)`. -/
theorem Env.lifetimesNL_subset_lifetimesNL {Ω : Env} {p : Binder × Value}
    (hp : p ∈ Ω.bindings) : p.2.lifetimesNL ⊆ Ω.lifetimesNL :=
  mem_subset_foldl_union (fun bv : Binder × Value => bv.2.lifetimesNL) hp ∅

mutual
/-- The retained lifetimes of a value occur in it outside layout annotations. -/
theorem Value.retained_subset_lifetimesNL : ∀ {v : Value}, ∀ x ∈ v.retained, x ∈ v.lifetimesNL
  | .lit .., x, hx | .mutLoan .., x, hx | .cyclicMutLoan .., x, hx | .shrBorrow .., x, hx
  | .deadShrBorrow .., x, hx | .resBorrow .., x, hx | .cyclicResBorrow .., x, hx
  | .bot none _, x, hx | .fnPtr .., x, hx => by simp [Value.retained] at hx
  | .deadMutBorrow _ _ _ _ _ ηs, x, hx => by
      simp only [Value.retained, Multiset.mem_coe] at hx
      simp [Value.lifetimesNL, hx]
  | .var _ v, x, hx => by
      simpa only [Value.lifetimesNL] using
        Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
  | .box v, x, hx => by
      simpa only [Value.lifetimesNL] using
        Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
  | .mutBorrow _ _ _ _ _ v, x, hx => by
      have h := Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
      simp [Value.lifetimesNL, h]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, x, hx => by
      have h := Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
      simp [Value.lifetimesNL, h]
  | .virtualMutLoan _ _ v _ _, x, hx => by
      have h := Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
      simp [Value.lifetimesNL, h]
  | .fakeMutLoan _ v, x, hx => by
      have h := Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
      simp [Value.lifetimesNL, h]
  | .shrLoan _ _ _ v, x, hx => by
      have h := Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
      simp [Value.lifetimesNL, h]
  | .activatedResBorrow _ _ _ _ v, x, hx => by
      have h := Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
      simp [Value.lifetimesNL, h]
  | .resLoan _ _ _ _ _ v _ _ _ _ _, x, hx => by
      have h := Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
      simp [Value.lifetimesNL, h]
  | .cyclicResLoan _ _ _ _ _ _ _ v, x, hx => by
      have h := Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
      simp [Value.lifetimesNL, h]
  | .bot (some v) _, x, hx => by
      have h := Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
      simp [Value.lifetimesNL, h]
  | .ifThenElse _ _ v _ _, x, hx => by
      have h := Value.retained_subset_lifetimesNL (v := v) x (by simpa only [Value.retained] using hx)
      simp [Value.lifetimesNL, h]
  | .activatedResLoan _ _ _ _ _ v ηs, x, hx => by
      simp only [Value.retained, Multiset.mem_add, Multiset.mem_coe] at hx
      rcases hx with hx | hx
      · have h := Value.retained_subset_lifetimesNL (v := v) x hx
        simp [Value.lifetimesNL, h]
      · simp [Value.lifetimesNL, hx]
  | .ghost v ηs, x, hx => by
      simp only [Value.retained, Multiset.mem_add, Multiset.mem_coe] at hx
      rcases hx with hx | hx
      · have h := Value.retained_subset_lifetimesNL (v := v) x hx
        simp [Value.lifetimesNL, h]
      · simp [Value.lifetimesNL, hx]
  | .tuple vs, x, hx => by
      simp only [Value.lifetimesNL]
      exact Values.retained_subset_lifetimesNL vs 0 ∅ (fun _ hy => absurd hy (Multiset.notMem_zero _))
        x (by simpa only [Value.retained] using hx)
  | .adt _ _ _ _ _ vs _, x, hx => by
      have h := Values.retained_subset_lifetimesNL vs 0 ∅
        (fun _ hy => absurd hy (Multiset.notMem_zero _)) x (by simpa only [Value.retained] using hx)
      simp only [Value.lifetimesNL, Finset.mem_union]
      exact Or.inl (Or.inr h)

/-- `Value.retained_subset_lifetimesNL`, folded over a list of values. -/
theorem Values.retained_subset_lifetimesNL :
    ∀ (vs : List Value) (acc : Multiset Lifetime) (s : Finset Lifetime), (∀ x ∈ acc, x ∈ s) →
      ∀ x ∈ vs.foldl (fun acc v => acc + v.retained) acc,
        x ∈ vs.foldl (fun acc v => acc ∪ v.lifetimesNL) s
  | [], _, _, hacc, x, hx => hacc x hx
  | v :: vs, acc, s, hacc, x, hx => by
      simp only [List.foldl_cons] at hx ⊢
      exact Values.retained_subset_lifetimesNL vs _ _ (fun y hy => by
        rcases Multiset.mem_add.mp hy with hy | hy
        · exact Finset.mem_union_left _ (hacc y hy)
        · exact Finset.mem_union_right _ (Value.retained_subset_lifetimesNL y hy)) x hx
end

private theorem foldl_union_mono {β : Type} {f g : β → Finset Lifetime} :
    ∀ (l : List β) {s t : Finset Lifetime}, s ⊆ t → (∀ b ∈ l, f b ⊆ g b) →
      l.foldl (fun acc b => acc ∪ f b) s ⊆ l.foldl (fun acc b => acc ∪ g b) t
  | [], _, _, hst, _ => hst
  | b :: l, _, _, hst, h => by
      simp only [List.foldl_cons]
      exact foldl_union_mono l (Finset.union_subset_union hst (h b List.mem_cons_self))
        (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

private theorem bcFoldl_lifetimes_subset (τs : List BC.Value) :
    τs.foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) ∅ ⊆
      τs.foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.allLifetimes) ∅ :=
  foldl_union_mono τs subset_rfl (fun τ _ => BC.Value.lifetimes_subset_allLifetimes τ)

mutual
/-- `lifetimes_nl(v) ⊆ lifetimes(v)`. -/
theorem Value.lifetimesNL_subset_allLifetimes : ∀ v : Value, v.lifetimesNL ⊆ v.allLifetimes
  | .lit .. => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact subset_rfl
  | .var _ v => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Value.lifetimesNL_subset_allLifetimes v
  | .box v => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Value.lifetimesNL_subset_allLifetimes v
  | .ghost v _ => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Value.lifetimesNL_subset_allLifetimes v) subset_rfl
  | .tuple vs => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Values.lifetimesNL_subset_allLifetimes vs subset_rfl
  | .mutLoan _ _ _ _ τ_f τs => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union subset_rfl (BC.Value.lifetimes_subset_allLifetimes τ_f))
        (bcFoldl_lifetimes_subset τs)
  | .mutBorrow _ _ _ τ_p_0 τ_p v => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union subset_rfl subset_rfl)
        (BC.Value.lifetimes_subset_allLifetimes τ_p_0))
        (BC.Value.lifetimes_subset_allLifetimes τ_p))
        (Value.lifetimesNL_subset_allLifetimes v)
  | .deadMutBorrow _ τ_p_0 τ_p τ_c_0 τ_c _ => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union subset_rfl
          (BC.Value.lifetimes_subset_allLifetimes τ_p_0))
          (BC.Value.lifetimes_subset_allLifetimes τ_p))
          (BC.Value.lifetimes_subset_allLifetimes τ_c_0))
          (BC.Value.lifetimes_subset_allLifetimes τ_c)) subset_rfl
  | .cyclicMutLoan _ _ _ _ τ_f τs => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union subset_rfl subset_rfl)
        (BC.Value.lifetimes_subset_allLifetimes τ_f)) (bcFoldl_lifetimes_subset τs)
  | .cyclicMutBorrow _ _ _ τ_p_0 τ_p τ_c_0 τ_c v => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union
          (Finset.union_subset_union subset_rfl subset_rfl)
          (BC.Value.lifetimes_subset_allLifetimes τ_p_0))
          (BC.Value.lifetimes_subset_allLifetimes τ_p))
          (BC.Value.lifetimes_subset_allLifetimes τ_c_0))
          (BC.Value.lifetimes_subset_allLifetimes τ_c))
          (Value.lifetimesNL_subset_allLifetimes v)
  | .virtualMutLoan _ _ v τ_f τs => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union subset_rfl (Value.lifetimesNL_subset_allLifetimes v))
        (BC.Value.lifetimes_subset_allLifetimes τ_f)) (bcFoldl_lifetimes_subset τs)
  | .fakeMutLoan _ v => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union subset_rfl (Value.lifetimesNL_subset_allLifetimes v)
  | .shrLoan _ _ _ v => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union subset_rfl (Value.lifetimesNL_subset_allLifetimes v)
  | .shrBorrow _ _ τ₀ _ τ => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union subset_rfl (BC.Value.lifetimes_subset_allLifetimes τ₀))
        subset_rfl) (BC.Value.lifetimes_subset_allLifetimes τ)
  | .adt _ _ cons _ τs vs _ => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      have hτs : (if cons = true then ∅ else
          τs.foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) ∅) ⊆
          τs.foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.allLifetimes) ∅ := by
        split_ifs
        · exact Finset.empty_subset _
        · exact bcFoldl_lifetimes_subset τs
      exact Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union subset_rfl hτs)
        (Values.lifetimesNL_subset_allLifetimes vs subset_rfl)) subset_rfl
  | .deadShrBorrow _ τ₀ τ => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union subset_rfl (BC.Value.lifetimes_subset_allLifetimes τ₀))
        (BC.Value.lifetimes_subset_allLifetimes τ)
  | .resBorrow _ _ _ _ τ_p τs _ _ τ_f_0 τ_f => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union subset_rfl subset_rfl)
          (BC.Value.lifetimes_subset_allLifetimes τ_p))
          (BC.Value.lifetimes_subset_allLifetimes τ_f_0))
          (BC.Value.lifetimes_subset_allLifetimes τ_f)) (bcFoldl_lifetimes_subset τs)
  | .activatedResBorrow _ τ_p _ τ_f v => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union subset_rfl subset_rfl)
        (BC.Value.lifetimes_subset_allLifetimes τ_p))
        (BC.Value.lifetimes_subset_allLifetimes τ_f)) (Value.lifetimesNL_subset_allLifetimes v)
  | .cyclicResBorrow _ _ _ _ τ_f_0 τ_f τ_p τs => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union
          (Finset.union_subset_union subset_rfl subset_rfl) subset_rfl)
          (BC.Value.lifetimes_subset_allLifetimes τ_f_0))
          (BC.Value.lifetimes_subset_allLifetimes τ_f))
          (BC.Value.lifetimes_subset_allLifetimes τ_p)) (bcFoldl_lifetimes_subset τs)
  | .resLoan _ _ _ _ τ_p v _ _ _ τ_f τs => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union
          (Finset.union_subset_union subset_rfl subset_rfl) subset_rfl)
          (BC.Value.lifetimes_subset_allLifetimes τ_p))
          (Value.lifetimesNL_subset_allLifetimes v))
          (BC.Value.lifetimes_subset_allLifetimes τ_f)) (bcFoldl_lifetimes_subset τs)
  | .activatedResLoan _ τ_p τ_c _ τ_f v _ => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union
          (Finset.union_subset_union subset_rfl subset_rfl)
          (BC.Value.lifetimes_subset_allLifetimes τ_p))
          (BC.Value.lifetimes_subset_allLifetimes τ_c))
          (BC.Value.lifetimes_subset_allLifetimes τ_f))
          (Value.lifetimesNL_subset_allLifetimes v)) subset_rfl
  | .cyclicResLoan _ _ _ _ _ τ_f τs v => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union subset_rfl subset_rfl)
        (BC.Value.lifetimes_subset_allLifetimes τ_f))
        (Value.lifetimesNL_subset_allLifetimes v)) (bcFoldl_lifetimes_subset τs)
  | .bot none τ => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.empty_subset _
  | .bot (some v) τ => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact (Value.lifetimesNL_subset_allLifetimes v).trans Finset.subset_union_right
  | .fnPtr _ τs τ_fn τ_fn_0 => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (bcFoldl_lifetimes_subset τs)
        (BC.Value.lifetimes_subset_allLifetimes τ_fn))
        (BC.Value.lifetimes_subset_allLifetimes τ_fn_0)
  | .ifThenElse _ _ v τ_i_0 τ => by
      simp only [Value.lifetimesNL, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union
        (Value.lifetimesNL_subset_allLifetimes v) (BC.Value.lifetimes_subset_allLifetimes τ_i_0))
        (BC.Value.lifetimes_subset_allLifetimes τ)

/-- `Value.lifetimesNL_subset_allLifetimes`, folded over a list of values. -/
theorem Values.lifetimesNL_subset_allLifetimes :
    ∀ (vs : List Value) {s t : Finset Lifetime}, s ⊆ t →
      vs.foldl (fun acc v => acc ∪ v.lifetimesNL) s ⊆ vs.foldl (fun acc v => acc ∪ v.allLifetimes) t
  | [], _, _, hst => hst
  | v :: vs, _, _, hst => by
      simp only [List.foldl_cons]
      exact Values.lifetimesNL_subset_allLifetimes vs
        (Finset.union_subset_union hst (Value.lifetimesNL_subset_allLifetimes v))
end

/-- `lifetimes_nl(Ω) ⊆ lifetimes(Ω)`. -/
theorem Env.lifetimesNL_subset_lifetimeSet (Ω : Env) : Ω.lifetimesNL ⊆ Ω.lifetimeSet :=
  foldl_union_mono Ω.bindings subset_rfl
    (fun bv _ => Value.lifetimesNL_subset_allLifetimes bv.2)

/-- A lifetime BC sees after killing is not hidden before. -/
theorem LftCtx.not_hidden_of_mem_killSet_toBC_live {Γ : LftCtx} {A : Finset Lifetime}
    {x : Lifetime} (hx : x ∈ (Γ.killSet A).toBC.live) : x ∉ Γ.hidden := by
  intro hh
  simp only [LftCtx.toBC, LftCtx.killSet, Finset.mem_sdiff, Finset.mem_inter] at hx
  exact hx.2 ⟨hh, hx.1⟩

/-- A covered cyclic set retargets to its anchor index, the cover being hidden in no value
    whose hidden lifetimes are hidden in `Γ`. -/
theorem CyclicSetCoveredBy.retargetHidden {Γ : LftCtx} {A : Finset Lifetime}
    {Α_c Α_l : BC.LftSet} {S : Finset Lifetime}
    (h : CyclicSetCoveredBy (Γ.killSet A) Α_c Α_l) (hS : S ⊆ Γ.hidden) :
    AlphaRetargetHidden (Γ.killSet A) S Α_c Α_l := by
  intro γ hγ
  rcases h γ hγ with hdead | hmem | ⟨x, hx, hle, hlive⟩
  · exact Or.inl hdead
  · exact Or.inr (Or.inl hmem)
  · refine Or.inr (Or.inr ⟨some x, hx, ?_, hle⟩)
    intro a ha haS
    cases ha
    exact LftCtx.not_hidden_of_mem_killSet_toBC_live hlive (hS haS)

/-- One more projection of an environment read. -/
theorem EnvRead.snoc {Ω : Env} {π : Path} {v w : Value} {e : PathElem}
    (h : EnvRead Ω π v) (hr : Read v [e] w) : EnvRead Ω (π ++ [e]) w := by
  cases π with
  | mk pos projs => exact EnvRead.append h hr

/-- Lean-only: the index an `OuterSharedLoans` walk accumulates in `Γ` is kept in the anchor
    index `Env.alphaAt` of the walk's end in any weaker context `Γ'`, up to members dead in
    `Γ'`, provided its starting index is kept in the anchor index of its start. -/
theorem OuterSharedLoans.kept_alphaAt {Γ Γ' : LftCtx} (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    {Ω : Env} {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {P : Projs}
    (hwalk : OuterSharedLoans Γ Ω Α π v P Α' π') :
    EnvRead Ω π v →
    (∀ β ∈ Α, β ∈ Ω.alphaAt Γ' π ∨ BC.LftDead Γ' β) →
    ∀ β ∈ Α', β ∈ Ω.alphaAt Γ' π' ∨ BC.LftDead Γ' β := by
  induction hwalk with
  | base hP =>
      intro _ hΑ
      exact hΑ
  | ifThenElse hv _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.ifThenElse rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simpa only [Value.alphaAt] using hΑ
  | derefBox hv _ _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.derefBox rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simpa only [Value.alphaAt] using hΑ
  | @derefMutBorrow Α _ π _ _ _ _ α₀ _ _ _ _ _ hv _ _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simp only [Value.alphaAt]
      intro β hβ
      rcases BC.LftSet.filterLe_ctxLe hΓ β hβ with hmem | hdead
      · obtain ⟨hlv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hmem
        rcases hΑ γ hγ with hγ' | hγd
        · exact Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hlv, hle, γ, hγ', hβγ⟩)
        · exact Or.inr (hγd.leDead hβγ)
      · exact Or.inr hdead
  | enterSharedLoan hv _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.shrLoan rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simp only [Value.alphaAt]
      intro β hβ
      split
      · next hvis =>
        rw [if_pos hvis] at hβ
        rcases Finset.mem_insert.mp hβ with rfl | hβ'
        · exact Or.inl (Finset.mem_insert_self _ _)
        · rcases hΑ β hβ' with hmem | hdead
          · exact Or.inl (Finset.mem_insert_of_mem hmem)
          · exact Or.inr hdead
      · next hvis =>
        rw [if_neg hvis] at hβ
        exact hΑ β hβ
  | enterVirtualMutLoan hv _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simpa only [Value.alphaAt] using hΑ
  | enterFakeMutLoan hv _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simpa only [Value.alphaAt] using hΑ
  | cyclicMutLoan hv hb _ ih =>
      intro _ _
      refine ih (hb.snoc (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hb]
      simp only [Value.alphaAt]
      intro β hβ
      exact Or.inl hβ
  | cyclicResBorrow hv _ hl _ ih =>
      intro _ _
      refine ih (hl.snoc (Read.cyclicResLoan rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hl]
      simp only [Value.alphaAt]
      intro β hβ
      exact Or.inl hβ
  | enterVirtualBottom hv _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.bot rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simpa only [Value.alphaAt] using hΑ
  | enterActivatedResBorrow hv _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.activatedResBorrow rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simpa only [Value.alphaAt] using hΑ
  | @enterResLoan Α _ π _ _ _ _ _ _ α₀ _ _ _ _ _ _ _ hv _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.resLoan rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simp only [Value.alphaAt]
      intro β hβ
      rcases BC.LftSet.filterLe_ctxLe hΓ β hβ with hmem | hdead
      · obtain ⟨hlv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hmem
        rcases hΑ γ hγ with hγ' | hγd
        · exact Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hlv, hle, γ, hγ', hβγ⟩)
        · exact Or.inr (hγd.leDead hβγ)
      · exact Or.inr hdead
  | enterActivatedResLoan hv _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.activatedResLoan rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simpa only [Value.alphaAt] using hΑ
  | enterGhost hv _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.ghost rfl rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simpa only [Value.alphaAt] using hΑ
  | fieldTuple hv hi _ _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.fieldTuple rfl hi rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simpa only [Value.alphaAt, hi] using hΑ
  | fieldAdt hv hf _ _ ih =>
      intro hread hΑ
      subst hv
      refine ih (hread.snoc (Read.fieldAdt rfl hf rfl (Read.base rfl rfl))) ?_
      rw [Env.alphaAt_append hread]
      simpa only [Value.alphaAt, hf] using hΑ

/-- Lean-only: `cyclic_sets_covered(Γ, Ω)` at some anchor set yields the coverage at the
    canonical anchor indices `Env.alphaAt`, in the context in which the lifetimes `A` are
    killed (the entry of the lifetime-ending phase). -/
theorem CyclicSetsCovered.coveredAt_killSet {Γ : LftCtx} {Ω : Env} (A : Finset Lifetime)
    (h : CyclicSetsCovered Γ Ω) : Env.CyclicSetsCoveredAt (Γ.killSet A) Ω := by
  have hΓ : BC.Ctx.Le Γ.toLftCtx (Γ.killSet A).toLftCtx := by
    simpa only [LftCtx.killSet_toLftCtx] using BC.Ctx.Le.killSet_self Γ.toLftCtx A
  have hcover : ∀ {Α_c Α_l Α_k : BC.LftSet},
      (∀ β ∈ Α_l, β ∈ Α_k ∨ BC.LftDead (Γ.killSet A) β) →
      (∀ γ ∈ Α_c, BC.LftDead Γ γ ∨ γ ∈ Α_l ∨
        ∃ x, some x ∈ Α_l ∧ BC.LftLe Γ γ (some x) ∧ x ∈ Γ.toBC.live) →
      CyclicSetCoveredBy (Γ.killSet A) Α_c Α_k := by
    intro Α_c Α_l Α_k hkept hcov γ hγ
    rcases hcov γ hγ with hdead | hmem | ⟨x, hx, hle, hlive⟩
    · exact Or.inl (hΓ.lftDead hdead)
    · rcases hkept γ hmem with hk | hd
      · exact Or.inr (Or.inl hk)
      · exact Or.inl hd
    · have hle' : BC.LftLe (Γ.killSet A) γ (some x) := hΓ.lftLe hle
      rcases hkept (some x) hx with hk | hd
      · by_cases hxk : x ∈ (Γ.killSet A).live
        · refine Or.inr (Or.inr ⟨x, hk, hle', ?_⟩)
          have hxh : x ∉ Γ.hidden := LftCtx.not_hidden_of_toBC_live hlive
          simp only [LftCtx.toBC, LftCtx.killSet, Finset.mem_sdiff, Finset.mem_inter]
          exact ⟨hxk, fun hh => hxh hh.1⟩
        · exact Or.inl ((BC.LftDead.mem hxk).leDead hle')
      · exact Or.inl (hd.leDead hle')
  constructor
  · intro π_b π_l ℓ Α_c β α τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c vis hb hl
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ := h.1 π_b ℓ Α_c β τ_p_0 τ_p τ_c_0
      τ_c v_c π_l vis α τ_f τs hb hl
    exact hcover (hwalk.kept_alphaAt hΓ hsrc (fun _ hβ => absurd hβ (Finset.notMem_empty _)))
      hcov
  · intro π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c hl hb
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ := h.2 π_l vis ℓ Α_c β₀ β τ_f τs v_c
      π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    have hkept := hwalk.kept_alphaAt hΓ hsrc (fun _ hβ => absurd hβ (Finset.notMem_empty _))
    refine hcover ?_ hcov
    intro δ hδ
    rcases BC.LftSet.filterLe_ctxLe hΓ δ hδ with hmem | hdead
    · obtain ⟨hlv, hle, γ, hγ, hδγ⟩ := BC.LftSet.mem_filterLe.mp hmem
      rcases hkept γ hγ with hγ' | hγd
      · exact Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hlv, hle, γ, hγ', hδγ⟩)
      · exact Or.inr (hγd.leDead hδγ)
    · exact Or.inr hdead

/-- The cyclic values: cyclic mutable borrows and loans, cyclic reserved loans and borrows. -/
def Value.IsCyclic : Value → Prop
  | .cyclicMutBorrow .. | .cyclicMutLoan .. | .cyclicResLoan .. | .cyclicResBorrow .. => True
  | _ => False

/-- A cyclic value holds its loan. -/
theorem Value.IsCyclic.loans_ne {v : Value} (h : v.IsCyclic) : v.loans ≠ [] := by
  cases v with
  | cyclicMutBorrow => simp [Value.loans]
  | cyclicMutLoan => simp [Value.loans]
  | cyclicResLoan => simp [Value.loans]
  | cyclicResBorrow => simp [Value.loans]
  | _ => exact h.elim

/-- An `OuterSharedLoans` walk relocates along a path map that commutes with projections
    and transports the reads of the cyclic values of the environment (the only reads of a
    walk). -/
theorem OuterSharedLoans.relocate {Γ : LftCtx} {Ω Ω' : Env} (f : Path → Path)
    (hf : ∀ (π : Path) (Q : PathElems), f (π ++ Q) = f π ++ Q)
    (hr : ∀ {π : Path} {v : Value}, v.IsCyclic → EnvRead Ω π v → EnvRead Ω' (f π) v)
    {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {P : Projs}
    (h : OuterSharedLoans Γ Ω Α π v P Α' π') :
    OuterSharedLoans Γ Ω' Α (f π) v P Α' (f π') := by
  induction h with
  | base hP => exact .base hP
  | ifThenElse hv _ ih =>
      rw [hf] at ih
      exact .ifThenElse hv ih
  | derefBox hv hP _ ih =>
      rw [hf] at ih
      exact .derefBox hv hP ih
  | derefMutBorrow hv hP _ ih =>
      rw [hf] at ih
      exact .derefMutBorrow hv hP ih
  | enterSharedLoan hv _ ih =>
      rw [hf] at ih
      exact .enterSharedLoan hv ih
  | enterVirtualMutLoan hv _ ih =>
      rw [hf] at ih
      exact .enterVirtualMutLoan hv ih
  | enterFakeMutLoan hv _ ih =>
      rw [hf] at ih
      exact .enterFakeMutLoan hv ih
  | cyclicMutLoan hv hb _ ih =>
      rw [hf] at ih
      exact .cyclicMutLoan hv (hr trivial hb) ih
  | cyclicResBorrow hv hP hl _ ih =>
      rw [hf] at ih
      exact .cyclicResBorrow hv hP (hr trivial hl) ih
  | enterVirtualBottom hv _ ih =>
      rw [hf] at ih
      exact .enterVirtualBottom hv ih
  | enterActivatedResBorrow hv _ ih =>
      rw [hf] at ih
      exact .enterActivatedResBorrow hv ih
  | enterResLoan hv _ ih =>
      rw [hf] at ih
      exact .enterResLoan hv ih
  | enterActivatedResLoan hv _ ih =>
      rw [hf] at ih
      exact .enterActivatedResLoan hv ih
  | enterGhost hv _ ih =>
      rw [hf] at ih
      exact .enterGhost hv ih
  | fieldTuple hv hi hP _ ih =>
      rw [hf] at ih
      exact .fieldTuple hv hi hP ih
  | fieldAdt hv hf' hP _ ih =>
      rw [hf] at ih
      exact .fieldAdt hv hf' hP ih

/-- `cyclic_sets_covered(Γ, Ω)` depends only on the reads of the environment. -/
theorem CyclicSetsCovered.of_envRead_iff {Γ : LftCtx} {Ω Ω' : Env}
    (hr : ∀ {π : Path} {v : Value}, EnvRead Ω' π v ↔ EnvRead Ω π v)
    (h : CyclicSetsCovered Γ Ω) : CyclicSetsCovered Γ Ω' := by
  constructor
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ :=
      h.1 π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs (hr.mp hb) (hr.mp hl)
    exact ⟨π_src, v_src, P_src, Α_l, hr.mpr hsrc, hwalk.relocate id (fun _ _ => rfl) (fun _ h => hr.mpr h), hcov⟩
  · intro π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ :=
      h.2 π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' (hr.mp hl) (hr.mp hb)
    exact ⟨π_src, v_src, P_src, Α_b, hr.mpr hsrc, hwalk.relocate id (fun _ _ => rfl) (fun _ h => hr.mpr h), hcov⟩


/-- `cyclic_sets_covered` transports along a relocation of the environment: a path map
    commuting with projections that carries every read forward and along which every read of
    a cyclic value comes from the source. -/
theorem CyclicSetsCovered.relocate {Γ : LftCtx} {Ω Ω' : Env} (f : Path → Path)
    (hf : ∀ (π : Path) (Q : PathElems), f (π ++ Q) = f π ++ Q)
    (hfwd : ∀ {π : Path} {v : Value}, EnvRead Ω π v → EnvRead Ω' (f π) v)
    (hback : ∀ {π : Path} {v : Value}, v.IsCyclic → EnvRead Ω' π v →
      ∃ π₀, EnvRead Ω π₀ v ∧ f π₀ = π)
    (h : CyclicSetsCovered Γ Ω) : CyclicSetsCovered Γ Ω' := by
  constructor
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl
    obtain ⟨π_b₀, hb₀, -⟩ := hback (by trivial) hb
    obtain ⟨π_l₀, hl₀, rfl⟩ := hback (by trivial) hl
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ :=
      h.1 π_b₀ ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l₀ vis α τ_f τs hb₀ hl₀
    exact ⟨f π_src, v_src, P_src, Α_l, hfwd hsrc, hwalk.relocate f hf (fun _ h => hfwd h), hcov⟩
  · intro π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    obtain ⟨π_l₀, hl₀, -⟩ := hback (by trivial) hl
    obtain ⟨π_b₀, hb₀, rfl⟩ := hback (by trivial) hb
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ :=
      h.2 π_l₀ vis ℓ Α_c β₀ β τ_f τs v_c π_b₀ β_b τ_b_0 τ_b τ_p τs' hl₀ hb₀
    exact ⟨f π_src, v_src, P_src, Α_b, hfwd hsrc, hwalk.relocate f hf (fun _ h => hfwd h), hcov⟩

/-- An `OuterSharedLoans` walk of `Γ` from `Α` is matched, along the same path, by a walk of
    `Γ'` from any `B ⊇ Α` accumulating a superset, when the filters of `Γ'` contain those
    of `Γ`. -/
theorem OuterSharedLoans.mono_ctx {Γ Γ' : LftCtx} {Ω : Env}
    (hfilter : ∀ (μ : Option Lifetime) (A B : BC.LftSet), A ⊆ B →
      BC.LftSet.filterLe Γ μ A ⊆ BC.LftSet.filterLe Γ' μ B)
    {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {P : Projs}
    (h : OuterSharedLoans Γ Ω Α π v P Α' π') :
    ∀ {B : BC.LftSet}, Α ⊆ B → ∃ B', OuterSharedLoans Γ' Ω B π v P B' π' ∧ Α' ⊆ B' := by
  induction h with
  | base hP =>
      intro B hAB
      exact ⟨B, .base hP, hAB⟩
  | ifThenElse hv _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih hAB
      exact ⟨B', .ifThenElse hv hw, hs⟩
  | derefBox hv hP _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih hAB
      exact ⟨B', .derefBox hv hP hw, hs⟩
  | derefMutBorrow hv hP _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih (hfilter _ _ _ hAB)
      exact ⟨B', .derefMutBorrow hv hP hw, hs⟩
  | @enterSharedLoan Α Α' π π' v v₀ vis ℓ α P hv _ ih =>
      intro B hAB
      have hsub : (if vis then insert α Α else Α) ⊆ (if vis then insert α B else B) := by
        cases vis with
        | true => exact Finset.insert_subset_insert _ hAB
        | false => exact hAB
      obtain ⟨B', hw, hs⟩ := ih hsub
      exact ⟨B', .enterSharedLoan hv hw, hs⟩
  | enterVirtualMutLoan hv _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih hAB
      exact ⟨B', .enterVirtualMutLoan hv hw, hs⟩
  | enterFakeMutLoan hv _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih hAB
      exact ⟨B', .enterFakeMutLoan hv hw, hs⟩
  | cyclicMutLoan hv hb _ ih =>
      intro B _
      obtain ⟨B', hw, hs⟩ := ih (subset_refl _)
      exact ⟨B', .cyclicMutLoan hv hb hw, hs⟩
  | cyclicResBorrow hv hP hl _ ih =>
      intro B _
      obtain ⟨B', hw, hs⟩ := ih (subset_refl _)
      exact ⟨B', .cyclicResBorrow hv hP hl hw, hs⟩
  | enterVirtualBottom hv _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih hAB
      exact ⟨B', .enterVirtualBottom hv hw, hs⟩
  | enterActivatedResBorrow hv _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih hAB
      exact ⟨B', .enterActivatedResBorrow hv hw, hs⟩
  | enterResLoan hv _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih (hfilter _ _ _ hAB)
      exact ⟨B', .enterResLoan hv hw, hs⟩
  | enterActivatedResLoan hv _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih hAB
      exact ⟨B', .enterActivatedResLoan hv hw, hs⟩
  | enterGhost hv _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih hAB
      exact ⟨B', .enterGhost hv hw, hs⟩
  | fieldTuple hv hi hP _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih hAB
      exact ⟨B', .fieldTuple hv hi hP hw, hs⟩
  | fieldAdt hv hf hP _ ih =>
      intro B hAB
      obtain ⟨B', hw, hs⟩ := ih hAB
      exact ⟨B', .fieldAdt hv hf hP hw, hs⟩

/-- `cyclic_sets_covered` transports to a weaker context with the same hidden lifetimes that
    kills no lifetime. -/
theorem CyclicSetsCovered.mono {Γ Γ' : LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hhidden : Γ'.hidden = Γ.hidden)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (h : CyclicSetsCovered Γ Ω) : CyclicSetsCovered Γ' Ω := by
  have hfilter : ∀ (μ : Option Lifetime) (A B : BC.LftSet), A ⊆ B →
      BC.LftSet.filterLe Γ μ A ⊆ BC.LftSet.filterLe Γ' μ B := by
    intro μ A B hAB β hβ
    rcases BC.LftSet.filterLe_ctxLe hΓΓ' β hβ with hmem | hdead
    · exact BC.LftSet.filterLe_mono hAB hmem
    · exact absurd (hDeadBack β hdead)
        (BC.LftSet.mem_filterLe.mp hβ).1.not_dead
  have hcover : ∀ {Α_c Α_l Α_l' : BC.LftSet}, Α_l ⊆ Α_l' →
      (∀ γ ∈ Α_c, BC.LftDead Γ γ ∨ γ ∈ Α_l ∨
        ∃ x, some x ∈ Α_l ∧ BC.LftLe Γ γ (some x) ∧ x ∈ Γ.toBC.live) →
      ∀ γ ∈ Α_c, BC.LftDead Γ' γ ∨ γ ∈ Α_l' ∨
        ∃ x, some x ∈ Α_l' ∧ BC.LftLe Γ' γ (some x) ∧ x ∈ Γ'.toBC.live := by
    intro Α_c Α_l Α_l' hsub hcov γ hγ
    rcases hcov γ hγ with hdead | hmem | ⟨x, hx, hle, hxl⟩
    · exact Or.inl (hΓΓ'.lftDead hdead)
    · exact Or.inr (Or.inl (hsub hmem))
    · refine Or.inr (Or.inr ⟨x, hsub hx, hΓΓ'.lftLe hle, ?_⟩)
      have hxl' : x ∈ Γ.live ∧ x ∉ Γ.hidden := by
        simpa only [LftCtx.toBC, Finset.mem_sdiff] using hxl
      have hlive' : BC.LftLive Γ' x := hlive x hxl'.1
      simp only [LftCtx.toBC, Finset.mem_sdiff, hhidden]
      exact ⟨hlive', hxl'.2⟩
  constructor
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ :=
      h.1 π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl
    obtain ⟨B', hw, hs⟩ := hwalk.mono_ctx hfilter (subset_refl _)
    exact ⟨π_src, v_src, P_src, B', hsrc, hw, hcover hs hcov⟩
  · intro π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ :=
      h.2 π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    obtain ⟨B', hw, hs⟩ := hwalk.mono_ctx hfilter (subset_refl _)
    exact ⟨π_src, v_src, P_src, B', hsrc, hw, hcover (hfilter _ _ _ hs) hcov⟩

/-- Invariant maintained while simulating `Reorg-EndLifetimes`.
    `Ω'_r` is the final BC environment fixed by the source derivation.

    The eleven conditions are carried as **named fields**, in the order below.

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
  /-- Killing the predecessors of `Α` preserves every frozen lifetime of `Γ`. -/
  group : BC.EndableLifetimeCtx Γ Alpha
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
  /-- Lean-only: hidden lifetimes and cyclic sets (`Env.ReorgHiddenInv`). -/
  hiddenInv : Env.ReorgHiddenInv Γ Alpha Ω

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
    Forgettable₀ D Δ (.ext Γ) Α_c true v_c := by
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
    {Γ : LftCtx} {Ω : Env}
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

/-- The reserved pairing payload (`Env.WellFormed.crlToCrb`, D-CRL) from compatibility of the
    retained value's image: the value is typed at its own image. -/
theorem CompatType.reservedPayload {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    {τ_p : BC.Value} (h : CompatType D v τ_p) :
    ∃ τ_c, HasType D Δ Γ ∅ v τ_c ∧ BC.Compat D τ_c τ_p :=
  ⟨v.toBC, HasType.refl v, h⟩

/-- The reserved pairing payload (`Env.WellFormed.crlToCrb`, D-CRL) of a weakly well-formed
    retained value gives compatibility of its image. -/
theorem HasType.reservedCompat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    {τ_p : BC.Value} (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ)
    (h : ∃ τ_c, HasType D Δ Γ ∅ v τ_c ∧ BC.Compat D τ_c τ_p) : CompatType D v τ_p := by
  obtain ⟨τ_c, ht, hc⟩ := h
  exact BC.Compat.trans (ht.wf_compat hD hw.toBCWF) hc

/-- `HasType.reservedCompat` from the structural well-formedness of the image. -/
theorem HasType.reservedCompatL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    {τ_p : BC.Value} (hD : D.WellFormed) (hw : v.toBC.WellFormedL D Δ.toBC)
    (hcl : v.toBC.Closed) (h : ∃ τ_c, HasType D Δ Γ ∅ v τ_c ∧ BC.Compat D τ_c τ_p) :
    CompatType D v τ_p := by
  obtain ⟨τ_c, ht, hc⟩ := h
  exact BC.Compat.trans (ht.toCompatRec hD hw hcl) hc

/-- The retained value of a cyclic reserved loan is typed at the promised type of its cyclic
    reserved borrow (`Env.WellFormed.crlContent`, pair form). -/
theorem Env.WellFormed.crlContent_hasType {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {τ_f_l τ_f_b_0 τ_f_b τ_p : BC.Value} {τ_s_l τ_s_b : List BC.Value}
    {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b)) :
    HasType D Δ Γ ∅ v_c τ_p := by
  obtain ⟨π_b', β_b', τ_f_b_0', τ_f_b', τ_p', τ_s_b', hb', hty⟩ := h.crlContent hl
  have hpos : π_b' = π_b := h.borrowUnique hb hb' rfl rfl
  subst hpos
  have heq := EnvRead.det hb' hb
  injection heq with _ _ _ _ _ _ hp
  subst hp
  exact hty

/-- The retained value of a cyclic mutable borrow is typed at the base future type of its
    cyclic mutable loan (`Env.WellFormed.cmbContent`, pair form). -/
theorem Env.WellFormed.cmbContent_hasType {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {allowDead : Bool} (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_l Α_b : BC.LftSet} {α β : Option Lifetime}
    {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value} {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_l α τ_f τs))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_b β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    HasType D Δ Γ ∅ v_c τ_f := by
  obtain ⟨π_l', vis', α', τ_f', τs', hl', hty⟩ := h.cmbContent hb
  have hpos : π_l' = π_l := h.loanUnique hl hl' rfl rfl
  subst hpos
  have heq := EnvRead.det hl' hl
  injection heq with _ _ _ _ hf
  subst hf
  exact hty

end BorrowCheck.LLBCA

end
