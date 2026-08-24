/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclPosMutBorrowArm —
  ⭐ **laneDecl's WORKING module.**  ⛔ UNREGISTERED BY DESIGN, and **no registered
  module imports it** — per the doctrine "registration is a freeze, not a
  milestone: keep a frozen module and a working module, never the same file",
  and per Round 10's finding that importing a WIP module from a *registered* one
  makes it acceptance surface through a side door that can be **widened behind
  you** (`Route2Reach` was promoted into the shipped `BC` closure by another lane
  *after* laneDecl imported it).

  Verify with:
    cd lean && lake build BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclPosMutBorrowArm

  ## What this module is for

  ⭐ **A pre-verified draft of the `subst` arm that `Gen.asMutBorrow?` is missing**,
  developed here so that the eventual edit to the shared core module
  `Step/Loans.lean` is a **single verified paste** rather than an editing session
  inside a file nine lanes import.

  ⭐⭐ **The device that makes this arm ADDITIVE — and it is the same device the
  tree already uses.**  The blocking obligation is `Descends`'s first component
  (`Gen.npromoAt`), which does **not** hold in general: the promise child sits at
  `p.reverse`, and `SubtypeVT.npromoAt` charges **disjoint complementary halves**
  by polarity, so parent and promise child read different halves of the same
  premise family and neither bounds the other.

  ⇒ rather than **weakening the payload** (which would force a consumer repoint in
  `SubtypeTCompose.lean` — not this lane's file), the arm is **guarded by a
  decidable `Nat` proposition**:

      dite (promise.npromoAt ≤ parent.npromoAt) …

  exactly as `Gen.contractShrBlk?` (`Step/BlockCancel.lean`) guards on
  `0 < h.declSize`.  ⭐ **No `Classical.propDecidable`, so no stuck `dite`** — the
  hazard that cost the fleet time on arm 19 does not arise here.

  ⇒ the payload type is **UNCHANGED**, so **no consumer changes anywhere**.

  ⚠ The guard is not vacuous: for a premise family that is covariant at the
  running polarity, the promise child's charge is `0` (see §3), so the arm fires
  on the common case and declines safely otherwise.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclPosMutBorrowBlk
-- ⭐ POSITIVE CONTROL ONLY (§5): supplies a declaration KNOWN to carry `sorryAx`,
-- so that this module's audit output always contains a known-positive.  ⛔ Nothing
-- in this module uses anything from it.
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec
-- ⭐ §6: the PROTOTYPE `Gen.asMutBorrowBlk?`, to test whether it solves PREREQ M.
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkChain

namespace BorrowCheck.BC
namespace DeclPosMutBorrowArm

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — the arm's payload, built

Self-contained: everything below uses only declarations available at
`Gen.asMutBorrowBlkF?`'s position in `Step/Loans.lean`, so the block can be
pasted there unchanged. -/

section Arm

variable {p : Variance} {T_d : TypeDecl} {β₀ : Option Lifetime} {σp σc : Value}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value}

variable
  (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
  (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
  (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
  (hα : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name))
  (hτsh : ∀ j (hj : j < T_d.typeVars.length),
    SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
  (hok : SubstWfOk D T_d Δ τs τs')
  (ps : ∀ i, i < T_d.typeVars.length →
    SubtypeVT D Δ Γ (T_d.tyVarVariance i)
      ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
      ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))

/-- ⭐⭐ **THE MISSING ARM'S PAYLOAD, CONSTRUCTED.**  Given the decidable guard on
    the one component that does not hold definitionally, the *entire*
    `Gen.asMutBorrow?` payload — **unweakened** — is inhabited for a block over a
    `.mutBorrow` declared type.

    ⇒ this is the end-to-end evidence that §6's component-wise facts compose: the
    arm is not merely *permitted* by the measure, it is **written**. -/
noncomputable def blkPayload
    (hguard :
      (DeclPosMutBorrowBlk.promiseKid hv hwf har hα hτsh hok ps).npromoAt
        ≤ (DeclPosMutBorrowBlk.par hv hwf har hα hτsh hok ps).npromoAt) :
    ((α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
      (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
      PLift ((Value.mutBorrow β₀ σp σc).substDecl T_d αs τs
        = .mutBorrow α τ_p τ_c) ×'
      PLift ((Value.mutBorrow β₀ σp σc).substDecl T_d αs' τs'
        = .mutBorrow β τ'_p τ'_c) ×'
      PLift (LftComp Γ p α β) ×'
      { gp : Gen D Δ Γ p.reverse τ_p τ'_p //
        Descends gp.measure
          (DeclPosMutBorrowBlk.par hv hwf har hα hτsh hok ps).measure ∧
        gp.nodes.Subperm
          (DeclPosMutBorrowBlk.par hv hwf har hα hτsh hok ps).nodes } ×'
      { gc : Gen D Δ Γ p τ_c τ'_c //
        Descends gc.measure
          (DeclPosMutBorrowBlk.par hv hwf har hα hτsh hok ps).measure ∧
        gc.nodes.Sublist
          (DeclPosMutBorrowBlk.par hv hwf har hα hτsh hok ps).nodes }) :=
  ⟨β₀.bind (T_d.lftArg αs), σp.substDecl T_d αs τs, σc.substDecl T_d αs τs,
    β₀.bind (T_d.lftArg αs'), σp.substDecl T_d αs' τs',
    σc.substDecl T_d αs' τs',
    ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩,
    ⟨hv.mutBorrow_substDecl_lftComp hα⟩,
    ⟨DeclPosMutBorrowBlk.promiseKid hv hwf har hα hτsh hok ps,
      ⟨hguard,
        Nat.le_of_lt
          (DeclPosMutBorrowBlk.promise_declSize_lt hv hwf har hα hτsh hok ps),
        DeclPosMutBorrowBlk.promise_mass_le hv hwf har hα hτsh hok ps,
        Or.inl
          (DeclPosMutBorrowBlk.promise_declSize_lt hv hwf har hα hτsh hok ps)⟩,
      DeclPosMutBorrowBlk.promise_nodes_subperm hv hwf har hα hτsh hok ps⟩,
    ⟨DeclPosMutBorrowBlk.currentKid hv hwf har hα hτsh hok ps,
      ⟨Nat.le_refl _,
        Nat.le_of_lt
          (DeclPosMutBorrowBlk.current_declSize_lt hv hwf har hα hτsh hok ps),
        DeclPosMutBorrowBlk.current_mass_le hv hwf har hα hτsh hok ps,
        Or.inl
          (DeclPosMutBorrowBlk.current_declSize_lt hv hwf har hα hτsh hok ps)⟩,
      DeclPosMutBorrowBlk.current_nodes_sublist hv hwf har hα hτsh hok ps⟩⟩

end Arm

/-! # §2 — ⭐ THE CURRENT CHILD NEEDS NO GUARD AT ALL

⚠ Worth isolating, because it halves the arm's risk: the **current** child sits
at the **same** polarity `p` as the parent, and `Gen.npromoAt` of a `subst`
depends only on `p` and `ps` — **not on the declared type `σ`**.  So the current
child's `npromoAt` is **literally equal** to the parent's, and its `Descends`
first component is `Nat.le_refl`.

⇒ ⛔ **the guard is needed for the PROMISE child only.** -/

section CurrentFree

variable {p : Variance} {T_d : TypeDecl} {β₀ : Option Lifetime} {σp σc : Value}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
  (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
  (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
  (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
  (hα : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name))
  (hτsh : ∀ j (hj : j < T_d.typeVars.length),
    SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
  (hok : SubstWfOk D T_d Δ τs τs')
  (ps : ∀ i, i < T_d.typeVars.length →
    SubtypeVT D Δ Γ (T_d.tyVarVariance i)
      ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
      ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))

/-- ⭐ `Gen.npromoAt` of a `subst` does not mention the declared type — so the
    current child's charge equals the parent's, exactly. -/
theorem current_npromoAt_eq :
    (DeclPosMutBorrowBlk.currentKid hv hwf har hα hτsh hok ps).npromoAt
      = (DeclPosMutBorrowBlk.par hv hwf har hα hτsh hok ps).npromoAt := rfl

/-- ⭐ And the **promise** child's charge is likewise independent of `σ` — it
    differs from the parent's only through the **polarity** at which the shared
    family `ps` is read. That is the whole content of the obstruction, isolated. -/
theorem promise_npromoAt_eq_reverse_read :
    (DeclPosMutBorrowBlk.promiseKid hv hwf har hα hτsh hok ps).npromoAt
      = sumUpTo T_d.typeVars.length
          (fun i hi => (ps i hi).npromoAt p.reverse) := rfl

theorem par_npromoAt_eq_forward_read :
    (DeclPosMutBorrowBlk.par hv hwf har hα hτsh hok ps).npromoAt
      = sumUpTo T_d.typeVars.length
          (fun i hi => (ps i hi).npromoAt p) := rfl

/-! ## §2.1 — ⚠ IS THE GUARD SATISFIABLE?  A guard that never fires is worthless.

Two non-vacuity certificates, of increasing strength. -/

/-- `sumUpTo` of the zero function is zero. -/
theorem sumUpTo_zero_fun : ∀ (n : Nat), sumUpTo n (fun _ _ => (0 : Nat)) = 0
  | 0 => rfl
  | n + 1 => by simp only [sumUpTo, sumUpTo_zero_fun n]

/-- ⭐⭐ **The guard holds whenever every premise of the family charges nothing at
    the REVERSED polarity** — which is exactly what a **covariant** family does:
    `SubtypeVT.npromoAt` sends `.covariant h` to `0` at `contravariant`.  So at
    `p = .covariant` the promise child (read at `p.reverse`) charges nothing while
    the parent charges the family's own count. ⇒ **the ordinary case fires.** -/
theorem guard_holds_of_reverse_free
    (hcov : ∀ i (hi : i < T_d.typeVars.length),
      (ps i hi).npromoAt p.reverse = 0) :
    (DeclPosMutBorrowBlk.promiseKid hv hwf har hα hτsh hok ps).npromoAt
      ≤ (DeclPosMutBorrowBlk.par hv hwf har hα hτsh hok ps).npromoAt := by
  rw [promise_npromoAt_eq_reverse_read, par_npromoAt_eq_forward_read,
    sumUpTo_congr (g := fun _ _ => 0) (fun i hi => hcov i hi),
    sumUpTo_zero_fun]
  exact Nat.zero_le _

/-- ⭐ **And it holds outright when the declaration has no type parameters** —
    the hypothesis above is then vacuous.  ⇒ the simplest possible witness, a
    declaration with a `&mut` field and no type variables, **fires the arm**. -/
theorem guard_holds_of_no_tyVars (h0 : T_d.typeVars.length = 0) :
    (DeclPosMutBorrowBlk.promiseKid hv hwf har hα hτsh hok ps).npromoAt
      ≤ (DeclPosMutBorrowBlk.par hv hwf har hα hτsh hok ps).npromoAt :=
  guard_holds_of_reverse_free hv hwf har hα hτsh hok ps
    (fun i hi => absurd hi (by omega))

end CurrentFree



/-! # §3 — ⭐⭐ DECLINE-DEPENDENCY DECLARATION: I DO depend on arm 19, and here is
    the machine-checked reason the CONTRACTION generalisation cannot reach me

⚠ **Declared, as asked.**  `DeclPosMutBorrowBlk.mutBorrowBlkPair_reaches_fallthrough`
depends on **all nineteen** arms declining, **including arm 19
(`composeLoanCancel`)** — which is exactly where the general contraction
(`[gate,block]` / `[block,gate]` / `(comparison,gate)` lifted onto
`SubtypeVT.pairContract?`) will land.

⚠ Round 9's insulation argument was about `SubtypeVT.pairContract?`'s *invariant
branch* only.  ⛔ **The new plan is broader and I re-checked rather than reusing
that answer**: a `[block, gate]` row takes a **block on the left**, and §5's left
element **is** a block.  So the old argument does not automatically carry.

⭐ **The invariant that does carry, and it is stronger:** every contraction row —
in *any* orientation, at *any* polarity — needs a **GATE** on one side, and a gate
is a `Gen.base` at a `…DeadRight` / forget rule (`Gen.contractShrBlk?` matches
`base (.covariant (.shrBorrowDeadRight …))`; `SubtypeVT.pairContract?` consumes
`SubtypeVT`s, which only a `Gen.base` carries).

⛔⛔ **§5's chain contains NO `Gen.base` AT ALL — both elements are `Gen.subst`.**
⇒ no contraction row, in any orientation, has anything to match on either side. -/

section Immunity

variable {p : Variance} {a b : Value}

/-- ⭐ A mutable-borrow block is not a `Gen.base` — so it cannot be either half of
    a contraction, whichever side the gate is required on. -/
theorem isMutBorrowBlk_notBase (g : Gen D Δ Γ p a b)
    (h : DeclPosMutBorrowBlk.IsMutBorrowBlk g) : Coverage.NotBase g :=
  DeclPosMutBorrowBlk.notBase_of_isMutBorrowBlk g h

/-- ⭐⭐ **THE LEFT-ELEMENT MATCH ALONE SETTLES IT.**  `Gen.pairContract?` answers
    `none` whenever its **left** element is not a `base` — decided by its *outer*
    match, **without consulting `SubtypeVT.pairContract?` at all**.

    ⭐ A `[block, gate]` row puts the **block on the left**, which is exactly this
    case.  ⇒ **whatever `laneH4` puts into `SubtypeVT.pairContract?`, and in
    whichever orientation, §5's conjunct 19 is unaffected: the call never
    happens.** -/
theorem block_left_contraction_immune
    {m : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hg : DeclPosMutBorrowBlk.IsMutBorrowBlk g) :
    Coverage.NotBase g ∧ g.pairContract? h = none :=
  ⟨isMutBorrowBlk_notBase g hg,
    DeclPosMutBorrowBlk.pairContract?_eq_none_of_isMutBorrowBlk g h hg⟩

/-- ⭐ And the **right** element of §5's pair is not a `base` either — so a
    `[gate, block]` row (the orientation that *does* exist,
    `Gen.contractShrBlk?`) finds no gate on the left, and any future
    `(comparison, gate)` row finds no gate on the right. -/
theorem block_right_notBase
    {m : Value} (_g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hh : DeclPosMutBorrowBlk.IsMutBorrowBlk h) : Coverage.NotBase h :=
  isMutBorrowBlk_notBase h hh

/-- ⭐ And neither element is readable as a **gate** by either shipped gate view —
    the independent half of the same fact, robust to the contraction being
    re-keyed off gate *readers* rather off constructors. -/
theorem pair_of_blocks_no_gate
    {m : Value} (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hg : DeclPosMutBorrowBlk.IsMutBorrowBlk g)
    (hh : DeclPosMutBorrowBlk.IsMutBorrowBlk h) :
    (g.asForgetGate? = none ∧ g.asForgetGateFirst? = none) ∧
      (h.asForgetGate? = none ∧ h.asForgetGateFirst? = none) :=
  ⟨DeclPosMutBorrowBlk.gate_views_decline_on_mutBorrowBlk g hg
      (DeclPosMutBorrowBlk.isRefl?_none_of_isMutBorrowBlk g hg),
    DeclPosMutBorrowBlk.gate_views_decline_on_mutBorrowBlk h hh
      (DeclPosMutBorrowBlk.isRefl?_none_of_isMutBorrowBlk h hh)⟩

end Immunity

/-! ## §3.1 — ⚠ THE HONEST RESIDUAL RISK, STATED

✅ **Proved**: §5's two elements are not `base`, are not gates, and
`Gen.pairContract?` declines both orderings from its outer match alone.

⚠ **NOT proved, and I will not claim it**: that no *future* contraction could be
written to fire on a `(block, block)` pair with **no gate at all**.  Nothing in
the tree does that today, and a contraction's whole purpose is to consume a gate
— ⛔ but that is a **structural argument, not a theorem**, and per the method
standard it is marked **UNPROVED**.

⇒ ⭐ **Sequencing verdict: I do NOT need to be sequenced ahead of the contraction
work.** If the general contraction turns out to fire without a gate, §5's
conjunct 19 decays — which is *predicted and intended*, and I will re-prove it
from `DeclPosMutBorrowBlk.allBlocks_every_view_declines_everywhere`. **Nobody
should hold for me.** -/



/-! # §4 — ⭐⭐⭐ PREREQUISITE M, COSTED — AND **YES, MY GAP IS THE BORROW-KIND AXIS**

## §4.1 — the four-cell capability table, machine-checked

`Gen.contractShrBlk?` needs its block side read by a view that is **both**
block-reading **and** flip-transparent — its own comment says so:
*"read the block's shared-borrow shape with `asShrBorrowF?`, which sees through
one `Gen.flip` — so a `flip (subst …)` shared-borrow block … is **contracted
rather than stranded**."*

⭐ **The shared side has those two capabilities COMPOSED IN ONE VIEW.  The mutable
side has them SPLIT ACROSS TWO AND NEVER COMPOSED.**

| view | reads a **block**? | sees through a **flip**? |
|---|---|---|
| `Gen.asShrBorrowBlk?` | ✅ | ⛔ |
| ⭐ `Gen.asShrBorrowF?` | ✅ (falls through to `asShrBorrowBlk?`) | ✅ | ⇐ **composed** |
| `Gen.asMutBorrowF?` | ⛔ (falls through to `asMutBorrow?`, no `subst` arm) | ✅ |
| `Gen.asMutBorrowBlkF?` | ✅ | ⛔ (`\| flip _ => exact none`) |
| ⭐ **(missing: the composition)** | — | — |

⇒ ⭐⭐ **YES — my gap IS the borrow-kind axis of the single omission**, not a
fourth unrelated instance. The shared representative of the class was completed;
the mutable one was left half-built, in two pieces. -/

section Capability

variable {p : Variance} {T_d : TypeDecl} {β₀ : Option Lifetime} {σ₀ : Value}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value}

/-- ⭐ **The SHARED side reads a block** — the capability the mutable side lacks. -/
theorem shrBorrowF?_reads_block
    (hv : WfVariance D false p T_d (.shrBorrow β₀ σ₀))
    (hwf : (Value.shrBorrow β₀ σ₀).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.shrBorrow β₀ σ₀).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    ((Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.shrBorrow β₀ σ₀)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asShrBorrowF?).isSome = true := rfl

/-- ⭐⭐ **THE ASYMMETRY, IN ONE STATEMENT.**  On structurally identical blocks —
    same declaration, same arguments, differing only in the borrow **kind** — the
    shared reader **fires** and the mutable reader **declines**.
    ⛔ That is the borrow-kind axis of the omission, machine-checked. -/
theorem borrow_kind_asymmetry
    (hvS : WfVariance D false p T_d (.shrBorrow β₀ σ₀))
    (hwfS : (Value.shrBorrow β₀ σ₀).WellFormed D T_d.boundTyVarCtx)
    (harS : (Value.shrBorrow β₀ σ₀).ArityOk D)
    {σp σc : Value}
    (hvM : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwfM : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (harM : (Value.mutBorrow β₀ σp σc).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    ((Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.shrBorrow β₀ σ₀)
        αs αs' τs τs' hvS hwfS harS hα hτsh hok ps).asShrBorrowF?).isSome = true
    ∧
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
        αs αs' τs τs' hvM hwfM harM hα hτsh hok ps).asMutBorrowF? = none :=
  ⟨rfl, rfl⟩

end Capability


/-! # §6 — ⛔⛔ **CORRECTION TO MY ROUND-13 ANSWER: PREREQUISITE M IS A
    CONSTRUCTION, NOT A PROMOTION.**

⚠ In Round 13 I reported the prototype `Scratch/MutBorrowBlkChain.lean`'s
`Gen.asMutBorrowBlk?` as *"block-reading **AND** flip-transparent"* and concluded
PREREQUISITE M was a promotion. ⛔ **That was wrong, and I found it by reading the
flip arms rather than the arm lists.**

The decisive line is what each `flip` arm **recurses into**:

| view | `flip` arm recurses into | that view reads blocks? | ⇒ reads `flip (subst)`? |
|---|---|---|---|
| ⭐ `Gen.asShrBorrowF?` | ⭐ **`asShrBorrowBlk?`** | ✅ **yes** | ⭐ ✅ **YES** |
| `Gen.asMutBorrowF?` | `asMutBorrow?` | ⛔ no | ⛔ **no** |
| `Gen.asMutBorrowBlkF?` | *(none — `\| flip _ => exact none`)* | — | ⛔ **no** |
| `Scratch` `Gen.asMutBorrowBlk?` | `asMutBorrowB?` → `asMutBorrowF?` → `asMutBorrow?` | ⛔ no | ⛔ **no** |

⇒ ⭐⭐⭐ **NO view in the tree — shipped or prototype — reads
`flip (subst⟨.mutBorrow⟩)`.** The prototype is flip-transparent only over
`base`/`both`; over a **block** it routes through `asMutBorrowB?`, which has no
`subst` arm. **It does not solve PREREQUISITE M.**

⚠ RULE 39 again, one level down: it is not enough to see *that* a view has a
`flip` arm — ⭐ **you must read WHICH view that arm recurses into.** -/

section PrereqM

variable {p : Variance} {T_d : TypeDecl} {β₀ : Option Lifetime} {σp σc σ₀ : Value}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value}

variable
  (hα : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name))
  (hτsh : ∀ j (hj : j < T_d.typeVars.length),
    SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
  (hok : SubstWfOk D T_d Δ τs τs')
  (ps : ∀ i, i < T_d.typeVars.length →
    SubtypeVT D Δ Γ (T_d.tyVarVariance i)
      ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
      ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))

/-- ⭐⭐ **THE CONTRAST CELL: the SHARED side reads a FLIPPED block.** -/
theorem shrBorrowF?_reads_flipped_block
    (hv : WfVariance D false p T_d (.shrBorrow β₀ σ₀))
    (hwf : (Value.shrBorrow β₀ σ₀).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.shrBorrow β₀ σ₀).ArityOk D) :
    ((Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.shrBorrow β₀ σ₀) αs αs' τs τs' hv hwf har hα hτsh hok
      ps)).asShrBorrowF?).isSome = true := rfl

/-- ⛔ The shipped `F`-side mutable view is flip-blind. -/
theorem asMutBorrowBlkF?_flipped_block_none
    (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow β₀ σp σc).ArityOk D) :
    (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
      ps)).asMutBorrowBlkF? = none := rfl

/-- ⛔ The flip-transparent mutable view does not read blocks. -/
theorem asMutBorrowF?_flipped_block_none
    (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow β₀ σp σc).ArityOk D) :
    (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
      ps)).asMutBorrowF? = none := rfl

/-- ⛔⛔ **AND THE PROTOTYPE DOES NOT EITHER** — this is the Round-13 correction.
    Its `flip` arm delegates to `asMutBorrowB?`, which has no `subst` arm. -/
theorem prototype_asMutBorrowBlk?_flipped_block_none
    (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow β₀ σp σc).ArityOk D) :
    (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
      ps)).asMutBorrowBlk? = none := rfl

/-- ⭐⭐⭐ **PREREQUISITE M, COSTED FOR `laneH1` — the whole statement in one
    theorem.**  On a **flipped block**, structurally identical but for the borrow
    kind: the **shared** reader fires; **all three** mutable readers decline. -/
theorem prereqM_cost
    (hvS : WfVariance D false p T_d (.shrBorrow β₀ σ₀))
    (hwfS : (Value.shrBorrow β₀ σ₀).WellFormed D T_d.boundTyVarCtx)
    (harS : (Value.shrBorrow β₀ σ₀).ArityOk D)
    (hvM : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwfM : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (harM : (Value.mutBorrow β₀ σp σc).ArityOk D) :
    ((Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.shrBorrow β₀ σ₀) αs αs' τs τs' hvS hwfS harS hα hτsh hok
        ps)).asShrBorrowF?).isSome = true
    ∧ (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.mutBorrow β₀ σp σc) αs αs' τs τs' hvM hwfM harM hα hτsh hok
        ps)).asMutBorrowF? = none
    ∧ (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.mutBorrow β₀ σp σc) αs αs' τs τs' hvM hwfM harM hα hτsh hok
        ps)).asMutBorrowBlkF? = none
    ∧ (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.mutBorrow β₀ σp σc) αs αs' τs τs' hvM hwfM harM hα hτsh hok
        ps)).asMutBorrowBlk? = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end PrereqM

/-! # §7 — ⭐⭐⭐ **PREREQUISITE M, BUILT.**  Not a promise — the view.

⛔ In §41.4 I *announced* this as "~15 lines mirroring `Gen.asShrBorrowF?`".
⭐ RULE 39 has twice today punished exactly that move — *"it looks like the
template"* is not *"it is the template"*, and the stated objection is real: a
mutable borrow carries **two `Gen` children at opposite variances** where a
shared borrow transports only a `Prop`. **A promissory note is not a proof**, so
the view is built here, in my own working module, before anything is pasted into
a shared core file.

⭐ The resolution is the one `Gen.asMutBorrowF?`'s docstring records: matching
`.flip g₀` unifies `p := q.reverse`, so the ambient `p.reverse` is already
`q.reverse.reverse` and **`Gen.flip` alone lands BOTH children** —
`Gen.castVariance` is not needed and would have been insufficient.
⭐ And the node bound transports for free: `Gen.nodes (.flip g₀) = g₀.nodes`. -/

section PrereqMBuilt

/-! ⭐ **LANDED.**  `Gen.asMutBorrowBlkFF?` and its additivity lemma now ship in
`Step/Loans.lean` (immediately after `Gen.asMutBorrowBlkF?`).  The local copy has
been **deleted**, so the two theorems below now exercise the **SHIPPED**
declaration — not a duplicate that could drift from it. -/

/-- ⭐⭐ **IT READS A FLIPPED BLOCK** — the cell no shipped or prototype view
    covers (§41.2).  `rfl`. -/
theorem asMutBorrowBlkFF?_reads_flipped_block
    {p : Variance} {T_d : TypeDecl} {β₀ : Option Lifetime} {σp σc : Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.mutBorrow β₀ σp σc))
    (hwf : (Value.mutBorrow β₀ σp σc).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow β₀ σp σc).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.asMutBorrowBlkFF? (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
      (p := p) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok
      ps))).isSome = true := rfl

end PrereqMBuilt

/-! # §5 — ⭐⭐ POSITIVE CONTROL FOR THE AXIOM CHECKER

⛔ *"A check that has never been shown to fire is not a check."*

`BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel` carries a **deliberate `sorryAx`**,
and lake prints its axiom list **WRAPPED**:

```
info: … 'X' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
```

⇒ ⛔ a checker that greps the **declaration-name line** for `sorryAx` returns **0**
even though `sorryAx` is present — it is on a continuation line carrying neither
the module nor the declaration name. ⭐ **That is a false PASS, and it was in my
own shell tooling until this round.**

⭐ This `#print axioms` is therefore emitted **on purpose and permanently**: every
audit run of this module now contains a known-positive, so a checker reporting
"0 `sorryAx` anywhere" is thereby **proved broken**. Nothing here uses
`DeclineSpec`. -/

section PositiveControl
-- ⛔ `ofFuel` is a SHORT name and therefore prints on ONE line: it does **not**
-- exercise the wrap, so a name-scoped grep PASSES on it while remaining blind to
-- every long-named tainted declaration.  Kept only as a contrast case.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
-- ⭐⭐ THE REAL CONTROL: a LONG name, so lake WRAPS its axiom list and `sorryAx`
-- lands on a continuation line carrying neither module nor declaration name.
-- A checker that reports THIS one has met the defect.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end PositiveControl







section Audit
#print axioms DeclPosMutBorrowArm.blkPayload
#print axioms DeclPosMutBorrowArm.current_npromoAt_eq
#print axioms DeclPosMutBorrowArm.promise_npromoAt_eq_reverse_read
#print axioms DeclPosMutBorrowArm.par_npromoAt_eq_forward_read
#print axioms DeclPosMutBorrowArm.sumUpTo_zero_fun
#print axioms DeclPosMutBorrowArm.guard_holds_of_reverse_free
#print axioms DeclPosMutBorrowArm.guard_holds_of_no_tyVars
#print axioms DeclPosMutBorrowArm.isMutBorrowBlk_notBase
#print axioms DeclPosMutBorrowArm.block_left_contraction_immune
#print axioms DeclPosMutBorrowArm.block_right_notBase
#print axioms DeclPosMutBorrowArm.pair_of_blocks_no_gate
#print axioms DeclPosMutBorrowArm.shrBorrowF?_reads_block
#print axioms DeclPosMutBorrowArm.borrow_kind_asymmetry
#print axioms DeclPosMutBorrowArm.shrBorrowF?_reads_flipped_block
#print axioms DeclPosMutBorrowArm.asMutBorrowBlkF?_flipped_block_none
#print axioms DeclPosMutBorrowArm.asMutBorrowF?_flipped_block_none
#print axioms DeclPosMutBorrowArm.prototype_asMutBorrowBlk?_flipped_block_none
#print axioms DeclPosMutBorrowArm.prereqM_cost
#print axioms DeclPosMutBorrowArm.asMutBorrowBlkFF?_reads_flipped_block
end Audit

end DeclPosMutBorrowArm
end BorrowCheck.BC
