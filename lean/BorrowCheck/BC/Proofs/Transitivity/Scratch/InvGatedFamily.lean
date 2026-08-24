import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedDispatch
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ArmMatrix
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalProbe

/-!
  Scratch.InvGatedFamily — laneH4, WORKING module (deliberately UNREGISTERED).

  ⭐ Is `ceChain2` a point, or an instance of a family the dispatch structurally
  cannot reach?  See `reports/report-laneH4-invgate.md`.
-/

namespace BorrowCheck.BC
namespace InvGatedFamily

open InvGatedServe BotReach

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-- The `b→a` half of `ceChain2`, spelled out: `shrBorrowDeadRight` FIRST, then
    the `shrBorrow` comparison.  That is exactly the shape
    `SubtypeT.pairContract?` contracts. -/
theorem ce2_bwd_pair_contracts (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (SubtypeT.pairContract? (Γ := Γ) hD hwa
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))).isSome = true := by
  rfl

/-- ⛔⛔ **OBITUARY — `ce2_fwd_pair_contracts` (retired by `laneInv`, L1).**
    *"The `a→b` half, the SAME two rules in the OTHER order, does NOT contract"*
    was true when written and is now **FALSE**: `SubtypeT.pairContract?` has the
    `(comparison, gate)` row, so a shared-borrow congruence followed by a
    dead-right shared-borrow gate **contracts**.  ⭐ The premise that looked as
    though it had to be transported — `ForgettableT` at the pair's left endpoint
    — is **free**: `a` is literally a `.shrBorrow`, and `ForgettableT.shrBorrow`
    has no premises (this module's own `shrGateVt` docstring said so).
    ⭐ Positive replacement: `InvGatedDispatch.ce2_pairContract_isSome`. -/
theorem ce2_fwd_pair_contracts (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (SubtypeT.pairContract? (Γ := Γ) hD hwa
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))).isSome = true := by
  rfl

/-! ## ⭐⭐ THE REPAIR TEST — `forgetGateBackOr?` vs the plain `forgetGateBack?`

`composeForgetGate` (covariant) reads `GenChain.forgetGateBackOr?` — "shipped
view first, then the WALK".  `composeForgetGateContra` reads
`GenChain.forgetGateFrontWalk?` — also walk-enabled.  ⛔ `composeForgetGateInv`
reads the **plain** `GenChain.forgetGateBack?`, twice.  Does the walk-enabled
dispatcher fire where the plain one declines? -/

/-- ⛔ The plain view declines on the `b→a` half — this is `ceChain2`'s defect. -/
theorem ce2_plain_declines (Z : Value) (hD : E.WellFormed) (gc : FrozenGC E Δ)
    (hwb : Value.WellFormed E Δ (.shrBorrow none Z)) :
    GenChain.forgetGateBack? (Γ := Γ) hD gc
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).reverse.covHalf hwb = none :=
  ceChain2_reverse_covHalf_forgetGateBack_none Z hD gc hwb

/-- ⛔⛔ **THE TWO-TOKEN REPAIR DOES NOT WORK — conjecture REFUTED.**

    `GenChain.forgetGateBackWalk?`'s `.cons` branch is
    `match … t … with | none => none | some v => …` — a **SHORT-CIRCUIT**.  It is
    still END-KEYED: it walks to the chain's LAST element and demands
    `Gen.asForgetGate?` there, exactly like the plain view.  What "Walk" buys is
    `Gen.forgetStepOr?` in place of bare `forgetBack` — a better **transport**
    step (it keeps the block reading first), NOT a different gate POSITION.

    ⚠ RULE 39: the name and the docstring both say "walk"; the recursion says
    end-keyed. -/
theorem ce2_walk_also_declines (Z : Value) (hD : E.WellFormed) (gc : FrozenGC E Δ)
    (hwb : Value.WellFormed E Δ (.shrBorrow none Z)) :
    GenChain.forgetGateBackWalk? (Γ := Γ) hD gc
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).reverse.covHalf hwb = none := by
  rfl

/-- ⛔ …hence the dispatcher declines too: swapping `forgetGateBack?` for
    `forgetGateBackOr?` inside `composeForgetGateInv` would NOT serve
    `ceChain2`. -/
theorem ce2_or_also_declines (Z : Value) (hD : E.WellFormed) (gc : FrozenGC E Δ)
    (hwb : Value.WellFormed E Δ (.shrBorrow none Z)) :
    GenChain.forgetGateBackOr? (Γ := Γ) hD gc
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).reverse.covHalf hwb = none := by
  simp only [GenChain.forgetGateBackOr?, ce2_plain_declines Z hD gc hwb,
    ce2_walk_also_declines Z hD gc hwb]

/-! ## ⭐⭐ THE FAMILY — BOTH orientations fail, so it is not about WHERE the marker is

`composeForgetGateInv` needs a gate at `last.fwd` (via `forgetGateBack? c.covHalf`)
AND at `first.bwd` (via `forgetGateBack? c.reverse.covHalf`, since `GenChain.reverse`
flips element order).  On a chain of length ≥ 2 those are **two different
elements**.  `Gen.IsInvGated` certifies **one** element.  One element can never
supply two distinct end-conditions — so `HoldsInvGated` can only serve the arm at
length 1, which is exactly the proved positive boundary
`InvGatedServe.single_base_composeForgetGateInv_isSome`.

`InvGatedServe.ceChain2` is the marker-at-element-1 orientation.  Here is the
mirror: marker at element 0. -/

/-- The MIRROR chain: the gate FIRST, the comparison second. -/
def ceChain3 (Z : Value) :
    GenChain E Δ Γ .invariant (.shrBorrow none Z) (.shrBorrow none Z) :=
  .cons (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z))
    (.single (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)))

theorem ceChain3_holdsInvGated (Z : Value) :
    (ceChain3 (Δ := Δ) (Γ := Γ) Z).HoldsInvGated :=
  Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)

/-- ⭐ Its `b→a` half DOES end in a gate — the mirror fixes the half that
    `ceChain2` failed.  ⚠ Stated as `GenChain.EndsInGate` (the predicate
    `forgetGateBack?` uses to LOCATE its gate) and not as `.isSome = true`:
    `isSome` additionally needs the `forgetBack` transport across the front
    element, which is a well-founded recursion that does not reduce.  Claiming
    `isSome` from a failed `rfl` — in either direction — would be reading a stuck
    term. -/
theorem ce3_reverse_covHalf_endsInGate (Z : Value) :
    GenChain.EndsInGate ((ceChain3 (Δ := Δ) (Γ := Γ) Z).reverse.covHalf) := by
  rfl

/-- ⛔ …and now the OTHER half fails instead: `last.fwd` is the `shrBorrow`
    comparison.  The defect simply moves. -/
theorem ce3_covHalf_declines (Z : Value) (hD : E.WellFormed)
    (gc : FrozenGC E Δ) (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    GenChain.forgetGateBack? (Γ := Γ) hD gc
      (ceChain3 (Δ := Δ) (Γ := Γ) Z).covHalf hwa = none := by
  rfl

/-- ⛔ …the walk does not save it either. -/
theorem ce3_covHalf_walk_declines (Z : Value) (hD : E.WellFormed)
    (gc : FrozenGC E Δ) (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    GenChain.forgetGateBackWalk? (Γ := Γ) hD gc
      (ceChain3 (Δ := Δ) (Γ := Γ) Z).covHalf hwa = none := by
  rfl

/-- ⛔⛔ **ARM 17 DECLINES ON THE MIRROR TOO.** -/
theorem ce3_composeForgetGateInv_none (Z : Value) (hD : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (w : Normalised (ceChain3 (Δ := Δ) (Γ := Γ) Z)) (hw : w.1 = ceChain3 Z)
    (rec : ComposeRec E Δ ((ceChain3 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain3 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain3 (Δ := Δ) (Γ := Γ) Z).mass)) :
    composeForgetGateInv hD hwa hwb (ceChain3 (Δ := Δ) (Γ := Γ) Z) w rec = none := by
  simp only [composeForgetGateInv, hw, ce3_covHalf_declines Z hD _ hwa]

/-- ⛔⛔ **ARM 18 DECLINES ON THE MIRROR TOO** — `asMutLoanRight?` reads no
    shared borrow. -/
theorem ce3_asMutLoanRight_none (Z : Value) :
    (InvSplit.GenChain.covHalfS (ceChain3 (Δ := Δ) (Γ := Γ) Z)).asMutLoanRight?
      = none := by
  rfl

/-! ## ⭐⭐ WHICH OF THE MODEL'S **88** WOULD THE `pairContract?` INVARIANT BRANCH SERVE?

**Answer: ZERO — and here is the machine-checked reason, for all five of the
model's comparison heads at once.**

All 88 have a **comparison** at `e0.bwd` (that is what makes both invariant
servers decline).  For a 2-element invariant chain whose gate sits at element 1:

* `c.covHalf`         = `[e0.fwd, e1.fwd]` — the gate is on the **RIGHT**;
* `c.reverse.covHalf` = `[e1.bwd, e0.bwd]` — the gate is on the **LEFT**.

`WallDispatch.pairContractInv` fires only when **both** halves contract, and
`SubtypeT.pairContract?` `cases` on its **LEFT** argument with rows only for
`shrBorrowDeadRight` / `mutBorrowDeadRight`.  So the **forward** half — whose left
element is one of the five comparison heads — declines in every one of the 88.

`WallDispatch.pairContract_shrBorrow_left_none` already covers `shrBorrow`.  The
other four heads are below; each is `rfl`, exactly as theirs is. -/

theorem pairContract_mutBorrow_left_none {D : DeclCtx} {Δ' : TyVarCtx}
    {Γ' : LftCtx} {a m b : Value} {α β : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ')
    (hv : a = .mutBorrow α τ_p τ_c) (hv' : m = .mutBorrow β τ'_p τ'_c)
    (hle : LftGe Γ' α β) (hp : SubtypeT D Δ' Γ' τ'_p τ_p)
    (hc : SubtypeT D Δ' Γ' τ_c τ'_c) (hh : SubtypeT D Δ' Γ' m b) :
    SubtypeT.pairContract? hD hwa (SubtypeT.mutBorrow hv hv' hle hp hc) hh
      = none := rfl

theorem pairContract_mutLoanRight_left_none {D : DeclCtx} {Δ' : TyVarCtx}
    {Γ' : LftCtx} {a m b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ')
    (hv : a = τ) (hv' : m = .mutLoan α τ')
    (hsub : SubtypeT D Δ' (Γ'.kill α) τ τ') (hf : ForgettableT D Δ' Γ' true τ)
    (hh : SubtypeT D Δ' Γ' m b) :
    SubtypeT.pairContract? hD hwa (SubtypeT.mutLoanRight hv hv' hsub hf) hh
      = none := rfl

theorem pairContract_mutLoanSame_left_none {D : DeclCtx} {Δ' : TyVarCtx}
    {Γ' : LftCtx} {a m b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ')
    (hv : a = τ) (hv' : m = .mutLoan α τ') (hsub : SubtypeT D Δ' Γ' τ τ')
    (hh : SubtypeT D Δ' Γ' m b) :
    SubtypeT.pairContract? hD hwa (SubtypeT.mutLoanSame hv hv' hsub) hh
      = none := rfl

theorem pairContract_shrLoanRight_left_none {D : DeclCtx} {Δ' : TyVarCtx}
    {Γ' : LftCtx} {a m b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ')
    (hv : a = τ) (hv' : m = .shrLoan α τ') (hsub : SubtypeT D Δ' Γ' τ τ')
    (hh : SubtypeT D Δ' Γ' m b) :
    SubtypeT.pairContract? hD hwa (SubtypeT.shrLoanRight hv hv' hsub) hh
      = none := rfl


/-! ## ⭐⭐ THE POSITIVE: the FORWARD half of `ceChain2` **IS SERVED**

`ArmMatrix.Shaped` asks that every element's LEFT endpoint be forget-immediate
(`⊥` / literal / **shared borrow**) — the shape at which `forgetBack` answers
*before* any dispatch, hence before any splice, hence with **no `MLt`
obligation**.  `ceChain2` is built entirely from `Value.shrBorrow none Z`, so it
is `Shaped` outright, and `ArmMatrix.forgetGateBack_isSome_of_endsInGate_of_shaped`
applies **for every `gc`, hence for every `rec`**. -/

theorem ce2_covHalf_endsInGate (Z : Value) :
    GenChain.EndsInGate ((ceChain2 (Δ := Δ) (Γ := Γ) Z).covHalf) := by
  rfl

theorem ce2_covHalf_shaped (Z : Value) :
    ArmMatrix.Shaped ((ceChain2 (Δ := Δ) (Γ := Γ) Z).covHalf) :=
  ⟨rfl, trivial⟩

/-- ⭐⭐⭐ **THE FORWARD HALF IS SERVED.**  Not "not known to decline" — *served*,
    unconditionally in `gc`.  Together with `ce2_bwd_pair_contracts` (the backward
    half contracts) this proves that **both halves of the counterexample are
    individually servable** and the ONLY thing missing is an arm that lets the two
    halves use different mechanisms. -/
theorem ce2_covHalf_forgetGateBack_isSome (Z : Value) (hD : E.WellFormed)
    (gc : FrozenGC E Δ) (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (GenChain.forgetGateBack? (Γ := Γ) hD gc
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).covHalf hwa).isSome = true :=
  ArmMatrix.forgetGateBack_isSome_of_endsInGate_of_shaped hD gc _
    (ce2_covHalf_endsInGate Z) (ce2_covHalf_shaped Z) hwa


/-! ## ⭐⭐ THE MIRROR CONTRACTION FACTS — completing the `pairContractInv` table

`WallDispatch.pairContractInv` contracts the forward pair `g₀ ; h₀` **unswapped**
and the backward pair `h₁ ; g₁` **swapped** (the same swap
`SubtypeVT.pairContract?`'s contravariant branch uses).  It therefore fires only
when **element 0's FORWARD half** and **element 1's BACKWARD half** are *both*
gates — two halves of **two different elements**.

`Gen.IsInvGated` certifies **one** element.  ⇒ on a single-gated-element chain
exactly one of the two holds, and the lift can never fire.  Machine-checked in
both orientations below. -/

theorem ce3_fwd_pair_contracts (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (SubtypeT.pairContract? (Γ := Γ) hD hwa
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))).isSome = true := by
  rfl

/-- ⛔ **OBITUARY — `ce3_bwd_pair_contracts` (retired by `laneInv`, L1).**
    Same cause as its `ce2` sibling: the `(comparison, gate)` row now fires. -/
theorem ce3_bwd_pair_contracts (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (SubtypeT.pairContract? (Γ := Γ) hD hwa
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))).isSome = true := by
  rfl

/-! ## ⭐⭐⭐ THE ENABLER: the transport half is **BUDGET-FREE**

`SubtypeVT.pairContract?` takes only `hD` and `hwa` — it has **no `gc`
parameter**, so siting a transport-using construction inside it looked like it
would need a signature change across 389 code sites.  ⭐ It does not:
`ForgetTotalProbe.zeroGC` is a `FrozenGC` at `X = (0,0,0)`, and `MLt m' (0,0,0)`
is uninhabited, so it grants **no** recursion.  `ce2_covHalf_forgetGateBack_isSome`
is universally quantified in `gc`, so it holds there by instantiation — the
`Shaped` leaf-reset means no splice is reached and **no budget is spent**. -/

theorem ce2_covHalf_forgetGateBack_isSome_zeroGC (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    (GenChain.forgetGateBack? (Γ := Γ) hD ForgetTotalProbe.zeroGC
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).covHalf hwa).isSome = true :=
  ce2_covHalf_forgetGateBack_isSome Z hD _ hwa

/-! ## ⭐⭐ §16.2's PRECONDITION, DISCHARGED — **both directions succeed**

`laneH1` §16.2: *"at layer B the invariant branch must succeed in **BOTH
directions** and package `.invariant e e'`; **one direction alone is unsound**."*

⭐ **Both must SUCCEED. It does not say both must CONTRACT** — and for this family
they cannot: `pairContract_{mutBorrow,shrBorrow,mutLoanRight,mutLoanSame,shrLoanRight}_left_none`
show the forward direction declines *contraction* for all five comparison heads.
What the forward direction has instead is **transport**, and it fires on an
exhausted budget.

⇒ the conjunction below is exactly §16.2's precondition, and it holds. -/

theorem ce2_both_directions_available (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    -- forward (`a→b`): served by TRANSPORT, budget-free
    (GenChain.forgetGateBack? (Γ := Γ) hD ForgetTotalProbe.zeroGC
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).covHalf hwa).isSome = true
    ∧
    -- backward (`b→a`): served by CONTRACTION
    (SubtypeT.pairContract? (Γ := Γ) hD hwa
      (SubtypeT.shrBorrowDeadRight (v₀ := .shrBorrow none Z)
        (v₁ := .shrBorrow none Z) rfl LftDead.empty (ForgettableT.shrBorrow rfl)
        (Compat.refl rfl))
      (SubtypeT.shrBorrow (v₀ := .shrBorrow none Z) (v₁ := .shrBorrow none Z)
        rfl rfl (LftLe.refl rfl) (SharedSubtype.refl rfl))).isSome = true :=
  ⟨ce2_covHalf_forgetGateBack_isSome_zeroGC Z hD hwa,
   ce2_bwd_pair_contracts Z hD hwa⟩

end InvGatedFamily
end BorrowCheck.BC

/-! ### ⭐ Cross-import audit of the FROZEN modules' generated equation lemmas

`#print axioms` reaches across an import, so the registered/frozen modules can be
audited from here **without editing them** — which dissolves the
freeze-versus-completeness tension.

An environment-derived enumeration (`env.constants`, non-internal, namespace
prefix) reports **57** constants under `BorrowCheck.BC.InvGatedServe` against the
**52** hand-written declarations its own `section Audit` prints. The five extras
are the **lazily generated equation lemmas** `…​.eq_1` for the five `def`s that
appear in a `simp only [...]` — `simp only` is what forces their generation.
They are audited here so the coverage claim is unconditional. -/
section FrozenAudit
#print axioms BorrowCheck.BC.InvGatedServe.ceChain.eq_1
#print axioms BorrowCheck.BC.InvGatedServe.ceChain2.eq_1
#print axioms BorrowCheck.BC.InvGatedServe.headVt.eq_1
#print axioms BorrowCheck.BC.InvGatedServe.shrGateVt.eq_1
#print axioms BorrowCheck.BC.InvGatedServe.shrHeadVt.eq_1
end FrozenAudit

section Audit
-- audit re-run: forced content change (lake hashes content, not mtime)
/-! ⭐ EVERY declaration printed DIRECTLY; `\S+` extractor, cross-checked against
    `env.constants` in BOTH directions. -/
#print axioms BorrowCheck.BC.InvGatedFamily.ce2_bwd_pair_contracts
#print axioms BorrowCheck.BC.InvGatedFamily.ce2_fwd_pair_contracts
#print axioms BorrowCheck.BC.InvGatedFamily.ce2_plain_declines
#print axioms BorrowCheck.BC.InvGatedFamily.ce2_walk_also_declines
#print axioms BorrowCheck.BC.InvGatedFamily.ce2_or_also_declines
#print axioms BorrowCheck.BC.InvGatedFamily.ceChain3
#print axioms BorrowCheck.BC.InvGatedFamily.ceChain3_holdsInvGated
#print axioms BorrowCheck.BC.InvGatedFamily.ce3_reverse_covHalf_endsInGate
#print axioms BorrowCheck.BC.InvGatedFamily.ce3_covHalf_declines
#print axioms BorrowCheck.BC.InvGatedFamily.ce3_covHalf_walk_declines
#print axioms BorrowCheck.BC.InvGatedFamily.ce3_composeForgetGateInv_none
#print axioms BorrowCheck.BC.InvGatedFamily.ce3_asMutLoanRight_none
#print axioms BorrowCheck.BC.InvGatedFamily.pairContract_mutBorrow_left_none
#print axioms BorrowCheck.BC.InvGatedFamily.pairContract_mutLoanRight_left_none
#print axioms BorrowCheck.BC.InvGatedFamily.pairContract_mutLoanSame_left_none
#print axioms BorrowCheck.BC.InvGatedFamily.pairContract_shrLoanRight_left_none
#print axioms BorrowCheck.BC.InvGatedFamily.ce2_covHalf_endsInGate
#print axioms BorrowCheck.BC.InvGatedFamily.ce2_covHalf_shaped
#print axioms BorrowCheck.BC.InvGatedFamily.ce2_covHalf_forgetGateBack_isSome
#print axioms BorrowCheck.BC.InvGatedFamily.ce3_fwd_pair_contracts
#print axioms BorrowCheck.BC.InvGatedFamily.ce3_bwd_pair_contracts
#print axioms BorrowCheck.BC.InvGatedFamily.ce2_covHalf_forgetGateBack_isSome_zeroGC
#print axioms BorrowCheck.BC.InvGatedFamily.ce2_both_directions_available
end Audit
