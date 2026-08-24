import BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalRefute
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FrontWalk
import BorrowCheck.BC.Proofs.Transitivity.Scratch.CompFeasibility
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ForgetTotalBudget —
  **the budget-aware restatement of `Coverage.ForgetBackTotalOn` (hole D9 / `hT`).**

  `ForgetBackTotalOn` quantifies **universally** over the adversarial budget
  `gc : FrozenGC D Δ`, and in that form it is **FALSE**: `Scratch/ForgetTotalRefute.lean`
  exhibits a covariant `Subtype-MutableBorrow` `base` chain in the `allBase` domain on which
  the sole budget-consuming arm declines at `gc = zeroGC`.

  But the only consumer — `Hole16.cov_composeForgetGate_of_endsInGate`, via
  `composeForgetGate_isSome_of_walk` — **builds the budget itself**, as
  `gc = ⟨(c.comp₁, c.decl, c.mass), rec⟩`, and applies `hT` only to single materialised
  bases.  So the operative question is not the `∀ gc` statement but the budget-aware one:
  *false for all budgets, true for the budget actually used.*

  This module states that restatement and **proves the bridge**: `hT'`
  (`ForgetBackBudgetTotalOn`, `MLe` side-condition) fires the real consumer
  `composeForgetGate` exactly where `hT` did (`composeForgetGate_isSome_of_walk'`,
  `sorryAx`-free), modulo an explicit measure-monotonicity hypothesis `ElemsBelow`.
  See `reports/report-laneer-forget-total-refute.md` §7–§10 for the two remaining
  obligations (the subst-element node-containment fact behind `ElemsBelow`, and the
  RULE-41 `normaliseFull` one-element-preservation wall behind `hT'` itself).

  Created by the supervisor and pre-registered in the `Scratch` aggregator
  so that the owning agent never has to edit `Scratch.lean` (a shared file).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace ForgetTotalBudget

open BorrowCheck.BC.ForgetTotalProbe

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## The budget-aware restatement

`Coverage.ForgetBackTotalOn` asserts totality for **every** `gc`.  The honest
form asserts it only when the frozen budget `gc.X` **dominates the chain's own
GC-measure** `(c.comp₁, c.decl, c.mass)` — the `MLe` side-condition.  This is
exactly the shape the consumer justifies: `composeForgetGate_isSome_of_walk`
builds `gc := ⟨(c₀.comp₁, c₀.decl, c₀.mass), rec⟩` for the walked chain `c₀`, so
every one-element sub-chain it hands `hT` is measure-below that budget.

⚠ `MLe` (not `MLt`) is the correct side-condition: the splice inside
`forgetBack` performs its OWN strict descent `MLt (k) (c)` on the spliced chain
`k`, and `MLt.trans_MLe` (`SubtypeTMeasure.lean`) composes that with `MLe (c)
gc.X` to give the splice's own requirement `MLt (k) gc.X`.  A bare `MLt (c) gc.X`
would be *unnecessarily strong* and, at a one-element domain where `decl = 0`,
not always dischargeable; `MLe` is both dischargeable and sufficient.

⭐⭐ **VERIFIED against BOTH consumers (2026-08-23, re: `lanefg`'s flag).**  The
consumer builds `gc.X = (c₀.comp₁, c₀.decl, c₀.mass)` for the ENCLOSING walked
chain `c₀`, and applies `hT` to single **sub-element** chains
`GenChain.single g.materialise` (`g` an element of `c₀`).  So the hT-application's
side-condition is `MLe ((single g.mat).triple) (c₀.triple)` — **element ≤
enclosing, NOT reflexive**.  This holds identically at `composeForgetGate_isSome_of_walk`
(H1's `Hgated` route) and at `mutLoanRightForgetOr?_isSome` (H3's `Hgate` route,
`HgateAttack.gatedGuardResidual_cov_of_hT`); the two use `hT` at the **same**
budget pattern — there is no H1/H3 budget divergence.
⇒ Neither the strict-`MLt` form (correctly rejected by `lanefg`) NOR a pure
"bind `gc.X := c.triple`" reflexive form matches the consumer: `gc.X` is the
enclosing triple while the passed chain is a sub-element, so `gc.X ≠
(passedChain).triple`.  The **`MLe` side-condition is the form that fits**, and it
is reflexive-safe (`forgetBack_isSome_reflexive_budget` below discharges the
degenerate `gc.X = c.triple` case by `MLe.rfl`, subsuming the "bind" form). -/
def ForgetBackBudgetTotalOn (P : ∀ {Γ' : LftCtx} {a' b' : Value},
    GenChain D Δ Γ' .covariant a' b' → Prop) : Prop :=
  ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
    (c : GenChain D Δ Γ' .covariant a' b') (hf : ForgettableT D Δ Γ' ins' b')
    (gc : FrozenGC D Δ),
    P c → MLe (c.comp₁, c.decl, c.mass) gc.X →
    (forgetBack c hf gc).isSome = true

/-- ⭐ **The `MLe` form subsumes the "fixed / reflexive budget" form.**  When the
    frozen budget IS the chain's own triple `⟨(c.comp₁, c.decl, c.mass), rec⟩`,
    the `MLe` side-condition is discharged by `MLe.rfl`.  So a caller who wants the
    reflexive-budget case (`lanefg`'s framing) gets it directly, with no separate
    statement — and callers who need the strictly-larger enclosing budget (the
    actual walk) use the `MLe` premise. -/
theorem forgetBack_isSome_reflexive_budget
    (hT' : ForgetBackBudgetTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
    (c : GenChain D Δ Γ' .covariant a' b') (hf : ForgettableT D Δ Γ' ins' b')
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hP : c.AllUses GenKinds.allBase) :
    (forgetBack c hf ⟨(c.comp₁, c.decl, c.mass), rec⟩).isSome = true :=
  hT' c hf ⟨(c.comp₁, c.decl, c.mass), rec⟩ hP (MLe.rfl _)

/-! ## Step 1 — the bridge, innermost: `hT'` slots in exactly where `hT` did

`Gen.forgetStepOr?_isSome_allBase` (`Scratch/FrontWalk.lean:107`) is the ONE site
that consumes `hT`.  Here it is re-proved against `ForgetBackBudgetTotalOn`, with
the extra side-condition the restatement demands: the materialised element's
GC-measure is `MLe`-below the frozen budget. -/
theorem forgetStepOr?_isSome_allBase' {ins : Bool}
    (gc : FrozenGC D Δ)
    (hT' : ForgetBackBudgetTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {a b : Value} (g : Gen D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b)
    (hle : MLe ((GenChain.single g.materialise).comp₁,
      (GenChain.single g.materialise).decl,
      (GenChain.single g.materialise).mass) gc.X) :
    (Gen.forgetStepOr? gc g hf).isSome = true := by
  have hm := hT' (GenChain.single g.materialise) hf gc trivial hle
  simp only [Gen.forgetStepOr?]
  cases hc : forgetBack (GenChain.single g) hf gc with
  | none => exact hm
  | some _ => rfl

/-! ### ⭐ Route-robustness — the bridge does not hard-code `gc.X.1 = c.comp₁`

`laneep`'s `AppendMeasure`/`SpliceMeasure` analysis shows the splice's fresh gate
carries nodes derived from `hf`, which `GenChain.comp₁` (= `gc.X.1`) excludes.
There are two resolutions: **route (i)** — the `hf` nodes stay contained in the
chain (`SpliceMeasure.ForgetOutputBound.1`, `hf'.nodes.Subperm (ForgetState.nodes
c hf)`; `gateStep_comp₁_le` then gives `ForgetState.comp₁ (single g) hf ≤
(cons g t).comp₁`), so `c.comp₁` already suffices; **route (ii)** — pad the
budget's first component to `ForgetState.comp₁ c hf`.

The bridge threads the side-condition triple **opaquely into `hT'`**, so it
survives EITHER resolution.  Here is the route-(ii) innermost lemma, byte-identical
proof, against the `ForgetState.comp₁`-padded restatement — evidence the
architecture is route-agnostic. -/
def ForgetBackBudgetTotalOn₂ (P : ∀ {Γ' : LftCtx} {a' b' : Value},
    GenChain D Δ Γ' .covariant a' b' → Prop) : Prop :=
  ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
    (c : GenChain D Δ Γ' .covariant a' b') (hf : ForgettableT D Δ Γ' ins' b')
    (gc : FrozenGC D Δ),
    P c → MLe (ForgetState.comp₁ c hf, c.decl, c.mass) gc.X →
    (forgetBack c hf gc).isSome = true

theorem forgetStepOr?_isSome_allBase₂ {ins : Bool}
    (gc : FrozenGC D Δ)
    (hT' : ForgetBackBudgetTotalOn₂ (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {a b : Value} (g : Gen D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b)
    (hle : MLe (ForgetState.comp₁ (GenChain.single g.materialise) hf,
      (GenChain.single g.materialise).decl,
      (GenChain.single g.materialise).mass) gc.X) :
    (Gen.forgetStepOr? gc g hf).isSome = true := by
  have hm := hT' (GenChain.single g.materialise) hf gc trivial hle
  simp only [Gen.forgetStepOr?]
  cases hc : forgetBack (GenChain.single g) hf gc with
  | none => exact hm
  | some _ => rfl

/-! ## ⭐⭐ THE CORRECT RESTATEMENT — `ForgetBackBudgetTotalOn₃` (laneer2, §16)

⛔ **`ForgetBackBudgetTotalOn` (bare `c.comp₁`) and `…₂` (`ForgetState.comp₁ c hf`
but mass slot `c.mass`) are BOTH insufficient.**  On a live `mutBorrow` base the
sole firing arm is `forgetMutBorrow` (arm 8), whose splice hands the GC recursion a
chain `k = s.append (.cons (Gen.base (.covariant hend.1)) t)` where the gate
`hend.1` comes from `hf.descMutBorrow` and carries `hf`-derived nodes
(`hend.1.nodes.Sublist hf.nodes`) **and** size (`≤ hf.size`).  On `allBase` the
`decl` free-case is dead (`ForgetTotalProve.splice_free_case_unavailable_on_allBase`),
so the splice needs BOTH `k.comp₁ ≤ gc.X.1` (picks up `hf.nodes`) and
`k.mass < gc.X.2.2` (picks up `hf.size` via `spliced_mass_eq`).  A side-condition
that bounds only `c` leaves `hf` free ⇒ a large-`hf` `forgetBack _ _ gc = none`
counterexample.

⇒ **The consumable side-condition is the FULL forget-state measure**
`MLe (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size) gc.X` — bounding both `hf`'s
nodes (first slot) and `hf`'s size (third slot).  This is exactly the walk-step
measure of `SpliceMeasure.gateStep_ordered_of_bound`.  The consumer budget
`gc.X = (C.comp₁, C.decl, C.mass)` stays **UNCHANGED**; the `hf`-augmented slots are
discharged in the walk by `SpliceMeasure.ForgetOutputBound` (⇐ node+size
conservation of the GC recursion, §17). -/
def ForgetBackBudgetTotalOn₃ (P : ∀ {Γ' : LftCtx} {a' b' : Value},
    GenChain D Δ Γ' .covariant a' b' → Prop) : Prop :=
  ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
    (c : GenChain D Δ Γ' .covariant a' b') (hf : ForgettableT D Δ Γ' ins' b')
    (gc : FrozenGC D Δ),
    P c → MLe (ForgetState.comp₁ c hf, c.decl, c.mass + hf.size) gc.X →
    (forgetBack c hf gc).isSome = true

/-- ✅ **The corrected inner consumption lemma.**  Slots into the walk exactly where
    `hT` did, against the `₃` side-condition — the one `SpliceMeasure`'s ordered
    walk-step actually supplies. -/
theorem forgetStepOr?_isSome_allBase₃ {ins : Bool}
    (gc : FrozenGC D Δ)
    (hT' : ForgetBackBudgetTotalOn₃ (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {a b : Value} (g : Gen D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b)
    (hle : MLe (ForgetState.comp₁ (GenChain.single g.materialise) hf,
      (GenChain.single g.materialise).decl,
      (GenChain.single g.materialise).mass + hf.size) gc.X) :
    (Gen.forgetStepOr? gc g hf).isSome = true := by
  have hm := hT' (GenChain.single g.materialise) hf gc trivial hle
  simp only [Gen.forgetStepOr?]
  cases hc : forgetBack (GenChain.single g) hf gc with
  | none => exact hm
  | some _ => rfl

/-! ## ⭐⭐ SPECULATIVE — the SIZE-ONLY restatement (the `FMeasure'` pivot, `comp₁` dropped)

Built AHEAD of `laneep2` pinning the `FMeasure'` shape (`StructArmNodes.lean` §4,
`FMeasure' = (hf.size, c.decl, c.mass)` — `comp₁` dropped), so the swap is one `def`.

⭐ **Why this was BUILT to survive the node refutation.** The node axis `k.comp₁ ≤ gc.X.1`
was thought refuted (now §39: only on a non-`Fresh` chain — a dedup artifact — so the node
axis is OPEN again).  Dropping `comp₁` removes it regardless.  What remains is the **mass
axis**.  ⚠⚠ **CAVEAT (§33, §39):** the per-step forget-output SIZE bound `hf'.size ≤ c.mass
+ hf.size` does NOT obviously hold — `gate_size_eq_hf_endable` shows the `+ hf.size` slack
cancels against the splice gate, reducing it to the GC-recursion size bound
`out.size ≤ k'.mass`, whose refutation is stamp-INDEPENDENT (size is a rule-count) and so
plausibly survives freshness (§39, leaning-refuted-but-OPEN).  ⇒ **this size-only route is
NOT known to work; its mass axis inherits the open size question.** Retained as the
`comp₁`-free restatement object; do not read the header below as a survival claim.

The side-condition drops the `comp₁` component of `gc.X` and keeps `(decl, mass)`, with
`hf.size` summed into the mass slot (exactly `FMeasure'`'s ordering, `size` folded into
`mass` on the GC side).  Stated against the CURRENT `FrozenGC` (whose `X` is still a
triple); when the re-grade changes `gc.X`'s type, only this `def` and the mass projection
move. -/
def ForgetBackBudgetTotalOn_size (P : ∀ {Γ' : LftCtx} {a' b' : Value},
    GenChain D Δ Γ' .covariant a' b' → Prop) : Prop :=
  ∀ {Γ' : LftCtx} {ins' : Bool} {a' b' : Value}
    (c : GenChain D Δ Γ' .covariant a' b') (hf : ForgettableT D Δ Γ' ins' b')
    (gc : FrozenGC D Δ),
    P c → c.decl ≤ gc.X.2.1 → c.mass + hf.size ≤ gc.X.2.2 →
    (forgetBack c hf gc).isSome = true

/-- ✅ **The size-only inner consumption lemma** — same plumbing as `…₃`, against the
    `comp₁`-free side-condition.  Green regardless of the re-grade (the plumbing is
    measure-agnostic); only its hypothesis shape tracks the pivot. -/
theorem forgetStepOr?_isSome_allBase_size {ins : Bool}
    (gc : FrozenGC D Δ)
    (hT' : ForgetBackBudgetTotalOn_size (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {a b : Value} (g : Gen D Δ Γ .covariant a b)
    (hf : ForgettableT D Δ Γ ins b)
    (hd : (GenChain.single g.materialise).decl ≤ gc.X.2.1)
    (hm : (GenChain.single g.materialise).mass + hf.size ≤ gc.X.2.2) :
    (Gen.forgetStepOr? gc g hf).isSome = true := by
  have hm' := hT' (GenChain.single g.materialise) hf gc trivial hd hm
  simp only [Gen.forgetStepOr?]
  cases hc : forgetBack (GenChain.single g) hf gc with
  | none => exact hm'
  | some _ => rfl

/-- ⚠ **THE SLACK-CANCELLATION IDENTITY (laneer2 §33; size status RE-OPENED §39).**  In the
    `mutBorrow`-splice ENDABLE branch the gate the splice inserts is `SubtypeVT.covariant
    hsub` where `hsub` is EXACTLY the derivation `hf.descMutBorrow` hands back, and for `hf =
    mutBorrowEndable hv hsub` we have `hf.size = 1 + hsub.size` — so **the gate's size EQUALS
    `hf.size`** (both `1 + hsub.size`).  Since `spliced_mass_eq` gives `k'.mass = s.mass +
    gate.size + t.mass`, the `+ hf.size` in `hf'.size ≤ c.mass + hf.size` is CANCELLED by
    `gate.size`, leaving effective slack `c.mass − (s.mass + t.mass)` — the `mutBorrow`
    wrapper overhead, a bounded CONSTANT.  ⇒ `ForgetOutputBound.size` reduces to
    `out.size ≤ k'.mass + O(1)` — the GC-recursion SIZE bound.  ⚠⚠ **Whether THAT bound is
    refuted is RE-OPENED (§39):** `laneep2`'s size witness was on a NON-`Fresh` chain, and my
    bounds are `Fresh`-guarded.  Unlike the node/`card` bound (which dissolves to a tie under
    freshness — a dedup artifact), SIZE is a rule-COUNT with no dedup, so it is
    stamp-INDEPENDENT; the composed output duplicates the field derivation (machine-checked
    `CompFeasibility.nodes_hout = [uout, uq, u₂, uq, u₂]` — `q` twice), which is structural,
    so the size margin PLAUSIBLY survives freshness.  But this is NOT re-confirmed on a
    `Fresh` chain, so I do NOT assert "size refuted" — it is **OPEN, leaning-refuted**
    (§39).  This lemma machine-checks only the exact size EQUALITY the reduction turns on
    (`gate.size = hf.size`), which stands regardless. -/
theorem gate_size_eq_hf_endable {inside : Bool} {v : Value} {β : Option Lifetime}
    {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ Γ τ_c τ_p) :
    (SubtypeVT.covariant hsub).size
      = (ForgettableT.mutBorrowEndable (inside := inside) hv hsub).size := by
  simp only [SubtypeVT.size, ForgettableT.size]

/-- And the endable output IS the composed output, exactly: `hf'.size = out.size`
    (`hf' = mutBorrowEndable ha hsub`, `hsub = (gcRec k').out_cov`,
    `hf'.size = 1 + hsub.size = 1 + (out.size − 1) = out.size`).  So
    `ForgetOutputBound.size` on this branch is literally `out.size ≤ c.mass + hf.size`,
    and with the cancellation above `= out.size ≤ k'.mass` — the refuted bound. -/
theorem endable_output_size {inside : Bool} {v : Value} {β : Option Lifetime}
    {τ_p τ_c : Value} (hv : v = .mutBorrow β τ_p τ_c)
    (hsub : SubtypeT D Δ Γ τ_c τ_p) :
    (ForgettableT.mutBorrowEndable (inside := inside) hv hsub).size
      = 1 + hsub.size := by
  simp only [ForgettableT.size]

/-! ## ⭐ DELIVERABLE (a) — the exact bound the bridge demands of `ComposeRec`

⛔⛔ **REFUTED on the `Fresh` domain — via the SIZE conjunct, machine-checked in-domain
(laneer2 §41).**  This bound is `Fresh`-GUARDED (`c'.Reachable → c'.Fresh → …` below) and
binds BOTH conjuncts `card out.nodes ≤ card c'.nodes` ∧ `out.size ≤ c'.mass`.  Status of
each on the `Fresh` domain, now settled:
- **NODE conjunct — OPEN, ties.**  `laneep2`'s node refutation used a NON-`Fresh` chain
  (`c_stamps = [0,0,0]`); the `card 2 < 3` gap was a **dedup under-count from the shared
  stamp `0`**.  With DISTINCT (`Fresh`) stamps `card c'.nodes = 3`, so it is `3 ≤ 3` — a
  **TIE** (`CompFeasibility.output_ties_on_fresh`).  My §27 "REFUTED" was wrong for the same
  reason; RETRACTED.
- **SIZE conjunct — ⛔ REFUTED on `Fresh`, MACHINE-CHECKED (§41 below).**  `SubtypeT.size`
  is a rule-COUNT with NO dedup, so it is stamp-INDEPENDENT and the freshness reprieve does
  NOT apply.  On the genuinely `Fresh` witness `FieldCE.c'` (`cPrime_fresh` — stamps
  `[0,1,2]`, `Nodup`), `c'.mass = 14` (`cPrime_mass_eq`) but the forced `adtStruct` output
  has size `17` (`hout_cov_size_eq`), so `¬ (17 ≤ 14)` (`size_bound_refuted_on_fresh`).  The
  composition DUPLICATES the field derivation (`nodes_hout` lists `q` twice) and `size`
  counts both — structural, freshness-invariant.
⇒ **the conjunction is uninhabited on `Fresh` (a node tie is worthless once the size
conjunct fails), so `ComposeRecBounded` IS refuted on its own `Fresh` domain — hence `hT` is
genuinely dead via the SIZE axis.**  (The refutation is machine-checked for the CANONICAL
forced output; every output has size ≥ 16 by `adt ≤ cons ⇒ adtStruct` being the only rule —
the size analogue of `laneep2`'s `forced_covariant_ge_3`.)

⭐ **What still stands (measure fact, witness-independent):** the splice's `MLt` is
lexicographic with `comp₁` FIRST (`SubtypeTMeasure.lean:1063`), so `k.comp₁ ≤ gc.X.1` is an
unavoidable prerequisite — the node axis is load-bearing, not lex-skippable.  That is a fact
about the measure, not the witness, and is unaffected.  ⚠ The SIZE conjunct `out.size ≤
c'.mass` is a rule-COUNT (no dedup, so stamp-INDEPENDENT); whether it holds on `Fresh` is a
SEPARATE question from the node one (§39). -/
abbrev ComposeRecBounded (D : DeclCtx) (Δ : TyVarCtx) (m : Nat × Nat × Nat) : Type :=
  ∀ {Γ' : LftCtx} {p' : Variance} {a' b' : Value}
    (c' : GenChain D Δ Γ' p' a' b'), c'.Reachable → c'.Fresh → a'.WellFormed D Δ →
    b'.WellFormed D Δ → MLt (c'.comp₁, c'.decl, c'.mass) m →
    { out : SubtypeVT D Δ Γ' p' a' b' //
        c'.AllUses GenKinds.allBase →
          (DerivSkel.card out.nodes ≤ DerivSkel.card c'.nodes ∧ out.size ≤ c'.mass) }

/-! ## ⭐ DELIVERABLE (d) — the demand phrased against `FrozenGC.splice?` ALONE

⚠⚠ **RETRACTED on the node conjunct (laneer2 §39).**  `SpliceBounded` is `Fresh`-GUARDED
(`(hF : k.Fresh)` below), and `laneep2`'s counterexample is NOT `Fresh` — so it is out of
domain and does not refute the `card` conjunct.  Under freshness the `card` gap is a tie
(`3 ≤ 3`), a dedup artifact of the shared stamp `0`.  ⇒ **NODE conjunct OPEN on `Fresh`**,
not refuted.  The size conjunct is stamp-independent (§39). -/
def SpliceBounded (gc : FrozenGC D Δ) : Prop :=
  ∀ {Γ' : LftCtx} {x y : Value} (k : GenChain D Δ Γ' .covariant x y)
    (hR : k.Reachable) (hF : k.Fresh) (hx : x.WellFormed D Δ) (hy : y.WellFormed D Δ)
    (hlt : MLt (k.comp₁, k.decl, k.mass) gc.X),
    k.AllUses GenKinds.allBase →
      DerivSkel.card (gc.gcRec k hR hF hx hy hlt).nodes ≤ DerivSkel.card k.nodes ∧
        (gc.gcRec k hR hF hx hy hlt).size ≤ k.mass

/-! ## ⭐ DELIVERABLE (2) — `ForgetOutputBound` in the CARDINALITY form

⚠⚠ **NODE conjunct RETRACTED (laneer2 §39)** — it inherited the non-`Fresh` `card`
refutation, which is a dedup artifact (tie under freshness).  ⇒ **OPEN on `Fresh`.**  The
SIZE conjunct `hf'.size ≤ c.mass + hf.size` is a stamp-independent rule-count; its status is
the separate §39 question (the `mutBorrow`-output duplication is machine-checked in
`CompFeasibility.nodes_hout = [uout, uq, u₂, uq, u₂]` — `q` twice — so the SIZE half may
survive freshness even though the NODE half dissolves; flagged for re-confirmation). -/
def ForgetOutputBoundCard : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ins : Bool} {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (hf' : ForgettableT D Δ Γ ins a) (gc : FrozenGC D Δ),
    forgetBack c hf gc = some hf' →
      DerivSkel.card hf'.nodes ≤ ForgetState.comp₁ c hf ∧ hf'.size ≤ c.mass + hf.size

/-! ## ⭐ PIVOT MAP — CORRECTED by `laneer2` (§16): the `₃` form is the object

⛔ **The pre-`laneer2` reading of this table (bare `ForgetBackBudgetTotalOn` = the
"TRUE branch" that fires) is WRONG.**  Tracing the splice to source
(`SpliceMeasure.gateStep_ordered_of_bound`) shows the walk step is ordered by the
FULL forget-state measure `(ForgetState.comp₁ (single g) hf, decl, mass + hf.size)`
— it carries `hf`'s nodes AND size.  A side-condition bounding only `c` (bare, or
`…₂`'s `c.mass`) leaves the `hf`-derived gate the splice inserts unbounded ⇒ a
large-`hf` `forgetBack _ _ gc = none` counterexample.  The consumable object is
`ForgetBackBudgetTotalOn₃` (below), whose side-condition is exactly that measure.

| interface | side-condition | consumer budget `gc.X` | status |
|---|---|---|---|
| `ForgetBackBudgetTotalOn`  | `MLe (c.comp₁, decl, c.mass) gc.X`            | `C.triple` | ⛔ **INSUFFICIENT** — `hf` free |
| `ForgetBackBudgetTotalOn₂` | `MLe (ForgetState.comp₁ c hf, decl, c.mass) gc.X` | `C.triple` | ⛔ mass slot omits `hf.size` |
| **`ForgetBackBudgetTotalOn₃`** | `MLe (ForgetState.comp₁ c hf, decl, c.mass + hf.size) gc.X` | **`C.triple` — UNCHANGED** | ✅ **the object; matches `gateStep_ordered_of_bound`** |

⭐ **Crucially the CONSUMER budget stays `C.triple` — no composeFuel/`rec` change.**
The predecessor's "route (ii)" wrongly bundled the `ForgetState`-shaped side-condition
with padding `gc.X.1` to `ForgetState.comp₁ C hf`; those are orthogonal.  The `₃`
side-condition is discharged against the unchanged `C.triple` by
`SpliceMeasure.ForgetOutputBound` (⇐ the GC-recursion node+size conservation
published as `ComposeRecBounded`, §17) threaded down the walk.

The inner consumption lemma `forgetStepOr?_isSome_allBase₃` is present and green.
The `'`/`₂` inner lemmas and the bare outer bridge `composeForgetGate_isSome_of_walk'`
below are KEPT (green) as the record, but ⚠ the bare outer bridge consumes the
INSUFFICIENT `ForgetBackBudgetTotalOn` and is therefore NOT dischargeable; the
`₃` outer walk (dynamic, threading `ForgetOutputBound` per
`gateStep_ordered_of_bound`) is the remaining work — `elemsBelow_of_denoteBounded`
below performs its static half. -/

/-- The per-element side-condition the walk must discharge (route TRUE): every
    element's materialised GC-measure is `MLe`-below the frozen budget. -/
def ElemsBelow (gc : FrozenGC D Δ) :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single g =>
      MLe ((GenChain.single g.materialise).comp₁,
        (GenChain.single g.materialise).decl,
        (GenChain.single g.materialise).mass) gc.X
  | _, _, .cons g t =>
      MLe ((GenChain.single g.materialise).comp₁,
        (GenChain.single g.materialise).decl,
        (GenChain.single g.materialise).mass) gc.X ∧ ElemsBelow gc t

/-! ## Step 1 — the bridge, outward through the covariant gate walk -/

/-- The covariant gate walk fires, threading the budget side-condition. -/
theorem forgetGateBackWalk?_isSome' (hD : D.WellFormed) (gc : FrozenGC D Δ)
    (hT' : ForgetBackBudgetTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase)) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ),
      GenChain.EndsInGate c → ElemsBelow gc c →
      (GenChain.forgetGateBackWalk? hD gc c hwa).isSome = true
  | _, _, .single _, _, h, _ => h
  | _, _, .cons g t, hwa, h, hb => by
      have hrec := forgetGateBackWalk?_isSome' hD gc hT' t
        ((Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa) h hb.2
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hrec
      have hstep := forgetStepOr?_isSome_allBase' gc hT' g v.2 hb.1
      obtain ⟨hfa, hx⟩ := Option.isSome_iff_exists.mp hstep
      simp only [GenChain.forgetGateBackWalk?, hv, hx]
      rfl

/-- The dispatched covariant gate view fires. -/
theorem forgetGateBackOr?_isSome' (hD : D.WellFormed) (gc : FrozenGC D Δ)
    (hT' : ForgetBackBudgetTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c => c.AllUses GenKinds.allBase))
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ)
    (h : GenChain.EndsInGate c) (hb : ElemsBelow gc c) :
    (GenChain.forgetGateBackOr? hD gc c hwa).isSome = true := by
  have hw := forgetGateBackWalk?_isSome' hD gc hT' c hwa h hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hw
  simp only [GenChain.forgetGateBackOr?]
  cases hc : GenChain.forgetGateBack? hD gc c hwa with
  | none => simp only [hv]; rfl
  | some _ => rfl

/-- ✅✅ **Step 1 COMPLETE — the bridging lemma.**  With `hT'` (budget-aware) in
    place of `hT`, the real consumer `composeForgetGate` still fires, provided the
    walked normalised chain's elements are measure-below the frozen budget
    `⟨(c.comp₁, c.decl, c.mass), rec⟩` — the `ElemsBelow` obligation, which §7
    below discharges.  Structurally identical to
    `composeForgetGate_isSome_of_walk` (`Scratch/FrontWalk.lean:221`); the only
    change is `hT ↝ hT'` and the added `hbound`. -/
theorem composeForgetGate_isSome_of_walk' {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ)
    (hT' : ForgetBackBudgetTotalOn (D := D) (Δ := Δ)
      (fun {_ _ _} c' => c'.AllUses GenKinds.allBase))
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : GenChain.EndsInGate w.1)
    (hbound : ElemsBelow ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1) :
    (composeForgetGate hD hwa c w rec).isSome = true := by
  have hfire := forgetGateBackOr?_isSome' hD
    ⟨(c.comp₁, c.decl, c.mass), rec⟩ hT' w.1 hwa h hbound
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfire
  simp only [composeForgetGate, hv]
  rfl

/-! ## ⭐ DELIVERABLE (b) — `ElemsBelow` reduced to materialise-conservation

`ElemsBelow` (the TRUE-branch outer-bridge obligation) reduces, per element `g`, to
a **materialise-conservation** bound: the materialised element's node-count and size
sit under the frozen budget.  Because `Gen.materialise g = Gen.base g.denote`, the
element's `comp₁` is `DerivSkel.card g.denote.nodes` and its `mass` is
`g.denote.size` (the two `rfl` lemmas below), and its `decl` is `0`.

⚠ **This is a DIFFERENT node-conservation from §17's GC-recursion one.**
`Gen.denote` of a `subst` is `Value.substDeclT …` and of a `declSub` is
`Nonempty.some` (`SubtypeTGen.lean:196-205`) — NOT `composeFuel`.  So:
* **`base`** element — `Gen.denote (base h) = h`, so `denote.nodes = g.nodes` and
  `denote.size = g.mass` **by `rfl`** (`materialise_base_*` below): conservation is
  free, and `ElemsBelow` closes as soon as the element's own nodes/mass sit under the
  budget (an all-`base` normalised chain).
* **`subst`** element — `denote.nodes` vs `Gen.nodes` is the open wall recorded at
  `ForgetCoverage.lean` §60.1; BLOCKED, tractable, isolated.
* **`declSub`** element — `denote = Nonempty.some`, UNCONTROLLED nodes/size, so
  `ElemsBelow` is **FALSE** on chains carrying a `declSub` unless it is excluded.

So `ElemsBelow` is closeable exactly on chains whose elements materialise without
node/size inflation. `elemsBelow_of_denoteBounded` performs the reduction to that
named per-element bound; `materialise_base_nodes`/`_size` close it for `base`. -/

theorem single_materialise_comp₁ {a b : Value} (g : Gen D Δ Γ .covariant a b) :
    (GenChain.single g.materialise).comp₁ = DerivSkel.card g.denote.nodes := rfl

theorem single_materialise_mass {a b : Value} (g : Gen D Δ Γ .covariant a b) :
    (GenChain.single g.materialise).mass = g.denote.size := rfl

theorem single_materialise_decl {a b : Value} (g : Gen D Δ Γ .covariant a b) :
    (GenChain.single g.materialise).decl = 0 := rfl

/-- ✅✅ **Every `SubtypeVT` derivation has positive size** — each rule contributes a
    `1 +`.  This is the fact the mass-strictness the `FMeasure'` pivot needs rests on. -/
theorem SubtypeVT.size_pos {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    0 < h.size := by
  cases h <;> simp only [SubtypeVT.size] <;> omega

/-- ✅✅ **A MATERIALISED element has POSITIVE mass — unconditionally.**  `Gen.materialise
    g = Gen.base g.denote`, and a `base`'s mass is its derivation's size, which is `≥ 1`.
    ⇒ **NO materialised element is zero-mass**, so the mass-strict decrease the `FMeasure'`
    pivot needs (`k.mass < gc.X.mass`, carried by `comp₁` before the re-grade) IS available
    on every element the walk crosses.  This resolves the supervisor's zero-mass worry:
    the failure mode that would kill the size route (a `mass = 0` element) cannot arise for
    a materialised element. -/
theorem single_materialise_mass_pos {a b : Value} (g : Gen D Δ Γ .covariant a b) :
    0 < (GenChain.single g.materialise).mass := by
  rw [single_materialise_mass]; exact SubtypeVT.size_pos g.denote

/-- ✅✅ **NO element of an `allBase` chain is zero-mass.**  `allBase` admits only `base`
    elements, and a `base`'s mass is `SubtypeVT.size ≥ 1`.  (`declSub` — the only
    zero-mass constructor, `Gen.mass (.declSub …) = 0` — is excluded on `allBase`.)  ⇒ the
    per-element strict mass drop the `FMeasure'` pivot relies on is available on the whole
    walked chain, not merely on the materialised fallback. -/
theorem Gen.mass_pos_of_allBase {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.Uses GenKinds.allBase) : 0 < g.mass := by
  cases g with
  | base hb => exact SubtypeVT.size_pos hb
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [Gen.Uses, GenKinds.allBase] at h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [Gen.Uses, GenKinds.allBase] at h
  | flip _ => exact h.1.elim
  | both _ _ => exact h.1.elim

/-- ✅ **The size-only `decl` side-condition is FREE** — a materialised element has
    `decl = 0`, so it holds against ANY budget.  This is the ENTIRE static half of the
    size-only outer obligation (the node half is gone under the `FMeasure'` pivot); only
    the `hf`-dynamic, `gcRec`-node-independent mass bound remains. -/
theorem single_materialise_decl_le {a b : Value} (g : Gen D Δ Γ .covariant a b)
    (gc : FrozenGC D Δ) : (GenChain.single g.materialise).decl ≤ gc.X.2.1 := by
  rw [single_materialise_decl]; exact Nat.zero_le _

/-- ✅ **Materialise-conservation is FREE for a `base` element.** -/
theorem materialise_base_nodes {a b : Value} (h : SubtypeVT D Δ Γ .covariant a b) :
    (Gen.base h).denote.nodes = (Gen.base h).nodes := rfl

theorem materialise_base_size {a b : Value} (h : SubtypeVT D Δ Γ .covariant a b) :
    (Gen.base h).denote.size = (Gen.base h).mass := rfl

/-- The per-element materialise-conservation bound against a frozen budget: the
    materialised element's node-count and size sit under `gc.X`. -/
def DenoteBounded (gc : FrozenGC D Δ) :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single g =>
      DerivSkel.card g.denote.nodes ≤ gc.X.1 ∧ g.denote.size ≤ gc.X.2.2
  | _, _, .cons g t =>
      (DerivSkel.card g.denote.nodes ≤ gc.X.1 ∧ g.denote.size ≤ gc.X.2.2) ∧
        DenoteBounded gc t

/-- One materialised element is `MLe`-below the budget once its node-count and size
    are (`decl = 0` for a `base`). -/
theorem elemBelow_single_of_bounds {a b : Value} (g : Gen D Δ Γ .covariant a b)
    (gc : FrozenGC D Δ)
    (hc : DerivSkel.card g.denote.nodes ≤ gc.X.1)
    (hm : g.denote.size ≤ gc.X.2.2) :
    MLe ((GenChain.single g.materialise).comp₁,
      (GenChain.single g.materialise).decl,
      (GenChain.single g.materialise).mass) gc.X := by
  rw [single_materialise_comp₁, single_materialise_mass, single_materialise_decl]
  exact MLe.of_le hc (Nat.zero_le _) hm

/-- ✅ **The reduction.**  `ElemsBelow` follows from the per-element
    materialise-conservation bound `DenoteBounded`.  This isolates the one open
    input (`denote` node/size vs the budget) from the walk plumbing. -/
theorem elemsBelow_of_denoteBounded (gc : FrozenGC D Δ) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b),
      DenoteBounded gc c → ElemsBelow gc c
  | _, _, .single g, h => elemBelow_single_of_bounds g gc h.1 h.2
  | _, _, .cons g t, h =>
      ⟨elemBelow_single_of_bounds g gc h.1.1 h.1.2,
        elemsBelow_of_denoteBounded gc t h.2⟩

/-- Base-extraction on the `allBase` domain: `denote` is the identity on nodes/size.
    Stated at GENERAL variance so `cases` solves the `flip`/`both` index equations. -/
theorem denote_eq_of_allBase {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.Uses GenKinds.allBase) :
    g.denote.nodes = g.nodes ∧ g.denote.size = g.mass := by
  cases g with
  | base _ => exact ⟨rfl, rfl⟩
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [Gen.Uses, GenKinds.allBase] at h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [Gen.Uses, GenKinds.allBase] at h
  | flip _ => exact h.1.elim
  | both _ _ => exact h.1.elim

/-- ⭐⭐ **`DenoteBounded` holds on the `allBase` domain** — the materialise-conservation
    walls (`subst` §60.1, `declSub` uncontrolled/FALSE) are VACUOUS because `allBase`
    admits only `base` elements (`GenKinds.allBase = ⟨False,…⟩`, so `Gen.Uses`
    is uninhabited at every non-`base` constructor), for which `denote` is the identity
    on nodes/size (`denote_eq_of_allBase`).  All that remains is the element-vs-budget
    node/mass bound, discharged from the walked chain sitting under the budget
    (`w1.nodes ⊆ cX.nodes`, `w1.mass ≤ cX.mass`) — both supplied by `Normalised`'s
    `nodes.Subperm` and, on `allBase`, its `MLe` measure. -/
theorem denoteBounded_of_allBase {a b : Value}
    (cX : GenChain D Δ Γ .covariant a b)
    (rec : ComposeRec D Δ (cX.comp₁, cX.decl, cX.mass)) :
    ∀ {a' b' : Value} (w1 : GenChain D Δ Γ .covariant a' b'),
      w1.AllUses GenKinds.allBase → w1.nodes ⊆ cX.nodes → w1.mass ≤ cX.mass →
      DenoteBounded ⟨(cX.comp₁, cX.decl, cX.mass), rec⟩ w1
  | _, _, .single g, hAB, hsub, hmass => by
      obtain ⟨hn, hs⟩ := denote_eq_of_allBase g hAB
      refine ⟨?_, ?_⟩
      · rw [hn]; exact DerivSkel.card_le_card_of_subset hsub
      · rw [hs]; exact hmass
  | _, _, .cons g t, hAB, hsub, hmass => by
      simp only [GenChain.nodes] at hsub
      simp only [GenChain.mass] at hmass
      obtain ⟨hn, hs⟩ := denote_eq_of_allBase g hAB.1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hn]
        exact DerivSkel.card_le_card_of_subset ((List.subset_append_left _ _).trans hsub)
      · rw [hs]; exact Nat.le_trans (Nat.le_add_right _ _) hmass
      · exact denoteBounded_of_allBase cX rec t hAB.2
          ((List.subset_append_right _ _).trans hsub)
          (Nat.le_trans (Nat.le_add_left _ _) hmass)

/-- ⭐ **`ElemsBelow` CLOSED on the `allBase` domain** — combining the reduction with
    `denoteBounded_of_allBase`.  On `allBase` the outer-bridge obligation is
    unconditional (no materialise wall). -/
theorem elemsBelow_of_allBase {a b : Value}
    (cX : GenChain D Δ Γ .covariant a b)
    (rec : ComposeRec D Δ (cX.comp₁, cX.decl, cX.mass))
    {a' b' : Value} (w1 : GenChain D Δ Γ .covariant a' b')
    (hAB : w1.AllUses GenKinds.allBase) (hsub : w1.nodes ⊆ cX.nodes)
    (hmass : w1.mass ≤ cX.mass) :
    ElemsBelow ⟨(cX.comp₁, cX.decl, cX.mass), rec⟩ w1 :=
  elemsBelow_of_denoteBounded _ w1 (denoteBounded_of_allBase cX rec w1 hAB hsub hmass)

/-! ## ⭐⭐ §39 — THE SIZE BOUND IS REFUTED ON A GENUINELY `Fresh` WITNESS (machine-checked)

Settling the gating question.  `laneep2`'s witness (`FieldCE`/`CompFeasibility`) is
`adt "T" [] [A] ≤ cons "T" 0 [] [L] [box L]`, and its stamped entry chain `FieldCE.c'`
(`comp₁_c' = 3` — the node bound TIES on `Fresh`).  ⭐ **`SubtypeT.size` is a
rule-application COUNT with NO stamp dependence** — so the sizes below are IDENTICAL on the
stamped (`Fresh`) chain `c'` and the unstamped `c`; only `card` changed.  The two facts:

* `c'.mass = 14` — `(covariant (h₁' 0 1)).size + (covariant (h₂' 2)).size = (1+8)+(1+4)`.
* `(covariant CompFeasibility.hout).size = 17` — the canonical `adtStruct` output
  `composeField` is forced to build (`adt ≤ cons` ⇒ `Subtype-Adt-Struct`, the ONLY rule),
  `1 + (1 + h₁.size + houtField.size) = 1 + (1 + 8 + 7)`.

⇒ **`17 ≤ 14` is FALSE**: `(gcRec c').out_cov` (any output; `adtStruct` forces size ≥ 16)
exceeds `c'.mass`.  The size conjunct of `ComposeRecBounded`/`SpliceBounded` is **REFUTED on
the `Fresh` domain** — stamp-independently, NOT a dedup artifact.  ⚠ The composed output
DUPLICATES the field derivation (`CompFeasibility.nodes_hout` lists `q`'s nodes twice), and
`size` counts both — the structural, freshness-invariant cause. -/
theorem cPrime_mass_eq : FieldCE.c'.mass = 14 := by
  simp only [FieldCE.c', GenChain.mass, Gen.mass, SubtypeVT.size,
    FieldCE.h₁', FieldCE.h₂', FieldCE.q', FieldCE.h₂field, SubtypeT.size,
    sumUpTo, FieldCE.fieldTypes_S_lit, FieldCE.fieldTypes_T_L]
  rfl

theorem hout_cov_size_eq : (SubtypeVT.covariant CompFeasibility.hout).size = 17 := by
  simp only [SubtypeVT.size, CompFeasibility.hout, CompFeasibility.houtField,
    FieldCE.h₁, FieldCE.q, FieldCE.h₂, FieldCE.h₂field, SubtypeT.size, sumUpTo,
    FieldCE.fieldTypes_S_lit, FieldCE.fieldTypes_T_L, CompFeasibility.fieldTypes_T_A]
  rfl

/-- ⭐ **The size bound `out.size ≤ c'.mass` is REFUTED** by the canonical forced output,
    on the `Fresh` witness (sizes are stamp-independent). -/
theorem size_bound_refuted_on_fresh :
    ¬ (SubtypeVT.covariant CompFeasibility.hout).size ≤ FieldCE.c'.mass := by
  rw [hout_cov_size_eq, cPrime_mass_eq]; decide

/-- ⛔ **RULE 59 — `c'` IS genuinely `Fresh`** (unlike the non-`Fresh` `c` the earlier
    refutation used).  Its three unfold nodes carry DISTINCT stamps `[0, 1, 2]`
    (`h₁' 0 1` stamps `q'`/`h₂'` as `0`/`1`; `h₂' 2` stamps as `2`), so `c'.stamps.Nodup`.
    ⇒ `c'` is IN the domain of the `Fresh`-guarded `ComposeRecBounded`/`SpliceBounded`, so
    `size_bound_refuted_on_fresh` is an IN-DOMAIN refutation of the SIZE conjunct — NOT the
    out-of-domain mistake the node refutation made. -/
theorem cPrime_fresh : FieldCE.c'.Fresh := by
  rw [GenChain.Fresh, GenChain.stamps, FieldCE.nodes_c']
  simp only [DerivSkel.stamps, List.map_cons, List.map_nil,
    FieldCE.uq', FieldCE.u₂', DerivSkel.stamp]
  decide

/-! ## ⭐⭐ §43 — THE DECLINE SET, as a `Fresh`-guarded Lean specification

For the arm designers (`laneep2`: is it inhabited? `laneb2`: what arm serves it, is it
sound?).  A covariant chain reaches the `composeForgetGate` arm iff its right end is a gate
(`EndsInGate`) and every EARLIER endpoint-guarded arm declined; the arm then DECLINES iff its
forget-back walk returns `none`.  The decline set is exactly those chains — the ones on which
`composeFuel`'s `sorry` fall-through is reached via the covariant forget-gate route.

⭐ **`Fresh`-guarded** (the guard whose omission made the earlier characterisation
worthless), plus `Reachable` and `Normalised` — the three the splice/`gcRec` actually
require.  This is the object to quantify over. -/
def DeclineSet {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Prop :=
  c.Reachable ∧ c.Fresh ∧
  GenChain.EndsInGate w.1 ∧                       -- the forget-gate VIEW fires (arm selected)
  composeForgetGate hD hwa c w rec = none         -- but the ARM declines (the RULE-47 gap)

/-- The decline is exactly the forget-back walk returning `none` — i.e. `composeForgetGate`'s
    `none` is NOT a shape mismatch (the view fired) but a totality failure of `forgetBack` on
    the walked chain.  Any serving arm must therefore produce `a ≤ b` on a chain that is a
    genuine subtyping composition (`Reachable`) yet whose forget-gate transport fails. -/
theorem declineSet_iff_walk_none {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGate hD hwa c w rec = none ↔
      GenChain.forgetGateBackOr? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 hwa = none := by
  unfold composeForgetGate
  cases hv : GenChain.forgetGateBackOr? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 hwa with
  | none => simp [hv]
  | some v => simp [hv]

/-! ## ⭐⭐⭐ §44 — THE FULL NINETEEN-WAY DECLINE SET, AND WHY IT COLLAPSES TO ONE `dite`

⛔ RETIRED — this heading read *"THE FULL EIGHTEEN-WAY DECLINE SET"*.  ⭐ **The dispatch is
nineteen-way**: `composeMutLoanRightInv` sits at position 18 of `composeFuel`'s cascade,
between `composeForgetGateInv` and `composeLoanCancel`.  The supervisor's quotation below is
preserved verbatim as the historical record — it said "eighteen" and was accurate when
written; it is **not** accurate now, and `AllArmsDecline` states nineteen conjuncts.

The supervisor's decline set is *"chains on which every one of `composeFuel`'s eighteen
dispatch arms answers `none`"* — the set on which the `sorry` at
`SubtypeTCompose.lean:2029` is reached.  `AllArmsDecline` states it verbatim, in dispatch
order, and `DeclineFull` adds the three domain guards (`Reachable`, `Fresh`, `Normalised`)
without which — RULE 59 — the object is worthless.

⭐ But the *content* of the set is far smaller than nineteen conditions, and §43–§45 of
`reports/report-laneer-forget-total-refute.md` traces the collapse at source:

* `globalCoverageA` (`Scratch/Assembly.lean:429`) needs only `Hgated` (H1) and `Hgate` (H3);
* **H3 reduces at all three polarities to `hT` alone** — `HgateAttack.
  gatedGuardResidual_cov_of_hT`, `ScanWalkTotal.gatedGuardResidual_contra_of_hT`, and
  `Hole16.gatedGuardResidual_inv` (**invariant is UNCONDITIONAL — already free**);
* **H1 has no budget content at all** (`GateResidual` concludes the `rec`-free `ViewFires`);
* `hT` is consumed only at `GenChain.single g.materialise` with
  `gc = ⟨(c.comp₁, c.decl, c.mass), rec⟩`;
* ⭐⭐ **`gc.splice?` occurs at EXACTLY TWO source positions in all of `ForgetBack.lean`
  (`:1386`, `:1399`), both inside `forgetMutBorrow`** — so that is the ONLY budget-consuming
  arm of `forgetDispatch`'s fourteen, and every other arm is budget-free.

⇒ **the whole decline set is `FrozenGC.splice?`'s single classical `dite`
(`ForgetBack.lean:1348`) failing, at an element whose LEFT endpoint is a `mutBorrow`.** -/

/-- **The nineteen guards, all `none`** — verbatim in `composeFuel`'s dispatch order
    (read at source off `composeFuel`'s `match` cascade, not off any comment).  This is the
    literal fall-through condition.

    ⛔ RETIRED — this docstring said *"**The eighteen guards, all `none`** … ⚠
    **MAINTENANCE**: `lanec2`'s pending 19-way landing adds `composeMutLoanRightInv`
    between arms 14 and 15.  When it lands, add the corresponding `= none` conjunct here"*.
    ⭐ The landing **has** happened, and the maintenance note's *position* was wrong:
    `composeMutLoanRightInv` dispatches at **position 18**, between `composeForgetGateInv`
    and `composeLoanCancel` — never between 14 and 15.  The conjunct is now present at that
    position, so this definition is again the literal fall-through condition rather than a
    strictly weaker one.  As the retired note correctly predicted, **nothing below changed**:
    every result is stated against the *gated* arms and the splice, and only this list grew.

    ⚠ The per-arm table in §44.1 below still numbers `composeLoanCancel` **18**, its
    historical number; the new arm is listed there as `18ʹ`.  That is deliberate — the
    numbering is cited from elsewhere and is **not** renumbered here.  Count dispatch
    positions against `composeFuel` itself, never against the table. -/
def AllArmsDecline {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Prop :=
  composeBox hwa hwb c hr hf w rec = none ∧
  composeTuple hwa hwb c hr hf w rec = none ∧
  composeAdt hwa hwb c hr hf w rec = none ∧
  composeField hD hwa hwb c hr hf w rec = none ∧
  composeMutLoan hwa hwb c hr hf w rec = none ∧
  composeShrLoan hwa hwb c hr hf w rec = none ∧
  composeMutBorrow hwa hwb c hr hf w rec = none ∧
  composeShrBorrow hD hwa c w = none ∧
  composeMutLoanSame hwa hwb c hr hf w rec = none ∧
  composeShrLoanRight hwa hwb c hr hf w rec = none ∧
  composeMutLoanDeadLeft hwa hwb c hr hf w rec = none ∧
  composeShrLoanDeadLeft hwa hwb c hr hf w rec = none ∧
  composeMutLoanRight hwa hwb c hr hf w rec = none ∧
  composeMutLoanRightContra hwa hwb c hr hf w rec = none ∧
  composeForgetGate hD hwa c w rec = none ∧
  composeForgetGateContra hD hwb c w rec = none ∧
  composeForgetGateInv hD hwa hwb c w rec = none ∧
  composeMutLoanRightInv hD hwa hwb c hr hf w rec = none ∧
  composeLoanCancel hwa hwb c hr hf w rec = none

/-- ⭐ **THE DECLINE SET, `Fresh`-guarded.**  The object `laneep2` must inhabit and `laneb2`
    must serve.  ⛔ RULE 59: `Reachable`, `Fresh` and `Normalised` are all binder-list guards
    of the machinery that consumes it (`FrozenGC.splice?`'s `dite` asks for `Reachable` and
    `Fresh` by name); a witness missing any of them is OUT OF DOMAIN and settles nothing. -/
def DeclineFull {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Prop :=
  AllArmsDecline hD hwa hwb c hr hf w rec

/-- ⭐ The same, existentially closed over the two *data* certificates
    (`Normalised c` and the recursion), which are `Type`s and so cannot be fields of a
    `Prop`-valued structure.  This is the form to quantify over when asking
    *"is the decline set inhabited?"*. -/
def DeclineInhabited {p : Variance} {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) : Prop :=
  ∃ (hr : c.Reachable) (hf : c.Fresh),
    ∃ (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)),
      DeclineFull hD hwa hwb c hr hf w rec

/-! ### §44.1 — per-arm decline reasons, READ FROM THE GUARDS AT SOURCE

⛔ No docstring was trusted; each row was read off the `match` in
`SubtypeTCompose.lean`.  Three arms are **forced by variance alone**, and those are proved
below by `rfl` rather than asserted.

| # | arm | guard, verbatim | decline reason |
|---|---|---|---|
| 1 | `composeBox` | `GenChain.asBox? w.1 w.2.2.2.1` | endpoints not both `box` |
| 2 | `composeTuple` | `GenChain.asTuple? w.1 …` | endpoints not both `tuple` |
| 3 | `composeAdt` | `composeHeader …` **and** `dite (a = .adt … ∧ b = .adt …)` | ⚠ TWO ways to decline: the header view, or the endpoint `dite` |
| 4 | `composeField` | `composeHeader …`, `GenChain.asAdtField? hD (Value.fieldCtor a b) w.1`, **and** `dite (split ∨ AllBaseUnfold ∨ (AllDeclNonRaising ∧ HasConsBlock))` | ⚠ THREE ways: header, field view, or the classical split `dite` |
| 5 | `composeMutLoan` | `GenChain.asMutLoan? w.1` | some element is not a structural `mutLoan` |
| 6 | `composeShrLoan` | `GenChain.asShrLoan? w.1` | mirror of 5 |
| 7 | `composeMutBorrow` | `GenChain.asMutBorrow? w.1` | endpoints not both `mutBorrow`, or an element is invariant |
| 8 | `composeShrBorrow` | `GenChain.asShrBorrow? w.1` | endpoints not both `shrBorrow` |
| 9 | `composeMutLoanSame` | `GenChain.asMutLoanSame? w.1` | last element is not a `-Same` introduction |
| 10 | `composeShrLoanRight` | `GenChain.asShrLoanRight? w.1` | mirror of 9 |
| 11 | `composeMutLoanDeadLeft` | `GenChain.asMutLoanDeadLeft? w.1` | first element is not a dead-loan elimination |
| 12 | `composeShrLoanDeadLeft` | `GenChain.asShrLoanDeadLeft? w.1` | mirror of 11 |
| 13 | `composeMutLoanRight` | `cases p`; **covariant** only: `mutLoanRightForgetOr? ⟨X,rec⟩ w.1` **then** `asMutLoanRight? w.1` | ⛔ `none` by construction off covariant; on covariant, ⭐ the WALK can decline even when the view fires |
| 14 | `composeMutLoanRightContra` | `cases p`; **contravariant** only | ⛔ `none` by construction off contravariant; ⭐ walk decline as in 13 |
| 15 | `composeForgetGate` | `cases p`; **covariant** only: `forgetGateBackOr? hD ⟨X,rec⟩ w.1 hwa` | ⛔ `none` by construction off covariant; ⭐ **THE decline** — walk decline |
| 16 | `composeForgetGateContra` | `cases p`; **contravariant** only: `forgetGateFrontWalk? hD ⟨X,rec⟩ w.1 hwb` | ⛔/⭐ as 15, front walk |
| 17 | `composeForgetGateInv` | `cases p`; **invariant** only: `forgetGateBack?` on `w.1.covHalf` **AND** `w.1.reverse.covHalf` | ⛔ `none` by construction off invariant; ⚠ needs BOTH halves |
| 18ʹ | `composeMutLoanRightInv` | `cases p`; **invariant** only: `forgetGateBack? … w.1.reverse.covHalf hwb`, **then** `mutLoanRightForgetOr? ⟨X,rec⟩ (InvSplit.GenChain.covHalfS w.1)`, **then** `asMutLoanRight? (InvSplit.GenChain.covHalfS w.1)` | ⛔ `none` by construction off invariant (`DeclineSpec.composeMutLoanRightInv_none_cov` / `_none_contra`, both `rfl`); ⚠ **THREE ways to decline** on invariant — two walks and a view |
| 18 | `composeLoanCancel` | `GenChain.asLoanCancelBlk? w.1` | no adjacent pair admits a local rewrite |

⛔ **The row labelled `18ʹ` is `composeFuel`'s TRUE eighteenth arm, and `composeLoanCancel`
is its nineteenth.**  The numbers in the left column are *not* renumbered: they are cited
from elsewhere and the shared-file convention here is preserve-don't-tidy.  ⚠ Never read a
dispatch position off this column — read it off `composeFuel`'s `match` cascade.

⭐ **The load-bearing reading (RULE 39-style: the guard is not the whole story).**  Rows 3
and 4 decline through a *classical `dite`* as well as through their views, and rows 13–16
decline through a **walk** that runs `forgetBack` — so `.isSome = false` there does **not**
mean "the shape is wrong".  Rows 1–12 and 18 are pure shape mismatches; **rows 13–16 are the
only ones that can decline on a chain of the RIGHT shape**, and that is the decline set.

⛔ RETIRED — *"rows 13–16 are the **only** ones that can decline on a chain of the RIGHT
shape"*.  Read off the arms at source, the walk-declining rows are **13–17 and 18ʹ**: row 17
(`composeForgetGateInv`) runs `forgetGateBack?` on *both* covariant halves, and row 18ʹ
(`composeMutLoanRightInv`) runs `forgetGateBack?` on the reversed half **and**
`mutLoanRightForgetOr?` on `covHalfS` before its view.  Both are invariant-only, so on
covariant and contravariant chains they are `none` by construction and the sentence's
arithmetic is unaffected **at those two polarities** — which is where every result below is
stated.  ⚠ At `invariant` the decline set is correspondingly larger than the sentence
suggests; nothing below relies on it being smaller. -/

/-- ⛔ **Arm 14 is `none` on every covariant chain, by construction.** -/
theorem composeMutLoanRightContra_none_cov {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRightContra hwa hwb c hr hf w rec = none := rfl

/-- ⛔ **Arm 16 is `none` on every covariant chain, by construction.** -/
theorem composeForgetGateContra_none_cov {a b : Value} (hD : D.WellFormed)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGateContra hD hwb c w rec = none := rfl

/-- ⛔ **Arm 17 is `none` on every covariant chain, by construction.** -/
theorem composeForgetGateInv_none_cov {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGateInv hD hwa hwb c w rec = none := rfl

/-- ⛔ **Arm 13 is `none` on every contravariant chain, by construction.** -/
theorem composeMutLoanRight_none_contra {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ .contravariant a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRight hwa hwb c hr hf w rec = none := rfl

/-- ⛔ **Arm 15 is `none` on every contravariant chain, by construction.** -/
theorem composeForgetGate_none_contra {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (c : GenChain D Δ Γ .contravariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGate hD hwa c w rec = none := rfl

/-- ⛔ **Arm 13 is `none` on every invariant chain, by construction.** -/
theorem composeMutLoanRight_none_inv {a b : Value} (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ .invariant a b) (hr : c.Reachable)
    (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeMutLoanRight hwa hwb c hr hf w rec = none := rfl

/-- ⛔ **Arm 15 is `none` on every invariant chain, by construction.** -/
theorem composeForgetGate_none_inv {a b : Value} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (c : GenChain D Δ Γ .invariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    composeForgetGate hD hwa c w rec = none := rfl

/-! ## ⭐⭐⭐ §45 — THE EMPTINESS LEVER: the decline set is EMPTY wherever the
    gate-entry chain carries a BLOCK

`MLt` (`SubtypeTMeasure.lean:1063`) is **lexicographic**:
`m.1 < m'.1 ∨ (m.1 = m'.1 ∧ (m.2.1 < m'.2.1 ∨ (m.2.1 = m'.2.1 ∧ m.2.2 < m'.2.2)))`.
A decline must fail **all three** disjuncts.  `FrozenGC.splice_free_of_decl_lt`
(`ForgetBack.lean:1418`, already shipped) fires the middle one from a `comp₁` bound and a
strict `decl` drop — **with no `mass` comparison at all**.

⭐⭐ **And the `decl` drop is FREE on the domain `hT` is used at.**  `Gen.declSize (.base _)
= 0` (`SubtypeTMeasure.lean:779`) and `GenKinds.allBase = ⟨False, False, False, False⟩`
(`SubtypeTGen.lean:367`) forbids every block constructor, so `allBase_decl_eq_zero` below
gives `k.decl = 0` for every spliced chain the walk builds.

⇒ **`splice_fires_of_allBase_of_decl_pos`: on a gate-entry chain with `c.decl > 0`, the
splice always fires and there is NO decline.**  The decline set is therefore confined to
gate-entry chains with `c.decl = 0` — chains carrying no `subst`/`declSub` block whatsoever.

⛔⛔ **AND — RULE 59 APPLIED TO MY OWN §41.**  `size_bound_refuted_on_fresh` refutes a bound
on the **OUTPUT** `gc.gcRec k` (`out.size ≤ k.mass`, `ComposeRecBounded`/`SpliceBounded`),
which is what keeps the *walk* ordered.  The splice's **FIRING** condition is a bound on the
**INPUT** `k` (`MLt (k.comp₁, k.decl, k.mass) gc.X`).  **Different objects.**  §41 therefore
says nothing about whether the splice fires, and the levers below are unaffected by it. -/

/-- **`allBase` forces `declSize = 0` at an element.**  `GenKinds.allBase` forbids all
    four block constructors, and `Gen.declSize` is `0` on a `base`. -/
theorem elem_declSize_eq_zero_of_allBase {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.Uses GenKinds.allBase) : g.declSize = 0 := by
  cases g with
  | base _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h.elim
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h.elim
  | flip _ => exact h.1.elim
  | both _ _ => exact h.1.elim

/-- **…and hence `decl = 0` on the whole chain.**
    ⚠ RULE 52 / "grep before proving": `laneep2` has the same fact as
    `ForgetTotalProve.chain_decl_eq_zero_of_allBase`.  It is restated here rather than
    imported so that this module stays independent of that lane's in-flight file; the two
    are interchangeable and either may be deleted at final assembly. -/
theorem allBase_decl_eq_zero {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b),
      c.AllUses GenKinds.allBase → c.decl = 0
  | _, _, .single g, h => elem_declSize_eq_zero_of_allBase g h
  | _, _, .cons g t, h => by
      show g.declSize + t.decl = 0
      rw [elem_declSize_eq_zero_of_allBase g h.1, allBase_decl_eq_zero t h.2]

/-- **A single materialised base has `decl = 0`.**  (The atom the walk hands `hT`.) -/
theorem single_base_decl_eq_zero {p : Variance} {a b : Value}
    (d : SubtypeVT D Δ Γ p a b) : (GenChain.single (Gen.base d)).decl = 0 := rfl

/-- ⭐⭐ **THE EMPTINESS LEVER.**  Whenever the gate-entry chain carries a block
    (`0 < gc.X.2.1`) and the spliced chain is `allBase` with a `comp₁` that does not rise,
    `FrozenGC.splice?` **fires** — with **no `mass` comparison whatsoever**, so the size
    refutation of §41 cannot touch it.

    ⇒ the decline set is EMPTY on every gate-entry chain with `c.decl > 0`. -/
theorem splice_fires_of_allBase_of_decl_pos {Γ' : LftCtx} {x y : Value}
    (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (hR : k.Reachable) (hF : k.Fresh)
    (hx : x.WellFormed D Δ) (hy : y.WellFormed D Δ)
    (hb : k.AllUses GenKinds.allBase)
    (hc : k.comp₁ ≤ gc.X.1) (hd : 0 < gc.X.2.1) :
    (gc.splice? k).isSome = true :=
  FrozenGC.splice?_isSome gc k
    ⟨hR, hF, hx, hy,
      gc.splice_free_of_decl_lt k hc (by rw [allBase_decl_eq_zero k hb]; exact hd)⟩

/-- The same, phrased as the **decline** it excludes: a decline forces the gate-entry
    chain's `decl` to be `0`. -/
theorem decl_eq_zero_of_splice_none {Γ' : LftCtx} {x y : Value}
    (gc : FrozenGC D Δ) (k : GenChain D Δ Γ' .covariant x y)
    (hR : k.Reachable) (hF : k.Fresh)
    (hx : x.WellFormed D Δ) (hy : y.WellFormed D Δ)
    (hb : k.AllUses GenKinds.allBase) (hc : k.comp₁ ≤ gc.X.1)
    (hnone : gc.splice? k = none) : gc.X.2.1 = 0 := by
  by_contra hpos
  have := splice_fires_of_allBase_of_decl_pos gc k hR hF hx hy hb hc
    (Nat.pos_of_ne_zero hpos)
  rw [hnone] at this
  exact absurd this (by simp)

/-! ## ⭐⭐ §46 — THE VIEW OBLIGATION A SERVING ARM WOULD HAVE TO DISCHARGE

`composeForgetGate`'s success value is `some (v.1 v.2 (Compat.refl rfl))`, where
`v.1 : {x} → ForgettableT D Δ Γ false x → Compat D x a → SubtypeVT D Δ Γ .covariant x b`
is the gate rule's builder and `v.2 : ForgettableT D Δ Γ false a` is the transported
premise.  The builder is **already available** on the decline set — `EndsInGate w.1` hands
it over (`Gen.asForgetGate?` at the last element).  What is missing is only `v.2`.

⇒ ⭐ **`ServingArmObligation` below is the ENTIRE content of a serving arm**: produce the
chain's left-endpoint forgettability.  Nothing else is owed — no new rule, no new view, no
soundness question about the conclusion (the conclusion is the *shipped* gate rule, applied
at `a` instead of at the gate element's own left end, with `Compat.refl`).

⛔⛔ **THE MESSAGE FOR `laneb2`: THIS IS NOT A SOUNDNESS QUESTION, IT IS A TERMINATION
QUESTION.**  Trace the only decline (§44): the walk fails at `forgetMutBorrow`, whose two
readings both call `gc.splice? k`, whose `dite` fails only on
`MLt (k.comp₁, k.decl, k.mass) gc.X`.  The composite `SubtypeT D Δ Γ' x y` that the splice
is asking for **exists** — `composeChain` builds it — the frozen budget merely forbids
*requesting* it.  So:

* a new arm keyed on interior `mutBorrow` structure **cannot** help: the only rule that
  yields `ForgettableT` for a `mutBorrow` left end is `Forgettable-MutableBorrow(-Endable)`,
  whose premise **is** the splice.  There is no second route to `v.2`;
* the repair space is (R1) a **budget change** — hand the walk a `gc` whose `X` dominates
  the accumulated `hf` (e.g. `X := (c.comp₁, c.decl, c.mass + hf.size)`), which is a measure
  edit, not a dispatch edit; (R2) the output bound `ComposeRecBounded` — ⛔ REFUTED (§41);
  (R3) an **exclusion**, which must come from `Normalised`/`Fresh`, ⚠ **never** from
  `Reachable` (`Reachable.entry`, `SubtypeTReachable.lean:74`, admits arbitrary
  derivations). -/
def ServingArmObligation {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) : Prop :=
  c.Reachable → c.Fresh → GenChain.EndsInGate w.1 →
  composeForgetGate hD hwa c w rec = none →
  Nonempty (ForgettableT D Δ Γ false a)

/-- ✅ **…and discharging it closes the covariant forget-gate arm.**  Given the obligation's
    payload, the gate's own builder — which `EndsInGate` supplies through
    `GenChain.forgetGateBackWalk?` — reconstructs the composite at the chain's left end.
    This is stated as the reduction it is: the serving arm owes `ForgettableT … a` and
    NOTHING else. -/
theorem servingArm_reduces {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (GenChain.forgetGateBackOr? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 hwa).isSome
      = true) :
    (composeForgetGate hD hwa c w rec).isSome = true := by
  obtain ⟨v, hvv⟩ := Option.isSome_iff_exists.mp hv
  simp only [composeForgetGate, hvv]
  rfl

/-! ## §46 (`laneep3`, TASK 22) — ⭐⭐ H1's `Bot` ROW, MACHINE-CHECKED

`lanec3` asked, correctly, that the load-bearing row of my H1 endpoint-intersection table be
machine-checked rather than read off the seven views: it is a **negative** about `Gen.IsCmp`, and
negatives are exactly what has decayed repeatedly in this development (RULE 59).

The claim: **a comparison element's RIGHT endpoint is never `⊥`.**  `Gen.IsCmp`
(`Scratch/GlobalCoverage.lean:980-984`) is precisely the seven *congruence* views, and each of
them carries a `PLift (b = <its own value shape>)` — `asAdtHeader?` carries the weaker
`Value.HasAdtArgs b T αs' τs'` (`Step/Adt.lean:27-29`), which is `b = .adt … ∨ ∃ n υs, b = .cons …`
and so still excludes `⊥`.

⚠ **Why the `refl` exclusion is NOT enough on its own**, and why `laneer2` §46's phrasing ("no
non-`refl` comparison has right end `.bot`") needed sharpening: `Subtype-MutableLoan-Dead-Left`
and `-SharedLoan-Dead-Left` have an **unconstrained** right end (`v₁ = τ'`, `SubtypeT.lean:108+`)
and *can* conclude at `⊥`.  They are excluded not by `NoRefl` but because they are
**eliminations**, which `Gen.IsCmp` does not contain (and `HoleExcl.isElim_excl` separates).
So the row rests on `hc`, not on `hnr`. -/

/-- ⭐⭐ **A comparison element never ends at `⊥`.**  This is the `Subtype-Bot` row of H1's
    endpoint-intersection table: a `Subtype-Bot` gate at `t`'s head forces the shared endpoint
    `m = .bot τ_b`, and this theorem says no `Gen.IsCmp` head `g` can meet it — so that branch of
    `GateResidual`'s decline set is **VACUOUS**. -/
theorem isCmp_right_ne_bot {Γ : LftCtx} {p : Variance} {a b τ_b : Value}
    (g : Gen D Δ Γ p a b) (hnr : g.isRefl? = none) (hc : Gen.IsCmp g hnr) :
    b ≠ .bot τ_b := by
  intro hb
  rcases hc with h | h | h | h | h | h | h
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (w.2.2.2.1.down.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (w.2.2.2.1.down.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    rcases w.hb with hbb | ⟨n, υs, hbb⟩
    · exact absurd (hbb.symm.trans hb) (by simp)
    · exact absurd (hbb.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (w.2.2.2.2.2.1.down.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (w.2.2.2.2.2.1.down.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (w.2.2.2.2.2.2.2.1.down.symm.trans hb) (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h
    exact absurd (w.2.2.2.2.2.1.down.symm.trans hb) (by simp)

end ForgetTotalBudget
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ForgetTotalBudget.forgetStepOr?_isSome_allBase'
#print axioms BorrowCheck.BC.ForgetTotalBudget.forgetStepOr?_isSome_allBase₃
#print axioms BorrowCheck.BC.ForgetTotalBudget.forgetStepOr?_isSome_allBase_size
#print axioms BorrowCheck.BC.ForgetTotalBudget.gate_size_eq_hf_endable
#print axioms BorrowCheck.BC.ForgetTotalBudget.endable_output_size
#print axioms BorrowCheck.BC.ForgetTotalBudget.single_materialise_mass_pos
#print axioms BorrowCheck.BC.ForgetTotalBudget.Gen.mass_pos_of_allBase
#print axioms BorrowCheck.BC.ForgetTotalBudget.cPrime_mass_eq
#print axioms BorrowCheck.BC.ForgetTotalBudget.hout_cov_size_eq
#print axioms BorrowCheck.BC.ForgetTotalBudget.size_bound_refuted_on_fresh
#print axioms BorrowCheck.BC.ForgetTotalBudget.cPrime_fresh
#print axioms BorrowCheck.BC.ForgetTotalBudget.forgetGateBackWalk?_isSome'
#print axioms BorrowCheck.BC.ForgetTotalBudget.composeForgetGate_isSome_of_walk'
#print axioms BorrowCheck.BC.ForgetTotalBudget.elemsBelow_of_denoteBounded
#print axioms BorrowCheck.BC.ForgetTotalBudget.elemsBelow_of_allBase
#print axioms BorrowCheck.BC.ForgetTotalBudget.denote_eq_of_allBase
#print axioms BorrowCheck.BC.ForgetTotalBudget.materialise_base_nodes
#print axioms BorrowCheck.BC.ForgetTotalBudget.composeMutLoanRightContra_none_cov
#print axioms BorrowCheck.BC.ForgetTotalBudget.composeForgetGateContra_none_cov
#print axioms BorrowCheck.BC.ForgetTotalBudget.composeForgetGateInv_none_cov
#print axioms BorrowCheck.BC.ForgetTotalBudget.composeMutLoanRight_none_contra
#print axioms BorrowCheck.BC.ForgetTotalBudget.composeForgetGate_none_contra
#print axioms BorrowCheck.BC.ForgetTotalBudget.composeMutLoanRight_none_inv
#print axioms BorrowCheck.BC.ForgetTotalBudget.composeForgetGate_none_inv
#print axioms BorrowCheck.BC.ForgetTotalBudget.elem_declSize_eq_zero_of_allBase
#print axioms BorrowCheck.BC.ForgetTotalBudget.allBase_decl_eq_zero
#print axioms BorrowCheck.BC.ForgetTotalBudget.single_base_decl_eq_zero
#print axioms BorrowCheck.BC.ForgetTotalBudget.splice_fires_of_allBase_of_decl_pos
#print axioms BorrowCheck.BC.ForgetTotalBudget.decl_eq_zero_of_splice_none
#print axioms BorrowCheck.BC.ForgetTotalBudget.servingArm_reduces
#print axioms BorrowCheck.BC.ForgetTotalBudget.isCmp_right_ne_bot
end Audit
