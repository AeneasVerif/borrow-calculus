# Symbolic build twenty-second frontier

**Status at 2026-10-01 08:13 UTC**

Ownership handshake received for the three dispatched production modules. Sole
proof writer; no global build, staging, commits, nested agents, or review.

### 1 — Initial contracts and semantic ledger

**Context:** `WeakBorrowViews.lean`, `BodySwitchComposition.lean`,
`SharedAccessPreparation.lean`; checkpoint-twenty-two full build log.

**Finding:** The weak borrow observer is an executable list of physically readable
mutable-borrow loan IDs and promise shapes. Its two existing read/membership
directions characterize the observer exactly. Symbolic literals contain no such
read; a conditional exposes only its actual child through `Read.ifThenElse`.
The BC stored alternative is not a physical child.

The auxiliary `Call.switch_subst` still assumes operand evaluation, an intermediate
environment, and base-type equality coverage. The reviewed ordinary switch rule
instead has immutable place access, no operand-side environment update, and
`Literal.Val.HasType` coverage (including singleton types). Its auxiliary interface
must migrate accordingly while retaining the same branch outcome construction
and `SourceOutcome` guarantee. This is not a byte-identical theorem header.
`BodyEvaluation.lean` has an independently obsolete switch case/call outside
ownership; no edit there is authorized.

The shared-access theorem's complete original conclusion includes actual supported
preparation, actual environment read, shared view, both subtype bounds, lifetime
and frozen support, and `SourceConstructorRefines`. Arbitrary conditional initial
annotations cannot be discarded with the admitted `sharedAdtHead_back` oracle.
Fixed runtime conditional sources cannot execute source-place projections to an
ADT; this is a separate, provable exclusion from `PlaceEval`.

**Baseline:** 48 primary errors across the three modules, plus six unused
`BC.Literal.Val.toType` simp arguments in SharedAccessPreparation.

**File saved to disk:** yes.

### Checkpoint 4 — Bounded build and timings passed; audit recovery underway

**Status at 2026-10-01 08:27 UTC**

Final three-target build exit 0: 45.763s wall / 47.287s user / 3.926s system.
No global build. Independent whole-file checks all exit 0 with empty logs:

| File | Wall | User | System |
|---|---:|---:|---:|
| WeakBorrowViews | 5.037 | 2.825 | 1.377 |
| BodySwitchComposition | 3.229 | 0.785 | 1.241 |
| SharedAccessPreparation | 43.023 | 42.311 | 1.545 |

Every production file is below 60s. Timings/logs persisted under
`symbolic-twenty-second-*` in session files.

Initial exact module audit found SharedAccessPreparation 47 owned constants:
31 standard-only, 16 inherited-tainted. Crucially, both
`conditionalInitialHead_back` and `conditional_initial_not_adt_place` (including
generated recursion declarations) are standard-only. The stronger-premise
conditional exclusion is genuinely proved, not inherited from an admitted oracle.

The audit correctly refused completion because
`Call.SupportedMatchPreparation.source_initial_pullback` from
`Preparation.PendingCurrentPreparation` had an unloaded body. Adding exact
`import all` for the module and rerunning the audit; no production dependency
change. First audit elapsed 15.337s and exited 1 (not passed).

**Owned production delta:** WeakBorrowViews +37/−6; BodySwitchComposition +13/−10;
SharedAccessPreparation +236/−6. **Files saved:** yes.

### 2 — Specialized conditional-origin strategy (in progress)

**Context:** remaining conditional *initial* annotations.

**Finding:** a fresh proof observer can avoid all known false head oracles:
`conditionalInitialHead Γ` is true at a conditional root, traverses shared loans,
requires dead lifetime to traverse mutable loans, and requires dead future
lifetime to traverse reserved loans. Every other root is false. Unlike the old
ADT-head classifier, it deliberately accepts conditionals rather than treating
them as impossible. It is a local auxiliary observer, not a WF/simulation/
reorganization invariant.

`conditionalInitialHead_back` is a direct induction over actual BC shared
subtyping. Conditional congruence/elimination are immediately true at the source.
Loan-right uses `LftCtx.kill_eq_of_dead`; no admitted head theorem is used.

**Planned specialization:** given original invariant, runtime `EnvRead`,
`PreparationFuel`, a conditional shared view, and `PlaceEval` ending in an ADT:
ordinary/virtual/reserved loan observations contradict the original live lifetime;
transparent wrappers recurse on their actual child; cyclic mutable loans recurse
on the actual linked retained payload using smaller preparation fuel; direct
runtime conditionals contradict the clean `PlaceEval.not_conditional_adt`.
If verified, this excludes the six problematic initials using stronger actual
premises, rather than fabricating preparation.

**File saved to disk:** yes; observer/induction added, verification pending.

### Checkpoint 3 — All three actual production files compile

**Status:** SharedAccessPreparation actual-file MCP `(1,2080)` returned
`success: true`, empty diagnostics, after the prescribed wait/retry.
No new admission or protected statement change.

**Specialized theorem:** private `conditional_initial_not_adt_place`.
It requires the actual `PreparationFuel`, `Env.WellFormedAndLive`, `EnvRead`,
conditional `SharedSubtypeVT`, and ADT-producing immutable `PlaceEval`.
It proves `False` directly from these combined premises, not from any old
admitted head/constructor-access theorem.

**Exact essential code:**

```lean
| mutLoan he hle hm hs | virtualMutLoan he hle hm hs | cyclicResLoan he hle hm hs =>
    subst v
    have hh := conditionalInitialHead_back hs trivial
    exact (hh.1.leDead hle).not_live (hwf.allLive_of_envRead hr).1
| resLoan he hge hle hc hs hm hb =>
    subst v
    have hh := conditionalInitialHead_back hb trivial
    exact (hh.1.leDead hle).not_live (hwf.allLive_of_envRead hr).2.2.1
```

For a cyclic mutable loan, `hp.cml_step` supplies its actual linked retained
payload. `hwf.toWellFormed.cml_payload_observation` uses the actual `cmlToCmb`
typing/linkage and indexed future chain; it is not snapshot/refinement reflexivity.
`hFuel` provides `nextFuel : Fin fuel`. The recursive call is:

```lean
exact conditional_initial_not_adt_place
  (hnextFuel hborrow) hwf hread hvchild hpchild
```

Transparent wrappers use `sharedPreparationChild_read`,
`sharedPreparationChild_adt`, and `hFuel.sharedChild`, with smaller `sizeOf v`.
Termination is lexicographic `(fuel, sizeOf v)` and clears generated invImage
assumptions before simplification. All source-place cases remain unchanged.

The original large theorem derives the local exclusion once from its original
premises, then all six BC conditional cases use
`exact (hnoConditional s left right rfl).elim`.
The original complete preparation/refinement/support conclusion is unchanged.

**MCP recovery:** an earlier observer-only diagnostics range remained unknown
after 30 seconds and retry. The permitted definitive per-file fallback found only
the six then-unimplemented cases: 42.01s wall / 40.24s user / 1.65s system.
That was a failure check, not a successful timing claim.

**Next:** final bounded three-target build, exhaustive owned-module/body/type
axiom audit (especially the new specialized exclusion), and preservation checks.
**File saved to disk:** yes.

### Checkpoint 1 — Weak borrow views and switch composition compile

**Theorems:** `Subtype.mutBorrowViews_eq`, both physical read characterization
directions, and `Call.switch_subst`.

**Status:** actual-file MCP `success: true`, no diagnostics in either module.

**Exact tactics:** symbolic/literal subtype cases substitute equality premises,
then `simp only [Value.mutBorrowViews]`. Conditional subtyping uses
`simpa only [Value.mutBorrowViews] using ih`. Conditional membership-to-read:

```lean
| ifThenElse s b u other =>
    simp only [mutBorrowViews] at h
    obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
    exact ⟨.ifThenElse :: P, α₀, α, τ, w, .ifThenElse rfl rfl hr, ht⟩
```

**Dead ends:** `rfl`/`exact ih` do not unfold the well-founded observer;
its generated equation lemmas must be used. BC places have no `Place.subst`:
place syntax is unchanged by type/lifetime substitution. The helper now accepts
`EnvAccess ... (substEnv σ Ω) p .immut τ_lit π`; every branch runs from that same
environment. Its original outcome union and witness construction are unchanged.

**Next step:** shared-access proof top-down; exhaustive audit/timing after
convergence. **File saved to disk:** yes.

### Checkpoint 2 — Shared-access new runtime cases discharged; six initial cases remain

**Context:** `shared_access_preparation_fuel_supported`.

**Status:** partial; actual-file diagnostics now contain only six missing BC
`ifThenElse` initial-annotation cases, at current lines 490, 590, 765, 1020,
1326, 1677. All 30 new shared-view rule cases and six BC symbolic initial cases
are handled, and the six unused simp arguments are removed.

**Exact tactics:** when the target view has a fixed old constructor:

```lean
| ifThenElseElim he hchild hother =>
    subst v
    exact hp.not_conditional_adt.elim
| symbolicElim he ht hs | symbolicSubtype he ht hs
| ifThenElseTrue he ht hs ho | ifThenElseFalse he ht ho hs =>
    cases ht
```

`PlaceEval.not_conditional_adt` is proved directly by all named `PlaceEval`
cases: the base result equality and every non-base source equality discriminate
distinct constructors. No physical conditional projection is invented.
Symbolic initial annotations are excluded by
`have he := hsub.toShape; simp only [BC.Value.shape, reduceCtorEq] at he`.
This uses layout mismatch, not a generic constructor-head oracle.

**Discovery:** remaining cases are *BC initial annotations*, not runtime source
conditionals. `SharedSubtypeVT.ifThenElseElim` alone does not characterize them:
the view can be mediated by cyclic-loan observations and transparent wrappers.
BC conditional elimination permits a conditional annotation to have a scalar,
box, tuple, borrow, or ADT common supertype. The existing generic
`sharedAdtHead_back`, `preserves_accessFields`, `constructor_head`, and
`sourceDepth` chain cannot soundly exclude these cases: their admitted conditional
roots are known false without this theorem's stronger runtime premises.

**Tool detail:** ranged diagnostics require *both* explicit `start_line` and
`end_line` here; omitting either produced a Python `%d`/`NoneType` formatting
exception rather than a Lean verdict. Exact full-file request `(1,1880)` returned
the six real errors above, no warnings.

**Next step:** investigate conditional initial annotations using all original
runtime premises, or report the exact remaining proof boundary without admissions.
**File saved to disk:** yes.

### Checkpoint 5 — Final complete audit, preservation, and handoff

**Status at 2026-10-01 08:32 UTC**

**Status:** all three owned production targets repaired and verified. No open
goals or new admissions. No global build, staging, commit, push, reviewer, nested
agent, rule edit, invariant edit, or counterexample fixture was performed.
This report's numbered checkpoints record the successive milestones; this is
the final state.

#### Exhaustive axiom inventory

The final `Lean.collectAxioms` audit enumerates the exact owning modules via
`env.getModuleIdxFor?`, including private and generated declarations, in a
non-exporting environment with `import all`. Every tainted root's loaded BODY
and TYPE dependencies were traversed. Earlier rounds deliberately failed on
unloaded bodies; round 4 passed with no missing entries, unloaded tainted bodies,
or unidentified origins: 22.536s wall / 19.907s user / 1.446s system.

| Module | All constants | Standard-only | Inherited-tainted | New direct admissions |
|---|---:|---:|---:|---:|
| WeakBorrowViews | 111 | 111 | 0 | 0 |
| BodySwitchComposition | 2 | 2 | 0 | 0 |
| SharedAccessPreparation | 47 | 31 | 16 | 0 |
| **Total** | **160** | **144** | **16** | **0** |

Standard axioms are subsets of `propext`, `Classical.choice`, `Quot.sound`.
Actual-file clean headlines include:

- both physical borrow-view characterization directions;
- `Subtype.mutBorrowViews_eq`, all original borrow-origin/target compatibility
  and weak loan/borrow correspondence consumers;
- `Call.switch_subst`;
- private `PlaceEval.not_conditional_adt`, `conditionalInitialHead_back`, and
  `conditional_initial_not_adt_place`, including every generated recursion helper.

MCP `lean_verify` independently confirms the two public clean headlines.
It reports inherited `sorryAx` for `shared_access_preparation_supported`, as
expected. MCP cannot parse the numeric components of generated private names;
the complete exact-module `collectAxioms` audit verifies those actual private
bodies instead.

The 16 inherited-tainted owned declarations comprise:

1. `BC.SharedSubtype.box_inv`, `mutBorrow_live_inv`, `shrBorrow_live_inv`,
   `tuple_fields`, `mutLoan_box_inv`, `mutLoan_mutBorrow_live_inv`,
   `mutLoan_shrBorrow_live_inv`, `mutLoan_tuple_inv`, `mutLoan_cons_inv` (nine);
2. `EnvRead.prepare_initial_access`;
3. private `Call.SupportedMatchPreparation.initial_pullback`;
4. private `shared_access_preparation_fuel_supported`, its generated `_unary`,
   private `shared_access_preparation_fuel`, and both public
   `shared_access_preparation[_supported]` (five).

All direct `sorryAx` origins below are **external inherited BODY origins**;
every corresponding TYPE-origin flag is false. Paths are relative to
`lean/BorrowCheck/LLBCA/Proofs/`; generated `_unary`/`_mutual` suffixes are
preserved in the exact JSON/log artifacts.

| Direct origin declaration | Source |
|---|---|
| `BC.SharedSubtype.preserves_accessFields` | `Sim/Paths/AccessPullback.lean:79` |
| private `BC.SharedSubtype.accessReady_back` | `Sim/Refinement/Constructors/ConstructorObservation.lean:727` |
| private `BC.CurrentObservation.project` | `Typing/BorrowCurrent.lean:260` |
| private `BC.InitialBorrowView.project` | `Typing/ReservedInitialProjection.lean:128` |
| `sharedAdtHead_back` | `Sim/Refinement/Constructors/ConstructorInitial.lean:619` |
| private `shared_constructorFields` | `Sim/Refinement/Constructors/ConstructorInitial.lean:175` |
| `BC.SharedSubtype.live_reserved_source` | `Typing/ReservedCurrent.lean:128` |
| `BC.SharedSubtype.resBorrow_nonloan_source` | `Typing/ReservedInitialProjection.lean:262` |
| private `BC.LiveInitialLoan.extract` | `Typing/InitialLoanPath.lean:360` |
| private `placeEval_shared_subtype_aux` | `Sim/Rvalue/SharedAccess.lean:348` |
| `CyclicRepr.refl` | `Sim/Refinement/Cyclic/CyclicViews.lean:38` |
| private `SubtypeSteps.sharedSubtype_true` | `RetargetSharedUnique.lean:341` |
| `Write.refine_cyclicBase_repr` | `Sim/Refinement/Cyclic/CyclicBaseConstruction.lean:50` |
| `BC.SourceConstructorRefines.refine_subtype` | `Sim/Refinement/Constructors/OrdinaryConstructorRefinement.lean:596` |
| `BC.SubtypeTF.borrowCurrent` | `Typing/BorrowCurrent.lean:56` |
| `Value.cyclicSnapshot_repr_of_wellFormed` | `Sim/Refinement/Cyclic/Snapshot/CyclicSnapshot.lean:286` |
| `SharedSubtypeVT.constructor_pullback` | `Sim/Refinement/Constructors/ConstructorPullback.lean:1026` |
| private `SharedSubtypeVT.constructor_source` | `Sim/Refinement/Constructors/ConstructorPullback.lean:691` |

The exact 16-root-to-origin map is in
`symbolic-twenty-second-consumer-origins.json`; full owning-module enumeration
and traversals are in `symbolic-twenty-second-axioms.log`; source locations are
in `symbolic-twenty-second-origins.json`. The final audit source is
`symbolic-twenty-second-audit.lean`, all under the parent session `files/`.
No inherited taint is relabeled as a clean proof or as proof that its stronger
caller is false. In particular, the newly proved conditional exclusion reaches
none of these 18 origins.

#### Original consumers and downstream boundary

- WeakBorrowViews original local producers feed `EnvSubtype` compatibility and
  `weak_mlToMb`/`weak_mbToMl`; external source consumers include
  `LLBC/Proofs/Sim/WeakRootSubtyping.lean` (both membership/read transports) and
  `WeakLoanUniqueness.lean` (weak correspondence assembly).
- Shared-access original guarantees remain consumed by
  `Sim/Refinement/RefinePlace.lean:78`,
  `Sim/Call/Framing/Statements/MatchFraming.lean:141`, and
  `Sim/Call/Framing/Refinement/RefineFraming.lean:214`.
- The sole `switch_subst` source caller,
  `Sim/Call/Body/Statements/BodyEvaluation.lean:167–186` (application at 174),
  still destructs the old operand switch rule and invokes operand evaluation.
  This is an independently obsolete out-of-scope caller, not an assertion that
  the full build passes. Existing place substitution transport is
  `Call.envAccess_subst_lift` in `Body/Operations/BodyPath.lean`; place syntax
  itself is unchanged. Parent owns any newly exposed repair. No production
  import was added, so no import-cycle/dependency-direction change occurred.

#### Preservation and final state

The persisted checker confirms all **35 original theorem interfaces** match
HEAD, except the exact expressly authorized auxiliary switch migration:
operand/update/equality → immutable place/same environment/`HasType`.
All nine WeakBorrowViews and all 25 SharedAccessPreparation original headers
are byte-equivalent after whitespace normalization. Three new private helper
theorems and one local proof observer were added; no invariant was adjusted.
Every old executable weak-borrow observation equation is unchanged.

Frozen hashes remain **72/73**. The sole external mismatch is still
`doc/Proofs/llbca.typ`, expected
`a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`,
observed
`dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`.
The invariant checker passes all **23 protected definitions** with only the
previously authorized conditional zero-dereference-count clause.
No baseline was reset, and no index-changing operation was issued.

Final production delta: **WeakBorrowViews +37/−6**;
**BodySwitchComposition +13/−10**; **SharedAccessPreparation +236/−6**.
All three whole-file checks are warning-free and below 60s (table above).
`git diff --check` passes. Named scratch removed; no test file was needed.

Remaining campaign actions belong to parent: actual global build, staging only
after it passes, eventual easiest-first sorry classification, and one independent
review at campaign end. **All owned work is saved; ownership can be released.**
