# Twenty-fifth build frontier — 37439e3a

**Status at 2026-10-01 09:55 UTC**

Direct parent ownership handshake received. Sole writer for WeakRelocation,
ExecutionStep and SourceExecution; no global builds, staging, commits, nested
agents or reviews. All protected rules, invariants and theorem interfaces remain
frozen. The parent owns the final campaign review.

### 1 — Baseline and semantic ledger

**Context:** the three owned files and checkpoint-twenty-five full-build log.

**Finding:** WeakRelocation is missing the `symbolic` and `ifThenElse` alternatives
in `Env.WeakWellFormed.relocate_heads`; both belong to the existing nonordinary
head exclusion. The exact local hypothesis `hv` reduces to `False` in those
cases; no origin or metadata premise needs strengthening. ExecutionStep lacks
the impossible `switchSymbolic` constructor under fixed CALL syntax.
SourceExecution has a corresponding impossible FREE inversion case, plus
genuine ordinary/symbolic switch operational obligations. The ordinary switch
now reads a place and runs its branch in the unchanged environment; the old
operand/held-result argument is invalid.

**MCP:** WeakRelocation diagnostics reproduce both errors (false+nonempty means
genuine failure). `lean_goal` at line 165 confirms the ordinary-head discriminator
and original forward/backward relocation/identity premises.

**Saved state:** production files unchanged. Initial owned-file diff: all 0/0.

### 2 — Source transport is not runtime execution

**Context:** SourceTransport.lean, BC/EvalStatement.lean,
LLBCA/EvalStatement.lean and SourceExecution.lean.

**Finding:** `ht.statement` is a universal explicit assumption supplying a
substituted BC derivation and source outcome provenance; it does not supply
runtime execution. `ht.reorg` supplies runtime reorganizations only.
Ordinary runtime switch requires a literal-valued `Place`, whereas symbolic
runtime switch requires a separate BC symbolic access, raw Boolean observation,
actual `RawRefine`, expansion and same-fuel branch execution. No existing admitted
shared-access theorem will be combined with its counterexample.

### Checkpoint 1 — Two roots repaired and checked in actual files

**Status:** proved; production saved.

**Exact tactics:** WeakRelocation adds `| symbolic | ifThenElse` to the explicit
`exact hv.elim` nonordinary-head alternatives. ExecutionStep adds:

```lean
  | switchSymbolic he => exact absurd (hShape.symm.trans he) (by simp)
```

SourceExecution's FREE inversion adds `| switchSymbolic he => cases he`.
Both first roots return MCP `success: true, items: []`. SourceExecution now
has exactly the substantive ordinary-switch operand mismatch, its cascading
simp error, the missing symbolic case, and the unused termination simp argument.
No theorem statements or invariant definitions changed; no admissions added.

### Checkpoint 2 — Ordinary branch assembly isolated; literal observation remains open

**Status:** scratch assembly proved, production ordinary case still open.

`ordinary_switch_from_literal` in the authorized scratch file proves the complete
same-code/same-fuel `EvalStmt` and `SourceResult`, taking actual literal-valued
`Place`, `lv.HasType τ`, original coverage, and the recursive branch results.
Its two successful constructor calls are:

```lean
refine ⟨out, .switchBranch (i := i) rfl hplace ?_ heval, hresult⟩
rw [substLitBranches_eq_map, List.getElem?_map, hget]
rfl
```

and

```lean
refine ⟨out, .switchFallback rfl hplace ?_ heval, hresult⟩
intro br hm
rw [substLitBranches_eq_map] at hm
obtain ⟨br₀, hm₀, rfl⟩ := List.mem_map.mp hm
exact hne br₀ hm₀
```

No operand evaluation, held result, changed branch environment, frame prefix or
smaller-fuel invocation appears in this assembly. `HasType` supplies the
no-fallback coverage contradiction directly, retaining singleton membership.
MCP reports no errors before the subsequent intentionally open scratch example.

**Full-context observation attempt:** the scratch example includes all original
`hD`, `hcall`, strictly-smaller `hLower`, `ht`, `hty`, source and lifted contexts,
`hw`, `hinv`, `hb`, `hv`, `hsaved`, and original BC switch derivation. These
tactics succeed:

```lean
have hacc' := envAccess_subst_lift (ht.morph Ξ hsig) hacc
simp only [substCapa] at hacc'
rw [← hb] at hacc'
obtain ⟨C, htarget, hC⟩ := ht.statement _ _ _ _ hsource hsig hw
rw [← hb] at htarget
```

**Exact remaining sufficient goal:**

```lean
∃ transparent lv π_l,
  Place (liftContext Γ Ξ σ.applyLft) E p .immut
    (.lit ⟨transparent, lv⟩) π_l ∧ lv.HasType τ
```

The new facts are only substituted BC access and BC evaluation:
`hacc' : BC.EnvAccess (liftContext Γ Ξ σ.applyLft) E.toBC p .immut (τ.subst σ) π`,
`htarget : BC.EvalStmt D Δ.toBC (liftContext Γ Ξ σ.applyLft) E.toBC
((BC.Statement.switch p branches fallback).subst σ) C`,
and `hC : ∀ o ∈ C, SourceOutcome D f_d Γ σ Out o`.

**Attempted routes:** (1) literal-type inversion plus `exact?` leaves precisely
the observation goal; (2) general `access_shared` supplies only
`SharedSubtypeVT`, whose `ifThenElseElim` constructor does not force a literal,
and is itself tainted by the independently refuted direct-access helper;
(3) `htarget` inversion gives BC switch branches, not runtime `Place`.
No failed inference was installed into production. A first multi-attempt batch
had a blank-line indentation error; the corrected, indented attempts are the
ones relevant to these conclusions.

**Important limit:** this is a sufficient operational subgoal, not a refutation
of the original theorem. The universal transport and CALL hypotheses have not
been independently inhabited for a negative example.

### Checkpoint 3 — Symbolic operational boundary made explicit

**Status:** scratch constructor assembly proved; complete-context operational
frontier remains open. Production symbolic case is not admitted.

`symbolic_switch_from_branch` compiles before the final open example. Given
the actual separate BC symbolic access, runtime raw Boolean `Place`, real
`RawRefine`, selected branch execution and complete branch `SourceResult`, it
uses exactly:

```lean
cases c with
| false =>
    obtain ⟨out, heval, hresult⟩ := hbranches
    refine ⟨out, .switchSymbolic rfl hacc hplace rfl hvalue hrefine heval, ?_⟩
    exact (hresult.mono (fun _ h => hsubset (Or.inr h))).prepend hframe
| true =>
    obtain ⟨out, heval, hresult⟩ := hbranches
    refine ⟨out, .switchSymbolic rfl hacc hplace rfl hvalue hrefine heval, ?_⟩
    exact (hresult.mono (fun _ h => hsubset (Or.inl h))).prepend hframe
```

The selected block uses **the same `n`**. The only pre-branch evidence needed
by this assembly is `FrameTransport E.outFrames (R.expandSymb symbol c).outFrames`.
It does not replace real refinement by a BC write, change the rule, or call
`hLower` at the current fuel.

**Exact sufficient operational frontier, with all original context assumptions
and both original source writes/branch derivations present:**

```lean
∃ R v π_l transparent c,
  Place (liftContext Γ Ξ σ.applyLft) E p .immut v π_l ∧
  (v = .lit ⟨transparent, .bool c⟩ ∨
    ∃ s', v = .symbolic s' ⟨transparent, .bool c⟩) ∧
  RawRefine D Δ (liftContext Γ Ξ σ.applyLft) E R ∧
  Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] (R.expandSymb symbol c) ∧
  (R.expandSymb symbol c).toBC =
    substEnv σ ((if c then Ω_true else Ω_false).expandSymb symbol c) ∧
  FrameTransport E.outFrames (R.expandSymb symbol c).outFrames ∧
  ∀ q ∈ (R.expandSymb symbol c).bindings, ∀ {P name w},
    Read q.2 P (.var name w) → w.Frozen Γ₀
```

The existing `envAccess_subst_lift` and `envWrite_subst` successfully deliver
their BC premises in MCP, but do not produce any of these runtime witnesses.
Explicit `ht.statement` adds a BC branch derivation/provenance relation, not a
runtime witness. `RawRefine` has exactly subtype, EqModComp, reflexivity and
transitivity; it is not a BC-image relation. `FrameTransport` preserves each
outer binding's exact BC image and every validity context, so frame preservation
after **whole-environment expansion** cannot be silently omitted.

**Search/inspection:** MCP local search for `expandSymb` finds the four BC/LLBCA
definitions, not a runtime invariant/refinement/frame preservation theorem.
Scoped source searches locate only the private source-WF and
substitution/expansion facts in `BodyEvaluation.lean`, plus the scope theorem.
The source facts alone do not establish the runtime frontier.

**Module visibility correction:** the initial scratch used private imports and
no public exposed section. Consequently unfolding `BC.Value.subst` exposed an
unhelpful well-founded implementation instead of the production equation lemmas.
Matching the production `public import` and `@[expose] public section` setup
restored the expected `simp only [substCapa, BC.Value.subst]`. This was a scratch
visibility issue, not an external missing prerequisite.

**Saved state:** ordinary complete-context experiment saved to session
`symbolic-twenty-fifth-ordinary-open.lean`; symbolic experiment remains in the
authorized scratch file and will be saved before cleanup. Both constructor
assemblies are independently compilable; neither proves the missing frontier.
No complete original-premise counterexample exists from this work, and no
production admission is authorized or added.

### Checkpoint 4 — Final bounded checks and complete compiled-root audit

**Status at 2026-10-01 10:05 UTC**

One final build of exactly the three owned production targets was run. It
successfully rebuilt WeakRelocation and ExecutionStep and failed only on
SourceExecution. No global build or downstream target was run.

| File/check | Wall | User | System | Exit |
|---|---:|---:|---:|---:|
| Three-target build | 5.57s | 3.07s | 2.00s | 1 |
| WeakRelocation | 3.52s | 1.01s | 1.39s | 0 |
| ExecutionStep | 3.45s | 0.96s | 1.40s | 0 |
| SourceExecution | 5.16s | 2.86s | 1.33s | 1 |
| Closed scratch assemblies | 4.59s | 0.82s | 1.45s | 0 |
| Exhaustive compiled-root axiom audit | 19.04s | 15.32s | 1.55s | 0 |

No timings exceeded 60 seconds. The SourceExecution isolated check retains
exactly these errors, with **no warnings**:

```text
SourceExecution.lean:105:61: ht.operand expects BC.EvalOp; hop is BC.EnvAccess
SourceExecution.lean:110:6: `simp` made no progress
SourceExecution.lean:41:2: Alternative `switchSymbolic` has not been provided
```

The substantive ordinary/symbolic bodies were **not** replaced by provisional
admissions, weakened interfaces, artificial runtime assumptions, or partial
proof claims. The obsolete ordinary body remains visibly failing rather than
masquerading as a repaired proof. The only SourceExecution edits are the sound
impossible FREE inversion case and removal of the currently unused termination
simp argument.

The exhaustive checker imports **all 461 dependency modules with `import all`**,
enumerates every public/private/generated declaration by exact owning module,
runs `Lean.collectAxioms`, and traverses every tainted root's loaded **BODY+TYPE**
dependencies. Missing, unloaded and unidentified origins are hard failures.

| Exact owning module | Total | Standard-only | Tainted |
|---|---:|---:|---:|
| WeakRelocation | 13 | 13 | 0 |
| ExecutionStep | 2 | 0 | 2 |

`call_realization_step` and `call_frozen_induction_step` retain inherited taint.
The complete ten direct admission origins (all body admissions, no type
admissions) are:

1. `Call.wellFormed_relocate` — Entry/EntryReloc.
2. private `SubtypeSteps.sharedSubtype_true` — RetargetSharedUnique.
3. `Call.callee_directReorg_realization` — Source/SourceReorg.
4. private `SharedSubtypeVT.subtype_structural` — Typing/SharedViewPreservation.
5. `Read.outerSharedLoans_alphaAt` — Reorg/EndLifetimes/HardStep.
6. `Env.RootEndTransform.wellFormed` — Reorg/EndLifetimes/Preservation/PreserveEnv.
7. private `SubtypeSteps.sharedSubtype_of_le_true` —
   Reorg/EndLifetimes/Preservation/SubtypeStepsPreservation.
8. `Call.callee_directReorg` — Body/Context/BodyRenaming.
9. `Value.sharedCopy` — Operand/Operand.
10. private `placeEval_shared_subtype_aux` — Rvalue/SharedAccess.

Each per-root path and full private identifier is persisted in the audit JSON
and log. Actual-file `lean_verify` independently confirms the relocation
headline standard-only and the CALL headline tainted. Both scratch constructor
assemblies are separately standard-only, but this is explicitly **not** a
certificate for SourceExecution. The failing source module is excluded from
compiled-module auditing; no stale-olean clean claim is made.

### Final handoff — Two roots repaired; exact source operational frontier remains

**Status at 2026-10-01 10:05 UTC**

**Preservation:** all 18 existing theorem/helper headers are byte-identical
against HEAD (10 relocation, 2 CALL, 6 source). Imports are unchanged. Zero
production admissions were introduced. All 23 protected invariant/support
declarations match. Frozen sources are **72/73**, with only the acknowledged
external `doc/Proofs/llbca.typ` drift:

```text
expected a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c
observed dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd
```

No rebaseline or revert was performed. Task changes remain unstaged. No
staging/reset/commit/push, rule/invariant/aggregator/skill edits, worker review,
nested agent, broad sorry campaign or next-root work was performed.

**Task per-file diff:** WeakRelocation **+1/−1**; ExecutionStep **+1/−0**;
SourceExecution **+2/−2**. This report is new. No dedicated counterexample was
added because the original complete premises were not independently inhabited.
The authorized scratch file has been removed, with both open full-context
states and the checked closed assemblies saved in session artifacts.

**Precise consumers:** `CallFramesWeak.lean:87` uses `relocate_heads`;
`WeakFutureSequence.lean:71,77,87,92`, `WeakReservedReturn.lean:250,267`,
`WeakGiveBack.lean:49,80`, and `WeakStatements.lean:162` use extraction/restoration.
`Call/Simulation.lean:19,40` consumes both CALL headlines, and line 19 also
requires the still-uncompiled `source_block_with_frozen_calls`. These are
read-only consumer traces, not claimed downstream validation.

**Exact next work:** establish a genuine original-context immutable-place
observation/branch execution route for ordinary switch; establish a genuine
raw Boolean observation, `RawRefine`, selected expanded-state invariant/image,
outer-frame transport and frozen payload route for symbolic switch. Checkpoints
2 and 3 give sufficient operational signatures and successful unchanged-fuel
constructor assemblies. They do not assert those sufficient frontiers are
necessarily true, nor that failure of one would refute the top-level theorem.
The complete original theorem is **open, not refuted**.

**Persistent evidence:** session `files/symbolic-twenty-fifth-*` contains the
validation/checker/audit Python drivers, generated audit Lean, import closure,
complete logs, timings, header ledger, MCP summary, exact source-consumer ledger,
ordinary and symbolic complete-context open `.lean` snapshots, and the
standard-only closed constructor assemblies. All are saved; no ephemeral file
is needed to reconstruct this state. The saved validation driver uses the
persistent closed-assembly artifact after scratch cleanup.

**Stop:** parent retains ownership of global validation, staging only after an
actual whole-build pass, subsequent campaign ordering, and the sole final review.
