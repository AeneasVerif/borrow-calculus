# Exact-identity conditional reorganization

**Status at 2026-10-01 06:55 UTC**

Worker `68c19d9d-ea57-455c-a6a0-2ddaf80eead9`, sole proof writer.
Ownership acknowledged for Step, NamespaceConditional, the new dedicated
SymbolicIdentityConditionalCounterexamples test, this report, and optional
SymbolicIdentityConditionalScratch. No other sources may change. No global
build, index operation, commit, nested agent, or reviewer is authorized.
The original theorem statement, all language rules, and all invariants are frozen.

### 1 — Exact starting obligations and inspected rules

Read all four applicable skills, the actual Step theorem, both predecessor
reports, NamespaceConditional, both canonical reference rules, and their BC
and LLBCα constructors. Actual complete-file MCP diagnostics identify precisely
the two AddIfThenElse cases, with no missing dependencies.

For True the remaining goal is:

```lean
D : BC.DeclCtx
Δ : TyVarCtx
Γ' : BC.LftCtx
Ω : Env
Ω_r' : BC.Env
hD : D.WellFormed
s : BC.SymbolId
p p' : BC.Place
π π' : BC.Path
τ τ' : BC.Value
hcompat : BC.Compat D τ τ'
hwf : BC.Value.WellFormed D Δ.toBC τ'
hwrite : BC.EnvWrite Ω.toBC π' (.ifThenElse s τ τ') Ω_r'
hinv : Env.SimInvariant D Δ Γ' [] Ω
hflag : BC.EnvAccess Γ' Ω.toBC p .immut (.symbolic s (.val (.bool true))) π
hplace : BC.EnvAccess Γ' Ω.toBC p' .mut τ π'
hlive : BC.Value.AllValidLifetimes Γ' τ'
⊢ ∃ Ω', Reorg D Δ Γ' Ω Γ' Ω' ∧
    Env.SimInvariant D Δ Γ' [] Ω' ∧ Ω'.toBC = Ω_r'
```

False changes the flag singleton to false and the written branches to `τ',τ`.
The already admitted FreshSymbolic collision branch is untouched and will not
be used as an oracle. The prior exact-reflection counterexample is not a
counterexample to this existential.

### 2 — Initial concrete strategy checks

Wrapping an entire shared loan does not by itself break shared linkage:
the physical loan payload remains present behind the new zero-cost conditional
edge. BC mutable access cannot enter an existing shared loan payload
(`Access.enterSharedLoan` requires capability different from `.mut`), so a
proposed counterexample inserting an incompatible alternative *inside* a
shared payload lacks an original rule premise and is rejected.

The prior fixture's obstructing guard0 can be eliminated by operational
subtyping, but restoring it requires an actual flag0; it is not supplied by
the original guard annotation. FreshSymbolic might recreate such a flag after
other rearrangements, so guard deletion alone still gives no all-step
impossibility.

A second candidate places the shared loan under a variable wrapper with a
frozen lifetime. Operational subtype preserves variable payloads literally;
frozen lifetime rules may prevent ending the hidden loan. This could make
the conditional blocking flag access permanent. This remains an investigation,
not a proved/refuted original branch.

**Saved on disk:** report only; production and tests unchanged.

### Checkpoint 1 — A stronger all-step candidate and subtype certificate

**Status:** the first certificate lemma is proved in owned scratch; actual
complete-file MCP returns `success:true`, no diagnostics.

The new candidate freezes `a` and hides this complete loan under `var X`:

```text
shrLoan true 0 (some a)
  (ifThenElse 0 b
    (symbolic 1 ⟨true,bool b⟩)
    (symbolic 1 (val(bool b))))
```

The private fixture certificate `sealedSafe b v` requires every variable
payload to equal this value literally, forbids literal/symbolic/conditional
nodes outside variables, and recurses through all concrete children of the
remaining constructors. It is a test-only reachable-shape predicate, not a
changed simulation/WF invariant. `sealedSafe_subtype` proves it is preserved
by **every actual operational Subtype**, with arbitrary D, Δ, Γ, enclosing
lifetimes and loan sets. The mutual Forgettable motive is True.

Key exact patterns:

```lean
apply Subtype.rec (t := hs)
  (motive_1 := fun _ _ v w _ => sealedSafe b v → sealedSafe b w)
  (motive_2 := fun _ _ _ _ => True)
```

All cases are named explicitly. The virtual-loan elimination chain uses
induction on its actual list index; each intermediate operational subtype
preserves the certificate. No source or intermediate invariant is assumed.

**Next:** physical-read inversion, frozen-loan exclusion for ending rules,
safe writes, and actual Place flag/literal exclusion. Full source invariant
and all-Reorg preservation are not yet established; neither original branch
is claimed false.

**Saved on disk:** yes, `lean/SymbolicIdentityConditionalScratch.lean`.

### Checkpoint 2 — Every individual ending rule and metadata ending covered

**Status:** proved in scratch; complete-file MCP `success:true`, no diagnostics.

`sealed_directEnd` handles all actual DirectReorgEnd constructors assuming
only the private reachable-shape certificate and `LftLive Γ a`. A physical
read inside an opaque payload has only three possible heads: the fixed
shared loan, its conditional, or its symbolic child. Every ending source
except SharedLoan is therefore outside var. SharedLoan at the fixed marker
is impossible because its actual rule requires `LftDead Γ a`.

No intermediate simulation invariant is assumed. Two-write moves need no
stronger hypothesis: safe replacement and non-var target paths suffice for
the certificate, even though actual rule disjointness remains available.
Nested cyclic writes use the real physical read and derive a non-var suffix.
Future-view sequences use the previously proved arbitrary Subtype certificate.

`sealed_valueEnd` and `sealed_envEnd` cover metadata ending. The marker's
metadata ending is exactly identity in **any** lifetime context: the loan
keeps its lifetime and the conditional/symbolic annotations contain none.
`sealed_envSubtype` now transports the certificate across actual EnvSubtype.
General read/write support and every helper are private scratch declarations.

Exact useful tactic:

```lean
have hs := sealed_sequence hseq hsb
split
· simpa only [sealedSafe] using hs
· exact hs
```

Do not use unspecialized `apply_ite` in simplification of deeply nested
conditional replacement terms: one attempt reached maxRecDepth. The
specialized rewrite `apply_ite (sealedSafe b)` closes the same maintained
block without resource changes. A scalar MWE did not reproduce the loop,
so no general simplifier bug is asserted.

**Remaining:** Place literal/flag exclusion, lifetime substitution/frozen
transport, full original fixture premises, and full-invariant endpoint
reflection. Original conditional cases remain unproved and untouched.
**Saved on disk:** yes.

### Checkpoint 3 — Actual all-Reorg certificate proved

**Status:** `sealed_reorg` proved; whole scratch MCP `success:true`, no items.

The complete actual Reorg closure preserves `sealedEnv b Ω` and membership
of `a` in Γ.frozen, with arbitrary intermediate lifetime contexts and no
intermediate WF/SimInvariant premise. All DirectReorg cases are explicit.
The complete DirectReorgEnd and metadata ending arguments from Checkpoint2
are composed in the real EndLifetimes case, not a checked substitute relation.

The crucial source-place lemma proves that from a sealed environment an
actual Place returns either a safe value or **exactly** the hidden
conditional0. Shared-borrow jumps use actual EnvRead; a jump into the sealed
loan reaches the conditional, which cannot be traversed by source-place
evaluation. Both cyclic jumps are checked separately. Hence no Place can
return a literal or symbolic flag; FreshSymbolic and both AddIfThenElse
introductions are impossible in every certificate state.

Exact closure:

```lean
induction he with
| refl => exact ⟨h, hf⟩
| tail hpre hstep ih => exact sealed_direct hstep ih.1 ih.2
```

Frozen lifetime substitution fixes `a`; collapse fixes it because its
collapsed lifetime is explicitly non-frozen. EndableLifetimeCtx preserves
the frozen set and thus `a` remains live during every ending subphase.

**Remaining:** construct/check the full original source invariant for the
candidate and all BC conditional-rule premises; prove final full-invariant
exact-image exclusion. The all-step certificate alone is not yet a
counterexample. Production remains unchanged.
**Saved on disk:** yes.

### Checkpoint 4 — Both complete original existential conclusions refuted

**Status:** all original premises and endpoint impossibility proved.
Whole actual scratch diagnostics are positive and empty. `lean_verify` on
`frozen_opaque_shared_flag_refutes_exact_identity_conditional` reports exactly
`propext`, `Classical.choice`, `Quot.sound`. Its scanner hits only the word
`opaque` in comments and the binding name, not an opaque proof declaration.

The source is:

```text
Γ.live = Γ.frozen = {a}; Γ.constraints = ∅
Δ(X) = shrLoan (some a)
         (ifThenElse 0 (symbolic 1 (val(bool b))) (symbolic 1 (val(bool b))))
r ↦ shrBorrow 0 [] a (symbolic 1 (val(bool b)))
      (some a) (symbolic 1 (val(bool b)))
opaque ↦ var X
  (shrLoan true 0 (some a)
    (ifThenElse 0 b
      (symbolic 1 ⟨true,bool b⟩)
      (symbolic 1 (val(bool b)))))
```

The implemented Δ maps every variable name to that same displayed type and
has no constraints; only X occurs in the source.

The complete original source invariant is explicit: local and type-variable
WF, frozen opaque payload, live lifetimes, physical agreement, shared loan
linkage, uniqueness, closed cycles, counted acyclicity, anonymous droppability
and frozen outer frames. Empty declarations are WF. BC accesses `*r` as
symbol1 singleton `b`, and mutably accesses `r` as its shared-borrow type τ.
Alternative τ is compatible, valid, WF, and the actual write produces
`r ↦ ifThenElse 1 τ τ`. Each Bool branch invokes its actual corresponding
BC.DirectReorg constructor.

For every real finite Reorg, the sealed certificate from Checkpoint3 survives.
Endpoint reflection does not assume final source shape. Under final full WF,
all-live and ClosedCycles, a named root whose exact BC image is conditional
must be a physical conditional: hidden ordinary/reserved loans contradict
WF+liveness; hidden shared loans contradict root WF; a cyclic mutable loan
at the root contradicts ClosedCycles by nonempty-path prefix length. Every
other runtime head converts to a different BC constructor. The sealed
certificate forbids that physical conditional outside var.

Exact concluding contradiction:

```lean
have hs := (sealed_reorg hr (sealed_source_safe b)
  (by simp [sealedContext])).1
apply sealed_endpoint_impossible hi hs
rw [he]
exact List.mem_cons_self ..
```

This negates the **entire** original Reorg/full-invariant/exact-image
existential for both True and False, not just direct reflection or subtype
preparation. No admitted theorem is used. Next: integrate the identical
proved block into the dedicated Tests module, document only the two
demonstrated-false Step obligations, then exhaustive ownership/axiom,
targeted build, timings and frozen/index checks.
**Saved on disk:** yes.

### Checkpoint 5 — Integrated, targeted builds pass, all axiom origins loaded

**Status at 2026-10-01 07:16 UTC**

The exact proved scratch block was moved into
`lean/BorrowCheck/LLBCA/Proofs/Tests/SymbolicIdentityConditionalCounterexamples.lean`.
All fixture definitions and helpers are private; the sole public theorem is
the Bool-parameterized complete counterexample. Step imports no tests.
NamespaceConditional is unchanged. No old embedded tests were migrated.
Only the two demonstrated-false conditional obligations in Step were changed
from open `skip` goals to one grouped, precisely documented admission.
The earlier FreshSymbolic branch and every completed Step case are unchanged;
all old theorem statements are byte-identical.

Whole-file MCP: new Tests and unchanged NamespaceConditional both return
`success:true`, no diagnostics; Step returns `success:true` and exactly the
expected `declaration uses sorry` warning. Final `lean_goal` at test line1097
shows the entire exact-endpoint contradiction discharged (`goals_after: []`).
No original conditional simulation branch is claimed proved: **both are
refuted**, and their false frozen statement still requires an owner decision.

| Validation | Wall s | User s | System s | Result |
| --- | ---: | ---: | ---: | --- |
| Targeted Step + explicit Tests build | 5.321 | 5.571 | 2.631 | pass, 969 jobs |
| Complete NamespaceConditional file | 3.506 | 2.178 | 1.268 | pass, silent |
| Complete dedicated Tests file | 4.642 | 4.639 | 1.377 | pass, silent |
| Complete Step file | 3.001 | 0.844 | 1.318 | pass, expected admission warning |
| Final complete body/type axiom audit | 13.596 | 11.330 | 1.261 | pass |

**No global build was run.** The parent must perform its required whole-build
check before its own staging and subsequent easiest-first campaign.

Exact-owning-module audit, including private/generated constants:

| Module | Total | Standard-only | Tainted |
| --- | ---: | ---: | ---: |
| NamespaceConditional, unchanged | 67 | 67 | 0 |
| Dedicated Tests, new | 175 | 175 | 0 |
| Step | 13 | 10 | 3 |

All 255 owned bodies/types have dependency-edge records and
`Lean.collectAxioms` results. Standard axioms are `propext`,
`Classical.choice`, `Quot.sound`. The only nonstandard axiom is `sorryAx`,
confined to the three honestly tainted Step consumers:

1. `BorrowCheck.LLBCA.reorganization_step_sim`: direct admission plus inherited
   admissions listed below.
2. `BorrowCheck.LLBCA.reorganization_steps_sim`: inherits the same six direct
   origins through the one-step theorem.
3. `_private.BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step.0.BorrowCheck.LLBCA.reorganization_subtype_sim`:
   inherits only the first external origin below.

Exact five external direct origins inherited by the one-step and multi-step
theorems (plus `reorganization_step_sim` itself as the sixth origin):

```text
_private.BorrowCheck.LLBCA.Proofs.RetargetSharedUnique.0.BorrowCheck.LLBCA.SubtypeSteps.sharedSubtype_true
_private.BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation.0.BorrowCheck.LLBCA.SharedSubtypeVT.subtype_structural
BorrowCheck.LLBCA.Read.outerSharedLoans_alphaAt
BorrowCheck.LLBCA.Env.RootEndTransform.wellFormed
_private.BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation.0.BorrowCheck.LLBCA.SubtypeSteps.sharedSubtype_of_le_true
```

The audit initially rejected unloaded imported tainted bodies. Their exact
owning modules were then explicitly imported with `import all`; the final
audit has no missing/unloaded entries or unidentified origin. Every traced
edge includes both proof body and declaration type. None of these admissions
is used by any of the new test's 175 constants.

**Preservation:** frozen sources are **72/73**, with only the acknowledged
external `doc/Proofs/llbca.typ` mismatch (expected
`a7ff6d26e74dc22356aa1e2a9e7fb5499ca8813e375d489ee0f7ceb1e47d821c`,
observed `dbcfa142797b07dd45c1e0b711c8740d327cbb16a5d933725012bc0175ddd0cd`).
The index changed externally during this worker: only Step moved from staged
blob `29c21d4a28ddfef6940125b3331e03aa19bfc658` to
`2d5bb3306eb11976bbc9fd9ce10a49713bfbfcbd`. Its new staged content is exactly
the worker-start worktree source, including the preceding worker's
FreshSymbolic repair and still-open conditional goals. This worker performed
no index operation and preserved that external staging; its conditional edits
remain unstaged.

**Worker deltas:** Step **+12/−4**; dedicated Tests **+1101/−0**;
NamespaceConditional **+0/−0**; this new incremental report.
The optional scratch is solely the audit driver at this checkpoint and is
archived under session evidence before deletion. No support rule, invariant,
skill, aggregator, completed FreshSymbolic proof or ordinary-constructor
counterexample was edited.

**Faithful auxiliary versus owner decision:** the new private sealed shape,
read/write, ending, Place and root-reflection lemmas are standard-only
test proof machinery under the existing formal rules. They do not redefine
any protected relation. Closing either false original conditional statement
cannot be treated as a missing auxiliary proof; it requires an explicit
owner-approved formal change. No such change is proposed silently or made here.

**Evidence:** session files prefixed `symbolic-identity-conditional-68c19d9d`
contain source/index baselines, targeted/per-file build logs and timings,
all loaded-body/type audit rounds, the final audit source/log, and machine
validation. Reproducible scripts are
`run_symbolic_identity_conditional_audit.py` and
`check_symbolic_identity_conditional.py`.

### Checkpoint 6 — Machine-checked final handoff

**Status at 2026-10-01 07:16 UTC**

The preservation checker passes: all23 protected declarations match, all
frozen Lean sources match, the sole known reference drift remains72/73, and
the previous FreshSymbolic production/tests and ordinary-constructor
production/tests remain byte-identical. Every original Step/support theorem
signature is unchanged. All source-named test declarations are included in
the175 exact-owned constant inventory. Whitespace and import-cycle checks pass.

The audit driver is archived and the named scratch removed. There are no
remaining scratch/prototype files in the project. The final source is the
same1101-line module validated by MCP, explicit targeted build, complete-file
timing, and exhaustive axioms. Final actual MCP responses are preserved in
`symbolic-identity-conditional-68c19d9d-mcp-results.json`.

**Final classification:** both True/False original simulation conclusions
are refuted; all new counterexample/support obligations are proved; the
frozen original Step statement remains admitted exactly at its demonstrated
false branches. No unproved conditional preparation lemma was introduced.
Whole campaign build status is still the parent's next task, not a claim here.
No staging, commit, push, global build, nested agent, review, or new campaign
was performed. **File saved on disk:** yes; bounded task complete.
