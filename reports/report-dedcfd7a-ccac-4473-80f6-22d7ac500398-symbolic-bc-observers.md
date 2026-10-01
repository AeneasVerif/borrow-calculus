# Symbolic BC proof-only observers

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-29 23:59 UTC

Scope: `BC/Proofs/{SubtypeH,EndContext,Frozen}.lean`, this report, optional
reserved scratch file. All previous proof files/reports are read-only.
No rule/invariant/reference edits or nested agents.

### 1 — Baseline and node-count contract

Re-read proof/MCP instructions. All 73 frozen hashes match the approved
presentation baseline; three owned files have no starting diff.

`SubtypeH` is the authorized proof-only mirror. New axiom-like leaf rules
must cost 1; a symbolic subtype node costs `1 + n`; conditional congruence
and elimination cost `1 + n₀ + n₁`, not `1 + max n₀ n₁`. The existing
unmirrored shared-subtyping/forgettability premises retain their existing
counting convention. `Value.AllFrozen` must inspect both conditional
branches but no symbolic literal lifetimes. EndContext may need no changes.

**Saved:** report only; proof changes not yet started.

### Checkpoint 1 — Mirror constructors and frozen observer

Added the five faithful `SubtypeH` mirrors with unchanged symbol identity,
the same literal annotation subtyping premise, and both conditional premises.
Costs: `literalValue`/`symbolicElim` = 1, `symbolicSubtype` = `1+n`,
`ifThenElse`/`ifThenElseElim` = `1+n₀+n₁`. No height/max index is introduced.

Updated `SubtypeH.toSubtype` with direct matching constructors, recursively
erasing each indexed premise. Updated `SubtypeH.mono` with the same-index
recursive weakening on each premise. Existing node-count termination machinery
is retained. Current MCP range response is UNKNOWN (empty, success:false);
later reflexivity/size-existence proofs still require new cases.

`Frozen.lean` adds exactly:
```lean
| .symbolic _ _ => True
| .ifThenElse _ τ₀ τ₁ => τ₀.AllFrozen Γ ∧ τ₁.AllFrozen Γ
```
Every old equation is untouched. Whole-file MCP verifies it with no diagnostics.
Sources saved; no admissions. Next: structural reflexivity and existence.

### Checkpoint 2 — All three modules converge

`SubtypeH.reflH` adds symbolic reflexivity at node count 2, explicitly paying
for its one literal-subtyping leaf:
```lean
| symbolic s l => exact fun _ => ⟨2, .symbolicSubtype rfl rfl (.lit rfl rfl)⟩
| ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
    intro Α
    obtain ⟨n₀, h₀⟩ := ih₀ Α
    obtain ⟨n₁, h₁⟩ := ih₁ Α
    exact ⟨1 + n₀ + n₁, .ifThenElse rfl rfl h₀ h₁⟩
```
`Subtype.exists_sized` now matches the expanded mutual recursor; each new
existential witness uses the constructor's exact additive cost. In particular:
```lean
case ifThenElseElim =>
    intros; rename_i he₀ h₀ h₁ ih₀ ih₁
    obtain ⟨n₀, hn₀⟩ := ih₀
    obtain ⟨n₁, hn₁⟩ := ih₁
    exact ⟨1 + n₀ + n₁, .ifThenElseElim he₀ hn₀ hn₁⟩
```
The two forgettability motive cases are separately named trivial cases.

**Verification:** whole-file MCP `success: true`, empty diagnostics for
SubtypeH and Frozen. EndContext also passes actual-file MCP unchanged.
Existing public guarantees, old mirror constructors, indices, and old observer
equations are unchanged. No admissions or false targets. All sources saved.

### Checkpoint 3 — Targeted build and axioms

Final three-module build succeeded (718 dependency jobs, 5.583s wall):
EndContext 2.0s, Frozen 2.5s, SubtypeH 3.0s. Its only warning is replayed
from the unchanged foundation `box_right_peel`; none of the three owned
modules emitted warnings.

Actual-file `lean_verify` for `SubtypeH.toSubtype`, `SubtypeH.mono`,
`Subtype.hasSize`, and `EndCtx.kill` returns only `propext`,
`Classical.choice`, and `Quot.sound`, no warnings. Thus the exact bridge,
index-preserving weakening, and size-existence result do not consume the
isolated foundation admission.

Corrected the new mirror's explanatory comment to the frozen reference name
`Subtype-SymbolicSubtype`; no registration or generator change. Sources
saved. Final timings, hash comparison, and diff check next.

### Checkpoint 4 — Final observer handoff

**Status at 2026-09-30 00:02 UTC:** three-module objective complete, awaiting
the supervisor's independent review.

| File under `lean/BorrowCheck/BC/Proofs/` | Final wall time | LoC delta |
| --- | ---: | ---: |
| `SubtypeH.lean` | 5.270 s | +80/−2 |
| `EndContext.lean` | 3.446 s | unchanged |
| `Frozen.lean` | 3.680 s | +2/−0 |

All individual `lake env lean` checks exited 0 without diagnostics after the
successful targeted build; all actual-file MCP checks also passed. No
admissions, false-theorem blockers, unsafe shortcuts, or new dependency on
`sorryAx`. No difficult/abandoned tactic approach or scratch file was needed.

**Closed targets:** full sized-to-unsized conversion, index-preserving context
weakening, structurally expanded reflexivity, size existence (including
variance-indexed companion), and exhaustive frozen-lifetime observer.
Conditional node counts remain additive and symbolic reflexivity pays two
nodes. No existing mirror/observer case was changed.

**Checks:** complete changed-file diff reviewed; whitespace check passed;
all 73 frozen hashes match with approved presentation exceptions. No previous
batch file/report or ancestor was edited. No docs regenerated or git
index/history touched.

**Saved:** both changed sources and this report. This is only the requested
three-module result, not a full repository build.
