# Symbolic BC lifetime/copy/strong-ending repair

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 00:29 UTC

Owned: `BC/Proofs/{KillLifetimes,Reorganization,CopyTransport}.lean` and
`BC/Proofs/StrongEnd/{SubstDecl,Transport}.lean`, this report, optional reserved
scratch. All previous files/reports are read-only. No new import of the
pending Substitution/Transitivity/TransFree/MoveTransport chain is allowed.

### 1 — Baseline

All 73 frozen hashes match the approved presentation baseline. Owned files
start unchanged. Re-read current MCP/proof conventions. The existing import
chains use accepted SubstDecl/SubtypeH/EndContext/Frozen foundations only.
No inherited false theorem will be used.

Work topologically through exact constructor extensions and faithful proof-only
observers; preserve both branches and symbolic IDs. False targets require
independent counterexamples and directly preceding TODO blocks, not silent
changes of guarantees. Report saved; no proof edits yet.

### Checkpoint 1 — KillOutside and exact correspondence observer

`KillLifetimes.lean`: extended proof-only `Value.killOutside` to preserve
symbolic literals and recurse through both conditional alternatives with the
same guard. `KillRel` preserves symbol ID/literal annotation exactly and
relates conditional branches pointwise with equal guards; old equations remain
unchanged. These are faithful datatype extensions, not new lifetime/WF rules.

Updated all-live output, identity on valid types, shape preservation, WF
preservation, and the initial KillRel image/reflexivity/live/shape proofs.
Conditional WF uses the existing branch compatibility and `Compat.ofShape`
after both branch WF proofs, with `shape_killOutside` on each side.

**Current verification:** top-range MCP has no items but `success: false`
(UNKNOWN), while later recursors still fail. Sources saved; no admission.

### Checkpoint 2 — KillLifetimes fully verified

Whole-file MCP now returns `success: true`, no diagnostics/admissions.
Completed `KillRel.substDecl`, shared/ordinary diagonal results, shared
kill transport, and both instances of the existing `killRelCases` macro.
Literal and symbol equality is preserved exactly, not merely by shape.
Shared symbolic subtype can reuse the original literal derivation because
neither context nor annotation changes. Ordinary symbolic subtype must use its
IH because the enclosing-loan index changes to `Α.image Γ'.killOpt`.

**Exact ordinary symbolic tactic:**
```lean
obtain ⟨hs₀, hl₀⟩ := hra
obtain ⟨hs₁, hl₁⟩ := hrb
subst_vars
exact .symbolicSubtype rfl rfl
  (ih hclosed hlive (by simp) (by simp) (by simp) (by simp) rfl rfl)
```
Conditional cases decompose `KillRel` into guard equality and both branch
relations, project all four WF premises, and reconstruct both branches. The
existing `SubtypeH.killRel` existential size result closes unchanged using
the accepted size bridge; no pending trans-free theorem is imported/used.
Source saved.

### Checkpoint 3 — Reorganization facts verified

`Reorganization.lean` whole-file MCP passes with no diagnostics/admissions.
Added both cases to ending reflexivity, no-lifetime output, validity transport,
shape preservation, and regular/strong ending WF compatibility.

`Value.noLifetimeFor` is a well-founded definition: its conditional hypotheses
must be exposed with `simp only [Value.noLifetimeFor]` before projecting
`.1/.2`; direct projections failed. The regular conditional WF equivalence
needed explicit branch/guard names in its local `have` type rather than six
unconstrained `_` placeholders.

For strong ending, branch compatibility is composed through existing source WF:
```lean
have hc₀ := ih₀ hr.2.1
have hc₁ := ih₁ hr.2.2
have htarget := Compat.ifThenElse (s := s) rfl (Compat.refl rfl)
  (hc₁.symm.trans (hr.1.symm.trans hc₀))
exact .ifThenElse rfl (hc₀.trans htarget.symm)
  ((hr.1.symm.trans hc₀).trans htarget.symm)
```
The explicit `s := s` is necessary because the compatibility premise erases
the guard. Source saved. No new invariant premises.

### Checkpoint 4 — Copyability transport verified

`CopyTransport.lean` full MCP passes without diagnostics/admissions.
Proof-only `CopyableD` gains True for symbols and conjunction for conditional
branches. Entry/exit between Copyable and CopyableD threads both frozen branch
premises; `AllFrozen` must first be explicitly simplified before projections.

Ordinary/shared backward copyability transport adds singleton/symbol leaves,
conditional congruence `⟨ih₀ hkill hc.1, ih₁ hkill hc.2⟩`, and conditional
elimination `⟨ih₀ hkill hc, ih₁ hkill hc⟩`. No Copy rule, frozen invariant, or
top-level theorem statement changed. Source saved.

### Checkpoint 5 — Ending substitution; transport inversions

`StrongEnd/SubstDecl.lean` full actual-file MCP verifies the two new
`Value.induct` cases. Symbolic substitution is reflexive ending; conditional
substitution recursively ends both WF branch payloads, preserving the guard.

`StrongEnd/Transport.lean` now has private exact symbolic and conditional
ending inversions. The latter returns two ended branches and their ending
derivations, preserving the original guard. `Value.EndLifetimes.related`
reconstructs all four ordinary/shared, forward/reverse conditional comparisons
from the corresponding branch IHs. Existence of regular ending similarly
constructs both branch witnesses.

The current Transport prefix MCP response is UNKNOWN (empty success:false);
later recursors have not yet been repaired. Sources saved; no admissions.

### Checkpoint 6 — Strong-ending transport fully verified

All of `StrongEnd/Transport.lean` now passes actual-file MCP with no
diagnostics/admissions. Shared and ordinary ending transports invert symbolic
and conditional endpoints, transport literal premises/branch derivations, and
preserve the guard. The ordinary symbolic premise uses its IH at the mapped
enclosing-loan index; exact literal ending is `.lit rfl rfl`.

Both forgettability recursors gain symbolic reconstruction and branchwise
conditional ending. No change to `EndCtx`, any image-index relation, or source
WF requirements.

Most importantly, both regular-vs-strong comparison proofs preserve the
incoming polarity in **both** branches:
```lean
cases polarity with
| positive =>
    exact .ifThenElse rfl rfl
      (ih₀ he₀ .positive hw.2.1 hendable.1)
      (ih₁ he₁ .positive hw.2.2 hendable.2)
| negative =>
    exact .ifThenElse rfl rfl
      (ih₀ he₀ .negative hw.2.1 hendable.1)
      (ih₁ he₁ .negative hw.2.2 hendable.2)
```
`simp only [Value.StrongEndable] at hendable` exposes exactly those two
unchanged-polarity premises from the frozen definition.

**Status:** all five owned modules elaborate; no new false theorem/blocker was
encountered. Next: targeted final build, complete owned-module axiom/import
audit, timings, hash check. Sources saved.

### Checkpoint 7 — Final build and complete axiom/import audit

The final targeted five-module build succeeded (724 dependency jobs, 23.614s
wall). Its only warning is replayed from the pre-existing, isolated foundation
`box_right_peel`. No owned module emitted a warning. Reported rebuilt
elaboration times: CopyTransport 1.0s, StrongEnd.Transport 3.2s,
KillLifetimes 21s (below 60s).

The reserved scratch imported only KillLifetimes, CopyTransport, and
StrongEnd.Transport and audited every constant defined by the five owned
modules using `Lean.collectAxioms`. Actual-file MCP:
```text
Audited 964 owned-module constants; sorryAx dependents: []
Pending-chain modules imported: []
```
The second check scans the complete imported module header for Substitution,
Transitivity, TransFree, MoveTransport, and EndableGate; none occur. Thus this
batch is isolated from the pending chain and neither directly nor transitively
uses its false normalization guarantees.

Individual `lean_verify` checks of `SubtypeH.killRel` and
`Env.regularEndingBelowStrongEnding` return only `propext`, `Classical.choice`,
and `Quot.sound`. KillLifetimes scanner hits for `opaque` are pre-existing
documentation about bottom/layout opacity, not proof declarations.
Scratch now removed; exact audit results retained here. Sources saved.

### Checkpoint 8 — Final independent ending-batch handoff

**Status at 2026-09-30 00:40 UTC:** bounded repair complete, ready for the
supervisor's independent review. No false targets or admissions encountered.

| File under `lean/BorrowCheck/BC/Proofs/` | Final wall time | LoC delta |
| --- | ---: | ---: |
| `KillLifetimes.lean` | 21.540 s | +207/−5 |
| `Reorganization.lean` | 3.677 s | +44/−0 |
| `CopyTransport.lean` | 3.201 s | +42/−3 |
| `StrongEnd/SubstDecl.lean` | 3.167 s | +10/−1 |
| `StrongEnd/Transport.lean` | 4.127 s | +176/−3 |

All five actual-file MCP checks pass with zero diagnostics. Final individual
`lake env lean` benchmarks against current built dependencies all exit 0,
no warnings, all under 60s. The final targeted build's sole inherited warning
does not contaminate any of this batch's 964 constants, as the complete axiom
audit established. No pending-chain module appears in the import closure.

**Closed results:** lifetime nullification validity/identity/WF/shape and
ordinary/shared/forgettable correspondence, sized transport existence,
regular/strong ending WF compatibility and validity, backward copyability
transport, ending commutation with declaration substitution, all regular
ending transports, and the regular-below-strong environment theorem.
Both branches keep the same incoming polarity in strong comparison.
All top-level theorem statements and existing auxiliary cases are preserved.

**Integrity:** complete five-file diff reviewed; `git diff --check` passes;
all 73 frozen hashes still match approved presentation exceptions. No scratch
remains. Prior reports and released files unchanged. No index/history,
definition-layer rule, formal invariant, reference, generator, or skills edited.
No document regeneration or broad repository-build claim.

**Saved:** all five source files and this incremental report.
