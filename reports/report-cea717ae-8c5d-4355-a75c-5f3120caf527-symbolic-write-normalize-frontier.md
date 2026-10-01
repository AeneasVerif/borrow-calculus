# Exact writes and shared-borrow normalization

**Status at 2026-09-30 09:43 UTC**

**Final outcome:** exact-write conversion repaired standard-only; both smaller
write modules verified unchanged. Shared-borrow normalization is independently
refuted under its full original premises, with one documented existing-kernel
admission and one tainted public wrapper. Multistep Reorg remains unrefuted.

Worker `cea717ae-8c5d-4355-a75c-5f3120caf527`; sole proof writer.
Owned: `Sim/Paths/Write.lean`, `WritePullback.lean`, `WriteReadCases.lean`,
`Sim/Rvalue/SharedNormalize.lean`, this report, and optional
`lean/SymbolicWriteNormalizeScratch.lean`. No other edits, no staging/commits,
no aggregator or skill changes, no intermediate review.
All language rules and every invariant remain frozen.

### 1 — Initial bounded investigation

Read all WritePullback/WriteReadCases and the normalization kernel premises.
Baseline lengths: Write1268, WritePullback278, WriteReadCases82,
SharedNormalize383. Protected23 declarations match.
Check the two smaller write modules before editing and leave them untouched
if already sound. Restore genuine exact-write conversion without introducing
conditional BC/source-place projections. Independently examine normalization:
the desired result is an actual shared borrow, so a conditional shared-borrow
view may obstruct even empty projections; this is a different claim from the
previous nonempty shared-access theorem.

**Status:** source inspection; no proof changes yet.

### Checkpoint 1 — All exact-write targets clean

**Status:** actual-file MCP `success:true`, no diagnostics for Write,
WritePullback and WriteReadCases.

`WritePullback.lean` and `WriteReadCases.lean` already compiled unchanged:
their real same-path shared-subtyping and physical prefix/disjoint
read-after-write proofs use the repaired generic path lemmas. Neither file
was edited.

`Write.lean` needed only exhaustive new constructor cases. Symbolic and
conditional roots cannot satisfy ImagePathStep in the reserved-image helpers;
physical Write-IfThenElse cannot match the concrete nonconditional source
constructors identified by the actual BC-access inversions. Added explicit
exclusions rather than conditional BC/source-place traversal. Empty-path
conditional writes remain handled by the original atomic base proof.

`write_toBC_along_access` and `envWrite_toBC` retain exact target equality and
all original actual-write/access/path hypotheses. HiddenPeel, RealizesPath and
ImagePathStep definitions were not changed; ADT/bottom layout handling preserved.

**Saved:** yes. **Next:** independently refute or repair this batch's specific
actual-shared-borrow normalization guarantee, retaining clean entering helpers.

### Checkpoint 2 — Normalization's own full-hypothesis counterexample proved

**Declaration:** `SharedNormalizeCounterexample.full_invariant_counterexample`
in the owned SharedNormalize file, before its old kernel.
**Status:** proved; `lean_verify` reports only
`[propext, Classical.choice, Quot.sound]`, no warnings.
Range diagnostics are initially UNKNOWN because the later original kernel still
fails; no success was inferred from empty diagnostics.

**Witness, distinct from the earlier shared-access example:**
```text
Γ.live={a}, Γ.frozen=∅, Γ.constraints=∅, D=Δ=empty
r ↦ ifThenElse 0 true
      (shrBorrow 0 [] a bool (some a) bool)
      (shrBorrow (some a) bool)
l ↦ shrLoan true 0 (some a) (literal ⟨false,bool true⟩)
```
The full invariant is proved explicitly; the only physical shared borrow is
under the conditional at `⟨0,[if]⟩`, linked to the unique loan at `⟨1,[]⟩`.
There are no physical symbolic literals, so both agreement obligations are
satisfied. Every lifetime is valid and the loan/borrow graph is acyclic.

The actual input place is **`r` with no projections**; it evaluates by Base to
the whole conditional. `SharedSubtypeVT.ifThenElseElim` makes that conditional
shared-subtype `shrBorrow (some a) bool`. The theorem supplies input Place,
full source invariant, shared relation, value validity, live target lifetime
and `Env.ZeroReach Ω ∅ v`. Instantiate the original private kernel with
`V=∅` and `m=Ω.loanSet.card`; remaining size/subset premises are trivial.

Yet no actual shared borrow, for ANY identifier/header/result path, can be
returned by the same place: conditional PlaceEval can only return the
conditional itself. This refutes precisely the original normalization
guarantee, not only exact singleton reflection or nonempty projection access.
It does not refute a preparatory multistep Reorg.

**Saved:** yes. **Next:** explicit sound symbolic/congruence cases, then one
precisely documented admission in the refuted conditional-elimination arm;
complete exact axiom/consumer audit.

### Checkpoint 3 — Normalization disposition and clean exact-write headlines

Whole SharedNormalize actual-file MCP now reports `success:true` with only
the expected documented-admission warning. Added explicit constructor
incompatibilities for Symbolic-Elim/Subtype and both conditional congruences.
Only the independently refuted conditional-elimination arm in the EXISTING
private `Place.normalize_sharedBorrow_aux` has a TODO-adjacent `sorry`.
All old sound entering/composition branches remain unchanged.

`Place.normalize_sharedBorrow` retains its original statement and is therefore
an admitted consumer, not a proved normalization result. No premise or rule was
changed. The counterexample is independent and standard-axiom-only.

Separately, both `write_toBC_along_access` and `envWrite_toBC` passed individual
`lean_verify` with exactly `propext`, `Classical.choice`, `Quot.sound`.
No namespace or normalization admission is used by either exact-write proof.

**Saved:** yes. **Next:** final four-target build, full owned-constant audit,
downstream source references, timings/frozen checks, scratch removal.

### Checkpoint 4 — Final exhaustive audit and bounded handoff

**Status at 2026-09-30 09:49 UTC**

**Task status:** bounded objectives completed with an evidenced
false-existing-claim disposition for normalization. No new rule/invariant or
stronger theorem hypothesis was introduced. Do not treat the admitted
normalization wrapper as a proved simulator.

**All owned constants**, including private/generated companions, were scanned
by owning module with `Lean.collectAxioms`:

| Module | Constants | Standard-only | sorryAx closures |
|---|---:|---:|---:|
| Paths/Write | 106 | 106 | 0 |
| Paths/WritePullback | 33 | 33 | 0 |
| Paths/WriteReadCases | 8 | 8 | 0 |
| Rvalue/SharedNormalize | 102 | 100 | 2 |
| **Total** | **249** | **247** | **2** |

Exactly one direct admission:
`_private.BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedNormalize.0.BorrowCheck.LLBCA.Place.normalize_sharedBorrow_aux`.
Exactly one indirect owned consumer:
`BorrowCheck.LLBCA.Place.normalize_sharedBorrow`.
There are no other nonstandard closures or new/inherited admission dependencies
in the other247 constants. The counterexample and its entire proof dependency
closure remain standard-only (`propext`, `Classical.choice`, `Quot.sound`).
Separate `lean_verify` confirms both exact-write headlines are clean and the
normalization wrapper explicitly has `sorryAx`.

**Outside-owned impact:** Lean LSP references found the normalization wrapper
used at `Sim/Rvalue/Rvalue.lean:463` inside `rvShrBorrowBorrow_sim`
(declaration starts437). That caller already consumed the separately refuted
shared-access guarantee; normalization is an additional distinct admission
dependency. No outside file was edited or globally rebuilt.

**Validation:**

- Whole actual-file MCP: Write/WritePullback/WriteReadCases clean;
  SharedNormalize only the expected documented-sorry warning.
- One final four-target build passed, 804 jobs, **5.56s wall**;
  Write target elaboration **3.6s**, SharedNormalize **2.7s**.
- Final definitive `lake env lean` per-file checks:

| File | Wall | User | System |
|---|---:|---:|---:|
| Write.lean | 4.81s | 2.90s | 1.44s |
| WritePullback.lean | 3.11s | 1.09s | 1.28s |
| WriteReadCases.lean | 3.02s | 0.76s | 1.30s |
| SharedNormalize.lean | 3.63s | 2.03s | 1.31s |

Every complete file is below60s; no global build loops.
All **73 frozen source hashes** and **23 protected declarations** still match.
`git diff HEAD --check` passes. ImagePathStep, HiddenPeel, RealizesPath,
WriteRelated, GivenBack and every existing theorem contract are unchanged.
The only auxiliary declarations added are independent counterexample data and
proofs. No staging/commits/pushes, skill/reference/aggregator changes or review
dispatch; owner staging preserved.

**Per-file proof deltas:** Write **+21/−12**; SharedNormalize **+246/−0**;
WritePullback and WriteReadCases **unchanged**. This report is new.
Only the explicitly owned `lean/SymbolicWriteNormalizeScratch.lean` was
created for the exhaustive axiom scan and is removed before handoff.

**Audit reproduction:** import all four module targets, iterate
`env.constants.toList`, filter via `env.getModuleIdxFor?` and
`env.header.moduleNames[idx.toNat]!`, call `Lean.collectAxioms` on EVERY owned
constant, and log any axiom outside
`#[propext, Classical.choice, Quot.sound]`.
The exact loop is preserved in prior reports; target modules for this run are:
```text
BorrowCheck.LLBCA.Proofs.Sim.Paths.Write
BorrowCheck.LLBCA.Proofs.Sim.Paths.WritePullback
BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedNormalize
```
The two expected `sorryAx` closures were enumerated, not suppressed or counted
as standard-only proofs.

**Saved state:** all source changes and the independent full-invariant
counterexample are persistent. No unresolved Lean goals besides the deliberately
documented false existing kernel arm. No scratch remains. No InitialViews or
other proof frontier was touched.
