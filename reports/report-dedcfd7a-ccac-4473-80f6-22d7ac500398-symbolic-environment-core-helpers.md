# Environment and core helper repair

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 03:24 UTC

### 1 — Registered scope and baseline

Own the ten Sim roots: Environment/{Environment,PairingTransport,
ReservedEndpointTransport,VarPayloads,WriteSame,SelectedCycles} and
Core/{TypeInversion,Monotonicity,Helpers,Fuel}. All previous sources/reports and
Core/Contracts remain read-only. No nested agents, git mutations, or invariant
changes.

Before edits all73 frozen whole-byte hashes match approved presentation
exceptions; all23 protected declarations validate. Each complete root import
closure excludes all six pending advanced-typing roots and all four admitted
extraction modules. No prior admission may be consumed silently.

Work topologically, preserve all existing contracts and context/agreement
fields, and distinguish false physical-root observations from datatype
proof fallout. Report saved before source edits.

### Checkpoint 1 — Six environment support roots

Environment, PairingTransport, SelectedCycles pass MCP unchanged.
ReservedEndpointTransport remains unchanged and passes the prescribed
`lake env lean` fallback after two empty UNKNOWN MCP responses.
All reserved-pair/endpoint contracts remain exact.

VarPayloads adds symbolic `[]` and conditional actual-payload recursion to its
proof-only enumerator. Read membership/converse and subtype preservation
now handle the conditional physical step and symbolic/literal leaves.
The existing termination handler still removes invImage assumptions before
mechanical decrease tactics. Its well-founded observer needed explicit
`simp only [varPayloads]`; `rfl`/direct recursion did not unfold it.

WriteSame adds the direct conditional read→same-write constructor case.
Both edited files pass complete-file MCP without diagnostics/admissions.
No source-place projection or BC-alternative payload traversal was introduced.
Sources saved.

### Checkpoint 2 — Exact image inversion

TypeInversion passes full-file MCP without diagnostics. All frozen
ReservedImage/Hidden* predicates and every theorem statement are unchanged.
New symbolic/conditional roots are not reserved origins. In the seven
existing compound-image inversions, symbolic/conditional conversion equations
contradict the requested outer BC constructor, so explicit named cases close
by constructor disjointness. Removed obsolete literal `toType` simp arguments.
This does not confuse conditional erasure to LLBC with conversion to BC,
which retains the conditional type wrapper. Monotonicity validates unchanged.

During Helpers inspection, `wf_consAnon_loanFree` appears insufficient for the
new agreement fields: loan-free values may contain two disagreeing occurrences
of one symbol. No admission or statement edit yet; next independently check
all premises against an empty starting environment before classifying it false.

### Blocker 1 — Loan freedom does not establish symbol agreement

`Core/Helpers.wf_consAnon_loanFree` is false. Full premises hold with
D.empty, Δ.empty, any Γ, empty Ω, and:
```text
v0 = tuple [
  symbolic ⟨0⟩ ⟨false, bool true⟩,
  symbolic ⟨0⟩ ⟨false, bool false⟩
]
```
The empty environment is WellFormedAndLive (all read-based clauses vacuous;
declarations/type-variable context empty). This tuple has no loans, is locally
well formed, and all its lifetimes are valid (there are none). Yet after
consAnon, physical paths `(0,[field0])` and `(0,[field1])` expose the same ID
with differing concrete bools, contradicting frozen symbolicAgreement.

Reserved-scratch MCP independently verifies
`loanFreeInsertionCounterexample`, including all four hypotheses and the
negated conclusion; axioms exactly `[propext, Classical.choice, Quot.sound]`.
It imports Invariant, not Helpers or any admitted theorem.
Missing information is symbol agreement within the inserted value and with
the old environment, including conditional-bit agreement—not loan freedom.
Keep all statements/invariants unchanged, TODO-admit this one theorem, and
move on. No other owned declaration currently calls it. Counterexample saved.

### Checkpoint 3 — Agreement transport and fuel monotonicity

Helpers now passes full-file MCP with exactly the intentional
`wf_consAnon_loanFree` admission warning. The true tail/box/unbox/var
environment transformations carry both agreement fields:
- tail removal maps each read through `consAnon_envRead_succ`;
- boxing and variable wrapping pull each symbolic/conditional read back
  through the existing non-box/non-var read inversions, then apply the original
  agreement;
- unboxing pushes both reads with `boxShift_read_output`.
No field, invariant premise, matching relation, or source contract changed.
Added impossible conditional cases in literal/box/var root-read inversions.

Fuel passes complete-file MCP without diagnostics/admissions. Ordinary switch
cases now name their immutable-place premises correctly. New symbolic case:
```lean
rename_i hs haccess hplace hlit hvalue hrefine hbody ih m hle hne
exact .switchSymbolic hs haccess hplace hlit hvalue hrefine (ih m hle hne)
```
The exact BC access, physical place observation, literal/bit witness,
RawRefine, expanded environment and selected block are preserved. Only the
block fuel changes. Added its trivial statement-motive case in the block
recursor; public outcome exclusion/fuel hypotheses remain unchanged.

An edit-tool context match briefly duplicated the literal read's conditional
case instead of updating the similar box read. MCP caught it; unique box
return/var-base contexts fixed the placement. No Lean tactic defect.
All10 targets now elaborate; sources saved. Final build/benchmarks, complete
axiom audit and freeze checks next.

### Checkpoint 4 — Final build, timings and complete admission impact

Final targeted10-root build passed **772 jobs in6.030s**. Only warnings:
the replayed old unused BC private box-peeling admission, and this batch's
precisely documented `wf_consAnon_loanFree`. Isolated elaboration:

| Root | Seconds | Audited constants |
|---|---:|---:|
| Environment/Environment | 3.161 | 6 |
| Environment/PairingTransport | 3.165 | 13 |
| Environment/ReservedEndpointTransport | 3.119 | 19 |
| Environment/VarPayloads | 4.502 | 97 |
| Environment/WriteSame | 3.097 | 5 |
| Environment/SelectedCycles | 3.043 | 10 |
| Core/TypeInversion | 3.137 | 37 |
| Core/Monotonicity | 3.015 | 2 |
| Core/Helpers | 3.194 | 56 |
| Core/Fuel | 3.110 | 25 |

Actual-file MCP scratch traversed every environment constant defined by these
ten modules, including private/generated companions, and applied
`Lean.collectAxioms`. Exact summary:
```text
Audited 270 constants; sorryAx dependents: [BorrowCheck.LLBCA.wf_consAnon_loanFree]
Other nonstandard axioms: []
Excluded imported modules: []
```
Thus **269 standard-only constants**, **one direct admission**, **zero
additional dependent source results or compiler companions** in this batch.
All true owned results are admission-independent.

Tail removal, boxing/unboxing/var wrapping, variable-payload frozenness and
both fuel theorems explicitly print only
`[propext, Classical.choice, Quot.sound]`. `lean_verify` separately confirms
statement fuel monotonicity without warnings. Variable-payload verification
has standard axioms; its scanner's two `opaque` hits are the pre-existing
documentation phrases “opaque payloads”/“opaque-payload frozenness,” not Lean
opaque declarations or proof bypasses. They were not suppressed or renamed.

Compiled import closure excludes all6 pending advanced-typing modules and
all4 admitted extraction modules. The independent counterexample remains
standard-only after importing the completed roots too. Maximum file4.502s.

### Checkpoint 5 — Reproducible complete counterexample

This was first checked importing only the reviewed Invariant module, not
Helpers. In namespace BorrowCheck.LLBCA:
```lean
private theorem noReadEmpty {π : Path} {v : Value}
    (h : EnvRead (⟨[]⟩ : Env) π v) : False := by
  cases h with
  | base hl hr => simp [Env.lookup, Env.bindings] at hl

private theorem emptyWellFormedAndLive (Γ : BC.LftCtx) :
    Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty Γ ⟨[]⟩ where
  declsWf := by
    constructor
    · intro T td h
      cases h
    · intro f fd h
      cases h
  tyVarsWf := TyVarCtx.WellFormed.empty _ _
  bindingsWf := fun p hp => by cases hp
  mlToMb := fun hr => (noReadEmpty hr).elim
  mbToMl := fun hr => (noReadEmpty hr).elim
  cmlToCmb := fun hr => (noReadEmpty hr).elim
  cmbToCml := fun hr => (noReadEmpty hr).elim
  rlToRb := fun hr => (noReadEmpty hr).elim
  rbToRl := fun hr => (noReadEmpty hr).elim
  crlToCrb := fun hr => (noReadEmpty hr).elim
  crbToCrl := fun hr => (noReadEmpty hr).elim
  loanUnique := fun hr => (noReadEmpty hr).elim
  borrowUnique := fun hr => (noReadEmpty hr).elim
  sbToSl := fun hr => (noReadEmpty hr).elim
  symbolicAgreement := fun hr => (noReadEmpty hr).elim
  symbolicConditionalAgreement := fun hr => (noReadEmpty hr).elim
  allLive := fun p hp => by cases hp

theorem loanFreeInsertionCounterexample (Γ : BC.LftCtx) :
    Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty Γ ⟨[]⟩ ∧
    (Value.tuple [.symbolic ⟨0⟩ ⟨false, .bool true⟩,
      .symbolic ⟨0⟩ ⟨false, .bool false⟩]).loans = [] ∧
    (Value.tuple [.symbolic ⟨0⟩ ⟨false, .bool true⟩,
      .symbolic ⟨0⟩ ⟨false, .bool false⟩]).WellFormed
        BC.DeclCtx.empty TyVarCtx.empty Γ ∅ ∧
    (Value.tuple [.symbolic ⟨0⟩ ⟨false, .bool true⟩,
      .symbolic ⟨0⟩ ⟨false, .bool false⟩]).AllValidLifetimes Γ ∧
    ¬ Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty Γ
      (Env.consAnon (.tuple [.symbolic ⟨0⟩ ⟨false, .bool true⟩,
        .symbolic ⟨0⟩ ⟨false, .bool false⟩]) ⟨[]⟩) := by
  refine ⟨emptyWellFormedAndLive Γ, rfl, ?_, ?_, ?_⟩
  · exact ⟨trivial, trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩
  · intro h
    have he := h.symbolicAgreement
      (EnvRead.base (π := ⟨0, [.field 0]⟩) rfl (.fieldTuple rfl rfl rfl (.base rfl rfl)))
      (EnvRead.base (π := ⟨0, [.field 1]⟩) rfl (.fieldTuple rfl rfl rfl (.base rfl rfl)))
    cases he
```
MCP passes with exactly `[propext, Classical.choice, Quot.sound]`.
Every hypothesis of the unchanged false theorem is present; no empty-context
or source-well-formedness premise is assumed without proof.

### Final handoff — 2026-09-30 03:39 UTC

All10 registered targets elaborate; five files changed and five validated
unchanged. One genuinely false theorem, `wf_consAnon_loanFree`, is retained
with its exact statement and a directly preceding TODO admission. The complete
audit finds no additional dependent source declaration/compiler companion.
All other269 owned constants are standard-axiom-only.

| File under Sim | Added | Removed |
|---|---:|---:|
| Environment/Environment.lean | 0 | 0 |
| Environment/PairingTransport.lean | 0 | 0 |
| Environment/ReservedEndpointTransport.lean | 0 | 0 |
| Environment/VarPayloads.lean | 18 | 1 |
| Environment/WriteSame.lean | 1 | 0 |
| Environment/SelectedCycles.lean | 0 | 0 |
| Core/TypeInversion.lean | 36 | 8 |
| Core/Monotonicity.lean | 0 | 0 |
| Core/Helpers.lean | 40 | 4 |
| Core/Fuel.lean | 9 | 4 |
| **Total** | **104** | **17** |

All73 frozen hashes and23 protected declarations still match. Source and
compiled exclusion scans pass. Full changed-file diffs inspected; scoped
whitespace check passes. No language rule, invariant/spec declaration,
matching relation, existing theorem hypothesis/conclusion, or Core/Contracts
source changed. The only observer extension follows the actual conditional
payload; all agreement-field transport is proved without relaxing fields.

Final build772 jobs,6.030s; slowest file4.502s. Counterexample includes every
hypothesis and has standard axioms. Scratch removed; exact evidence retained
above. No prior source/report, reference, generator, skills, manifests,
index/history, or out-of-scope simulation family was edited. No document
generation needed. Saved and ready for independent review; no whole-repository
or blanket proof-completeness claim.
