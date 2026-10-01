# Move relocation and operand aggregation helpers

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-30 05:45 UTC

### 1 — Scope and baseline

Own only Sim/Core/Helpers, Move/{MoveReloc,Moveable},
Operand/{Held,TupleWf,ConsWf} and this report/removable scratch.
All language/invariant/spec/main simulation statements remain frozen.
No nested agents, questions, git mutations or prior-report changes.

All73 frozen hashes and23 protected declarations match before edits.
Helpers contains the known false loan-free insertion theorem; preserve its
statement/comment/admission and do not consume it. New truthful specialized
insertion helpers may be added only where caller premises establish them.
Copied/relocated/aggregated symbols must derive agreement from original
physical reads, not from local WF or loan freedom.

Report saved before proof edits; inspect and repair topologically.

### Checkpoint 1 — Move relocation preserves both agreement fields

MoveReloc passes whole-file MCP with no diagnostics/admissions.
Raw physical writes through conditional payloads preserve lifetime validity
and image shape (actual-left true; alternative-left false). Restricted
MutRead does not cross a conditional, so its WF-write case is impossible;
MutRead/relocation predicates remain unchanged.

`wf_move_relocate` now derives both frozen agreement fields by pulling each
symbolic/conditional target read back through the existing
`reloc_in_simple hlook hreadV hwrite (by simp)`. Conditional roots satisfy
that lemma's non-descendable-root condition because the moved path is MutRead;
neither root can be modified as an ancestor along a conditional projection.
The original hwf.symbolicAgreement/symbolicConditionalAgreement then apply.
No uniqueness of symbols, blanket consistency premise, or false insertion
helper is used. Added remaining impossible new scalar/root-write cases.
Source saved.

### Checkpoint 2 — Held prefixes and aggregate agreement

Held passes MCP unchanged. TupleWf passes full-file MCP, while ConsWf exits0
without diagnostics under prescribed per-file fallback after two UNKNOWN
MCP responses. Both aggregate WF proofs now pull symbolic/conditional reads
back to the **already jointly well-formed component stack**, using existing
tuple/constructor stack correspondence lemmas, then project the original two
agreement fields. No component-local-WF-to-global-agreement inference.
Added only impossible conditional-root cases in the read inversions.

Helpers validates unchanged with its existing documented insertion admission.
No currently owned caller uses that theorem; no specialized insertion helper
has proved necessary. Preserve it untouched rather than invent an unused one.

Moveable top-down work: the proof-only StructMoveable observer gets symbolic
True and conditional actual-child recursion, matching physical Moveable's
meaning; all old clauses remain exact. Its WF/forgettable proof follows the
actual child, and BC moveability context transport handles both BC branches.
Source saved; the main conditional subtype→moveability bridge is next.

### Checkpoint 3 — Conditional moveability bridge proved

Moveable passes complete-file MCP without diagnostics/admissions. Added a
private, proved `bcMoveable_ifThenElse_inv`: a TF subtype from a BC conditional
to a moveable target either makes the whole source forgettable, or gives each
source branch a subtype to some moveable type. It uses explicit target-size
induction, retaining the existing α index and handling dead/right loan
wrappers and reserved synthetic views; no arbitrary cut/oracle premise.
The conditional congruence/elimination cases supply both branch witnesses.

`hasType_structMoveable` uses that result only for the actual branch, oriented
left iff true; the forgettable alternative uses the existing genuine
forgettable→structural theorem. All valid-source, type-variable agreement and
environment certificate hypotheses stay unchanged.

The proof-only cyclic-loan count and path-count selector now recurse through
actual conditional payloads and assign symbolic zero. Exact read/count and
write-balance theorems cover the new step. The structural→Moveable bridge
uses the frozen symbolic/conditional rules and actual appended EnvRead;
cyclic-cut certificate transport handles impossible conditional ancestor
heads. CmlCertified and all language/spec declarations remain unchanged.

Two normal unfolding issues were resolved with explicit StructMoveable
simplification; the TF Bot case needed its source equality substituted before
returning the forgettable witness. No tactic bug or termination-budget change.
Updated the stale header's old “unresolved pending-RL” prose: actual WF/liveness
exclude that case in the proved theorem. Source/report saved.

All6 roots elaborate: Helpers/Held unchanged, four proof files repaired.
The only owned admission is the pre-existing false Helpers insertion theorem,
not used by these repairs. Final build/timing/audit will verify dependency
isolation rather than trusting import appearance.

### Checkpoint 4 — Final build and complete admission accounting

Targeted6-root build passed **767 jobs in12.865s**. Warnings replay only
pre-existing private BC box-peeling and Helpers loan-free insertion admissions.
No edited module emits a warning. Isolated checks:

| Root | Seconds | Audited constants |
|---|---:|---:|
| Core/Helpers (unchanged) | 3.256 | 56 |
| Move/MoveReloc | 4.006 | 46 |
| Move/Moveable | 4.386 | 324 |
| Operand/Held (unchanged) | 3.055 | 18 |
| Operand/TupleWf | 3.205 | 34 |
| Operand/ConsWf | 3.154 | 15 |

Actual-file MCP scratch audited every owned-module constant, including private/
compiler companions, with Lean.collectAxioms:
```text
Audited 493 constants; sorryAx dependents: [BorrowCheck.LLBCA.wf_consAnon_loanFree]
Other nonstandard axioms: []
Excluded imported modules: []
```
**492 standard-only**, one **unchanged pre-existing** direct admission,
zero additional dependent source/compiler results, and **no new admissions**.
All repaired movement/aggregation results are independently proved.
The exact declaration/type of the sole false result is unchanged in Helpers;
its full standard-only counterexample remains in the prior immutable
environment/core report. It is not newly used here.

wf_move_relocate, toBC_moveable, wf_tuple_of_stack and wf_cons_of_stack print
only `[propext, Classical.choice, Quot.sound]`. Separate lean_verify confirms
both move theorems; the Moveable scanner's `opaque` hit is the existing prose
“opaque borrow boundary,” not an opaque declaration. No warning was suppressed.
Compiled exclusions cover all4 single-spine extraction modules and both
SharedViewPreservation/RetargetSharedUnique false shared-view support modules.
Maximum file4.386s.

### Checkpoint 5 — Repeated symbols aggregate without false uniqueness

The reserved scratch constructs a complete WellFormedAndLive held stack
containing two occurrences of ID0 with the same concrete bool true and
**different transparency flags**. All owner-read clauses are vacuous because
every read is one of those two symbolic leaves. Symbolic agreement follows
actual value equality, not uniqueness or transparency equality. Applying
wf_tuple_of_stack gives a well-formed aggregated tuple. MCP and print-axioms
confirm standard-only proof. This test consumes no false insertion helper.

Also checked frozen Moveable-IfThenElse on an actual symbolic scalar, for
both branch bits; it needs only propext. A scratch WF-construction proof
needed explicit Env.AllValidLifetimes unfolding in the allLive field;
no semantic obstacle or tactic defect.

Reproducible regression (namespace BorrowCheck.LLBCA; imports the owned roots):
```lean
private def symbolicStack : Env :=
  Env.consAnonList [.symbolic ⟨0⟩ ⟨true, .bool true⟩,
    .symbolic ⟨0⟩ ⟨false, .bool true⟩] ⟨[]⟩

private theorem read_symbolic_eq {s : SymbolId} {lv : Literal} {P : PathElems} {v : Value}
    (h : Read (.symbolic s lv) P v) : v = .symbolic s lv := by
  cases P with
  | nil => exact h.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp h
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

private theorem symbolicStack_read {π : Path} {v : Value} (h : EnvRead symbolicStack π v) :
    ∃ b, v = .symbolic ⟨0⟩ ⟨b, .bool true⟩ := by
  cases h with
  | @base root hl hi =>
      cases hp : π.pos with
      | zero =>
          have he : root = .symbolic ⟨0⟩ ⟨true, .bool true⟩ := by
            simpa [symbolicStack, Env.lookup, Env.bindings, Env.consAnonList, Env.consAnon, hp] using hl.symm
          subst root
          exact ⟨true, read_symbolic_eq hi⟩
      | succ i =>
          cases i with
          | zero =>
              have he : root = .symbolic ⟨0⟩ ⟨false, .bool true⟩ := by
                simpa [symbolicStack, Env.lookup, Env.bindings, Env.consAnonList, Env.consAnon, hp] using hl.symm
              subst root
              exact ⟨false, read_symbolic_eq hi⟩
          | succ i => simp [symbolicStack, Env.lookup, Env.bindings, Env.consAnonList, Env.consAnon, hp] at hl

private theorem symbolicStack_wf (Γ : BC.LftCtx) :
    Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty Γ symbolicStack where
  declsWf := by
    constructor
    · intro T td h
      cases h
    · intro f fd h
      cases h
  tyVarsWf := TyVarCtx.WellFormed.empty _ _
  bindingsWf := by
    simp [symbolicStack, Env.bindings, Env.consAnonList, Env.consAnon, Value.WellFormed]
  mlToMb := fun hr => by obtain ⟨b, he⟩ := symbolicStack_read hr; cases he
  mbToMl := fun hr => by obtain ⟨b, he⟩ := symbolicStack_read hr; cases he
  cmlToCmb := fun hr => by obtain ⟨b, he⟩ := symbolicStack_read hr; cases he
  cmbToCml := fun hr => by obtain ⟨b, he⟩ := symbolicStack_read hr; cases he
  rlToRb := fun hr => by obtain ⟨b, he⟩ := symbolicStack_read hr; cases he
  rbToRl := fun hr => by obtain ⟨b, he⟩ := symbolicStack_read hr; cases he
  crlToCrb := fun hr => by obtain ⟨b, he⟩ := symbolicStack_read hr; cases he
  crbToCrl := fun hr => by obtain ⟨b, he⟩ := symbolicStack_read hr; cases he
  loanUnique := fun hr hr' hid hid' => by
    obtain ⟨b, he⟩ := symbolicStack_read hr
    subst he
    cases hid
  borrowUnique := fun hr hr' hid hid' => by
    obtain ⟨b, he⟩ := symbolicStack_read hr
    subst he
    cases hid
  sbToSl := fun hr => by obtain ⟨b, he⟩ := symbolicStack_read hr; cases he
  symbolicAgreement := fun hr hr' => by
    obtain ⟨b, he⟩ := symbolicStack_read hr
    obtain ⟨b', he'⟩ := symbolicStack_read hr'
    cases he
    cases he'
    rfl
  symbolicConditionalAgreement := fun hr hr' => by
    obtain ⟨b, he⟩ := symbolicStack_read hr'
    cases he
  allLive := by
    simp [Env.AllValidLifetimes, symbolicStack, Env.bindings,
      Env.consAnonList, Env.consAnon, Value.AllValidLifetimes]

theorem repeatedSymbolTupleRegression (Γ : BC.LftCtx) :
    Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty Γ
      (Env.consAnon (.tuple [.symbolic ⟨0⟩ ⟨false, .bool true⟩,
        .symbolic ⟨0⟩ ⟨true, .bool true⟩]) ⟨[]⟩) := by
  exact wf_tuple_of_stack (symbolicStack_wf Γ)

theorem conditionalMoveableRegression (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Ω : Env) (s : SymbolId) (b : Bool) :
    Moveable D Δ Ω (.ifThenElse s b (.symbolic s ⟨true, .bool true⟩) (.lit .bool)) :=
  .ifThenElse rfl (.symbolic rfl)
```

### Final handoff — 2026-09-30 05:58 UTC

All6 targets elaborate. Four sources repaired; Helpers/Held unchanged.
All repaired movement/aggregation theorems are standard-only. The complete
493-constant scan finds492 standard-only plus the unchanged old false
`wf_consAnon_loanFree`; it has no owned dependents. No new admission, inherited
taint in repaired results, false target or unproved consistency assumption.

| File under Sim | Assignment additions | Deletions |
|---|---:|---:|
| Core/Helpers.lean | 0 | 0 |
| Move/MoveReloc.lean | 33 | 3 |
| Move/Moveable.lean | 126 | 6 |
| Operand/Held.lean | 0 | 0 |
| Operand/TupleWf.lean | 10 | 1 |
| Operand/ConsWf.lean | 10 | 1 |
| **Total** | **179** | **11** |

All73 hashes and23 protected declarations match; source and compiled false-
support exclusion scans pass. Mechanical existing theorem-header comparison
finds zero changes. All environment/relocation/held/constructor/CmlCertified
contracts remain exact; only faithful new cases of proof-only structural/
count observers are added. Both agreement fields are transported from real
original/stack reads, preserving repeated symbol IDs and differing transparency.
No unused specialized insertion lemma was needed.

Final build767 jobs; maximum file4.386s. Complete axiom audit and repeated-ID
aggregation/conditional-moveability regressions pass. Full four-file diffs
inspected; scoped whitespace checks pass. Final inspection corrected the new
private helper's docstring placement so the original subtype-reflection
documentation remains attached to hasType_structMoveable; latest actual-file
MCP still passes without diagnostics.

Scratch removed, exact regression retained here. No prior report, frozen
rule/invariant, reference, generator, skill, manifest, index/history or main
Operand/Rvalue/Assign/reorg/statement simulation file was edited. No document
generation required. Saved and ready for independent review, no whole-build
or blanket admission-free repository claim.
