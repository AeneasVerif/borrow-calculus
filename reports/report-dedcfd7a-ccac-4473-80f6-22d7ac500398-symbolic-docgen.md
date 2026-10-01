# Symbolic DocGen dependency repair

**Worker:** dedcfd7a-ccac-4473-80f6-22d7ac500398  
**Started:** 2026-09-29 22:18 UTC  
**Scope:** `lean/BorrowCheck/LLBCA/Proofs/ToBC.lean`,
`lean/BorrowCheck/LLBCA/Proofs/Subtyping.lean`, and this report.

Frozen definitions, reference rules, and invariants will not be changed. No
commits, staging, nested agents, or broad proof campaign are authorized.

### 1 — Initial dependency inspection

**Context:** `ToBC.lean` / `Value.toBC_cases`, `Value.toBC_sizeOf_le`;
`Subtyping.lean` / `Subtype.narrowLoans`.

**Finding:** Baseline actual-file MCP diagnostics returned `success: false`
with concrete errors (not an unknown empty result): `Literal.toType` is absent
at line 25; the old literal `bool/u32/i32` branches expect the structure
constructor `mk` at lines 237–244; both conversion proofs lack `symbolic` and
`ifThenElse` cases. Frozen `Literal.toBC` returns a singleton for transparent
literals and the base type otherwise. Conditional conversion puts the concrete
payload on the left exactly when the stored Boolean is true.

`Subtype.narrowLoans` uses the mutual `Subtype`/`Forgettable` recursor. The new
cases are five ordinary subtyping constructors (`literalValue`, `symbolicElim`,
`symbolicSubtype`, `ifThenElse`, `ifThenElseElim`) and two trivial-motive
forgettability constructors (`symbolic`, `ifThenElse`). The generic sequence
helper and canonical presentation theorem below it should remain unchanged.

**Approach:** Mechanically extend the auxiliary conversion eliminator, establish
a literal conversion size bound, then add explicit recursor cases. Check the
actual files top-down with MCP before the bounded `make lean-doc` check.

**Initial proof-file LoC delta:** 0 insertions, 0 deletions.  
**File saved to disk:** yes (report only; proof edits not yet started).

### Checkpoint 1 — Conversion eliminator extended

**Sorry/theorem:** `Value.toBC_cases`, `ToBC.lean`.

**Status:** source updated; range verification currently UNKNOWN.

**Approach taken:** The old auxiliary literal conclusion `τ = lv.toType` is
mechanically replaced by `τ = .lit lv.toBC`. Added symbolic and two Boolean
conditional handlers without changing any language definition:

```lean
  | symbolic s lv =>
      exact symbolic rfl (by simpa only [Value.toBC] using h.symm)
  | ifThenElse s b inner τ_other =>
      cases b with
      | false =>
          exact ifThenElseFalse rfl rfl (by simpa [Value.toBC] using h.symm)
      | true =>
          exact ifThenElseTrue rfl rfl (by simpa [Value.toBC] using h.symm)
```

**Dead ends:** `simpa only [Value.toBC]` in the Boolean cases leaves
`if false = true then ... else ...` / `if True then ... else ...` unreduced.
Using `simpa [Value.toBC]` addresses those exact errors. The subsequent range
MCP call returned `success: false` with no items; this is UNKNOWN, not a pass.
The lower size-bound proof still contains baseline errors.

**Next step:** Retry after the prescribed wait, using actual-file goals if
necessary; finish the literal/conditional size cases.

**File saved to disk:** yes.

### Checkpoint 2 — Literal size helper and new structural cases

**Sorry/theorem:** new private `Literal.toBC_sizeOf_le`; unchanged statement
`Value.toBC_sizeOf_le` in `ToBC.lean`.

**Status:** two elementary arithmetic goals remain in the new helper.

**Approach taken:** Prove `sizeOf lv.toBC ≤ sizeOf lv` by destructing the
literal wrapper, transparency, and (only for an opaque literal) concrete
literal constructor. Reuse the bound with `omega` in the ordinary and
symbolic literal cases. For conditional values, recursively bound the concrete
payload and split the Boolean:

```lean
  | ifThenElse s b inner τ_other =>
      have h := Value.toBC_sizeOf_le inner
      cases b with
      | false =>
          simp [Value.toBC, Value.ifThenElse.sizeOf_spec, BC.Value.ifThenElse.sizeOf_spec]
          omega
      | true =>
          simp [Value.toBC, Value.ifThenElse.sizeOf_spec, BC.Value.ifThenElse.sizeOf_spec]
          omega
```

**Remaining goals (actual MCP diagnostics):**

```text
case mk.false.u32
n : UInt32
⊢ 1 ≤ 2 + (1 + (n.toNat + 3))

case mk.false.i32
n : Int32
⊢ 1 ≤ 2 + (1 + sizeOf n)
```

The preceding eliminator's final `lean_goal` call showed `goals_after: []`.
Full-file diagnostics now report only the two goals above; no conversion
eliminator or new conditional/symbolic size errors remain.

**Next step:** Discharge both arithmetic inequalities with `omega`, then check
the entire file again.

**File saved to disk:** yes.

### Checkpoint 3 — ToBC module verified

**Sorry/theorem:** `Literal.toBC_sizeOf_le`, `Value.toBC_sizeOf_le`,
`Values.toBC_sizeOf_le`, and `Value.toBC_cases` in `ToBC.lean`.

**Status:** proved. Actual full-file MCP diagnostics returned
`success: true`, `items: []`, `failed_dependencies: []`.

**Approach taken:** Added `omega` immediately after `simp` in the opaque
`u32` and `i32` cases of the literal size helper. All new conversion cases
and the existing mutual structural recursion now elaborate without errors,
warnings, or admissions. No main theorem statement was changed; the only
statement migration is the datatype-dependent auxiliary eliminator.

**Remaining goals:** none in this file.

**Next step:** Check and repair only `Subtype.narrowLoans`, preserving the
sequence helper and canonical presentation theorem.

**File saved to disk:** yes.

### Checkpoint 4 — Subtyping dependency verified

**Sorry/theorem:** `Subtype.narrowLoans`, `Subtyping.lean`.

**Status:** proved. After an initial UNKNOWN empty MCP response and the
prescribed 30-second retry, baseline diagnostics exposed exactly the seven
expected missing recursor cases. Added those cases; the subsequent actual-file
MCP result is `success: true`, `items: []`, `failed_dependencies: []`.

**Approach taken:**

```lean
  case literalValue =>
    intros
    exact .literalValue (by assumption) (by assumption)
  case symbolicElim =>
    intros
    exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intro Α Λ' v v' s v_lit v'_lit hv hv' hsub ih Λ hΛ
    exact .symbolicSubtype hv hv' (ih Λ hΛ)
  case ifThenElse =>
    intro Α Λ' source target v v' s b τ τ' hsource htarget hsub hτ ih Λ hΛ
    exact .ifThenElse hsource htarget (ih Λ hΛ) hτ
  case ifThenElseElim =>
    intro Α Λ' source v v' s b τ hsource hsub hτ ih Λ hΛ
    exact .ifThenElseElim hsource (ih Λ hΛ) hτ
```

The two `Forgettable` motive cases are explicit `case symbolic` and
`case ifThenElse`, each `intros; trivial`. Names, statements, and proofs of
`subtypedValSequence.exists_chain` and
`Subtype.virtualMutLoanDeadLeftRule` remain unchanged.

**Axiom checks already completed:** actual-file `lean_verify` reports only
`propext` and `Quot.sound`, with no warnings, for both
`Value.toBC_cases` and `Value.toBC_sizeOf_le`.

**Remaining goals/admissions:** none in either repaired module; no `sorry`
was introduced at any stage.

**Next step:** Finish targeted axiom checks and per-file timing, then run the
single bounded `make lean-doc` integration/generation check.

**File saved to disk:** yes.

### Checkpoint 5 — Document generation succeeded

**Context:** repository-root `time make lean-doc`, 2026-09-29 22:21 UTC.

**Status:** exit 0. Lean built the required executable, printed
`Wrote documents/bc.typ`, and Typst compiled `lean/documents/bc.pdf`.
No warning, unmapped-constant diagnostic, or rendering error occurred.

**Timings:** whole command 24.153 seconds wall time; the build reported
`BorrowCheck.LLBCA.Proofs.Subtyping` at 2.3 seconds. `ToBC`'s Lean result was
already cached by MCP's checks; its C object built in 1.5 seconds (not being
misreported as Lean elaboration time). Dedicated final per-file timing remains
to be recorded.

**Additional axiom checks:** `lean_verify` for `Subtype.narrowLoans` and
`Subtype.virtualMutLoanDeadLeftRule` reports exactly `propext`,
`Classical.choice`, and `Quot.sound`, with no warnings.

**Proof diff:** `ToBC.lean` +51/−14; `Subtyping.lean` +17/−0.
`git diff --check` on both files passed.

**Next step:** Check generated placeholder absence, preserve PDFs, compare the
frozen source hashes, record final file timings and return for the independent
generated alignment review. No wider proof work.

**File saved to disk:** yes (both source modules and generated Typst/PDF).

### Checkpoint 6 — Final bounded handoff

**Status at 2026-09-29 22:22 UTC:** implementation and generation complete;
independent Lean/reference/generated-document alignment review remains the
supervisor's next gate. No additional agents were launched.

**Definitive final per-file timings:** the prescribed `lake env lean <file>`
commands were used only for final benchmarking after MCP convergence and
successful generation, never as a proof loop:

| File | Wall time | Result |
| --- | ---: | --- |
| `lean/BorrowCheck/LLBCA/Proofs/ToBC.lean` | 11.314 s | exit 0, no diagnostics |
| `lean/BorrowCheck/LLBCA/Proofs/Subtyping.lean` | 3.351 s | exit 0, no diagnostics |

Both are below the 60-second ceiling. MCP also definitively returned
`success: true` with no diagnostics for each actual source file.

**Frozen-source check:** all 73 SHA-256 entries in the supplied
`symbolic-frozen-source-hashes.json` match. No frozen definition, rule,
invariant, or reference source was edited.

**Generated output checks:** no unmapped-constant warnings in the successful
`make lean-doc` output. A first deliberately broad `?…?` regex also matched
legitimate optional-lifetime `^?` notation; it was not evidence of a rendering
defect. After checking the generator's fallback spelling `?{fn}?`, the precise
scan found zero non-optional question marks at all in `lean/documents/bc.typ`.
All five required PDFs exist and were retained.

**Changed files / LoC relative to the existing worktree baseline:**
- `lean/BorrowCheck/LLBCA/Proofs/ToBC.lean`: +51/−14.
- `lean/BorrowCheck/LLBCA/Proofs/Subtyping.lean`: +17/−0.
- `lean/documents/bc.typ`: +414/−32, generated by the approved command.
- `lean/documents/bc.pdf`: regenerated binary, 1,840,568 bytes.
- This new incremental report (no historical report altered).

**Admissions/blockers:** none in the two-module repair slice. No false theorem
was encountered. No `sorry`, invented axiom, unsafe proof shortcut, or frozen
statement/invariant modification was used. Work outside this minimal DocGen
dependency slice was intentionally not attempted.

**File saved to disk:** yes. No commits, staging, pushes, or deletions.
