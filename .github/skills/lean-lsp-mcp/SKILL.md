---
name: lean-lsp-mcp
description: Lean LSP MCP tools for interactive Lean proof development — soundness rules, tool reference, and workflows
---

# Lean LSP MCP — Skill File for AI Agents

/- Adapted from the lean-lsp-mcp README (MIT License, (c) Oliver Dressler).
   Source: https://github.com/oOo0oOo/lean-lsp-mcp -/

The lean-lsp-mcp tools (`lean_goal`, `lean_diagnostic_messages`,
`lean_multi_attempt`, etc.) are how you check Lean proofs interactively. They
must be in your tool palette; if not, see "Setup and recovery" below. **Never
use `lake build` to iterate on proofs** — it is minutes per cycle where MCP is
sub-second. `lake build` (or `lake env lean <file>`) is for an end-of-task
final check only.

---

## 🔴 Reading MCP output safely — DO NOT SKIP

Misinterpreting MCP output is the **single biggest source of false confidence
in broken proofs.** The traps below are easy to fall into; the rules are strict.
Read this section before doing anything else with the tools.

### Trap 1 — `success: false` does not mean "failed"

`lean_diagnostic_messages` returns a `success` boolean and an `items` list.
The truth table:

| `success` | `items`            | Interpretation                                                        |
|-----------|--------------------|-----------------------------------------------------------------------|
| `true`    | no errors          | ✅ **VERIFIED** — LSP processed the range and found no errors          |
| `true`    | has errors         | ❌ **FAILED** — the errors are real                                    |
| `false`   | has error items    | ❌ **FAILED** — errors are real even though the request itself timed out |
| `false`   | empty items        | ⚠️ **UNKNOWN** — LSP hasn't finished. Wait 30–120s and retry           |

**Never conclude success or failure from `success: false` with empty items.**
That state means the LSP is still elaborating; it is not a verdict.

**Recovery recipe** when you hit `success: false` + empty items:

1. Wait 30–120 s and retry the same call once.
2. If still empty, the LSP is stuck or the tactic genuinely takes longer than
   the MCP timeout. Fall back to `lake env lean <file>` via bash for a
   definitive verdict (slow but synchronous).
3. Do **not** treat the empty result as "passed" or "failed" in the meantime.

### Trap 2 — trailing-`sorry` masks broken tactics

`lean_run_code` and snippets ending in `sorry` (or containing a sorry-ed
`example`) **report `success: true` whenever elaboration didn't crash.** The
sorry just becomes a *warning* (`declaration uses 'sorry'`) — and:

- A genuinely broken tactic earlier in the snippet may be masked: once the
  sorry recovers the goal, Lean may stop elaborating tactics so the broken one
  never runs.
- An agent reading only the top-line `success: true` will believe the proof
  closes when it was sorry that did the work.

**Rule:** always inspect the diagnostics list. Any `warning: declaration uses
'sorry'` means the proof is **not closed.** Do not test "does this tactic
close the goal?" by appending it above a `sorry` — either delete the sorry
(and check for an error) or use `lean_multi_attempt`, which reports per-tactic
outcome.

### Trap 3 — `lean_goal` results go stale after errors above

`lean_goal` reports state **as the LSP currently sees it**. If a previous line
in the file has an error or timeout, the LSP may skip ahead and show **stale
or default goals** for later lines. A `goals_after: []` is reliable **only if
all preceding lines compiled successfully.**

| `lean_goal` result                              | Interpretation                                       |
|-------------------------------------------------|------------------------------------------------------|
| `goals_after: []` (and no errors above)         | ✅ The tactic closed all goals                        |
| `goals_after` has remaining goals               | Tactic made progress; goals remain                   |
| `goals_before` shown but no `goals_after`       | Line hasn't finished processing                      |
| MCP timeout / no response                       | ⚠️ **UNKNOWN** — slow tactic or LSP still elaborating |

**Corollary — work top-down through a file.** Errors or timeouts in theorem A
make MCP results for theorems B, C, … below it **unreliable.** If A is blocked
(e.g., needs a missing lemma), `sorry` it first — sorry compiles instantly and
unblocks everything below. This includes upstream files: a broken theorem in
another module blocks MCP diagnostics for every file that imports it.

### Trap 4 — `lean_run_code` runs in an isolated environment

`lean_run_code` imports compiled `.olean` files — **NOT the current state of
the file on disk.** A proof that works in `lean_run_code` may FAIL in the file
because:

- The `simp` environment differs (different `@[simp]` lemmas in scope)
- Definitions were edited on disk but `.olean` files are stale
- Prior sorry'd lemmas create different elaboration paths
- `set_option` directives in the file (e.g., `maxRecDepth`, `maxHeartbeats`)
  don't apply to the snippet

**Rule:** `lean_run_code` is for **prototyping**, not verification. Confirm
proofs in the actual file using `lean_goal` or `lean_diagnostic_messages`.

### Verification preference order

When you need to confirm a proof actually closes, in order:

1. **`lean_diagnostic_messages`** with `success: true` and no errors — fast and reliable
2. **`lean_goal`** showing `goals_after: []` — reliable IF no errors/timeouts above
3. **`lake env lean <file>`** via bash — slow but **definitive**; use when 1–2 are inconclusive
4. **`lean_run_code`** — prototyping only, NOT verification

---

## Setup and recovery

### Cold-start `lake build` before the first MCP call

The LSP times out on cold start if `.olean` files are missing or stale (after
`git merge`, branch switch, fresh clone). **Run `lake build` once at session
start** to pre-compile dependencies; afterwards the LSP picks up edits
incrementally and you do not need `lake build` again.

```bash
cd <lean_project_path> && lake build
```

Re-run only after operations that invalidate `.olean` caches: `git
merge`/`pull`, branch switch, or new `import` statements.

### MCP tools missing from palette

Stop and tell the user: the tools are essential (sub-second feedback vs.
minutes per `lake build`); proof work is impractical without them. Direct them
to install (`pip install lean-lsp-mcp` or `uvx lean-lsp-mcp`) and configure
their MCP client. See https://github.com/oOo0oOo/lean-lsp-mcp.

### "Error: Not connected" / MCP timeout

The MCP server has likely crashed and is auto-restarting. **Wait 2 minutes,
then retry.** Do not call `lean_build` to "recover" — the LSP self-restarts
within 1–2 minutes; `lean_build` triggers a 10–30+ minute full build. Only if
the LSP is unresponsive after 3 retries should you call `lean_build`.

While waiting: do other work (update plan, write comments, think about the
next step). Do not poll the LSP repeatedly.

### Using `lake` for definitive verification

When MCP tools are inconclusive (repeated `success: false`, persistent
timeouts), build the specific file:

```bash
cd <lean_project_path> && lake env lean <relative/path/to/File.lean> 2>&1
```

This is much faster than a full `lake build` and is the definitive answer.
Wait for it to finish before resuming MCP usage.

### When NOT to run `lake`

- ⛔ **NEVER** `lake clean` or delete `.lake/` — forces a 30+ minute rebuild.
  Fix root causes instead.
- ⛔ Do not run a global `lake build` during proof iteration — it is slower
  than `lake env lean <file>`, may not include your file, and writes to
  `.lake/build/` concurrently with the LSP (risking corruption).
- A global `lake build` is appropriate **only as a final end-to-end check**
  after all proof work is complete.

---

## Core workflow

### Reading Lean code: direct vs MCP

There is no MCP tool that returns the source text of a file. Use `view` (or
`cat`) for code, MCP for semantics:

| Goal                                          | Right tool                                          |
|-----------------------------------------------|-----------------------------------------------------|
| Read the body of a definition / proof / spec  | `view` (direct file read)                           |
| Skim a file's structure (what's defined here) | `lean_file_outline` — cheap, token-efficient        |
| Look up a symbol's type and docs              | `lean_hover_info`                                   |
| Find where a symbol is declared               | `lean_declaration_file`, then `view` that file      |
| Find all uses of a symbol                     | `lean_references`                                   |
| Inspect the proof state at a position         | `lean_goal` / `lean_term_goal`                      |
| Check errors / warnings                       | `lean_diagnostic_messages`                          |

### Edit on disk, inspect via MCP

The MCP tools read the file from disk. Loop:

1. **Edit** the `.lean` file with `edit`/`create`
2. **`lean_goal`** to inspect the proof state (LSP picks up the change in seconds)
3. **`lean_diagnostic_messages`** to check for errors

### Sorry-driven proof development

1. Write the theorem with `sorry` as the body
2. `lean_goal` on the sorry line — see what needs to be proved
3. `lean_multi_attempt` — try several candidate tactics
4. Replace sorry with the winning tactic
5. Add a new `sorry` below to pause and inspect the next goal
6. Repeat
7. Remove the final sorry; verify per the rules above

### Try several tactics at once with `lean_multi_attempt`

```
lean_multi_attempt(
  file_path="MyProject/Properties/Foo.lean",
  line=42,
  snippets=["agrind", "omega", "grind", "simp [*]; agrind"]
)
```

Returns the resulting goal state per tactic without modifying the file.
**Does not edit the file** — apply the chosen tactic with `edit` afterwards.

#### Where to point it

The tool **inserts** the snippet at the given `line`/`column`; subsequent
text on that line is preserved (it is not a line replacement).

- ✅ Point at a **`sorry` line** or a **fresh blank line** just below the
  open goal.
- ❌ Do **not** point at a line that already contains a tactic — the snippet
  gets spliced into the middle and you get nonsensical errors.

---

## Tool reference

### Inspection (read-only — use freely)

| Tool                       | Purpose                                                       |
|----------------------------|---------------------------------------------------------------|
| `lean_goal`                | **Most important** — proof goals at a position                |
| `lean_diagnostic_messages` | Errors/warnings/infos for a file                              |
| `lean_term_goal`           | Expected type at a position                                   |
| `lean_hover_info`          | Type and docs for a symbol                                    |
| `lean_completions`         | Autocompletions (use on incomplete code)                      |
| `lean_file_outline`        | Imports + declarations with type signatures                   |
| `lean_declaration_file`    | Where a symbol is declared                                    |
| `lean_references`          | All references to a symbol                                    |
| `lean_code_actions`        | Quick fixes; retrieves `simp?` expansions                     |
| `lean_run_code`            | Run a self-contained snippet (prototyping only — see Trap 4)  |
| `lean_verify`              | Check axioms used by a theorem; flags `sorry`, `native_decide`|

### Tactic exploration (does not modify the file)

| Tool                  | Purpose                                                         |
|-----------------------|-----------------------------------------------------------------|
| `lean_multi_attempt`  | Try multiple tactics, see resulting goal state per snippet       |

### Search

| Tool                  | Use when                                              | Rate limit  |
|-----------------------|-------------------------------------------------------|-------------|
| `lean_local_search`   | **First choice** — fast, verifies declarations exist  | none        |
| `lean_state_search`   | Find lemmas to close the current goal                 | 6 / 30s     |
| `lean_hammer_premise` | Suggest lemmas for `simp only [...]` / automation     | 6 / 30s     |
| `lean_leansearch`     | Mathlib via natural language                          | 3 / 30s     |
| `lean_loogle`         | Mathlib by type signature                             | 3 / 30s     |
| `lean_leanfinder`     | Semantic search by mathematical meaning               | 10 / 30s    |

Always try `lean_local_search` first — confirms a declaration exists before
you try to use it.

### Build

| Tool                | Purpose                                            |
|---------------------|----------------------------------------------------|
| `lean_build`        | Rebuild project + restart LSP. **10–30+ minutes.** |

Use `lean_build` **only** for: dependency-file changes that need refreshing,
new `import` statements, or a final end-to-end check. Never as a recovery
mechanism (see "Error: Not connected" above).

### Profiling (use sparingly — slow)

| Tool                  | Purpose                                                 |
|-----------------------|---------------------------------------------------------|
| `lean_profile_proof`  | `lean --profile` on a theorem; per-line timing           |
| `lean_get_widgets`    | Panel widgets at a position (proof visualizations, etc.) |
| `lean_get_widget_source` | JS source of a widget by hash                         |

---

## Keeping Lean reactive — incrementality matters

**Target: < 0.5s response when appending a tactic at the end of a proof.** When
you add a tactic at the bottom, only that tactic should elaborate; everything
above is cached. Multi-second delays mean big chunks are being re-elaborated —
**stop and restructure** rather than tolerate it.

### Cause 0 — generated `invImage` assumptions in `decreasing_by`

Well-founded recursion can put large propositions containing
`invImage`/`InvImage` in the local context. Simplifying the whole context then
causes extremely expensive reductions.

**Fix:** import `BorrowCheck.Tactics.Termination` and begin the termination
proof with `remove_invImage_assumptions`. Clear any other large recursion
hypothesis before broad simplification once it is no longer needed. If packed
equation-compiler aliases still hide the actual decrease, use explicit strong
induction on the decreasing source datum instead of fighting the generated
`decreasing_by` context.

### Cause 1 — `by …` inside `apply`/`exact`/`refine` arguments

The whole `apply`/`exact`/`refine` expression elaborates as a single unit.
Editing any one `by` block re-elaborates **all of them**, paying the full cost
of every expensive tactic each time.

```lean
-- SLOW: all by-blocks re-elaborate together
apply lemma arg1 (by omega) (by agrind) (by grind)

-- FAST: each have is independently checkpointed
have h1 : precond1 := by omega
have h2 : precond2 := by agrind
have h3 : precond3 := by grind
apply lemma arg1 h1 h2 h3
```

### Cause 2 — large proof blocks without `have` boundaries

Each `have` is a self-contained sub-proof whose result is cached. Without
`have` boundaries, edits force re-elaboration of large contiguous sections.

**Fix:** use `have` to break long proofs into checkpoints, especially around
expensive tactic calls.
