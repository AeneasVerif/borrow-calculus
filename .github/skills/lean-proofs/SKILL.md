---
name: lean-proofs
description: Lean proof engineering workflows, termination strategies, and project proof conventions
---

# Lean Proof Engineering

## Never repair proofs before the rules are reviewed

If a task involves changing a judgement, inference rule, or invariant, the order
is **reference → Lean rules → review → proofs** (see the `mechanizing-in-lean`
skill). Proof repair is a *separate* unit of work that starts only after the
reference and the Lean rules have been reviewed and accepted.

Concretely, while a rule change is awaiting review:

- do not fix the resulting build errors, not even mechanical ones such as
  threading a new parameter through theorem signatures;
- do not "keep the build green" — a broken build is the expected state at that
  point, and hiding the rule change inside a large proof diff makes it
  unreviewable;
- if you realize you already started repairing proofs, stop, make sure the
  reference is written and the Lean rules match it, and hand those over for
  review before continuing.

"Reviewed" means an *independent reviewer was dispatched* — one for the
reference and one for the Lean rules, checking the mechanization against the
reference. Presenting a summary to the user is not a substitute.

## Rule names in proofs

Follow the "Rule names" convention in `mechanizing-in-lean`: an approved
reference rule rename must propagate to its Lean constructor, not just its
`docRule` string. Update constructor applications and named induction or
case-analysis branches to the new identifier, while preserving the proof
logic. Distinguish the renamed judgement's constructors from identically named
constructors of other judgements or value types.

## Sub-agents

You're allowed to use agents to do Lean proofs in this repo.
However:
- only do so when I allow it or instruct it explicitly
- use at most one proof agent on a worktree/clone at a time
- for **proof agents** (agents that write or repair Lean proofs), use
  **Claude Opus 5.5** (`claude-opus-5.5`), with `reasoning_effort: medium` and
  `context_tier: long_context`;
- for **investigator agents** (design, attack / counterexample search, census,
  proposals: agents whose output is a report and scratch files, not proofs in
  the build), use **Claude Fable 5.2** (`claude-fable-5-2`).
- whenever there is an open design question, dispatch a Claude Fable 5.2
  investigator agent on it.

An explicit user model choice overrides this default for that session.

## Always use Lean MCP

Use the `lean-lsp-mcp` tools for every proof iteration:

- inspect goals with `lean_goal`;
- inspect errors with `lean_diagnostic_messages`;
- test candidate tactics with `lean_multi_attempt`;
- use `lean_verify` for final axiom checks.

Do not iterate with a global `lake build`. When MCP remains inconclusive after
the prescribed retries, use `lake env lean <file>` for a definitive per-file
check. A global build is only for refreshing stale imports/oleans when MCP
explicitly reports that imports are out of date, or for the final end-to-end
check.

## Separate definitions from proofs

Except for the import-only `Proofs.lean` aggregator, files directly under
`lean/BorrowCheck/BC/`, `lean/BorrowCheck/LLBC/`, and
`lean/BorrowCheck/LLBCA/` form the definition layer. They may contain imports,
data and judgement declarations, functions and predicates, notation,
formatting definitions, and executable non-proof instances.

Definition-layer files must not contain `theorem`, `lemma`, `example`,
`axiom`, `constant`, or proof-valued `def`, `abbrev`, `opaque`, or `instance`
declarations. Put axioms and constants only under the corresponding
`Proofs/Axioms/` subtree. Classify declarations using their fully elaborated
complete type: a declaration is proof-valued when that complete type has sort
`Prop`, such as `def h (x) : P x`; it must live under the corresponding
`Proofs/` subtree. A predicate or judgement such as `def P : α → Prop` is
definition-valued because its complete type has a higher sort even though its
final codomain is `Prop`, and may remain. Non-proof-valued helpers used
exclusively to state or prove theorems also belong under `Proofs/`.

Put every theorem and proof helper under the corresponding `Proofs/`
subdirectory. For example, `BC/Subtyping.lean` defines BC subtyping, while
theorems about it belong under `BC/Proofs/`; LLBCα shared-subtyping theorems
belong under `LLBCA/Proofs/`, not in a top-level language file. For a
non-private moved declaration, preserve the original namespace and fully
qualified declaration name unless the user explicitly approves a rename;
private declarations follow the private-move rule below.

The dependency direction is strict: definition-layer files must have no direct
or transitive dependency on
`BorrowCheck.BC.Proofs`, `BorrowCheck.BC.Proofs.*`,
`BorrowCheck.LLBC.Proofs`, `BorrowCheck.LLBC.Proofs.*`,
`BorrowCheck.LLBCA.Proofs`, or `BorrowCheck.LLBCA.Proofs.*`, regardless of
the definition file's language. Do not import a root or convenience aggregator
that re-exports any of these proof modules. Audit the transitive import closure,
not only explicit import lines. Proof files may import definition files and
other proof files. The only direct-file exception is the import-only
`Proofs.lean` aggregator itself.

When auditing this rule, inspect every direct `.lean` child of the three
language directories. Files whose names end in `Format.lean` are the explicit
exception: they may keep notation-oriented constructor theorem helpers next to
the formatting definitions they support. This exception applies only to
helpers whose purpose is constructing or displaying formatted syntax; general
semantic theorems still belong under `Proofs/`.

For every moved non-private named declaration, preserve its exact namespace
and identifier unless the user explicitly approves a rename. A moved private
declaration must remain private, retain its source identifier, and have every
caller either co-moved into the destination module or explicitly rewritten.
Move every anonymous `example` declaration under the corresponding
`Proofs/Tests/` subtree by default. Exception: the regression tests of the
crate syntax and of the borrow-checking tactics live in `BC/Syntax/Tests/` and
`BC/Tactics/Tests/` (see "Crates, examples and tests" in the
`mechanizing-in-lean` skill).

## Address Lean linter warnings

Treat Lean linter warnings as proof obligations, not optional cleanup. In
particular:

- remove every argument reported by `This simp argument is unused`;
- replace `simpa` with `simp` when Lean reports
  `try 'simp' instead of 'simpa'`;
- when Lean reports an unused variable, do not silence the warning by prefixing
  the variable name with `_`. Determine whether the variable is logically
  necessary first. Remove it, and update affected declarations and call sites,
  only when it is genuinely unnecessary. If it is an assumption needed by the
  intended proof but is unused only because the proof is incomplete, keep its
  meaningful name and repair the proof rather than weakening the statement;
- apply other concrete `Try this` linter suggestions unless they conflict with
  an explicit proof-style rule.

Re-run the targeted file check after each fix and do not declare the proof
complete while these warnings remain.

## Prefer explicit proof cases

Write maintained proofs with explicit, named `case` branches. In particular,
when an induction or recursor produces many constructor cases, spell out those
cases rather than broadcasting tactics across every goal.

Do not use `all_goals`, `any_goals`, or broad `<;>` tactic broadcasting in
maintained proofs. These forms obscure which rule each argument discharges,
make proof failures harder to localize, and can cause tactic-search explosions.
Small tactic sequences inside one explicit case are fine.

Exception: inside a `decreasing_by` block, `all_goals` and tactic chaining are
allowed to discharge mechanically identical termination obligations. When the
context contains generated `invImage` assumptions, remove them before broad
simplification. This exception applies only to termination proofs, not to the
semantic proof body.

## Explanations

When presenting theorem statements, MWEs, or counterexamples to the user, follow
the inline-term and indentation convention in the `mechanizing-in-lean` skill.
Do not obscure a nested example behind a sequence of one-use type aliases.

## Mutual recursion and lexicographic measures

For `Prod.Lex ra rb`:

- `Prod.Lex.left b₁ b₂ h` proves a decrease because the first component
  strictly decreases (`h : ra a₁ a₂`);
- `Prod.Lex.right a h` proves a decrease in the second component only when the
  first components are definitionally the same. It does **not** accept a
  propositional equality between different first-component expressions.

Choose rank components from the inputs consumed by recursion, not from outputs
which may remain unchanged. In particular, for an access derivation, structural
recursion decreases the access **source** (or the remaining projections), not
necessarily the final accessed output.

## Proof-valued derivations

Do not use `sizeOf` on an inductive judgement in `Prop` as a recursion measure:
proof sizes erase to zero. Rank explicit data carried by the judgement instead
(source type, remaining projection list, or an explicit call-state field).

## Expensive termination contexts

Well-founded equation compilation can add large local assumptions containing
`invImage`/`InvImage`. Running `simp`, `simp_all`, `subst_vars`, or automation
while those assumptions remain may trigger enormous reductions and turn a
seconds-long proof into a minutes-long kernel check.

- Import `BorrowCheck.Tactics.Termination` and run
  `remove_invImage_assumptions` at the start of `decreasing_by` before any
  simplification.
- Clear other large recursion hypotheses before `simp_all` once a branch no
  longer needs them.
- If generated packed aliases still make the decrease inaccessible, replace
  equation-compiler recursion with an explicit strong induction on the actual
  decreasing source datum. Use the size induction for genuinely smaller
  source values and structural induction only for transparent wrappers whose
  source rank is unchanged.
- Time the containing file after the repair; termination proofs must elaborate
  in seconds, not minutes.

## Equality-premise judgements

This repository represents judgement rules with equality premises. After case
analysis, use those equalities explicitly when proving recursive decreases.
`subst_vars` plus `decreasing_tactic` often works for simple data.

For large mutually recursive theorems, Lean's equation compiler may pack calls
into a dependent `PSum` and expose aliases such as `v✝` instead of the
branch-local `v`. Before introducing manual well-founded recursion, verify that
the rank follows the data genuinely consumed by the recursive call. Correcting
the rank may avoid the need for `WellFounded.fix`.

For equality-premise indexed judgements, preserve a decreasing index explicitly:

```lean
(P₀ : Projs) (hP₀ : P = P₀)
```

Rank by `P₀`, use direct recursive `cases`, and pass the smaller index explicitly
(`Q`, `rfl`) in recursive calls. Avoid replacing the recursive call with an
induction hypothesis when that causes the equation compiler to replace `P₀`
with an inaccessible packed alias.

If mutual calls also vary another indexed result, preserve that result in the
same way (`τ₀`, `hτ₀ : τ = τ₀`). The exact Copy simulation required explicit
copies of both the projection list and accessed result type; direct recursive
`cases` then discharged termination with `subst_vars` and
`decreasing_tactic`.
