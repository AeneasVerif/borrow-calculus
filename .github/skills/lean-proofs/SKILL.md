---
name: lean-proofs
description: Lean proof engineering workflows, termination strategies, and project proof conventions
---

# Lean Proof Engineering

## Sub-agents

You're allowed to use agents to do Lean proofs in this repo.
However:
- only do so when I allow it or instruct it explicitly
- use at most one agent at a time (we don't want several agents working on the
  proofs in parallel)
- always use the best possible agents (in the present case: GPT 5.6 Sol)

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

## Prefer explicit proof cases

Write maintained proofs with explicit, named `case` branches. In particular,
when an induction or recursor produces many constructor cases, spell out those
cases rather than broadcasting tactics across every goal.

Do not use `all_goals`, `any_goals`, or broad `<;>` tactic broadcasting in
maintained proofs. These forms obscure which rule each argument discharges,
make proof failures harder to localize, and can cause tactic-search explosions.
Small tactic sequences inside one explicit case are fine.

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
