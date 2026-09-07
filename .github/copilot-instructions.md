# Repository Instructions

## Changes that require the user's approval

The following are **owner decisions**. Never make them on your own initiative,
and never make them silently as a side effect of some other task. Propose the
change, explain why you believe it is needed, and **wait for explicit approval**:

- changing the **statement of a top-level theorem** — its conclusion, or its
  hypotheses, including adding a hypothesis, strengthening one, or dropping one;
- changing a **rule**: any inference rule, judgement, grammar production, or
  other formal definition, in the reference or in the Lean;
- changing an **invariant**: any simulation, reorganization, or well-formedness
  invariant, in the reference or in the Lean, including adding a conjunct to one.

This applies even when the change looks small, obviously correct, or purely
mechanical, and even when it is the only way you can see to close a proof.

If a proof cannot be closed without one of these changes, do **not** make the
change. Leave a `sorry` with a comment naming precisely what is missing and why,
tell the user, and move on. A documented `sorry` is always preferable to a
silently weakened theorem, a silently strengthened hypothesis, or an invariant
quietly adjusted to fit a proof.

Sub-agents inherit this rule; say so explicitly in every prompt that could lead
one to touch a statement, a rule, or an invariant.

## Lean proofs

Never dispatch a sub-agent to develop, debug, complete, or modify Lean proofs
**unless the user has explicitly allowed it**. By default, perform all Lean proof
work directly in the main agent session, using the `lean-lsp-mcp` tools for proof
iteration.

Sub-agents may always inspect or review Lean code when explicitly requested, but
without that explicit permission they must not edit proof files or attempt to
prove theorem obligations.

When the user has allowed it, dispatch **one proof sub-agent at a time** — never
two in parallel, since they would collide on the same modules.
