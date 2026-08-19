# Repository Instructions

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
