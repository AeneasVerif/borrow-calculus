# Repository Instructions

## Lean proofs

Never dispatch a sub-agent to develop, debug, complete, or modify Lean proofs.
Perform all Lean proof work directly in the main agent session, using the
`lean-lsp-mcp` tools for proof iteration.

Sub-agents may inspect or review Lean code when explicitly requested, but they
must not edit proof files or attempt to prove theorem obligations.
