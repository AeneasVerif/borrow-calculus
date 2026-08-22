import Lake
open Lake DSL

package «BorrowCheck» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "master"

@[default_target]
lean_lib «BorrowCheck» where

/-- Convenience target: `lake build BC` builds only `BorrowCheck.BC` and its transitive
imports (the Borrow Calculus), avoiding a rebuild of the whole `BorrowCheck` library
(LLBC, LLBCA, ...). Not a default target, so a bare `lake build` still builds everything. -/
lean_lib «BC» where
  roots := #[`BorrowCheck.BC]

/-- Convenience target: `lake build LLBCA` builds only `BorrowCheck.LLBCA` and its transitive
imports (LLBC^α, including its proofs), avoiding a rebuild of the whole `BorrowCheck` library.
Not a default target, so a bare `lake build` still builds everything. -/
lean_lib «LLBCA» where
  roots := #[`BorrowCheck.LLBCA]

/-- Convenience target: `lake build Scratch` builds the transitivity `Scratch/` modules —
standing tests, counterexamples and prototypes that are deliberately **outside** the shipped
`BC` closure.

Because `lake build BC` does not reach them, a broken `Scratch/` module used to be a standing
test that *could not fail*: promoting a module out of `Scratch/` silently broke every
`Scratch/` consumer, and nothing reported it. That hid a `sorryAx` dependency in two theorems
whose own docstrings claimed them proved.

Acceptance for a change to a shipped module is `lake build BC` **and** `lake build Scratch`;
the repository `Makefile`'s `lean-check` target runs both. This is especially important for
any change to `GenChain.Reachable`, since adding a constructor can falsify the negative
reachability facts that only `Scratch/` states. -/
lean_lib «Scratch» where
  roots := #[`BorrowCheck.BC.Proofs.Transitivity.Scratch]

@[default_target]
lean_exe «borrowcheck» where
  root := `Main

/-- `lake exe bcdoc` generates the typst document(s) describing the BC rules from the
Lean mechanization. Registrations live beside declarations; the executable also
loads the small proof modules containing canonical presentation theorems. -/
@[default_target]
lean_exe «bcdoc» where
  root := `BorrowCheck.DocGen.Main

/-- `lake exe subtype-trans` generates `subtype-trans/src/lean_facts.rs`: the constructor
sets, structural-measure clauses, measure keys and dispatch arm orders that the
hand-written Rust model must agree with. Not a default target, so a bare `lake build`
does not pull the transitivity proof modules into the executable's build; run it via
the repository `Makefile`'s `lean-rust` target. -/
lean_exe «subtype-trans» where
  root := `BorrowCheck.RustGen.Main
