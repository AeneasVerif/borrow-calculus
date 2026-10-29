import Lake
open Lake DSL

package «BorrowCheck» where
  version := v!"0.1.0"

-- Pinned to the tag matching `lean-toolchain`. A floating `master` can move to a
-- revision built for a different toolchain on any `lake update`.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.33.1"

@[default_target]
lean_lib «BorrowCheck» where
  globs := #[.one `BorrowCheck]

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

/-- The concrete syntax of BC crates (`crate X begin … end`), its printer, and their
regression tests (`BorrowCheck/BC/Syntax/Tests`). -/
@[default_target]
lean_lib «BCSyntax» where
  globs := #[.submodules `BorrowCheck.BC.Syntax]

/-- The borrow-checking tactics and their regression tests
(`BorrowCheck/BC/Tactics/Tests`). The checkers and their soundness theorems are
under `BorrowCheck/BC/Proofs/Tactics`. -/
@[default_target]
lean_lib «BCTactics» where
  globs := #[.submodules `BorrowCheck.BC.Tactics]

/-- The examples of `doc/BC/00-examples.typ`, ported as crates proved
well-formed and borrow-checking (`BorrowCheck/Examples/Sec<C>_<S>_<Section>/Ex<MM>_<Name>/`). -/
@[default_target]
lean_lib «Examples» where
  globs := #[.submodules `BorrowCheck.Examples]

/-- The rustc borrow-checking tests extracted by `scripts/extract-rustc-tests.py`
(`BorrowCheck/Tests/<Path>/`, following the folders of rustc). Not a default
target: its proofs are in progress. -/
lean_lib «Tests» where
  globs := #[.submodules `BorrowCheck.Tests]

@[default_target]
lean_exe «borrowcheck» where
  root := `Main

/-- `lake exe bcdoc` generates the typst document(s) describing the BC rules from the
Lean mechanization. Registrations live beside declarations; the executable also
loads the small proof modules containing canonical presentation theorems. -/
@[default_target]
lean_exe «bcdoc» where
  root := `BorrowCheck.DocGen.Main
