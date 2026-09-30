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

@[default_target]
lean_exe «borrowcheck» where
  root := `Main

/-- `lake exe bcdoc` generates the typst document(s) describing the BC rules from the
Lean mechanization. Registrations live beside declarations; the executable also
loads the small proof modules containing canonical presentation theorems. -/
@[default_target]
lean_exe «bcdoc» where
  root := `BorrowCheck.DocGen.Main
