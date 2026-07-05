import Lake
open Lake DSL

package «BorrowCheck» where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "master"

@[default_target]
lean_lib «BorrowCheck» where

@[default_target]
lean_exe «borrowcheck» where
  root := `Main
