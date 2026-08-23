.PHONY: main lean-doc lean-check lean-rust lean-rust-check lean-rust-mutate lean-citations lean-citations-refresh
main: BC.pdf BC-rules.pdf Proofs.pdf

%.pdf:
	typst compile doc/$*.typ

# Build the Borrow Calculus AND the transitivity `Scratch/` modules.
#
# `lake build BC` does not reach `Scratch/`, which is deliberately outside the
# shipped closure. That meant a broken `Scratch/` module was a standing test that
# *could not fail*: promoting a module out of `Scratch/` silently broke every
# `Scratch/` consumer and nothing reported it — which hid a `sorryAx` dependency
# in two theorems whose own docstrings claimed them proved.
#
# This is the acceptance check for a change to a shipped module. It matters most
# for changes to `GenChain.Reachable`: adding a constructor enlarges the relation
# and can falsify the *negative* reachability facts that only `Scratch/` states.
lean-check:
	cd lean && lake build BC
	cd lean && lake build Scratch

# Generate typst documents from the Lean mechanization, then compile them to PDF.
lean-doc:
	cd lean && lake exe bcdoc && typst compile --root .. documents/bc.typ documents/bc.pdf

# Regenerate `subtype-trans/src/lean_facts.rs` from the Lean mechanization:
# the constructor sets, structural-measure clauses, measure keys and dispatch arm
# orders the hand-written Rust model has to agree with.
lean-rust:
	cd lean && lake exe subtype-trans

# The enforcement half of `lean-rust`, for CI and for pre-commit use.
#
# Two gates, and both are needed. `subtype-trans --check` verifies that the committed
# facts still match Lean; the Rust test verifies that the *model* still matches
# the facts. A generator that is run but not compared, or compared but not run,
# is the "built but not wired" failure this project has hit repeatedly.
lean-rust-check:
	cd lean && lake exe subtype-trans --check
	cd subtype-trans && cargo test --test lean_facts

# Phantom-citation audit (RULE 71, citing-side form).
#
# A backticked declaration name in a comment reads as machine-checked. When a
# theorem is deleted, retracted, retired or renamed, the verdicts citing it are
# routinely NOT swept -- author-side "grep on delete" has failed here four times,
# across five files and four authors, and misdirected three lanes for hours.
# This checks from the CITING side instead, mechanically and without a build.
#
# It reports names that exist nowhere, skipping *obituaries* (lines that
# announce the name's own retirement -- correct usage), and flags the ones
# supporting a NEGATIVE or blocking verdict: those stop work, and both negative
# results this project has seen decay were of that kind.
#
# For a zero-false-positive run, first regenerate the authoritative declaration
# set from the Lean environment -- see the script's docstring.
lean-citations:
	python3 scripts/phantom_citations.py lean/BorrowCheck

# Regenerate `scripts/external-decls.txt.gz`, the committed declaration set.
#
# ⭐ The dump imports **Mathlib only** and no BorrowCheck module, so it can be
# refreshed even while the project tree is red, and it never goes stale against
# project edits -- project names come from the live sources on every run. It
# goes stale only when the Mathlib pin moves, which the script detects by
# comparing the revision recorded in the file against `lake-manifest.json` and
# then REFUSES TO RUN.
#
# ⚠ Run this when no other `lake` build is in flight (RULE 69): `lake env lean`
# shares `.lake/build` with concurrent builds and has been observed to leave a
# shared `.olean` deleted.
lean-citations-refresh:
	cd lean && lake env lean ../scripts/decl_dump.lean
	python3 scripts/phantom_citations.py \
	  --compact scripts/external-decls.txt scripts/external-decls.txt.gz
	rm -f scripts/external-decls.txt

# Mutation-test the cross-check itself.
#
# A check that has never failed is not known to work. One targeted mutation per
# assertion; a mutation that survives means the assertion it targets cannot be
# false. This already caught one vacuous assertion in `tests/lean_facts.rs`, so
# it is a standing target rather than a one-off.
lean-rust-mutate:
	cd subtype-trans && python3 mutants.py
