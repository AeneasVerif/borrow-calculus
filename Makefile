.PHONY: main lean-doc lean-rust lean-rust-check lean-rust-mutate
main: BC.pdf BC-rules.pdf Proofs.pdf

%.pdf:
	typst compile doc/$*.typ

# Generate typst documents from the Lean mechanization, then compile them to PDF.
lean-doc:
	cd lean && lake exe bcdoc && typst compile --root .. documents/bc.typ documents/bc.pdf

# Regenerate `reports/genchain-rs/src/lean_facts.rs` from the Lean mechanization:
# the constructor sets, structural-measure clauses, measure keys and dispatch arm
# orders the hand-written Rust model has to agree with.
lean-rust:
	cd lean && lake exe bcrust

# The enforcement half of `lean-rust`, for CI and for pre-commit use.
#
# Two gates, and both are needed. `bcrust --check` verifies that the committed
# facts still match Lean; the Rust test verifies that the *model* still matches
# the facts. A generator that is run but not compared, or compared but not run,
# is the "built but not wired" failure this project has hit repeatedly.
lean-rust-check:
	cd lean && lake exe bcrust --check
	cd reports/genchain-rs && cargo test --test lean_facts

# Mutation-test the cross-check itself.
#
# A check that has never failed is not known to work. One targeted mutation per
# assertion; a mutation that survives means the assertion it targets cannot be
# false. This already caught one vacuous assertion in `tests/lean_facts.rs`, so
# it is a standing target rather than a one-off.
lean-rust-mutate:
	cd reports/genchain-rs && python3 mutants.py
