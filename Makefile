.PHONY: main lean-doc check-doc lint lint-fix check
main: BC.pdf BC-rules.pdf LLBC.pdf LLBCA.pdf PL.pdf PL_sim.pdf

%.pdf:
	typst compile doc/$*.typ

# Generate typst documents from the Lean mechanization, then compile them to PDF.
lean-doc:
	cd lean && lake exe bcdoc && typst compile --root .. documents/bc.typ documents/bc.pdf

# Diff rule *names* between the generated document and the hand-written reference.
# The two documents legitimately differ in layout and prose, so only the set of
# `#nrule(name: [...])` labels is compared. Regenerates first, so the check never
# runs against a stale `lean/documents/bc.typ`.
check-doc: lean-doc
	python3 scripts/check-doc.py

# Repository hygiene: whitespace, development-process residue left in tracked
# files, forbidden proof constructs, and the reference describing the
# mechanization. `python3 scripts/check-nits.py --list` shows every check.
lint:
	python3 scripts/check-nits.py

# The same checks, applying the automatic fixes.
lint-fix:
	python3 scripts/check-nits.py --fix

# Everything that must hold before a change is considered done.
check: lint check-doc
	cd lean && lake build && lake build BorrowCheck.PL.Tests BorrowCheck.DocGen.Tests
