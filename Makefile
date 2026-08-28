.PHONY: main lean-doc check-doc check
main: BC.pdf BC-rules.pdf Proofs.pdf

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

# Everything that must hold before a change is considered done.
check: check-doc
	cd lean && lake build
