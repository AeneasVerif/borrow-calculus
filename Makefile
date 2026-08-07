.PHONY: main lean-doc
main: BC.pdf BC-rules.pdf Proofs.pdf

%.pdf:
	typst compile doc/$*.typ

# Generate typst documents from the Lean mechanization, then compile them to PDF.
lean-doc:
	cd lean && lake exe bcdoc && typst compile --root .. documents/bc.typ documents/bc.pdf
