.PHONY: main
main: BC.pdf BC-rules.pdf Proofs.pdf

%.pdf:
	typst compile doc/$*.typ
