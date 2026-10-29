.PHONY: main lean-doc check-doc lint lint-fix check setup-charon extractor test-extractor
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

# The Rust extractor (`extractor/`). `setup-charon` clones and builds the Charon
# commit pinned in `extractor/charon-pin` into `extractor/charon`.
CHARON_PIN := $(shell grep -v '^\#' extractor/charon-pin)

setup-charon:
	if [ ! -d extractor/charon ]; then git clone https://github.com/AeneasVerif/charon.git extractor/charon; fi
	cd extractor/charon && git fetch -q && git checkout -q $(CHARON_PIN) && git submodule update -q --init --recursive
	cd extractor/charon/charon && cargo build --release

extractor:
	cd extractor && cargo build --release

# The golden tests of the extractor, whose expected outputs must elaborate.
test-extractor: extractor
	cd extractor && cargo test --release
	cd lean && for f in ../extractor/tests/golden/*.lean; do lake env lean $$f || exit 1; done
