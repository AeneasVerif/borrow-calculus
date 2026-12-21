# The Borrow-Calculus

**THIS PROJECT DOES NOT ACCEPT CONTRIBUTIONS**.

This project contains the formal development of the Borrow-Calculus (BC).

Structure:
- `doc/` contains the reference documents detailing examples and rules for the
  type system of BC (`doc/BC/`), its operational semantics, that we call the "Pointer
  Language" (`doc/PL.typ`), and the intermediate languages used in the proofs.
  Running `make` from the top-level folder generates the corresponding PDFs
  (`doc/BC.pdf`, `doc/PL.pdf`, etc.).
- `extractor`: an experimental extractor from Rust to Lean based on Charon.
  This is not detailed nor claimed in the paper.
- `lean/`: the Lean development. Running `lake build` replays the proofs, provided
  an up-to-date version of Lean is installed.
  - `BorrowCheck/`: the formalized rules and the soundness proof.
    We detail the most important files and folders below:
    - `BC/`: the mechanized definitions of the type system.
    - `Examples/`: some tests manually ported to Lean, that include the `Invariant`
      example mentioned in the paper (§3.5).
    - `PL/`: the mechanized operational semantics.
    - `Tests/`: the result of running the experimental extractor.
    - `Sim.lean`: the theorem stating that borrow-checking implies memory safety.
  - `documents/`: typst documents extracted from the rules mechanized in Lean.
    The extractor from Lean to typst is not trusted: we use these
    documents only for quick, iterative reviews. When auditing the
    Lean development, we directly review the mechanized rules and
    theorem statements.
