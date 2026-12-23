# The Borrow-Calculus

**THIS REPOSITORY DOES NOT ACCEPT CONTRIBUTIONS**.

This repository contains the formal development of the paper [**Borrow Calculus: a Sound Type System for Fine-Grained Borrow Checking**](https://arxiv.org/abs/2612.35978).

You can:
- run `make` to generate the reference PDFs in `doc/`
- replay the Lean proofs with `cd lean && lake build`

Structure:
- `doc/` contains the reference documents detailing examples and rules for the
  type system of BC (`doc/BC/`), its operational semantics, that we call the "Pointer
  Language" (`doc/PL.typ`), and the intermediate languages used in the proofs.
  Running `make` from the top-level folder generates the corresponding PDFs
  (`doc/BC.pdf`, `doc/PL.pdf`, etc.).
  The reference for BC (`BC.pdf`) and PL (`PL.pdf`) is carefully maintained by humans, using agents only for typesetting. We consider the reference for the intermediate languages (LLBC^alpha, LLBC) to be a proof artifact; the latest version was written by AI agents.
- `extractor`: an experimental extractor from Rust to Lean based on Charon.
  We do not make any formal claims about this extractor, which is not mentioned in the paper.
- `lean/`: the Lean development. Running `lake build` replays the proofs, provided
  an up-to-date version of Lean is installed.
  - `BorrowCheck/`: the formalized rules and the soundness proof.
    - `BC/`, `BC.lean`: the mechanized definitions of the type system. The mechanization is AI generated, with careful auditing of the top-level definitions and rules.
	- `DocGen/`: an untrusted extractor from Lean to typst; we use these documents only for quick, iterative reviews, and to help agents compare the Lean mechanization with the typst reference. When auditing the Lean mechanization, we directly review the Lean files.
    - `Examples/`: some tests manually ported to Lean, that include examples from the paper such as the mutable iterator example (§2, `Sec01_24_MutableIterator/Ex35_MutIterNext`), the `Invariant` example (§3.5, `Sec01_17_LifetimeResurrection/Ex32_InvariantJoin`), and the `reborrow` function from the self-referential example (§3.7, `Sec01_21_SelfReferential/Ex34_SelfRefNewReborrow`).
	- `LLBC/`,`LLBC.lean`: one of the intermediate languages used in the proofs; maintained by AI agents (not audited).
	- `LLBCA/`, `LLBCA.lean`: one of the intermediate languages used in the proofs; maintained by AI agents (not audited).
    - `PL/`, `PL.lean`: the mechanized operational semantics. The mechanization is AI generated, with careful auditing of the top-level definitions and rules.
	- `Sim/`: main simulation theorems; maintained by AI agents (not audited).
    - `Sim.lean`: the theorem stating that borrow-checking implies memory safety; carefully audited by humans.
    - `Tests/`: the result of running the experimental extractor from Rust to Lean.
  - `documents/`: typst documents extracted from the rules mechanized in Lean.
    The extractor from Lean to typst is not trusted: we use these
    documents only for quick, iterative reviews. When auditing the
    Lean development, we directly review the mechanized rules and
    theorem statements.
