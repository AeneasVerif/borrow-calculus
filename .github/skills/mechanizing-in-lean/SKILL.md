---
name: mechanizing-in-lean
description: Use for borrow-calculus Lean definitions/proofs, formal reference edits, DocGen or generated-document changes, PDF regeneration, rule explanations, Typst-to-Lean notation mapping, and the BC crate syntax, borrow-checking tactics and ported examples
---

# Mechanizing in Lean — Style Conventions

## Explicit proof cases

Prefer explicit, named `case` branches for inductions and recursors, especially
for large formal judgements. Do not use `all_goals`, `any_goals`, or broad `<;>`
tactic broadcasting in maintained proofs. Constructor-by-constructor proofs are
longer but make the correspondence with reference rules visible, localize
failures, and avoid automation explosions.

Exception: `decreasing_by` termination proofs may use `all_goals` and tactic
chaining for mechanically identical decrease obligations. This exception does
not apply to the semantic proof body; generated `invImage` assumptions must be
removed before broad simplification.

## Inductive Judgements
When defining inductive judgements (Props) in Lean, **avoid dependently typed indices**. Instead, use parameters with equality premises.

Apply this convention to all inductive judgements: compatibility, access, read, write, subtyping, lifetime judgements, etc. across BC, LLBC, and LLBC^α.

### Bad (dependent indices)
```lean
inductive Compat : Value → Value → Prop where
  | lit :
      Compat (.lit l) (.lit l)
```

### Good (parameters + equality premises)
```lean
inductive Compat (v₀ v₁ : Value) : Prop where
  | lit :
      v₀ = .lit l →
      v₁ = .lit l →
      Compat v₀ v₁
```

This avoids dependent elimination issues in Lean 4 and makes case analysis simpler.

### Uniform arguments are parameters

An argument that every constructor uses uniformly (the same variable in every
conclusion and in every recursive premise) is declared as a parameter of the
inductive, not as an index:

```lean
inductive Copyable (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop where ...
```

not `inductive Copyable (D : DeclCtx) : TyVarCtx → Value → Prop`. Only
arguments that some constructor changes (e.g. the lifetime context of a rule
that kills a lifetime in its premise) stay indices. Lean only accepts a leading
run of arguments as parameters: a uniform argument that comes after an index
(e.g. the result of `Read`) stays an index; do not reorder the arguments of a
judgement to make it a parameter.

### Finite sequences

When a rule of the reference uses a finite sequence (`Ω_0, …, Ω_n`,
`υ_0, …, υ_(n-1)`), mechanize it with a `List` (with length premises) or a
`Vector`/`Vec` when the length is part of the rule, never with a total function
`Nat → X`. When a function is the natural encoding (e.g. a continuation),
prefer a partial function.

### Index proofs by `grind`

Proofs about indices (bounds of `xs[i]`, lengths) are discharged by `grind`
(the default `get_elem_tactic` is `grind`, see `BC/Ty.lean`); avoid explicit
index proofs such as `xs[i]'(by simp …; omega)`, in definitions and in proofs.
The definitions are *not* shaped to make these `grind` calls succeed: the
criterion for a definition is its closeness to the reference. Instead, annotate
definitions and lemmas with `grind` attributes (e.g. `@[grind =]` on the
definition whose length `grind` needs to see, `@[grind]` lemmas) so that the
default `grind` goes through. Lemmas whose only purpose is to let the proof
obligations of the definitions go through (index bounds, `by grind` fields of
structures) may live in the definition layer, next to the definitions that
need them (owner-approved exception to "Separate definitions from proofs").

### Docstrings of constructors

Every constructor of an inductive that mechanizes reference rules has a
docstring that at least names the corresponding reference rule, e.g.
`/-- End-Literal -/`.

## Separate definitions from proofs

Except for the import-only `Proofs.lean` aggregator, files directly under
`lean/BorrowCheck/BC/`, `lean/BorrowCheck/LLBC/`, and
`lean/BorrowCheck/LLBCA/` form the definition layer. They may contain imports,
data and judgement declarations, functions and predicates, notation,
formatting definitions, and executable non-proof instances.

Definition-layer files must not contain `theorem`, `lemma`, `example`,
`axiom`, `constant`, or proof-valued `def`, `abbrev`, `opaque`, or `instance`
declarations. Put axioms and constants only under the corresponding
`Proofs/Axioms/` subtree. Classify declarations using their fully elaborated
complete type: a declaration is proof-valued when that complete type has sort
`Prop`, such as `def h (x) : P x`; it must live under the corresponding
`Proofs/` subtree. A predicate or judgement such as `def P : α → Prop` is
definition-valued because its complete type has a higher sort even though its
final codomain is `Prop`, and may remain. Non-proof-valued helpers used
exclusively to state or prove theorems also belong under `Proofs/`.

Put every theorem and proof helper under the corresponding `Proofs/`
subdirectory. For example, `BC/Subtyping.lean` defines BC subtyping, while
theorems about it belong under `BC/Proofs/`; LLBCα shared-subtyping theorems
belong under `LLBCA/Proofs/`, not in a top-level language file. For a
non-private moved declaration, preserve the original namespace and fully
qualified declaration name unless the user explicitly approves a rename;
private declarations follow the private-move rule below.

The dependency direction is strict: definition-layer files must have no direct
or transitive dependency on
`BorrowCheck.BC.Proofs`, `BorrowCheck.BC.Proofs.*`,
`BorrowCheck.LLBC.Proofs`, `BorrowCheck.LLBC.Proofs.*`,
`BorrowCheck.LLBCA.Proofs`, or `BorrowCheck.LLBCA.Proofs.*`, regardless of
the definition file's language. Do not import a root or convenience aggregator
that re-exports any of these proof modules. Audit the transitive import closure,
not only explicit import lines. Proof files may import definition files and
other proof files. The only direct-file exception is the import-only
`Proofs.lean` aggregator itself.

When auditing this rule, inspect every direct `.lean` child of the three
language directories. Files whose names end in `Format.lean` are the explicit
exception: they may keep notation-oriented constructor theorem helpers next to
the formatting definitions they support. This exception applies only to
helpers whose purpose is constructing or displaying formatted syntax; general
semantic theorems still belong under `Proofs/`.

`BC/Termination.lean` is a second, owner-approved exception: it defines the
termination measure `Value.size` and the lemmas (e.g. "opening a binder
preserves the size") that the well-founded definitions of the definition layer
need in their `decreasing_by` proofs. Only termination lemmas go there.

For every moved non-private named declaration, preserve its exact namespace
and identifier unless the user explicitly approves a rename. A moved private
declaration must remain private, retain its source identifier, and have every
caller either co-moved into the destination module or explicitly rewritten.
Move every anonymous `example` declaration under the corresponding
`Proofs/Tests/` subtree by default. Exception: the regression tests of the
crate syntax and of the borrow-checking tactics live in `BC/Syntax/Tests/` and
`BC/Tactics/Tests/` (see "Crates, examples and tests" in the
`mechanizing-in-lean` skill).

## Syntactic correspondence with the reference

The Lean mechanization of a rule, judgement or definition must match the
reference *syntactically*, not only semantically. Each premise in the reference
corresponds to one premise in Lean, stated with the same notion, in the same
form and the same orientation, and vice versa. Semantic equivalence is not
enough.

- Do not replace a reference premise by an equivalent formulation in Lean,
  or the other way around. If the reference writes `|β⃗| = n` and
  `{β⃗} ∩ L = ∅`, Lean writes `βs.length = n` and a disjointness premise; it
  must not use `βs.Nodup` or `∀ β ∈ βs, β ∉ L` instead. If Lean needs
  `βs.Nodup`, the reference must say "pairwise distinct" (or the equivalent
  notation) too.
- State the Lean premises in the same order as the reference premises (reading
  the reference rule left to right, top to bottom). When the reference reorders
  premises, reorder the Lean ones too. Lean-only artefacts (equality premises
  for indices, `hlen`) go next to the premise they support.
- Do not split, merge, or strengthen/weaken premises in only one of the two.
  If Lean forces a split (e.g. a positivity restriction), say so in the
  docstring of the constructor.
- Do not add useless variable equalities (e.g. a premise `τ = τ_fn` with `τ`
  in the conclusion): use `τ_fn` directly in the conclusion.
- Index bounds, quantifiers and length equalities are explicit **in the
  reference too**: if Lean needs `i < T_d.typeVars.length` or
  `τs.length = τs'.length`, the reference writes `i < |…|` / `|τ⃗| = |τ⃗'|`, and
  every index has its quantifier. The *bound* of a quantifier is left
  implicit when the quantified index is the index of a vector `τ⃗_i` that
  occurs in the same rule or definition (e.g. `∀ i. τ_i ≤ τ'_i` with `(τ⃗_i)`
  in the conclusion: `i` ranges over the indices of `τ⃗_i`). Otherwise the
  bound is explicit: e.g. `∀ i < n` when the rule writes the sequence
  `(op_0, …, op_(n-1))` with environments `Ω_i` / `Ω_(i+1)`, `∀ k < |T_d.C_n.fields|`
  when `k` ranges over the fields of a declaration, `i < |τ⃗_i|` when `i` is not
  bound by a quantifier (e.g. a projected field index).
- Length equalities that share a vector are grouped into one chain, e.g.
  `|τ⃗_k| = |τ⃗'_k| = |τ⃗''_k|` rather than `|τ⃗_k| = |τ⃗''_k|` and
  `|τ⃗_k| = |τ⃗'_k|`, or `|τ⃗_j| = |τ⃗'_j| = |T_d.typeVars|`. In Lean, a chain
  `a = b = c` is mechanized as adjacent premises `a = b` and `b = c`, in the
  order of the chain.
- Substitutions are named as in the reference: when the reference writes
  `σ = {…}` and `σ(T_d.C_n.fields[k])`, Lean defines the substitution `σ` (a
  `Subst`) and applies it, rather than an ad-hoc helper computing the
  substituted fields.
- Do not encode a premise differently in Lean (e.g. cofinite quantification
  `∀ βs ∉ L` against an existential "fresh" premise in the reference).
- Lean-only artefacts are limited to what Lean forces: equality premises
  replacing dependent indices (see "Inductive Judgements"), explicit length
  hypotheses needed for indexing (`hlen`), and coercions. Mention any other
  unavoidable difference in a comment next to the Lean declaration and in the
  reference.
- This applies to every definition that appears in the reference (judgements,
  predicates, functions such as `endable`, `strong_endable`, `well_formed`,
  `all_valid`, …): the Lean must match it exactly, clause by clause.
- **Cases undefined in the reference → use an inductive.** The typical source is
  a definition by matching on a type whose reference clauses do not cover every
  Lean value: outside the explicitly listed exceptions of the ⚠ Convention in
  `doc/BC/01-grammar.typ`, `α`, `β`, `α^?`, … designate *free* lifetimes, so a
  clause such as `endable(&α^? mut (τ_p | τ_c)) ::= …` says nothing about a
  borrow carrying a bound lifetime. Do not mechanize such a definition as a Lean
  function or recursive predicate matching over the full Lean type: it has to
  decide something on the undefined cases (e.g. an extra `closed(α^?)`
  conjunct, or treating a bound lifetime as `∅`), which either shows up as a
  premise absent from the reference or silently changes the meaning. Use an
  inductive judgement instead, with one constructor per reference clause (one
  per disjunct of a disjunction, no constructor for `false` clauses), whose
  metavariables have the restricted type (`Lifetime` / `Option Lifetime`,
  coerced into `Value`), so the undefined cases are simply not derivable.
  (Technical consequence only: a clause `if c then A else B` whose branches
  mention the judgement itself cannot stay an `if` in a constructor premise, as
  Lean rejects the nested occurrence; split it into one constructor with premise
  `c` and one with `¬ c`, as in `has_dead_borrow` and `strong_endable`; the
  `then` constructor comes before the `else` constructor.)
  Register the inductive with `@[rules]`, `@[docRule]` and
  `DocGen/Sections.lean`, and record its generated rule names in
  `scripts/check-doc-allow.txt` when the reference states it as equations.

When a mismatch is found, choose one formulation and update both sides (a rule
change on either side follows "Reference-first rule changes" and the owner's
approval policy).

## Order follows the reference

Whenever possible, the Lean follows the order of the reference:

- the constructors of an inductive follow the order of the rules (or grammar
  productions, or clauses) in the reference (e.g. `Copyable-Literal` before
  `Copyable-Var`);
- the fields of a structure follow the order of the reference (e.g.
  the lifetime constraints of a type declaration precede its `Move` clause);
- the conjuncts of a definition follow the order of the reference conditions
  (e.g. the well-formedness conditions of type and function declarations);
- the premises of a rule follow the order of the reference premises (see
  above);
- the definitions inside a file, and the files, follow the order in which the
  reference introduces them; auxiliary definitions (e.g.
  `TypeDecl.tyVarCtx`) come before the definitions that use them, at the top
  of the file, not in the middle of unrelated definitions.

When the reference order is not the natural one, change the order in the
reference (with the owner's approval) rather than diverging silently.

The reference itself uses one order for the borrow and loan cases of every
judgement, rule set and definition by cases: borrows before loans, and within
borrows (resp. loans) mutable before shared before reserved; variants of a rule
(`-Dead`, `-Live`, `-Activate`, …) stay next to it, and groups of special rules
(e.g. the `-Dead-Left`/`-Right` subtyping rules) follow the same order
internally. The grammar of types is the exception: there each loan sits just
below the corresponding borrow (and the Lean type constructors follow the
grammar).

## Rule names

Lean names (judgements, constructors, functions, predicates) match the
reference names as closely as possible; when the reference name changes, the
Lean name changes too. Lean judgement and constructor names must stay close to
the corresponding reference names across BC, LLBC, and LLBCα. Follow Lean naming conventions:
use the judgement namespace for the rule prefix and lower camel case for
constructors. Established abbreviations such as `mut` for `Mutable` and `res`
for `Reserved` are fine, but retain distinguishing suffixes such as `End` and
`BreakCycle`.

The `docRule` strings provide the exact reference spelling for generated
documents because Lean naming conventions do not match the reference's
capitalization and hyphenation. They are not a substitute for keeping the
underlying Lean identifiers aligned.

For example, for `Reorg-CyclicReservedBorrow-BreakCycle`, do not keep:

```lean
attribute [docRule "CyclicReservedBorrow-BreakCycle"] Reorg.cyclicResBorrow
```

Rename the constructor and register it as:

```lean
attribute [docRule "CyclicReservedBorrow-BreakCycle"] Reorg.cyclicResBorrowBreakCycle
```

When applying an approved reference rule rename, update the corresponding
Lean declaration, all its callers and proof case labels, and its `docRule`
registration; then regenerate the affected documents. Scope the rename to
that judgement: similarly named value constructors and rules of other
judgements or languages must not be renamed incidentally.

## Variable names

Do not use combining characters (e.g. U+20D7 `⃗`, U+0304 `̄`) in Lean comments
and docstrings: editors render them as placeholder boxes.

Pay attention to follow the reference closely when naming variables.

If the reference uses a spelled-out Typst Greek name, use the corresponding
Greek identifier in Lean (for example, Typst `$Omega$` maps to Lean `Ω`, and
Typst `$tau$` maps to Lean `τ`). Apply the standard case-preserving Unicode
mapping to other Greek names (`Gamma` → `Γ`, `alpha` → `α`, `beta` → `β`,
etc.).

Exception: Typst `Pi` maps to Lean `Pi`, not `Π`, because `Π` is Lean syntax
and the repository deliberately uses `Pi` for path lists.

Typst `ell` maps to Lean `ℓ`.

Translate identifier decorations when they are part of the variable name
(`tau_0` → `τ₀`, `tau'_c` → `τ'_c`). Do not mechanically encode semantic
notation as an identifier: for example, `$v^?$` denotes an optional value, so
use the repository's established `Option Value` variable naming rather than a
literal superscripted Lean identifier. Search nearby definitions for the
established name before introducing one.

If an identifier in the reference uses a superscript or subscript decoration
(e.g., `$tau_c$`), the Lean identifier should use the corresponding
decoration. If it does not, do not add one. The subscript must match exactly:
if the reference uses `$tau_c$` or `$tau_"c"$`, use `τ_c` in Lean, not
`τ_cur`. This rule does not apply to semantic notation such as `$v^?$`.

Pay attention to the position of ticks (i.e., the ' symbol): it is better to put it before
the subscript (this is valid for the Lean and the typst): `$tau'_c$` rather than
`$tau_c'$` (otherwise the tick is added to the subscript, not to the `tau`).

## Indexed vectors in the reference

This applies to every Typst reference file (`doc/BC/`, `doc/Proofs/`,
`doc/PL.typ`, `doc/helpers.typ` examples). When a rule, definition or equation
block refers to the elements of a vector through an index (e.g. `$tau_k$`,
`$forall k.$`, `$upsilon_k$`), the vector notation in that same rule,
definition or block must carry the same index: write `#ov($tau_k$)`, not
`#ov($tau$)`. Keep decorations consistent too: the elements `$tau'_k$` go with
`#ov($tau'_k$)`, and the elements `$alpha^?_i$` with `#ov($alpha^?_i$)`.

Bad:
```typst
$forall k. quad #jcompat($cal(D)$, $tau_k$, $tau'_k$)$,
$jcompat(cal(D), #tfnptr($#ov($tau$)$, $tau$), #tfnptr($#ov($tau'$)$, $tau'$))$
```

Good:
```typst
$forall k. quad #jcompat($cal(D)$, $tau_k$, $tau'_k$)$,
$jcompat(cal(D), #tfnptr($#ov($tau_k$)$, $tau$), #tfnptr($#ov($tau'_k$)$, $tau'$))$
```

A vector whose elements are never referred to individually in the rule,
definition or block may keep the undecorated form `#ov($tau$)`. When writing or
reviewing reference changes, check every `#ov(...)` against the indexed
occurrences in the same rule, definition or block.

## Minimal prose in the reference

Always keep prose edits to the reference to a minimum. This applies to every
Typst reference file (`doc/BC/`, `doc/Proofs/`, `doc/PL.typ`), to every kind of
edit (rule changes, notation changes, fixes, cleanups), and to sub-agents and
reviewers.

- Change the formal content (rules, judgements, definitions, invariants,
  notation) and only the prose that the change makes wrong or stale.
- New prose for a change is at most one short sentence of motivation per rule
  or definition. Do not add rationale paragraphs, design history, proof
  sketches, alternatives considered, or new examples unless the user explicitly
  asks for them.
- Put rationale, investigations, counterexamples and design discussions in
  reports (`reports/`), not in the reference.
- Do not rephrase, expand or restructure existing prose that the change does
  not invalidate.
- Reviewers of reference changes must flag any prose that exceeds these limits.

## Reference-first rule changes

**Always start with the reference. This is the first step, every time, without
exception** — including when the user proposes a concrete rule in their message,
when the change looks small or purely mechanical, when the Lean change is
"obvious", and when you are already mid-task with edits in flight. Never open a
Lean definition file to change a rule before the corresponding reference edit
exists on disk.

The mandatory order is:

**reference → Lean rules → *stop and get review* → proofs.**

Never touch proofs in the same stretch of work as a rule change. After the
reference and the Lean rules agree, present them for review and wait. A broken
build is the *expected* state at that review point: do not "fix the proofs
first" to keep the build green, and do not repair proof fallout (including
mechanical fallout such as threading a new parameter through signatures) until
the rules have been reviewed. If you notice mid-flight that you changed Lean
before the reference, stop immediately, write the reference, re-check that the
Lean rules match it, and only then resume.

When changing a judgement, inference rule, invariant, grammar production, or
other formal definition:

1. Select the canonical source using the policy under "Explain formal rules
   using the reference," and update that source first, following "Minimal
   prose in the reference".
2. Check that the reference renders correctly from the repository root:
   - run `make main` to regenerate and retain `doc/BC.pdf`,
     `doc/BC-rules.pdf`, `doc/LLBC.pdf`, and `doc/LLBCA.pdf`;
   Aggregate rendering is mandatory because some leaf files depend on labels
   defined by their aggregate. Do not rely on direct leaf compilation.
3. Dispatch the required independent documentation reviewer, fix all findings,
   rerender the aggregate documents after every fix, and repeat review after
   non-trivial fixes. Do not proceed until the latest edited reference both
   renders and passes review.
4. Only then update the Lean mechanization to match the reviewed reference.
   Dispatch an independent reviewer for the *Lean* change too, whose task is to
   check that the mechanization is faithful to the reference: rule-by-rule
   premises and conclusions, *syntactic* correspondence of each premise
   (see "Syntactic correspondence with the reference"; semantically
   equivalent reformulations are findings), orientation of each premise,
   complete and
   consistent parameter threading, project conventions, DocGen annotations
   (`@[rules]`, `@[typst]` argument-list arity, `@[docRule]`,
   `DocGen/Sections.lean`), and any other declaration in the definition layer
   that mirrors the changed rules. Fix all findings and re-review after
   non-trivial fixes. "Get the rules reviewed" means *both* reviews: one for
   the reference and one for the Lean mechanization.
5. Run `make lean-doc` whenever a changed declaration:
   - is a judgement marked `@[rules]` or `@[rules_ext]`;
   - is a constructor of such a judgement;
   - participates in a generated figure, section, or mapping; or
   - is referenced by `lean/BorrowCheck/DocGen/Sections.lean`.
   Search the declaration's defining module for `@[rules]`, `@[rules_ext]`,
   `@[docRule]`, and `@[typst]` annotations (including same-file external
   `attribute [...]` registrations, which Lean requires for constructors)
   before deciding regeneration is unnecessary.
   Whenever either an inductive or any affecting `rules`, `rules_ext`, or
   `docRule` registration changes, compare the inductive's complete constructor
   set against the applicable declaration or external
   `@[docRule]`/`attribute [docRule ...]` registrations; add or update
   registrations for every constructor that should render.
   Enforce a bijection: every non-extension `@[rules]` judgement has exactly
   one registration and exactly one `documentSections` entry. Every
   `@[rules_ext Target]` source has exactly one target registration and no
   direct `documentSections` entry. Document and review any intentional
   exclusion.
6. Also run `make lean-doc` after changes to any documentation generator,
   registration, helper, or build input, including files under
   `lean/BorrowCheck/DocGen/`, `lean/documents/`, `lean/lakefile.lean`, and the
   repository `Makefile`.
7. Run `make main` after changes to any transitive Typst input of
   `doc/BC.typ`, `doc/BC-rules.typ`, `doc/LLBC.typ`, or `doc/LLBCA.typ`
   (authoritative or non-authoritative), to the aggregate files themselves, to
   `doc/helpers.typ`, or to the corresponding `Makefile` targets.

Generation must complete without unmapped-constant warnings or `?…?`
placeholders in generated Typst. Inspect tracked and untracked generated-file
status. Generated files remain non-canonical; they must mirror the canonical
source and Lean annotations rather than define new rules. Retain all generated
PDFs, including `doc/BC.pdf`, `doc/BC-rules.pdf`, `doc/LLBC.pdf`,
`doc/LLBCA.pdf`, and `lean/documents/bc.pdf`; they are required review
artifacts.

Do not introduce a rule or invariant change in Lean before documenting it in
the reference.

8. Only after the reference and the Lean rules have been reviewed and accepted,
   update the proofs. Treat "the rules changed" and "the proofs were repaired"
   as two separate, separately reviewable units of work.

## Explain formal rules using the reference

When explaining a judgement, inference rule, invariant, theorem, or formal
definition that appears in the reference:

- Use these canonical formal sources:
  - BC: the directly defining leaf file under `doc/BC/` for the relevant
    judgement (not the aggregators `doc/BC.typ` or `doc/BC-rules.typ`);
  - LLBC: `doc/Proofs/llbc.typ`;
  - LLBCα: `doc/Proofs/llbca.typ`;
- Exclude `doc/draft/`, `doc/TODO.typ`, files whose names contain
  `deprecated`, question files, generated documents, and PDFs. Within a
  canonical source, named formal rules and definitions are authoritative;
  prose, sections, or blocks explicitly marked TODO, question, warning,
  proposal, obsolete, or deprecated are not. Comments, commented-out blocks,
  and any other non-rendered Typst content are also not authoritative.
- use the reference's rule, judgement, and predicate names throughout the
  explanation, including explanations of semantic gaps, proof failures, and
  review findings. For example, say `PlaceProj-Base`, not `BC.Access.base`;
- use the reference's mathematical notation and variable names. In user-facing
  prose and examples, render mathematical notation directly with Unicode and
  plain text rather than copying Typst source syntax or helper calls. For
  example, write `∉` rather than `in.not`, and
  `SB ℓ P α τ` rather than `#kw("SB") ell P alpha tau`;
- ASCII `_` and `^` are allowed for subscripts and superscripts because Unicode
  subscript and superscript rendering is unreliable. For example, write
  `τ_b` and `⊑^&`;
- cite the relevant reference file and the exact applicable rule, judgement,
  predicate, invariant, theorem, or definition name/heading. For an unnamed
  statement, cite the nearest named section heading and quote its opening
  mathematical phrase;
- do not lead with Lean constructor names, field projections, tuple indices,
  or implementation-specific encodings.

Lean names may be mentioned only when needed to locate the mechanization
corresponding to the reference statement. Introduce them after the reference
name and qualify them explicitly as Lean names; never substitute them for the
reference names in the explanation.

## Crates, examples and tests

These rules apply to the BC concrete syntax (`lean/BorrowCheck/BC/Syntax/`), the
borrow-checking tactics (`lean/BorrowCheck/BC/Tactics/`, lemmas under
`lean/BorrowCheck/BC/Proofs/Tactics/`) and the ported examples
(`lean/BorrowCheck/Examples/`).

**Trusted code.** `BC/Syntax/Grammar.lean` and `BC/Syntax/Elab.lean` are part of
the TCB: keep them a direct syntax-to-constructor translation, keep the mapping
table in the header of `Elab.lean` in sync with the code, and get every change
reviewed. Everything else (term-level syntax `BC/Syntax/Term.lean`, printer
`Delab.lean`, tactics) is untrusted: the kernel checks its proofs.

**Test locations.**
- `BC/Syntax/Tests/` and `BC/Tactics/Tests/` hold regression tests. They are
  built by the default targets (lake libraries `BCSyntax` and `BCTactics`) and
  committed. Add a test there for every new syntax construct, elaborator error
  and tactic feature.
- `*/Proofs/Tests/` hold counterexamples: not imported by any aggregator and
  never committed (owner policy).

**Crate layout in Lean files.** In every `crate X begin … end` block:
- separate consecutive items (`enum`, `struct`, `fn`, `external …`, including
  their attributes) by one blank line;
- in a function body, put one blank line between the `let` declarations of the
  locals and the first statement;
- write a Rust `assert!(e)` as the evaluation of `e` into a `bool` local
  followed by `assert_abort!(b);` (BC aborts where Rust panics); never as
  `if b { } else { abort; }`.

**Clauses.** The crate syntax has no default clauses: a type declaration is
moveable (resp. copyable) only with a clause `has Move if T: Move and …` (resp.
`has Copy if T: Copy and …`; `has Move` alone: unconditionally), written after
the `where` clause; its parameters have only the bounds written
(`+T: Forget + Call`), and a function type parameter has only the bounds
written (`T: Move + Copy + Forget`). Lifetime constraints are written
`'b <= 'a`. Write the clauses explicitly in every crate. Declarations translated
from Rust (extractor output) spell out Rust's implicit clauses: every ADT
`has Move if T: Move and …` (all its type parameters), every type parameter is
`Forget + Call` (types) or `Move + Forget` (functions), also at contravariant
parameters; `Copy` only from a Rust `T: Copy` bound or `#[derive(Copy)]`
(written `has Copy if T: Copy and …`).

**Examples.** Each example of `doc/BC/00-examples.typ` that is ported lives in
`lean/BorrowCheck/Examples/Sec<C>_<S>_<Section>/Ex<MM>_<Name>/` (lake library
`Examples`, default target): one folder per section of the document, `<C>_<S>`
being its number `C.S` in the rendered reference (two digits each, e.g.
`Sec01_03_MutableReborrows` for section 1.3), and `<MM>` numbering the examples
globally in the order the document introduces them (e.g. `Ex01_MutReborrow`;
renumber when examples are added or removed). Below, `<Name>` stands for
`Sec<C>_<S>_<Section>.Ex<MM>_<Name>`.
- `Crate.lean`: only the crate `crate BorrowCheck.Examples.<Name> begin … end`,
  importing only `BorrowCheck.BC.Syntax.Elab`, with a header comment naming the
  section of `doc/BC/00-examples.typ` it ports;
- `Proofs.lean`: `theorem wellFormed' : decls.WellFormed` and
  `theorem borrowChecks' : decls.BorrowChecks` in namespace
  `BorrowCheck.Examples.<Name>`, proved with the tactics, with short comments on
  the BC steps (lifetimes created, constrained, ended);
- `BorrowChecks.lean`: `wellFormed` and `borrowChecks` restated by reference to
  `Proofs.lean`, followed by `#guard_msgs (whitespace := lax) in #print axioms
  wellFormed` and the same for `borrowChecks`, whose expected messages list
  exactly what `#print axioms` prints.
Only port programs that borrow-check. A program that BC rejects is not ported
(no well-formedness-only example), unless `¬ decls.BorrowChecks` is proved.

**Extracted rustc tests.** `scripts/extract-rustc-tests.py` extracts, with the
Rust extractor `extractor/` (`make setup-charon extractor`; mapping table in
`extractor/src/translate.rs`, error codes in `extractor/src/errors.rs`), the
tests of rustc's `tests/ui/borrowck` and `tests/ui/nll` that one of rustc's
borrow-checkers accepts into `lean/BorrowCheck/Tests/<Path>/` (`<Path>`
following the folders of rustc, e.g. `Nll/Polonius/Issue123`; lake library
`Tests`, default target), and writes the report
`lean/BorrowCheck/Tests/extraction.md`. `Crate.lean` is generated (never edit
it: rerun the script); its header has the GitHub permalink and the Rust source.
A crate with external declarations (std items, the intrinsics `drop_glue` and
`checked_⊙_τ`) takes their unknown parts `ext : X.Externals`, assumed well formed and
borrow-checking: `Proofs.lean` proves `wellFormed'` (`bc_wf h`, `h :
ext.WellFormed`) and `borrowChecks'` (from `h_wf : ext.WellFormed` and `h :
ext.BorrowChecks`, using `wellFormed' ext h_wf` for the well-formedness of the
crate: `ext.BorrowChecks` assumes nothing about the other declarations); the script writes
`Proofs.lean` only when it does not exist, so the proofs survive a rerun.

## Present theorem examples and counterexamples inline

When explaining a theorem, failed theorem, MWE, or counterexample:

- avoid introducing a chain of one-use abbreviations for nested types or values;
- inline one-use components into the main term;
- use line breaks and indentation to expose the nesting and align corresponding
  promise/current fields;
- introduce a name only when that component is referenced independently several
  times in the subsequent explanation or naming it materially clarifies the
  argument;
- after displaying the main term, explain the relevant derivation by referring
  directly to its visible subterms rather than requiring the reader to expand
  several aliases mentally.

For example, prefer:

```text
T = &β mut (&γ mut (&α mut (u32 | mut_loan δ u32)
                  | &α mut (u32 | u32))
          | &γ mut (&α mut (u32 | mut_loan δ u32)
                  | &α mut (u32 | u32)))
```

over:

```text
I = u32
Q = &α mut (I | mut_loan δ I)
R = &α mut (I | I)
P = &γ mut (Q | R)
T = &β mut (P | P)
```
