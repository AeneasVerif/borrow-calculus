// ══════════════════════════════════════════════════════════════════════════════
// BC (Borrow Calculus) — Syntax Definitions
// ══════════════════════════════════════════════════════════════════════════════
// Extracted from the thesis figure "The Low-Level Borrow Calculus: Syntax"
// (manuscript: main_text/aeneas-merged.tex, macros: llbc-rules.tex & mydefinitions.tex)

#set figure(gap: 1em)
#set page(numbering: "1")
#set heading(numbering: "1.1.1")
#show link: set text(fill: blue)
#show heading.where(level: 1): set text(size: 18pt)
#show heading.where(level: 2): set text(size: 14pt)
#show heading.where(level: 3): set text(size: 12pt)

#import "helpers.typ": *

#include "BC/grammar.typ"
#include "BC/environments.typ"
#include "BC/lifetimes.typ"
#include "BC/typing.typ"
#include "BC/equivalence.typ"
#include "BC/forgettable.typ"
#include "BC/projections.typ"
#include "BC/access.typ"
#include "BC/operand.typ"
#include "BC/rvalue.typ"
#include "BC/assignment.typ"
#include "BC/reorganization.typ"
#include "BC/statements.typ"
#include "BC/questions.typ"
