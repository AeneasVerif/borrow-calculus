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

#align(center, text(size: 24pt, weight: "bold")[The Borrow Calculus])

#include "BC/00-examples.typ"
#include "BC/01-grammar.typ"
#include "BC/02-environments.typ"
#include "BC/03-lifetimes.typ"
#include "BC/04-typing.typ"
#include "BC/05-equivalence.typ"
#include "BC/06-compatibility.typ"
#include "BC/07-forgettable.typ"
#include "BC/08-projections.typ"
#include "BC/09-access.typ"
#include "BC/10-operand.typ"
#include "BC/11-rvalue.typ"
#include "BC/12-assignment.typ"
#include "BC/13-reorganization.typ"
#include "BC/14-statements.typ"
#include "BC/15-questions.typ"
