// ══════════════════════════════════════════════════════════════════════════════
// BC (Borrow Calculus) — Syntax Definitions
// ══════════════════════════════════════════════════════════════════════════════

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
#include "BC/03-type-variables.typ"
#include "BC/03-lifetimes.typ"
#include "BC/04-compatibility.typ"
#include "BC/05-subtyping.typ"
#include "BC/06-path.typ"
#include "BC/07-place.typ"
#include "BC/08-operand.typ"
#include "BC/09-rvalue.typ"
#include "BC/10-assignment.typ"
#include "BC/11-reorganization.typ"
#include "BC/12-statements.typ"
#include "BC/13-questions.typ"
#include "BC/14-strong-reorg.typ"
