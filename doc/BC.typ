// ══════════════════════════════════════════════════════════════════════════════
// BC (Borrow Calculus) — Syntax Definitions
// ══════════════════════════════════════════════════════════════════════════════

#set figure(gap: 1em)
// Allow long rule figures to span several pages.
#show figure: set block(breakable: true)
#set page(numbering: "1")
#set heading(numbering: "1.1.1")
#show link: set text(fill: blue)
#show heading.where(level: 1): set text(size: 18pt)
#show heading.where(level: 2): set text(size: 14pt)
#show heading.where(level: 3): set text(size: 12pt)

#import "helpers.typ": *

#align(center, text(size: 24pt, weight: "bold")[The Borrow Calculus])

#outline(depth: 2)
#pagebreak()

#include "BC/00-examples.typ"
#include "BC/01-grammar.typ"
#include "BC/02-environments.typ"
#include "BC/03-type-variables.typ"
#include "BC/04-lifetimes.typ"
#include "BC/05-compatibility.typ"
#include "BC/06-subtyping.typ"
#include "BC/07-extended-subtyping.typ"
#include "BC/08-path.typ"
#include "BC/09-place.typ"
#include "BC/10-operand.typ"
#include "BC/11-rvalue.typ"
#include "BC/12-reorganization.typ"
#include "BC/13-well-formed.typ"
#include "BC/14-statements.typ"
#include "BC/15-adt.typ"
#include "BC/16-functions.typ"
#include "BC/17-strong-reorg.typ"
