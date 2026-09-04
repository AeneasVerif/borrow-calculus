// ══════════════════════════════════════════════════════════════════════════════
// LLBCα (Low-Level Borrow Calculus with lifetimes) — Syntax Definitions
// ══════════════════════════════════════════════════════════════════════════════
// Extracted from the thesis figure "The Low-Level Borrow Calculus: Syntax"
// (manuscript: main_text/aeneas-merged.tex, macros: llbc-rules.tex & mydefinitions.tex)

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

#align(center, text(size: 24pt, weight: "bold")[
  The Low-Level Borrow Calculus with Lifetimes ($"LLBC"^alpha$)
])

#include "Proofs/llbca.typ"
