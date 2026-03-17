// ══════════════════════════════════════════════════════════════════════════════
// BC (Borrow Calculus) — Syntax Definitions
// ══════════════════════════════════════════════════════════════════════════════
// Extracted from the thesis figure "The Low-Level Borrow Calculus: Syntax"
// (manuscript: main_text/aeneas-merged.tex, macros: llbc-rules.tex & mydefinitions.tex)

// ── Helpers ─────────────────────────────────────────────────────────────────

/// Render a keyword in code style.
/// Use inside math mode: $#kw("keyword")$
#let kw(s) = raw(s)

/// Overhead right-arrow accent (sequence / vector notation).
/// Equivalent to LaTeX \vec or \overrightarrow.
/// Use inside math mode: $#ov($tau$)$
#let ov(x) = $accent(#x, arrow.r)$

/// "mut" keyword
#let kmut = kw("mut")

// ── Types (τ) ───────────────────────────────────────────────────────────────
// τ ::= ...

/// bool literal type
#let tbool = kw("bool")

/// uint32 literal type
#let tuint32 = kw("uint32")

/// int32 literal type
#let tint32 = kw("int32")

/// Mutable borrow type: &^ρ mut τ
#let tmbrw(rho, tau) = $\&^#rho #kmut #tau$

/// Immutable (shared) borrow type: &^ρ τ
#let tbrw(rho, tau) = $\&^#rho #tau$

/// Sum type: τ₀ + τ₁
#let tsum(t0, t1) = $#t0 + #t1$

/// Boxed type: Box τ
#let tbox(t) = $#kw("Box") #t$

/// Equirecursive type: μ X. τ
#let trec(X, tau) = $mu #X . #tau$

// Tuple / unit: use $(#ov($tau$))$ in math mode
//   pair when len(τ⃗) = 2, unit when len(τ⃗) = 0

// ── Statements (s) ──────────────────────────────────────────────────────────
// s ::= ...

/// Sequence (cons): s₁ ; s₂
#let eseq(s1, s2) = $#s1 ; #s2$

/// Assignment: p := rv
#let eassign(p, rv) = $#p := #rv$

/// Conditional: if op then s₁ else s₂
#let eite(op, s1, s2) = $#kw("if") #op #kw("then") #s1 #kw("else") #s2$

/// Case analysis: match p with C⃗ → s⃗
#let ematch(p, cases) = $#kw("match") #p #kw("with") #cases$

/// Free: free p
#let efree(p) = $#kw("free") #p$

/// Function exit
#let ereturn = kw("return")

/// Unrecoverable error
#let epanic = kw("panic")

/// Loop: loop s
#let eloop(s) = $#kw("loop") #s$

/// Break to outer loop: break i
#let ebreak(i) = $#kw("break") #i$

/// Continue to outer loop: continue i
#let econtinue(i) = $#kw("continue") #i$

// Function call: use $p := f(#ov($#kop$))$ in math mode

// ── Rvalues (rv) ────────────────────────────────────────────────────────────
// rv ::= ...

/// Rvalue metavariable
#let krv = $r v$

/// Mutable borrow expression: &mut p
#let embrw(p) = $\& #kmut #p$

/// Immutable (shared) borrow expression: & p
#let ebrw(p) = $\& #p$

/// Reserved (two-phase) borrow expression: &reserved p
#let erbrw(p) = $\& #kw("reserved") #p$

/// Alias: two-phase borrow = reserved borrow
#let tpbrw = erbrw

/// New allocation: new op
#let enew(op) = $#kw("new") #op$

// ── Operands (op) ───────────────────────────────────────────────────────────
// op ::= ...

/// Operand metavariable
#let kop = $o p$

/// Ownership transfer: move p
#let emove(p) = $#kw("move") #p$

/// Scalar copy: copy p
#let ecopy(p) = $#kw("copy") #p$

/// Boolean literal constants
#let ktrue = kw("true")
#let kfalse = kw("false")

/// Left sum constructor: Left op
#let eleft(op) = $#kw("Left") #op$

/// Right sum constructor: Right op
#let eright(op) = $#kw("Right") #op$

// Pair / unit operand: use $(#ov($o p$))$ in math mode

// ── Paths (P) & Places (p) ─────────────────────────────────────────────────
// P ::= [.] | *P | P.f
// p ::= P[x]

// ── Top-level Declarations (D) ─────────────────────────────────────────────
// D ::= fn f ⟨ρ⃗, τ⃗⟩ (x⃗_arg : τ⃗) (x⃗_local : τ⃗) (x_ret : τ) { s }

// ══════════════════════════════════════════════════════════════════════════════
// Full syntax
// ══════════════════════════════════════════════════════════════════════════════

= The Borrow Calculus

Types:
$
  tau ::=& &"               "& "type" \
    & #tbool | #tuint32 | #tint32 | ... && "literal types" \
    & #tmbrw($rho$, $tau$) | #tbrw($rho$, $tau$) && "mutable, immutable (shared) borrow" \
    & alpha, beta, ... && "type variables" \
    & tau_0 + tau_1 && "sum" \
    & (#ov($tau$)) && "pair (len = 2) or unit (len = 0)" \
    & #tbox($tau$) && "boxed type" \
    & mu X. tau && "equirecursive type" \
$

Statements:
$
  s ::=& &"               "& "statement" \
    & emptyset && "empty statement (nil)" \
    & #eseq($s$, $s$) && "sequence (cons)" \
    & #eassign($p$, $r v$) && "assignment" \
    & #eite($o p$, $s$, $s$) && "conditional" \
    & #ematch($p$, $#ov($C arrow.r s$)$) && "data type case analysis" \
    & #efree($p$) && "free" \
    & #ereturn && "function exit" \
    & #epanic && "unrecoverable error" \
    & #eloop($s$) && "loop" \
    & #ebreak($i$) | #econtinue($i$) && "break, continue to an outer loop" \
    & p := f(#ov($o p$)) && "function call" \
$

Variables and places:
$
  x &&& "variable" \
  p ::=& P[x] && "place" \
$

Rvalues:
$
  r v ::=& &"               "& "assignable r-values" \
    & o p && "operand" \
    & #embrw($p$) | #ebrw($p$) && "mutable, immutable (shared) borrow" \
    & #tpbrw($p$) && "reserved (two-phase) borrow" \
    & !o p | o p + o p | o p - o p | ... && "operators" \
    & #enew($o p$) && "new" \
$

Operands:
$
  o p ::=& &"               "& "operand" \
    & #emove($p$) && "ownership transfer" \
    & #ecopy($p$) && "scalar copy" \
    & #ktrue | #kfalse | n_(sans("i32")) | n_(sans("u32")) | ... && "literal constants" \
    & #eleft($o p$) | #eright($o p$) && "sum constructor" \
    & (#ov($o p$)) && "pair (len = 2) or unit (len = 0)" \
$

Paths:
$
  P ::=& &"               "& "path" \
    & [.] && "base case" \
    & *P && "deref" \
    & P.f && "field selection" \
$

Top-level declarations:
$
  D ::=& &"               "& "top-level declaration" \
    & #kw("fn") f chevron.l #ov($rho$), #ov($tau$) chevron.r
      (#ov($x$)_(#kw("arg")) : #ov($tau$))
      (#ov($x$)_(#kw("local")) : #ov($tau$))
      (x_(#kw("ret")) : tau)
      \{ s \}
    && "function declaration" \
    & #kw("type") T chevron.l #ov($rho$), #ov($alpha$) chevron.r
      = C_1 (#ov($tau$)) | ... | C_n (#ov($tau$))
    && "type declaration" \
$