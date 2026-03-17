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

/// Simple mutable borrow: &α mut τ
#let stmutb(l, t) = $\&#l #kmut #t$

/// Mutable borrow with promise/actual: &α mut (τ_promise | τ_actual)
#let tmutb(l, promise, actual) = $\&#l #kmut (#promise | #actual)$

/// Shared borrow: &α shr τ
#let tshrb(l, t) = $\&#l #kw("shr") #t$

/// Mutable loan: ^α mut τ
#let tmutl(l, t) = $\^#l #kmut #t$

/// Shared loan: ^α shr τ
#let tshrl(l, t) = $\^#l #kw("shr") #t$

/// ADT type: Adt⟨α⃗, τ⃗⟩
#let tadt(l, t) = $#kw("Adt") chevron.l #l, #t chevron.r$

/// Constructor application: Cons τ⃗
#let tcons(t) = $#kw("Cons") #t$

/// Boxed type: Box τ
#let tbox(t) = $#kw("Box") #t$

/// Bottom (invalid) value type
#let tbot = $bot$

/// Frozen lifetime: frozen(α)
#let lfrozen(lifetime) = $#kw("frozen") (#lifetime)$

/// Static lifetime
#let lstatic = `'static`

/// Erased lifetime
#let lerased = `'_`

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

/// Drop: drop p
#let edrop(p) = $#kw("drop") #p$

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

/// ADT constructor: C(op⃗)
#let econs(C, ops) = $#C (#ops)$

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
== Grammar

*Types:*
$
  tau ::=& &"               "& "types" \
    & #tbool | #tuint32 | #tint32 | ... && "literal types" \
    & a, b, ... && "type variables" \
    & (#ov($tau$)) && "tuple (or unit)" \
    & #tmutb($alpha$, $tau_"promise"$, $tau_"actual"$) && "mutable borrow" \
    & #tshrb($alpha$, $tau$) && "shared borrow" \
    & #tbox($tau$) && "box" \
    & #tadt[$#ov($alpha$)$][$#ov($tau$)$] && "ADT" \
    & #tmutl($alpha$, $tau$) && "mutable loan" \
    & #tshrl($alpha$, $tau$) && "shared loan" \
    & #tbot && "bottom (invalid) value" \
    & #tcons($#ov($tau$)$) && "ADT constructor" \
$
where:
$
  alpha, beta "lifetimes" \
  #lerased "erased lifetime" \
  #lstatic "static lifetime"
$

The Rust type #stmutb($alpha$, $tau$) is syntactic sugar for #tmutb($alpha$, $tau$, $tau$): the currently held value has the same type as the promised value.

What makes the type system special is the types for borrows, loans, bottom, and for ADT constructors:
- #tmutl($alpha$, $tau$): the place is mutably loaned for lifetime $alpha$ and we get access to a value of type $tau$ upon ending the loan.
- #tshrl($alpha$, $tau$): similarly, a shared loan for lifetime $alpha$. We retrieve full access to a value of type $tau$ upon ending the loan.
- #tbot: bottom, invalid value. For instance, a borrow that was ended or a value that was moved.
- #tcons($#ov($tau$)$): constructor application. We need this in addition to #tadt[$#ov($alpha$)$][$#ov($tau$)$] to properly handle projections.

*Static lifetime*: we choose a lifetime identifier for #lstatic. This lifetime doesn't have a treatment different from other lifetimes at the exception that:
- we start the execution with #lfrozen(lstatic) in the lifetime context, meaning we can never end it
- whenever we see `'static` in a type we substitute it with our #lstatic identifier
- we allow forgetting $alpha <= #lstatic$ constraints (all lifetimes end before #lstatic ends)

*Statements:*
$
  s ::=& &"               "& "statement" \
    & emptyset && "empty statement (nil)" \
    & #eseq($s$, $s$) && "sequence (cons)" \
    & #eassign($p$, $r v$) && "assignment" \
    & #eite($o p$, $s$, $s$) && "conditional" \
    & #ematch($p$, $#ov($C arrow.r s$)$) && "data type case analysis" \
    & #edrop($p$) && "drop" \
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

*Rvalues:*
$
  r v ::=& &"               "& "assignable r-values" \
    & o p && "operand" \
    & #embrw($p$) | #ebrw($p$) && "mutable, immutable (shared) borrow" \
    & #tpbrw($p$) && "reserved (two-phase) borrow" \
    & !o p | o p + o p | o p - o p | ... && "operators" \
    & #enew($o p$) && "new" \
$

*Operands:*
$
  o p ::=& &"               "& "operand" \
    & #emove($p$) && "ownership transfer" \
    & #ecopy($p$) && "scalar copy" \
    & #ktrue | #kfalse | n_(sans("i32")) | n_(sans("u32")) | ... && "literal constants" \
    & C(#ov($o p$)) && "ADT constructor" \
    & (#ov($o p$)) && "pair (len = 2) or unit (len = 0)" \
$

*Paths:*
$
  P ::=& &"               "& "path" \
    & [.] && "base case" \
    & *P && "deref" \
    & P.f && "field selection" \
$

*Top-level declarations:*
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