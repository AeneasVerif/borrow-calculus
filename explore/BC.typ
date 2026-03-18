// ══════════════════════════════════════════════════════════════════════════════
// BC (Borrow Calculus) — Syntax Definitions
// ══════════════════════════════════════════════════════════════════════════════
// Extracted from the thesis figure "The Low-Level Borrow Calculus: Syntax"
// (manuscript: main_text/aeneas-merged.tex, macros: llbc-rules.tex & mydefinitions.tex)

#set figure(gap: 1em)
#set page(numbering: "1")
#set heading(numbering: "1.1.1")
#show heading.where(level: 1): set text(size: 18pt)
#show heading.where(level: 2): set text(size: 14pt)
#show heading.where(level: 3): set text(size: 12pt)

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
#let tshrb(l, t) = $\&#l thin #t$

/// Reserved borrow: &α res τ
#let tresb(l, t) = $\&#l #kw("res") #t$

/// Mutable loan: ⌊α mut τ⌋
#let tmutl(l, t) = $floor.l #l #kmut #t floor.r$

/// Shared loan: ⌊α τ⌋
#let tshrl(l, t) = $floor.l #l thin #t floor.r$

/// ADT type: Adt⟨α⃗, τ⃗⟩
#let tadt(adt, l, t) = $#adt chevron.l #l, #t chevron.r$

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

// ── Capabilities (k) ─────────────────────────────────────────────────────────
#let kmut = $#kw("mut")$
#let kimmut = $#kw("immut")$

// ── Modifiers ───────────────────────────────────────────────────────────────
#let mcopy = kw("copy")

// ── Predicates ──────────────────────────────────────────────────────────────
/// Copyable predicate: copy(τ)
#let pcopy(t) = $#box[#raw("copyable")$(#t)$]$

// ── Auxiliary functions ─────────────────────────────────────────────────────
/// Strip shared loans from a type
#let strip_shared_loans(t) = $#box[#raw("strip_shared_loans")$(#t)$]$

// ── Environment path projections ────────────────────────────────────────────
/// "dive into a loan" projection
#let ploan = $arrow.b$

// ══════════════════════════════════════════════════════════════════════════════
// Full syntax
// ══════════════════════════════════════════════════════════════════════════════

#align(center, text(size: 24pt, weight: "bold")[The Borrow Calculus])
= Grammar

*Types:*
$
  tau ::=& &"               "& "types" \
    & #tbool | #tuint32 | #tint32 | ... && "literal types" \
    & a, b, ... && "type variables" \
    & (#ov($tau$)) && "tuple (or unit)" \
    & #tmutb($alpha$, $tau_"promise"$, $tau_"actual"$) && "mutable borrow" \
    & #tshrb($alpha$, $tau$) && "shared borrow" \
    & #tresb($alpha$, $tau$) && "reserved borrow" \
    & #tbox($tau$) && "box" \
    & #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] && "ADT" \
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
- #tcons($#ov($tau$)$): constructor application. We need this in addition to #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] to properly handle projections.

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
    & l i t && "literal" \
    & C(#ov($o p$)) && "ADT constructor" \
    & (#ov($o p$)) && "tuple (len > 0) or unit (len = 0)" \
$

*Literals:*
$
  l i t ::=& &"               "& "literal" \
    & #ktrue | #kfalse && "boolean" \
    & n_(sans("i32")) | n_(sans("u32")) | ... && "numeric" \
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
  cal(D) ::=& &"               "& "top-level declaration" \
    & #kw("fn") f chevron.l #ov($rho$), #ov($tau$) chevron.r
      (#ov($x$)_(#kw("arg")) : #ov($tau$))
      (#ov($x$)_(#kw("local")) : #ov($tau$))
      (x_(#kw("ret")) : tau)
      \{ s \}
    && "function declaration" \
    & #mcopy^? #kw("type") T chevron.l #ov($rho$), #ov($alpha$) chevron.r
      = C_1 (#ov($tau$)) | ... | C_n (#ov($tau$))
    && "(potentially copyable) type declaration" \
$

*Crate:*
$
  cal(C) ::=& &"               "& "crate" \
    & [] && "empty" \
    & cal(D) :: cal(C) && "declaration" \
$

From now onwards, we implicitly assume a crate $cal(C)$.

= Semantics
== Environments

*Environment*:
$
  Omega ::=& &"               "& "environment" \
    & [] && "empty" \
    & x : tau arrow.r tau' :: Omega && "binding" \
$

An environment is a list of bindings from variable to type. Importantly, the variables also have a type that never changes and that we use for the "compatbility" relation below (when writing to a place, we need to check that the types are compatible in that they have the same size for instance).
The type that a variable maps to represents a predicate over values and changes during the evaluation.

*Notations:*
We use notation $Omega[x]$ for the type mapped to by $x$ in $Omega$ (this implicitly assumes that $x in Omega$), and notation $Omega[x := tau]$ for the environment where the mapping of $x$ is replaced with $tau$. We also use $Omega[x : tau]$ to indicate that $x$ has type $tau$ ($tau$ is the type in the binder, not the type mapped to by $x$). For instance: $Omega[x : tau] = tau'$ is equivalent to $x : tau arrow.r tau' in Omega$.

*Lifetime context* $Gamma$: a set of lifetime declarations, frozen lifetimes, and lifetime constraints.
$
  Gamma ::=& &"               "& "lifetime environment entries" \
    & alpha && "live lifetime" \
    & #lfrozen($alpha$) && "frozen lifetime (cannot be ended)" \
    & alpha <= beta && "lifetime constraint" \
$
We use $alpha = beta$ as syntactic sugar for $alpha <= beta, beta <= alpha$, and $alpha >= beta$ as syntactic sugar for $beta <= alpha$.

*Lifetime constraints judgements:* $Gamma tack.r alpha <= beta$ and $Gamma tack.r alpha = beta$.
We use $Gamma tack.r alpha >= beta$ as syntactic sugar for $Gamma tack.r beta <= alpha$.
The relation $<=$ is a partial order and $=$ is an equivalence relation defined as $Gamma tack.r alpha = beta ::= alpha <= beta and beta <= alpha$.

The rules are:

#import "@preview/curryst:0.6.0": rule, prooftree

#figure(
  grid(
    columns: 3,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #prooftree(rule(
      name: smallcaps[Lft-Refl],
      $alpha in Gamma$,
      $Gamma tack.r alpha <= alpha$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Lft-Assum],
      $(alpha <= beta) in Gamma$,
      $Gamma tack.r alpha <= beta$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Lft-Trans],
      $Gamma tack.r alpha <= beta quad Gamma tack.r beta <= gamma$,
      $Gamma tack.r alpha <= gamma$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Lft-Eq],
      $Gamma tack.r alpha <= beta quad Gamma tack.r beta <= alpha$,
      $Gamma tack.r alpha = beta$,
    )) $
  ),
  caption: [Lifetime constraint rules],
)

== Typing relations

We define three different relations between types:
- $lt.tilde$: compatible: this simply assesses that some types have the same size (for instance, we can technically write a u32 to an i32). We need this constraint only when going to the PL (Pointer Language), which explicitly models the heap.
- $<=$: subtype
- $equiv$: equivalent type

=== Constraints
TODO: define a judgement $Gamma tack.r kw("to_constraints")(tau) => Gamma'$ that introduces the lifetime constraints implied by a type - this allows us for instance to forget this type under certain circumstances, or compute the 
constraints of ADTs.


TODO: add subtyping for bot based on constraints

=== Compatibility

// TODO: define the compatibility rule. This one essentially checks that types
// are equivalent modulo erasing lifetimes (i.e., we compare the types but
// ignore lifetimes because those do not have an effect on the size of the
// compiled type). There is one subtlety: a constructor is compatible with an
// ADT if the ADT can expand to a constructor (i.e., in order to prove
// cons ≲ ADT we need to substitute the parameters of the ADT on the proper
// constructor, under the assumption that the constructor is for this ADT,
// then continue the comparison from there).

Compatibility ($tau_1 lt.tilde tau_2$) checks that two types have the same memory layout, ignoring lifetimes. There is one subtlety: a constructor is compatible with an ADT if the ADT can expand to that constructor.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #prooftree(rule(
      name: smallcaps[Compat-Literal],
      $$,
      $tau_"lit" lt.tilde tau_"lit"$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Compat-Var],
      $$,
      $a lt.tilde a$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Compat-Tuple],
      $forall i. quad tau_i lt.tilde tau_i'$,
      $(#ov($tau$)) lt.tilde (#ov($tau'$))$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Compat-MutBrw],
      $tau_1 lt.tilde tau_1' quad tau_2 lt.tilde tau_2'$,
      $#tmutb($alpha$, $tau_1$, $tau_2$) lt.tilde #tmutb($beta$, $tau_1'$, $tau_2'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Compat-ShrBrw],
      $tau lt.tilde tau'$,
      $#tshrb($alpha$, $tau$) lt.tilde #tshrb($beta$, $tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Compat-Box],
      $tau lt.tilde tau'$,
      $#tbox($tau$) lt.tilde #tbox($tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Compat-Adt],
      $forall i. quad tau_i lt.tilde tau_i'$,
      $#tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] lt.tilde #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Compat-MutLoan],
      $tau lt.tilde tau'$,
      $#tmutl($alpha$, $tau$) lt.tilde #tmutl($beta$, $tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Compat-ShrLoan],
      $tau lt.tilde tau'$,
      $#tshrl($alpha$, $tau$) lt.tilde #tshrl($beta$, $tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Compat-Cons],
      $forall i. quad tau_i lt.tilde tau_i'$,
      $#tcons($#ov($tau$)$) lt.tilde #tcons($#ov($tau'$)$)$,
    )) $,
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Compat-Cons-Adt],
      $C_i in #tadt[$Tau$][$#ov($rho$)$][$#ov($tau$)$] quad #ov($tau$)' = #ov($tau$) [#ov($rho'$) \/ #ov($rho$), #ov($tau'$) \/ #ov($tau$)] quad forall j. quad
      sigma_j lt.tilde tau'_j$,
      $#tcons($#ov($sigma$)$) lt.tilde #tadt[$Tau$][$#ov($rho'$)$][$#ov($tau'$)$]$,
    )) $),
  ),
  caption: [Compatibility rules],
)

=== Equivalence and subtyping

Subtyping ($Gamma tack.r tau_1 <= tau_2$) is driven by lifetime ordering. Lifetimes are _covariant_ in loans (a shorter lifetime is a subtype), and _contravariant_ in borrows (a longer lifetime is a subtype). Type equivalence is defined in terms of subtyping. For instance, #tmutb($alpha$, $tau_0$, $tau_1$) is equivalent to #tmutb($beta$, $tau_0$, $tau_1$) if and only if $Gamma tack.r alpha = beta$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #prooftree(rule(
      name: smallcaps[Typ-Equiv],
      $Gamma tack.r tau_1 <= tau_2 quad Gamma tack.r tau_2 <= tau_1$,
      $Gamma tack.r tau_1 equiv tau_2$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Sub-Refl],
      $$,
      $Gamma tack.r tau <= tau$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Sub-MutBrw],
      $Gamma tack.r beta <= alpha quad Gamma tack.r tau_1' = tau_1 quad Gamma tack.r tau_2 = tau_2'$,
      $Gamma tack.r #tmutb($alpha$, $tau_1$, $tau_2$) <= #tmutb($beta$, $tau_1'$, $tau_2'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Sub-ShrBrw],
      $Gamma tack.r beta <= alpha quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tshrb($alpha$, $tau$) <= #tshrb($beta$, $tau'$)$,
    )) $,
    grid.cell(colspan: 2, align: left, text(red)[_TODO: double-check the loan rules_]),
    $ #prooftree(rule(
      name: smallcaps[Sub-MutLoan],
      $Gamma tack.r alpha <= beta quad Gamma tack.r tau <= tau' quad Gamma tack.r tau' <= tau$,
      $Gamma tack.r #tmutl($alpha$, $tau$) <= #tmutl($beta$, $tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Sub-ShrLoan],
      $Gamma tack.r alpha <= beta quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) <= #tshrl($beta$, $tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Sub-Box],
      $Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tbox($tau$) <= #tbox($tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Sub-Tuple],
      $forall i. quad Gamma tack.r tau_i <= tau_i'$,
      $Gamma tack.r (#ov($tau$)) <= (#ov($tau'$))$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Sub-Bot],
      $"no loan, borrow" in tau$,
      $Gamma tack.r tau <= #tbot$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Sub-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r tau_j equiv tau_j'$,
      $Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] <= #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Sub-Cons],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r #tcons($#ov($tau$)$) <= #tcons($#ov($tau'$)$)$,
    )) $,
  ),
  caption: [Equivalence and subtyping rules (definitions)],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #prooftree(rule(
      name: smallcaps[Sub-Trans],
      $Gamma tack.r tau_1 <= tau_2 quad Gamma tack.r tau_2 <= tau_3$,
      $Gamma tack.r tau_1 <= tau_3$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-Refl],
      $$,
      $Gamma tack.r tau equiv tau$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-Sym],
      $Gamma tack.r tau_1 equiv tau_2$,
      $Gamma tack.r tau_2 equiv tau_1$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-Trans],
      $Gamma tack.r tau_1 equiv tau_2 quad Gamma tack.r tau_2 equiv tau_3$,
      $Gamma tack.r tau_1 equiv tau_3$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-MutBrw],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau_1 equiv tau_1' quad Gamma tack.r tau_2 equiv tau_2'$,
      $Gamma tack.r #tmutb($alpha$, $tau_1$, $tau_2$) equiv #tmutb($beta$, $tau_1'$, $tau_2'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-ShrBrw],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tshrb($alpha$, $tau$) equiv #tshrb($beta$, $tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-MutLoan],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tmutl($alpha$, $tau$) equiv #tmutl($beta$, $tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-ShrLoan],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) equiv #tshrl($beta$, $tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-Box],
      $Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tbox($tau$) equiv #tbox($tau'$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-Tuple],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r (#ov($tau$)) equiv (#ov($tau'$))$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r tau_j equiv tau_j'$,
      $Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] equiv #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Eq-Cons],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r #tcons($#ov($tau$)$) equiv #tcons($#ov($tau'$)$)$,
    )) $,
  ),
  caption: [Equivalence and subtyping (derived rules)],
)

=== Type projections

// TODO: define the relation "projected type" Γ ⊢ P(τ) : τ' (after applying
// a path on a type τ we get type τ'). Define it as a set of rules. The
// important rules are:
// - application of a projection to a constructor: simply project the
//   appropriate field
// - application of a projection to an ADT: expand the ADT to the appropriate
//   constructor, and continue with the constructor rule

Type projection ($Gamma tack.r P(tau) : tau'$) computes the type obtained by following a path $P$ into a type $tau$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #prooftree(rule(
      name: smallcaps[Proj-Base],
      $$,
      $Gamma tack.r [.](tau) : tau$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Proj-Deref-MutBrw],
      $Gamma tack.r P(tau_"actual") : tau'$,
      $Gamma tack.r P(*(#tmutb($alpha$, $tau_"promise"$, $tau_"actual"$))) : tau'$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Proj-Deref-ShrBrw],
      $Gamma tack.r P(tau) : tau'$,
      $Gamma tack.r P(*(#tshrb($alpha$, $tau$))) : tau'$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Proj-Deref-Box],
      $Gamma tack.r P(tau) : tau'$,
      $Gamma tack.r P(*(#tbox($tau$))) : tau'$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Proj-Field-Tuple],
      $Gamma tack.r P(tau_i) : tau'$,
      $Gamma tack.r P((#ov($tau$)).i) : tau'$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Proj-Field-Cons],
      $Gamma tack.r P(tau_f) : tau'$,
      $Gamma tack.r P((tcons(#ov($tau$))) . f) : tau'$,
    )) $,
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Proj-Field-Adt],
      $C_j in #tadt[$Tau$][$#ov($rho$)$][$#ov($tau$)$] quad #ov($sigma$) = #ov($tau$) [#ov($rho'$) \/ #ov($rho$), #ov($tau'$) \/ #ov($alpha$)] quad Gamma tack.r P(tcons(#ov($sigma$)) . f) : tau''$,
      $Gamma tack.r P(tadt(Tau, #ov($rho'$), #ov($tau'$)) . f) : tau''$,
    )) $),
  ),
  caption: [Type projection rules],
)

== Places, paths, accesses
=== Environment path

// TODO (done): actually it can't be defined simply as a place: we need to add a projection ^
// that means "project into a loan" (go into a loan). Then update the access rules accordingly.

An environment path (not to be confused with the Rust notion of _place_) designates an element in an environment.
It extends places with a $#ploan$ projection that means "project into a loan".
It is defined as:
$
  Q ::=& &"               "& "environment path projection" \
    & [.] && "base case" \
    & *Q && "deref" \
    & Q.f && "field selection" \
    & #ploan Q && "dive into a loan" \
$
$
  pi ::= Q[x]
$

We use notation $pi[.]$ for $Q[.]$ (that is, a sequence of projections).
In the case of the Borrow Calculus, $P$ (place projections) and $Q$ (environment path projections) differ only by the $#ploan$ projection.
They will further diverge once we introduce HLPL (High-Level Pointer Language).

=== Access (read/write)

// TODO (done): define the access judgements
// - the place access judgement Ω ⊢ P[x] ⇒^k π states that P[x] is accessible with capability k, and the access path is π.
// - this judgement should be defined in terms of an auxiliary projection access judgement that projects a type (not a full place)
// Importantly: we can dive into shared borrows and loans only if we have the immut capability.
// We can only project fields of constructors (we can't project the field of a non-expanded ADT).

An access is controled by a capability $k in {#kmut, #kimmut}$.
The place access judgement $Omega tack.r p =>^k tau, pi$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
It is defined in terms of an auxiliary _projection access_ judgement $P[tau] =>^k tau', Q[.]$ that takes a place $P$ and a type $tau$, and produces the
accessed type $tau'$ and an environment path projectino $Q$.
We can dive into shared borrows only with the #kimmut capability.
Shared loans are transparent: when the remaining place $P$ is non-empty and the capability is #kimmut, we silently enter the loan (recording $#ploan$ in $Q$).
Mutable loans block access entirely.
We can only project fields of constructors (not of a non-expanded ADT).

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #prooftree(rule(
      name: smallcaps[AccessPlace],
      $Omega[x] = tau quad P[tau] =>^k tau', Q[.]$,
      $Omega tack.r P[x] =>^k tau', Q[x]$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[AccessProj-Base],
      $$,
      $[.](tau) =>^k tau, [.]$,
    )) $,
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[AccessProj-Deref-Box],
      $P[tau] =>^k tau', Q[.]$,
      $P[*(#tbox($tau$))] =>^k tau', Q[*.]$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[AccessProj-Deref-MutBrw],
      $P[tau_a] =>^k tau', Q[.]$,
      $P[*(#tmutb[$rho$][$tau_p$][$tau_a$])] =>^k tau', Q[*.]$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[AccessProj-Deref-ShrBrw],
      $P[tau] =>^#kimmut tau', Q[.]$,
      $P[*(#tshrb[$rho$][$tau$])] =>^#kimmut tau', Q[*.]$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[AccessProj-ShrLoan],
      $P != [.] quad P[tau] =>^#kimmut tau', Q[.]$,
      $P[#tshrl[$rho$][$tau$]] =>^#kimmut tau', Q[#ploan .]$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[AccessProj-Field-Tuple],
      $P[tau_i] =>^k tau', Q[.]$,
      $P[(#ov($tau$)).i] =>^k tau', Q[.i]$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[AccessProj-Field-Cons],
      $P[tau_f] =>^k tau', Q[.]$,
      $P[(#tcons($#ov($tau$)$)) . f] =>^k tau', Q[.f]$,
    )) $),
  ),
  caption: [Access rules],
)

#v(1em)

// TODO (done): define reading and writing to a path. We want two judgements:
// Ω ⊢ π ⇒ τ that means that reading environment Ω at path π gives τ.
// Similarly, define writing at a path: Ω ⊢ π ← τ ⇒ Ω'.
// The rules should be the obvious rules: π designates a path in Ω and we just
// read the type at this path or update it.

We define two judgements for reading and writing at an environment path $pi$.

*Reading:* $Omega tack.r pi => tau$ reads the type at path $pi$ in environment $Omega$.

*Writing:* $Omega tack.r pi <- tau => Omega'$ writes type $tau$ at path $pi$ in $Omega$, producing $Omega'$.

These are defined via auxiliary projection judgements on types.

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #prooftree(rule(
      name: smallcaps[Read-Place],
      $Omega[x] = tau quad Q[tau] => tau'$,
      $Omega tack.r Q[x] => tau'$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Read-Base],
      $$,
      $[.](tau) => tau$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Read-Deref-MutBrw],
      $Q[tau_a] => tau'$,
      $Q[*(#tmutb[$rho$][$tau_p$][$tau_a$])] => tau'$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Read-Deref-ShrBrw],
      $Q[tau] => tau'$,
      $Q[*(#tshrb[$rho$][$tau$])] => tau'$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Read-Deref-Box],
      $Q[tau] => tau'$,
      $Q[*(#tbox($tau$))] => tau'$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Read-ShrLoan],
      $Q[tau] => tau'$,
      $Q[#ploan (#tshrl[$rho$][$tau$])] => tau'$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Read-Field-Cons],
      $Q[tau_f] => tau'$,
      $Q[(tcons(#ov($tau$))) . f] => tau'$,
    )) $,
  ),
  caption: [Read rules],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #prooftree(rule(
      name: smallcaps[Write-Place],
      $Omega[x] = tau quad Q[tau] <- tau' => tau''$,
      $Omega tack.r Q[x] <- tau' => Omega[x := tau'']$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Write-Base],
      $$,
      $[.](tau) <- tau' => tau'$,
    )) $,
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Write-Deref-MutBrw],
      $Q[tau_a] <- tau' => tau''$,
      $Q[*(#tmutb[$rho$][$tau_p$][$tau_a$])] <- tau' => #tmutb[$rho$][$tau_p$][$tau''$]$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Write-Deref-ShrBrw],
      $Q[tau] <- tau' => tau''$,
      $Q[*(#tshrb[$rho$][$tau$])] <- tau' => #tshrb[$rho$][$tau''$]$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Write-Deref-Box],
      $Q[tau] <- tau' => tau''$,
      $Q[*(#tbox($tau$))] <- tau' => #tbox($tau''$)$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Write-ShrLoan],
      $Q[tau] <- tau' => tau''$,
      $Q[#ploan (#tshrl[$rho$][$tau$])] <- tau' => #tshrl[$rho$][$tau''$]$,
    )) $),
    $ #prooftree(rule(
      name: smallcaps[Write-Field-Cons],
      $Q[tau_f] <- tau' => tau''$,
      $Q[(tcons(#ov($tau$))) . f] <- tau' => #kw("Cons") #ov($tau$) [f := tau'']$,
    )) $,
  ),
  caption: [Write rules],
)

== Operand

// TODO (done): define a copyable predicate (about types). Use a set of rules in a figure.
// Are copyable: literals, shared borrows, tuples of copyable types, copyable ADTs.
// An ADT is copyable if the type declaration has the copy modifier in front of it
// (update the grammar to add the possibility of adding the `copy` modifier — introduce mcopy for that).

// TODO (done): define the evaluation rules for the operands.
// Judgement shape: Ω, Γ ⊢ op ⇓ τ, Ω', Γ'
// - move p: read place p with capability mut → path π, read Ω at π → τ,
//   no bottom/loan/reserved borrow in τ, write bottom at π → Ω'
// - copy: read place p with capability immut → path π, read Ω at π → τ, τ is copyable
// - literal: evaluate to the literal's type, preserving Ω and Γ
// - ADT constructor: evaluate operands one by one, threading Ω and Γ
// - tuple: similar to ADT constructor

We define the evaluation of operands with the judgement $Gamma, Omega tack.r o p arrow.b.double tau, Gamma', Omega'$: operand $o p$ in environment $Omega$ and lifetime context $Gamma$ evaluates to type $tau$, producing the new environment $Omega'$ and lifetime context $Gamma'$.

This requires a predicate on types to determine whether they are copyable.

=== Copyable types

We define the $#pcopy($tau$)$ predicate for _copyable_ types.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #prooftree(rule(
      name: smallcaps[Copy-Literal],
      $$,
      $#pcopy($tau_"lit"$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Copy-ShrBrw],
      $$,
      $#pcopy($#tshrb($alpha$, $tau$)$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Copy-Tuple],
      $forall i. quad #pcopy($tau_i$)$,
      $#pcopy($(#ov($tau$))$)$,
    )) $,
    $ #prooftree(rule(
      name: smallcaps[Copy-Adt],
      $#kw("copy") #kw("type") T ... in cal(C) quad forall i. quad #pcopy($tau_i$)$,
      $#pcopy($#tadt[$T$][$#ov($alpha$)$][$#ov($tau$)$]$)$,
    )) $,
  ),
  caption: [Copyable types],
)

where $tau_"lit"$ ranges over literal types (#kw("bool"), #kw("i32"), #kw("u32"), ...).

=== Absence of loans, bottom, reserved borrows

=== Operand evaluation rules

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Op-Move],
      $Omega tack.r p =>^#kmut tau, pi$,
      $#kw("no") bot, #kw("loan"), #kw("reserved borrow") in tau$,
      $Omega tack.r pi <- bot => Omega'$,
      $Gamma, Omega tack.r #emove($p$) arrow.b.double tau, Gamma, Omega'$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Op-Copy],
      $Omega tack.r p =>^#kimmut tau, pi quad #pcopy($tau$)$,
      $Gamma, Omega tack.r #ecopy($p$) arrow.b.double tau, Gamma, Omega$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Op-Literal],
      $$,
      $Gamma, Omega tack.r l i t arrow.b.double tau_(l i t), Gamma, Omega$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Op-Cons],
      $forall i. quad Gamma_(i-1), Omega_(i-1) tack.r o p_i arrow.b.double tau_i, Gamma_i, Omega_i$,
      $Gamma_0, Omega_0 tack.r C(o p_1, ..., o p_n) arrow.b.double #tcons($tau_1, ..., tau_n$), Gamma_n, Omega_n$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Op-Tuple],
      $forall i. quad Gamma_(i-1), Omega_(i-1) tack.r o p_i arrow.b.double tau_i, Gamma_i, Omega_i$,
      $Gamma_0, Omega_0 tack.r (o p_1, ..., o p_n) arrow.b.double (tau_1, ..., tau_n), Gamma_n, Omega_n$,
    )) $),
  ),
  caption: [Operand evaluation rules],
)

In the rules, "no ⊥, loan, reserved borrow ∈ τ" means that τ does not contain any
occurrence of ⊥, mutable loan (^ρ mut τ), shared loan (^ρ shr τ),
or reserved borrow (&ρ res τ) anywhere in its structure.

== Rvalue

The evaluation of rvalues uses the same judgement as operands: $Gamma, Omega tack.r r v arrow.b.double tau, Gamma', Omega'$.
Note that operands are also rvalues. We only show an excerpt of the rules for unary and binary operations.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Rv-MutBrw],
      $Omega tack.r p =>^#kmut tau, pi$,
      $#kw("no") bot, #kw("loan"), #kw("reserved borrow") in tau quad alpha in.not Gamma$,
      $Omega tack.r pi <- #tmutl[$alpha$][$tau$] => Omega'$,
      $Gamma, Omega tack.r #embrw($p$) arrow.b.double #tmutb[$alpha$][$tau$][$tau$], Gamma union {alpha}, Omega'$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Rv-ShrBrw-Fresh],
      $Omega tack.r p =>^#kimmut tau, pi$,
      $#kw("no") bot, #kw("mut loan"), #kw("reserved borrow") in tau quad #strip_shared_loans($tau$) = tau'$,
      $alpha in.not Gamma quad Omega tack.r pi <- #tshrl[$alpha$][$tau$] => Omega'$,
      $Gamma, Omega tack.r #ebrw($p$) arrow.b.double #tshrb[$alpha$][$tau'$], Gamma union {alpha}, Omega'$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Rv-ShrBrw-Loaned],
      $Omega tack.r p =>^#kimmut #tshrl[$alpha$][$tau$], pi quad #strip_shared_loans($tau$) = tau'$,
      $Gamma, Omega tack.r #ebrw($p$) arrow.b.double #tshrb[$alpha$][$tau'$], Gamma, Omega$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Rv-ResBrw-Fresh],
      $Omega tack.r p =>^#kimmut tau, pi$,
      $#kw("no") bot, #kw("mut loan"), #kw("reserved borrow") in tau quad #strip_shared_loans($tau$) = tau'$,
      $alpha in.not Gamma quad Omega tack.r pi <- #tshrl[$alpha$][$tau$] => Omega'$,
      $Gamma, Omega tack.r #erbrw($p$) arrow.b.double #tresb[$alpha$][$tau'$], Gamma union {alpha}, Omega'$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Rv-ResBrw-Loaned],
      $Omega tack.r p =>^#kimmut #tshrl[$alpha$][$tau$], pi quad #strip_shared_loans($tau$) = tau'$,
      $Gamma, Omega tack.r #erbrw($p$) arrow.b.double #tresb[$alpha$][$tau'$], Gamma, Omega$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Rv-BoolNeg],
      $Gamma, Omega tack.r o p arrow.b.double sans("bool"), Gamma', Omega'$,
      $Gamma, Omega tack.r !o p arrow.b.double sans("bool"), Gamma', Omega'$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Rv-U32Add],
      $Gamma, Omega tack.r o p_1 arrow.b.double sans("u32"), Gamma_1, Omega_1 quad Gamma_1, Omega_1 tack.r o p_2 arrow.b.double sans("u32"), Gamma_2, Omega_2$,
      $Gamma, Omega tack.r o p_1 + o p_2 arrow.b.double sans("u32"), Gamma_2, Omega_2$,
    )) $),
    grid.cell(colspan: 2,
    $ #prooftree(rule(
      name: smallcaps[Rv-New],
      $Gamma, Omega tack.r o p arrow.b.double tau, Omega', Gamma'$,
      $Gamma, Omega tack.r #enew($o p$) arrow.b.double #tbox($tau$), Omega', Gamma'$,
    )) $),
  ),
  caption: [Rvalue evaluation rules],
)

== Assignment

TODO: rule for assignment. Several steps:
- evaluate the rvalue; gives: $tau$, $Gamma_1$, $Omega_1$
- read the destination place: check that no outer loans in the destination type $tau_d$. An outer loan is a loan that is not itself below a borrow or a box (i.e., a loan that is accessible directly through no pointer indirection). Can be defined as: given the path to the destination place, there is no sub-path accessing to a loan such that no strict sub-path of this sub-path accesses a borrow/box (introduce an auxiliary definition for that).
- $Gamma_1 tack.r kw("to_constraints")(tau_d) => Gamma_2$
- evaluate to: $Omega_1$

== Reorganization

TODO:
- promote reserved
- end borrow
- end loan
- substitute lifetime(s)
- introduce fresh lifetime
- remove lifetime
- add lifetime constraint
- remove lifetime constraint
- generally speaking: replace $Gamma$?
- strong update (subtype) (TODO: Sub-Cons-Adt + lifetime constraints)

== Statement Evaluation

TODO:
- nil
- sequence
- assignment
- if then else
- match
- drop
- TODO: add switch integer
- function call (TODO: add regions and types to grammar)
- return
- panic
- loop
- break
- continue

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

== Borrow-checking a function

TODO:

= Questions

- do we need to add a type inside bottom? I think it should be fine because of the compatibility relation.