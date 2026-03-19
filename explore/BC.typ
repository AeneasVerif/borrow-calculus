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

#import "@preview/curryst:0.6.0": rule, prooftree

// ── Proof tree wrapper ─────────────────────────────────────────────────────
// Curryst 0.6.0 places rule names to the right of the inference bar via the
// `name:` parameter, which makes wide rules even wider.  This wrapper renders
// the proof tree *without* a name and stacks a smallcaps label centered above
// it instead.  Callers pass plain content for `name:` (no need for smallcaps).
// We also bump `vertical-spacing` from the default to 0.5em so that rules with
// tall symbols (subscripts, accents, overlines) don't visually overlap the bar.
#let nrule(name: none, ..args) = {
  let tree = prooftree(rule(..args), vertical-spacing: 0.4em)
  if name != none {
    stack(dir: ttb, spacing: 0.6em, align(center, smallcaps(name)), tree)
  } else {
    tree
  }
}

// ── Helpers ─────────────────────────────────────────────────────────────────

/// Red warning box for important notes / TODOs.
#let warning(body) = block(
  fill: rgb("#ffe0e0"),
  inset: 0.8em,
  radius: 4pt,
  width: 100%,
  text(red, weight: "bold")[⚠ #body]
)

/// Orange todo box for pending work items.
#let todo(body) = block(
  fill: rgb("#fff3e0"),
  inset: 0.8em,
  radius: 4pt,
  width: 100%,
  text(orange.darken(20%), weight: "bold")[🔧 #body]
)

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

/// Dead lifetime: α†
#let ldead(lifetime) = $#lifetime^dagger$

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

/// Integer switch: switch p with n⃗ → s⃗
#let eswitch(p, cases) = $#kw("switch") #p #kw("with") #cases$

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

/// Moveable predicate: moveable(τ)
#let pmoveable(t) = $#box[#raw("moveable")$(#t)$]$

/// Assignable predicate: assignable(τ)
#let passignable(t) = $#box[#raw("assignable")$(#t)$]$

/// is_loan predicate
#let pisloan(t) = $#box[#raw("is_loan")$(#t)$]$

/// is_borrow predicate
#let pisborrow(t) = $#box[#raw("is_borrow")$(#t)$]$

/// is_box predicate
#let pisbox(t) = $#box[#raw("is_box")$(#t)$]$

/// strict_prefix predicate
#let pstrict_prefix(a, b) = $#a prec #b$

// ── Auxiliary functions ─────────────────────────────────────────────────────
/// Strip shared loans from a type
#let strip_shared_loans(t) = $#box[#raw("strip_shared_loans")$(#t)$]$

// ── Environment path projections ────────────────────────────────────────────
/// "dive into a loan" projection
#let ploan = $arrow.b$

/// Empty projection sequence: []
#let pempty = $bracket.l bracket.r$

/// Path concatenation operator: ⧺
#let pconcat = $plus.double$

// ── Judgement helpers ───────────────────────────────────────────────────────

/// Read path in environment: Ω[π] = τ
#let jread(omega, path, ty) = $#omega [#path] = #ty$

/// Read path from type: τ[Q] = τ'
#let jreadty(type, path, result) = $#type [#path] = #result$

/// Write path in environment: Ω[π := τ] = Ω'
#let jwrite(omega, path, ty, omega2) = $#omega [#path := #ty] = #omega2$

/// Write path in type: τ[Q := τ'] = τ''
#let jwritety(type, path, value, result) = $#type [#path := #value] = #result$

/// Access place: Ω ⊢ p ⇒^k τ, π
#let jaccess(omega, place, k, ty, path) = $#omega tack.r #place =>^#k #ty, #path$

/// Access projection: τ ⊢ P ⇒^k τ', Π
#let jaccessp(ty, projs, k, ty2, path) = $#ty tack.r #projs =>^#k #ty2, #path$

/// Evaluate operand/rvalue: Γ, Ω ⊢ e ⇓ τ, Γ', Ω'
#let jeval(gamma, omega, e, ty, gamma2, omega2) = $#gamma, #omega tack.r #e arrow.b.double #ty, #gamma2, #omega2$

/// Forgettable judgement: Γ, Λ ⊢ forgettable(τ)
#let jforget(gamma, outlived, ty) = $#gamma, #outlived tack.r #kw("forgettable") (#ty)$

/// Reorganization judgement: ⊢ Γ, Ω ⤳ Γ', Ω'
#let jreorg(gamma, omega, gamma2, omega2) = $tack.r #gamma, #omega arrow.r.triple #gamma2, #omega2$

// ── Auxiliary predicates (reorganization) ───────────────────────────────────

/// not_inside_shared_borrow(Ω, π): the type at π is not inside a shared borrow
#let pnot_inside_shared(omega, path) = $#box[#raw("not_inside_shared")$(#omega, #path)$]$

/// no_borrow_for(Ω, α): no borrow for lifetime α exists in Ω
#let pno_borrow_for(omega, l) = $#box[#raw("no_borrow_for")$(#omega, #l)$]$

/// alpha_not_in(α, Γ): α does not appear in Γ at all
#let palpha_not_in(l, gamma) = $#l in.not_("all") #gamma$

/// no_constraint_for(α, Γ): no constraint about α in Γ
#let pno_constraint(l, gamma) = $#box[#raw("no_constraint")$(#l, #gamma)$]$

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
    & #tcons($#ov($tau$)$) && "ADT constructor" \
    & #tmutl($alpha$, $tau$) && "mutable loan" \
    & #tshrl($alpha$, $tau$) && "shared loan" \
    & #tbot && "bottom (invalid) value" \
$
where:
$
  alpha, beta "lifetimes" \
  #lerased "erased lifetime" \
  #lstatic "static lifetime"
$

The first types are the obvious Rust types: literal types, variables, tuples, borrows, box and ADTs.
The types specific to our system:
- #tmutb($alpha$, $tau_"promised"$, $tau_"actual"$): mutable borrow. It differs from Rust's borrows in that it takes two types: $ tau_"actual"$ is the type of the value currently hold by the mutable borrow while $tau_"promised"$ is the type that must hold upon ending the borrow. The Rust type #stmutb($alpha$, $tau$) is syntactic sugar for #tmutb($alpha$, $tau$, $tau$): the currently held value has the same type as the promised value.
- #tmutl($alpha$, $tau$): mutable loan. The place is mutably loaned for lifetime $alpha$ and we get access to a value of type $tau$ upon ending the loan.
- #tshrl($alpha$, $tau$): shared loan for lifetime $alpha$. We retrieve full access to a value of type $tau$ upon ending the loan.
- #tbot: bottom, invalid value. For instance, a borrow that was ended or a value that was moved.
- #tcons($#ov($tau$)$): constructor application. We need this in addition to #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] to properly handle projections.

*Static lifetime*: we choose a lifetime identifier for #lstatic that we mark as #lfrozen(lstatic) in the lifetime context for the duration of program execution, meaning we can never end it (see below).

#todo[update the statements: we have a CFG, not an AST! In particular, we need to take the unwind paths into account. Or should we simply list all the cases that can go wrong (function call, panic, etc.) and borrow-check the equivalent of a function return when we reach them, to check that the context is well-formed?
For clarity when writing examples, the simplest will likely be to write snippets that use an AST, but containing unwind paths that refer to blocks (i.e., a CFG). As the unwind paths are quite simple, it should be quite easy to read.]

*Statements:*
$
  s ::=& &"               "& "statement" \
    & emptyset && "empty statement (nil)" \
    & #eseq($s$, $s$) && "sequence (cons)" \
    & #eassign($p$, $r v$) && "assignment" \
    & #eite($o p$, $s$, $s$) && "conditional" \
    & #ematch($p$, $#ov($C arrow.r s$)$) && "data type case analysis" \
    & #eswitch($p$, $#ov($n arrow.r s$)$) && "integer switch" \
    & #edrop($p$) && "drop" \
    & #ereturn && "function exit" \
    & #epanic && "unrecoverable error" \
    & #eloop($s$) && "loop" \
    & #ebreak($i$) | #econtinue($i$) && "break, continue to an outer loop" \
    & p := f chevron.l #ov($rho$), #ov($tau$) chevron.r (#ov($o p$)) && "function call" \
$

Variables and places:
$
  x &&& "variable" \
  p ::=& (x, P) && "place (variable and projections)" \
$

*Place projections:*
$
  P ::=& &"               "& "place projection sequence" \
    & #pempty && "empty" \
    & * :: P && "deref" \
    & .f :: P && "field selection" \
$

Notations like $(*x).f$ are syntactic sugar for $(x, * :: .f :: #pempty)$.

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
    & n_(sans("i32")) | n_(sans("u32")) | ... && "machine integer" \
$

*Top-level declarations:*
$
  cal(D) ::=& &"      "& "top-level declaration" \
    & #kw("fn") f chevron.l #ov($rho$), #ov($tau$) chevron.r
      (#ov($x$)_(#kw("arg")) : #ov($tau$))
      \{ #kw("let") (x_(#kw("ret")) : tau);
      #kw("let") (#ov($x$)_(#kw("local")) : #ov($tau$));
      s \}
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

An environment is a list of bindings. A binding has a type $tau$ and maps to a value. In our setting, values are themselves described by types, so a binding maps a variable $x$ of type $tau$ to a type $tau'$ that describes its current value. The type of the binding ($tau$) is fixed and never changes during evaluation — it is used for the compatibility relation below (e.g., when writing to a place, we check that the types are compatible in that they have the same size). The value ($tau'$) changes during evaluation as the variable is assigned to, borrowed, or moved.

*Notations:*
We use notation $Omega[x]$ for the type mapped to by $x$ in $Omega$ (this implicitly assumes that $x in Omega$), and notation $Omega[x := tau]$ for the environment where the mapping of $x$ is replaced with $tau$. We also use $Omega[x : tau]$ to indicate that $x$ has type $tau$ ($tau$ is the type in the binder, not the type mapped to by $x$). For instance: $Omega[x : tau] = tau'$ is equivalent to $x : tau arrow.r tau' in Omega$.

== Lifetimes

*Lifetime context* $Gamma$: a set of live lifetimes, frozen lifetimes, and lifetime constraints.
$
  gamma ::=& &"               "& "lifetime environment entries" \
    & alpha && "live lifetime" \
    & #lfrozen($alpha$) && "frozen lifetime (cannot be ended)" \
    & #ldead($alpha$) && "dead lifetime (has been ended)" \
    & alpha <= beta && "lifetime constraint" \
$
We use $alpha = beta$ as syntactic sugar for $alpha <= beta, beta <= alpha$ (for instance, $Gamma union {alpha = beta}$ is syntactic sugar for $Gamma union {alpha <= beta, beta <= alpha}$), and $alpha >= beta$ as syntactic sugar for $beta <= alpha$.
We freeze the #lstatic lifetime as well as all lifetimes that should outlive a function body, when borrow-checking a function.
Note that the lifetime context is not a multiset; this means that if $gamma in Gamma$ then $Gamma union {gamma} = Gamma$.

#warning[Not sure whether we should have an explicit token #ldead($alpha$) stating that a lifetime is dead, or simply say that a lifetime $alpha$ is dead if $alpha$ doesn't appear in the context]

*Lifetime constraint judgement:* $Gamma tack.r alpha <= beta$ and $Gamma tack.r alpha = beta$.
We use $Gamma tack.r alpha >= beta$ as syntactic sugar for $Gamma tack.r beta <= alpha$.
The relation $<=$ is a partial order and $=$ is an equivalence relation defined as $Gamma tack.r alpha = beta ::= alpha <= beta and beta <= alpha$.

The rules are:

// DONE:
// - add a "dead lifetime" element in the lifetime context, with notation: alpha^tombstone
// - in the lifetime constraint rules, add the following rules:
//   - Lft-Dead: alpha^tombstone in Gamma => Gamma |- alpha^tombstone
//   - Lft-Le-Dead: Gamma |- alpha^tombstone /\ Gamma |- beta <= alpha => Gamma |- beta^tombstone

#figure(
  grid(
    columns: 3,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Refl],
      $alpha in Gamma or #lfrozen($alpha$) in Gamma$,
      $Gamma tack.r alpha <= alpha$,
    ) $,
    $ #nrule(
      name: [Lft-Assum],
      $(alpha <= beta) in Gamma$,
      $Gamma tack.r alpha <= beta$,
    ) $,
    $ #nrule(
      name: [Lft-Trans],
      $Gamma tack.r alpha <= beta quad Gamma tack.r beta <= gamma$,
      $Gamma tack.r alpha <= gamma$,
    ) $,
    $ #nrule(
      name: [Lft-Eq],
      $Gamma tack.r alpha <= beta quad Gamma tack.r beta <= alpha$,
      $Gamma tack.r alpha = beta$,
    ) $,
  ),
  caption: [Lifetime constraint rules],
)

#v(1em)

The following rules handle erased lifetimes: they are used only when assigning to a value. See the #link(<par-erased-lifetimes>)[_Erased lifetimes_] paragraph for more explanations.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Erased-Le],
      $$,
      $Gamma tack.r #lerased <= alpha$,
    ) $,
    $ #nrule(
      name: [Lft-Le-Erased],
      $$,
      $Gamma tack.r alpha <= #lerased$,
    ) $,
  ),
  caption: [Lifetime constraint rules: erased lifetimes],
) <fig-lifetime-erased>

#v(1em)

// DONE: add hyperlinks to reorganization rules and forgettable rules
// DONE: how can we link to a rule? → link to the figure containing it
The following judgement assesses whether a lifetime is dead or not. A lifetime is considered dead if it is marked as dead or outlives a dead lifetime. Note that we are not allowed to kill a lifetime (i.e., transform a lifetime context from $Gamma union {alpha}$ to $Gamma union {ldead(alpha)}$) if it is outlived by a lifetime that is not dead (see the #link(<sec-reorganization>)[_Reorganization_] rules), but the rule #smallcaps[Lft-Le-Dead] (@fig-dead-lifetime) is necessary for some auxiliary judgements such as the #link(<sec-forgettable>)[_forgettable_] judgement.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Dead],
      $#ldead($alpha$) in Gamma$,
      $Gamma tack.r #ldead($alpha$)$,
    ) $,
    $ #nrule(
      name: [Lft-Le-Dead],
      $Gamma tack.r #ldead($alpha$) quad Gamma tack.r beta <= alpha$,
      $Gamma tack.r #ldead($beta$)$,
    ) $,
  ),
  caption: [Dead lifetime rules],
) <fig-dead-lifetime>

=== Environment path

// TODO (done): actually it can't be defined simply as a place: we need to add a projection ^
// that means "project into a loan" (go into a loan). Then update the access rules accordingly.

An environment path (not to be confused with the Rust notion of _place_) designates an element in an environment.
It extends place projection with a $#ploan$ projection that means "project into a loan".

*Path projections:*
$
  Pi ::=& &"               "& "path projection sequence" \
    & #pempty && "empty" \
    & * :: Pi && "deref" \
    & .f :: Pi && "field selection" \
    & #ploan :: Pi && "dive into a loan" \
$
$
  pi ::= (x, Pi)
$

In the Borrow Calculus, $P$ (place projections) and $Pi$ (path projections) differ only by the $#ploan$ projection.
They will further diverge once we introduce HLPL (High-Level Pointer Language).

We define two judgements for reading and writing at an environment path $pi$.

*Reading:* $#jread($Omega$, $pi$, $tau$)$ reads the type at path $pi$ in environment $Omega$.
Note that when $pi$ has an empty projection sequence (i.e., it is a variable), the way we write this notation may overload the variable lookup - this is fine as they semantically coincide.

*Writing:* $#jwrite($Omega$, $pi$, $tau$, $Omega'$)$ writes type $tau$ at path $pi$ in $Omega$, producing $Omega'$.
Similarly to the read path, when $pi$ is a variable $x$, this may overlap with the binding update notation $Omega[x := tau]$.

These are defined via auxiliary projection judgements on types.

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Path-Var],
      $Omega[x] = tau quad #jreadty($tau$, $Pi$, $tau'$)$,
      $#jread($Omega$, $(x, Pi)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Base],
      $$,
      $#jreadty($tau$, $#pempty$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Read-Deref-MutableBorrow],
      $#jreadty($tau_a$, $Pi$, $tau'$)$,
      $#jreadty($#tmutb[$rho$][$tau_p$][$tau_a$]$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Deref-SharedBorrow],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tshrb[$rho$][$tau$]$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Deref-Box],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tbox($tau$)$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tshrl[$rho$][$tau$]$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Field-Cons],
      $#jreadty($tau_f$, $Pi$, $tau'$)$,
      $#jreadty($#tcons($#ov($tau$)$)$, $.f :: Pi$, $tau'$)$,
    ) $,
  ),
  caption: [Read rules],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Path-Var],
      $Omega[x] = tau quad #jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwrite($Omega$, $(x, Pi)$, $tau'$, $Omega[x := tau'']$)$,
    ) $,
    $ #nrule(
      name: [Write-Base],
      $$,
      $#jwritety($tau$, $#pempty$, $tau'$, $tau'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Deref-MutableBorrow],
      $#jwritety($tau_a$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#tmutb[$rho$][$tau_p$][$tau_a$])$, $* :: Pi$, $tau'$, $#tmutb[$rho$][$tau_p$][$tau''$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Deref-SharedBorrow],
      $#jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#tshrb[$rho$][$tau$])$, $* :: Pi$, $tau'$, $#tshrb[$rho$][$tau''$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Deref-Box],
      $#jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#tbox($tau$))$, $* :: Pi$, $tau'$, $#tbox($tau''$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($#tshrl[$rho$][$tau$]$, $#ploan :: Pi$, $tau'$, $#tshrl[$rho$][$tau''$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Field-Cons],
      $#jwritety($tau_f$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#tcons($#ov($tau$)$))$, $.f :: Pi$, $tau'$, $#kw("Cons") #ov($tau$) [f := tau'']$)$,
    ) $),
  ),
  caption: [Write rules],
)

== Typing relations

We define two relations between types:
- $<=$: subtype
- $equiv$: equivalent type

=== Equivalence and subtyping

Subtyping ($Gamma tack.r tau_1 <= tau_2$) is driven by lifetime ordering. Lifetimes are _covariant_ in loans (a shorter lifetime is a subtype), and _contravariant_ in borrows (a longer lifetime is a subtype).

// DONE: rename the Type-... rules to EquivType-...
// DONE: rename the Sub-... rules to Subtype-...

// DONE: remove the rule for EquivType-Def and replace it with a definition
// DONE: add the following rules:
// - EquivType-Dead-MutLoan: Gamma |- alpha^tombstone => mut_loan alpha tau = tau
// - EquivType-Dead-SharedLoan: Gamma |- alpha^tombstone => shared_loan alpha tau = tau
// - EquivType-Dead-MutBorrow: Gamma |- alpha^tombstone => mut_borrow alpha (tau_0, tau_1) = bottom
// - EquivType-Dead-SharedBorrow: Gamma |- alpha^tombstone => shared_borrow alpha tau = bottom
// - EquivType-Dead-ReservedBorrow: Gamma |- alpha^tombstone => reserved_borrow alpha tau = bottom
// DONE: use full names instead of abbreviations (Shr -> Shared, Brw -> Borrow, etc.)

*Definition (type equivalence):* $Gamma tack.r tau_1 equiv tau_2 ::= Gamma tack.r tau_1 <= tau_2 and Gamma tack.r tau_2 <= tau_1$.

#warning[Double-check the inequality between current types in the Subtype-MutableBorrow rule: I think it's fine to have an inequality about the current type, and it's actually quite important to make the type-system usable, but I'm not sure how to justify that. Also double-check the loan rules (Subtype-MutableLoan, Subtype-SharedLoan): I think the inequalities are reversed with regards to the borrow rules.]

#warning[Add Subtype-Cons-Adt rule (that includes lifetime constraints)]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $Gamma tack.r tau <= tau$,
    ) $,
    [],
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r beta <= alpha quad Gamma tack.r tau_1' = tau_1 quad Gamma tack.r tau_2 <= tau_2'$,
      $Gamma tack.r #tmutb($alpha$, $tau_1$, $tau_2$) <= #tmutb($beta$, $tau_1'$, $tau_2'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r beta <= alpha quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tshrb($alpha$, $tau$) <= #tshrb($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha <= beta quad Gamma tack.r tau <= tau' quad Gamma tack.r tau' <= tau$,
      $Gamma tack.r #tmutl($alpha$, $tau$) <= #tmutl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha <= beta quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) <= #tshrl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tbox($tau$) <= #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $forall i. quad Gamma tack.r tau_i <= tau_i'$,
      $Gamma tack.r (#ov($tau$)) <= (#ov($tau'$))$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $"no loan, borrow" in tau$,
      $Gamma tack.r tau <= #tbot$,
    ) $,
    $ #nrule(
      name: [Subtype-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r tau_j equiv tau_j'$,
      $Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] <= #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [Subtype-Cons],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r #tcons($#ov($tau$)$) <= #tcons($#ov($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-MutableLoan],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tmutl($alpha$, $tau$) equiv tau$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-SharedLoan],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tshrl($alpha$, $tau$) equiv tau$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-MutableBorrow],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tmutb($alpha$, $tau_0$, $tau_1$) equiv #tbot$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-SharedBorrow],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tshrb($alpha$, $tau$) equiv #tbot$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-ReservedBorrow],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tresb($alpha$, $tau$) equiv #tbot$,
    ) $,
  ),
  caption: [Equivalence and subtyping rules (definitions)],
)

#v(1em)

// DONE: we need to add explanations about erased lifetimes.
// Erased lifetimes can only appear in the type of binders: they can never appear in a "type value" (i.e., in x : tau -> tau' they can appear in $tau$ but not $tau'$). The subtyping/equivalence rules that mention erased lifetimes are necessary because of the following reasons:
// - whenever we assign to a value, we must make sure that we do not update its type. For instance, we must make sure that we do not assign a u32 to a bool. So in theory we should check that the value $tau$ we assign to a place is a subtype of the type of that place.
// - however this causes issues with borrows. Consider the following example:
//   let x = 0; let y = 1; let p = &mut x; let pp = &mut p; *pp = &mut y;
//   The problem is that if we enforce that &mut y is a subtype of `*pp` at the moment we do the assignment, then the lifetimes of the borrows of x and y get unified, meaning that when retrieving access to x we need to end pp: the code doesn't borrow-check (while rustc successfully validates this code).
// - our solution is as follows: erased lifetimes allow doing a strong update of the binder. When writing to a place whose type contains erased lifetimes, we introduce fresh lifetimes for the erased lifetimes, then do unification (because of subtyping). As there is no point in tracking these lifetimes, we simply keep them as always erased.
// - something else important to mention is that it can happen that the type of a place does mention non erased lifetimes (that is, lifetimes bound in the function signature). In this situation, the fact that we enforce a subtyping relation is good, because the user will expect the lifetimes to be unified.
// - for this to work we need to add rules to the lifetime constraint judgement: put these rules in a figure after Figure 1 that you will name "Lifetime constraint rules: erased lifetimes". Put a comment that links to this paragraph. We need this figure to contain two rules:
//   - erased <= alpha
//   - alpha <= erased

*Erased lifetimes.* <par-erased-lifetimes> Erased lifetimes (#lerased) can only appear in the type of binders: they can never appear in a "type value" (i.e., in the binding $x : tau -> tau'$, they can appear in $tau$ but not in $tau'$). The subtyping and equivalence rules that mention erased lifetimes are necessary for the following reasons.

Whenever we assign to a value, we must make sure that we do not update its type. For instance, we must make sure that we do not assign a `u32` to a `bool`. So in theory we should check that the value type $tau$ we assign to a place is a subtype of the type of that place.

However this causes issues with borrows and lifetimes. Consider the following example:
```rust
let x = 0;
let y = 1;
let p = &mut x;
let pp = &mut p;
*pp = &mut y;
assert!(x == 0);
assert!(**pp == 1);
```
If we enforce that `&mut y` is a subtype of `*pp` when evaluating the assignment, then the lifetimes of the borrows of `x` and `y` get unified, meaning that when retrieving access to `x` we need to end `pp`: the code doesn't borrow-check while `rustc` successfully validates this code.

Our solution is as follows: in practice in the code above the types of the binders `p` and `pp` use erased lifetimes (`pp : &'_ mut &'_ mut u32`). In our semantics, we say that erased lifetimes allow doing a _strong update_ of the binder (i.e., modifying the type of the binder itself — not the type it maps to which is, in a sense, a value): when writing to a place whose type contains erased lifetimes, what we intuitively do is introduce fresh lifetimes for the erased lifetimes, then do unification (because of subtyping). Because the lifetimes are fresh, no constraints are actually introduced. As there is no point in tracking these lifetimes (they do not introduce constraints), we simply keep them as always erased. This allows us to accept the example above.

Something else important to mention is that the type of a place can mention non-erased lifetimes (that is, lifetimes bound in the function signature). In this situation, the fact that we enforce a subtyping relation is good, because the user will expect the lifetimes to be unified.

For this to work we need add rules about erased lifetimes in the lifetime constraint judgement (see @fig-lifetime-erased).

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Trans],
      $Gamma tack.r tau_1 <= tau_2 quad Gamma tack.r tau_2 <= tau_3$,
      $Gamma tack.r tau_1 <= tau_3$,
    ) $,
    $ #nrule(
      name: [EquivType-Refl],
      $$,
      $Gamma tack.r tau equiv tau$,
    ) $,
    $ #nrule(
      name: [EquivType-Sym],
      $Gamma tack.r tau_1 equiv tau_2$,
      $Gamma tack.r tau_2 equiv tau_1$,
    ) $,
    $ #nrule(
      name: [EquivType-Trans],
      $Gamma tack.r tau_1 equiv tau_2 quad Gamma tack.r tau_2 equiv tau_3$,
      $Gamma tack.r tau_1 equiv tau_3$,
    ) $,
    $ #nrule(
      name: [EquivType-MutableBorrow],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau_1 equiv tau_1' quad Gamma tack.r tau_2 equiv tau_2'$,
      $Gamma tack.r #tmutb($alpha$, $tau_1$, $tau_2$) equiv #tmutb($beta$, $tau_1'$, $tau_2'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-SharedBorrow],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tshrb($alpha$, $tau$) equiv #tshrb($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-MutableLoan],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tmutl($alpha$, $tau$) equiv #tmutl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-SharedLoan],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) equiv #tshrl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-Box],
      $Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tbox($tau$) equiv #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-Tuple],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r (#ov($tau$)) equiv (#ov($tau'$))$,
    ) $,
    $ #nrule(
      name: [EquivType-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r tau_j equiv tau_j'$,
      $Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] equiv #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [EquivType-Cons],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r #tcons($#ov($tau$)$) equiv #tcons($#ov($tau'$)$)$,
    ) $,
  ),
  caption: [Equivalence and subtyping (derived rules)],
)

=== Forgettable <sec-forgettable>
// DONE: add a big red comment saying that this is the one subtle judgement about which soundness will be hard to assess. In particular, the mutable borrow rule is the tricky one.
// DONE: define a judgement: Gamma, S |- forget(tau) where S is a set of "outlived" lifetimes (using Lambda for S). Rules:
// - type variables are forgettable
// - for box, tuple, cons: forgettable if the inner values/fields are forgettable
// - shared_borrow alpha tau:
//   forall beta in S, Gamma |- beta <= alpha
//   Gamma \{alpha} union {alpha^tombstone}, S union {alpha} |- forget(tau)
//   --------------
//   Gamma, S |- forget(shared_borrow alpha tau)
// - shared_loan alpha tau:
//   forall beta in S, Gamma |- beta <= alpha
//   Gamma \{alpha} union {alpha^tombstone}, S union {alpha} |- forget(tau)
//   --------------
//   Gamma, S |- forget(shared_loan alpha tau)
// - mut_borrow alpha (tau_0 | tau_1):
//   forall beta in S, Gamma |- beta <= alpha
//   Gamma \{alpha} union {alpha^tombstone}, S union {alpha} |- forget(tau_0)
//   Gamma \{alpha} union {alpha^tombstone} |- tau_1 <= tau_0
//   --------------
//   Gamma, S |- forget(mut_borrow alpha (tau_0 | tau_1))
// - mut_loan alpha tau:
//   forall beta in S, Gamma |- beta <= alpha
//   Gamma \{alpha} union {alpha^tombstone}, S union {alpha} |- forget(tau)
//   --------------
//   Gamma, S |- forget(mut_loan alpha tau)
// DONE: add the following examples. Explain that the rules are subtle because we want to support very general types, including borrows of loans (i.e., self-referential) types.
// - {beta <= alpha}, empty |- mut_borrow alpha (tau | mut_loan beta tau)
// - empty, empty |- mut_borrow alpha (mut_borrow beta tau | mut_borrow beta tau)

#warning[This is the one subtle judgement about which soundness will be hard to assess. In particular, the mutable borrow rule (Forgettable-MutableBorrow) is the tricky one.]

We define the judgement $#jforget($Gamma$, $Lambda$, $tau$)$, where $Lambda$ is a set of _outlived_ lifetimes. Intuitively, a type is forgettable if we can soundly forget a value of that type without violating the borrow-checking invariants. This is the important rule to overwrite values when performing an assignment: when doing so we have to make sure we do not forget lifetime constraints. The rules are subtle because we want to support very general types, including borrows of loans (i.e., self-referential types).

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Var],
      $$,
      $#jforget($Gamma$, $Lambda$, $a$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforget($Gamma$, $Lambda$, $bot$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforget($Gamma$, $Lambda$, $tau_(l i t)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforget($Gamma$, $Lambda$, $tau$)$,
      $#jforget($Gamma$, $Lambda$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i. quad #jforget($Gamma$, $Lambda$, $tau_i$)$,
      $#jforget($Gamma$, $Lambda$, $(#ov($tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Cons],
      $forall i. quad #jforget($Gamma$, $Lambda$, $tau_i$)$,
      $#jforget($Gamma$, $Lambda$, $#tcons($#ov($tau$)$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $forall beta in Lambda. quad Gamma tack.r beta <= alpha quad quad #jforget($(Gamma without {alpha}) union {#ldead($alpha$)}$, $Lambda union {alpha}$, $tau$)$,
      $#jforget($Gamma$, $Lambda$, $#tshrb($alpha$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $forall beta in Lambda. quad Gamma tack.r beta <= alpha quad quad #jforget($(Gamma without {alpha}) union {#ldead($alpha$)}$, $Lambda union {alpha}$, $tau$)$,
      $#jforget($Gamma$, $Lambda$, $#tshrl($alpha$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $forall beta in Lambda. quad Gamma tack.r beta <= alpha quad quad #jforget($(Gamma without {alpha}) union {#ldead($alpha$)}$, $Lambda union {alpha}$, $tau_0$) quad quad (Gamma without {alpha}) union {#ldead($alpha$)} tack.r tau_1 <= tau_0$,
      $#jforget($Gamma$, $Lambda$, $#tmutb($alpha$, $tau_0$, $tau_1$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $forall beta in Lambda. quad Gamma tack.r beta <= alpha quad quad #jforget($(Gamma without {alpha}) union {#ldead($alpha$)}$, $Lambda union {alpha}$, $tau$)$,
      $#jforget($Gamma$, $Lambda$, $#tmutl($alpha$, $tau$)$)$,
    ) $),
  ),
  caption: [Forgettable rules],
)

*Examples:*

- $#jforget(${alpha <= beta}$, $emptyset$, $#tmutb($alpha$, $#tmutb($beta$, $tau$, $tau$)$, $#tmutb($beta$, $tau$, $tau$)$)$)$: the usual constraints about nested mutable borrows.

- $#jforget(${beta <= alpha}$, $emptyset$, $#tmutb($alpha$, $tau$, $#tmutl($beta$, $tau$)$)$)$: in this case we want to force the inner loan to end before the outer borrow.

- $#jforget(${alpha <= beta}$, $emptyset$, $#tmutb($alpha$, $#tmutl($beta$, $tau$)$, $#tmutl($beta$, $tau$)$)$)$: however in this case (self-referential type) it's the contrary!

=== Type projections

// TODO: define the relation "projected type" Γ ⊢ P(τ) : τ' (after applying
// a path on a type τ we get type τ'). Define it as a set of rules. The
// important rules are:
// - application of a projection to a constructor: simply project the
//   appropriate field
// - application of a projection to an ADT: expand the ADT to the appropriate
//   constructor, and continue with the constructor rule

Type projection ($Gamma tack.r tau[P] : tau'$) computes the type obtained by following place projections $P$ into a type $tau$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Proj-Base],
      $$,
      $Gamma tack.r tau[#pempty] : tau$,
    ) $,
    $ #nrule(
      name: [Proj-Deref-MutableBorrow],
      $Gamma tack.r tau_"actual" [P] : tau'$,
      $Gamma tack.r (#tmutb($alpha$, $tau_"promise"$, $tau_"actual"$))[* :: P] : tau'$,
    ) $,
    $ #nrule(
      name: [Proj-Deref-SharedBorrow],
      $Gamma tack.r tau[P] : tau'$,
      $Gamma tack.r (#tshrb($alpha$, $tau$))[* :: P] : tau'$,
    ) $,
    $ #nrule(
      name: [Proj-Deref-Box],
      $Gamma tack.r tau[P] : tau'$,
      $Gamma tack.r (#tbox($tau$))[* :: P] : tau'$,
    ) $,
    $ #nrule(
      name: [Proj-Field-Tuple],
      $Gamma tack.r tau_i [P] : tau'$,
      $Gamma tack.r (#ov($tau$))[.i :: P] : tau'$,
    ) $,
    $ #nrule(
      name: [Proj-Field-Cons],
      $Gamma tack.r tau_f [P] : tau'$,
      $Gamma tack.r (#tcons($#ov($tau$)$))[.f :: P] : tau'$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Proj-Field-Adt],
      $C_j in #tadt[$Tau$][$#ov($rho$)$][$#ov($tau$)$] quad #ov($sigma$) = #ov($tau$) [#ov($rho'$) \/ #ov($rho$), #ov($tau'$) \/ #ov($alpha$)] quad Gamma tack.r (#tcons($#ov($sigma$)$))[.f :: P] : tau''$,
      $Gamma tack.r (#tadt[$Tau$][$#ov($rho'$)$][$#ov($tau'$)$])[.f :: P] : tau''$,
    ) $),
  ),
  caption: [Type projection rules],
)

== Access (read/write)

// TODO (done): define the access judgements
// - the place access judgement Ω ⊢ x :: P ⇒^k τ, π states that x :: P is accessible with capability k, and the access path is π.
// - this judgement should be defined in terms of an auxiliary projection access judgement that projects a type (not a full place)
// Importantly: we can dive into shared borrows and loans only if we have the immut capability.
// We can only project fields of constructors (we can't project the field of a non-expanded ADT).

An access is controled by a capability $k in {#kmut, #kimmut}$.
The place access judgement $#jaccess($Omega$, $p$, $k$, $tau$, $pi$)$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
It is defined in terms of an auxiliary _projection access_ judgement $#jaccessp($tau$, $P$, $k$, $tau'$, $Pi$)$ that takes a type $tau$ and place projections $P$, and produces the
accessed type $tau'$ and path projections $Pi$.
We can dive into shared borrows only with the #kimmut capability.
Shared loans are transparent: when the remaining place $P$ is non-empty and the capability is #kimmut, we silently enter the loan (recording $#ploan$ in $Pi$).
Mutable loans block access entirely.
We can only project fields of constructors (not of a non-expanded ADT).

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [AccessPlace],
      $Omega[x] = tau quad #jaccessp($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccess($Omega$, $(x, P)$, $k$, $tau'$, $(x, Pi)$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Base],
      $$,
      $#jaccessp($tau$, $#pempty$, $k$, $tau$, $#pempty$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-Deref-Box],
      $#jaccessp($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessp($#tbox($tau$)$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-Deref-MutableBorrow],
      $#jaccessp($tau_a$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessp($#tmutb[$rho$][$tau_p$][$tau_a$]$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-Deref-SharedBorrow],
      $#jaccessp($tau$, $P$, $#kimmut$, $tau'$, $Pi$)$,
      $#jaccessp($#tshrb[$rho$][$tau$]$, $* :: P$, $#kimmut$, $tau'$, $* :: Pi$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-SharedLoan],
      $P != #pempty quad #jaccessp($tau$, $P$, $#kimmut$, $tau'$, $Pi$)$,
      $#jaccessp($#tshrl[$rho$][$tau$]$, $P$, $#kimmut$, $tau'$, $#ploan :: Pi$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-Field-Tuple],
      $#jaccessp($tau_i$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessp($(#ov($tau$))$, $.i :: P$, $k$, $tau'$, $.i :: Pi$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-Field-Cons],
      $#jaccessp($tau_f$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessp($#tcons($#ov($tau$)$)$, $.f :: P$, $k$, $tau'$, $.f :: Pi$)$,
    ) $),
  ),
  caption: [Access rules],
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

We define the evaluation of operands with the judgement $#jeval($Gamma$, $Omega$, $o p$, $tau$, $Gamma'$, $Omega'$)$: operand $o p$ in environment $Omega$ and lifetime context $Gamma$ evaluates to type $tau$, producing the new environment $Omega'$ and lifetime context $Gamma'$.

This requires a predicate on types to determine whether they are copyable.

=== Copyable types

#todo[remove the ADT case, remove the copy modifier from type declarations (this takes us into trait territory, we don't want that)]

We define the $#pcopy($tau$)$ predicate for _copyable_ types.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#pcopy($tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $$,
      $#pcopy($#tshrb($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #pcopy($tau_i$)$,
      $#pcopy($(#ov($tau$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-Adt],
      $#kw("copy") #kw("type") T ... in cal(C) quad forall i. quad #pcopy($tau_i$)$,
      $#pcopy($#tadt[$T$][$#ov($alpha$)$][$#ov($tau$)$]$)$,
    ) $,
  ),
  caption: [Copyable types],
)

where $tau_"lit"$ ranges over literal types (#kw("bool"), #kw("i32"), #kw("u32"), ...).

=== Moveable and Assignable
// DONE: Define a moveable predicate. A value can be moved if it does not contain "outer loans" in the following sense:
// - forall pi, if tau[pi] is a loan, then there exists a strict prefix pi' of pi s.t.: tau[pi] is a borrow or a box.
//   This means that a value can be moved if loans only appear behind a pointer indirection.
//   Add a comment stating that to properly handle ADTs we will need information about the way they use their signature (in particular, is a type parameter used behind a box/borrow) but for now we don't do it for the purpose of simplicity.
// DONE: define an assignable predicate. A value tau can be assigned to (i.e., overwritten) if it satisfies assignable(tau). The definition:
// - forall pi, if tau[pi] is a loan, then there exists a strict prefix pi' of pi s.t.: tau[pi] is a borrow
//   We need something stronger than moveable because intuitively if we overwrite a box we are allowed to drop it, meaning if this box contains a loan we need to end it first. Add a big red box saying that we will actually need to adjust that depending on how we handle the semantics of drops in the future.

// DONE: the formal definition of "pi' is strict prefix of pi" is: exists pi'', pi'' <> [] /\ pi = pi' ++ pi''
// DONE: introduce a predicate is_borrow: is_borrow(tau) <-> tau = mut_borrow ... \/ tau = shared_borrow ...
// DONE: similarly, introduce a predicate is_box
// DONE: use these predicates in the definitions below

*Definition (strict prefix):* $#pstrict_prefix($pi'$, $pi$) ::= exists pi'', pi'' eq.not #pempty and pi = pi' #pconcat pi''$.

*Definition ($#box[#raw("is_loan")]$):* $#pisloan($tau$) ::= exists alpha, tau', tau = #tmutl($alpha$, $tau'$) or tau = #tshrl($alpha$, $tau'$)$.

*Definition ($#box[#raw("is_borrow")]$):* $#pisborrow($tau$) ::= exists alpha, tau', tau = #stmutb($alpha$, $tau'$) or tau = #tshrb($alpha$, $tau'$) or tau = #tresb($alpha$, $tau'$)$.

*Definition ($#box[#raw("is_box")]$):* $#pisbox($tau$) ::= exists tau', tau = #tbox($tau'$)$.

*Definition (moveable):* $#pmoveable($tau$) ::= forall pi, #pisloan($tau[pi]$) arrow.r.double exists pi', #pstrict_prefix($pi'$, $pi$) and (#pisborrow($tau[pi']$) or #pisbox($tau[pi']$))$.

A type is moveable if all loans appear behind a pointer indirection (a borrow or a box).

Note: to properly handle ADTs, we would need information about the way they use their type parameters (in particular, whether a type parameter is used behind a box or borrow). For simplicity, we do not model this here.

*Definition (assignable):* $#passignable($tau$) ::= forall pi, #pisloan($tau[pi]$) arrow.r.double exists pi', #pstrict_prefix($pi'$, $pi$) and #pisborrow($tau[pi']$)$.

A type is assignable (i.e., can be overwritten) if all loans appear behind a borrow (not a box). This is stronger than moveable because overwriting a box entails dropping it, which would require ending any loan inside.

#warning[The assignable predicate will need to be adjusted depending on how we handle the semantics of drops in the future.]

=== Operand evaluation rules

// DONE: similarly to the rules about evaluating borrows, we want several rules for the move:
// - one general rule that only requires that the value is moveable
// - a more precise rule for the move actually used by rustc that also requires the value to not contain bottom
// - put the general rule in the main figure
// - add another figure for the derived rules where you put the more precise rule.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Move-General],
      $#jaccess($Omega$, $p$, $#kmut$, $tau$, $pi$) quad #pmoveable($tau$)$,
      $#jwrite($Omega$, $pi$, $bot$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#emove($p$)$, $tau$, $Gamma$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Copy],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$) quad #pcopy($tau$)$,
      $#jeval($Gamma$, $Omega$, $#ecopy($p$)$, $tau$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jeval($Gamma$, $Omega$, $l i t$, $tau_(l i t)$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $forall i. quad #jeval($Gamma_(i-1)$, $Omega_(i-1)$, $o p_i$, $tau_i$, $Gamma_i$, $Omega_i$)$,
      $#jeval($Gamma_0$, $Omega_0$, $C(o p_1, ..., o p_n)$, $#tcons($tau_1, ..., tau_n$)$, $Gamma_n$, $Omega_n$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Tuple],
      $forall i. quad #jeval($Gamma_(i-1)$, $Omega_(i-1)$, $o p_i$, $tau_i$, $Gamma_i$, $Omega_i$)$,
      $#jeval($Gamma_0$, $Omega_0$, $(o p_1, ..., o p_n)$, $(tau_1, ..., tau_n)$, $Gamma_n$, $Omega_n$)$,
    ) $),
  ),
  caption: [Operand evaluation rules],
) <fig-operand-eval>

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Move],
      $#jaccess($Omega$, $p$, $#kmut$, $tau$, $pi$)$,
      $#kw("no") bot, #kw("loan"), #kw("reserved borrow") in tau$,
      $#jwrite($Omega$, $pi$, $bot$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#emove($p$)$, $tau$, $Gamma$, $Omega'$)$,
    ) $),
  ),
  caption: [Derived operand evaluation rules],
) <fig-operand-derived>

*Remark:* similarly to the borrowing rules, we provide two sets of rules for moving values. The general rule (Op-Move-General in @fig-operand-eval) only requires that the type is moveable. The derived rule (Op-Move in @fig-operand-derived) additionally requires the absence of $bot$, loans, and reserved borrows — this matches rustc's current behavior. We allow moving values from under mutable borrows: in order to make this sound we borrow-check the unwind paths.

== Rvalue

The evaluation of rvalues uses the same judgement as operands: $#jeval($Gamma$, $Omega$, $r v$, $tau$, $Gamma'$, $Omega'$)$.
Note that operands are also rvalues. We only show an excerpt of the rules for unary and binary operations.

// DONE: we don't actually need to enforce the constraint about the fact that borrowed values do not contain loans:
// - Move the rules about creating mutable/shared/reserved borrows to a new figure "Derived borrowing rules".
// - Introduce similar rules back in "Rvalue evaluation rules" but with no constraints about the borrowed value τ. Name these "Rv-MutableBorrow-General", etc.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow-General],
      $#jaccess($Omega$, $p$, $#kmut$, $tau$, $pi$) quad alpha in.not Gamma$,
      $#jwrite($Omega$, $pi$, $#tmutl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#embrw($p$)$, $#tmutb[$alpha$][$tau$][$tau$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh-General],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$)$,
      $alpha in.not Gamma quad #jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$alpha$][$tau$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loaned-General],
      $#jaccess($Omega$, $p$, $#kimmut$, $#tshrl[$alpha$][$tau$]$, $pi$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$alpha$][$tau$]$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-ReservedBorrow-Fresh-General],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$)$,
      $alpha in.not Gamma quad #jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#erbrw($p$)$, $#tresb[$alpha$][$tau$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-ReservedBorrow-Loaned-General],
      $#jaccess($Omega$, $p$, $#kimmut$, $#tshrl[$alpha$][$tau$]$, $pi$)$,
      $#jeval($Gamma$, $Omega$, $#erbrw($p$)$, $#tresb[$alpha$][$tau$]$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jeval($Gamma$, $Omega$, $o p$, $sans("bool")$, $Gamma'$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $!o p$, $sans("bool")$, $Gamma'$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-U32Add],
      $#jeval($Gamma$, $Omega$, $o p_1$, $sans("u32")$, $Gamma_1$, $Omega_1$) quad #jeval($Gamma_1$, $Omega_1$, $o p_2$, $sans("u32")$, $Gamma_2$, $Omega_2$)$,
      $#jeval($Gamma$, $Omega$, $o p_1 + o p_2$, $sans("u32")$, $Gamma_2$, $Omega_2$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-New],
      $#jeval($Gamma$, $Omega$, $o p$, $tau$, $Omega'$, $Gamma'$)$,
      $#jeval($Gamma$, $Omega$, $#enew($o p$)$, $#tbox($tau$)$, $Omega'$, $Gamma'$)$,
    ) $),
  ),
  caption: [Rvalue evaluation rules],
) <fig-rvalue-eval>

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jaccess($Omega$, $p$, $#kmut$, $tau$, $pi$)$,
      $#kw("no") bot, #kw("loan"), #kw("reserved borrow") in tau quad alpha in.not Gamma$,
      $#jwrite($Omega$, $pi$, $#tmutl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#embrw($p$)$, $#tmutb[$alpha$][$tau$][$tau$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$)$,
      $#kw("no") bot, #kw("mut loan"), #kw("reserved borrow") in tau quad #strip_shared_loans($tau$) = tau'$,
      $alpha in.not Gamma quad #jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$alpha$][$tau'$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loaned],
      $#jaccess($Omega$, $p$, $#kimmut$, $#tshrl[$alpha$][$tau$]$, $pi$)$,
      $#kw("no") bot, #kw("mut loan"), #kw("reserved borrow") in tau quad #strip_shared_loans($tau$) = tau'$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$alpha$][$tau'$]$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-ReservedBorrow-Fresh],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$)$,
      $#kw("no") bot, #kw("mut loan"), #kw("reserved borrow") in tau quad #strip_shared_loans($tau$) = tau'$,
      $alpha in.not Gamma quad #jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#erbrw($p$)$, $#tresb[$alpha$][$tau'$]$, $Gamma union {alpha}$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-ReservedBorrow-Loaned],
      $#jaccess($Omega$, $p$, $#kimmut$, $#tshrl[$alpha$][$tau$]$, $pi$)$,
      $#kw("no") bot, #kw("mut loan"), #kw("reserved borrow") in tau quad #strip_shared_loans($tau$) = tau'$,
      $#jeval($Gamma$, $Omega$, $#erbrw($p$)$, $#tresb[$alpha$][$tau'$]$, $Gamma$, $Omega$)$,
    ) $),
  ),
  caption: [Derived borrowing rules],
) <fig-derived-borrowing>

*Remark:* we provide two sets of rules to evaluate borrows: the rules in @fig-rvalue-eval are general rules that go beyond what the current borrow-checker can do, while the rules in @fig-derived-borrowing are derived rules that match closely rustc's behavior. For mutable borrows in particular, we actually don't need to forbid the presence of a $bot$ or loans inside the value, and we will need this to be allowed in some cases (for instance, self-referential types will require borrowing loans).

== Assignment

// DONE: rule for assignment. Several steps:
// - evaluate the rvalue; gives: $tau$, $Gamma_1$, $Omega_1$
// - read the type at destination place (path: pi_dest, type: tau_dest): must be assignable, and must be forgettable
// - the final environment is $Omega_1$ where we update pi_dest with tau

The assignment rule $#eassign($p$, $r v$)$ proceeds in three steps:
+ Evaluate the rvalue $r v$, producing a type $tau_"rv"$, an updated lifetime context $Gamma_1$, and an updated environment $Omega_1$.
+ Access the destination place $p$ for writing, obtaining its current type $tau_"dest"$ and environment path $pi_"dest"$. The type $tau_"dest"$ must be assignable (no outer loans except behind borrows) and forgettable (the old value can be safely discarded).
+ Write $tau_"rv"$ at path $pi_"dest"$ in $Omega_1$, producing the final environment $Omega_2$.

#figure(
  $ #nrule(
    name: [Eval-Assign],
    $#jeval($Gamma$, $Omega$, $r v$, $tau_"rv"$, $Gamma_1$, $Omega_1$) quad #jaccess($Omega_1$, $p$, $#kmut$, $tau_"dest"$, $pi_"dest"$)$,
    $#passignable($tau_"dest"$) quad #jforget($Gamma_1$, $Lambda$, $tau_"dest"$) quad #jwrite($Omega_1$, $pi_"dest"$, $tau_"rv"$, $Omega_2$)$,
    $Gamma, Omega tack.r #eassign($p$, $r v$) arrow.b.double Gamma_1, Omega_2$,
  ) $,
  caption: [Assignment rule],
)

== Reorganization <sec-reorganization>

// DONE: implement the following rules in a new figure "Reorganization rules". Prefix the rule names with "Reorg". You'll need to introduce a Reorg judgement:
//   $tack.r Gamma, Omega arrow.r.triple Gamma', Omega'$
//
// Some notes about the notions we use in the rules. You can introduce auxiliary definitions for those if needed.
// - tau not inside a borrow means:
//   - given pi the path at which tau is
//   - there is no strict-prefix pi' of pi such that the type at pi' is a borrow
//   The definitions are similar for loan, box, etc.
// - no borrow exists/no borrow in environment Omega means: forall pi, Omega[pi] not a borrow. We use similar notions for the other types (loan, etc.).
// - no other borrow exists for alpha: if we consider borrow at path pi, there for all pi' <> pi, type at pi' is not a borrow for alpha
// - alpha does not appear in Gamma means:
//   - alpha, frozen(alpha), alpha^tombstone notin Gamma
//   - there is no beta s.t.: alpha <= beta or beta <= alpha in Gamma
// - no constraint about alpha in Gamma means:
//   - there is no beta s.t.: alpha <= beta or beta <= alpha in Gamma
//
// Rules to implement (note that each point may be for several rules - for instance,  a rule about loans requires a rule for shared loans and a rule for mut loans):
// - base case: $tack.r Gamma, Omega arrow.r.triple Gamma, Omega$
// - transitivity of reorg
// - end borrow:
//   - rule for mut borrows:
//     - can end mut_borrow alpha tau0 tau1 if: tau1 <= tau0
//     - borrow not inside a shared borrow or a shared loan
//   - rule for shared borrows: can end if not inside a shared borrow or a shared loan
// - end lifetime alpha:
//   - no borrow exists for this lifetime (no shared_borrow alpha tau, no mut_borrow alpha (tau0, tau1))
//   - alpha in Gamma
//   - there is no beta <> alpha s.t.: Gamma |- beta <= alpha
//   - can update Gamma to (Gamma \ {alpha}) union {alpha^tombstone}
// - end loan for lifetime alpha:
//   Omega[pi] = loan alpha tau
//   Gamma |- alpha^tombstone
//   ------------------------
//   |- Gamma, Omega => Gamma, Omega[pi] := bottom
// - substitute lifetime(s):
//   Omega[pi] = borrow alpha
//   Gamma |- alpha = beta
//   ---------------------
//   Gamma, Omega => Gamma, Omega[pi] := borrow beta
//   (we need this rule for shared and mut borrows, and similar rules for loans)
// - introduce fresh lifetime:
//   alpha does not appear in Gamma
//   ------------------------------
//   |- Gamma, Omega => Gamma union {alpha}, Omega
// - clear dead lifetime (allows forgetting about useless, dead lifetimes):
//   - no constraint about alpha in Gamma
//   - alpha^tombstone in Gamma
//   |- Gamma, Omega => Gamma \ {alpha^tombstone}, Omega
// - add lifetime constraint:
//   beta or frozen(beta) in Gamma
//   -----------------------------
//   |- Gamma, Omega => Gamma U {alpha <= beta}, Omega
// - clear lifetime constraint (for redundant constraints):
//   Gamma |- alpha <= beta
//   ----------------------
//   Gamma U {alpha <= beta}, Omega => Gamma, Omega
// - subtype (subtype):
//   Omega[x] = pi
//   Gamma |- pi <= pi'
//   ------------------
//   Gamma, Omega => Gamma, Omega[x] := pi'
// - forget a shared loan inside a shared borrow (necessary for the shared/reserved borrow rules):
//   Omega[pi] = shared_borrow alpha tau
//   Omega[pi ++ pi'] = shared_loan alpha' tau'
//   -----------------------------------------------
//   Gamma, Omega => Gamma, Omega[pi ++ pi'] := tau'
//   (add a warning about this rule: we may need to add premises)

The reorganization judgement $#jreorg($Gamma$, $Omega$, $Gamma'$, $Omega'$)$ describes how the lifetime context and environment can be reorganized between evaluation steps. This is a non-deterministic relation: multiple reorganization steps may be applied in sequence.

We use the following auxiliary definitions:

$#pnot_inside_shared($Omega$, $pi$)$ means that path $pi$ does not appear inside a shared loan or a shared borrow:

*Definition ($#box[#raw("not_inside_shared")]$):* $#pnot_inside_shared($Omega$, $pi$) ::= forall pi', #pstrict_prefix($pi'$, $pi$) arrow.r.double Omega[pi'] eq.not #tshrb($dot$, $dot$) and Omega[pi'] eq.not #tshrl($dot$, $dot$)$.

$#pno_borrow_for($Omega$, $alpha$)$ means that there is no borrow for lifetime $alpha$ in environment $Omega$:

*Definition ($#box[#raw("no_borrow_for")]$):* $#pno_borrow_for($Omega$, $alpha$) ::= forall pi, Omega[pi] eq.not #stmutb($alpha$, $dot$) and Omega[pi] eq.not #tshrb($alpha$, $dot$) and Omega[pi] eq.not #tresb($alpha$, $dot$)$.

$#palpha_not_in($alpha$, $Gamma$)$ means that $alpha$ doesn't appear _anywhere_ in $Gamma$ (it is not a live, frozen or dead lifetime, and is not used in any bounds):

*Definition ($alpha in.not_("all") Gamma$):* $#palpha_not_in($alpha$, $Gamma$) ::= alpha in.not Gamma and #lfrozen($alpha$) in.not Gamma and #ldead($alpha$) in.not Gamma and forall beta, (alpha <= beta) in.not Gamma and (beta <= alpha) in.not Gamma$.

$#pno_constraint($alpha$, $Gamma$)$ states that no lifetime constraint of $Gamma$ refers to lifetime $alpha$:

*Definition ($#box[#raw("no_constraint")]$):* $#pno_constraint($alpha$, $Gamma$) ::= forall beta, (alpha <= beta) in.not Gamma and (beta <= alpha) in.not Gamma$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    // ── Base and transitivity ──
    $ #nrule(
      name: [Reorg-Refl],
      $$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Trans],
      $#jreorg($Gamma$, $Omega$, $Gamma_1$, $Omega_1$)$,
      $#jreorg($Gamma_1$, $Omega_1$, $Gamma'$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    // ── End borrows ──
    $ #nrule(
      name: [Reorg-EndMutableBorrow],
      $#jread($Omega$, $pi$, $#tmutb($alpha$, $tau_0$, $tau_1$)$)$,
      $#pnot_inside_shared($Omega$, $pi$)$,
      $Gamma tack.r tau_1 <= tau_0$,
      $#jwrite($Omega$, $pi$, $#tbot$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-EndSharedBorrow],
      $#jread($Omega$, $pi$, $#tshrb($alpha$, $tau$)$)$,
      $#pnot_inside_shared($Omega$, $pi$)$,
      $#jwrite($Omega$, $pi$, $#tbot$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    // ── End lifetime ──
    $ #nrule(
      name: [Reorg-EndLifetime],
      $alpha in Gamma$,
      $#pno_borrow_for($Omega$, $alpha$)$,
      $exists.not beta eq.not alpha, Gamma tack.r beta <= alpha$,
      $#jreorg($Gamma$, $Omega$, $(Gamma without {alpha}) union {#ldead($alpha$)}$, $Omega$)$,
    ) $,
    // ── End loans ──
    $ #nrule(
      name: [Reorg-EndMutableLoan],
      $#jread($Omega$, $pi$, $#tmutl($alpha$, $tau$)$)$,
      $Gamma tack.r #ldead($alpha$)$,
      $#jwrite($Omega$, $pi$, $tau$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-EndSharedLoan],
      $#jread($Omega$, $pi$, $#tshrl($alpha$, $tau$)$)$,
      $Gamma tack.r #ldead($alpha$)$,
      $#jwrite($Omega$, $pi$, $tau$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    // ── Substitute lifetimes ──
    $ #nrule(
      name: [Reorg-SubstLft-MutableBorrow],
      $#jread($Omega$, $pi$, $#tmutb($alpha$, $tau_0$, $tau_1$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#tmutb($beta$, $tau_0$, $tau_1$)$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLft-SharedBorrow],
      $#jread($Omega$, $pi$, $#tshrb($alpha$, $tau$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#tshrb($beta$, $tau$)$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLft-ReservedBorrow],
      $#jread($Omega$, $pi$, $#tresb($alpha$, $tau$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#tresb($beta$, $tau$)$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLft-MutableLoan],
      $#jread($Omega$, $pi$, $#tmutl($alpha$, $tau$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#tmutl($beta$, $tau$)$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLft-SharedLoan],
      $#jread($Omega$, $pi$, $#tshrl($alpha$, $tau$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#tshrl($beta$, $tau$)$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    // ── Introduce fresh lifetime ──
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    // ── Clear dead lifetime ──
    $ #nrule(
      name: [Reorg-ClearDeadLifetime],
      $#ldead($alpha$) in Gamma$,
      $#pno_constraint($alpha$, $Gamma$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma without {#ldead($alpha$)}$, $Omega$)$,
    ) $,
    // ── Add / clear lifetime constraints ──
    $ #nrule(
      name: [Reorg-AddConstraint],
      $beta in Gamma or #lfrozen($beta$) in Gamma$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-ClearConstraint],
      $Gamma tack.r alpha <= beta$,
      $#jreorg($Gamma union {alpha <= beta}$, $Omega$, $Gamma$, $Omega$)$,
    ) $,
    // ── Subtype ──
    $ #nrule(
      name: [Reorg-Subtype],
      $Omega[x] = tau$,
      $Gamma tack.r tau <= tau'$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega[x := tau']$)$,
    ) $,
    // ── Forget shared loan inside shared borrow ──
    $ #nrule(
      name: [Reorg-ForgetSharedLoan],
      $#jread($Omega$, $pi$, $#tshrb($alpha$, $tau$)$)$,
      $#jread($Omega$, $pi #pconcat pi'$, $#tshrl($alpha'$, $tau'$)$)$,
      $#jwrite($Omega$, $pi #pconcat pi'$, $tau'$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
  ),
  caption: [Reorganization rules],
) <fig-reorganization>


#warning[I'm not super happy about the #smallcaps[Reorg-ForgetSharedLoan] rule, which is a bit ad-hoc (we need it only to allow erasing shared loans when doing copies) and may need additional premises to be sound.]


#warning[
We need to update the definition of reserved borrows. I think we need loans to optionally have a unique identifier (and reorg rule to forget it?).

After that, rule promote reserved (reserved_borrow alpha tau):
- no other borrow for alpha in environment
- there exists a unique loan for alpha in environment, and it is shared: shared_loan alpha tau
- update reserved_borrow alpha to mut_borrow alpha (tau|tau)
]

#warning[
  Something to consider: if $Gamma$ is equivalent to $Gamma'$ (in terms of what it implies): reorg rule that swaps Gamma for Gamma'?
]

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
    & #eswitch($p$, $#ov($n arrow.r s$)$) && "integer switch" \
    & #edrop($p$) && "drop" \
    & #ereturn && "function exit" \
    & #epanic && "unrecoverable error" \
    & #eloop($s$) && "loop" \
    & #ebreak($i$) | #econtinue($i$) && "break, continue to an outer loop" \
    & p := f chevron.l #ov($rho$), #ov($tau$) chevron.r (#ov($o p$)) && "function call" \
$

== Borrow-checking a function

TODO:

= Questions

- do we need to add a type inside bottom? I think it should be fine because of the compatibility relation.