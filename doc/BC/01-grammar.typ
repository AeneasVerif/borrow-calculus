#import "../helpers.typ": *
= Grammar

*Types:*
$
  tau ::=& &"               "& "types" \
    & tau_"lit" && "literal types (including singletons)" \
    & a, b, ... && "type variables" \
    & (#ov($tau$)) && "tuple (or unit)" \
    & #tmutb($alpha^?$, $tau_"promise"$, $tau_"actual"$) && "mutable borrow" \
    & #tshrb($alpha^?$, $tau$) && "shared borrow" \
    & #tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$) && "reserved borrow" \
    & #tbox($tau$) && "box" \
    & #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$] && "ADT" \
    & #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$) && "ADT constructor application" \
    & #tmutl($alpha^?$, $tau$) && "mutable loan" \
    & #tshrl($alpha^?$, $tau$) && "shared loan" \
    & #tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$) && "reserved loan" \
    & #tbot($tau$) && "bottom (invalid) value" \
    & #tfnptr($n$, $C$, $#ov($tau$)$, $tau$) && "function pointer" \
    & #tsymb($s$, $tau_"lit"$) && "symbolic literal" \
    & #tite($s$, $tau_0$, $tau_1$) && "conditional type" \
$
where:
$
  tau_"lit" ::= #tbool | #tu32 | #ti32 | ... | l i t \
  l i t ::= #ktrue | #kfalse | n_(sans("u32")) | n_(sans("i32")) | ... \
  alpha, beta ::= "free lifetimes" | #lbound($d$, $i$) "bound lifetime variables" \
  alpha^?, beta^? ::= alpha | emptyset "optional lifetime variables" \
  C ::= {#ov($alpha^? <= beta^?$)} "lifetime constraints (for function pointers)" \
  s "symbolic identifier (distinct from program variables, used for drop flags)"
$

#info[
⚠ *Convention:* function pointers can locally bind lifetimes, meaning we need
to handle both free lifetimes and bound lifetimes.
A bound lifetime is a pair #lbound($d$, $i$), where $d$ is a de Bruijn index
identifying the binder group (the #kw("for") group) and $i$ identifies the
lifetime index in this group.
As bound variables can be annoying to manipulate, we adopt the following convention.

We only implicitly use bound variables in the grammar, that is the grammar for
types (and values) above and the syntax for
function pointer creation (where the lifetime arguments $#ov($alpha$)$ can refer to
lifetimes bound by the #kw("for")), where $alpha$ and $beta$ designate _lifetime variables_,
that can be either free or bound.

In all the other places, we use notation $alpha$ (and $beta$, etc.) to
designate a _free_ lifetime, and
bound lifetimes are written explicitly #lbound($d$, $i$) (or $ell^?$, when an optional lifetime may
be bound, see @sec-bound-lifetimes).

In the definitions that we fully formalize in this
document, for the purpose of always manipulating free lifetimes, we systematically open (then eventually
close) binders whenever we need to dive into a function pointer, including in situations
where it would be simpler or more natural to not open binders (this is for instance the case of
the compatibility relation).
]

#info[The same symbolic id $s$ can be used at the same time for literals of
different types (e.g., #tbool and #tu32): we consider that symbolic ids used for
different types belong to different namespaces.]

The first types are the obvious Rust types: literal types, variables, tuples, borrows, box, ADTs,
and function pointers (we described function pointer below).
We write $#pislit($tau$)$ when $tau$ is one of the literal types:
$
  #pislit($#tbool$) &::= top \
  #pislit($#tu32$) &::= top \
  #pislit($#ti32$) &::= top \
  #pislit($l i t$) &::= top \
  &... \
  #pislit($tau$) &::= bot quad "otherwise."
$
The types specific to our system:
- #tmutb($alpha^?$, $tau_"promised"$, $tau_"current"$): mutable borrow. It differs from Rust's borrows in that it takes two types: $ tau_"current"$ is the type of the value currently hold by the mutable borrow while $tau_"promised"$ is the type that must hold upon ending the borrow. The Rust type #stmutb($alpha$, $tau$) is syntactic sugar for #tmutb($alpha$, $tau$, $tau$): the currently held value has the same type as the promised value.
  The lifetime is optional; ending the borrow sets it to $emptyset$.
- #tshrb($alpha^?$, $tau$): shared borrow. Its lifetime is optional; $emptyset$ denotes an ended borrow.
- #tmutl($alpha^?$, $tau$): mutable loan. The place is mutably loaned for the optional lifetime $alpha^?$; ending the loan sets this lifetime to $emptyset$.
- #tshrl($alpha^?$, $tau$): shared loan for the optional lifetime $alpha^?$; ending the loan sets this lifetime to $emptyset$.
- #tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$): reserved borrow.
  Turns into a #tmutb($beta^?$, $tau_f$, $tau_p$) at activation time,
  when lifetime $alpha^?$ ends.
- #tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$): reserved loan.
  Holds the current type $tau_c$ that must be a subtype of the promised type
  $tau_p$ upon activation (when lifetime $alpha^?$ ends), at which point it turns
  into a #tmutl($beta^?$, $tau_f$).
- #tbot($tau$): bottom, invalid value. For instance, a borrow that was ended or a value that was moved. We need bottom values to keep track of their type to prevent illegal transmuations (we musn't allow writing a `u32` to an uninitialized `bool`).
- #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$): constructor. Note that the types #ov($tau$) are only used for layout information (and in contrast to folded ADTs, constructors do not receive lifetime parameters).
- #tfnptr($n$, $C$, $#ov($tau$)$, $tau$): function pointer, with input types $#ov($tau$)$ and
  output type $tau$, binding $n$ lifetimes subject to the constraints $C$
  (@sec-bound-lifetimes).
  Function pointers are subject
  to constraints: because ending a lifetime makes us loose information about the types,
  they can not manipulate arbitrary BC type, and can only be called when their type is _callable_ (@sec-callable)
  (note that callable subsumes all the types expressible in safe Rust today).

*Static lifetime*: it is straightforward to model the #lstatic lifetime by selecting a lifetime
identifier that we mark as #lfrozen(lstatic) in the lifetime context for the duration of
the program execution, meaning we can never end it. We leave this outside of the formalism.

*Symbolic values*:
We introduce singleton literal types, symbolic annotations and conditional types
purely to reason about drop flags.
The singleton type $l i t$ contains exactly that literal value; $tau_(l i t)$
denotes a scalar type, such as #tbool or #tu32.

We write $#symbof($tau$)$ for the symbolic identifiers occurring in $tau$,
ignoring layout annotations (bottom annotations and the type arguments of
unfolded constructors). For instance:
$
  #symbof($tau_"lit"$) &::= emptyset \
  #symbof($a$) &::= emptyset \
  #symbof($#tsymb($s$, $tau_"lit"$)$) &::= {s} \
  #symbof($#tite($s$, $tau_0$, $tau_1$)$)
    &::= {s} union #symbof($tau_0$) union #symbof($tau_1$).
$
We lift this definition to environments (we define environments later).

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

*Operands:*
$
  o p ::=& &"               "& "operand" \
    & #emove($p$) && "ownership transfer" \
    & #ecopy($p$) && "scalar copy" \
    & l i t && "literal" \
    & #ocons($Tau$, $n$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$) && "ADT constructor" \
    & (#ov($o p$)) && "tuple (len > 0) or unit (len = 0)" \
$

*Rvalues:*
$
  r v ::=& &"               "& "assignable r-values" \
    & o p && "operand" \
    & #embrw($p$) | #ebrw($p$) && "mutable, immutable (shared) borrow" \
    & #tpbrw($p$) && "reserved (two-phase) borrow" \
    & !o p | o p + o p | o p - o p | ... && "operators" \
    & #enew($o p$) && "new" \
    & #efnptr($f$, $n$, $#ov($alpha$)$, $#ov($tau$)$) && "function pointer creation" \
$

*Statements:*
$
  s ::=& &"               "& "statement" \
    & #eassign($p$, $r v$) && "assignment" \
    & #eabort && "stop the execution of the program" \
    & #efree($p$) && "free a box" \
    & #ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$) && "function call" \
    & #ecallptr($p$, $o p$, $#ov($alpha$)$, $#ov($o p$)$) && "function pointer call" \
    & #ereturn && "return" \
    & #ebreak($n$) && "break out of the " n "-th enclosing loop" \
    & #econtinue($n$) && "continue the " n "-th enclosing loop" \
    & #enop && "no-op" \
    & #eswitch($p$, $| #ov($l i t arrow.r #sblock$)$, $(| \_ arrow.r #sblock)^?$)
      && "switch (includes if-then-else)" \
    & #ematch($p$, $| #ov($#dcons($Tau$, $n$) arrow.r #sblock$)$)
      && "match over an ADT" \
    & #eloop($#sblock$) && "loop" \
$

*Blocks:* a block is a list of statements.
$
  #sblock ::=& &"               "& "block" \
    & #bnil && "empty" \
    & #bcons($s$, $#sblock$) && "sequence (cons)" \
$

The #kw("switch") carries an optional default branch.
The literals $l i t_i$ of the arms of a #kw("switch") (resp. the constructor
indices $n_k$ of the arms of a #kw("match")) are pairwise distinct: the arms form
a finite partial map from literals (resp. constructor indices) to blocks.
Statement and block evaluation are defined in @sec-statements.

*Declarations:*
$
  cal(d) ::=& &"      "& "declaration" \
    & #kw("fn") f chevron.l #ov($alpha$), #ov($a$) chevron.r
      (#ov($x$)_(#kw("arg")) : #ov($tau$)) arrow.r tau
      \{ #kw("let") (#ov($x$)_(#kw("local")) : #ov($tau$)); b \}
      thin #kw("where") thin ...
    && "function declaration" \
    & #kw("type") Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r
      = C_0 (#ov($tau$)) | ... | C_m (#ov($tau$)) thin #kw("where") thin ...
    && "type declaration" \
$

We defer the complete definition of type and function declarations (type variable
and lifetime constraints, well-formedness conditions, etc.)
to @sec-type-declarations and @sec-function-declarations, respectively.

*Declaration Context:*
$
  cal(D) ::=& &"               "& "declaration context" \
    & [] && "empty" \
    & cal(d) :: cal(D) && "declaration" \
$

The declaration context is threaded explicitly through every judgement that needs
to look declarations up.
