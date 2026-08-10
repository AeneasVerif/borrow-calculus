#import "../helpers.typ": *
= Grammar

*Types:*
$
  tau ::=& &"               "& "types" \
    & #tbool | #tu32 | #ti32 | ... && "literal types" \
    & a, b, ... && "type variables" \
    & (#ov($tau$)) && "tuple (or unit)" \
    & #tmutb($alpha^?$, $tau_"promise"$, $tau_"actual"$) && "mutable borrow" \
    & #tshrb($alpha^?$, $tau$) && "shared borrow" \
    & #tresb_old($ell$, $tau$) && "reserved borrow" \
    & #tbox($tau$) && "box" \
    & #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] && "ADT" \
    & #tcons($#ov($tau$)$) && "ADT constructor" \
    & #tmutl($alpha^?$, $tau$) && "mutable loan" \
    & #tshrl($alpha^?$, $tau$) && "shared loan" \
    & #tshrresl($alpha$, $tau$) && "uniquely identified shared loan (for reserved borrows)" \
    & #tbot($tau$) && "bottom (invalid) value" \
$
where:
$
  alpha, beta "lifetimes" \
  alpha^?, beta^? ::= alpha | emptyset "optional lifetimes" \
  #lerased "erased lifetime" \
  #lstatic "static lifetime"
$

#todo[I updated the shared borrows: there is no promised type anymore]

#todo[add bottom and reserved (for reserved: we will have reserved borrows and reserved loans, that are guarded by a lifetime). Also: update the evaluation of operands (no reserved borrow/loan is allowed in the rhs). Also: not allowed to overwrite a reserved loan.]

#todo[assign mutable borrow to mutable borrow, and assign inside mutable borrow: lifetime constraints]

The first types are the obvious Rust types: literal types, variables, tuples, borrows, box and ADTs.
The types specific to our system:
- #tmutb($alpha^?$, $tau_"promised"$, $tau_"current"$): mutable borrow. It differs from Rust's borrows in that it takes two types: $ tau_"current"$ is the type of the value currently hold by the mutable borrow while $tau_"promised"$ is the type that must hold upon ending the borrow. The Rust type #stmutb($alpha$, $tau$) is syntactic sugar for #tmutb($alpha$, $tau$, $tau$): the currently held value has the same type as the promised value.
  The lifetime is optional; ending the borrow sets it to $emptyset$.
- #tshrb($alpha^?$, $tau$): shared borrow. Its lifetime is optional; $emptyset$ denotes an ended borrow.
- #tmutl($alpha^?$, $tau$): mutable loan. The place is mutably loaned for the optional lifetime $alpha^?$; ending the loan sets this lifetime to $emptyset$.
- #tshrl($alpha^?$, $tau$): shared loan for the optional lifetime $alpha^?$; ending the loan sets this lifetime to $emptyset$.
- #tbot($tau$): bottom, invalid value. For instance, a borrow that was ended or a value that was moved. We need bottom values to keep track of their type to prevent illegal transmuations (we musn't allow writing a `u32` to an uninitialized `bool`).
- #tcons($#ov($tau$)$): constructor application. We need this in addition to #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] to properly handle projections.

*Static lifetime*: we model the #lstatic lifetime by selecting a lifetime identifierthat we mark as #lfrozen(lstatic) in the lifetime context for the duration of the program execution, meaning we can never end it.

#todo[update the statements: we have a CFG, not an AST! In particular, we need to take the unwind paths into account. Or should we simply list all the cases that can go wrong (function call, panic, etc.) and borrow-check the equivalent of a function return when we reach them, to check that the context is well-formed?
For clarity when writing examples, the simplest will likely be to write snippets that use an AST, but containing unwind paths that refer to blocks (i.e., a CFG). As the unwind paths are quite simple, it should be quite easy to read.]

#todo[We need two versions of the type system. A general version where *both* mutable borrows and shared borrows have a promised/current value. We will need this to properly support extensions like self-referential types. A restricted version where we do not have promised/current values (because the promised value can be deduced from the current value - we simply remove loans for instance) and that corresponds to the current version of Rust's type system.]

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

*Declarations:*
$
  cal(d) ::=& &"      "& "declaration" \
    & #kw("fn") f chevron.l #ov($rho$), #ov($tau$) chevron.r
      (#ov($x$)_(#kw("arg")) : #ov($tau$))
      \{ #kw("let") (x_(#kw("ret")) : tau);
      #kw("let") (#ov($x$)_(#kw("local")) : #ov($tau$));
      s \}
    && "function declaration" \
    & #kw("type") T chevron.l #ov($rho$), #ov($alpha$) chevron.r
      = C_1 (#ov($tau$)) | ... | C_n (#ov($tau$))
    && "type declaration" \
$

#todo[Functions and types are missing lifetime constraints. Also: higher-ranked lifetimes.]
#todo[Function pointers, higher-order functions. This will require thinking about subtyping, etc.]

*Declaration Context:*
$
  cal(D) ::=& &"               "& "declaration context" \
    & [] && "empty" \
    & cal(d) :: cal(D) && "declaration" \
$

From now onwards, we implicitly assume a declaration context $cal(D)$.
