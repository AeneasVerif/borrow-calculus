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
    & #tresb($ell$, $tau$) && "reserved borrow" \
    & #tbox($tau$) && "box" \
    & #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$] && "ADT" \
    & #tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$) && "ADT constructor application" \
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
- #tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$): constructor application. We need this in addition to #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$] to properly handle projections. The lifetimes $#ov($alpha^?$)$ and the types $#ov($tau$)$ inside the $chevron.l ... chevron.r$ are the arguments of the ADT (exactly as in #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]), while the trailing $#ov($upsilon$)$ are the *current* types of the fields. We write #dcons($Tau$, $n$) for #dat($Tau$, "constructors", $n$), the $n$-th constructor of $Tau$.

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
    & #ocons($Tau$, $n$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$) && "ADT constructor" \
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
    & #kw("type") Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r
      = C_0 (#ov($tau$)) | ... | C_m (#ov($tau$)) thin #kw("where") thin ...
    && "type declaration" \
$

#todo[Functions are missing lifetime constraints. Also: higher-ranked lifetimes.]
#todo[Function pointers, higher-order functions. This will require thinking about subtyping, etc.]

=== Type declarations <sec-type-declarations>

A type declaration binds a list of lifetimes and a list of type variables, each
annotated with a _variance_, and lists the constructors of the type together with
the types of their fields. It is followed by a #kw("where") block gathering the
_moveability_, _forgettability_ and _endability_ clauses together with the
lifetime constraints of the declaration. We unify structures and enumerations:
a structure is an enumeration with a single constructor.

$
  #kw("type") thin Tau chevron.l #ov($alpha^#kw("variance")$),
    #ov($a^#kw("variance")$) chevron.r
    &= C_0 (#ov($tau$)) | C_1 (#ov($tau$)) | ... | C_m (#ov($tau$)) \
  #kw("where") quad
    & (Tau : #kw("Move") thin #kw("if") thin #ov($#kw("move_clause")$))^? \
    & (Tau : #kw("Forget")_#kw("inside") thin #kw("if") thin
        #ov($#kw("forget_clause")$))^? \
    & (Tau : #kw("End") thin #kw("if") thin #ov($#kw("end_clause")$)) \
    & #ov($#kw("lifetime_constraint")$)
$

The clauses are built from:
$
  #kw("variance") ::=& #vcovar | #vcontra | #vinv
    && "covariance, contravariance, invariance" \
  #kw("move_clause") ::=& a : #kw("Move") | a : emptyset && "moveability clause" \
  #kw("forget_clause") ::=& a : #kw("Forget")_#kw("inside") | a : emptyset
    && "forgettability clause" \
  #kw("end_clause") ::=& a : #kw("End") | a : emptyset && "endability clause" \
  #kw("lifetime_constraint") ::=& alpha <= beta &&
$

The moveability clause $a : #kw("Move")$ requires $a$ to be moveable, while
$a : emptyset$ imposes no condition on $a$; the endability clause is read the same
way. A forgettability clause $a : #kw("Forget")_#kw("inside")$ requires $a$ to be
forgettable at the indirection level $#kw("inside")$; these are exactly the
clauses of the type-variable context (@sec-type-variables).

The type declaration receives two _optional_ clauses stating under which
conditions the type is moveable and/or forgettable. The absence of one such clause
indicates that the type is *not* moveable / not forgettable.
The clauses list conditions about the input types: which ones must be moveable for
the type to be moveable, and which ones must be forgettable for the type to be
forgettable. The endability clause lists the type parameters whose endability we
must check when checking the endability of the ADT.
For instance,
$#kw("type") thin #kw("Pinned") chevron.l alpha^#vcovar, T^#vcovar chevron.r =
#kw("MkPinned") (#tmutl($alpha$, $T$))$ can be moved under no
conditions, as outer loans are not moveable.
The forgettability clause carries its own $#kw("inside")$ boolean: some types are
only forgettable when they sit behind a borrow indirection.
For instance, it is the case of $#kw("Pinned")$, so it is declared
$#kw("Pinned") : #kw("Forget")_#kw("true") thin #kw("if") thin
(T : #kw("Forget")_#kw("true"))$.

These three clauses are used, respectively: by the moveability predicate
(@sec-operand), by the forgettable judgement (@sec-subtyping) and by the
endability predicate (@sec-reorganization). What it means for the clauses
themselves to be well formed is defined in @sec-adt.

In the mechanization we represent the moveability, forgettability and endability
clauses as lists — one entry per type parameter, identified by its index in the
list. The moveability and endability clauses are lists of booleans
($a : #kw("Move")$ is #kw("true") and $a : emptyset$ is #kw("false")), and are
optional for moveability; the forgettability clause is optional and pairs the
declaration-level $#kw("inside")$ boolean with a list of optional booleans
($a : #kw("Forget")_#kw("inside")$ is $#kw("some") #kw("inside")$ and
$a : emptyset$ is #kw("none")).

The lifetimes and type parameters are annotated with a variance, which indicates
how they may evolve when subtyping elements of $Tau$.

We sometimes use $Tau$ to refer to a *type*, and sometimes to a *type
declaration*. We write $#dlookup($cal(D)$, $Tau$)$ for the lookup operation
returning the declaration corresponding to $Tau$ in $cal(D)$. Given a type declaration $T_d$ we
write:
- $#dfield($T_d$, "constructors")$: the constructors of $T_d$;
  $#dat($T_d$, "constructors", $n$)$ is its $n$-th constructor, for which we use
  the shorthand $#dcons($T_d$, $n$)$. Given a constructor $#dcons($T_d$, $n$)$ we
  write $#dfield($#dcons($T_d$, $n$)$, "fields")$ for its list of fields (a list of
  types) and $#dconsfield($T_d$, $n$, $k$)$ for its $k$-th field.
- $#dfield($T_d$, "lifetimes")$: the lifetimes bound in $T_d$, and
  $#dvariance($T_d$, "lifetimes", $i$)$ for the variance of lifetime $i$. In the
  mechanization a bound lifetime is a structure with a name and a variance.
- $#dfield($T_d$, "typeVars")$: the type variables bound in $T_d$, and
  $#dvariance($T_d$, "typeVars", $i$)$ for the variance of type variable $i$. In
  the mechanization a bound type variable is a structure with a name and a
  variance.
- $#dfield($T_d$, "move")$: the optional move clause of $T_d$;
  $#dat($T_d$, "move", $i$)$ is the boolean stating whether the type variable of
  index $i$ must be moveable.
- $#dfield($T_d$, "forget")$: the optional forget clause of $T_d$, made of a
  declaration-level $#kw("inside")$ boolean and of a list admitting the same
  $#dat($T_d$, "forget", $i$)$ notation.
- $#dfield($T_d$, "end")$: the endability clause of $T_d$, with the same
  $#dat($T_d$, "end", $i$)$ notation.
- $#dfield($T_d$, "lifetimeConstraints")$: the lifetime constraints of $T_d$.

#info[
In order to avoid adding well-formedness premises to a large set of rules, the
lookup $#dlookup($cal(D)$, $Tau$)$ is *total*: it is the declaration of $Tau$
when $Tau$ is declared in $cal(D)$, and a default, empty declaration otherwise
(empty constructors, lifetimes, type variables, lifetime constraints, and no
moveability or forgettability clauses). We write $#dmem($cal(D)$, $Tau$)$ to
state that $Tau$ is actually declared in $cal(D)$. We use this in particular
in Op-Cons to make sure one can not introduce a non-existing constructor.
This technical trick allows us to avoid adding well-formedness premises to
many rules; adding such premises would of course not be an issue, but would
add rather uninteresting premises to already quite heavy rules. Of course,
the rules are also designed in such a way that it is not possible to introduce
ill-formed types (see Op-Cons in particular).

Two indexed lookups are made total in the same spirit, for any declaration:
an out-of-range binder has variance $vinv$ (invariance, the most restrictive
variance), and an out-of-range constructor $#dcons($T_d$, $n$)$ is the
constructor with no field.
]

#todo[In the future we may want more fine-grained forgettability conditions, for
instance of the shape #ldeadset($Alpha$) $tack.r tau <= tau'$ (some type must be a
subtype of another type under the assumption that a set of lifetimes is dead).]

*Declaration Context:*
$
  cal(D) ::=& &"               "& "declaration context" \
    & [] && "empty" \
    & cal(d) :: cal(D) && "declaration" \
$

The declaration context is threaded explicitly through every judgement that needs
to look declarations up.
