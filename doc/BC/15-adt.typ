#import "../helpers.typ": *
= Type declarations <sec-type-declarations>

A type declaration binds a list of lifetimes and a list of type variables, each
annotated with a _variance_, and consists in a list of constructors (with
optional names, hence notation $C^?$), where
every constructor binds a list of existential lifetimes and has a list of fields
(that also have optional names: $x^?$).
A #kw("where") block gathers the constraints that the lifetime and type
variables must satisfy (the lifetime constraints, and the _forgettability_ clauses).
It also has an optional moveability clause (if it is present, it means the type is
moveable under some conditions over its type parameters), and _callability_
clauses (@sec-subtyping).
We unify structures and enumerations: a structure is an enumeration with a single
constructor.

$
  #kw("type") thin Tau chevron.l #ov($alpha^#kw("variance")$),
    #ov($a^#kw("variance")$) chevron.r
    &= C^?_0 chevron.l #ov($gamma$) chevron.r (#ov($x^?_k : tau_k$))
      | C^?_1 chevron.l #ov($gamma$) chevron.r (#ov($x^?_k : tau_k$)) | ...
      | C^?_m chevron.l #ov($gamma$) chevron.r (#ov($x^?_k : tau_k$)) \
  & #grid(
    columns: (auto, auto),
    column-gutter: 1em,
    row-gutter: 0.5em,
    align: left,
    kw("where"), $#ov($alpha <= beta$),$,
    [], $#ov($a : #kw("Forget")$),$,
    [], $#ov($a : #kw("Call")$),$,
    grid.cell(colspan: 2,
      $( #kw("has") thin #kw("Move") thin #kw("if") thin
        #ov($a : #kw("Move")$) )^?$),
    grid.cell(colspan: 2,
      $( #kw("has") thin #kw("Copy") thin #kw("if") thin
        #ov($a : #kw("Copy")$) )^?$),
  )
$

#info[
Note that we used to be more precise for the forget clause:
- we used to make forgettability optional (similarly to moveability);
- we used to track $#kw("Forget")_#kw("inside")$ clauses (that is, we would
  add a boolean #kw("inside") that corresponds to the boolean used in the
  forgettability judgement).

The proofs worked, but we decided to be less precise for the purpose of simplicity.
]

The variances are:
$
  #kw("variance") ::=& #vcovar | #vcontra | #vinv
    && "covariance, contravariance, invariance"
$

The moveability clause $a : #kw("Move")$ requires $a$ to be moveable. A forgettability clause
$a : #kw("Forget")$ requires $a$ to be
forgettable with $#kw("inside") = #kw("false")$; these are exactly the
clauses of the type-variable context (@sec-type-variables).

The move and copy clauses are optional; their absence means that the type is not
moveable, resp. copyable.
The forgettability clause is mandatory, and consists in a list of constraints on the
type parameters. Under those constraints, all declared fields must be
forgettable with $#kw("inside") = #kw("false")$.
The clauses list conditions about the input types: which ones must be moveable for
the type to be moveable, and which ones must be forgettable for the type to be
forgettable.

The moveability and forgettability clauses are used, respectively, by the
moveability predicate (@sec-operand) and the forgettable judgement
(@sec-subtyping). What it means for the clauses
themselves to be well formed is defined in the rest of this section.

The callability clause declares the type parameters that may be used in function
pointers inside the ADT.


The lifetimes and type parameters are annotated with a variance, which indicates
how they may evolve when subtyping elements of $Tau$.

We sometimes use $Tau$ to refer to a _type_, and sometimes to a _type
declaration_. We write $#dlookup($cal(D)$, $Tau$) = T_d$ to state that
looking up $Tau$ in $cal(D)$ gives type declaration $T_d$.
Given a type declaration $T_d$ we write:
- $#dfield($T_d$, "name")$: the name of $T_d$.
- $#dfield($T_d$, "lifetimes")$: the lifetimes bound in $T_d$, and
  $#dvariance($T_d$, "lifetimes", $i$)$ for the variance of lifetime of index $i$.
- $#dfield($T_d$, "typeVars")$: the type variables bound in $T_d$, and
  $#dvariance($T_d$, "typeVars", $i$)$ for the variance of type variable of index $i$.
- $#dfield($T_d$, "constructors")$: the constructors of $T_d$;
  $#dat($T_d$, "constructors", $n$)$ is its $n$-th constructor, for which we use
  the shorthand $#dcons($T_d$, $n$)$. Given a constructor $#dcons($T_d$, $n$)$ we
  write $#dfield($#dcons($T_d$, $n$)$, "name")$ for its optional name,
  $#dfield($#dcons($T_d$, $n$)$, "fields")$ for its list of fields (a list of
  pairs $(x^?_k : tau_k)$ of an optional field name and a type) and
  $#dconsfield($T_d$, $n$, $k$)$ its $k$-th field (or its type, when
  clear from the context), and $#dconsexists($T_d$, $n$)$ for its existential lifetimes
  ($#dconsexistsat($T_d$, $n$, $l$)$ is the $l$-th one).
  Constructor and field names are used for presentation only (and pretty-printing
  in the Lean mechanization): in the rules and // nit-ok: mechanization-in-reference
  definitions, constructors and fields are referred to by index.
- $#dfield($T_d$, "lifetimeConstraints")$: the lifetime constraints of $T_d$.
- $#dfield($T_d$, "forget")$: the (mandatory) forget clauses of $T_d$;
  $#dat($T_d$, "forget", $i$) ::= (#dat($T_d$, "typeVars", $i$) : #kw("Forget")) in #dfield($T_d$, "forget")$
  states whether the type variable of index $i$ must satisfy #kw("Forget").
- $#dfield($T_d$, "call")$: the (mandatory) callability clauses of $T_d$;
  $#dat($T_d$, "call", $i$) ::= (#dat($T_d$, "typeVars", $i$) : #kw("Call")) in #dfield($T_d$, "call")$
  states whether the type variable of index $i$ is marked #kw("Call").
- $#dfield($T_d$, "move")$: the optional move clause of $T_d$, which we model as a
  vector of booleans $C$ with one entry per type variable: $C[i]$ states whether the
  type variable of index $i$ is named by a moveability clause, i.e., must be
  moveable.
- $#dfield($T_d$, "copy")$: the optional copy clause of $T_d$, modeled likewise:
  $C[i]$ states whether the type variable of index $i$ must be copyable for the ADT
  to be copyable.

We write $#dtyvarctx($T_d$)$ for the type-variable context of $T_d$: it binds
the type variables of $T_d$, carrying the #kw("Forget") constraints of its forget
clause. We write $#dtyvarctxwith($T_d$, "move")$ (resp.
$#dtyvarctxwith($T_d$, "copy")$) for $#dtyvarctx($T_d$)$ extended with the
relevant moveability (resp. copyability) constraints (if the clause is present).

We also write, for a declaration $T_d$ instantiated at the arguments
$#ov($alpha^?_i$)$ and $#ov($tau_j$)$, and the existential lifetimes of its $n$-th
constructor instantiated at $#ov($gamma^?_l$)$,
$
  #dfieldtypes($T_d$, $n$, $#ov($alpha^?_i$)$, $#ov($tau_j$)$, $#ov($gamma^?_l$)$) &::=
    #tsubst($sigma$, $#dfield(dcons($T_d$, $n$), "fields")$) \
  #text(style: "italic")[where] quad sigma &=
    {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
      #dat($T_d$, "typeVars", $j$) |-> tau_j,
      #dconsexistsat($T_d$, $n$, $l$) |-> gamma^?_l}
$
for the *instantiated* types of the fields of the $n$-th constructor of $T_d$. We omit the
last argument when it is $#ov($emptyset$)$.

#todo[In the future we may want more fine-grained forgettability conditions, for
instance of the shape #ldeadset($Alpha$) $tack.r tau <= tau'$ (some type must be a
subtype of another type under the assumption that a set of lifetimes is dead).]

We now define what it means for a type declaration to be *well formed*. The
conditions below are stated in such a way that implementing the corresponding
decision procedures should be straightforward; they then have to be shown to imply
the relevant theorems about forgettability, moveability, endability, etc.

Throughout the rest of this section $T_d$ ranges over type declarations and $Tau$
over types.

== Consistency

A type declaration
$Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$ is
_consistent_ when:

- all the free lifetimes (ignoring layout annotations) and type variables referred to
  by the constructor fields are bound in
  $Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$,
  or are existentially quantified (by the constructor);
- the existential lifetimes of every constructor are pairwise distinct and distinct
  from the lifetimes bound in
  $Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$;
- no empty lifetime appears in the constructor fields;
- the lifetimes related by the lifetime constraints are bound in
  $Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$
  (in particular, they are not existential lifetimes);
- all the lifetimes bound in
  $Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$
  have distinct names, and likewise for the type variables;
- the moveability and copy clauses, when present, have a length equal to the
  number of type parameters (recall that we model them as vectors of booleans);
- the type variables named by the forgettability and callability clauses are bound in
  $Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$;
- no symbolic identifier occurs in the type declaration,
  ignoring layout annotations.

== Well-formed constructors

A type declaration $T_d$ has _well-formed constructors_ if every declared field
of every constructor is well formed at the binders of $T_d$:
$
forall n < #dfield($T_d$, "constructors").#kw("length"), thin
  forall k < #dcons($T_d$, $n$).#kw("fields").#kw("length"), quad
  #pwellformed($cal(D)$, $#dtyvarctx($T_d$)$,
    $#dconsfield($T_d$, $n$, $k$)$),
$

== Well-formed variance conditions

We first define variance _reversal_:
$
  #vreverse($#vcovar$) &::= #vcontra \
  #vreverse($#vcontra$) &::= #vcovar \
  #vreverse($#vinv$) &::= #vinv
$

variance _ordering_ (a reflexive relation whose top element is invariance):
$
  #kw("variance") <= #kw("variance") quad quad
  #kw("variance") <= #vinv
$

and variance _composition_ (note that this operation is symmetric):
$
  #vcompose($#vcovar$, $#kw("variance")$) &::= #kw("variance") \
  #vcompose($#vcontra$, $#kw("variance")$) &::= #vreverse($#kw("variance")$) \
  #vcompose($#vinv$, $#kw("variance")$) &::= #vinv
$

We check that all lifetimes appearing in $T_d$ satisfy the variance at which they are
declared. Note that when diving into a function pointer we open its bound lifetimes by
introducing fresh lifetimes (_WfVariance-FnPtr_); we ignore these lifetimes (that are
not bound by the ADT) when doing the variance check:
$
  #pwfvarlft($T_d$, $emptyset$, $q$) &::= top \
  #pwfvarlft($T_d$, $alpha$, $q$) &::= alpha in.not #dfield($T_d$, "lifetimes")
    or (exists i < #dfield($T_d$, "lifetimes").#kw("length"), thin #dat($T_d$, "lifetimes", $i$) = alpha^#kw("variance") and q <= #kw("variance"))
$
In the constraints of a function pointer, the longer lifetime of a constraint is
checked at the polarity of the function pointer and the shorter one at the reverse
polarity (_WfVariance-FnPtr_): the supertype of a function pointer may only
strengthen its constraints (_Subtype-FnPtr_) (note that we tried not adding
these variance constraints, but it proved to be incompatible with subtyping).

The predicate $#pwfvariance($cal(D)$, $p$, $T_d$, $tau$)$ checks
that the type $tau$ uses the binders of the declaration $T_d$ consistently with
their declared variance. The variance $p$ is the current _polarity_.

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WfVariance-Literal],
      $$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Var],
      $i < #dfield($T_d$, "typeVars").#kw("length")
        quad #dat($T_d$, "typeVars", $i$) = a^#kw("variance")
        quad p <= #kw("variance")$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $a$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Tuple],
      $forall i. quad #pwfvariance($cal(D)$, $p$, $T_d$, $tau_i$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-MutBorrow],
      $#pwfvarlft($T_d$, $alpha^?$, $p$)$,
      $#pwfvariance($cal(D)$, $#vreverse($p$)$, $T_d$, $tau_p$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $tau_c$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-SharedBorrow],
      $#pwfvarlft($T_d$, $alpha^?$, $p$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $tau$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-ReservedBorrow],
      $#pwfvarlft($T_d$, $alpha^?$, $#vreverse($p$)$)
        quad #pwfvarlft($T_d$, $beta^?$, $p$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $tau_p$)$,
      $#pwfvariance($cal(D)$, $#vreverse($p$)$, $T_d$, $tau_f$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-MutLoan],
      $#pwfvarlft($T_d$, $alpha^?$, $#vreverse($p$)$)
        quad #pwfvariance($cal(D)$, $p$, $T_d$, $tau$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-SharedLoan],
      $#pwfvarlft($T_d$, $alpha^?$, $#vreverse($p$)$)
        quad #pwfvariance($cal(D)$, $p$, $T_d$, $tau$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-ReservedLoan],
      $#pwfvarlft($T_d$, $alpha^?$, $p$)
        quad #pwfvarlft($T_d$, $beta^?$, $#vreverse($p$)$)$,
      $#pwfvariance($cal(D)$, $#vreverse($p$)$, $T_d$, $tau_p$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $tau_c$)
        quad #pwfvariance($cal(D)$, $p$, $T_d$, $tau_f$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Box],
      $#pwfvariance($cal(D)$, $p$, $T_d$, $tau$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Adt],
      $#dlookup($cal(D)$, $Upsilon$) = U_d$,
      $#dfield($U_d$, "lifetimes").#kw("length") = #ov($alpha^?_i$).#kw("length")
        quad #dfield($U_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $forall i. quad #pwfvarlft($T_d$, $alpha^?_i$, $#vcompose($p$, $#dvariance($U_d$, "lifetimes", $i$)$)$)$,
      $forall j. quad #pwfvariance($cal(D)$,
        $#vcompose($p$, $#dvariance($U_d$, "typeVars", $j$)$)$, $T_d$, $tau_j$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$,
        $#tadt[$Upsilon$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Cons],
      $forall k. quad #pwfvariance($cal(D)$, $p$, $T_d$, $upsilon_k$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$,
        tcons($Upsilon$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$))$,
    ) $,
    $ #nrule(
      name: [WfVariance-FnPtr],
      $#pfreshv($n$, $#ov($beta$)$, $#dfield($T_d$, "lifetimes") union #plfts($#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$)$)$,
      $forall k. quad #pwfvariance($cal(D)$, $#vreverse($p$)$, $T_d$, $#topen($#ov($beta$)$, $tau_k$)$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $#topen($#ov($beta$)$, $tau$)$)$,
      $forall (gamma^? <= gamma'^?) in #topen($#ov($beta$)$, $cal(C)$). quad #pwfvarlft($T_d$, $gamma^?$, $#vreverse($p$)$)
        and #pwfvarlft($T_d$, $gamma'^?$, $p$)$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Bottom],
      $$,
      $#pwfvariance($cal(D)$, $p$, $T_d$, $#tbot($tau$)$)$,
    ) $,
  ),
  caption: [Well-formed variance rules],
)

A type declaration
$Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$
has _well-formed variance conditions_ if for every constructor $#dcons($T_d$, $n$)$
we have:
$
#pwfvariance($cal(D)$, $#vcovar$, $T_d$,
  tcons($Tau$, $n$, $#ov($a$)$, $#ov($tau$)$))
$
(i.e., every constructor uses the lifetimes and type variables consistently with
the declared variance).

== Well-formed moveability conditions

If the type declaration $T_d$ has a move clause $C$, then we require that for every
constructor $#dcons($T_d$, $n$)$ and every declared field $tau_k$ of that
constructor:
$
#pmoveable($cal(D)$, $#dtyvarctxwith($T_d$, "move")$, $tau_k$)
$
(all the fields of all the constructors are moveable, assuming that the variables
declared as requiring moveability are moveable).

== Well-formed copyability conditions

If the type declaration $T_d$ has a copy clause $C$, then we require that every
constructor $#dcons($T_d$, $n$)$ has no existential lifetimes and that for every declared
field $tau_k$ of that constructor:
$
#pcopyable($cal(D)$, $#dtyvarctxwith($T_d$, "copy")$, $tau_k$)
$
(all the fields of all the constructors are copyable, assuming that the variables
declared as requiring copyability are copyable). We forbid copying ADTs with
existential lifetimes because it would duplicate the lifetimes it hides.

== Well-formed forgettability conditions

For every constructor
$#dcons($T_d$, $n$)$, posing
$Gamma_n := #dfield($T_d$, "lifetimes") union #dconsexists($T_d$, $n$) union
#dfield($T_d$, "lifetimeConstraints")$, we require that for every declared field $tau_k$ of that constructor:
$
#jforgetbc($cal(D)$, $#dtyvarctx($T_d$)$, $Gamma_n$, $emptyset$, $#kw("false")$, $tau_k$)
$
(all the fields of all the constructors are forgettable,
assuming that the selected type variables are themselves forgettable, and
assuming the lifetime constraints declared in the type declaration).

== Well-formed callability conditions

We write $#ptyvars($tau$)$ for the type variables occurring in $tau$, layout annotations excluded, and
$#pfnvars($cal(D)$, $tau$)$ for those that (may) be used in a function pointer in $tau$:
#[
  #show math.equation: set block(breakable: true)
$
& #pfnvars($cal(D)$, $tau_"lit"$) = #pfnvars($cal(D)$, $a$) = #pfnvars($cal(D)$, $#tbot($tau$)$)
  = #pfnvars($cal(D)$, $#tsymb($s$, $tau_"lit"$)$) = emptyset \
& #pfnvars($cal(D)$, $(#ov($tau_i$))$) = union.big_i #pfnvars($cal(D)$, $tau_i$) \
& #pfnvars($cal(D)$, $#tbox($tau$)$) = #pfnvars($cal(D)$, $tau$) \
& #pfnvars($cal(D)$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
  = #pfnvars($cal(D)$, $tau_p$) union #pfnvars($cal(D)$, $tau_c$) \
& #pfnvars($cal(D)$, $#tshrb($alpha^?$, $tau$)$) = #pfnvars($cal(D)$, $tau$) \
& #pfnvars($cal(D)$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)
  = #pfnvars($cal(D)$, $tau_p$) union #pfnvars($cal(D)$, $tau_f$) \
& #pfnvars($cal(D)$, $#tmutl($alpha^?$, $tau$)$)
  = #pfnvars($cal(D)$, $#tshrl($alpha^?$, $tau$)$) = #pfnvars($cal(D)$, $tau$) \
& #pfnvars($cal(D)$, $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)
  = #pfnvars($cal(D)$, $tau_p$) union #pfnvars($cal(D)$, $tau_c$) union #pfnvars($cal(D)$, $tau_f$) \
& #pfnvars($cal(D)$, $#tite($s$, $tau_0$, $tau_1$)$)
  = #pfnvars($cal(D)$, $tau_0$) union #pfnvars($cal(D)$, $tau_1$) \
& #pfnvars($cal(D)$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$) =
  union.big_j (#kw("if") thin #dat($T_d$, "call", $j$) thin #kw("then") thin #ptyvars($tau_j$)
  thin #kw("else") thin #pfnvars($cal(D)$, $tau_j$))
  quad #text[where] #dlookup($cal(D)$, $Tau$) = T_d \
& #pfnvars($cal(D)$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)
  = union.big_k #pfnvars($cal(D)$, $upsilon_k$) \
& #pfnvars($cal(D)$, $#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$)
  = #ptyvars($#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$) \
& #pfnvars($cal(D)$, $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $n$)$)$)
  = union.big_(n, #ov($upsilon_k$) | #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$)) union.big_k #pfnvars($cal(D)$, $upsilon_k$)
$
]
We require that every such type variable be marked #kw("Call"):
$
forall n < #dfield($T_d$, "constructors").#kw("length"), thin
  forall k < #dcons($T_d$, $n$).#kw("fields").#kw("length"), quad
  #pfnvars($cal(D)$, $#dconsfield($T_d$, $n$, $k$)$) subset.eq \
  {#dat($T_d$, "typeVars", $j$) | j < #dfield($T_d$, "typeVars").#kw("length")
    and #dat($T_d$, "call", $j$)}
$

== Well-formed existential lifetimes

We only allow existential lifetimes to appear in borrows and loans, and they must be in
current types: we do not allow them to appear in, e.g., promised types, function pointers, or ADT arguments.
More formally, we write $#prestrictedlfts($tau$)$ for the free lifetimes of $tau$ that occur in a
function pointer, in a lifetime or type argument of an ADT, in the promised type of a mutable
borrow, or in the promised or future type of a reserved borrow or reserved loan, layout
annotations excluded:
#[
  #show math.equation: set block(breakable: true)
$
& #prestrictedlfts($tau_"lit"$) = #prestrictedlfts($a$) = emptyset \
& #prestrictedlfts($#tbot($tau$)$) = #prestrictedlfts($#tsymb($s$, $tau_"lit"$)$) = emptyset \
& #prestrictedlfts($(#ov($tau_i$))$) = union.big_i #prestrictedlfts($tau_i$) \
& #prestrictedlfts($#tbox($tau$)$) = #prestrictedlfts($#tshrb($ell^?$, $tau$)$) = #prestrictedlfts($tau$) \
& #prestrictedlfts($#tmutl($ell^?$, $tau$)$) = #prestrictedlfts($#tshrl($ell^?$, $tau$)$)
  = #prestrictedlfts($tau$) \
& #prestrictedlfts($#tmutb($ell^?$, $tau_p$, $tau_c$)$)
  = #plfts($tau_p$) union #prestrictedlfts($tau_c$) \
& #prestrictedlfts($#tresb($ell^?$, $tau_p$, $ell'^?$, $tau_f$)$)
  = #plfts($tau_p$) union #plfts($tau_f$) \
& #prestrictedlfts($#tresl($ell^?$, $tau_p$, $tau_c$, $ell'^?$, $tau_f$)$) \
& quad = #plfts($tau_p$) union #prestrictedlfts($tau_c$) union #plfts($tau_f$) \
& #prestrictedlfts($#tite($s$, $tau_0$, $tau_1$)$)
  = #prestrictedlfts($tau_0$) union #prestrictedlfts($tau_1$) \
& #prestrictedlfts($#tadt[$Tau$][$#ov($ell^?_i$)$][$#ov($tau_j$)$]$) =
  #plfts($#ov($ell^?_i$)$) union union.big_j #plfts($tau_j$) \
& #prestrictedlfts($#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)
  = union.big_k #prestrictedlfts($upsilon_k$) \
& #prestrictedlfts($#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $n$)$)$)
  = union.big_(n, #ov($upsilon_k$) | #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$)) union.big_k #prestrictedlfts($upsilon_k$) \
& #prestrictedlfts($#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$) \
& quad = #plfts($#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$)
$
]
We require that no existential lifetime of a constructor occur at these positions in its
fields:
$
forall n thin k. quad {#dconsexists($T_d$, $n$)} inter
  #prestrictedlfts($#dconsfield($T_d$, $n$, $k$)$) = emptyset
$

== Well-formed type declaration

Finally, a type declaration is *well formed*, written
$#pwfdecl($cal(D)$, $T_d$)$, when it satisfies all the conditions above:
consistency, well-formed constructors, well-formed variance conditions, well-formed
moveability conditions, well-formed copyability conditions, well-formed forgettability conditions,
well-formed callability conditions and well-formed existential lifetimes.

#info[
The rules above (and some of the ADT rules of the previous sections) are a
bit coarse:
- we could be more precise for forgettability. For instance, we may want to handle
the following cases:
```rust
// It is enough for T to be forgettable under the condition 'a is dead for T0
// to be forgettable.
type T0<'a, T> = C0(&'a mut (bot|T))

// The forgettability conditions on T depend on whether T1 is itself inside
// a mutable borrow or not (this matters if we instantiate T with a loan).
type T1<'a, T> = C1(T)
```

- for shared subtyping, we could relax the rules for the types that appear inside
  shared borrows (we can relax the constraints about the lifetimes appearing inside
  shared loans that are themselves inside shared borrows).

- the forgettability clause used to be optional, while there used to be mandatory
  endability clauses (when checking that an ADT is endable we would check that
  the type parameters declared as endable are endable)

For now we keep things simple: there is no evidence that being more precise would
unlock interesting use cases. We leave such improvements to future work (there is
probably a lot that can be done with such a permissive type system).
]
