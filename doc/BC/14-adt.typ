#import "../helpers.typ": *
= Type declarations <sec-type-declarations>

A type declaration binds a list of lifetimes and a list of type variables, each
annotated with a _variance_, and consists in a list of constructors, where
every constructor has a list of fields.
A #kw("where") block gathers the constraints that the lifetime and type
variables must satisfy (the lifetime constraints, and the _forgettability_ and _callability_ clauses).
It also has an optional moveability clause (if it is present, it means the type is
moveable under some conditions over its type parameters), and an optional
callability clause.
Note that the callability clause differs from the moveability clause in that
the callability conditions about the type parameters are in the #kw("where") clause.
The reason is that when using shared subtyping, the type parameters eventually
used in a function pointer must always be subtyped by using regular subtyping (because
function pointers must always be subtyped with regular subtyping): the consequence
is that the callability constraints must always be present.
We unify structures and enumerations: a structure is an enumeration with a single
constructor.

$
  #kw("type") thin Tau chevron.l #ov($alpha^#kw("variance")$),
    #ov($a^#kw("variance")$) chevron.r
    &= C_0 (#ov($tau$)) | C_1 (#ov($tau$)) | ... | C_m (#ov($tau$)) \
  & #grid(
    columns: (auto, auto),
    column-gutter: 1em,
    row-gutter: 0.5em,
    align: left,
    kw("where"), $#ov($#kw("lifetime_constraint")$),$,
    [], $#ov($#kw("forget_clause")$)$,
    [], $#ov($#kw("callable_clause")$)$,
    grid.cell(colspan: 2,
      $( #kw("has") thin #kw("Move") thin #kw("if") thin
        #ov($#kw("move_clause")$) )^?$),
    grid.cell(colspan: 2,
      $( #kw("has") thin #kw("Callable") )^?$),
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

The clauses are built from:
$
  #kw("variance") ::=& #vcovar | #vcontra | #vinv
    && "covariance, contravariance, invariance" \
  #kw("move_clause") ::=& a : #kw("Move") | a : emptyset && "moveability clause" \
  #kw("forget_clause") ::=& a : #kw("Forget") | a : emptyset
    && "forgettability clause" \
  #kw("callable_clause") ::=& a : #kw("Callable") | a : emptyset
    && "callability clause" \
  #kw("lifetime_constraint") ::=& alpha <= beta &&
$

The moveability clause $a : #kw("Move")$ requires $a$ to be moveable, while
$a : emptyset$ imposes no condition on $a$. A forgettability clause
$a : #kw("Forget")$ requires $a$ to be
forgettable with $#kw("inside") = #kw("false")$; these are exactly the
clauses of the type-variable context (@sec-type-variables).

The moveability clause is optional; its absence means that the type is not
moveable. The forgettability clause is a mandatory list of constraints on the
type parameters. Under those constraints, all declared fields must be
forgettable with $#kw("inside") = #kw("false")$.
The clauses list conditions about the input types: which ones must be moveable for
the type to be moveable, and which ones must be forgettable for the type to be
forgettable.

The callability clause is a mandatory list of markers on the type parameters:
it must mark as callable every type parameter used inside a function pointer
(see below). This has an influence on subtyping: when using shared subtyping,
we have to switch to regular subtyping when comparing types that may be used
inside a function pointer.
The optional #kw("has") #kw("Callable") marker additionally states whether the whole
ADT itself can eventually be callable: if present, it is callable if all its lifetime
arguments are live and all its type arguments are callable.

The moveability, forgettability and callability clauses are used, respectively, by the
moveability predicate (@sec-operand), the forgettable judgement
(@sec-subtyping) and the callability predicate (@sec-callable). What it means for the clauses
themselves to be well formed is defined in the rest of this section.


The lifetimes and type parameters are annotated with a variance, which indicates
how they may evolve when subtyping elements of $Tau$.

We sometimes use $Tau$ to refer to a *type*, and sometimes to a *type
declaration*. We write $#dlookup($cal(D)$, $Tau$) = T_d$ to state that
looking up $Tau$ in $cal(D)$ gives type declaration $T_d$.
Given a type declaration $T_d$ we write:
- $#dfield($T_d$, "constructors")$: the constructors of $T_d$;
  $#dat($T_d$, "constructors", $n$)$ is its $n$-th constructor, for which we use
  the shorthand $#dcons($T_d$, $n$)$. Given a constructor $#dcons($T_d$, $n$)$ we
  write $#dfield($#dcons($T_d$, $n$)$, "fields")$ for its list of fields (a list of
  types) and $#dconsfield($T_d$, $n$, $k$)$ for its $k$-th field.
- $#dfield($T_d$, "lifetimes")$: the lifetimes bound in $T_d$, and
  $#dvariance($T_d$, "lifetimes", $i$)$ for the variance of lifetime of index $i$.
- $#dfield($T_d$, "typeVars")$: the type variables bound in $T_d$, and
  $#dvariance($T_d$, "typeVars", $i$)$ for the variance of type variable of index $i$.
- $#dfield($T_d$, "move")$: the optional move clause of $T_d$;
  $#dat($T_d$, "move", $i$)$ is the boolean stating whether the type variable of
  index $i$ must be moveable.
- $#dfield($T_d$, "callable")$: the (mandatory) callable clause of $T_d$;
  $#dat($T_d$, "callable", $i$)$ is the boolean stating whether the type variable of
  index $i$ is marked as callable.
- $#dfield($T_d$, "hasCallable")$: the boolean stating whether $T_d$ has the
  #kw("has") #kw("Callable") marker.
- $#dfield($T_d$, "forget")$: the (mandatory) forget clause of $T_d$;
  $#dat($T_d$, "forget", $i$)$ is the boolean stating whether the type variable
  of index $i$ must satisfy #kw("Forget").
- $#dfield($T_d$, "lifetimeConstraints")$: the lifetime constraints of $T_d$.

We also write, for a declaration $T_d$ instantiated at the arguments
$#ov($alpha^?_i$)$ and $#ov($tau_j$)$,
$
  #dfieldtypes($T_d$, $n$, $#ov($alpha^?_i$)$, $#ov($tau_j$)$) &::=
    #tsubst($sigma$, $#dfield(dcons($T_d$, $n$), "fields")$) \
  #text(style: "italic")[where] quad sigma &=
    {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
      #dat($T_d$, "typeVars", $j$) |-> tau_j}
$
for the *instantiated* types of the fields of the $n$-th constructor of $T_d$.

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
*consistent* when:

- all the lifetimes and type variables referred to by the constructor fields and by
  the clauses (including the lifetime constraints) are bound in
  $Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$;
- no empty lifetime appears in the constructor fields;
- no symbolic identifier occurs in the type declaration, including signature,
  constructor fields or clauses, ignoring layout annotations;
- all the lifetimes bound in
  $Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$
  have distinct names, and likewise for the type variables;
- the forgettability and callability clauses, and the moveability
  clause when present, have a length equal to the number of type parameters
  (recall that we model these clauses as lists).

== Well-formed constructors

A type declaration $T_d$ has *well-formed constructors* if every declared field
of every constructor is well formed at the binders of $T_d$:
$
forall #dcons($T_d$, $n$), thin forall i, quad
  #pwellformed($cal(D)$, $#dtyvarctx($T_d$)$,
    $#dconsfield($T_d$, $n$, $i$)$),
$
where $#dtyvarctx($T_d$)$ is the type-variable context initialized with the variables bound by $T_d$.

== Well-formed variance conditions

We first define variance *reversal*:
$
  #vreverse($#vcovar$) &::= #vcontra \
  #vreverse($#vcontra$) &::= #vcovar \
  #vreverse($#vinv$) &::= #vinv
$

variance *ordering* (a reflexive relation whose top element is invariance):
$
  #kw("variance") <= #kw("variance") quad quad
  #kw("variance") <= #vinv
$

and variance *composition* (note that this operation is symmetric):
$
  #vcompose($#vcovar$, $#kw("variance")$) &::= #kw("variance") \
  #vcompose($#vcontra$, $#kw("variance")$) &::= #vreverse($#kw("variance")$) \
  #vcompose($#vinv$, $#kw("variance")$) &::= #vinv
$

The predicate $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $tau$)$ checks
that the type $tau$ uses the binders of the declaration $T_d$ consistently with
their declared variance. The boolean $#kw("shared")$ indicates whether we are inside
a shared borrow, and the variance $p$ is the current *polarity*.

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WfVariance-Literal],
      $$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Var],
      $#dat($T_d$, "typeVars", $i$) = a^#kw("variance")
        quad p <= #kw("variance")$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $a$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Tuple],
      $forall i. quad #pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $tau_i$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-MutBorrow],
      $#dat($T_d$, "lifetimes", $i$) = alpha^#kw("variance") quad p <= #kw("variance")$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $#vreverse($p$)$, $T_d$, $tau_p$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $tau_c$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$,
        $#tmutb($alpha$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-SharedBorrow],
      $#dat($T_d$, "lifetimes", $i$) = alpha^#kw("variance") quad p <= #kw("variance")$,
      $#pwfvariance($cal(D)$, $#kw("true")$, $p$, $T_d$, $tau$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $#tshrb($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-MutLoan],
      $#dat($T_d$, "lifetimes", $i$) = alpha^#kw("variance") quad #vreverse($p$) <= #kw("variance")
        quad #pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $tau$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $#tmutl($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-ReservedBorrow],
      $#dat($T_d$, "lifetimes", $i$) = alpha^(q_a)
        quad #dat($T_d$, "lifetimes", $j$) = beta^(q_b)$,
      $#vreverse($p$) <= q_a quad p <= q_b$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $tau_p$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $#vreverse($p$)$, $T_d$, $tau_f$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$,
        $#tresb($alpha$, $tau_p$, $beta$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-ReservedLoan],
      $#dat($T_d$, "lifetimes", $i$) = alpha^(q_a)
        quad #dat($T_d$, "lifetimes", $j$) = beta^(q_b)$,
      $p <= q_a quad #vreverse($p$) <= q_b$,
      $#kw("shared") = #kw("false") arrow.r.double
        #pwfvariance($cal(D)$, $#kw("shared")$, $#vreverse($p$)$, $T_d$, $tau_p$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $tau_c$)
        quad #pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $tau_f$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$,
        $#tresl($alpha$, $tau_p$, $tau_c$, $beta$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-SharedLoan-Regular],
      $#dat($T_d$, "lifetimes", $i$) = alpha^#kw("variance") quad #vreverse($p$) <= #kw("variance")
        quad #pwfvariance($cal(D)$, $#kw("false")$, $p$, $T_d$, $tau$)$,
      $#pwfvariance($cal(D)$, $#kw("false")$, $p$, $T_d$, $#tshrl($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-SharedLoan-Shared],
      $#pwfvariance($cal(D)$, $#kw("true")$, $p$, $T_d$, $tau$)$,
      $#pwfvariance($cal(D)$, $#kw("true")$, $p$, $T_d$, $#tshrl($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Box],
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $tau$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Adt],
      $#dlookup($cal(D)$, $Upsilon$) = U_d$,
      $#dfield($U_d$, "lifetimes").#kw("length") = #ov($alpha_i$).#kw("length")
        quad #dfield($U_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $forall i. quad exists l. quad #dat($T_d$, "lifetimes", $l$) = alpha_i^#kw("variance")
        and #vcompose($p$, $#dvariance($U_d$, "lifetimes", $i$)$) <= #kw("variance")$,
      $forall j. quad #pwfvariance($cal(D)$, $#kw("shared") and not #dat($U_d$, "callable", $j$)$,
        $#vcompose($p$, $#dvariance($U_d$, "typeVars", $j$)$)$, $T_d$, $tau_j$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$,
        $#tadt[$Upsilon$][$#ov($alpha_i$)$][$#ov($tau_j$)$]$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Cons],
      $forall k. quad #pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $upsilon_k$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$,
        tcons($Upsilon$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$))$,
    ) $,
    $ #nrule(
      name: [WfVariance-FnPtr],
      $forall k. quad #pwfvariance($cal(D)$, $#kw("false")$, $#vreverse($p$)$, $T_d$, $tau_k$)
        quad #pwfvariance($cal(D)$, $#kw("false")$, $p$, $T_d$, $tau$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $#tfnptr($#ov($tau_k$)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Bottom],
      $$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $#tbot($tau$)$)$,
    ) $,
  ),
  caption: [Well-formed variance rules],
)

A type declaration
$Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$
has *well-formed variance conditions* if for every constructor $#dcons($T_d$, $n$)$
we have
$
#pwfvariance($cal(D)$, $#kw("false")$, $#vcovar$, $T_d$,
  tcons($Tau$, $n$, $#ov($a$)$, $#ov($tau$)$))
$
(i.e., every constructor uses the lifetimes and type variables consistently with
the declared variance).

Note that _WfVariance-FnPtr_ resets the $#kw("shared")$ flag: function pointers
are always compared with the regular subtyping judgement.
For the same reason, _WfVariance-Adt_ resets it for the
type arguments of the parameters marked as callable (_SharedSubtype-Adt_).

== Well-formed moveability conditions

If the type declaration $T_d$ has a move clause $C$, then, posing
$Delta := #dfield($T_d$, "typeVars") union C$, we require that for every
constructor $#dcons($T_d$, $n$)$ and every declared field $tau_k$ of that
constructor:
$
#pmoveable($cal(D)$, $Delta$, $tau_k$)
$
(all the fields of all the constructors are moveable, assuming that the variables
declared as requiring moveability are moveable).

We additionally require that every type parameter selected by the move clause
be declared covariant or invariant --- never contravariant:
$
forall j. quad C[j] = #kw("true") arrow.r.double
  #dtyvariance($T_d$, $j$) != vcontra
$

#info[
This condition plays, for moveability, exactly the role that the analogous
condition on the forget clause plays for forgettability (see the next section):
it is what lets moveability travel *backwards* along subtyping through
`Subtype-Adt`. At a contravariant selected parameter the clause premise
$#pmoveable($cal(D)$, $Delta$, $tau_j$)$ would have to travel the wrong way,
since `Subtype-Adt` compares a contravariant argument as $tau'_j <= tau_j$.

As for the forget clause, this is not a real restriction: a definition is
contravariant in a type parameter when that parameter is used in a promised
type, and we should never need a promised type to be moveable.
]

== Well-formed forgettability conditions

Let $C = #dfield($T_d$, "forget")$. Posing
$Delta := #dfield($T_d$, "typeVars") union C$ and
$Gamma := #dfield($T_d$, "lifetimes") union
  #dfield($T_d$, "lifetimeConstraints")$, we require that for every constructor
$#dcons($T_d$, $n$)$ and every declared field $tau_k$ of that constructor:
$
#jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $tau_k$)
$
(all the fields of all the constructors are forgettable,
assuming that the selected type variables are themselves forgettable, and
assuming the lifetime constraints declared in the type declaration).

We additionally require that every type parameter selected by the forget clause
be declared covariant or invariant --- never contravariant:
$
forall j. quad C[j] arrow.r.double
  #dtyvariance($T_d$, $j$) != vcontra
$

#info[
This last condition is what gives us the property
$
cal(D), Delta, Gamma, Alpha tack.r tau <= tau' quad and quad
  #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau'$)
  quad arrow.r.double quad
  #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)
$
(if we may forget a supertype, we may forget the type itself), which is a good
property to have, and which the proofs need.

Otherwise we can do something like this: $#kw("Contra<")T^−#kw(">") := C_0() | C_1()$ (contravariant in $T^-$).
We can then do: $#tadt[#kw("Contra"))][][#tmutl($alpha$, $#kw("u32")$)] <= #tadt[#kw("Contra")][][$#kw("u32")$]$.
We have that $#tadt[#kw("Contra")][][$#kw("u32")$]$ is forgettable, but $#tadt[#kw("Contra")][][#tmutl($alpha$, $#kw("u32")$)]$
is not. Of course we could solve it by baking the above property directly into the rules,
but we prefer not to, especially as we should never need a contravariant type to be forgettable
(a definition is contravariant in a type parameter if this type is used in a promised type).
]

== Well-formed callability conditions

We write $#pfnvars($cal(D)$, $tau$)$ for the type variables that are used inside a
function pointer in $tau$, that is: the type variables occurring inside a function
pointer type, or inside a type argument of an ADT for a parameter that this ADT marks
as callable.

Let $C = #dfield($T_d$, "callable")$. We require every type variable used
inside a function pointer in a field be marked as callable:
$
forall n, k, j. quad #dat($T_d$, "typeVars", $j$) in
  #pfnvars($cal(D)$, $#dconsfield($T_d$, $n$, $k$)$)
  arrow.r.double C[j]
$

If moreover $#dfield($T_d$, "hasCallable")$ holds then, posing
$Delta := #dfield($T_d$, "typeVars")$, all considered callable, and
$Gamma := #dfield($T_d$, "lifetimes") union
  #dfield($T_d$, "lifetimeConstraints")$ (all the lifetimes of $T_d$ are live in $Gamma$ with
  the proper constraints),
we require that for every constructor $#dcons($T_d$, $n$)$ and every declared field
$tau_k$ of that constructor:
$
#pcallable($cal(D)$, $Delta$, $Gamma$, $tau_k$)
$
(all the fields of all the constructors are callable, assuming that _all_ the type
variables are callable - for an ADT to be callable, all types used inside it must
be callable).

== Well-formed type declaration

Finally, a type declaration is *well formed*, written
$#pwfdecl($cal(D)$, $T_d$)$, when it satisfies all the conditions above:
consistency, well-formed constructors, well-formed variance conditions, well-formed
moveability conditions, well-formed forgettability conditions and well-formed callability conditions.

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
