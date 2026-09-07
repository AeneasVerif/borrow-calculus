#import "../helpers.typ": *
= Type declarations <sec-type-declarations>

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
themselves to be well formed is defined in the rest of this section.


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
  $#dvariance($T_d$, "lifetimes", $i$)$ for the variance of lifetime of index $i$.
- $#dfield($T_d$, "typeVars")$: the type variables bound in $T_d$, and
  $#dvariance($T_d$, "typeVars", $i$)$ for the variance of type variable of index $i$.
- $#dfield($T_d$, "move")$: the optional move clause of $T_d$;
  $#dat($T_d$, "move", $i$)$ is the boolean stating whether the type variable of
  index $i$ must be moveable.
- $#dfield($T_d$, "forget")$: the optional forget clause of $T_d$, made of a
  declaration-level $#kw("inside")$ boolean and of a list admitting the same
  $#dat($T_d$, "forget", $i$)$ notation.
- $#dfield($T_d$, "end")$: the endability clause of $T_d$, with the same
  $#dat($T_d$, "end", $i$)$ notation.
- $#dfield($T_d$, "lifetimeConstraints")$: the lifetime constraints of $T_d$.

We also write, for a declaration $T_d$ instantiated at the arguments
$#ov($alpha^?$)$ and $#ov($tau$)$,
$
  #dfieldtypes($T_d$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$) &::=
    #tsubst($sigma$, $#dfield(dcons($T_d$, $n$), "fields")$) \
  #text(style: "italic")[where] quad sigma &=
    {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
      #dat($T_d$, "typeVars", $j$) |-> tau_j}
$
for the *instantiated* types of the fields of the $n$-th constructor of $T_d$.

#info[
TODO: this is actually obsolete.

In order to avoid adding well-formedness premises to a large set of rules, the
lookup $#dlookup($cal(D)$, $Tau$)$ is *total*: it is the declaration of $Tau$
when $Tau$ is declared in $cal(D)$, and a default, empty declaration otherwise
(empty constructors, lifetimes, type variables, lifetime constraints, and no
moveability or forgettability clauses). We write $#dmem($cal(D)$, $Tau$)$ to
state that $Tau$ is actually declared in $cal(D)$. We use this in particular
in Op-Cons and in #link(<sec-statements>)[_Eval-Match_] to make sure one can not
introduce, nor match on, a non-existing constructor.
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
- all the lifetimes bound in
  $Tau chevron.l #ov($alpha^#kw("variance")$), #ov($a^#kw("variance")$) chevron.r$
  have distinct names, and likewise for the type variables;
- the moveability, forgettability and endability clauses, when present, have a
  length equal to the number of type parameters (recall that we model these clauses
  as lists).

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
      $#kw("shared") = #kw("false") arrow.r.double
        #pwfvariance($cal(D)$, $#kw("shared")$, $#vreverse($p$)$, $T_d$, $tau_p$)$,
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
      $#dfield(dlookup($cal(D)$, $Upsilon$), "lifetimes").#kw("length") = #ov($alpha$).#kw("length")
        quad #dfield(dlookup($cal(D)$, $Upsilon$), "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $forall i. quad exists l. quad #dat($T_d$, "lifetimes", $l$) = alpha_i^#kw("variance")
        and #vcompose($p$, $#dvariance(dlookup($cal(D)$, $Upsilon$), "lifetimes", $i$)$) <= #kw("variance")$,
      $forall j. quad #pwfvariance($cal(D)$, $#kw("shared")$,
        $#vcompose($p$, $#dvariance(dlookup($cal(D)$, $Upsilon$), "typeVars", $j$)$)$, $T_d$, $tau_j$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$,
        $#tadt[$Upsilon$][$#ov($alpha$)$][$#ov($tau$)$]$)$,
    ) $,
    $ #nrule(
      name: [WfVariance-Cons],
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$,
        $#tadt[$Upsilon$][$#ov($alpha$)$][$#ov($tau$)$]$)$,
      $forall k. quad #pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$, $upsilon_k$)$,
      $#pwfvariance($cal(D)$, $#kw("shared")$, $p$, $T_d$,
        tcons($Upsilon$, $n$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($upsilon$)$))$,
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
  tcons($Tau$, $n$, $#ov($alpha$)$, $#ov($a$)$, $#ov($tau$)$))
$
(i.e., every constructor uses the lifetimes and type variables consistently with
the declared variance).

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

If the type declaration $T_d$ has a forget clause
$(#kw("inside"), C)$, then, posing
$Delta := #dfield($T_d$, "typeVars") union C$ and
$Gamma := #dfield($T_d$, "lifetimes") union
  #dfield($T_d$, "lifetimeConstraints")$, we require that for every constructor
$#dcons($T_d$, $n$)$ and every declared field $tau_k$ of that constructor:
$
#jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("inside")$, $tau_k$)
$
(all the fields of all the constructors are forgettable at the indirection level
declared by the type, assuming that the variables declared as requiring
forgettability are forgettable at the level recorded in their own clause, and
assuming the lifetime constraints declared in the type declaration).

Declaring $#kw("inside") = #kw("false")$ is the strongest choice: the type may then
be forgotten anywhere. Declaring $#kw("inside") = #kw("true")$ only allows
forgetting the type when it sits behind a borrow indirection, which is what
`Forgettable-Adt` enforces by requiring the ambient
$#kw("inside")$ boolean to be #kw("true");
note that `Forgettable-Cons` does not enforce it as in the constructor case we can
directly inspect the fields.

We additionally require that every type parameter selected by the forget clause
be declared covariant or invariant --- never contravariant:
$
forall j. quad C[j] = #psome($#kw("inside")_j$) arrow.r.double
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

== Well-formed type lifetime constraints

The predicate $#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $tau$)$ checks that the
lifetime constraints declared by an ADT are strong enough to end all the borrows it
holds:
$
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $tau_"lit"$) &::= #kw("true") \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $a$) &::=
  exists i < #dat($T_d$, "typeVars", $i$).#kw("length"), thin #dat($T_d$, "typeVars", $i$) = a and #dat($T_d$, "end", $i$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $(#ov($tau_i$))$) &::=
  forall i. thin #pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $tau_i$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $#tshrb($alpha^?$, $tau$)$) &::= #kw("true") \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::=
  (cal(D), Delta, #lkill($Gamma$, $alpha^?$), emptyset tack.r tau_c <= tau_p) and \
  & quad #pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $tau_c$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $#tbox($tau$)$) &::=
  #pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $tau$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $#tmutl($alpha^?$, $tau$)$) &::=
  #pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $tau$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $#tshrl($alpha^?$, $tau$)$) &::=
  #pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $tau$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $#tbot($tau$)$) &::= #kw("true") \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$,
  $#tadt[$Upsilon$][$#ov($alpha^?$)$][$#ov($tau$)$]$) &::=
  #dmem($cal(D)$, $Upsilon$) and \
  & quad #kw("let") thin sigma = {#dat(dlookup($cal(D)$, $Upsilon$), "lifetimes", $i$) |-> alpha^?_i} thin #kw("in") \
  & quad (forall (beta <= gamma) in #dfield(dlookup($cal(D)$, $Upsilon$), "lifetimeConstraints"),
    thin Gamma tack.r sigma(beta) <= sigma(gamma)) and \
  & quad (forall (#kw("inside")_Upsilon, C_f).
    #dfield(dlookup($cal(D)$, $Upsilon$), "forget") = #psome($(#kw("inside")_Upsilon, C_f)$)
    arrow.r.double \
  & quad quad forall j < #ov($tau$).#kw("length"). thin forall #kw("inside")_j. thin
    C_f [j] = #psome($#kw("inside")_j$) arrow.r.double \
  & quad quad quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("inside")_j$, $tau_j$)) and \
  & quad #kw("let") thin C = #dfield(dlookup($cal(D)$, $Upsilon$), "end") thin #kw("in") \
  & quad forall j. thin C[j] arrow.r.double
    #pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $tau_j$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$,
  tcons($Upsilon$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)) &::=
  #pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$,
    $#tadt[$Upsilon$][$#ov($alpha^?$)$][$#ov($tau$)$]$) and \
  & quad forall k. thin #pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $upsilon_k$)
$

For mutable borrows we check that the borrow can be ended (its current type must
become a subtype of its promised type once its own lifetime is killed) and we
recursively explore the current type. For shared borrows there is nothing to
check.

Given the type declaration $T_d$, posing
$Delta := #dfield($T_d$, "typeVars") union C$ (where $C$ is the forget clause of
$T_d$) and
$Gamma := #dfield($T_d$, "lifetimes") union
  #dfield($T_d$, "lifetimeConstraints")$, we require that for every constructor
$#dcons($T_d$, $n$)$ and every declared field $tau_k$ of that constructor:
$
#pwfendable($cal(D)$, $Delta$, $Gamma$, $T_d$, $tau_k$).
$

== Well-formed type declaration

Finally, a type declaration is *well formed*, written
$#pwfdecl($cal(D)$, $T_d$)$, when it satisfies all the conditions above:
consistency, well-formed constructors, well-formed variance conditions, well-formed
moveability conditions, well-formed forgettability conditions and well-formed type
lifetime constraints.

#info[
The rules above (and some of the ADT rules of the previous sections) are a
bit coarse:
- for endability, we could ignore the type parameters that are only used inside
  shared borrows or promised types;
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

For now we keep things simple: there is no evidence that being more precise would
unlock interesting use cases. We leave such improvements to future work (there is
probably a lot that can be done with such a permissive type system).
]
