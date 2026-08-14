#import "../helpers.typ": *
== ADTs: well-formedness of type declarations <sec-adt>

The syntax of type declarations is given in @sec-type-declarations. We now define
what it means for a type declaration to be *well formed*. The conditions below are
stated in such a way that implementing the corresponding decision procedures should be
straightforward; in the mechanization we then have to show that they imply the
relevant theorems about forgettability, moveability, endability, etc.

Throughout this section $T_d$ ranges over type declarations and $Tau$ over types;
recall that $#dlookup($cal(D)$, $Tau$)$ looks $Tau$'s declaration up in $cal(D)$.

=== Consistency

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

=== Well-typed constructors

The use of ADTs and constructors must be consistent in terms of parameters. We
define the well-typedness predicate $#pwelltyped($cal(D)$, $tau$)$ below. The only
interesting cases are the ones about ADTs and constructor applications: all the
other cases simply recurse structurally into the sub-types.

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [WellTyped-Lit],
      $$,
      $#pwelltyped($cal(D)$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [WellTyped-Var],
      $$,
      $#pwelltyped($cal(D)$, $a$)$,
    ) $,
    $ #nrule(
      name: [WellTyped-Adt],
      $#dmem($cal(D)$, $Tau$)
        quad #dfield(dlookup($cal(D)$, $Tau$), "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length")$,
      $#dfield(dlookup($cal(D)$, $Tau$), "typeVars").#kw("length") = #ov($tau$).#kw("length")
        quad forall j. quad #pwelltyped($cal(D)$, $tau_j$)$,
      $#pwelltyped($cal(D)$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)$,
    ) $,
    $ #nrule(
      name: [WellTyped-Cons],
      $#pwelltyped($cal(D)$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)$,
      $n < #dfield(dlookup($cal(D)$, $Tau$), "constructors").#kw("length")$,
      $#dfield(dcons(dlookup($cal(D)$, $Tau$), $n$), "fields").#kw("length") = #ov($upsilon$).#kw("length")$,
      $sigma = {#dat(dlookup($cal(D)$, $Tau$), "lifetimes", $i$) |-> alpha^?_i,
          #dat(dlookup($cal(D)$, $Tau$), "typeVars", $j$) |-> tau_j}$,
      $forall k. quad jcompat(cal(D), #tsubst($sigma$, dconsfield(dlookup($cal(D)$, $Tau$), $n$, $k$)), upsilon_k)
        quad forall k. quad #pwelltyped($cal(D)$, $upsilon_k$)$,
      $#pwelltyped($cal(D)$,
        tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$))$,
    ) $,
  ),
  caption: [Well-typedness rules (ADT and constructor cases)],
)

A type declaration $T_d$ has *well-typed constructors* if for every constructor
$#dcons($T_d$, $n$)$ we have
$#pwelltyped($cal(D)$,
  tcons($Tau$, $n$, $#ov($alpha$)$, $#ov($a$)$, $#ov($tau$)$))$, where $#ov($alpha$)$
and $#ov($a$)$ are the lifetimes and type variables bound by $T_d$ and $#ov($tau$)$
are the declared fields of $#dcons($T_d$, $n$)$.

=== Well-formed variance conditions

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

=== Well-formed moveability conditions

If the type declaration $T_d$ has a move clause $C$, then, posing
$Delta := #dfield($T_d$, "typeVars") union C$, we require that for every
constructor $#dcons($T_d$, $n$)$ and every declared field $tau_k$ of that
constructor:
$
#pmoveable($cal(D)$, $Delta$, $tau_k$)
$
(all the fields of all the constructors are moveable, assuming that the variables
declared as requiring moveability are moveable).

=== Well-formed forgettability conditions

If the type declaration $T_d$ has a forget clause
$(#kw("inside"), C)$, then, posing
$Delta := #dfield($T_d$, "typeVars") union C$ and
$Gamma := #dfield($T_d$, "lifetimes") union
  #dfield($T_d$, "lifetimeConstraints")$, we require that for every constructor
$#dcons($T_d$, $n$)$ and every declared field $tau_k$ of that constructor:
$
#jforgetbc($cal(D)$, $Delta$, $Gamma$, $#kw("inside")$, $tau_k$)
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
cal(D), Delta, Gamma tack.r tau <= tau' quad and quad
  #jforgetbc($cal(D)$, $Delta$, $Gamma$, $#kw("inside")$, $tau'$)
  quad arrow.r.double quad
  #jforgetbc($cal(D)$, $Delta$, $Gamma$, $#kw("inside")$, $tau$)
$
(if we may forget a supertype, we may forget the type itself), which is a good
property to have, and which the proofs need --- it is also what makes subtyping
transitive, through `Subtype-Bot`.

Otherwise we can do something like this: $#kw("Contra<")T^−#kw(">") := C_0() | C_1()$ (contravariant in $T^-$).
We can then do: $#tadt[#kw("Contra"))][][#tmutl($alpha$, $#kw("u32")$)] <= #tadt[#kw("Contra")][][$#kw("u32")$]$.
We have that $#tadt[#kw("Contra")][][$#kw("u32")$]$ is forgettable, but $#tadt[#kw("Contra")][][#tmutl($alpha$, $#kw("u32")$)]$
is not. Of course we could solve it by baking the above property directly into the rules,
but we prefer not to, especially as we should never need a contravariant type to be forgettable
(a definition is contravariant in a type parameter if this type is used in a promised type).
]

=== Well-formed type lifetime constraints

The predicate $#pwfendable($cal(D)$, $Delta$, $Gamma$, $tau$)$ checks that the
lifetime constraints declared by an ADT are strong enough to end all the borrows it
holds:
$
#pwfendable($cal(D)$, $Delta$, $Gamma$, $tau_"lit"$) &::= #kw("true") \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $a$) &::= #kw("true") \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $(#ov($tau_i$))$) &::=
  forall i. thin #pwfendable($cal(D)$, $Delta$, $Gamma$, $tau_i$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$) &::= #kw("true") \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::=
  (cal(D), Delta, #lkill($Gamma$, $alpha^?$) tack.r tau_c <= tau_p) and \
  & quad #pwfendable($cal(D)$, $Delta$, $Gamma$, $tau_c$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $#tbox($tau$)$) &::=
  #pwfendable($cal(D)$, $Delta$, $Gamma$, $tau$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$) &::=
  #pwfendable($cal(D)$, $Delta$, $Gamma$, $tau$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$) &::=
  #pwfendable($cal(D)$, $Delta$, $Gamma$, $tau$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$, $#tbot($tau$)$) &::= #kw("true") \
#pwfendable($cal(D)$, $Delta$, $Gamma$,
  $#tadt[$Upsilon$][$#ov($alpha^?$)$][$#ov($tau$)$]$) &::=
  #dmem($cal(D)$, $Upsilon$) and \
  & quad #kw("let") thin C = #dfield(dlookup($cal(D)$, $Upsilon$), "end") thin #kw("in") \
  & quad forall j. thin C[j] arrow.r.double
    #pwfendable($cal(D)$, $Delta$, $Gamma$, $tau_j$) \
#pwfendable($cal(D)$, $Delta$, $Gamma$,
  tcons($Upsilon$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)) &::=
  #pwfendable($cal(D)$, $Delta$, $Gamma$,
    $#tadt[$Upsilon$][$#ov($alpha^?$)$][$#ov($tau$)$]$) and \
  & quad forall k. thin #pwfendable($cal(D)$, $Delta$, $Gamma$, $upsilon_k$)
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
#pwfendable($cal(D)$, $Delta$, $Gamma$, $tau_k$).
$

=== Well-formed type declaration

Finally, a type declaration is *well formed*, written
$#pwfdecl($cal(D)$, $T_d$)$, when it satisfies all the conditions above:
consistency, well-typed constructors, well-formed variance conditions, well-formed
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
