#import "../helpers.typ": *
== Lifetimes <sec-lifetimes>

*Lifetime context* $Gamma$: a structure containing a set of live lifetimes
(e.g., $alpha$), a set of frozen lifetimes (frozen lifetimes are lifetimes
that must outlive the function body), and lifetime constraints between
non-empty lifetimes (e.g., $alpha <= beta$). All three sets are finite.

We use $alpha = beta$ as syntactic sugar for $alpha <= beta, beta <= alpha$ (for instance, $Gamma union {alpha = beta}$ is syntactic sugar for $Gamma union {alpha <= beta, beta <= alpha}$), and $alpha >= beta$ as syntactic sugar for $beta <= alpha$.
When borrow-checking a function, we freeze the #lstatic lifetime as well as all the signature lifetimes as they should outlive the function body.
Note that the lifetime context is not a multiset; this means that if $gamma in Gamma$ then $Gamma union {gamma} = Gamma$.

*Lifetime constraint judgement:* $Gamma tack.r alpha^? <= beta^?$, $Gamma tack.r alpha^? >= beta^?$, and $Gamma tack.r alpha^? = beta^?$.
These judgements are defined about optional lifetimes (we mark $emptyset$ for
an empty lifetime, which means a dead lifetime), even though the constraints
stored in $Gamma$ themselves contain only non-empty lifetimes.
We define $Gamma tack.r alpha^? >= beta^?$ as $Gamma tack.r beta^? <= alpha^?$ (and use $alpha^? >= beta^?$ as syntactic sugar for the constraint $beta^? <= alpha^?$).
The relation $<=$ is a partial order and $=$ is an equivalence relation defined as $Gamma tack.r alpha^? = beta^? ::= alpha^? <= beta^? and beta^? <= alpha^?$.

The rules are:

#figure(
  grid(
    columns: 3,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Refl],
      $Gamma tack.r alpha^? <= alpha^?$,
    ) $,
    $ #nrule(
      name: [Lft-Assum],
      $(alpha <= beta) in Gamma$,
      $Gamma tack.r alpha <= beta$,
    ) $,
    $ #nrule(
      name: [Lft-Trans],
      $Gamma tack.r alpha^? <= beta^? quad Gamma tack.r beta^? <= gamma^?$,
      $Gamma tack.r alpha^? <= gamma^?$,
    ) $,
    $ #nrule(
      name: [Lft-Eq],
      $Gamma tack.r alpha^? <= beta^? quad Gamma tack.r beta^? <= alpha^?$,
      $Gamma tack.r alpha^? = beta^?$,
    ) $,
  ),
  caption: [Lifetime constraint rules],
)

#v(1em)

The following judgement assesses whether a lifetime is dead or not, as well as comparison in the presence of dead lifetimes. A lifetime is considered dead if it is absent from the live set or outlives a dead lifetime. Note that we are not allowed to transform $Gamma$ into $#lkill($Gamma$, $alpha$)$ if $alpha$ is outlived by a lifetime that is not dead (see the #link(<sec-reorganization>)[_Reorganization_] rules), so one might think that a rule like #smallcaps[Lft-Le-Dead] (@fig-dead-lifetime) is useless; we actually need it when checking that a type is a subtype of $bot$ (i.e., forgettable).

#figure(
  grid(
    columns: 3,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Dead],
      $alpha in.not Gamma$,
      $Gamma tack.r #ldead($alpha$)$,
    ) $,
    $ #nrule(
      name: [Lft-Empty-Dead],
      $Gamma tack.r #ldead($emptyset$)$,
    ) $,
    $ #nrule(
      name: [Lft-Le-Dead],
      $Gamma tack.r #ldead($alpha^?$) quad Gamma tack.r beta^? <= alpha^?$,
      $Gamma tack.r #ldead($beta^?$)$,
    ) $,
    $ #nrule(
      name: [Lft-Dead-Le],
      $Gamma tack.r #ldead($alpha^?$)$,
      $Gamma tack.r alpha^? <= beta^?$,
    ) $,
  ),
  caption: [Dead lifetime rules],
) <fig-dead-lifetime>

#v(1em)

=== Liveness, validity, and types with all-valid lifetimes <sec-all-live>

*Definition (liveness):* $#jlftlive($Gamma$, $alpha^?$)$ states that the
lifetime $alpha^?$ is *live* under $Gamma$. It is defined on *optional*
lifetimes, so both $#jlftlive($Gamma$, $alpha$)$ and
$#jlftlive($Gamma$, $alpha^?$)$ are meaningful:
$
  #jlftlive($Gamma$, $emptyset$) &::= bot \
  #jlftlive($Gamma$, $alpha$) &::= alpha in Gamma."live"
    quad #text(style: "italic")[($alpha$ concrete)]
$
Liveness therefore asserts in particular that $alpha^? != emptyset$.

*Definition ($#box[#raw("lft_valid")]$):* an optional lifetime is *valid* when
it is empty or live:
$
#plftvalid($Gamma$, $alpha^?$) ::= (alpha^? = emptyset) or #jlftlive($Gamma$, $alpha^?$).
$
Validity and liveness differ exactly at $emptyset$, which is valid but never
live. The two must not be confused: a borrow or loan whose lifetime has been
emptied is still well formed, but it is no longer usable.

*Definition (all valid lifetimes):* $#jallvalid($Gamma$, $tau$)$ means that every lifetime
occurring in the type $tau$ is *valid* under $Gamma$ --- not that it is live,
since the lifetimes of ended borrows and loans are $emptyset$. It is used as a
well-formedness premise on the types of freshly created loans, borrows and
constructor applications (see #link(<fig-operand-eval>)[_Op-Cons_] and
@fig-rvalue-eval). As everywhere else, the type carried by a $bot$ is only a
memory-layout witness and is *not* inspected.
$
  #jallvalid($Gamma$, $tau_"lit"$) &::= top \
  #jallvalid($Gamma$, $a$) &::= top \
  #jallvalid($Gamma$, $(#ov($tau_i$))$)
    &::= forall i. #jallvalid($Gamma$, $tau_i$) \
  #jallvalid($Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
    &::= #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_c$) \
  #jallvalid($Gamma$, $#tshrb($alpha^?$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau$) \
  #jallvalid($Gamma$, $#tmutl($alpha^?$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau$) \
  #jallvalid($Gamma$, $#tshrl($alpha^?$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau$) \
  #jallvalid($Gamma$, $#tbox($tau$)$) &::= #jallvalid($Gamma$, $tau$) \
  #jallvalid($Gamma$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)
    &::= forall i. #plftvalid($Gamma$, $alpha^?_i$)
      and forall j. #jallvalid($Gamma$, $tau_j$) \
  #jallvalid($Gamma$,
      $#tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)$)
    &::= forall i. #plftvalid($Gamma$, $alpha^?_i$)
      and forall j. #jallvalid($Gamma$, $tau_j$)
      and forall k. #jallvalid($Gamma$, $upsilon_k$) \
  #jallvalid($Gamma$, $#tbot($tau$)$) &::= top.
$

It is lifted to lists of types pointwise, and to environments by
$
  #jallvalid($Gamma$, $Omega$)
  &::= forall (x arrow.r.bar tau) in Omega, #jallvalid($Gamma$, $tau$).
$
The environment lifting is what #link(<sec-reorganization>)[_Reorg-Subtype_]
requires of the environment it produces.

=== Valid lifetime contexts <sec-lft-ctx-valid>

We only manipulate valid lifetime contexts:
$#plftctxvalid($Gamma$)$ makes this convention explicit when a rule chooses
a context, in particular the loop entry $Gamma_f$:
$
  #plftctxvalid($Gamma$) ::= &Gamma.#kw("frozen") subset.eq Gamma.#kw("live") \
    &and forall alpha beta, thin
      (#jlftlive($Gamma$, $alpha$) and #jlftle($Gamma$, $alpha$, $beta$))
      ==> #jlftlive($Gamma$, $beta$).
$

=== Lifetime context inclusion <sec-lft-ctx-le>

*Definition (inclusion):* $#jlftctxle($Gamma$, $Gamma'$)$ states that $Gamma'$
subsumes $Gamma$ --- it contains every live lifetime of $Gamma$, every frozen
lifetime, and every derivable constraint:
$
  #jlftctxle($Gamma$, $Gamma'$) ::=
    & (forall alpha, #jlftlive($Gamma$, $alpha$)
        arrow.r.double #jlftlive($Gamma'$, $alpha$)) and \
    & (forall alpha, alpha in #dfield($Gamma$, "frozen")
        arrow.r.double alpha in #dfield($Gamma'$, "frozen")) and \
    & (forall alpha thin beta, #jlftle($Gamma$, $alpha$, $beta$)
        arrow.r.double #jlftle($Gamma'$, $alpha$, $beta$)).
$
The relation is trivially reflexive and transitive.
