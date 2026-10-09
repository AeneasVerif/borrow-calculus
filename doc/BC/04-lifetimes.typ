#import "../helpers.typ": *
== Lifetimes <sec-lifetimes>

*Lifetime context* $Gamma$: we define a lifetime context as a structure
containing:
- a set of live lifetimes (e.g., $alpha$)
- a set of frozen lifetimes (frozen lifetimes are lifetimes that must outlive the function body)
- lifetime constraints (e.g., $alpha <= beta$).
All three sets are finite.

We use $alpha = beta$ as syntactic sugar for $alpha <= beta, beta <= alpha$ (for instance, $Gamma union {alpha = beta}$ is syntactic sugar for $Gamma union {alpha <= beta, beta <= alpha}$), and $alpha >= beta$ as syntactic sugar for $beta <= alpha$.
When borrow-checking a function, we freeze all the lifetimes appearing in the signature,as they should outlive the function body.
We also model the `'static` lifetime as a frozen lifetime.
Note that the lifetime context is not a multiset; this means that if $gamma in Gamma$ then $Gamma union {gamma} = Gamma$.

*Well-formed lifetime context*:
In the rest of the formalism we will only manipulate _well-formed_ lifetime contexts.
A lifetime context is well-formed if its frozen lifetimes are all live (i.e., included in the set of live lifetimes),
and its constraints only refer to live lifetimes.
Formally, $Gamma$ is well-formed if:
$
  &Gamma.#kw("frozen") subset.eq Gamma.#kw("live") and\
  &forall (alpha <= beta) in Gamma.#kw("constraints"), thin
      alpha in Gamma.#kw("live") and beta in Gamma.#kw("live").
$

*Lifetime constraint judgement:* $Gamma tack.r alpha^? <= beta^?$, $Gamma tack.r alpha^? >= beta^?$, and $Gamma tack.r alpha^? = beta^?$.
These judgements are defined about _optional_ lifetimes: we note $emptyset$ the
empty lifetime (which is a dead lifetime), $alpha$ for a non-empty lifetime, and $alpha^?$ for
an optional lifetime, that is a lifetime that may be empty.
We define $Gamma tack.r alpha^? >= beta^?$ as $Gamma tack.r beta^? <= alpha^?$, and $Gamma tack.r alpha^? = beta^?$
as $Gamma tack.r alpha^? >= beta^? and Gamma tack.r beta^? <= alpha^?$.
The relation $<=$ trivially defines a partial order, while $=$ is an equivalence relation.

The lifetime constraint judgement is defined as follows:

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

*Definition (deadness):* we define $Gamma tack.r #ldead($alpha^?$)$, that states
that $alpha^?$ is dead in $Gamma$, as follows:
$
  Gamma tack.r #ldead($emptyset$) &::= top \
  Gamma tack.r #ldead($alpha$) &::= alpha in.not Gamma.#kw("live")
    quad #text(style: "italic")[($alpha$ concrete)].
$
The empty lifetime is always dead; a concrete lifetime is dead if not present
in the set of live lifetimes. We extend the lifetime constraints to account for dead
lifetimes as follows (a dead lifetime is shorter than any other lifetime).

#figure(
  grid(
    columns: 3,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Dead],
      $alpha in.not Gamma.#kw("live")$,
      $Gamma tack.r #ldead($alpha$)$,
    ) $,
    $ #nrule(
      name: [Lft-Empty-Dead],
      $Gamma tack.r #ldead($emptyset$)$,
    ) $,
    $ #nrule(
      name: [Lft-Dead-Le],
      $Gamma tack.r #ldead($alpha^?$)$,
      $Gamma tack.r alpha^? <= beta^?$,
    ) $,
  ),
  caption: [Direct deadness cases and lifetime comparison],
) <fig-dead-lifetime>

#v(1em)

=== Liveness, validity, and types with all-valid lifetimes <sec-all-live>

*Definition (liveness):* $#jlftlive($Gamma$, $alpha^?$)$ states that the
lifetime $alpha^?$ is _live_ under $Gamma$:
$
  #jlftlive($Gamma$, $emptyset$) &::= bot \
  #jlftlive($Gamma$, $alpha$) &::= alpha in Gamma."live"
    quad #text(style: "italic")[($alpha$ concrete)]
$

*Definition ($#box[#raw("lft_valid")]$):* an optional lifetime is _valid_ when
it is empty or live:
$
#plftvalid($Gamma$, $alpha^?$) ::= (alpha^? = emptyset) or #jlftlive($Gamma$, $alpha^?$).
$

*Definition (all lifetimes are valid):* $#jallvalid($Gamma$, $tau$)$ means that every lifetime
occurring in the type $tau$ is _valid_ under $Gamma$ (be careful: it doesn't mean the lifetimes
are _live_: the type may use $emptyset$).
This predicate ignores the type carried by a $bot$ and the type arguments of an
unfolded constructor, as these annotations are only used for layout information.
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
  #jallvalid($Gamma$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #plftvalid($Gamma$, $beta^?$) \
    &quad and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_f$) \
  #jallvalid($Gamma$, $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #plftvalid($Gamma$, $beta^?$) \
    &quad and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_c$)
      and #jallvalid($Gamma$, $tau_f$) \
  #jallvalid($Gamma$, $#tbox($tau$)$) &::= #jallvalid($Gamma$, $tau$) \
  #jallvalid($Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$)
    &::= forall i. #plftvalid($Gamma$, $alpha^?_i$)
      and forall j. #jallvalid($Gamma$, $tau_j$) \
  #jallvalid($Gamma$,
      $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)
    &::= forall k. #jallvalid($Gamma$, $upsilon_k$) \
  #jallvalid($Gamma$, $#tbot($tau$)$) &::= top \
  #jallvalid($Gamma$, $#tfnptr($#ov($tau_i$)$, $tau$)$)
    &::= forall i. #jallvalid($Gamma$, $tau_i$) and #jallvalid($Gamma$, $tau$) \
  #jallvalid($Gamma$, $#tsymb($s$, $tau_"lit"$)$) &::= top \
  #jallvalid($Gamma$, $#tite($s$, $tau_0$, $tau_1$)$)
    &::= #jallvalid($Gamma$, $tau_0$) and #jallvalid($Gamma$, $tau_1$).
$

We define $#jalllive($Gamma$, $tau$)$ (all lifetimes are live) exactly as
$#jallvalid($Gamma$, $tau$)$, except that every lifetime occurring in $tau$ must
be _live_ (rather than valid) under $Gamma$: it replaces every premise
$#plftvalid($Gamma$, $alpha^?$)$ above by $#jlftlive($Gamma$, $alpha^?$)$.

We lift $#jallvalid($Gamma$, $tau$)$ to lists of types pointwise, and to environments by:
$
  #jallvalid($Gamma$, $Omega$)
  &::= forall (x arrow.r.bar tau) in Omega, #jallvalid($Gamma$, $tau$).
$

=== Killing lifetimes <sec-lft-ctx-kill>

Killing a set of lifetimes $Alpha$ removes all the (non-strictly) shorter
lifetimes from the lifetime context:
$
  #lkill($Gamma$, $Alpha$) ::= {
    & #kw("live") =
      {beta in Gamma.#kw("live") |
        exists.not alpha in Alpha, thin #jlftle($Gamma$, $beta$, $alpha$)}, \
    & #kw("frozen") =
      {beta in Gamma.#kw("frozen") |
        exists.not alpha in Alpha, thin #jlftle($Gamma$, $beta$, $alpha$)}, \
    & #kw("constraints") =
      {alpha <= beta in Gamma.#kw("constraints") |
        exists.not gamma in Alpha, thin
          (#jlftle($Gamma$, $alpha$, $gamma$) or
            #jlftle($Gamma$, $beta$, $gamma$))} }.
$

We define $#lkill($Gamma$, $emptyset$) = Gamma$ and
$#lkill($Gamma$, $alpha$) = #lkill($Gamma$, ${alpha}$)$.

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
