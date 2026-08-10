#import "../helpers.typ": *
== Lifetimes

*Lifetime context* $Gamma$: a structure containing a set of live lifetimes
(e.g., $alpha$), a set of frozen lifetimes (frozen lifetimes are lifetimes
that must outlive the function body), and lifetime constraints between
non-empty lifetimes (e.g., $alpha <= beta$).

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