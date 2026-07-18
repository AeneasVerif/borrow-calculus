#import "../helpers.typ": *
== Lifetimes

*Lifetime context* $Gamma$: a set of live lifetimes, frozen lifetimes, and lifetime constraints.
$
  gamma ::=& &"               "& "lifetime environment entries" \
    & alpha && "live lifetime" \
    & #lfrozen($alpha$) && "frozen lifetime (cannot be ended)" \
    & #ldead($alpha$) && "dead lifetime (has ended)" \
    & alpha <= beta && "lifetime constraint" \
$
We use $alpha = beta$ as syntactic sugar for $alpha <= beta, beta <= alpha$ (for instance, $Gamma union {alpha = beta}$ is syntactic sugar for $Gamma union {alpha <= beta, beta <= alpha}$), and $alpha >= beta$ as syntactic sugar for $beta <= alpha$.
When borrow-checking a function, we freeze the #lstatic lifetime as well as all the signature lifetimes as they should outlive the function body.
Note that the lifetime context is not a multiset; this means that if $gamma in Gamma$ then $Gamma union {gamma} = Gamma$.

#warning[Not sure whether we should have an explicit token #ldead($alpha$) stating that a lifetime is dead, or simply say that a lifetime $alpha$ is dead if $alpha$ doesn't appear in the context]

*Lifetime constraint judgement:* $Gamma tack.r alpha <= beta$ and $Gamma tack.r alpha = beta$.
We use $Gamma tack.r alpha >= beta$ as syntactic sugar for $Gamma tack.r beta <= alpha$.
The relation $<=$ is a partial order and $=$ is an equivalence relation defined as $Gamma tack.r alpha = beta ::= alpha <= beta and beta <= alpha$.

The rules are:

#figure(
  grid(
    columns: 3,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Refl],
      $Gamma tack.r alpha <= alpha$,
    ) $,
    $ #nrule(
      name: [Lft-Assum],
      $(alpha <= beta) in Gamma$,
      $Gamma tack.r alpha <= beta$,
    ) $,
    $ #nrule(
      name: [Lft-Trans],
      $Gamma tack.r alpha <= beta quad Gamma tack.r beta <= gamma$,
      $Gamma tack.r alpha <= gamma$,
    ) $,
    $ #nrule(
      name: [Lft-Eq],
      $Gamma tack.r alpha <= beta quad Gamma tack.r beta <= alpha$,
      $Gamma tack.r alpha = beta$,
    ) $,
  ),
  caption: [Lifetime constraint rules],
)

#v(1em)

The following judgement assesses whether a lifetime is dead or not, as well as comparison in the presence of dead lifetimes. A lifetime is considered dead if it is marked as dead or outlives a dead lifetime. Note that we are not allowed to kill a lifetime (i.e., transform a lifetime context from $Gamma union {alpha}$ to $Gamma union {ldead(alpha)}$) if it is outlived by a lifetime that is not dead (see the #link(<sec-reorganization>)[_Reorganization_] rules), so one might think that a rule like #smallcaps[Lft-Le-Dead] (@fig-dead-lifetime) is useless; we actually need it when checking that a type is a subtype of $bot$ (i.e., forgettable).

#figure(
  grid(
    columns: 3,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Dead],
      $#ldead($alpha$) in Gamma$,
      $Gamma tack.r #ldead($alpha$)$,
    ) $,
    $ #nrule(
      name: [Lft-Le-Dead],
      $Gamma tack.r #ldead($alpha$) quad Gamma tack.r beta <= alpha$,
      $Gamma tack.r #ldead($beta$)$,
    ) $,
    $ #nrule(
      name: [Lft-Dead-Le],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r alpha <= beta$,
    ) $,
  ),
  caption: [Dead lifetime rules],
) <fig-dead-lifetime>