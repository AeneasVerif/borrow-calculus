#import "../helpers.typ": *
== Lifetimes

*Lifetime context* $Gamma$: a set of live lifetimes, frozen lifetimes, and lifetime constraints.
$
  gamma ::=& &"               "& "lifetime environment entries" \
    & alpha && "live lifetime" \
    & #lfrozen($alpha$) && "frozen lifetime (cannot be ended)" \
    & #ldead($alpha$) && "dead lifetime (has been ended)" \
    & alpha <= beta && "lifetime constraint" \
$
We use $alpha = beta$ as syntactic sugar for $alpha <= beta, beta <= alpha$ (for instance, $Gamma union {alpha = beta}$ is syntactic sugar for $Gamma union {alpha <= beta, beta <= alpha}$), and $alpha >= beta$ as syntactic sugar for $beta <= alpha$.
We freeze the #lstatic lifetime as well as all lifetimes that should outlive a function body, when borrow-checking a function.
Note that the lifetime context is not a multiset; this means that if $gamma in Gamma$ then $Gamma union {gamma} = Gamma$.

#warning[Not sure whether we should have an explicit token #ldead($alpha$) stating that a lifetime is dead, or simply say that a lifetime $alpha$ is dead if $alpha$ doesn't appear in the context]

#warning[do we really need the premises in Lft-Refl? Actually might be a problem once we consider dead lifetimes.]

*Lifetime constraint judgement:* $Gamma tack.r alpha <= beta$ and $Gamma tack.r alpha = beta$.
We use $Gamma tack.r alpha >= beta$ as syntactic sugar for $Gamma tack.r beta <= alpha$.
The relation $<=$ is a partial order and $=$ is an equivalence relation defined as $Gamma tack.r alpha = beta ::= alpha <= beta and beta <= alpha$.

The rules are:

// DONE:
// - add a "dead lifetime" element in the lifetime context, with notation: alpha^tombstone
// - in the lifetime constraint rules, add the following rules:
//   - Lft-Dead: alpha^tombstone in Gamma => Gamma |- alpha^tombstone
//   - Lft-Le-Dead: Gamma |- alpha^tombstone /\ Gamma |- beta <= alpha => Gamma |- beta^tombstone

#figure(
  grid(
    columns: 3,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Refl],
      $alpha in Gamma or #lfrozen($alpha$) in Gamma$,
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

The following rules handle erased lifetimes: they are used only when assigning to a value. See the #link(<par-erased-lifetimes>)[_Erased lifetimes_] paragraph for more explanations.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Lft-Erased-Le],
      $$,
      $Gamma tack.r #lerased <= alpha$,
    ) $,
    $ #nrule(
      name: [Lft-Le-Erased],
      $$,
      $Gamma tack.r alpha <= #lerased$,
    ) $,
  ),
  caption: [Lifetime constraint rules: erased lifetimes],
) <fig-lifetime-erased>

#v(1em)

// DONE: add hyperlinks to reorganization rules and forgettable rules
// DONE: how can we link to a rule? → link to the figure containing it
The following judgement assesses whether a lifetime is dead or not. A lifetime is considered dead if it is marked as dead or outlives a dead lifetime. Note that we are not allowed to kill a lifetime (i.e., transform a lifetime context from $Gamma union {alpha}$ to $Gamma union {ldead(alpha)}$) if it is outlived by a lifetime that is not dead (see the #link(<sec-reorganization>)[_Reorganization_] rules), but the rule #smallcaps[Lft-Le-Dead] (@fig-dead-lifetime) is necessary for some auxiliary judgements such as the #link(<sec-forgettable>)[_forgettable_] judgement.

#figure(
  grid(
    columns: 2,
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
  ),
  caption: [Dead lifetime rules],
) <fig-dead-lifetime>

=== Environment path

// TODO (done): actually it can't be defined simply as a place: we need to add a projection ^
// that means "project into a loan" (go into a loan). Then update the access rules accordingly.

An environment path (not to be confused with the Rust notion of _place_) designates an element in an environment.
It extends place projection with a $#ploan$ projection that means "project into a loan".

*Path projections:*
$
  Pi ::=& &"               "& "path projection sequence" \
    & #pempty && "empty" \
    & * :: Pi && "deref" \
    & .f :: Pi && "field selection" \
    & #ploan :: Pi && "dive into a loan" \
$
$
  pi ::= (x, Pi)
$

In the Borrow Calculus, $P$ (place projections) and $Pi$ (path projections) differ only by the $#ploan$ projection.
They will further diverge once we introduce HLPL (High-Level Pointer Language).

We define two judgements for reading and writing at an environment path $pi$.

*Reading:* $#jread($Omega$, $pi$, $tau$)$ reads the type at path $pi$ in environment $Omega$.
Note that when $pi$ has an empty projection sequence (i.e., it is a variable), the way we write this notation may overload the variable lookup - this is fine as they semantically coincide.

*Writing:* $#jwrite($Omega$, $pi$, $tau$, $Omega'$)$ writes type $tau$ at path $pi$ in $Omega$, producing $Omega'$.
Similarly to the read path, when $pi$ is a variable $x$, this may overlap with the binding update notation $Omega[x := tau]$.

These are defined via auxiliary projection judgements on types.

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Path-Var],
      $Omega[x] = tau quad #jreadty($tau$, $Pi$, $tau'$)$,
      $#jread($Omega$, $(x, Pi)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Base],
      $$,
      $#jreadty($tau$, $#pempty$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Read-Deref-MutableBorrow],
      $#jreadty($tau_a$, $Pi$, $tau'$)$,
      $#jreadty($#tmutb[$rho$][$tau_p$][$tau_a$]$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Deref-SharedBorrow],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#stshrb[$rho$][$tau$]$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Deref-Box],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tbox($tau$)$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tshrl[$rho$][$tau$]$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Field-Cons],
      $#jreadty($tau_f$, $Pi$, $tau'$)$,
      $#jreadty($#tcons($#ov($tau$)$)$, $.f :: Pi$, $tau'$)$,
    ) $,
  ),
  caption: [Read rules],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Path-Var],
      $Omega[x] = tau quad #jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwrite($Omega$, $(x, Pi)$, $tau'$, $Omega[x := tau'']$)$,
    ) $,
    $ #nrule(
      name: [Write-Base],
      $$,
      $#jwritety($tau$, $#pempty$, $tau'$, $tau'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Deref-MutableBorrow],
      $#jwritety($tau_a$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#tmutb[$rho$][$tau_p$][$tau_a$])$, $* :: Pi$, $tau'$, $#tmutb[$rho$][$tau_p$][$tau''$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Deref-SharedBorrow],
      $#jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#stshrb[$rho$][$tau$])$, $* :: Pi$, $tau'$, $#stshrb[$rho$][$tau''$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Deref-Box],
      $#jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#tbox($tau$))$, $* :: Pi$, $tau'$, $#tbox($tau''$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($#tshrl[$rho$][$tau$]$, $#ploan :: Pi$, $tau'$, $#tshrl[$rho$][$tau''$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Field-Cons],
      $#jwritety($tau_f$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#tcons($#ov($tau$)$))$, $.f :: Pi$, $tau'$, $#kw("Cons") #ov($tau$) [f := tau'']$)$,
    ) $),
  ),
  caption: [Write rules],
)

