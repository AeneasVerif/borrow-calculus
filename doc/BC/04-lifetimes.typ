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

*Membership and frozen lifetimes:*
$
  alpha in Gamma &::= alpha in Gamma.#kw("live") \
  Gamma tack.r #lfrozen($alpha$) &::= alpha in Gamma.#kw("frozen")
$

*Lifetime constraint judgement:* $Gamma tack.r alpha^? <= beta^?$, $Gamma tack.r alpha^? >= beta^?$, and $Gamma tack.r alpha^? = beta^?$.
These judgements are defined about _optional_ lifetimes: we note $emptyset$ the
empty lifetime (which is a dead lifetime), $alpha$ for a non-empty lifetime, and $alpha^?$ for
an optional lifetime, that is a lifetime that may be empty.
We define $Gamma tack.r alpha^? >= beta^?$ as $Gamma tack.r beta^? <= alpha^?$, and $Gamma tack.r alpha^? = beta^?$
as $Gamma tack.r alpha^? <= beta^? and Gamma tack.r beta^? <= alpha^?$.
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
      $(alpha <= beta) in Gamma.#kw("constraints")$,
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
  Gamma tack.r #ldead($alpha$) &::= alpha in.not Gamma.#kw("live").
$
The empty lifetime is always dead; a free lifetime is dead if not present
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
lifetime $alpha^?$ is _live_ under $Gamma$ (the empty lifetime is never live):
$
  #jlftlive($Gamma$, $emptyset$) &::= bot \
  #jlftlive($Gamma$, $alpha$) &::= alpha in Gamma."live"
$

*Definition (valid lifetimes):* an optional lifetime is _valid_ when
it is empty or live (that is, the lifetime is dead if and only if it is the empty lifetime):
$
#plftvalid($Gamma$, $alpha^?$) ::= (alpha^? = emptyset) or #jlftlive($Gamma$, $alpha^?$).
$

*Definition (valid lifetimes constraints):* we also define what it means for
a set of lifetime constraints $cal(C)$ to be valid:
$
  #jallvalid($Gamma$, $cal(C)$) ::= forall (alpha^? <= beta^?) in cal(C). thin
    #plftvalid($Gamma$, $alpha^?$) and #plftvalid($Gamma$, $beta^?$).
$

*Definition (validity and liveness of lifetimes in a type):*
$#jallvalid($Gamma$, $tau$)$ means that every lifetime
occurring in the type $tau$ is _valid_ under $Gamma$ (be careful: it doesn't mean the lifetimes
are _live_: the type may use $emptyset$), ignoring layout annotations (e.g., the type
inside $bot$ and the type arguments of unfolded constructors).

We write $alpha^? in tau$ when $alpha^?$ occurs in $tau$, ignoring
layout annotations.

We define $#jalllive($Gamma$, $tau$)$ (all lifetimes are live) similarly: every lifetime
occurring in $tau$ must be _live_ under $Gamma$ (in particular, $tau$ may not use $emptyset$).

We lift $#jallvalid($Gamma$, $tau$)$ and $#jalllive($Gamma$, $tau$)$ to lists of
types and to environments.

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

=== Removing a lifetime <sec-lft-ctx-remove>

Removing a lifetime $alpha$ drops $alpha$ and every constraint mentioning $alpha$ from
the lifetime context (unlike $#lkill($Gamma$, $alpha$)$, it does not remove lifetimes
shorter than $alpha$):
$
  #lremove($Gamma$, $alpha$) ::= {
    & #kw("live") = Gamma.#kw("live") without {alpha}, \
    & #kw("frozen") = Gamma.#kw("frozen") without {alpha}, \
    & #kw("constraints") =
      {beta <= gamma in Gamma.#kw("constraints") |
        beta != alpha and gamma != alpha} }.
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

=== Bound lifetimes and function-pointer binders <sec-bound-lifetimes>

A function-pointer type #tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$) binds $n$ lifetimes
in $#ov($tau_k$)$, $tau$ and $cal(C)$. A bound lifetime is a pair #lbound($d$, $i$), where
$d$ is the de Bruijn index identifying the binder group (the #kw("for") group)
and $i$ is the index of the lifetime in the group. In practice, we never
directly manipulate bound lifetimes in the rules: we always open binders before
diving into function pointers (see definitions below).

*Closed types:* $#pclosedin($A$, $tau$)$ states $tau$ is closed in $A$:
the bound lifetimes of $tau$ refer to existing binders, $A$ giving the arities of the
binders enclosing $tau$:
$
  #pclosedin($A$, $alpha$) &::= top quad quad #pclosedin($A$, $emptyset$) ::= top \
  #pclosedin($A$, $#lbound($d$, $i$)$) &::= d < A.#kw("length") and i < A[d]
$
$
  & #pclosedin($A$, $#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$) ::= \
  & quad (forall (ell^? <= ell'^?) in cal(C). thin #pclosedin($n :: A$, $ell^?$)
      and #pclosedin($n :: A$, $ell'^?$)) and \
  & quad (forall k. thin #pclosedin($n :: A$, $tau_k$)) and #pclosedin($n :: A$, $tau$)
$
and the other cases check every lifetime of $tau$ (including in layout annotations).
A type is _closed_ when it has no dangling bound lifetimes; well-formed types are
closed (@sec-well-formed):
$
  #pclosed($tau$) ::= #pclosedin($[]$, $tau$)
$
We define $#pclosedin($A$, $dot$)$ and $#pclosed($dot$)$ on lifetime constraints
in the obvious manner.

*Opening/closing:* $#topen($#ov($beta^?_i$)$, $tau$)$ opens bound variables
in $tau$ by replacing them with $#ov($beta^?_i$)$; this definition is the standard
definition manipulating de Bruijn indices (replace every #lbound($k$, $i$)
occurring under exactly $k$ binders in $tau$ by $beta^?_i$).
The $#tclose($#ov($beta_i$)$, $tau$)$ does the reverse by replacing the free
variables $#ov($beta_i$)$ in $tau$ with bound variables.
We refer the reader to the mechanization for the precise definitions. // nit-ok: mechanization-in-reference

*Lifetimes of a type:* $#plfts($tau$)$ is the set of _free_ lifetimes occuring in $tau$,
including the lifetimes appearing in the lifetime constraints of function pointers, and
ignoring layout annotations (bottom annotations and the type arguments of unfolded
constructors and sets of variants); we define
$#plfts($Omega$) ::= union.big_((x, tau) in Omega) #plfts($tau$)$ and
$#plfts($Gamma$) ::= Gamma.#kw("live") union Gamma.#kw("frozen")$.

*Freshness:* we define what it means for $#ov($beta$)$ to be $n$ fresh lifetimes
(given the set of lifetimes $X$):
$
  #pfreshv($n$, $#ov($beta$)$, $X$) ::= #ov($beta$).#kw("length") = n
    and #pnodup($#ov($beta$)$) and {#ov($beta$)} inter X = emptyset.
$

*Extending a lifetime context:* $#lextend($Gamma$, $#ov($beta$)$, $cal(C)$)$ adds the fresh
lifetimes $#ov($beta$)$ and the constraints $cal(C)$ to $Gamma$.
As lifetime contexts can not contain constraints about empty lifetimes,
we define this operation so that constraint $gamma <= gamma'^?$ with $gamma'^?$ dead
forces $gamma$ to be dead: we kill $gamma$. The constraints whose shorter lifetime is dead
hold trivially and are ignored.
$
  #lextend($Gamma$, $#ov($beta$)$, $cal(C)$) ::= & #lkill($Gamma_1$, $Alpha$) quad "where" \
  Gamma_1 ::= & {#kw("live") = Gamma.#kw("live") union #ov($beta$), thin
    #kw("frozen") = Gamma.#kw("frozen"), \
  & quad #kw("constraints") = Gamma.#kw("constraints") union
    {gamma <= gamma' in cal(C) | gamma, gamma' in Gamma_1.#kw("live")}} \
  Alpha ::= & {gamma in Gamma_1.#kw("live") | exists (gamma <= gamma'^?) in cal(C), thin
    Gamma_1 tack.r #ldead($gamma'^?$)}.
$
We write $#laddlivev($Gamma$, $#ov($beta$)$) ::= #lextend($Gamma$, $#ov($beta$)$, ${}$)$.

*Replacing the dead lifetimes:* $#preplacedead($Gamma$, $gamma$, $tau$)$ replaces by $gamma$
every optional lifetime of $tau$ that is dead in $Gamma$, including in the
lifetime constraints of function pointers. That is, we define $#preplacedead($Gamma$, $gamma$, $dot$)$
on optional lifetimes:
$
  #preplacedead($Gamma$, $gamma$, $alpha^?$) ::= #kw("if") thin
    Gamma tack.r #ldead($alpha^?$) thin #kw("then") thin gamma thin #kw("else") thin alpha^?
$
and we lift this function to types.
