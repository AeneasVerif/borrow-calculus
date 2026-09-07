#import "../helpers.typ": *
= Strong Reorganization <sec-strong-reorg>

This section explores a simpler type system that would be directly derived
from BC. In this system, the end lifetime operation replaces borrows with
$bot$ while immediately eliminating loans.
The challenge is of course to design a stronger forgettable operation that is compatible with lifetime ending.
The type system we define is consistent with Rust - it should be trivially applicable to Rust.

This section states the rules for literals, tuples, ADTs, constructor
applications, mutable and shared borrows, mutable and shared loans, boxes, and
bottom.

*Definition ($#box[#raw("well_formed_lft_ctx")]$):*
A lifetime context is well formed when its set of constraints only constraints live lifetimes:
$
#pwellformedlftctx($Gamma$) ::= forall alpha thin beta,
  (alpha <= beta) in Gamma."constraints" arrow.r.double
  (Gamma tack.r alpha) and (Gamma tack.r beta).
$

*Definition ($#box[#raw("polarity_ok")]$):*
$#ppolarityok($#kw("variance")$, $p$, $q$)$ gives the polarities $q$ at which a
$#kw("variance")$ position sitting inside a $p$ position has to be checked. A
polarity belongs to ${+, -}$, with $overline(+) = -$ and $overline(-) = +$.
$
  #ppolarityok($#vcovar$, $p$, $q$) &::= q = p \
  #ppolarityok($#vcontra$, $p$, $q$) &::= q = overline(p) \
  #ppolarityok($#vinv$, $p$, $q$) &::= #kw("true")
$
An invariant position must therefore be checked at *both* polarities. This
predicate is used by $#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $tau$)$
below, and nowhere else.

*Definition ($#box[#raw("strong_endable")]$):*
Unlike $#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$)$,
$#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $tau$)$ tracks the polarity of the
current position. The initial polarity is positive. Entering the promised
type of a mutable borrow reverses the polarity; all other recursive positions
preserve it.
The polarity $p$ belongs to ${+, -}$, with
$overline(+)= -$ and $overline(-)= +$.

A mutable borrow that is being ended is replaced by a $bot$, so nothing below
it is ever used and the recursion stops there. What is required instead is that
the borrow be forgettable once $Alpha$ is dead --- which is exactly what makes
the regularly ended borrow a subtype of that $bot$. The requirement is imposed
only at positive polarity: at negative polarity the goal is
$bot <= #tmutb($emptyset$, $tau'_p$, $tau'_c$)$, which
#box[Subtype-MutableBorrow-Dead-Right] discharges without it, since $bot$ is
forgettable, $emptyset$ is dead, and both compatibility premises follow from
well-formedness.
$
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $tau_"lit"$) &::= #kw("true") \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $a$) &::= #kw("true") \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $(#ov($tau_i$))$) &::=
  forall i, #pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $tau_i$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$,
  $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$) &::=
  #padtlftok($cal(D)$, $Gamma$, $Alpha$, $Tau$, $#ov($alpha^?$)$, $#ov($tau$)$) and \
  & quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  & quad (forall j, q. thin
      #ppolarityok($#dtyvariance($T_d$, $j$)$, $p$, $q$) arrow.r.double \
  & quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $q$, $tau_j$)) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$,
  $#tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)$) &::=
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$,
    $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$) and \
  & quad forall k. thin #pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $upsilon_k$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $#tbox($tau$)$) &::=
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $tau$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$,
  $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::= \
  & #kw("if") thin (alpha^? = emptyset or alpha^? in Alpha) thin #kw("then") \
  & quad (p = + arrow.r.double
      #jforgetbc($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $emptyset$, $#kw("false")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)) \
  & #kw("else") \
  & quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $overline(p)$, $tau_p$) and \
  & quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $tau_c$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $#tshrb($alpha^?$, $tau$)$) &::=
  #kw("true") \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $#tmutl($alpha^?$, $tau$)$) &::=
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $tau$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $#tshrl($alpha^?$, $tau$)$) &::=
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $tau$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $p$, $#tbot($tau$)$) &::= #kw("true")
$

We lift positive strong endability pointwise to environments:
$
#pstrongendableenv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Omega$) ::=
forall (x, tau) in Omega,
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $+$, $tau$).
$

*Definition ($#box[#raw("strong_end")]$ judgement):*
The strong-ending judgement $#jstrongend($cal(D)$, $Alpha$, $tau$, $tau'$)$
directly removes loans and replaces borrows with $bot$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-Literal],
      $$,
      $#jstrongend($cal(D)$, $Alpha$, $tau_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Var],
      $$,
      $#jstrongend($cal(D)$, $Alpha$, $a$, $a$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Box],
      $#jstrongend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Dead],
      $(alpha^? = emptyset or alpha^? in Alpha)
        quad #jcompat($cal(D)$, $tau_b$, $#tshrb($alpha^?$, $tau$)$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tshrb($alpha^?$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Live],
      $alpha^? != emptyset quad alpha^? in.not Alpha
        quad #jstrongend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tshrb($alpha^?$, $tau$)$,
        $#tshrb($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Dead],
      $(alpha^? = emptyset or alpha^? in Alpha)
        quad #jstrongend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Live],
      $alpha^? != emptyset quad alpha^? in.not Alpha
        quad #jstrongend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Dead],
      $(alpha^? = emptyset or alpha^? in Alpha)
        quad #jstrongend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Live],
      $alpha^? != emptyset quad alpha^? in.not Alpha
        quad #jstrongend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Bottom],
      $#jcompat($cal(D)$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tbot($tau$)$, $#tbot($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Tuple],
      $forall i. quad #jstrongend($cal(D)$, $Alpha$, $tau_i$, $tau'_i$)$,
      $#jstrongend($cal(D)$, $Alpha$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $,    [],



    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Dead],
      $(alpha^? = emptyset or alpha^? in Alpha)
        quad #jcompat($cal(D)$, $tau_b$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tbot($tau_b$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Live],
      $alpha^? != emptyset quad alpha^? in.not Alpha
        quad #jstrongend($cal(D)$, $Alpha$, $tau_p$, $tau'_p$)
        quad #jstrongend($cal(D)$, $Alpha$, $tau_c$, $tau'_c$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($alpha^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-Adt],
      $forall i. quad alpha'^?_i =
        #kw("if") thin alpha^?_i in Alpha thin #kw("then") thin emptyset
        thin #kw("else") thin alpha^?_i
        quad forall j. quad #jstrongend($cal(D)$, $Alpha$, $tau_j$, $tau'_j$)$,
      $#jstrongend($cal(D)$, $Alpha$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$,
        $#tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-Cons],
      $forall i. quad alpha'^?_i =
        #kw("if") thin alpha^?_i in Alpha thin #kw("then") thin emptyset
        thin #kw("else") thin alpha^?_i$,
      $forall j. quad #jstrongend($cal(D)$, $Alpha$, $tau_j$, $tau'_j$)
        quad forall k. quad #jstrongend($cal(D)$, $Alpha$, $upsilon_k$, $upsilon'_k$)$,
      $#jstrongend($cal(D)$, $Alpha$, tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        tcons($Tau$, $n$, $#ov($alpha'^?$)$, $#ov($tau'$)$, $#ov($upsilon'$)$))$,
    ) $),),
  caption: [BC types: strong lifetime-ending rules],
)

We lift strong ending pointwise to environments, preserving binding names and
the environment domain. Concretely, if
$Omega = [(x_i, tau_i)]_i$, then
$
#jstrongend($cal(D)$, $Alpha$, $Omega$, $Omega'$) ::=
exists (#ov($tau'$)). thin
  Omega' = [(x_i, tau'_i)]_i and
  forall i. thin #jstrongend($cal(D)$, $Alpha$, $tau_i$, $tau'_i$).
$

== Compatibility of regular and strong ending

The theorem below essentially tells us that we can derive a type-system from BC where strong lifetime ending replaces regular lifetime ending, at the condition we use strong-endability as the precondition for lifetime ending.

#pagebreak(weak: true)
*Theorem (Regular ending below strong ending):*
If
$
#pwellformedlftctx($Gamma$) quad
#pisendlftgroup($Gamma$, $Alpha$) quad
#pwellformed($cal(D)$, $Delta$, $Omega$) quad
#pstrongendableenv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Omega$) \
#jend($cal(D)$, $Alpha$, $Omega$, $Omega'$) quad
#jstrongend($cal(D)$, $Alpha$, $Omega$, $Omega''$),
$
then
$
#jsubenv($cal(D)$, $Delta$,
  $#lkill($Gamma$, $Alpha$)
    without {alpha <= beta | alpha in Alpha or beta in Alpha}$,
  $Omega'$, $Omega''$).
$
