#import "../helpers.typ": *
= Strong Reorganization

This section explores a simpler type system that would be directly derived
from BC. In this system, the end lifetime operation replaces borrows with
$bot$ while immediately eliminating loans.
The challenge is of course to design a stronger forgettable operation that is compatible with lifetime ending.
The type system we define is consistent with Rust - it should be trivially applicable to Rust.

This section states the rules for literals, tuples, constructor applications,
mutable and shared borrows, mutable and shared loans, boxes, and bottom.
Constructor applications are retained in the reference even though the
current Lean `BC.Value` datatype does not yet support them.

*Definition ($#box[#raw("well_formed_lft_ctx")]$):*
A lifetime context is well formed when its set of constraints only constraints live lifetimes:
$
#pwellformedlftctx($Gamma$) ::= forall alpha thin beta,
  (alpha <= beta) in Gamma."constraints" arrow.r.double
  (Gamma tack.r alpha) and (Gamma tack.r beta).
$

*Definition ($#box[#raw("well_formed")]$):*
A type is well formed when the promised and current types of every mutable
borrow are compatible. The predicate recursively checks both sides of mutable
borrows and all other type payloads. Bottom annotations are ignored.
$
#pwellformed($tau_"lit"$) &::= #kw("true") \
#pwellformed($a$) &::= #kw("true") \
#pwellformed($(#ov($tau_i$)$)) &::=
  forall i, #pwellformed($tau_i$) \
#pwellformed($#tcons($#ov($tau$)$)$) &::=
  forall i. thin #pwellformed($tau_i$) \
#pwellformed($#tbox($tau$)$) &::= #pwellformed($tau$) \
#pwellformed($#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::=
  #jcompat($tau_p$, $tau_c$) and
  #pwellformed($tau_p$) and #pwellformed($tau_c$) \
#pwellformed($#tshrb($alpha^?$, $tau$)$) &::= #pwellformed($tau$) \
#pwellformed($#tmutl($alpha^?$, $tau$)$) &::= #pwellformed($tau$) \
#pwellformed($#tshrl($alpha^?$, $tau$)$) &::= #pwellformed($tau$) \
#pwellformed($#tbot($tau$)$) &::= #kw("true")
$

We lift well-formedness pointwise to environments:
$
#pwellformed($Omega$) ::= forall (x, tau) in Omega,
  #pwellformed($tau$).
$

*Definition ($#box[#raw("strong_endable")]$):*
Unlike $#pendable($Delta$, $Gamma$, $Alpha$, $tau$)$,
$#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $tau$)$ tracks the polarity of the
current position. The initial polarity is positive. Entering the promised
type of a mutable borrow reverses the polarity; all other recursive positions
preserve it. A mutable borrow being ended is checked only at positive
polarity.
The polarity $p$ belongs to ${+, -}$, with
$overline(+)= -$ and $overline(-)= +$.
$
#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $tau_"lit"$) &::= #kw("true") \
#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $a$) &::= #kw("true") \
#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $(#ov($tau_i$))$) &::=
  forall i, #pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $tau_i$) \
#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $#tcons($#ov($tau$)$)$) &::=
  forall i. thin #pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $tau_i$) \
#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $#tbox($tau$)$) &::=
  #pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $tau$) \
#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$,
  $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::= \
  & #kw("if") thin
      (alpha^? = emptyset or alpha^? in Alpha)
    #kw("then") \
  & quad #kw("if") thin p = + #kw("then")
      #jsubtype($Delta$, 
        $#lkill($Gamma$, $alpha^?$)$, $tau_c$, $tau_p$)
    #kw("else") thin #kw("true") \
  & #kw("else") \
  & quad #pstrongendable($Delta$, $Gamma$, $Alpha$, $overline(p)$, $tau_p$) and
      #pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $tau_c$) \
#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $#tshrb($alpha^?$, $tau$)$) &::=
  #kw("true") \
#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $#tmutl($alpha^?$, $tau$)$) &::=
  #pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $tau$) \
#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $#tshrl($alpha^?$, $tau$)$) &::=
  #pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $tau$) \
#pstrongendable($Delta$, $Gamma$, $Alpha$, $p$, $#tbot($tau$)$) &::= #kw("true")
$

We lift positive strong endability pointwise to environments:
$
#pstrongendableenv($Delta$, $Gamma$, $Alpha$, $Omega$) ::=
forall (x, tau) in Omega,
  #pstrongendable($Delta$, $Gamma$, $Alpha$, $+$, $tau$).
$

*Definition ($#box[#raw("strong_end")]$ judgement):*
The strong-ending judgement $#jstrongend($Alpha$, $tau$, $tau'$)$ directly removes loans and replaces borrows with $bot$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-Literal],
      $$,
      $#jstrongend($Alpha$, $tau_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Var],
      $$,
      $#jstrongend($Alpha$, $a$, $a$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Tuple],
      $forall i. quad #jstrongend($Alpha$, $tau_i$, $tau'_i$)$,
      $#jstrongend($Alpha$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Cons],
      $forall i. quad #jstrongend($Alpha$, $tau_i$, $tau'_i$)$,
      $#jstrongend($Alpha$, $#tcons($#ov($tau$)$)$,
        $#tcons($#ov($tau'$)$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Box],
      $#jstrongend($Alpha$, $tau$, $tau'$)$,
      $#jstrongend($Alpha$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Dead],
      $(alpha^? = emptyset or alpha^? in Alpha)
        quad #jcompat($tau_b$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jstrongend($Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tbot($tau_b$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Live],
      $alpha^? != emptyset quad alpha^? in.not Alpha
        quad #jstrongend($Alpha$, $tau_p$, $tau'_p$)
        quad #jstrongend($Alpha$, $tau_c$, $tau'_c$)$,
      $#jstrongend($Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($alpha^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Dead],
      $(alpha^? = emptyset or alpha^? in Alpha)
        quad #jcompat($tau_b$, $#tshrb($alpha^?$, $tau$)$)$,
      $#jstrongend($Alpha$, $#tshrb($alpha^?$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Live],
      $alpha^? != emptyset quad alpha^? in.not Alpha
        quad #jstrongend($Alpha$, $tau$, $tau'$)$,
      $#jstrongend($Alpha$, $#tshrb($alpha^?$, $tau$)$,
        $#tshrb($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Dead],
      $(alpha^? = emptyset or alpha^? in Alpha)
        quad #jstrongend($Alpha$, $tau$, $tau'$)$,
      $#jstrongend($Alpha$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Live],
      $alpha^? != emptyset quad alpha^? in.not Alpha
        quad #jstrongend($Alpha$, $tau$, $tau'$)$,
      $#jstrongend($Alpha$, $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Dead],
      $(alpha^? = emptyset or alpha^? in Alpha)
        quad #jstrongend($Alpha$, $tau$, $tau'$)$,
      $#jstrongend($Alpha$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Live],
      $alpha^? != emptyset quad alpha^? in.not Alpha
        quad #jstrongend($Alpha$, $tau$, $tau'$)$,
      $#jstrongend($Alpha$, $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Bottom],
      $$,
      $#jstrongend($Alpha$, $#tbot($tau$)$, $#tbot($tau$)$)$,
    ) $,
  ),
  caption: [BC types: strong lifetime-ending rules],
)

We lift strong ending pointwise to environments, preserving binding names and
the environment domain. Concretely, if
$Omega = [(x_i, tau_i)]_i$, then
$
#jstrongend($Alpha$, $Omega$, $Omega'$) ::=
exists (#ov($tau'$)). thin
  Omega' = [(x_i, tau'_i)]_i and
  forall i. thin #jstrongend($Alpha$, $tau_i$, $tau'_i$).
$

== Compatibility of regular and strong ending

The theorem below essentially tells us that we can derive a type-system from BC where strong lifetime ending replaces regular lifetime ending, at the condition we use strong-endability as the precondition for lifetime ending.

#pagebreak(weak: true)
*Theorem (Regular ending below strong ending):*
If
$
#pwellformedlftctx($Gamma$) quad
#pisendlftgroup($Gamma$, $Alpha$) quad
#pwellformed($Omega$) quad
#pstrongendableenv($Delta$, $Gamma$, $Alpha$, $Omega$) \
#jend($Alpha$, $Omega$, $Omega'$) quad
#jstrongend($Alpha$, $Omega$, $Omega''$),
$
then
$
#jsubenv($Delta$, 
  $#lkill($Gamma$, $Alpha$)
    without {alpha <= beta | alpha in Alpha or beta in Alpha}$,
  $Omega'$, $Omega''$).
$