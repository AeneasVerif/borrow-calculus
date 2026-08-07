#import "../helpers.typ": *
= Strong Reorganization

This section explores a simpler type system that would be directly derived from BC. In this system, lifetimes are not optional and the end lifetime operation replaces borrows with $bot$ while immediately eliminating loans.
The challenge is of course to design a stronger forgettable operation that is compatible with lifetime ending.
The type system we define is consistent with Rust - it should be trivially applicable to Rust.

*Definition ($#box[#raw("well_formed_lft_ctx")]$):*
A lifetime context is well formed when its set of constraints only constraints live lifetimes:
$
#pwellformedlftctx($Gamma$) ::= forall alpha thin beta,
  (alpha <= beta) in Gamma."constraints" arrow.r.double
  (Gamma tack.r alpha) and (Gamma tack.r beta).
$

*Definition ($#box[#raw("strong_forgettable")]$):*
The
$#pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$, $tau$)$
predicate is like regular forgettability but we recurse into _promised types_.
$
#pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$, $tau_"lit"$) &::=
  #kw("true") \
#pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$,
  $(#ov($tau_i$)$)) &::= \
  & forall i, #pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$, $tau_i$)\
#pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$,
  $#tcons($#ov($tau$)$)$) &::= \
  & forall i. thin
    #pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$, $tau_i$) \
#pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$,
  $#tbox($tau$)$) &::= \
  & #pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$, $tau$) \
#pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$,
  $#tmutb($beta^?$, $tau_p$, $tau_c$)$) &::= \
  & (#lkill($Gamma$, $beta^?$) tack.r tau_c <= tau_p) and \
  & #pstrongforgettable($Gamma$, $beta^?$, $#kw("true")$, $tau_p$) and \
  & #pstrongforgettable($Gamma$, $beta^?$, $#kw("true")$, $tau_c$) \
#pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$,
  $#tshrb($beta^?$, $tau$)$) &::= #kw("true") \
#pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$,
  $#tmutl($beta^?$, $tau$)$) &::= \
  & #pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$, $tau$) and \
  & (#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)) \
#pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$,
  $#tshrl($beta^?$, $tau$)$) &::= \
  & #pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$, $tau$) and \
  & (#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)) \
#pstrongforgettable($Gamma$, $alpha^?$, $#kw("inside")$,
  $#tbot($tau$)$) &::= #kw("true")
$

*Definition ($#box[#raw("strong_endable")]$):*
Unlike $#pallendable($Gamma$, $Alpha$, $tau$)$,
$#pstrongendable($Gamma$, $Alpha$, $tau$)$ recursively checks both the
promised and current types of every mutable borrow. For a borrow being ended,
it additionally requires strong forgettability.
$
#pstrongendable($Gamma$, $Alpha$, $tau_"lit"$) &::= #kw("true") \
#pstrongendable($Gamma$, $Alpha$, $(#ov($tau_i$)$) &::=
  forall i, #pstrongendable($Gamma$, $Alpha$, $tau_i$) \
#pstrongendable($Gamma$, $Alpha$, $#tcons($#ov($tau$)$)$) &::=
  forall i. thin #pstrongendable($Gamma$, $Alpha$, $tau_i$) \
#pstrongendable($Gamma$, $Alpha$, $#tbox($tau$)$) &::=
  #pstrongendable($Gamma$, $Alpha$, $tau$) \
#pstrongendable($Gamma$, $Alpha$,
  $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::= \
  & #pstrongendable($Gamma$, $Alpha$, $tau_p$) and
    #pstrongendable($Gamma$, $Alpha$, $tau_c$) and \
  & ((alpha^? = emptyset or alpha^? in Alpha)
      arrow.r.double \
  & quad #pstrongforgettable(
      $#lkill($Gamma$, $Alpha$)$, $emptyset$, $#kw("false")$,
      $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)) \
#pstrongendable($Gamma$, $Alpha$, $#tshrb($alpha^?$, $tau$)$) &::=
  #kw("true") \
#pstrongendable($Gamma$, $Alpha$, $#tmutl($alpha^?$, $tau$)$) &::=
  #pstrongendable($Gamma$, $Alpha$, $tau$) \
#pstrongendable($Gamma$, $Alpha$, $#tshrl($alpha^?$, $tau$)$) &::=
  #pstrongendable($Gamma$, $Alpha$, $tau$) \
#pstrongendable($Gamma$, $Alpha$, $#tbot($tau$)$) &::= #kw("true")
$

We lift strong endability pointwise to environments.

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
      name: [StrongEnd-Pair],
      $#jstrongend($Alpha$, $tau_0$, $tau'_0$)
        quad #jstrongend($Alpha$, $tau_1$, $tau'_1$)$,
      $#jstrongend($Alpha$, $(tau_0, tau_1)$, $(tau'_0, tau'_1)$)$,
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

We lift strong ending pointwise to environments.

== Compatibility of regular and strong ending

The theorem below essentially tells us that we can derive a type-system from BC where strong lifetime ending replaces regular lifetime ending, at the condition we use strong-endability as the precondition for lifetime ending.

*Theorem (Regular ending below strong ending):*
If
$
#pwellformedlftctx($Gamma$) quad
#pisendlftgroup($Gamma$, $Alpha$) quad
#pstrongendable($Gamma$, $Alpha$, $Omega$) \
#jend($Alpha$, $Omega$, $Omega'$) quad
#jstrongend($Alpha$, $Omega$, $Omega''$),
$
then
$
#jsubenv(
  $#lkill($Gamma$, $Alpha$)
    without {alpha <= beta | alpha in Alpha or beta in Alpha}$,
  $Omega'$, $Omega''$).
$