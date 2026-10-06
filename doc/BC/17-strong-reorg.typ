#import "../helpers.typ": *
= Strong Reorganization <sec-strong-reorg>

This section explores a simpler type system that would be directly derived
from BC. In this system, the end lifetime operation replaces borrows with
$bot$ while immediately eliminating loans.
The challenge is of course to design a stronger forgettable operation that is compatible with lifetime ending.
The type system we define is consistent with Rust - it should be trivially applicable to Rust.

This section states the rules for literals, tuples, ADTs, constructor
applications, mutable and shared borrows, mutable and shared loans, boxes, and
bottom, as well as reserved loans and borrows.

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
predicate is used by $#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau$)$
below, and nowhere else.

*Definition ($#box[#raw("strong_endable")]$):*
Unlike $#pendable($cal(D)$, $Delta$, $Gamma$, $tau$)$,
$#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau$)$ tracks the polarity of the
current position. The initial polarity is positive. Entering the promised
type of a mutable borrow reverses the polarity; all other recursive positions
preserve it. Reserved loans reverse it in $tau_p$, while reserved borrows
reverse it in $tau_f$.
The polarity $p$ belongs to ${+, -}$, with
$overline(+)= -$ and $overline(-)= +$.

#info[
We recurse into live shared borrows only because we need to check that, for nested
reserved borrows and loans, the activation lifetime is no longer than the mutable
borrow/loan lifetime: $Gamma tack.r alpha^? <= beta^?$. The problem is that with
the way the system is currently defined, we can not end the inner lifetime of
a reserved loan/borrow while preserving the activation lifetime and without
resorting to the $emptyset$ lifetime (the goal of strong-ending is to design a
type system that doesn't use $emptyset$).
]

#todo[It would be interesting to find a way of split reserved borrows/loans into two different
components: that would simplify the formalism and make it more flexible.]

A mutable borrow that is being ended is replaced by a $bot$, so nothing below
it is ever used and the recursion stops there. What is required instead is that
the borrow be forgettable in $Gamma$ --- which is exactly what makes
the regularly ended borrow a subtype of that $bot$. The requirement is imposed
only at positive polarity: at negative polarity the goal is
$bot <= #tmutb($emptyset$, $tau'_p$, $tau'_c$)$, which
#box[Subtype-MutableBorrow-Dead-Right] discharges without it, since $bot$ is
forgettable, $emptyset$ is dead, and both compatibility premises follow from
well-formedness.
#[
  #show math.equation: set block(breakable: true)
$
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau_"lit"$) &::= #kw("true") \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $a$) &::= #kw("true") \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $(#ov($tau_i$))$) &::=
  forall i, #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau_i$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$,
  $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$) &::=
  #padtlftok($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?$)$, $#ov($tau$)$) and \
  & quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
  & quad (forall j, q. thin
      #ppolarityok($#dtyvariance($T_d$, $j$)$, $p$, $q$) arrow.r.double \
  & quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $q$, $tau_j$)) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$,
  $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$) &::=
  forall k. thin #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $upsilon_k$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $#tbox($tau$)$) &::=
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$,
  $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) &::= \
  & #kw("if") thin (Gamma tack.r #ldead($alpha^?$)) thin #kw("then") \
  & quad (p = + arrow.r.double
      #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)) \
  & #kw("else") \
  & quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $overline(p)$, $tau_p$) and \
  & quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau_c$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $#tshrb($alpha^?$, $tau$)$) &::=
  #jlftlive($Gamma$, $alpha^?$) arrow.r.double
    #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $#tmutl($alpha^?$, $tau$)$) &::=
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $#tshrl($alpha^?$, $tau$)$) &::=
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau$) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $#tbot($tau$)$) &::= #kw("true") \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$,
  $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) &::= \
  &quad (Gamma tack.r alpha^? <= beta^?) and \
  &quad (#kw("if") thin (Gamma tack.r #ldead($alpha^?$)) thin #kw("then") \
  &quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$,
    $#tmutb($beta^?$, $tau_f$, $tau_p$)$) \
  &quad #kw("else") \
  &quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau_p$) and \
  &quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $overline(p)$, $tau_f$)) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$,
  $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) &::= \
  &quad (Gamma tack.r alpha^? <= beta^?) and \
  &quad (#kw("if") thin (Gamma tack.r #ldead($alpha^?$)) thin #kw("then") \
  &quad (p = + arrow.r.double
    #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$,
      $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)) and \
  &quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$,
    $#tmutl($beta^?$, $tau_f$)$) \
  &quad #kw("else") \
  &quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $overline(p)$, $tau_p$) and \
  &quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau_c$) and \
  &quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau_f$)) \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$,
  $#tsymb($s$, $tau_"lit"$)$) &::= #kw("true") \
#pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$,
  $#tite($s$, $tau_0$, $tau_1$)$) &::=
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau_0$) and \
  & quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $p$, $tau_1$)
$
]

#todo[
The goal of strong-endability is to build a type system on top of BC that
does not use optional lifetimes (the $emptyset$ lifetime is not very intuitive).
For mutable/shared borrows/loans it is rather straightforward: endability requires borrows to be forgettable
if their lifetime is dead, so we can directly replace them with $bot$, while we can eliminate loans.
For reserved borrows, it also works if we require the lifetime after activation to outlive the activation
lifetime (this is essentially a well-formedness property).
For ADTs it is a bit tricky, because when we need to end a lifetime parameter we can not simply replace
the ADT with $bot$ if it is in a contravariant position (e.g., a promised type). For instance:

```rust
struct S<'a-> { // 'a is contravariant
  x : fn(&'a mut u32)
  y : u32
}

// x -> S<'a>
let p = &mut x;
// x -> mut_loan 'b S<'a>
// p -> &'b mut (S<'a>|S<'a>)
//
// We can subtype x to lengthen 'c:
// 'c >= 'a
// x -> mut_loan 'b S<'c>
// p -> &'b mut (S<'a>|S<'a>)
//
// Now we end 'a:
// x -> mut_loan 'b S<'c>
// p -> &'b mut (S<empty>|S<empty>)
//
// It would be wrong to subtype p to &'b mut (bot|bot)
// because then we would be allowed to give back an uninitialized value to x
// (the problem is the promised type)!
```

There are several possibilities:
- allow $emptyset$ only in the ADT lifetime parameters. Then, when unfolding the ADT
  we would not simply substitute the lifetime in the expanded constructors, but would
  also immediately eliminate the borrows/loans with $emptyset$ (the invariant is that
  $emptyset$ can only be used as an ADT lifetime parameter).
- make the rules even stronger so that we can always eliminate ADTs with empty lifetimes.
  A possibility is to force ending all borrows that have dead, inner lifetimes (in other words:
  outer borrows do not survive inner borrows). It would be a bit of a shame, though.
- something else entirely?
]

We lift positive strong endability pointwise to environments:
$
#pstrongendableenv($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
forall (x, tau) in Omega,
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $+$, $tau$).
$

*Definition ($#box[#raw("strong_end")]$ judgement):*
Unlike regular ending, the strong-ending judgement
$#jstrongend($cal(D)$, $Gamma$, $tau$, $tau'$)$ additionally removes loans and
replaces borrows with $bot$ when their lifetimes
are dead in $Gamma$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-Literal],
      $$,
      $#jstrongend($cal(D)$, $Gamma$, $tau_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Var],
      $$,
      $#jstrongend($cal(D)$, $Gamma$, $a$, $a$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Box],
      $#jstrongend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Dead],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_b$, $#tshrb($alpha^?$, $tau$)$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tshrb($alpha^?$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jstrongend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tshrb($alpha^?$, $tau$)$,
        $#tshrb($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Dead],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jstrongend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jstrongend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Dead],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jstrongend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-ReservedBorrow-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tmutb($beta^?$, $tau_f$, $tau_p$)$, $tau'$)$,
      $#jstrongend($cal(D)$, $Gamma$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-ReservedBorrow-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jstrongend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jstrongend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)$,
      $#jstrongend($cal(D)$, $Gamma$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha^?$, $tau'_p$, $beta^?$, $tau'_f$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-ReservedLoan-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tmutl($beta^?$, $tau_f$)$, $tau'$)$,
      $#jstrongend($cal(D)$, $Gamma$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-ReservedLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jstrongend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jstrongend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jstrongend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)$,
      $#jstrongend($cal(D)$, $Gamma$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha^?$, $tau'_p$, $tau'_c$, $beta^?$, $tau'_f$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jstrongend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Bottom],
      $#jcompat($cal(D)$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tbot($tau$)$, $#tbot($tau'$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-Tuple],
      $forall i. quad #jstrongend($cal(D)$, $Gamma$, $tau_i$, $tau'_i$)$,
      $#jstrongend($cal(D)$, $Gamma$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Dead],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jcompat($cal(D)$, $tau_b$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tbot($tau_b$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Live],
      $#jlftlive($Gamma$, $alpha^?$)
        quad #jstrongend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jstrongend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($alpha^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-Adt],
      $forall i. quad alpha'^?_i =
        #kw("if") thin (Gamma tack.r #ldead($alpha^?_i$))
        thin #kw("then") thin emptyset
        thin #kw("else") thin alpha^?_i
        quad forall j. quad #jstrongend($cal(D)$, $Gamma$, $tau_j$, $tau'_j$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$,
        $#tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-Cons],
      $#ov($tau$).#kw("length") = #ov($tau'$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)
        quad forall k. quad #jstrongend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jstrongend($cal(D)$, $Gamma$, tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$),
        tcons($Tau$, $n$, $#ov($tau'$)$, $#ov($upsilon'$)$))$,
    ) $),
    $ #nrule(
      name: [StrongEnd-Symbolic],
      $$,
      $#jstrongend($cal(D)$, $Gamma$,
        $#tsymb($s$, $tau_"lit"$)$, $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-IfThenElse],
      $#jstrongend($cal(D)$, $Gamma$, $tau_0$, $tau'_0$)
        quad #jstrongend($cal(D)$, $Gamma$, $tau_1$, $tau'_1$)$,
      $#jstrongend($cal(D)$, $Gamma$, $#tite($s$, $tau_0$, $tau_1$)$,
        $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),),
  caption: [BC types: strong lifetime-ending rules],
)

#info[
Rules StrongEnd-ReservedBorrow-Live and StrongEnd-ReservedLoan-Live would be
equivalent if we added the premise that $beta^?$ is live, as this is implied by
the strong-endability predicate (that requires $alpha^? <= beta^?$). We
deliberately omit this premise to make it clear that the
StrongEnd-ReservedBorrow-... and StrongEnd-ReservedLoan-... rules cover all the
cases.
]

We lift strong ending pointwise to environments, preserving binding names and
the environment domain. Concretely, if
$Omega = [(x_i, tau_i)]_i$, then
$
#jstrongend($cal(D)$, $Gamma$, $Omega$, $Omega'$) ::=
exists (#ov($tau'$)). thin
  Omega' = [(x_i, tau'_i)]_i and
  forall i. thin #jstrongend($cal(D)$, $Gamma$, $tau_i$, $tau'_i$).
$

== Compatibility of regular and strong ending

The theorem below essentially tells us that we can derive a type-system from BC where strong lifetime ending replaces regular lifetime ending, at the condition we use strong-endability as the precondition for lifetime ending.

#pagebreak(weak: true)
*Theorem (Regular ending below strong ending):*
If
$
#pendablelifetimectx($Gamma$, $Alpha$) quad
#pwellformed($cal(D)$, $Delta$, $Omega$) quad
#pstrongendableenv($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$) \
#jend($cal(D)$, $#lkill($Gamma$, $Alpha$)$, $Omega$, $Omega'$) quad
#jstrongend($cal(D)$, $#lkill($Gamma$, $Alpha$)$, $Omega$, $Omega''$),
$
then
$
#jsubenv($cal(D)$, $Delta$,
  $#lkill($Gamma$, $Alpha$)$,
  $Omega'$, $Omega''$).
$
