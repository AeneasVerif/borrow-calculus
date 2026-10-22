#import "../helpers.typ": *
= Strong Reorganization <sec-strong-reorg>

This section explores a simpler type system that would be directly derived
from BC. In this system, the end lifetime operation replaces borrows with
$bot$ while immediately eliminating loans.
The challenge is of course to design a stronger forgettable operation that is compatible with lifetime ending.
The type system we define is consistent with Rust - it should be trivially applicable to Rust.

*Definition ($#box[#raw("has_dead_borrow")]$):*
$#phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau$)$ holds when $tau$ may use a lifetime dead in
$Gamma$, through a borrow or as an ADT lifetime argument (ADTs are opaque, so
we conservatively treat their lifetime arguments as if they were used by a
borrow). We ignore lifetimes used in loans (we can eliminate loans), and thus
the activation lifetime $alpha^?$ of a reserved borrow (ending it activates the borrow)
and the lifetimes of a reserved loan. For function pointers, a constraint whose
longer lifetime is dead (e.g. $emptyset$) also counts, and so does not being callable
($#pcallable($cal(D)$, $Delta$, $tau$)$, @sec-callable).
#[
  #show math.equation: set block(breakable: true)
$
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_"lit"$) ::= #kw("false") \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $a$) ::= #kw("false") \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $(#ov($tau_i$))$) ::= exists i. thin #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_i$) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$) ::= \
& quad quad (exists i. thin Gamma tack.r #ldead($alpha^?_i$))
  or (exists j. thin #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_j$)) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$) ::=
  exists k. thin #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $upsilon_k$) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tbox($tau$)$) ::= #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau$) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) ::= \
& quad quad (Gamma tack.r #ldead($alpha^?$)) or #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_p$)
  or #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_c$) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$) ::=
  (Gamma tack.r #ldead($alpha^?$)) or #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau$) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$) ::= #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau$) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$) ::= #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau$) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tbot($tau$)$) ::= #kw("false") \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$) ::= \
& quad quad not #pcallable($cal(D)$, $Delta$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$) or exists #ov($beta$). thin
  #pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$)$) and \
& quad quad ((exists k. thin #phasdeadborrow($cal(D)$, $Delta$, $#laddlivev($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $tau_k$)$))
  or #phasdeadborrow($cal(D)$, $Delta$, $#laddlivev($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $tau$)$) \
& quad quad quad or (exists (gamma^? <= gamma'^?) in #topen($#ov($beta$)$, $C$). thin
  #laddlivev($Gamma$, $#ov($beta$)$) tack.r #ldead($gamma'^?$))) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) ::= \
& quad quad (Gamma tack.r #ldead($beta^?$)) or #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_p$)
  or #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_f$) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) ::= \
& quad quad #kw("if") thin (Gamma tack.r #ldead($alpha^?$)) thin #kw("then")
    thin #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_f$) \
& quad quad #kw("else") thin #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_p$) or #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_c$)
    or #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_f$) \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tsymb($s$, $tau_"lit"$)$) ::= #kw("false") \
& #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tite($s$, $tau_0$, $tau_1$)$) ::=
  #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_0$) or #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_1$)
$
]

*Definition ($#box[#raw("strong_endable")]$):*
Strong ending replaces with $bot$ every outermost borrow or ADT satisfying
$#phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau$)$ (in short: whenever we need to end an inner borrow, we "forget"
the outer borrow) --- we require such a value to be forgettable.
It also eliminates dead loans and activated reserved borrows and loans.

#info[
We recurse into shared borrows and function pointers that are not eliminated only because we need to check that, for nested
reserved borrows and loans, the activation lifetime is no longer than the mutable
borrow/loan lifetime: $Gamma tack.r alpha^? <= beta^?$. The problem is that with
the way the system is currently defined, we can not end the inner lifetime of
a reserved loan/borrow while preserving the activation lifetime and without
resorting to the $emptyset$ lifetime (the goal of strong-ending is to design a
type system that doesn't use $emptyset$).
]

#todo[It would be interesting to find a way of splitting reserved borrows/loans into two different
components: that would simplify the formalism and make it more flexible.]

#[
  #show math.equation: set block(breakable: true)
$
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_"lit"$) ::= #kw("true") \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $a$) ::= #kw("true") \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $(#ov($tau_i$))$) ::= forall i, #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_i$) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$) ::= \
& quad quad #kw("if") thin #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$) thin #kw("then") \
& quad quad quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$) \
& quad quad #kw("else") \
& quad quad quad forall j. thin #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_j$) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$) ::= \
& quad quad forall k. thin #pstrongendable($cal(D)$, $Delta$, $Gamma$, $upsilon_k$) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tbox($tau$)$) ::= #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau$) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) ::= \
& quad quad #kw("if") thin #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) thin #kw("then") \
& quad quad quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) \
& quad quad #kw("else") \
& quad quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_p$) and #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_c$) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$) ::= \
& quad quad #kw("if") thin #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$) thin #kw("then") \
& quad quad quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $#tshrb($alpha^?$, $tau$)$) \
& quad quad #kw("else") \
& quad quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau$) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$) ::= #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau$) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$) ::= #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau$) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tbot($tau$)$) ::= #kw("true") \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$) ::= \
& quad quad #kw("if") thin #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$) thin #kw("then") thin #kw("true") \
& quad quad #kw("else") thin exists #ov($beta$). thin
  #pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$)$) and \
& quad quad quad (forall k. thin #pstrongendable($cal(D)$, $Delta$, $#laddlivev($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $tau_k$)$)) \
& quad quad quad and #pstrongendable($cal(D)$, $Delta$, $#laddlivev($Gamma$, $#ov($beta$)$)$, $#topen($#ov($beta$)$, $tau$)$) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) ::= \
& quad quad (Gamma tack.r alpha^? <= beta^?) and \
& quad quad (#kw("if") thin (Gamma tack.r #ldead($alpha^?$)) thin #kw("then") \
& quad quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tmutb($beta^?$, $tau_f$, $tau_p$)$) \
& quad quad #kw("else if") thin #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) thin #kw("then") \
& quad quad quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) \
& quad quad #kw("else") \
& quad quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_p$) and #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_f$)) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) ::= \
& quad quad (Gamma tack.r alpha^? <= beta^?) and \
& quad quad (#kw("if") thin (Gamma tack.r #ldead($alpha^?$)) thin #kw("then") \
& quad quad quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) and \
& quad quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tmutl($beta^?$, $tau_f$)$) \
& quad quad #kw("else") \
& quad quad quad not #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau_p$) and #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_p$) and \
& quad quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_c$) and #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_f$)) \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tsymb($s$, $tau_"lit"$)$) ::= #kw("true") \
& #pstrongendable($cal(D)$, $Delta$, $Gamma$, $#tite($s$, $tau_0$, $tau_1$)$) ::= \
& quad quad #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_0$) and #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau_1$)
$
]

#info[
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

A natural solution would be to allow $emptyset$ only in the ADT lifetime
parameters. Then, modulo some stricter well-formedness constraints and
stronger typing rules that would enforce the invariant that whenever
an ADT value is in the context, then all its inner borrows are forgettable,
when unfolding the ADT we would not simply substitute the
lifetime in the expanded constructors, but would also immediately eliminate the
borrows/loans with $emptyset$ (the invariant is that $emptyset$ can only be used
as an ADT lifetime parameter). Making this work requires the
#link(<info-dead-right>)[Dead-Right rules] to eliminate the dead borrows of
that appear in contravariant positions (e.g., in promised types),
but these rules are unsound once we add function pointers.

We thus resort to a more conservative solution: whenever an inner borrow needs
to end, we "forget" the outer borrow (in a sense we end it, though we don't
need to actually end its lifetime).
]

We lift strong endability pointwise to environments:
$
#pstrongendableenv($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
forall (x, tau) in Omega,
  #pstrongendable($cal(D)$, $Delta$, $Gamma$, $tau$).
$

*Definition ($#box[#raw("strong_end")]$ judgement):*
Unlike regular ending, the strong-ending judgement
$#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)$ additionally removes loans and
replaces with $bot$ the outermost borrows and ADTs satisfying
$#phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $tau$)$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [StrongEnd-Literal],
      $$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Var],
      $$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $a$, $a$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Box],
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Dead],
      $#phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
      $#jcompat($cal(D)$, $tau_b$, $#tshrb($alpha^?$, $tau$)$) quad #pwellformed($cal(D)$, $Delta$, $tau_b$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedBorrow-Live],
      $not #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$,
        $#tshrb($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Dead],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-MutLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Dead],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-ReservedBorrow-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tmutb($beta^?$, $tau_f$, $tau_p$)$, $tau'$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-ReservedBorrow-Dead],
      $#jlftlive($Gamma$, $alpha^?$)
        quad #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
      $#jcompat($cal(D)$, $tau_b$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)
        quad #pwellformed($cal(D)$, $Delta$, $tau_b$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$, $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-ReservedBorrow-Live],
      $#jlftlive($Gamma$, $alpha^?$)
        quad not #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_f$, $tau'_f$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha^?$, $tau'_p$, $beta^?$, $tau'_f$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-ReservedLoan-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tmutl($beta^?$, $tau_f$)$, $tau'$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-ReservedLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_f$, $tau'_f$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha^?$, $tau'_p$, $tau'_c$, $beta^?$, $tau'_f$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-SharedLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [StrongEnd-Bottom],
      $#jcompat($cal(D)$, $tau$, $tau'$) quad #pwellformed($cal(D)$, $Delta$, $tau'$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tbot($tau$)$, $#tbot($tau'$)$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-FnPtr-Dead],
      $#phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$)$,
      $#jcompat($cal(D)$, $tau_b$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$)
        quad #pwellformed($cal(D)$, $Delta$, $tau_b$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-FnPtr-Live],
      $not #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$)$,
      $#pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$)$)$,
      $Gamma' = #laddlivev($Gamma$, $#ov($beta$)$)$,
      $forall k. thin #jstrongend($cal(D)$, $Delta$, $Gamma'$, $#topen($#ov($beta$)$, $tau_k$)$, $tau''_k$)
        quad tau'_k = #tclose($#ov($beta$)$, $tau''_k$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma'$, $#topen($#ov($beta$)$, $tau$)$, $tau''$)
        quad tau' = #tclose($#ov($beta$)$, $tau''$)$,
      $C' = #tclose($#ov($beta$)$, $#pendc($Gamma'$, $#topen($#ov($beta$)$, $C$)$)$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$,
        $#tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-Tuple],
      $forall i. quad #jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_i$, $tau'_i$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Dead],
      $#phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
        quad #jcompat($cal(D)$, $tau_b$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
        quad #pwellformed($cal(D)$, $Delta$, $tau_b$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tbot($tau_b$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-MutBorrow-Live],
      $not #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
        quad #jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($alpha^?$, $tau'_p$, $tau'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-Adt-Dead],
      $#phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$)
        quad #jcompat($cal(D)$, $tau_b$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$)$,
      $#pwellformed($cal(D)$, $Delta$, $tau_b$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$,
        $#tbot($tau_b$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-Adt],
      $not #phasdeadborrow($cal(D)$, $Delta$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$)
        quad forall j. quad #jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_j$, $tau'_j$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$,
        $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)
        quad forall j. quad #pwellformed($cal(D)$, $Delta$, $tau'_j$)$,
      $forall k. quad #jstrongend($cal(D)$, $Delta$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$),
        tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$))$,
    ) $),
    $ #nrule(
      name: [StrongEnd-Symbolic],
      $$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$,
        $#tsymb($s$, $tau_"lit"$)$, $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [StrongEnd-IfThenElse],
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_0$, $tau'_0$)
        quad #jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_1$, $tau'_1$)$,
      $#jstrongend($cal(D)$, $Delta$, $Gamma$, $#tite($s$, $tau_0$, $tau_1$)$,
        $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),),
  caption: [BC types: strong lifetime-ending rules],
)

#info[
Rule StrongEnd-ReservedLoan-Live would be
equivalent if we added the premise that $beta^?$ is live, as this is implied by
the strong-endability predicate (that requires $alpha^? <= beta^?$). We
deliberately omit this premise to make it clear that the
StrongEnd-ReservedLoan-... rules cover all the
cases.
]

We lift strong ending pointwise to environments, preserving binding names and
the environment domain. Concretely, if
$Omega = [(x_i, tau_i)]_i$, then
$
#jstrongend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$) ::=
exists (#ov($tau'_i$)). thin
  Omega' = [(x_i, tau'_i)]_i and
  forall i. thin #jstrongend($cal(D)$, $Delta$, $Gamma$, $tau_i$, $tau'_i$).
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
#jend($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$, $Omega'$) quad
#jstrongend($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$, $Omega''$),
$
then
$
#jsubenv($cal(D)$, $Delta$,
  $#lkill($Gamma$, $Alpha$)$,
  $Omega'$, $Omega''$).
$
