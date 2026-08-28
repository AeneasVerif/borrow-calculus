#import "../helpers.typ": *
== Rvalue

The evaluation of rvalues uses the same judgement as operands: $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$, $tau$, $Omega'$)$.
Note that operands are also rvalues: there is therefore no rule to state here,
while the mechanization splits the judgement in two and uses a rule `Rv-Op` to
inject an operand evaluation into an rvalue evaluation.
We only show an excerpt of the rules for unary and binary operations.

#todo[
For reserved borrows we'll add reserved borrows/loans.
A reserved loan is a marker with three types:
- promised type: the type that must hold when ending the mutable borrow (after it has been activated). This is the type we will use for the mutable loan once we promote the reserved loan into a mutable loan.
- activation type: the type that must hold upon activating the reserved loan (and its corresponding borrow)
- current type: the type that currently holds

A reserved borrow will have two types:
- promised type: the promised type of the borrow, once it gets activated into a mutable borrow
- activation type: the type that will become the current type once we activate the reserved borrow into a mutable borrow

Note that the following types must be equal (or rather: there will be subtyping relation):
- reserved loan activation type is the same as the reserved borrow activation type
- reserved loan promised type is the same as the reserved borrow promised type

In the place evaluation rules: we can dive into a reserved borrow even if the projection is empty.
In operand rules: check that no reserved borrows in the rvalue.

Activation: this is a global reorganization rule, at the lifetime level.
Ending: it's also possible to end reserved borrows and loans before they get activated, without conditions.
]

#todo[
Actually for reserved borrows: better to have reserved loans and reserved borrows linked by a unique loan identifier (we don't really care about lifetimes). Conditions for promotion: no conditions about the value inside the loan, but the loan itself must not be inside a shared loan.
]

#todo[
Shared borrows. What about the following rule:

```
Omega |- p =>immut tau, pi
Gamma |- tau_p <= tau_c <= tau <= tau_l
Gamma |- alpha >= beta
Omega[pi] <- shared_loan alpha tau_l = Omega'
===================================================
Gamma, Omega |- &p down &beta (tau_p|tau_c), Omega'
```
]

*Definition (all valid):* $#jallvalid($Gamma$, $tau$)$ means that all the lifetimes used
in $tau$ are valid according to $Gamma$; see @sec-all-live for the defining clauses.

#figure(
  grid(
    columns: 2,
    column-gutter: 0em,
    row-gutter: 2em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau_c$, $pi$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$) quad Gamma tack.r tau_p$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jwrite($Omega$, $pi$, $#tmutl[$alpha$][$tau_p$]$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#embrw($p$)$, $#tmutb[$beta$][$tau_p$][$tau_c$]$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $tau$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $cal(D), Delta, Gamma tack.r tau subtype tau_"l"
        quad cal(D), Delta, Gamma tack.r tau_"l" ssubtype tau_"c"$,
      $Gamma tack.r tau_"l" quad Gamma tack.r tau_"c"$,
      $#jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau_"l"$]$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$beta$][$tau_"c"$]$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
          $#tshrb($alpha$, $tau_l$)$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplacetyg($Gamma$, $tau_l$, $P$, $#kderef($beta$)$, $tau$, $pi'$)$,
      $cal(D), Delta, Gamma tack.r tau ssubtype tau_"c" quad Gamma tack.r tau_"c"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat [*] pconcat P)$)$, $#tshrb[$beta$][$tau_c$]$, $Omega$)$,
    ) $),
      grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$,
          $#tshrl($alpha$, $tau_l$)$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplacetyg($Gamma$, $tau_l$, $P$, $#kderef($beta$)$, $tau$, $pi'$)$,
      $cal(D), Delta, Gamma tack.r tau ssubtype tau_"c" quad Gamma tack.r tau_"c"$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$, $#tshrb[$beta$][$tau_c$]$, $Omega$)$,
    ) $),
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $sans("bool")$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $!o p$, $sans("bool")$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $sans("u32")$, $Omega_1$) quad #jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $sans("u32")$, $Omega_2$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1 + o p_2$, $sans("u32")$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $tau$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#enew($o p$)$, $#tbox($tau$)$, $Omega'$)$,
    ) $,
    $... #text("(remaining unops, binops, etc.)")$
  ),
  caption: [Rvalue evaluation rules],
) <fig-rvalue-eval>

#info[
We used to allow creating shared reborrows from shared loans hidden inside shared borrows.
In such setting, a longer lifetime for a shared loan in a shared borrow implies
that we can do more things (we can create longer reborrows), so in the subtyping
relation we have to _shorten_ lifetimes when subtyping the types accessible behind
shared borrows. We dropped that because of ADTs: the rules about ADTs are a bit heavy
if we allow that, because we need to take into account regular subtyping and shared
subtyping, making reasoning about the ADT parameters and their variance overly complex
for not much expressiveness gain.

The rules were as follows (the important difference is that, as stated above, shared
subtyping of shared loans required _shortening_ the loans):

#grid(
  columns: 2,
  column-gutter: 1.5em,
  row-gutter: 1.5em,
  $ #nrule(
    name: [SharedSubtype-SharedLoan],
    $Gamma tack.r alpha^? >= beta^? quad cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
    $cal(D), Delta, Gamma tack.r #tshrl($alpha^?$, $tau$) ssubtype #tshrl($beta^?$, $tau'$)$,
  ) $,
  $ #nrule(
    name: [SharedSubtype-SharedLoan-Dead-Right],
    $Gamma tack.r #ldead($alpha^?$) quad cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
    $cal(D), Delta, Gamma tack.r tau ssubtype #tshrl($alpha^?$, $tau'$)$,
  ) $,
  grid.cell(colspan: 2,
  $ #nrule(
    name: [Rv-SharedBorrow-Loan],
    $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#tshrl($alpha$, $tau_l$)$, $pi$)$,
    $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
    $#jplacetyg($Gamma$, $tau_l$, $P$, $#kderef($beta$)$, $tau$, $pi'$)$,
    $cal(D), Delta, Gamma tack.r tau ssubtype tau_"c" quad Gamma tack.r tau_"c"$,
    $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$, $#tshrb[$beta$][$tau_c$]$, $Omega$)$,
  ) $),
)

We could use the rules to do the following:
```rust
let x = (0, 1);
let p0 = &x.0;
let p1 = &x;
// x  -> shared_loan beta (shared_loan alpha u32, u32)
// p0 -> &alpha u32
// p1 -> &beta (shared_loan alpha u32, u32)
let p2 = &x.0; // we can use the loan lifetime (alpha)
// p2 -> &alpha u32
let p3 = &x.0; // we can also use the borrow lifetime (beta)
// p3 -> &beta u32
```

The problem with ADTs is as follows:
```rust
struct A<'a>(shared_loan 'a u32);
```
The invariant about the concrete values specifies that all field values
must be `<=` the expected type. This means that `A` should contain a value
that is shared for `'b <= 'a`. But if we have a shared borrow of `A`,
we expect the fields of `A` to be `<=^&` the expected field types.
This means that if we want ADTs to be usable with shared borrows, we need
their field values to be both `<=` and `<=^&` the expected field types.
The consequence is that under the older rules, we would need all lifetimes
used for shared loans inside ADTs to be invariant, which is a bit restrictive.
I decided to relax the ADT subtyping rules in exchange of restricting the
creation of shared reborrows - the former seems more useful.
]
