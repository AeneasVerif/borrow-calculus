#import "../helpers.typ": *
== Rvalue

The evaluation of rvalues uses the same judgement as operands: $#jeval($Gamma$, $Omega$, $r v$, $tau$, $Omega'$)$.
Note that operands are also rvalues. We only show an excerpt of the rules for unary and binary operations.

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

*Definition (all live):* $Gamma tack.r tau$ means that all the lifetimes used in $tau$ are live according to $Gamma$.

#figure(
  grid(
    columns: 2,
    column-gutter: 0em,
    row-gutter: 2em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau_c$, $pi$)$,
      $#jcompat($tau_p$, $tau_c$) quad Gamma tack.r tau_p$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jwrite($Omega$, $pi$, $#tmutl[$alpha$][$tau_p$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#embrw($p$)$, $#tmutb[$beta$][$tau_p$][$tau_c$]$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $tau$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $Gamma tack.r tau subtype tau_"l" quad Gamma tack.r tau_"l" ssubtype tau_"c"$,
      $Gamma tack.r tau_"l" quad Gamma tack.r tau_"c"$,
      $#jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau_"l"$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$beta$][$tau_"c"$]$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loaned],
      $(#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
          $#tshrl($alpha$, $tau_l$)$, $pi$))
        or (#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
          $#tshrb($alpha$, $tau_l$)$, $pi$))$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplacetyg($Gamma$, $tau_l$, $P$, $#kderef($beta$)$, $tau$, $pi'$)$,
      $Gamma tack.r tau ssubtype tau_"c" quad Gamma tack.r tau_"c"$,
      $#jeval($Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$, $#tshrb[$beta$][$tau_c$]$, $Omega$)$,
    ) $),
    /*grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jplace($Omega$, $p$, $#kimmut$, $tau_c$, $pi$)$,
      $#strip_shared_loans($tau_c$) = #strip_shared_loans($tau'_c$)$,
      $Gamma tack.r alpha quad Gamma tack.r alpha >= beta$,
      $#jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau_c$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$beta$][$tau'_c$][$tau'_c$]$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loaned],
      $#jplace($Omega$, $p$, $#kimmut$, $#tshrl[$alpha$][$tau_c$]$, $pi$)$,
      $#strip_shared_loans($tau_c$) = #strip_shared_loans($tau'_c$)$,
      $Gamma tack.r alpha >= beta$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$beta$][$tau'_c$][$tau'_c$]$, $Omega$)$,
    ) $),*/
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jeval($Gamma$, $Omega$, $o p$, $sans("bool")$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $!o p$, $sans("bool")$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      $#jeval($Gamma$, $Omega$, $o p_1$, $sans("u32")$, $Omega_1$) quad #jeval($Gamma$, $Omega_1$, $o p_2$, $sans("u32")$, $Omega_2$)$,
      $#jeval($Gamma$, $Omega$, $o p_1 + o p_2$, $sans("u32")$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jeval($Gamma$, $Omega$, $o p$, $tau$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#enew($o p$)$, $#tbox($tau$)$, $Omega'$)$,
    ) $,
    $... #text("(remaining unops, binops, etc.)")$
  ),
  caption: [Rvalue evaluation rules],
) <fig-rvalue-eval>