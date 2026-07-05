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
I want to update Rv-MutableBorrow-General, Rv-SharedBorrow-Fresh-General and Rv-SharedBorrow-Loaned-General to look like this:

```
remove_shared_loans tau = ... -- recursively remove the shared loans in the type, define it as a recursive function

Rv-MutableBorrow-General
Omega |- p =>mut tau_c, pi
tau_p ~ tau_c
Gamma |- alpha
Gamma |- alpha >= beta
|- Omega[pi] <- mut_loan alpha tau_p = Omega'
=================================================================
Gamma, Omega |- &mut p downarrow &beta mut (tau_p, tau_c), Omega'

Rv-SharedBorrow-Fresh-General
Omega |- p =>immut tau_c, pi
remove_shared_loans tau_c = remove_shared_loans tau'_c
Gamma |- alpha
Gamma |- alpha >= beta
|- Omega[pi] <- shared_loan alpha tau_c = Omega'
=================================================================
Gamma, Omega |- & p downarrow &beta (tau'_c, tau'_c), Omega'

Rv-SharedBorrow-Loaned-General
Omega |- p =>immut shared_loan alpha tau_c, pi
remove_shared_loans tau_c = remove_shared_loans tau'_c
Gamma |- alpha >= beta
=================================================================
Gamma, Omega |- & p downarrow &beta (tau'_c, tau'_c), Omega'
```

I also want to remove the ReservedBorrow rules.
]

// DONE: updated Rv-MutableBorrow-General, Rv-SharedBorrow-Fresh-General, Rv-SharedBorrow-Loaned-General
// DONE: removed ReservedBorrow rules

#figure(
  grid(
    columns: 2,
    column-gutter: 0em,
    row-gutter: 2em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jaccess($Omega$, $p$, $#kmut$, $tau_c$, $pi$)$,
      $#jcompat($tau_p$, $tau_c$)$,
      $Gamma tack.r alpha quad Gamma tack.r alpha >= beta$,
      $#jwrite($Omega$, $pi$, $#tmutl[$alpha$][$tau_p$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#embrw($p$)$, $#tmutb[$beta$][$tau_p$][$tau_c$]$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau_c$, $pi$)$,
      $#strip_shared_loans($tau_c$) = #strip_shared_loans($tau'_c$)$,
      $Gamma tack.r alpha quad Gamma tack.r alpha >= beta$,
      $#jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau_c$]$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$beta$][$tau'_c$][$tau'_c$]$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loaned],
      $#jaccess($Omega$, $p$, $#kimmut$, $#tshrl[$alpha$][$tau_c$]$, $pi$)$,
      $#strip_shared_loans($tau_c$) = #strip_shared_loans($tau'_c$)$,
      $Gamma tack.r alpha >= beta$,
      $#jeval($Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$beta$][$tau'_c$][$tau'_c$]$, $Omega$)$,
    ) $),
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