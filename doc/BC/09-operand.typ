#import "../helpers.typ": *
== Operand

We define the evaluation of operands with the judgement
$#jeval($Delta$, $Gamma$, $Omega$, $o p$, $tau$, $Omega'$)$: operand $o p$ in
environment $Omega$, type-variable context $Delta$, and lifetime context
$Gamma$ evaluates to type $tau$, producing the new environment $Omega'$.

=== Copyable types

We define the $#pcopyable($Delta$, $tau$)$ predicate for _copyable_ types.

#figure(
  grid(
    columns: 4,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copyable-Literal],
      $$,
      $#pcopyable($Delta$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Var],
      $#jtycopy($Delta$, $a$)$,
      $#pcopyable($Delta$, $a$)$,
    ) $,
    $ #nrule(
      name: [Copyable-SharedBorrow],
      $$,
      $#pcopyable($Delta$, $#tshrb($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Tuple],
      $forall i. quad #pcopyable($Delta$, $tau_i$)$,
      $#pcopyable($Delta$, $(#ov($tau$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Loan],
      $#pcopyable($Delta$, $tau$)$,
      $#pcopyable($Delta$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
  ),
  caption: [Copyable types],
)

where $tau_"lit"$ ranges over literal types (#kw("bool"), #kw("i32"), #kw("u32"), ...).

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#jcopy($Delta$, $tau_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copy-Var],
      $#jtycopy($Delta$, $a$)$,
      $#jcopy($Delta$, $a$, $a$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $$,
      $#jcopy($Delta$, $#tshrb[$alpha$][$tau$]$, $#tshrb[$alpha$][$tau$]$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #jcopy($Delta$, $tau_i$, $tau'_i$)$,
      $#jcopy($Delta$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jcopy($Delta$, $tau$, $tau'$)$,
      $#jcopy($Delta$, $#tshrl[$alpha^?$][$tau$]$, $tau'$)$,
    ) $,
  ),
  caption: [Copy rules],
)

=== Moveable

A type is *moveable* (i.e., we can evaluate $#move tau$) if all loans appear behind a pointer indirection (a borrow _or_ a box).

Shared borrows with the empty lifetime are not copyable.

*Definition ($#box[#raw("is_loan")]$):*
$
&#pisloan($#tmutl($alpha^?$, $tau$)$) = #kw("true") \
&#pisloan($#tshrl($alpha^?$, $tau$)$) = #kw("true") \
&#pisloan($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_borrow")]$):*
$
&#pisborrow($#tmutb($alpha^?$, $tau_p$, $tau_c$)$) = #kw("true") \
&#pisborrow($#tshrb($alpha^?$, $tau$)$) = #kw("true") \
&#pisborrow($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_box")]$):*
$
&#pisbox($#tbox($tau$)$) = #kw("true") \
&#pisbox($\_$) = #kw("false")
$

*Definition (moveable):*
$
&#pmoveable($Delta$, $tau_"lit"$) = #kw("true") \
&#pmoveable($Delta$, $a$) = #jtymove($Delta$, $a$) \
&#pmoveable($Delta$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) = #kw("true") \
&#pmoveable($Delta$, $#tshrb($alpha^?$, $tau$)$) = #kw("true") \
&#pmoveable($Delta$, $#tbox($tau$)$) = #kw("true") \
&#pmoveable($Delta$, $#tbot($tau$)$) = #kw("true") \
&#pmoveable($Delta$, $(#ov($tau_i$))$) = forall i. #pmoveable($Delta$, $tau_i$) \
&#pmoveable($Delta$, $#tmutl($alpha^?$, $tau$)$) = #kw("false") \
&#pmoveable($Delta$, $#tshrl($alpha^?$, $tau$)$) = #kw("false")
$

=== Operand evaluation rules

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Move],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau$, $pi$)
        quad #pmoveable($Delta$, $tau$)$,
      $#jwrite($Omega$, $pi$, $#tbot($tau$)$, $Omega'$)$,
      $#jeval($Delta$, $Gamma$, $Omega$, $#emove($p$)$, $tau$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Copy],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $tau$, $pi$)
        quad #jcopy($Delta$, $tau$, $tau'$)$,
      $#jeval($Delta$, $Gamma$, $Omega$, $#ecopy($p$)$, $tau'$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jeval($Delta$, $Gamma$, $Omega$, $l i t$, $tau_(l i t)$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $forall i. quad #jeval($Delta$, $Gamma$, $Omega_(i-1)$, $o p_i$, $tau_i$, $Omega_i$)$,
      $#jeval($Delta$, $Gamma$, $Omega_0$, $C(o p_1, ..., o p_n)$, $#tcons($tau_1, ..., tau_n$)$, $Omega_n$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Tuple],
      $forall i. quad #jeval($Delta$, $Gamma$, $Omega_(i-1)$, $o p_i$, $tau_i$, $Omega_i$)$,
      $#jeval($Delta$, $Gamma$, $Omega_0$, $(o p_1, ..., o p_n)$, $(tau_1, ..., tau_n)$, $Omega_n$)$,
    ) $),
  ),
  caption: [Operand evaluation rules],
) <fig-operand-eval>