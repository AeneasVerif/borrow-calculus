#import "../helpers.typ": *

== Operand

We define the evaluation of operands with the judgement $#jeval($Gamma$, $Omega$, $o p$, $tau$, $Gamma'$, $Omega'$)$: operand $o p$ in environment $Omega$ and lifetime context $Gamma$ evaluates to type $tau$, producing the new environment $Omega'$ and lifetime context $Gamma'$.

This requires a predicate on types to determine whether they are copyable.

=== Copyable types

We define the $#pcopyable($tau$)$ predicate for _copyable_ types.

#figure(
  grid(
    columns: 4,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copyable-Literal],
      $$,
      $#pcopyable($tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copyable-SharedBorrow],
      $$,
      $#pcopyable($#tshrb($alpha$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Tuple],
      $forall i. quad #pcopyable($tau_i$)$,
      $#pcopyable($(#ov($tau$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Loan],
      $forall i. quad #pcopyable($tau$)$,
      $#pcopyable($#tshrl($alpha$, $tau$)$)$,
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
      $#jcopy($tau_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $$,
      $#jcopy($#tshrb[$alpha$][$tau_p$][$tau_c$]$, $#tshrb[$alpha$][$tau_p$][$tau_c$]$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #jcopy($tau_i$, $tau'_i$)$,
      $#jcopy($(#ov($tau_i$))$, $(#ov($tau'_i'$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jcopy($tau$, $tau'$)$,
      $#jcopy($#tshrl[$alpha$][$tau$]$, $tau'$)$,
    ) $,
  ),
  caption: [Copy rules],
)

=== Moveable and Assignable

A type is *moveable* (i.e., we can evaluate $#move tau$) if all loans appear behind a pointer indirection (a borrow _or_ a box).

A type is *assignable* (i.e., can be overwritten) if all loans appear behind a borrow (a box is not enough). This is stronger than moveable because overwriting a box entails dropping it, which would require ending any loan inside.

*Definition ($#box[#raw("is_loan")]$):*
$
&#pisloan($#tmutl($alpha$, $tau$)$) = #kw("true") \
&#pisloan($#tshrl($alpha$, $tau$)$) = #kw("true") \
&#pisloan($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_borrow")]$):*
$
&#pisborrow($#stmutb($alpha$, $tau$)$) = #kw("true") \
&#pisborrow($#stshrb($alpha$, $tau$)$) = #kw("true") \
&#pisborrow($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_box")]$):*
$
&#pisbox($#tbox($tau$)$) = #kw("true") \
&#pisbox($\_$) = #kw("false")
$

*Definition (moveable):*
$
&#pmoveable($tau_"lit"$) = #kw("true") \
&#pmoveable($#stmutb($alpha$, $tau$)$) = #kw("true") \
&#pmoveable($#stshrb($alpha$, $tau$)$) = #kw("true") \
&#pmoveable($#tbox($tau$)$) = #kw("true") \
&#pmoveable($#tbot($tau$)$) = #kw("true") \
&#pmoveable($(tau_1, tau_2)$) = #pmoveable($tau_1$) and #pmoveable($tau_2$) \
&#pmoveable($#tmutl($alpha$, $tau$)$) = #kw("false") \
&#pmoveable($#tshrl($alpha$, $tau$)$) = #kw("false")
$

*Definition (assignable):*
$
&#passignable($tau_"lit"$) = #kw("true") \
&#passignable($#stmutb($alpha$, $tau$)$) = #kw("true") \
&#passignable($#stshrb($alpha$, $tau$)$) = #kw("true") \
&#passignable($#tbot($tau$)$) = #kw("true") \
&#passignable($(tau_1, tau_2)$) = #passignable($tau_1$) and #passignable($tau_2$) \
&#passignable($#tbox($tau$)$) = #passignable($tau$) \
&#passignable($#tmutl($alpha$, $tau$)$) = #kw("false") \
&#passignable($#tshrl($alpha$, $tau$)$) = #kw("false")
$

=== Operand evaluation rules

#todo[The judgement should not output a new lifetime context: this context is only updated during reorganization.]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Move-General],
      $#jaccess($Omega$, $p$, $#kmut$, $tau$, $pi$) quad #pmoveable($tau$)$,
      $#jwrite($Omega$, $pi$, $bot$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#emove($p$)$, $tau$, $Gamma$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Copy],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$) quad #pcopyable($tau$)$,
      $#jeval($Gamma$, $Omega$, $#ecopy($p$)$, $tau$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jeval($Gamma$, $Omega$, $l i t$, $tau_(l i t)$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $forall i. quad #jeval($Gamma_(i-1)$, $Omega_(i-1)$, $o p_i$, $tau_i$, $Gamma_i$, $Omega_i$)$,
      $#jeval($Gamma_0$, $Omega_0$, $C(o p_1, ..., o p_n)$, $#tcons($tau_1, ..., tau_n$)$, $Gamma_n$, $Omega_n$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Tuple],
      $forall i. quad #jeval($Gamma_(i-1)$, $Omega_(i-1)$, $o p_i$, $tau_i$, $Gamma_i$, $Omega_i$)$,
      $#jeval($Gamma_0$, $Omega_0$, $(o p_1, ..., o p_n)$, $(tau_1, ..., tau_n)$, $Gamma_n$, $Omega_n$)$,
    ) $),
  ),
  caption: [Operand evaluation rules],
) <fig-operand-eval>

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Move],
      $#jaccess($Omega$, $p$, $#kmut$, $tau$, $pi$)$,
      $#kw("no") bot, #kw("loan"), #kw("reserved borrow") in tau$,
      $#jwrite($Omega$, $pi$, $bot$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#emove($p$)$, $tau$, $Gamma$, $Omega'$)$,
    ) $),
  ),
  caption: [Derived operand evaluation rules],
) <fig-operand-derived>

*Remark:* similarly to the borrowing rules, we provide two sets of rules for moving values. The general rule (Op-Move-General in @fig-operand-eval) only requires that the type is moveable. The derived rule (Op-Move in @fig-operand-derived) additionally requires the absence of $bot$, loans, and reserved borrows — this matches rustc's current behavior. We allow moving values from under mutable borrows: in order to make this sound we borrow-check the unwind paths.

