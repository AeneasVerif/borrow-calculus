#import "../helpers.typ": *
== Operand <sec-operand>

We define the evaluation of operands with the judgement
$#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $tau$, $Omega'$)$: operand $o p$ in
environment $Omega$, type-variable context $Delta$, and lifetime context
$Gamma$ evaluates to type $tau$, producing the new environment $Omega'$.

=== Copyable types

We define the $#pcopyable($cal(D)$, $Delta$, $tau$)$ predicate for _copyable_ types.
An ADT is copyable only if its declaration has a copy clause (@sec-type-declarations).

#figure(
  grid(
    columns: 4,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copyable-Literal],
      $$,
      $#pcopyable($cal(D)$, $Delta$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Var],
      $#jtycopy($Delta$, $a$)$,
      $#pcopyable($cal(D)$, $Delta$, $a$)$,
    ) $,
    $ #nrule(
      name: [Copyable-SharedBorrow],
      $$,
      $#pcopyable($cal(D)$, $Delta$, $#tshrb($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Tuple],
      $forall i. quad #pcopyable($cal(D)$, $Delta$, $tau_i$)$,
      $#pcopyable($cal(D)$, $Delta$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Loan],
      $#pcopyable($cal(D)$, $Delta$, $tau$)$,
      $#pcopyable($cal(D)$, $Delta$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Symbolic],
      $$,
      $#pcopyable($cal(D)$, $Delta$, $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copyable-IfThenElse],
      $#pcopyable($cal(D)$, $Delta$, $tau_0$) quad #pcopyable($cal(D)$, $Delta$, $tau_1$)$,
      $#pcopyable($cal(D)$, $Delta$, $#tite($s$, $tau_0$, $tau_1$)$)$,
    ) $),
    grid.cell(colspan: 4,
    $ #nrule(
      name: [Copyable-FnPtr],
      $$,
      $#pcopyable($cal(D)$, $Delta$, $#tfnptr($n$, $C$, $#ov($tau$)$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copyable-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad #dfield($T_d$, "copy") = #psome($C$)$,
      $#ov($tau_j$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length")$,
      $forall j. quad C[j] arrow.r.double #pcopyable($cal(D)$, $Delta$, $tau_j$)$,
      $#pcopyable($cal(D)$, $Delta$, $#tadt[$Tau$][$#ov($alpha_i$)$][$#ov($tau_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copyable-Cons],
      $forall k. quad #pcopyable($cal(D)$, $Delta$, $upsilon_k$)$,
      $#pcopyable($cal(D)$, $Delta$, tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$))$,
    ) $),
  ),
  caption: [Copyable types],
)

where $tau_"lit"$ ranges over literal types (#kw("bool"), $tau_"int"$, #kw("true"), ...).

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#jcopy($cal(D)$, $Delta$, $tau_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copy-Var],
      $#jtycopy($Delta$, $a$)$,
      $#jcopy($cal(D)$, $Delta$, $a$, $a$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $$,
      $#jcopy($cal(D)$, $Delta$, $#tshrb[$alpha$][$tau$]$, $#tshrb[$alpha$][$tau$]$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #jcopy($cal(D)$, $Delta$, $tau_i$, $tau'_i$)$,
      $#jcopy($cal(D)$, $Delta$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jcopy($cal(D)$, $Delta$, $tau$, $tau'$)$,
      $#jcopy($cal(D)$, $Delta$, $#tshrl[$alpha^?$][$tau$]$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Copy-Symbolic],
      $$,
      $#jcopy($cal(D)$, $Delta$, $#tsymb($s$, $tau_"lit"$)$,
        $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copy-IfThenElse],
      $#jcopy($cal(D)$, $Delta$, $tau_0$, $tau'_0$)
        quad #jcopy($cal(D)$, $Delta$, $tau_1$, $tau'_1$)$,
      $#jcopy($cal(D)$, $Delta$, $#tite($s$, $tau_0$, $tau_1$)$,
        $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
    $ #nrule(
      name: [Copy-FnPtr],
      $$,
      $#jcopy($cal(D)$, $Delta$, $#tfnptr($n$, $C$, $#ov($tau_i$)$, $tau$)$, $#tfnptr($n$, $C$, $#ov($tau_i$)$, $tau$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad #dfield($T_d$, "copy") = #psome($C$)$,
      $#ov($tau_j$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length")$,
      $forall j. quad C[j] arrow.r.double #pcopyable($cal(D)$, $Delta$, $tau_j$)$,
      $#jcopy($cal(D)$, $Delta$, $#tadt[$Tau$][$#ov($alpha_i$)$][$#ov($tau_j$)$]$,
        $#tadt[$Tau$][$#ov($alpha_i$)$][$#ov($tau_j$)$]$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-Cons],
      $forall k. quad #jcopy($cal(D)$, $Delta$, $upsilon_k$, $upsilon'_k$)$,
      $#jcopy($cal(D)$, $Delta$, tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$),
        tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon'_k$)$))$,
    ) $),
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
&#pisloan($#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) = #kw("true") \
&#pisloan($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_borrow")]$):*
$
&#pisborrow($#tmutb($alpha^?$, $tau_p$, $tau_c$)$) = #kw("true") \
&#pisborrow($#tshrb($alpha^?$, $tau$)$) = #kw("true") \
&#pisborrow($#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) = #kw("true") \
&#pisborrow($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_box")]$):*
$
&#pisbox($#tbox($tau$)$) = #kw("true") \
&#pisbox($\_$) = #kw("false")
$

*Definition (moveable):*
$
&#pmoveable($cal(D)$, $Delta$, $tau_"lit"$) = #kw("true") \
&#pmoveable($cal(D)$, $Delta$, $a$) = #jtymove($Delta$, $a$) \
&#pmoveable($cal(D)$, $Delta$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) = #kw("true") \
&#pmoveable($cal(D)$, $Delta$, $#tshrb($alpha^?$, $tau$)$) = #kw("true") \
&#pmoveable($cal(D)$, $Delta$,
  $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) = #kw("true") \
&#pmoveable($cal(D)$, $Delta$, $#tbox($tau$)$) = #kw("true") \
&#pmoveable($cal(D)$, $Delta$, $#tbot($tau$)$) = #kw("true") \
&#pmoveable($cal(D)$, $Delta$, $#tfnptr($n$, $C$, $#ov($tau$)$, $tau$)$) = #kw("true") \
&#pmoveable($cal(D)$, $Delta$, $(#ov($tau_i$))$) = forall i. #pmoveable($cal(D)$, $Delta$, $tau_i$) \
&#pmoveable($cal(D)$, $Delta$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$]$) = \
&quad exists T_d, C. thin #dlookup($cal(D)$, $Tau$) = T_d and
  #dfield($T_d$, "move") = #psome($C$) and \
&quad quad forall j. thin C[j] arrow.r.double #pmoveable($cal(D)$, $Delta$, $tau_j$) \
&#pmoveable($cal(D)$, $Delta$,
  tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)) =
  quad forall k. #pmoveable($cal(D)$, $Delta$, $upsilon_k$) \
&#pmoveable($cal(D)$, $Delta$, $#tmutl($alpha^?$, $tau$)$) =
  alpha^? = emptyset and #pmoveable($cal(D)$, $Delta$, $tau$) \
&#pmoveable($cal(D)$, $Delta$, $#tshrl($alpha^?$, $tau$)$) =
  alpha^? = emptyset and #pmoveable($cal(D)$, $Delta$, $tau$) \
&#pmoveable($cal(D)$, $Delta$,
  $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) = \
&quad alpha^? = emptyset and beta^? = emptyset
  and #pmoveable($cal(D)$, $Delta$, $tau_f$) \
&#pmoveable($cal(D)$, $Delta$, $#tsymb($s$, $tau_"lit"$)$) = #kw("true") \
&#pmoveable($cal(D)$, $Delta$, $#tite($s$, $tau_0$, $tau_1$)$) =
  #pmoveable($cal(D)$, $Delta$, $tau_0$)
  and #pmoveable($cal(D)$, $Delta$, $tau_1$)
$

Note that an ADT with no moveability clause is never moveable, and that the
moveability of a constructor application only depends on the current types of its
fields (they are all explicit).
A reserved loan is moveable if both is activation and mutable loan lifetimes are dead.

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
        quad #pmoveable($cal(D)$, $Delta$, $tau$)$,
      $#jwrite($Omega$, $pi$, $#tbot($tau$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#emove($p$)$, $tau$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Copy],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $tau$, $pi$)
        quad #jcopy($cal(D)$, $Delta$, $tau$, $tau'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ecopy($p$)$, $tau'$, $Omega$)$,
    ) $),
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $l i t$, $tau_(l i t)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal-Value],
      $$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $l i t$, $l i t$, $Omega$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Tuple],
      $forall i. quad #jeval($cal(D)$, $Delta$, $Gamma$, $Omega_(i-1)$, $o p_i$, $tau_i$, $Omega_i$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $(o p_1, ..., o p_n)$, $(tau_1, ..., tau_n)$, $Omega_n$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad n < #dfield($T_d$, "constructors").#kw("length")$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha_i$).#kw("length")$,
      $#dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $forall i. quad #jlftlive($Gamma$, $alpha_i$)$,
      $forall j. #pwellformed($cal(D)$, $Delta$, $tau_j$)$,
      $forall k. quad #jeval($cal(D)$, $Delta$, $Gamma$, $Omega_(k-1)$, $o p_k$, $upsilon_k$, $Omega_k$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k. quad #jcompat($cal(D)$,
        tsubst($sigma$, dconsfield($T_d$, $n$, $k$)), $upsilon_k$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_0$,
        $#dcons($Tau$, $n$) chevron.l #ov($alpha_i$), #ov($tau_j$) chevron.r (o p_1, ..., o p_m)$,
        tcons($Tau$, $n$, $#ov($tau_j$)$, $(upsilon_1, ..., upsilon_m)$), $Omega_m$)$,
    ) $),
  ),
  caption: [Operand evaluation rules],
) <fig-operand-eval>
