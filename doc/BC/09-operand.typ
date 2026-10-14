#import "../helpers.typ": *
== Operand <sec-operand>

We define the evaluation of operands with the judgement
$#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $tau$, $Omega'$)$: operand $o p$ in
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
      $#pcopyable($Delta$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Loan],
      $#pcopyable($Delta$, $tau$)$,
      $#pcopyable($Delta$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Copyable-Symbolic],
      $$,
      $#pcopyable($Delta$, $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copyable-IfThenElse],
      $#pcopyable($Delta$, $tau_0$) quad #pcopyable($Delta$, $tau_1$)$,
      $#pcopyable($Delta$, $#tite($s$, $tau_0$, $tau_1$)$)$,
    ) $),
    $ #nrule(
      name: [Copyable-FnPtr],
      $$,
      $#pcopyable($Delta$, $#tfnptr($n$, $C$, $#ov($tau$)$, $tau$)$)$,
    ) $,
  ),
  caption: [Copyable types],
)

where $tau_"lit"$ ranges over literal types (#kw("bool"), #kw("i32"), #kw("u32"), #kw("true"), ...).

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
    $ #nrule(
      name: [Copy-Symbolic],
      $$,
      $#jcopy($Delta$, $#tsymb($s$, $tau_"lit"$)$,
        $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copy-IfThenElse],
      $#jcopy($Delta$, $tau_0$, $tau'_0$)
        quad #jcopy($Delta$, $tau_1$, $tau'_1$)$,
      $#jcopy($Delta$, $#tite($s$, $tau_0$, $tau_1$)$,
        $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
    $ #nrule(
      name: [Copy-FnPtr],
      $$,
      $#jcopy($Delta$, $#tfnptr($n$, $C$, $#ov($tau_i$)$, $tau$)$, $#tfnptr($n$, $C$, $#ov($tau_i$)$, $tau$)$)$,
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
        quad #jcopy($Delta$, $tau$, $tau'$)$,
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

#todo[do we really need all lifetime parameters to be live? I think validity is enough.]
