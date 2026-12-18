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
      name: [Copyable-SharedLoan],
      $#pcopyable($cal(D)$, $Delta$, $tau$)$,
      $#pcopyable($cal(D)$, $Delta$, $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copyable-Tuple],
      $forall i. quad #pcopyable($cal(D)$, $Delta$, $tau_i$)$,
      $#pcopyable($cal(D)$, $Delta$, $(#ov($tau_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copyable-Symbolic],
      $$,
      $#pcopyable($cal(D)$, $Delta$, $#tsymb($s$, $tau_"lit"$)$)$,
    ) $),
    grid.cell(colspan: 4,
    $ #nrule(
      name: [Copyable-IfThenElse],
      $#pcopyable($cal(D)$, $Delta$, $tau_0$) quad #pcopyable($cal(D)$, $Delta$, $tau_1$)$,
      $#pcopyable($cal(D)$, $Delta$, $#tite($s$, $tau_0$, $tau_1$)$)$,
    ) $),
    grid.cell(colspan: 4,
    $ #nrule(
      name: [Copyable-FnPtr],
      $$,
      $#pcopyable($cal(D)$, $Delta$, $#tfnptr($n$, $cal(C)$, $#ov($tau$)$, $tau$)$)$,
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
    grid.cell(colspan: 4,
    $ #nrule(
      name: [Copyable-Variants],
      $forall n, #ov($upsilon_k$). quad #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double
        forall k. thin #pcopyable($cal(D)$, $Delta$, $upsilon_k$)$,
      $#pcopyable($cal(D)$, $Delta$, $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $n$)$)$)$,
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
      $#ov($tau_i$).#kw("length") = #ov($tau'_i$).#kw("length")$,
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
      $#jcopy($cal(D)$, $Delta$, $#tfnptr($n$, $cal(C)$, $#ov($tau_i$)$, $tau$)$, $#tfnptr($n$, $cal(C)$, $#ov($tau_i$)$, $tau$)$)$,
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
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad #jcopy($cal(D)$, $Delta$, $upsilon_k$, $upsilon'_k$)$,
      $#jcopy($cal(D)$, $Delta$, tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$),
        tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon'_k$)$))$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-Variants],
      $V.#kw("length") = V'.#kw("length")
        quad forall n. thin #vlookup($V$, $n$) = #pnone arrow.l.r.double #vlookup($V'$, $n$) = #pnone$,
      $forall n, #ov($upsilon_k$), #ov($upsilon'_k$). quad
        #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) and #vlookup($V'$, $n$) = #psome($#ov($upsilon'_k$)$)
        arrow.r.double #ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall n, #ov($upsilon_k$), #ov($upsilon'_k$). quad
        #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) and #vlookup($V'$, $n$) = #psome($#ov($upsilon'_k$)$)
        arrow.r.double forall k. thin #jcopy($cal(D)$, $Delta$, $upsilon_k$, $upsilon'_k$)$,
      $#jcopy($cal(D)$, $Delta$, $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $n$)$)$,
        $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V'$, $n$)$)$)$,
    ) $),
  ),
  caption: [Copy rules],
)

=== Moveable

A type is *moveable* (i.e., we can evaluate $#move tau$) if all loans appear behind a pointer indirection (a borrow _or_ a box).

Shared borrows with the empty lifetime are not copyable.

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
&#pmoveable($cal(D)$, $Delta$, $#tfnptr($n$, $cal(C)$, $#ov($tau$)$, $tau$)$) = #kw("true") \
&#pmoveable($cal(D)$, $Delta$, $(#ov($tau_i$))$) = forall i. #pmoveable($cal(D)$, $Delta$, $tau_i$) \
&#pmoveable($cal(D)$, $Delta$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$]$) = \
&quad exists T_d, C. thin #dlookup($cal(D)$, $Tau$) = T_d and
  #dfield($T_d$, "move") = #psome($C$) and \
&quad quad #ov($tau_j$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length") and \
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
  and #pmoveable($cal(D)$, $Delta$, $tau_1$) \
&#pmoveable($cal(D)$, $Delta$, $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $n$)$)$) =
  forall n, #ov($upsilon_k$). thin #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double
  forall k. #pmoveable($cal(D)$, $Delta$, $upsilon_k$)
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
      $forall i < n, quad #jeval($cal(D)$, $Delta$, $Gamma$, $Omega_i$, $o p_i$, $tau_i$, $Omega_(i+1)$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $(o p_0, ..., o p_(n-1))$, $(tau_0, ..., tau_(n-1))$, $Omega_n$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad n < #dfield($T_d$, "constructors").#kw("length")$,
      $#dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $forall j. quad #pwellformed($cal(D)$, $Delta$, $tau_j$)$,
      $m = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k < m, quad #jeval($cal(D)$, $Delta$, $Gamma$, $Omega_k$, $o p_k$, $upsilon_k$, $Omega_(k+1)$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k < m, quad #jcompat($cal(D)$,
        tsubst($sigma$, dconsfield($T_d$, $n$, $k$)), $upsilon_k$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_0$,
        $#dcons($Tau$, $n$) chevron.l #ov($tau_j$) chevron.r (o p_0, ..., o p_(m-1))$,
        tcons($Tau$, $n$, $#ov($tau_j$)$, $(upsilon_0, ..., upsilon_(m-1))$), $Omega_m$)$,
    ) $),
  ),
  caption: [Operand evaluation rules],
) <fig-operand-eval>
