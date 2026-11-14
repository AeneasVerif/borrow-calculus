#import "../helpers.typ": *

== Environment path

An environment path (not to be confused with the Rust notion of _place_) designates an element in an environment.
It extends place projection with a $#ploan$ projection that means "project into a loan".

*Path projections:*
$
  Pi ::=& &"               "& "path projection sequence" \
    & #pempty && "empty" \
    & * :: Pi && "deref" \
    & .f :: Pi && "field selection" \
    & #ploan :: Pi && "dive into a loan" \
$
$
  pi ::= (i, Pi)
$

In the Borrow Calculus, $P$ (place projections) and $Pi$ (path projections) differ only by
the $#ploan$ projection, and by the constructor field projections, which only record the
field index $f$ in $Pi$.

We define two judgements for reading and writing at an environment path $pi$. These are
structural operations on already resolved paths: they may traverse a borrow with the empty
lifetime, but do not check that the corresponding place is valid. The place-evaluation rules
separately require a non-empty borrow lifetime before producing a dereference path.

*Reading:* $#jread($Omega$, $pi$, $tau$)$ reads the type at path $pi$ in environment $Omega$.
Note that when $pi$ has an empty projection sequence (i.e., it is a variable), the way we write this notation may overload the variable lookup - this is fine as they semantically coincide.

*Writing:* $#jwrite($Omega$, $pi$, $tau$, $Omega'$)$ writes type $tau$ at path $pi$ in $Omega$, producing $Omega'$.

These are defined via auxiliary projection judgements on types.

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Base],
      $#elookup($Omega$, $i$) = tau quad #jreadty($tau$, $Pi$, $tau'$)$,
      $#jread($Omega$, $#tpath($i$, $Pi$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Empty],
      $$,
      $#jreadty($tau$, $#pempty$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Read-DerefBox],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($(#tbox($tau$))$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($tau_c$, $Pi$, $tau'$)$,
      $#jreadty($(#tmutb[$alpha^?$][$tau_p$][$tau_c$])$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedBorrow],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($(#tshrb[$alpha^?$][$tau$])$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($(#tmutl[$alpha^?$][$tau$])$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tshrl[$alpha^?$][$tau$]$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-ReservedLoan],
      $#jreadty($tau_c$, $Pi$, $tau$)$,
      $#jreadty($#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#ploan :: Pi$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $f < #ov($tau_f$).#kw("length") quad #jreadty($tau_f$, $Pi$, $tau'$)$,
      $#jreadty($(#ov($tau_f$))$, $.f :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldCons],
      $f < #ov($upsilon_f$).#kw("length") quad #jreadty($upsilon_f$, $Pi$, $tau'$)$,
      $#jreadty(tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_f$)$), $.f :: Pi$, $tau'$)$,
    ) $,
  ),
  caption: [Path read rules],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Base],
      $#elookup($Omega$, $i$) = tau$,
      $#jwritety($tau$, $Pi$, $tau_"new"$, $tau'$)$,
      $#jwrite($Omega$, $#tpath($i$, $Pi$)$, $tau_"new"$,
        $#eupdate($Omega$, $i$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($tau$, $#pempty$, $tau_"new"$, $tau_"new"$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($tau$, $Pi$, $tau_"new"$, $tau'$)$,
      $#jwritety($(#tbox($tau$))$, $* :: Pi$, $tau_"new"$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($tau_c$, $Pi$, $tau_"new"$, $tau'_c$)$,
      $#jwritety($(#tmutb[$alpha^?$][$tau_p$][$tau_c$])$, $* :: Pi$, $tau_"new"$, $#tmutb[$alpha^?$][$tau_p$][$tau'_c$]$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedBorrow],
      $#jwritety($tau$, $Pi$, $tau_"new"$, $tau'$)$,
      $#jwritety($(#tshrb[$alpha^?$][$tau$])$, $* :: Pi$, $tau_"new"$, $#tshrb[$alpha^?$][$tau'$]$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableLoan],
      $#jwritety($tau$, $Pi$, $tau_"new"$, $tau'$)$,
      $#jwritety($(#tmutl[$alpha^?$][$tau$])$, $#ploan :: Pi$, $tau_"new"$, $#tmutl[$alpha^?$][$tau'$]$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($tau$, $Pi$, $tau_"new"$, $tau'$)$,
      $#jwritety($#tshrl[$alpha^?$][$tau$]$, $#ploan :: Pi$, $tau_"new"$, $#tshrl[$alpha^?$][$tau'$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-ReservedLoan],
      $#jwritety($tau_c$, $Pi$, $tau_"new"$, $tau'_c$)$,
      $#jwritety($#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#ploan :: Pi$, $tau_"new"$,
        $#tresl($alpha^?$, $tau_p$, $tau'_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    $ #nrule(
      name: [Write-FieldTuple],
      $f < #ov($tau_f$).#kw("length") quad #jwritety($tau_f$, $Pi$, $tau_"new"$, $tau'$)$,
      $#jwritety($(#ov($tau_f$))$, $.f :: Pi$, $tau_"new"$, $(#ov($tau_f$) [f := tau'])$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldCons],
      $f < #ov($upsilon_f$).#kw("length") quad #jwritety($upsilon_f$, $Pi$, $tau_"new"$, $upsilon'$)$,
      $#jwritety(tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_f$)$), $.f :: Pi$, $tau_"new"$,
        tcons($Tau$, $n$, $#ov($tau$)$, $(#ov($upsilon_f$) [f := upsilon'])$))$,
    ) $,
  ),
  caption: [Path write rules],
)
