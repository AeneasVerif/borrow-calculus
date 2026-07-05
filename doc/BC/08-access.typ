#import "../helpers.typ": *

== Environment path

// TODO (done): actually it can't be defined simply as a place: we need to add a projection ^
// that means "project into a loan" (go into a loan). Then update the access rules accordingly.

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
  pi ::= (x, Pi)
$

In the Borrow Calculus, $P$ (place projections) and $Pi$ (path projections) differ only by the $#ploan$ projection.
They will further diverge once we introduce HLPL (High-Level Pointer Language).

We define two judgements for reading and writing at an environment path $pi$.

*Reading:* $#jread($Omega$, $pi$, $tau$)$ reads the type at path $pi$ in environment $Omega$.
Note that when $pi$ has an empty projection sequence (i.e., it is a variable), the way we write this notation may overload the variable lookup - this is fine as they semantically coincide.

*Writing:* $#jwrite($Omega$, $pi$, $tau$, $Omega'$)$ writes type $tau$ at path $pi$ in $Omega$, producing $Omega'$.
Similarly to the read path, when $pi$ is a variable $x$, this may overlap with the binding update notation $Omega[x := tau]$.

These are defined via auxiliary projection judgements on types.

#v(1em)

#todo[update shared borrow, add reserved borrow and mutable loan]
#todo[duplicate with rules that come after. Remove the ones here.]

#figure(
  grid(
    columns: 3,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Path-Var],
      $Omega[x] = tau quad #jreadty($tau$, $Pi$, $tau'$)$,
      $#jread($Omega$, $(x, Pi)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Base],
      $$,
      $#jreadty($tau$, $#pempty$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Read-Deref-MutableBorrow],
      $#jreadty($tau_c$, $Pi$, $tau'$)$,
      $#jreadty($#tmutb[$alpha$][$tau_p$][$tau_c$]$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Deref-SharedBorrow],
      $#jreadty($tau_c$, $Pi$, $tau'$)$,
      $#jreadty($#tshrb[$alpha$][$tau_p$][$tau_c$]$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Deref-ReservedBorrow],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tresb[$alpha$][$tau$]$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Deref-Box],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tbox($tau$)$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tmutl[$alpha$][$tau$]$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tshrl[$alpha$][$tau$]$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-Field-Cons],
      $#jreadty($tau_f$, $Pi$, $tau'$)$,
      $#jreadty($#tcons($#ov($tau$)$)$, $.f :: Pi$, $tau'$)$,
    ) $,
  ),
  caption: [Read rules],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Path-Var],
      $Omega[x] = tau quad #jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwrite($Omega$, $(x, Pi)$, $tau'$, $Omega[x := tau'']$)$,
    ) $,
    $ #nrule(
      name: [Write-Base],
      $$,
      $#jwritety($tau$, $#pempty$, $tau'$, $tau'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Deref-MutableBorrow],
      $#jwritety($tau_a$, $Pi$, $tau'$, $tau'_c$)$,
      $#jwritety($(#tmutb[$alpha$][$tau_p$][$tau_c$])$, $* :: Pi$, $tau'$, $#tmutb[$alpha$][$tau_p$][$tau'_c$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Deref-SharedBorrow],
      $#jwritety($tau_c$, $Pi$, $tau'$, $tau'_c$)$,
      $#jwritety($(#tshrb[$alpha$][$tau_p$][$tau_c$])$, $* :: Pi$, $tau'$, $#tshrb[$alpha$][$tau_p$][$tau'_c$]$)$,
    ) $),
    $ #nrule(
      name: [Write-Deref-ReservedBorrow],
      $#jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#tresb[$alpha$][$tau$])$, $* :: Pi$, $tau'$, $#tresb[$alpha$][$tau''$]$)$,
    ) $,
    $ #nrule(
      name: [Write-Deref-Box],
      $#jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#tbox($tau$))$, $* :: Pi$, $tau'$, $#tbox($tau''$)$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableLoan],
      $#jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($#tmutl[$alpha$][$tau$]$, $#ploan :: Pi$, $tau'$, $#tmutl[$alpha$][$tau''$]$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($tau$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($#tshrl[$alpha$][$tau$]$, $#ploan :: Pi$, $tau'$, $#tshrl[$alpha$][$tau''$]$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Field-Cons],
      $#jwritety($tau_f$, $Pi$, $tau'$, $tau''$)$,
      $#jwritety($(#tcons($#ov($tau$)$))$, $.f :: Pi$, $tau'$, $#kw("Cons") #ov($tau$) [f := tau'']$)$,
    ) $),
  ),
  caption: [Write rules],
)

== Place access (read/write)

An access is controled by a capability $k in {#kmut, #kimmut}$.
The place access judgement $#jaccess($Omega$, $p$, $k$, $tau$, $pi$)$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
It is defined in terms of an auxiliary _projection access_ judgement $#jaccessty($tau$, $P$, $k$, $tau'$, $Pi$)$ that takes a type $tau$ and place projections $P$, and produces the
accessed type $tau'$ and path projections $Pi$.
We can dive into shared borrows only with the #kimmut capability.
Shared loans are transparent: when the remaining place $P$ is non-empty and the capability is #kimmut, we silently enter the loan (recording $#ploan$ in $Pi$).
Mutable loans block access entirely.
We can only project fields of constructors (not of a non-expanded ADT).

#todo[an access (with a capability) should evaluate a *place*, not a path, and should evaluate to a path.
Then, we should define read/write by using a path.]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Access-Base],
      $Omega[x] = tau quad #jaccessty($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccess($Omega$, $(x, P)$, $k$, $tau'$, $(x, Pi)$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Base],
      $$,
      $#jaccessty($tau$, $#pempty$, $k$, $tau$, $#pempty$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Deref-Box],
      $#jaccessty($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessty($(#tbox($tau$))$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Deref-MutableBorrow],
      $#jaccessty($tau_c$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessty($(#tmutb[$rho$][$tau_p$][$tau_c$])$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Deref-SharedBorrow],
      $#jaccessty($tau_c$, $P$, $#kimmut$, $tau'$, $Pi$)$,
      $#jaccessty($(#tshrb[$rho$][$tau_p$][$tau_c$])$, $* :: P$, $#kimmut$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-SharedLoan],
      $P != #pempty quad #jaccessty($tau$, $P$, $#kimmut$, $tau'$, $Pi$)$,
      $#jaccessty($#tshrl[$rho$][$tau$]$, $P$, $#kimmut$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Field-Tuple],
      $#jaccessty($tau_i$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessty($(#ov($tau$))$, $.i :: P$, $k$, $tau'$, $.i :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Field-Cons],
      $#jaccessty($tau_f$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessty($#tcons($#ov($tau$)$)$, $.f :: P$, $k$, $tau'$, $.f :: Pi$)$,
    ) $,
  ),
  caption: [Access rules],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Base],
      $Omega[x] = tau quad #jreadty($tau$, $Pi$, $tau'$)$,
      $#jread($Omega$, $(x, Pi)$, $tau'$)$,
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
      $#jreadty($(#tmutb[$alpha$][$tau_p$][$tau_c$])$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedBorrow],
      $#jreadty($tau_c$, $Pi$, $tau'$)$,
      $#jreadty($(#tshrb[$alpha$][$tau_p$][$tau_c$])$, $* :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($tau$, $Pi$, $tau'$)$,
      $#jreadty($#tshrl[$alpha$][$tau$]$, $#ploan :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $#jreadty($tau_i$, $Pi$, $tau'$)$,
      $#jreadty($(#ov($tau_i$))$, $.i :: Pi$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldCons],
      $#jreadty($tau_f$, $Pi$, $tau'$)$,
      $#jreadty($(#tcons($#ov($tau_f$)$))$, $.f :: Pi$, $tau'$)$,
    ) $,
  ),
  caption: [Read rules],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Base],
      $Omega[x] = tau$,
      $#jwritety($tau$, $Pi$, $tau_n$, $tau'$)$,
      $#jwrite($Omega$, $(x, Pi)$, $tau_n$, $Omega[x := tau']$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($tau$, $#pempty$, $tau_n$, $tau_n$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($tau$, $Pi$, $tau_n$, $tau'$)$,
      $#jwritety($(#tbox($tau$))$, $* :: Pi$, $tau_n$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($tau_c$, $Pi$, $tau_n$, $tau'_c$)$,
      $#jwritety($(#tmutb[$alpha$][$tau_p$][$tau_c$])$, $* :: Pi$, $tau_n$, $#tmutb[$alpha$][$tau_p$][$tau'_c$]$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedBorrow],
      $#jwritety($tau_c$, $Pi$, $tau_n$, $tau'_c$)$,
      $#jwritety($(#tshrb[$alpha$][$tau_p$][$tau_c$])$, $* :: Pi$, $tau_n$, $#tshrb[$alpha$][$tau_p$][$tau'_c$]$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($tau$, $Pi$, $tau_n$, $tau'$)$,
      $#jwritety($#tshrl[$alpha$][$tau$]$, $#ploan :: Pi$, $tau_n$, $#tshrl[$alpha$][$tau'$]$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldTuple],
      $#jwritety($tau_i$, $Pi$, $tau_n$, $tau'$)$,
      $#jwritety($(#ov($tau_i$))$, $.i :: Pi$, $tau_n$, $(tau_0, ..., tau', ..., tau_m)$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldCons],
      $#jwritety($tau_f$, $Pi$, $tau_n$, $tau'$)$,
      $#jwritety($(#tcons($#ov($tau_f$)$))$, $.f :: Pi$, $tau_n$, $#kw("Cons") (tau_0, ..., tau', ..., tau_m)$)$,
    ) $,
  ),
  caption: [Write rules],
)