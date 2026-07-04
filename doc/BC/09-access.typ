#import "../helpers.typ": *
== Access (read/write)

// TODO (done): define the access judgements
// - the place access judgement Ω ⊢ x :: P ⇒^k τ, π states that x :: P is accessible with capability k, and the access path is π.
// - this judgement should be defined in terms of an auxiliary projection access judgement that projects a type (not a full place)
// Importantly: we can dive into shared borrows and loans only if we have the immut capability.
// We can only project fields of constructors (we can't project the field of a non-expanded ADT).

An access is controled by a capability $k in {#kmut, #kimmut}$.
The place access judgement $#jaccess($Omega$, $p$, $k$, $tau$, $pi$)$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
It is defined in terms of an auxiliary _projection access_ judgement $#jaccessty($tau$, $P$, $k$, $tau'$, $Pi$)$ that takes a type $tau$ and place projections $P$, and produces the
accessed type $tau'$ and path projections $Pi$.
We can dive into shared borrows only with the #kimmut capability.
Shared loans are transparent: when the remaining place $P$ is non-empty and the capability is #kimmut, we silently enter the loan (recording $#ploan$ in $Pi$).
Mutable loans block access entirely.
We can only project fields of constructors (not of a non-expanded ADT).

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
      $#jaccessty($#tbox($tau$)$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Deref-MutableBorrow],
      $#jaccessty($tau_c$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessty($#tmutb[$rho$][$tau_p$][$tau_c$]$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Deref-SharedBorrow],
      $#jaccessty($tau_c$, $P$, $#kimmut$, $tau'$, $Pi$)$,
      $#jaccessty($#tshrb[$rho$][$tau_p$][$tau_c$]$, $* :: P$, $#kimmut$, $tau'$, $* :: Pi$)$,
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
      $#jreadty($(#tshrl[$alpha$][$tau$])$, $#ploan :: Pi$, $tau'$)$,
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
      $#jwritety($(#tshrl[$alpha$][$tau$])$, $#ploan :: Pi$, $tau_n$, $#tshrl[$alpha$][$tau'$]$)$,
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