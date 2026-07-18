#import "../helpers.typ": *

== Place evaluation

The evaluation of a place is controled by a capability $k in {#kmut, #kimmut}$.
The place evaluation judgement $#jaccess($Omega$, $p$, $k$, $tau$, $pi$)$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
It is defined in terms of an auxiliary _projection evaluation_ judgement $#jaccessty($tau$, $P$, $k$, $tau'$, $Pi$)$ that takes a type $tau$ and place projections $P$, and produces the
accessed type $tau'$ and path projections $Pi$.
We can dive into shared borrows only with the #kimmut capability.
Shared loans are transparent: when the remaining place $P$ is non-empty and the capability is #kimmut, we silently enter the loan (recording $#ploan$ in $Pi$).
Mutable loans block evaluation entirely.
We can only project fields of constructors (not of a non-expanded ADT).

#todo[Relax the constraints to dive into a shared loan: we can dive even if the projection is empty.]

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
  caption: [Place evaluation rules],
)

#v(1em)