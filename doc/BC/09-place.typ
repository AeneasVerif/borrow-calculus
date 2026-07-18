#import "../helpers.typ": *

== Place evaluation

#todo[Shared re-borrows are now handled differently from the rest: to properly handle reborrows and avoid introducing useless shared loans, we keep track of the shared loan for which we want to introduce a reborrow, if there is.]

The evaluation of a place is controled by a capability $k in {#kmut, #kread, #kshared($alpha^?$)}$.
The place evaluation judgement $#jaccess($Omega$, $p$, $k$, $tau$, $pi$)$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
It is defined in terms of an auxiliary _projection evaluation_ judgement $#jaccessty($tau$, $P$, $k$, $tau'$, $Pi$)$ that takes a type $tau$ and place projections $P$, and produces the
accessed type $tau'$ and path projections $Pi$.
We can dive into shared borrows only with the #kread and #kshared($alpha^?$) capabilities.
Shared loans are transparent: when the remaining place $P$ is non-empty and the capability is #kread and #kshared($alpha^?$), we silently enter the loan (recording $#ploan$ in $Pi$).
Mutable loans block evaluation entirely.
We can only project fields of constructors (not of a non-expanded ADT).

#todo[Relax the constraints to dive into a shared loan: we can dive even if the projection is empty.]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      $Omega[x] = tau quad #jaccessty($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccess($Omega$, $(x, P)$, $k$, $tau'$, $(x, Pi)$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $k in {kmut, kread, kshared(emptyset)}$,
      $#jaccessty($tau$, $#pempty$, $k$, $tau$, $#pempty$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jaccessty($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessty($(#tbox($tau$))$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jaccessty($tau_c$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessty($(#tmutb[$rho$][$tau_p$][$tau_c$])$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Read-SharedBorrow],
      $#jaccessty($tau$, $P$, $#kread$, $tau'$, $Pi$)$,
      $#jaccessty($(#tshrb[$alpha$][$tau$])$, $* :: P$, $#kread$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Read-SharedLoan],
      $k != kmut quad #jaccessty($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessty($#tshrl[$rho$][$tau$]$, $P$, $k$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      $#jaccessty($tau$, $P$, $#kshared($alpha$)$, $tau'$, $Pi$)$,
      $#jaccessty($(#tshrb[$beta$][$tau$])$, $* :: P$, $#kshared($alpha$)$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Select-SharedBorrow],
      $#jaccessty($tau$, $P$, $#kshared($emptyset$)$, $tau'$, $Pi$)$,
      $#jaccessty($(#tshrb[$alpha$][$tau$])$, $* :: P$, $#kshared($alpha$)$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Select-SharedLoan],
      $#jaccessty($tau$, $P$, $#kshared($emptyset$)$, $tau'$, $Pi$)$,
      $#jaccessty($#tshrl[$alpha$][$tau$]$, $P$, $#kshared($alpha$)$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $#jaccessty($tau_i$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessty($(#ov($tau$))$, $.i :: P$, $k$, $tau'$, $.i :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Cons],
      $#jaccessty($tau_f$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessty($#tcons($#ov($tau$)$)$, $.f :: P$, $k$, $tau'$, $.f :: Pi$)$,
    ) $,
  ),
  caption: [Place evaluation rules],
)

#v(1em)