#import "../helpers.typ": *

== Place evaluation

#todo[Shared re-borrows are now handled differently from the rest: to properly handle reborrows and avoid introducing useless shared loans, we keep track of the shared loan for which we want to introduce a reborrow, if there is.]

The evaluation of a place is controled by a capability $k in {#kmut, #kread, #kshared($alpha^?$)}$.
The place evaluation judgement $#jplace($Omega$, $p$, $k$, $tau$, $pi$)$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
It is defined in terms of an auxiliary _projection evaluation_ judgement $#jplacety($tau$, $P$, $k$, $tau'$, $Pi$)$ that takes a type $tau$ and place projections $P$, and produces the
accessed type $tau'$ and path projections $Pi$.
We can dive into shared borrows only with the #kread and #kshared($alpha^?$) capabilities.
Shared loans are transparent: when the capability is not #kmut (i.e. it is #kread or #kshared($alpha^?$)), we silently enter the loan (recording $#ploan$ in $Pi$).
Mutable loans block evaluation entirely.
We can only project fields of constructors (not of a non-expanded ADT).

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      $Omega[x] = tau quad #jplacety($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplace($Omega$, $(x, P)$, $k$, $tau'$, $(x, Pi)$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $k in {kmut, kread, kshared(emptyset)}$,
      $#jplacety($tau$, $#pempty$, $k$, $tau$, $#pempty$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplacety($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($(#tbox($tau$))$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jplacety($tau_c$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($(#tmutb[$rho$][$tau_p$][$tau_c$])$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Read-SharedBorrow],
      $#jplacety($tau$, $P$, $#kread$, $tau'$, $Pi$)$,
      $#jplacety($(#tshrb[$alpha$][$tau$])$, $* :: P$, $#kread$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Read-SharedLoan],
      $k != kmut quad #jplacety($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($#tshrl[$rho$][$tau$]$, $P$, $k$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      $#jplacety($tau$, $P$, $#kshared($alpha$)$, $tau'$, $Pi$)$,
      $#jplacety($(#tshrb[$beta$][$tau$])$, $* :: P$, $#kshared($alpha$)$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Select-SharedBorrow],
      $#jplacety($tau$, $P$, $#kread$, $tau'$, $Pi$)$,
      $#jplacety($(#tshrb[$alpha$][$tau$])$, $* :: P$, $#kshared($alpha$)$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Select-SharedLoan],
      $#jplacety($tau$, $P$, $#kshared($emptyset$)$, $tau'$, $Pi$)$,
      $#jplacety($#tshrl[$alpha$][$tau$]$, $P$, $#kshared($alpha$)$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $#jplacety($tau_i$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($(#ov($tau_i$))$, $.i :: P$, $k$, $tau'$, $.i :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Cons],
      $#jplacety($tau_f$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($#tcons($#ov($tau_f$)$)$, $.f :: P$, $k$, $tau'$, $.f :: Pi$)$,
    ) $,
  ),
  caption: [Place evaluation rules],
)

#v(1em)