#import "../helpers.typ": *

== Place evaluation

#todo[Shared re-borrows are now handled differently from the rest: to properly handle reborrows and avoid introducing useless shared loans, we keep track of the shared loan for which we want to introduce a reborrow, if there is.]

The evaluation of a place is controled by a capability $k in {#kmut, #kimmut, #knoshrderef}$.
We use $kmut$ for mutable accesses (write, move, or mutable borrow): it doesn't allow going below a shared loan or dereferencing a shared borrow.
Immutable accesses come in two flavours: #kimmut allows going below shared loans and dereferencing shared borrows, while $knoshrderef$ forbids dereferencing shared borrows.
The place evaluation judgement $#jplace($Omega$, $p$, $k$, $tau$, $pi$)$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
It is defined in terms of an auxiliary _projection evaluation_ judgement $#jplacety($tau$, $P$, $k$, $tau'$, $Pi$)$ that takes a type $tau$ and place projections $P$, and produces the
accessed type $tau'$ and path projections $Pi$.
Shared loans are transparent: when the capability is not #kmut (i.e. it is #kimmut or #knoshrderef), we can silently enter the loan (recording $#ploan$ in $Pi$).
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
      $$,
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
      name: [PlaceProj-Deref-SharedBorrow],
      $#jplacety($tau$, $P$, $kimmut$, $tau'$, $Pi$)$,
      $#jplacety($(#tshrb($alpha$, $tau$))$, $* :: P$, $kimmut$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      $k != kmut quad #jplacety($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacety($#tshrl[$rho$][$tau$]$, $P$, $k$, $tau'$, $#ploan :: Pi$)$,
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