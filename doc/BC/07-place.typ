#import "../helpers.typ": *

== Place evaluation

#todo[Shared re-borrows are now handled differently from the rest: to properly handle reborrows and avoid introducing useless shared loans, we keep track of the shared loan for which we want to introduce a reborrow, if there is.]

The evaluation of a place is controlled by a capability
$k in {#kmut, #kimmut, #knoshrderef, #kderef($alpha$)}$.
We use $kmut$ for mutable accesses (write, move, or mutable borrow): it doesn't allow going below a shared loan or dereferencing a shared borrow.
Immutable accesses come in two flavours: #kimmut allows going below shared loans and dereferencing shared borrows, while $knoshrderef$ forbids dereferencing shared borrows.
$#kderef($alpha$)$ permits dereferencing only borrows whose lifetime outlives
$alpha$.
The place evaluation judgement $#jplaceg($Gamma$, $Omega$, $p$, $k$, $tau$, $pi$)$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
It is defined in terms of an auxiliary _projection evaluation_ judgement $#jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$ that takes a type $tau$ and place projections $P$, and produces the
accessed type $tau'$ and path projections $Pi$.
Shared loans are transparent whenever the capability is not #kmut: we can
silently enter the loan (recording $#ploan$ in $Pi$).
Live mutable loans block evaluation while dead mutable loans are transparent.
We can only project fields of constructors (not of a non-expanded ADT).

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      $Omega[x] = tau quad #jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplaceg($Gamma$, $Omega$, $(x, P)$, $k$, $tau'$, $(x, Pi)$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#jplacetyg($Gamma$, $tau$, $#pempty$, $k$, $tau$, $#pempty$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $(#tbox($tau$))$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jplacetyg($Gamma$, $tau_c$, $P$, $k$, $tau'$, $Pi$)$,
      $k in {#kmut, #kimmut, #knoshrderef}$,
      $quad or (exists beta, k = #kderef($beta$)
          and Gamma tack.r beta <= alpha)$,
      $#jplacetyg($Gamma$, $(#tmutb[$alpha$][$tau_p$][$tau_c$])$,
        $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      $#jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $k = #kimmut
        or (exists beta, k = #kderef($beta$)
          and Gamma tack.r beta <= alpha)$,
      $#jplacetyg($Gamma$, $(#tshrb($alpha$, $tau$))$,
        $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      $k != kmut quad #jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $#tshrl[$rho^?$][$tau$]$, $P$, $k$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-MutableLoan],
      $Gamma tack.r #ldead($alpha^?$)
        quad (k = #kimmut or (exists beta, k = #kderef($beta$)))
        quad #jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $#tmutl[$alpha^?$][$tau$]$,
        $P$, $k$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $#jplacetyg($Gamma$, $tau_i$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $(#ov($tau_i$))$, $.i :: P$, $k$, $tau'$, $.i :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Cons],
      $#jplacetyg($Gamma$, $tau_f$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $#tcons($#ov($tau_f$)$)$, $.f :: P$, $k$, $tau'$, $.f :: Pi$)$,
    ) $,
  ),
  caption: [Place evaluation rules],
)

#v(1em)