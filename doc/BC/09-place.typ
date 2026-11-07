#import "../helpers.typ": *

== Place evaluation

The evaluation of a place is controlled by a capability
$k in {#kmut, #kimmut, #knoshrderef, #kderef($alpha$)}$.
We use $kmut$ for mutable accesses (write, move, or mutable borrow): it doesn't allow going below a shared loan or dereferencing a shared borrow.
Immutable accesses come in two flavours: #kimmut allows going below shared loans and dereferencing shared borrows, while $knoshrderef$ forbids dereferencing shared borrows.
$#kderef($alpha$)$ permits dereferencing only borrows whose lifetime outlives
$alpha$, and entering only reserved loans whose lifetime outlives $alpha$.
The place evaluation judgement $#jplaceg($Gamma$, $Omega$, $p$, $k$, $tau$, $pi$)$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
In `Place-Base`, $#efindpos($Omega$, $x$)$ is the position of (the first occurrence of) variable $x$ in $Omega$.
It is defined in terms of an auxiliary _projection evaluation_ judgement $#jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$ that takes a type $tau$ and place projections $P$, and produces the
accessed type $tau'$ and path projections $Pi$.
Shared loans are transparent whenever the capability is not #kmut: we can
silently enter the loan (recording $#ploan$ in $Pi$).
Live mutable loans block evaluation while dead mutable loans are transparent.
Reserved loans can be entered when their lifetime is live.
Reserved borrows must be activated before being accessible.
We can only project fields of constructors (we can not access the fields of a folded ADT).

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      $#efindpos($Omega$, $x$) = i quad #elookup($Omega$, $i$) = tau$,
      $#jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplaceg($Gamma$, $Omega$, $(x, P)$, $k$, $tau'$, $#tpath($i$, $Pi$)$)$,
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
      name: [PlaceProj-Enter-MutableLoan],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $#tmutl[$alpha^?$][$tau$]$,
        $P$, $k$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      $k != kmut quad #jplacetyg($Gamma$, $tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $#tshrl[$alpha^?$][$tau$]$, $P$, $k$, $tau'$, $#ploan :: Pi$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Enter-ReservedLoan],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $k in {#kmut, #kimmut, #knoshrderef}
        or (exists gamma, k = #kderef($gamma$)
          and Gamma tack.r gamma <= alpha^?)$,
      $#jplacetyg($Gamma$, $tau_c$, $P$, $k$, $tau$, $Pi$)$,
      $#jplacetyg($Gamma$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $P$, $k$, $tau$, $#ploan :: Pi$)$,
    ) $),
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $i < #ov($tau_i$).#kw("length") quad #jplacetyg($Gamma$, $tau_i$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, $(#ov($tau_i$))$, $.i :: P$, $k$, $tau'$, $.i :: Pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Cons],
      $f < #ov($upsilon_f$).#kw("length") quad #jplacetyg($Gamma$, $upsilon_f$, $P$, $k$, $tau'$, $Pi$)$,
      $#jplacetyg($Gamma$, tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_f$)$), $#pconsfield($Tau$, $n$, $f$) :: P$, $k$, $tau'$, $.f :: Pi$)$,
    ) $,
  ),
  caption: [Place evaluation rules],
)

#v(1em)
