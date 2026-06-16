#import "../helpers.typ": *
== Access (read/write)

// TODO (done): define the access judgements
// - the place access judgement Ω ⊢ x :: P ⇒^k τ, π states that x :: P is accessible with capability k, and the access path is π.
// - this judgement should be defined in terms of an auxiliary projection access judgement that projects a type (not a full place)
// Importantly: we can dive into shared borrows and loans only if we have the immut capability.
// We can only project fields of constructors (we can't project the field of a non-expanded ADT).

An access is controled by a capability $k in {#kmut, #kimmut}$.
The place access judgement $#jaccess($Omega$, $p$, $k$, $tau$, $pi$)$ states that place $p$ is accessible with capability $k$, the access resolves to environment path $pi$, and the type at that path is $tau$.
It is defined in terms of an auxiliary _projection access_ judgement $#jaccessp($tau$, $P$, $k$, $tau'$, $Pi$)$ that takes a type $tau$ and place projections $P$, and produces the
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
      name: [AccessPlace],
      $Omega[x] = tau quad #jaccessp($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccess($Omega$, $(x, P)$, $k$, $tau'$, $(x, Pi)$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Base],
      $$,
      $#jaccessp($tau$, $#pempty$, $k$, $tau$, $#pempty$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-Deref-Box],
      $#jaccessp($tau$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessp($#tbox($tau$)$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-Deref-MutableBorrow],
      $#jaccessp($tau_a$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessp($#tmutb[$rho$][$tau_p$][$tau_a$]$, $* :: P$, $k$, $tau'$, $* :: Pi$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-Deref-SharedBorrow],
      $#jaccessp($tau$, $P$, $#kimmut$, $tau'$, $Pi$)$,
      $#jaccessp($#stshrb[$rho$][$tau$]$, $* :: P$, $#kimmut$, $tau'$, $* :: Pi$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-SharedLoan],
      $P != #pempty quad #jaccessp($tau$, $P$, $#kimmut$, $tau'$, $Pi$)$,
      $#jaccessp($#tshrl[$rho$][$tau$]$, $P$, $#kimmut$, $tau'$, $#ploan :: Pi$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-Field-Tuple],
      $#jaccessp($tau_i$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessp($(#ov($tau$))$, $.i :: P$, $k$, $tau'$, $.i :: Pi$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [AccessProj-Field-Cons],
      $#jaccessp($tau_f$, $P$, $k$, $tau'$, $Pi$)$,
      $#jaccessp($#tcons($#ov($tau$)$)$, $.f :: P$, $k$, $tau'$, $.f :: Pi$)$,
    ) $),
  ),
  caption: [Access rules],
)

