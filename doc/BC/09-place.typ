#import "../helpers.typ": *
=== Type projections

// TODO: define the relation "projected type" Γ ⊢ P(τ) : τ' (after applying
// a path on a type τ we get type τ'). Define it as a set of rules. The
// important rules are:
// - application of a projection to a constructor: simply project the
//   appropriate field
// - application of a projection to an ADT: expand the ADT to the appropriate
//   constructor, and continue with the constructor rule

Type projection ($Gamma tack.r tau[P] : tau'$) computes the type obtained by following place projections $P$ into a type $tau$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Proj-Base],
      $$,
      $Gamma tack.r tau[#pempty] : tau$,
    ) $,
    $ #nrule(
      name: [Proj-Deref-MutableBorrow],
      $Gamma tack.r tau_"actual" [P] : tau'$,
      $Gamma tack.r (#tmutb($alpha$, $tau_"promise"$, $tau_"actual"$))[* :: P] : tau'$,
    ) $,
    $ #nrule(
      name: [Proj-Deref-SharedBorrow],
      $Gamma tack.r tau[P] : tau'$,
      $Gamma tack.r (#stshrb($alpha$, $tau$))[* :: P] : tau'$,
    ) $,
    $ #nrule(
      name: [Proj-Deref-Box],
      $Gamma tack.r tau[P] : tau'$,
      $Gamma tack.r (#tbox($tau$))[* :: P] : tau'$,
    ) $,
    $ #nrule(
      name: [Proj-Field-Tuple],
      $Gamma tack.r tau_i [P] : tau'$,
      $Gamma tack.r (#ov($tau$))[.i :: P] : tau'$,
    ) $,
    $ #nrule(
      name: [Proj-Field-Cons],
      $Gamma tack.r tau_f [P] : tau'$,
      $Gamma tack.r (#tcons($#ov($tau$)$))[.f :: P] : tau'$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Proj-Field-Adt],
      $C_j in #tadt[$Tau$][$#ov($rho$)$][$#ov($tau$)$] quad #ov($sigma$) = #ov($tau$) [#ov($rho'$) \/ #ov($rho$), #ov($tau'$) \/ #ov($alpha$)] quad Gamma tack.r (#tcons($#ov($sigma$)$))[.f :: P] : tau''$,
      $Gamma tack.r (#tadt[$Tau$][$#ov($rho'$)$][$#ov($tau'$)$])[.f :: P] : tau''$,
    ) $),
  ),
  caption: [Type projection rules],
)

