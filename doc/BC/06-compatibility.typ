#import "../helpers.typ": *
=== Compatibility

// TODO: define the compatibility rule. This one essentially checks that types
// are equivalent modulo erasing lifetimes (i.e., we compare the types but
// ignore lifetimes because those do not have an effect on the size of the
// compiled type). There is one subtlety: a constructor is compatible with an
// ADT if the ADT can expand to a constructor (i.e., in order to prove
// cons ≲ ADT we need to substitute the parameters of the ADT on the proper
// constructor, under the assumption that the constructor is for this ADT,
// then continue the comparison from there).

#todo[I don't like this compatibility predicate, but we need something like this to allow writing, e.g., a mutable borrow for alpha to a local containing a mutable borrow for beta, while forbidding, e.g., writing a bool to a u32. Similarly, we need it to control writing to $bot$ (we can write any value to $bot$, which means we could move a value from a place then write to this place to turn, e.g., a u32 into a bool).

A possibility I considered was to find a way of expressing it in terms of subtyping (by taking into account the erased lifetimes). This works with lifetimes, but there remains the issue of $bot$.]

Compatibility ($tau_1 lt.tilde tau_2$) checks that two types have the same memory layout, ignoring lifetimes. There is one subtlety: a constructor is compatible with an ADT if the ADT can expand to that constructor.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Compat-Literal],
      $$,
      $tau_"lit" lt.tilde tau_"lit"$,
    ) $,
    $ #nrule(
      name: [Compat-Var],
      $$,
      $a lt.tilde a$,
    ) $,
    $ #nrule(
      name: [Compat-Tuple],
      $forall i. quad tau_i lt.tilde tau_i'$,
      $(#ov($tau$)) lt.tilde (#ov($tau'$))$,
    ) $,
    $ #nrule(
      name: [Compat-MutableBorrow],
      $tau_1 lt.tilde tau_1' quad tau_2 lt.tilde tau_2'$,
      $#tmutb($alpha$, $tau_1$, $tau_2$) lt.tilde #tmutb($beta$, $tau_1'$, $tau_2'$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedBorrow],
      $tau lt.tilde tau'$,
      $#tshrb($alpha$, $tau$) lt.tilde #tshrb($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Box],
      $tau lt.tilde tau'$,
      $#tbox($tau$) lt.tilde #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Adt],
      $forall i. quad tau_i lt.tilde tau_i'$,
      $#tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] lt.tilde #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [Compat-MutableLoan],
      $tau lt.tilde tau'$,
      $#tmutl($alpha$, $tau$) lt.tilde #tmutl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedLoan],
      $tau lt.tilde tau'$,
      $#tshrl($alpha$, $tau$) lt.tilde #tshrl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Compat-Cons],
      $forall i. quad tau_i lt.tilde tau_i'$,
      $#tcons($#ov($tau$)$) lt.tilde #tcons($#ov($tau'$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Compat-Cons-Adt],
      $C_i in #tadt[$Tau$][$#ov($rho$)$][$#ov($tau$)$] quad #ov($tau$)' = #ov($tau$) [#ov($rho'$) \/ #ov($rho$), #ov($tau'$) \/ #ov($tau$)] quad forall j. quad
      sigma_j lt.tilde tau'_j$,
      $#tcons($#ov($sigma$)$) lt.tilde #tadt[$Tau$][$#ov($rho'$)$][$#ov($tau'$)$]$,
    ) $),
  ),
  caption: [Compatibility rules],
)
