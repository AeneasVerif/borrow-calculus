#import "../helpers.typ": *
== Equivalence

#todo[Remove? It seems we don't need it.]

*Definition (type equivalence):* $Gamma tack.r tau_1 equiv tau_2 ::= Gamma tack.r tau_1 <= tau_2 and Gamma tack.r tau_2 <= tau_1$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Trans],
      $Gamma tack.r tau_1 <= tau_2 quad Gamma tack.r tau_2 <= tau_3$,
      $Gamma tack.r tau_1 <= tau_3$,
    ) $,
    $ #nrule(
      name: [EquivType-Refl],
      $$,
      $Gamma tack.r tau equiv tau$,
    ) $,
    $ #nrule(
      name: [EquivType-Sym],
      $Gamma tack.r tau_1 equiv tau_2$,
      $Gamma tack.r tau_2 equiv tau_1$,
    ) $,
    $ #nrule(
      name: [EquivType-Trans],
      $Gamma tack.r tau_1 equiv tau_2 quad Gamma tack.r tau_2 equiv tau_3$,
      $Gamma tack.r tau_1 equiv tau_3$,
    ) $,
    $ #nrule(
      name: [EquivType-MutableBorrow],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau_1 equiv tau_1' quad Gamma tack.r tau_2 equiv tau_2'$,
      $Gamma tack.r #tmutb($alpha$, $tau_1$, $tau_2$) equiv #tmutb($beta$, $tau_1'$, $tau_2'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-SharedBorrow],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #stshrb($alpha$, $tau$) equiv #stshrb($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-MutableLoan],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tmutl($alpha$, $tau$) equiv #tmutl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-SharedLoan],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) equiv #tshrl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-Box],
      $Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tbox($tau$) equiv #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-Tuple],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r (#ov($tau$)) equiv (#ov($tau'$))$,
    ) $,
    $ #nrule(
      name: [EquivType-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r tau_j equiv tau_j'$,
      $Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] equiv #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [EquivType-Cons],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r #tcons($#ov($tau$)$) equiv #tcons($#ov($tau'$)$)$,
    ) $,
  ),
  caption: [Equivalence and subtyping (derived rules)],
)

