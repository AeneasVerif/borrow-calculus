#import "../helpers.typ": *
=== Equivalence and subtyping

Subtyping ($Gamma tack.r tau_1 <= tau_2$) is driven by lifetime ordering. Lifetimes are _covariant_ in loans (a shorter lifetime is a subtype), and _contravariant_ in borrows (a longer lifetime is a subtype).

#warning[TODO: we need transitivity of subtyping]

*Definition (type equivalence):* $Gamma tack.r tau_1 equiv tau_2 ::= Gamma tack.r tau_1 <= tau_2 and Gamma tack.r tau_2 <= tau_1$.

#warning[Add Subtype-Cons-Adt rule (that includes lifetime constraints).
The rule should state that:

```
Adt(alpha_i, tau_j) where c_k = ... | Cons(tau'_l) | ... in D
tau'_l[alpha_i/beta_i, tau_j/tau'_j] = tau''_l
Gamma |- tau <= Cons(tau''_l)
TODO: lifetime constraints
-----------------------------------
Gamma |- tau <= Adt(beta_i, tau'_i)
```
]


#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $Gamma tack.r tau <= tau$,
    ) $,
    [],
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha >= beta quad Gamma tack.r tau_"p"' >= tau_"p" quad Gamma tack.r tau_"cur" <= tau'_"cur"$,
      $Gamma tack.r #tmutb($alpha$, $tau_"p"$, $tau_"cur"$) <= #tmutb($beta$, $tau_"p"'$, $tau_"cur"'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha >= beta quad Gamma tack.r tau_"p" <= tau'_"p" quad tack.r tau_"cur" <= tau'_"cur"$,
      $Gamma tack.r #stshrb($alpha$, $tau$) <= #stshrb($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha <= beta quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tmutl($alpha$, $tau$) <= #tmutl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha <= beta quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) <= #tshrl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tbox($tau$) <= #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $forall i. quad Gamma tack.r tau_i <= tau_i'$,
      $Gamma tack.r (#ov($tau_i$)) <= (#ov($tau'_i$))$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $jforget(Gamma, emptyset, tau)$,
      $jcompat(tau, tau')$,
      $Gamma tack.r tau <= #tbot($tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r tau_j equiv tau_j'$,
      $Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] <= #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [Subtype-Cons],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r #tcons($#ov($tau$)$) <= #tcons($#ov($tau'$)$)$,
    ) $,
  ),
  caption: [Equivalence and subtyping rules (definitions)],
)

TODO:
Remove Subtype-Bot and add the following rules:
```
==========
lit <= bot

Gamma \{a}U{a^dead} |- tau' <= tau
==================================
Gamma |- &'a mut (tau|tau') <= bot

Gamma \{a}U{a^dead} |- tau' <= tau
==================================
Gamma |- &'a (tau|tau') <= bot

Gamma |- alpha^dead
Gamma |- tau' <= bot
==================================
Gamma |- mut_loan alpha tau <= bot

Gamma |- alpha^dead
Gamma |- tau' <= bot
==================================
Gamma |- shared_loan alpha tau <= bot

=====================================
Gamma |- reserved_borrow l tau <= bot
```

#todo[We don't need the forgettable judgement anymore! A type is forgettable if it is a subtype of bottom.]

/*    $ #nrule(
      name: [EquivType-Dead-MutableLoan],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tmutl($alpha$, $tau$) equiv tau$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-SharedLoan],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tshrl($alpha$, $tau$) equiv tau$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-MutableBorrow],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tmutb($alpha$, $tau_0$, $tau_1$) equiv #stbot$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-SharedBorrow],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #stshrb($alpha$, $tau$) equiv #stbot$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-ReservedBorrow],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tresb($alpha$, $tau$) equiv #stbot$,
    ) $,*/

#info[We omit reserved borrows from the $<=$ rules: if one wants to do anything with reserved borrows, they have to be activated first.]

#info[The subtyping rule for construtors and ADTs can be relaxed (rather than requesting equivalence, we could analyze the use of the lifetimes and request covariance or contravariance when this is enough). We keep things simple for now.]

#v(1em)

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

