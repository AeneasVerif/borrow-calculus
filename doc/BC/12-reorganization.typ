#import "../helpers.typ": *
== Reorganization <sec-reorganization>

#todo[We need to redo this section.
Bear in mind:
- killing a set of lifetimes and ending their corresponding borrows/loans
- activating reserved borrows
- subtyping
- adding fresh lifetimes
- adding lifetime constraints
- forgetting lifetime constraints (if one of the lifetimes is dead)
]

The reorganization judgement $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$
describes how the lifetime context and environment can be reorganized between evaluation
steps. This is a non-deterministic relation: properly choosing which sequence of
reorganizations to apply is part of the borrow-checking implementation.

To define what it means to end a set of lifetimes, we need several auxiliary definitions.

*Definition ($#box[#raw("is_borrow_for")]$):* $#pisborrowfor($Alpha$, $tau$)$ holds when $tau$ is a borrow whose lifetime belongs to the set $Alpha$:
$
&#pisborrowfor($Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) = alpha^? in Alpha \
&#pisborrowfor($Alpha$, $#tshrb($alpha^?$, $tau$)$) = alpha^? in Alpha \
&#pisborrowfor($Alpha$, $\_$) = #kw("false")
$
Here $alpha^? in Alpha$ means that $alpha^?$ is non-empty and its lifetime
belongs to $Alpha$.


*Definition ($#box[#raw("is_endable_lft_group")]$):* $#pisendlftgroup($Gamma$, $Alpha$)$ states that $Alpha$ is a self-contained group of lifetimes that can be ended together: all lifetimes are live, none of them is frozen, no live lifetime outside of $Alpha$ is outlived by a lifetime of $Alpha$.
$
#pisendlftgroup($Gamma$, $Alpha$) &::= \
& Alpha subset.eq Gamma and \
& (forall alpha in Alpha, not #lfrozen($alpha$)) and \
&(forall alpha in Alpha, forall beta, Gamma tack.r beta <= alpha arrow.r.double (Gamma tack.r #ldead($beta$)) or beta in Alpha)
$

*Definition ($#box[#raw("end")]$ judgement):*
The judgement $#jend($Alpha$, $tau$, $tau'$)$ ends all the lifetimes of
$Alpha$ inside $tau$. For borrows and loans whose lifetime is in $Alpha$,
we update the lifetime to the empty lifetime. Their payloads are recursively
ended.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [End-Literal],
      $$,
      $#jend($Alpha$, $tau_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [End-Var],
      $$,
      $#jend($Alpha$, $a$, $a$)$,
    ) $,
    $ #nrule(
      name: [End-Box],
      $#jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Dead],
      $alpha^? in Alpha
        quad #jend($Alpha$, $tau_p$, $tau'_p$)
        quad #jend($Alpha$, $tau_c$, $tau'_c$)$,
      $#jend($Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($emptyset$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Live],
      $alpha^? in.not Alpha
        quad #jend($Alpha$, $tau_p$, $tau'_p$)
        quad #jend($Alpha$, $tau_c$, $tau'_c$)$,
      $#jend($Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($alpha^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Dead],
      $alpha^? in Alpha quad #jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$, $#tshrb($alpha^?$, $tau$)$,
        $#tshrb($emptyset$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Live],
      $alpha^? in.not Alpha quad #jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$, $#tshrb($alpha^?$, $tau$)$,
        $#tshrb($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Dead],
      $alpha^? in Alpha quad #jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$, $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($emptyset$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Live],
      $alpha^? in.not Alpha quad #jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$, $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Dead],
      $alpha^? in Alpha quad #jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$, $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($emptyset$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Live],
      $alpha^? in.not Alpha quad #jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$, $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-Bottom],
      $$,
      $#jend($Alpha$, $#tbot($tau$)$, $#tbot($tau$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Tuple],
      $forall i. quad #jend($Alpha$, $tau_i$, $tau'_i$)$,
      $#jend($Alpha$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Adt],
      $forall i. quad alpha'^?_i =
        #kw("if") thin alpha^?_i in Alpha thin #kw("then") thin emptyset
        thin #kw("else") thin alpha^?_i
        quad forall j. quad #jend($Alpha$, $tau_j$, $tau'_j$)$,
      $#jend($Alpha$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$,
        $#tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Cons],
      $forall i. quad alpha'^?_i =
        #kw("if") thin alpha^?_i in Alpha thin #kw("then") thin emptyset
        thin #kw("else") thin alpha^?_i$,
      $forall j. quad #jend($Alpha$, $tau_j$, $tau'_j$)
        quad forall k. quad #jend($Alpha$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($Alpha$, tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        tcons($Tau$, $n$, $#ov($alpha'^?$)$, $#ov($tau'$)$, $#ov($upsilon'$)$))$,
    ) $),),
  caption: [BC types: lifetime-ending rules],
)

The types inside bottom annotations are used only for layout information, so
we do not dive recursively into bottom to end lifetimes.

We lift the judgement pointwise to environments:
$#jend($Alpha$, $Omega$, $Omega'$)$ holds when the bindings have the same
names and the judgement relates each input type to the corresponding output
type.

*Definition ($#box[#raw("endable")]$):*
The recursive predicate follows the current type of mutable borrows that are
not being ended. When a mutable borrow is being ended, it only checks that its
current type is a subtype of its promised type; it does not recurse into the
current type. Write
$E(tau) = #pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$)$.

#grid(
  columns: (auto, auto, 1fr),
  column-gutter: 0.5em,
  row-gutter: 0.5em,
  [$E(tau_"lit")$], [$::=$], [$#kw("true")$],
  [$E(a)$], [$::=$], [$#kw("true")$],
  [$E((#ov($tau$)))$], [$::=$],
    [$forall tau_i in (#ov($tau$)), E(tau_i)$],
  [$E(#tmutb($alpha^?$, $tau_p$, $tau_c$))$], [$::=$],
    [
      $#kw("if") thin
        (alpha^? = emptyset or alpha^? in Alpha)
      #kw("then")$
      #linebreak()
      #box[
        $quad$
        #jsubtype($cal(D)$, $Delta$,
          $#lkill($Gamma$, $Alpha$)$, $tau_c$, $tau_p$,
        )
      ]
      #linebreak()
      $#kw("else") thin E(tau_c)$
    ],
  [$E(#tshrb($alpha^?$, $tau$))$], [$::=$], [$#kw("true")$],
  [$E(#tmutl($alpha^?$, $tau$))$], [$::=$], [$E(tau)$],
  [$E(#tshrl($alpha^?$, $tau$))$], [$::=$], [$E(tau)$],
  [$E(#tresb_old($ell$, $tau$))$], [$::=$], [$#kw("true")$],
  [$E(#tshrresl($alpha$, $tau$))$], [$::=$], [$E(tau)$],
  [$E(#tbox($tau$))$], [$::=$], [$E(tau)$],
  [$E(#tbot($tau$))$], [$::=$], [$#kw("true")$],
  [$E(#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$])$], [$::=$],
    [$#padtlftok($cal(D)$, $Gamma$, $Alpha$, $Tau$, $#ov($alpha^?$)$, $#ov($tau$)$)
      and forall j, E(tau_j)$],
  [$E(#tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau_k$)$, $#ov($upsilon$)$))$], [$::=$],
    [$forall k, E(upsilon_k)$],
)

where $#box[#raw("adt_lft_ok")]$ checks that ending the lifetime arguments of the ADT that
belong to $Alpha$ is compatible with the lifetime constraints declared by the ADT: every
lifetime that the declaration requires to end before $alpha^?_i$ must also be required to
end before $alpha^?_i$ by $Gamma$ (which, when $Alpha$ is an endable lifetime group,
implies that this lifetime is dead or belongs to $Alpha$).
$
&#padtlftok($cal(D)$, $Gamma$, $Alpha$, $Tau$, $#ov($alpha^?$)$, $#ov($tau$)$) ::= \
&quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
&quad quad #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i} thin #kw("in") \
&quad quad #kw("let") thin Gamma' = #lsubst($sigma$, $#dfield($T_d$, "lifetimes")$) union
  #lsubst($sigma$, $#dfield($T_d$, "lifetimeConstraints")$) thin #kw("in") \
&quad quad forall i. thin (alpha^?_i = emptyset or alpha^?_i in Alpha) arrow.r.double \
&quad quad quad forall beta. thin (Gamma' tack.r beta <= alpha^?_i)
  arrow.r.double (Gamma tack.r beta <= alpha^?_i)
$

We lift endability pointwise to environments:
$
#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Omega$) ::=
forall (x, tau) in Omega, thin E(tau).
$

#info[
The ending judgement was carefully written so that it would preserve forgettability:
$
#pisendlftgroup($Gamma$, $Alpha$) arrow.r.double \
#jforgetbc($cal(D)$, $Delta$, $Gamma$, $#kw("false")$, $tau$) arrow.r.double \
#jend($Alpha$, $tau$, $tau'$) arrow.r.double \
#jforgetbc($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $#kw("false")$, $tau'$).
$
]

The reorganization rules are:

For a function $sigma : #kw("Lifetime") arrow #kw("Lifetime")$, the notation
$sigma(Gamma)$ maps $sigma$ over the live and frozen lifetime sets and over
both endpoints of every constraint. The notation $sigma(tau)$ recursively
maps every lifetime stored in $tau$, and $sigma(Omega)$ applies this operation
to every type in the environment while preserving binding names.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-Refl],
      $$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Trans],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma_1$, $Omega_1$) quad #jreorg($cal(D)$, $Delta$, $Gamma_1$, $Omega_1$, $Gamma'$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      $#pisendlftgroup($Gamma$, $Alpha$)$,
      $#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Omega$)$,
      $#jend($Alpha$, $Omega$, $Omega'$)$,
      $Gamma' = #lkill($Gamma$, $Alpha$)
        without {alpha <= beta | alpha in Alpha or beta in Alpha}$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $Gamma'$, $Omega'$)$,
    ) $),
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      $forall (x, tau) in Omega', thin Gamma tack.r tau$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $Gamma tack.r alpha quad Gamma tack.r beta$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-SubstLifetimes],
      $sigma : #kw("Lifetime") arrow #kw("Lifetime")
        quad #kw("injective") thin sigma$,
      $forall alpha in Gamma.#kw("frozen"), thin sigma(alpha) = alpha$,
      $sigma(Gamma) = Gamma'
        quad sigma(Omega) = Omega'$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $),
  ),
  caption: [Reorganization rules],
)

#todo[
  Something to consider: if $Gamma$ is (semantically) equivalent to $Gamma'$: reorg rule that swaps Gamma for Gamma'?
]
