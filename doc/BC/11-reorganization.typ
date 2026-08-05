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

The reorganization judgement $#jreorg($Gamma$, $Omega$, $Gamma'$, $Omega'$)$ describes how the lifetime context and environment can be reorganized between evaluation steps. This is a non-deterministic relation: properly choosing which sequence of reorganizations to apply is part of the borrow-checking implementation.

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
      name: [End-Pair],
      $#jend($Alpha$, $tau_0$, $tau'_0$)
        quad #jend($Alpha$, $tau_1$, $tau'_1$)$,
      $#jend($Alpha$, $(tau_0, tau_1)$, $(tau'_0, tau'_1)$)$,
    ) $,
    $ #nrule(
      name: [End-Cons],
      $forall i. quad #jend($Alpha$, $tau_i$, $tau'_i$)$,
      $#jend($Alpha$, $#tcons($#ov($tau$)$)$,
        $#tcons($#ov($tau'$)$)$)$,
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
  ),
  caption: [BC types: lifetime-ending rules],
)

The types inside bottom annotations are used only for layout information, so
we do not dive recursively into bottom to end lifetimes.

We lift the judgement pointwise to environments:
$#jend($Alpha$, $Omega$, $Omega'$)$ holds when the bindings have the same
names and the judgement relates each input type to the corresponding output
type.

*Definition ($#box[#raw("all_endable")]$):*
$#pallendable($Gamma$, $Alpha$, $Omega$)$ requires that every mutable borrow
whose lifetime is already empty or belongs to $Alpha$ can be soundly ended.
We ignore mutable borrows viewed through shared borrows: shared subtyping does
not inspect their current type. Every other such borrow must be forgettable
after killing $Alpha$.
$
#pallendable($Gamma$, $Alpha$, $Omega$) &::= \
&forall pi thin alpha^? thin tau_p thin tau_c, #jread($Omega$, $pi$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) arrow.r.double \
&(alpha^? = emptyset or alpha^? in Alpha) arrow.r.double \
&(exists #pstrict_prefix($pi'$, $pi$), thin exists beta^? thin tau_s, thin #jread($Omega$, $pi'$, $#tshrb($beta^?$, $tau_s$)$)) \
&or (#jforgetbc($#lkill($Gamma$, $Alpha$)$, $emptyset$, $#kw("false")$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$))
$

#info[
The ending judgement was carefully written so that it would preserve forgettability:
$
#pisendlftgroup($Gamma$, $Alpha$) arrow.r.double \
#jforgetbc($Gamma$, $emptyset$, $#kw("false")$, $tau$) arrow.r.double \
#jend($Alpha$, $tau$, $tau'$) arrow.r.double \
#jforgetbc($#lkill($Gamma$, $Alpha$)$, $emptyset$, $#kw("false")$, $tau'$).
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
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Trans],
      $#jreorg($Gamma$, $Omega$, $Gamma_1$, $Omega_1$) quad #jreorg($Gamma_1$, $Omega_1$, $Gamma'$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      $#pisendlftgroup($Gamma$, $Alpha$)$,
      $#pallendable($Gamma$, $Alpha$, $Omega$)$,
      $#jend($Alpha$, $Omega$, $Omega'$)$,
      $Gamma' = #lkill($Gamma$, $Alpha$)
        without {alpha <= beta | alpha in Alpha or beta in Alpha}$,
      $#jreorg($Gamma$, $Omega$,
        $Gamma'$, $Omega'$)$,
    ) $),
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($Gamma$, $Omega$, $Omega'$)$,
      $forall (x, tau) in Omega', thin Gamma tack.r tau$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $Gamma tack.r alpha quad Gamma tack.r beta$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-SubstLifetimes],
      $sigma : #kw("Lifetime") arrow #kw("Lifetime")
        quad #kw("injective") thin sigma$,
      $forall alpha in Gamma.#kw("frozen"), thin sigma(alpha) = alpha$,
      $sigma(Gamma) = Gamma'
        quad sigma(Omega) = Omega'$,
      $#jreorg($Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $),
  ),
  caption: [Reorganization rules],
)

#todo[
I think it would be possible to relax the rule $#pallendable($Gamma$, $Alpha$, $Omega$)$ to the following (only require that the current types are subtypes of the promised types for the borrows we want to end, rather than require that the mutable borrow is forgettable):

$
#pallendable($Gamma$, $Alpha$, $Omega$) &::= \
&forall pi thin alpha^? thin tau_p thin tau_c, #jread($Omega$, $pi$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) arrow.r.double \
&alpha^? in Alpha arrow.r.double \
&(exists #pstrict_prefix($pi'$, $pi$), thin exists beta^? thin tau_s, thin #jread($Omega$, $pi'$, $#tshrb($beta^?$, $tau_s$)$)) \
&or (#lkill($Gamma$, $Alpha$) tack.r tau_c <= tau_p)
$

and add the following forgettability rule (to make sure forgettability is consistent with ending
mutable borrows):

#figure(
  grid(
    columns: 1,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-MutableBorrow-Endable],
      $Gamma tack.r tau_c <= tau_p$,
      $#jforgetbc($Gamma$, $alpha^?$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
    ) $),
  caption: [Additional forgettability rules (experimental)],
)
]

#todo[
  Something to consider: if $Gamma$ is (semantically) equivalent to $Gamma'$: reorg rule that swaps Gamma for Gamma'?
]
