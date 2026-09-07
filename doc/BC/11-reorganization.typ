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
The judgement $#jend($cal(D)$, $Alpha$, $tau$, $tau'$)$ ends all the lifetimes of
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
      $#jend($cal(D)$, $Alpha$, $tau_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [End-Var],
      $$,
      $#jend($cal(D)$, $Alpha$, $a$, $a$)$,
    ) $,
    $ #nrule(
      name: [End-Box],
      $#jend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Alpha$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Dead],
      $alpha^? in Alpha
        quad #jend($cal(D)$, $Alpha$, $tau_p$, $tau'_p$)
        quad #jend($cal(D)$, $Alpha$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($emptyset$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Live],
      $alpha^? in.not Alpha
        quad #jend($cal(D)$, $Alpha$, $tau_p$, $tau'_p$)
        quad #jend($cal(D)$, $Alpha$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($alpha^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Dead],
      $alpha^? in Alpha quad #jend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Alpha$, $#tshrb($alpha^?$, $tau$)$,
        $#tshrb($emptyset$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Live],
      $alpha^? in.not Alpha quad #jend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Alpha$, $#tshrb($alpha^?$, $tau$)$,
        $#tshrb($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Dead],
      $alpha^? in Alpha quad #jend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Alpha$, $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($emptyset$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Live],
      $alpha^? in.not Alpha quad #jend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Alpha$, $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Dead],
      $alpha^? in Alpha quad #jend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Alpha$, $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($emptyset$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Live],
      $alpha^? in.not Alpha quad #jend($cal(D)$, $Alpha$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Alpha$, $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-Bottom],
      $#jcompat($cal(D)$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Alpha$, $#tbot($tau$)$, $#tbot($tau'$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Tuple],
      $forall i. quad #jend($cal(D)$, $Alpha$, $tau_i$, $tau'_i$)$,
      $#jend($cal(D)$, $Alpha$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Adt],
      $forall i. quad alpha'^?_i =
        #kw("if") thin alpha^?_i in Alpha thin #kw("then") thin emptyset
        thin #kw("else") thin alpha^?_i
        quad forall j. quad #jend($cal(D)$, $Alpha$, $tau_j$, $tau'_j$)$,
      $#jend($cal(D)$, $Alpha$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$,
        $#tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Cons],
      $forall i. quad alpha'^?_i =
        #kw("if") thin alpha^?_i in Alpha thin #kw("then") thin emptyset
        thin #kw("else") thin alpha^?_i$,
      $forall j. quad #jend($cal(D)$, $Alpha$, $tau_j$, $tau'_j$)
        quad forall k. quad #jend($cal(D)$, $Alpha$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Alpha$, tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        tcons($Tau$, $n$, $#ov($alpha'^?$)$, $#ov($tau'$)$, $#ov($upsilon'$)$))$,
    ) $),),
  caption: [BC types: lifetime-ending rules],
)

The types inside bottom annotations are used only for layout information, so we
do not dive recursively into a bottom to end lifetimes. For the same reason
#box[End-Bottom] does not require the annotation to be preserved: it may be
replaced by any *compatible* type, that is, by any type with the same layout.

We lift the judgement pointwise to environments:
$#jend($cal(D)$, $Alpha$, $Omega$, $Omega'$)$ holds when the bindings have the same
names and the judgement relates each input type to the corresponding output
type.

*Definition ($#box[#raw("endable")]$):*
A value is endable for a set of lifetimes $Alpha$ if for all mutable borrows
in $Alpha$ the current type is a subtype of the promised type.
Note that we only explore current types: we do not recurse into promised types
(these describe contracts that must hold, they do not really describe the values we manipulate).

#grid(
  columns: (auto, auto, 1fr),
  column-gutter: 0.5em,
  row-gutter: 0.9em,
  align: top,
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_"lit"$)$], [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $a$)$], [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $(#ov($tau$))$)$], [$::=$],
    [$forall tau_i in (#ov($tau$)), #pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_i$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$], [$::=$],
    [
      $((alpha^? = emptyset or alpha^? in Alpha)
        arrow.r.double$
      #box[
        #jsubtype($cal(D)$, $Delta$,
          $#lkill($Gamma$, $Alpha$)$, $emptyset$, $tau_c$, $tau_p$,
        )
      ]
      $)$
      #linebreak()
      $quad and #pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_c$)$
    ],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tshrb($alpha^?$, $tau$)$)$], [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tmutl($alpha^?$, $tau$)$)$], [$::=$], [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tshrl($alpha^?$, $tau$)$)$], [$::=$], [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tresb($ell$, $tau$)$)$], [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tshrresl($alpha$, $tau$)$)$], [$::=$], [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tbox($tau$)$)$], [$::=$], [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tbot($tau$)$)$], [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)$], [$::=$],
    [$exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and$
      #linebreak()
      $quad #padtlftok($cal(D)$, $Gamma$, $Alpha$, $Tau$, $#ov($alpha^?$)$, $#ov($tau$)$)
      and (#kw("let") thin C = #dfield($T_d$, "end") thin #kw("in") thin
      forall j, C[j] arrow.r.double #pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_j$))$
      #linebreak()
      $and thin (#padtlftpending($Alpha$, $#ov($alpha^?$)$) arrow.r.double$
      #linebreak()
      #box[
        $quad forall (#kw("inside")_Tau, C).
          #dfield($T_d$, "forget") = #psome($(#kw("inside")_Tau, C)$)
          arrow.r.double$
      ]
      #linebreak()
      #box[
        $quad quad forall j < #ov($tau$).#kw("length"). thin
          forall #kw("inside")_j. thin C[j] = #psome($#kw("inside")_j$) arrow.r.double$
      ]
      #linebreak()
      #box[
        $quad quad quad #jforgetbc($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $emptyset$,
          $#kw("inside")_j$, $tau_j$))$
      ]],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau_k$)$, $#ov($upsilon$)$)$)$], [$::=$],
    [$forall k, #pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon_k$)$],
)

The ADT case requires that:
- if any any lifetime used in the ADT is superseded by $Alpha$ (is $emptyset$ or
  belongs to $Alpha$) then the lifetime constraints declared by the ADT are
  implied by the lifetime context
- all types parameters declared as needing endability are endable (these
  type parameters are those that do not appear behind shared borrow indirections -
  type behind shared borrows have no endability constraints)
- if any any lifetime used in the ADT is superseded by $Alpha$, then all type
  parameters marked as needing forgettability are forgettable

The constraints might seem a bit strong: for instance one might wonder why we require
all the lifetime constraints to be implied by the current lifetime context.
The reason is mutable borrows: if you look at the well-formedness conditions
about the ADTs, we require that when ending a mutable borrow, the current type
is a subtype of the promised type under the assumption that the _lifetime constraints
declared by the ADT hold_.

The ADT case relies on the following auxiliary predicates:
$
#padtlftpending($Alpha$, $#ov($alpha^?$)$) ::=
  exists i < #ov($alpha^?$).#kw("length"). thin
  alpha^?_i = emptyset or alpha^?_i in Alpha
$

$
&#padtlftok($cal(D)$, $Gamma$, $Alpha$, $Tau$, $#ov($alpha^?$)$, $#ov($tau$)$) ::= \
&quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
&quad quad #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i} thin #kw("in") \
&quad quad #padtlftpending($Alpha$, $#ov($alpha^?$)$) arrow.r.double \
&quad quad quad forall (beta <= gamma) in #dfield($T_d$, "lifetimeConstraints"),
  thin Gamma tack.r sigma(beta) <= sigma(gamma)
$

We lift endability pointwise to environments:
$
#pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Omega$) ::=
forall (x, tau) in Omega, thin #pendable($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$).
$

#info[
The ending judgement was carefully written so that it would preserve forgettability:
$
#pisendlftgroup($Gamma$, $Alpha$) arrow.r.double \
#jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $tau$) arrow.r.double \
#jend($cal(D)$, $Alpha$, $tau$, $tau'$) arrow.r.double \
#jforgetbc($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $emptyset$, $#kw("false")$, $tau'$).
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
      $#jend($cal(D)$, $Alpha$, $Omega$, $Omega'$)$,
      $Gamma' = #lkill($Gamma$, $Alpha$)
        without {alpha <= beta | alpha in Alpha or beta in Alpha}$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $Gamma'$, $Omega'$)$,
    ) $),
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      $forall (x arrow.r.bar tau) in Omega', thin Gamma tack.r tau$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $Gamma tack.r alpha quad Gamma tack.r beta$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-CollapseLifetimes],
      $forall alpha in Alpha, forall beta in Alpha, thin Gamma tack.r alpha = beta$,
      $forall alpha in Gamma.#kw("frozen"), thin #lsubst($sigma$, $alpha$) = alpha
        quad alpha_0 in Alpha$,
      $forall alpha in Alpha, thin #lsubst($sigma$, $alpha$) = alpha_0
        quad forall alpha in.not Alpha, thin #lsubst($sigma$, $alpha$) = alpha$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $#lsubst($sigma$, $Gamma$)$, $#lsubst($sigma$, $Omega$)$)$,
    ) $,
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

#todo[
  Reorg-CollapseLifetimes: do it one lifetime at a time?
]
