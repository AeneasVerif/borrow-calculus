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
&#pisborrowfor($Alpha$, $#tmutb($alpha$, $tau_p$, $tau_c$)$) = alpha in Alpha \
&#pisborrowfor($Alpha$, $#tshrb($alpha$, $tau$)$) = alpha in Alpha \
&#pisborrowfor($Alpha$, $\_$) = #kw("false")
$


*Definition ($#box[#raw("is_endable_lft_group")]$):* $#pisendlftgroup($Gamma$, $Alpha$)$ states that $Alpha$ is a self-contained group of lifetimes that can be ended together: all lifetimes are live, none of them is frozen, no live lifetime outside of $Alpha$ is outlived by a lifetime of $Alpha$.
$
#pisendlftgroup($Gamma$, $Alpha$) &::= \
& Alpha subset.eq Gamma and \
& (forall alpha in Alpha, not #lfrozen($alpha$)) and \
&(forall alpha in Alpha, forall beta, Gamma tack.r beta <= alpha arrow.r.double (Gamma tack.r #ldead($beta$)) or beta in Alpha)
$

*Definition ($#box[#raw("end")]$ on types):*
The function $#vend($Alpha$, $tau$)$ computes the type obtained by ending all the lifetimes of $Alpha$ inside $tau$: borrows whose lifetime is in $Alpha$ become $bot$, while loans whose lifetime is in $Alpha$ are replaced by their (recursively ended) inner type.
$
&#vend($Alpha$, $tau_"lit"$) = tau_"lit" \
&#vend($Alpha$, $(tau_0, tau_1)$) = (#vend($Alpha$, $tau_0$), #vend($Alpha$, $tau_1$)) \
&#vend($Alpha$, $#tbox($tau$)$) = #tbox($(#vend($Alpha$, $tau$))$) \
&#vend($Alpha$, $#tmutb($alpha$, $tau_p$, $tau_c$)$) = #tbot($#tmutb($alpha$, $tau_p$, $tau_c$)$) &quad quad &"if" alpha in Alpha \
&#vend($Alpha$, $#tmutb($alpha$, $tau_p$, $tau_c$)$) = #tmutb($alpha$, $#vend($Alpha$, $tau_p$)$, $#vend($Alpha$, $tau_c$)$) &quad quad &"if" alpha in.not Alpha \
&#vend($Alpha$, $#tshrb($alpha$, $tau$)$) = #tbot($#tshrb($alpha$, $tau$)$) &quad quad &"if" alpha in Alpha \
&#vend($Alpha$, $#tshrb($alpha$, $tau$)$) = #tshrb($alpha$, $#vend($Alpha$, $tau$)$) &quad quad &"if" alpha in.not Alpha \
&#vend($Alpha$, $#tmutl($alpha$, $tau$)$) = #vend($Alpha$, $tau$) &quad quad &"if" alpha in Alpha \
&#vend($Alpha$, $#tmutl($alpha$, $tau$)$) = #tmutl($alpha$, $#vend($Alpha$, $tau$)$) &quad quad &"if" alpha in.not Alpha \
&#vend($Alpha$, $#tshrl($alpha$, $tau$)$) = #vend($Alpha$, $tau$) &quad quad &"if" alpha in Alpha \
&#vend($Alpha$, $#tshrl($alpha$, $tau$)$) = #tshrl($alpha$, $#vend($Alpha$, $tau$)$) &quad quad &"if" alpha in.not Alpha \
&#vend($Alpha$, $#tbot($tau$)$) = #tbot($tau$)
$

The types into the bottom annotations are used only for the layout information:
we do not dive recursively into bottom to end lifetimes.

We lift $#box[#raw("end")]$ to environments: $#eend($Alpha$, $Omega$)$ applies $#box[#raw("end")]$ to the type of every binding of $Omega$.

*Definition ($#box[#raw("all_endable")]$):*
$#pallendable($Gamma$, $Alpha$, $Omega$)$ requires that every mutable borrow for a lifetime of $Alpha$ can be soundly ended, i.e. the contract between its current and promised values at the moment we end the lifetimes of $Alpha$. Note that we ignore mutable borrows appearing below shared borrows.
$
#pallendable($Gamma$, $Alpha$, $Omega$) &::= \
&forall pi thin alpha thin tau_p thin tau_c, #jread($Omega$, $pi$, $#tmutb($alpha$, $tau_p$, $tau_c$)$) arrow.r.double \
&alpha in Alpha arrow.r.double \
&(exists #pstrict_prefix($pi'$, $pi$), thin exists beta thin tau_s, thin #jread($Omega$, $pi'$, $#tshrb($beta$, $tau_s$)$)) \
&or ((Gamma union #ldeadset($Alpha$)) tack.r #tmutb($alpha$, $tau_p$, $tau_c$) <= #stbot)
$

*Definition ($#box[#raw("no_surviving_outer")]$):*
$#pnosurvivingouter($Alpha$, $Omega$)$ ensures we do not end an inner borrow while an outer borrow (not in $Alpha$) survives: whenever an inner borrow is for a lifetime of $Alpha$, every enclosing borrow must also be for a lifetime of $Alpha$.
$
#pnosurvivingouter($Alpha$, $Omega$) &::= \
&forall pi_0 thin pi_1 thin v_0 thin v_1, #jread($Omega$, $pi_0$, $v_0$) => thin #jread($Omega$, $pi_0 pconcat pi_1$, $v_1$) =>\
&#pisborrowfor($Alpha$, $v_1$) => #pisborrow($v_0$) => \
&#pisborrowfor($Alpha$, $v_0$)
$

The reorganization rules are:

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
      $#pnosurvivingouter($Alpha$, $Omega$)$,
      $#jreorg($Gamma$, $Omega$, $(Gamma without Alpha) union #ldeadset($Alpha$)$, $#eend($Alpha$, $Omega$)$)$,
    ) $),
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($Gamma$, $Omega$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $Gamma tack.r alpha quad Gamma tack.r beta$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-ClearConstraint],
      $Gamma tack.r #ldead($alpha$) quad c = (alpha <= beta) or c = (beta <= alpha)$,
      $#jreorg($Gamma$, $Omega$, $Gamma without {c}$, $Omega$)$,
    ) $,
  ),
  caption: [Reorganization rules],
)

#todo[
  Something to consider: if $Gamma$ is (semantically) equivalent to $Gamma'$: reorg rule that swaps Gamma for Gamma'?
]
