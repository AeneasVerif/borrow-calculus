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
&#pisborrowfor($Alpha$, $#tmutb($alpha$, $tau_p$, $tau_c$)$) = alpha in A \
&#pisborrowfor($Alpha$, $#tshrb($alpha$, $tau$)$) = alpha in A \
&#pisborrowfor($Alpha$, $\_$) = #kw("false")
$


*Definition ($#box[#raw("is_endable_lft_group")]$):* $#pisendlftgroup($Gamma$, $Alpha$)$ states that $Alpha$ is a self-contained group of lifetimes that can be ended together: all lifetimes are live, none of them is frozen, no live lifetime outside of $Alpha$ is outlived by a lifetime of $Alpha$.
$
#pisendlftgroup($Gamma$, $Alpha$) &::= \
& Alpha subset.eq Gamma and \
& (forall alpha in Alpha, not #lfrozen($alpha$)) and \
& (forall alpha in A, forall beta, Gamma tack.r beta <= alpha arrow.r.double (Gamma tack.r #ldead($beta$)) or beta in A)
$

*Definition ($#box[#raw("end")]$ on types):*
The function $#vend($Alpha$, $tau$)$ computes the type obtained by ending all the lifetimes of $Alpha$ inside $tau$: borrows whose lifetime is in $Alpha$ become $bot$, while loans whose lifetime is in $Alpha$ are replaced by their (recursively ended) inner type.
$
&#vend($Alpha$, $tau_"lit"$) = tau_"lit" \
&#vend($Alpha$, $(tau_0, tau_1)$) = (#vend($Alpha$, $tau_0$), #vend($Alpha$, $tau_1$)) \
&#vend($Alpha$, $#tbox($tau$)$) = #tbox($(#vend($Alpha$, $tau$))$) \
&#vend($Alpha$, $#tmutb($alpha$, $tau_p$, $tau_c$)$) = #tbot($#tmutb($alpha$, $tau_p$, $tau_c$)$) &quad quad &"if" alpha in A \
&#vend($Alpha$, $#tmutb($alpha$, $tau_p$, $tau_c$)$) = #tmutb($alpha$, $#vend($Alpha$, $tau_p$)$, $#vend($Alpha$, $tau_c$)$) &quad quad &"if" alpha in.not A \
&#vend($Alpha$, $#tshrb($alpha$, $tau$)$) = #tbot($#tshrb($alpha$, $tau$)$) &quad quad &"if" alpha in A \
&#vend($Alpha$, $#tshrb($alpha$, $tau$)$) = #tshrb($alpha$, $#vend($Alpha$, $tau$)$) &quad quad &"if" alpha in.not A \
&#vend($Alpha$, $#tmutl($alpha$, $tau$)$) = #vend($Alpha$, $tau$) &quad quad &"if" alpha in A \
&#vend($Alpha$, $#tmutl($alpha$, $tau$)$) = #tmutl($alpha$, $#vend($Alpha$, $tau$)$) &quad quad &"if" alpha in.not A \
&#vend($Alpha$, $#tshrl($alpha$, $tau$)$) = #vend($Alpha$, $tau$) &quad quad &"if" alpha in A \
&#vend($Alpha$, $#tshrl($alpha$, $tau$)$) = #tshrl($alpha$, $#vend($Alpha$, $tau$)$) &quad quad &"if" alpha in.not A
$

We lift $#box[#raw("end")]$ to environments: $#eend($Alpha$, $Omega$)$ applies $#box[#raw("end")]$ to the type of every binding of $Omega$.

#todo[Update all_endable to ignore mutable borrows below shared borrows (no constraints on these: they behave like shared borrosw - it's fine because the corresponding mutable borrow exists somewhere and enforces the constraint between current and promised values)]

*Definition ($#box[#raw("all_endable")]$):*
$#pallendable($Gamma$, $Alpha$, $Omega$)$ requires that every mutable borrow for a lifetime of $Alpha$ can be soundly ended, i.e. the contract between its current and promised values at the moment we end the lifetimes of $Alpha$. Note that we ignore mutable borrows appearing below shared borrows.
$
#pallendable($Gamma$, $Alpha$, $Omega$) &::= \
&forall pi thin alpha thin tau_p thin tau_c, #jread($Omega$, $pi$, $#tmutb($alpha$, $tau_p$, $tau_c$)$) arrow.r.double \
&alpha in A arrow.r.double \
&(exists #pstrict_prefix($pi'$, $pi$), thin exists beta thin tau_s, thin #jread($Omega$, $pi$, $#tshrb($alpha$, $tau_s$)$)) \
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

=== Obsolete

We use the following auxiliary definitions:

$#pnot_inside_shared($Omega$, $pi$)$ means that path $pi$ does not appear inside a shared loan or a shared borrow:

*Definition ($#box[#raw("not_inside_shared")]$):* $#pnot_inside_shared($Omega$, $pi$) ::= forall pi', #pstrict_prefix($pi'$, $pi$) arrow.r.double Omega[pi'] eq.not #stshrb($dot$, $dot$) and Omega[pi'] eq.not #tshrl($dot$, $dot$)$.

$#pno_borrow_for($Omega$, $alpha$)$ means that there is no borrow for lifetime $alpha$ in environment $Omega$:

*Definition ($#box[#raw("no_borrow_for")]$):* $#pno_borrow_for($Omega$, $alpha$) ::= forall pi, Omega[pi] eq.not #stmutb($alpha$, $dot$) and Omega[pi] eq.not #stshrb($alpha$, $dot$) and Omega[pi] eq.not #tresb_old($alpha$, $dot$)$.

$#palpha_not_in($alpha$, $Gamma$)$ means that $alpha$ doesn't appear _anywhere_ in $Gamma$ (it is not a live, frozen or dead lifetime, and is not used in any bounds):

*Definition ($alpha in.not_("all") Gamma$):* $#palpha_not_in($alpha$, $Gamma$) ::= alpha in.not Gamma and #lfrozen($alpha$) in.not Gamma and #ldead($alpha$) in.not Gamma and forall beta, (alpha <= beta) in.not Gamma and (beta <= alpha) in.not Gamma$.

$#pno_constraint($alpha$, $Gamma$)$ states that no lifetime constraint of $Gamma$ refers to lifetime $alpha$:

*Definition ($#box[#raw("no_constraint")]$):* $#pno_constraint($alpha$, $Gamma$) ::= forall beta, (alpha <= beta) in.not Gamma and (beta <= alpha) in.not Gamma$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    // ── Base and transitivity ──
    $ #nrule(
      name: [Reorg-Refl],
      $$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Trans],
      $#jreorg($Gamma$, $Omega$, $Gamma_1$, $Omega_1$)$,
      $#jreorg($Gamma_1$, $Omega_1$, $Gamma'$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    // ── End borrows ──
    $ #nrule(
      name: [Reorg-EndMutableBorrow],
      $#jread($Omega$, $pi$, $#tmutb($alpha$, $tau_0$, $tau_1$)$)$,
      $#pnot_inside_shared($Omega$, $pi$)$,
      $Gamma tack.r tau_1 <= tau_0$,
      $#jwrite($Omega$, $pi$, $#stbot$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-EndSharedBorrow],
      $#jread($Omega$, $pi$, $#stshrb($alpha$, $tau$)$)$,
      $#pnot_inside_shared($Omega$, $pi$)$,
      $#jwrite($Omega$, $pi$, $#stbot$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    // ── End lifetime ──
    $ #nrule(
      name: [Reorg-EndLifetime],
      $alpha in Gamma$,
      $#pno_borrow_for($Omega$, $alpha$)$,
      $exists.not beta eq.not alpha, Gamma tack.r beta <= alpha$,
      $#jreorg($Gamma$, $Omega$, $(Gamma without {alpha}) union {#ldead($alpha$)}$, $Omega$)$,
    ) $,
    // ── End loans ──
    $ #nrule(
      name: [Reorg-EndMutableLoan],
      $#jread($Omega$, $pi$, $#tmutl($alpha$, $tau$)$)$,
      $Gamma tack.r #ldead($alpha$)$,
      $#jwrite($Omega$, $pi$, $tau$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-EndSharedLoan],
      $#jread($Omega$, $pi$, $#tshrl($alpha$, $tau$)$)$,
      $Gamma tack.r #ldead($alpha$)$,
      $#jwrite($Omega$, $pi$, $tau$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    // ── Substitute lifetimes ──
    $ #nrule(
      name: [Reorg-SubstLft-MutableBorrow],
      $#jread($Omega$, $pi$, $#tmutb($alpha$, $tau_0$, $tau_1$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#tmutb($beta$, $tau_0$, $tau_1$)$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLft-SharedBorrow],
      $#jread($Omega$, $pi$, $#stshrb($alpha$, $tau$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#stshrb($beta$, $tau$)$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLft-ReservedBorrow],
      $#jread($Omega$, $pi$, $#tresb_old($alpha$, $tau$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#tresb_old($beta$, $tau$)$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLft-MutableLoan],
      $#jread($Omega$, $pi$, $#tmutl($alpha$, $tau$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#tmutl($beta$, $tau$)$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLft-SharedLoan],
      $#jread($Omega$, $pi$, $#tshrl($alpha$, $tau$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#tshrl($beta$, $tau$)$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    // ── Introduce fresh lifetime ──
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    // ── Clear dead lifetime ──
    $ #nrule(
      name: [Reorg-ClearDeadLifetime],
      $#ldead($alpha$) in Gamma$,
      $#pno_constraint($alpha$, $Gamma$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma without {#ldead($alpha$)}$, $Omega$)$,
    ) $,
    // ── Add / clear lifetime constraints ──
    $ #nrule(
      name: [Reorg-AddConstraint],
      $beta in Gamma or #lfrozen($beta$) in Gamma$,
      $#jreorg($Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-ClearConstraint],
      $Gamma tack.r alpha <= beta$,
      $#jreorg($Gamma union {alpha <= beta}$, $Omega$, $Gamma$, $Omega$)$,
    ) $,
    // ── Subtype ──
    $ #nrule(
      name: [Reorg-Subtype],
      $Omega[x] = tau$,
      $Gamma tack.r tau <= tau'$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega[x := tau']$)$,
    ) $,
    // ── Forget shared loan inside shared borrow ──
    $ #nrule(
      name: [Reorg-ForgetSharedLoan],
      $#jread($Omega$, $pi$, $#stshrb($alpha$, $tau$)$)$,
      $#jread($Omega$, $pi #pconcat pi'$, $#tshrl($alpha'$, $tau'$)$)$,
      $#jwrite($Omega$, $pi #pconcat pi'$, $tau'$, $Omega'$)$,
      $#jreorg($Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
  ),
  caption: [Reorganization rules],
) <fig-reorganization>


#warning[I'm not super happy about the #smallcaps[Reorg-ForgetSharedLoan] rule, which is a bit ad-hoc (we need it only to allow erasing shared loans when doing copies) and may need additional premises to be sound.]


#warning[
We need to update the definition of reserved borrows. I think we need loans to optionally have a unique identifier (and reorg rule to forget it?).

After that, rule promote reserved (reserved_borrow alpha tau):
- no other borrow for alpha in environment
- there exists a unique loan for alpha in environment, and it is shared: shared_loan alpha tau
- update reserved_borrow alpha to mut_borrow alpha (tau|tau)
]

#warning[
  Something to consider: if $Gamma$ is equivalent to $Gamma'$ (in terms of what it implies): reorg rule that swaps Gamma for Gamma'?
]

