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

The reorganization judgement $#jreorg($Gamma$, $Omega$, $Gamma'$, $Omega'$)$ describes how the lifetime context and environment can be reorganized between evaluation steps. This is a non-deterministic relation: multiple reorganization steps may be applied in sequence.

#todo[
Turn these into formal definitions/figures:

```
is_borrow tau:
- is_borrow (&'a mut (tau_p|tau_c) | &'a tau) := true
- is_borrow (_) := false

is_borrow_for Alpha tau : -- Alpha is a set of lifetimes
- is_borrow_for Alpha (&'a mut (tau_p|tau_c) | &'a tau) := 'a in Alpha
- is_borrow_for Alpha (_) := false

is_lft_group Gamma Alpha :=
  forall alpha in Alpha, forall beta, Gamma |- beta <= alpha => Gamma |- dead(beta) \/ beta in Alpha

-- Ending a lifetime in a type
Value.end Alpha tau :=
  match tau with
  | lit => lit
  | (tau_0, tau_1) => (end Alpha tau_0, end Alpha tau_1)
  | Box tau_b => Box (end Alpha tau_b)
  | &'a mut (tau_p|tau_c) =>
    if 'a in Alpha then bot (tau)
    else &'a mut (end Alpha tau_p | end Alpha tau_c)
  | &'a tau_s =>
    if 'a in Alpha then bot (tau)
    else &'a (end Alpha tau_s)
  | mut_loan 'a tau_l =>
    let tau'_l := end Alpha tau_l in
    if 'a in Alpha then tau'_l else mut_loan 'a tau'_l
  | shared_loan 'a tau_l =>
    let tau'_l := end Alpha tau_l in
    if 'a in Alpha then tau'_l else shared_loan 'a tau'_l

Env.end Alpha Gamma := Gamma.map (Value.end Alpha)

-- All borrows for Alpha can be ended (the contract between current and promised values holds)
all_endable Gamma Alpha Omega :=
  forall pi 'a tau_p tau_c, |- Omega[pi] = &'a mut (tau_p|tau_c) => 'a in Alpha => Gamma U dead(Alpha) |- &'a mut (tau_p|tau_c) <= bot

-- no_surviving_outer: we can not end inner borrows without ending the outer borrows first
no_surviving_outer Alpha Omega :=
  forall pi0 pi1 v0 v1, |- Omega[pi0] = v0 => |- Omega[pi1] = v1 => v1.is_borrow_for Alpha => v0.is_borrow => v0.is_borrow_for Alpha
```

The reorganization rules themselves:
```
Reorg-Refl
====================
Gamma, Omega arrow.r.triple Gamma, Omega

Reorg-Trans
Gamma, Omega arrow.r.triple Gamma_1, Omega_1
Gamma_1, Omega_1 arrow.r.triple Gamma', Omega'
====================
Gamma, Omega arrow.r.triple Gamma', Omega'

Reorg-EndLifetimes
  is_lft_group Gamma Alpha
  all_endable Gamma Alpha Omega
  no_surviving_outer Alpha Omega
  ===================================================================
  |- Gamma, Omega arrow.r.triple Gamma U dead(Alpha), Omega.end Alpha

Reorg-Subtype
  Gamma |- Omega <= Omega'
  ===============
  Gamma, Omega arrow.r.triple Gamma, Omega'

Reorg-FreshLifetime
  alpha not in Gamma -- alpha does not not anywhere in Gamma (live, frozen, dead)
  ===============
  Gamma, Omega arrow.r.triple Gamma U {alpha}, Omega

Reorg-AddConstraint
  Gamma |- alpha
  Gamma |- beta
  ===============
  Gamma, Omega arrow.r.triple Gamma U {alpha <= beta}, Omega

Reorg-ClearConstraint
  Gamma |- dead(alpha)
  c = alpha <= beta \/ c = beta <= alpha
  ====================
  Gamma, Omega arrow.r.triple Gamma \ {c}, Omega
```
]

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

