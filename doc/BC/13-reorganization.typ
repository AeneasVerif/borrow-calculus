#import "../helpers.typ": *
== Reorganization <sec-reorganization>

// DONE: implement the following rules in a new figure "Reorganization rules". Prefix the rule names with "Reorg". You'll need to introduce a Reorg judgement:
//   $tack.r Gamma, Omega arrow.r.triple Gamma', Omega'$
//
// Some notes about the notions we use in the rules. You can introduce auxiliary definitions for those if needed.
// - tau not inside a borrow means:
//   - given pi the path at which tau is
//   - there is no strict-prefix pi' of pi such that the type at pi' is a borrow
//   The definitions are similar for loan, box, etc.
// - no borrow exists/no borrow in environment Omega means: forall pi, Omega[pi] not a borrow. We use similar notions for the other types (loan, etc.).
// - no other borrow exists for alpha: if we consider borrow at path pi, there for all pi' <> pi, type at pi' is not a borrow for alpha
// - alpha does not appear in Gamma means:
//   - alpha, frozen(alpha), alpha^tombstone notin Gamma
//   - there is no beta s.t.: alpha <= beta or beta <= alpha in Gamma
// - no constraint about alpha in Gamma means:
//   - there is no beta s.t.: alpha <= beta or beta <= alpha in Gamma
//
// Rules to implement (note that each point may be for several rules - for instance,  a rule about loans requires a rule for shared loans and a rule for mut loans):
// - base case: $tack.r Gamma, Omega arrow.r.triple Gamma, Omega$
// - transitivity of reorg
// - end borrow:
//   - rule for mut borrows:
//     - can end mut_borrow alpha tau0 tau1 if: tau1 <= tau0
//     - borrow not inside a shared borrow or a shared loan
//   - rule for shared borrows: can end if not inside a shared borrow or a shared loan
// - end lifetime alpha:
//   - no borrow exists for this lifetime (no shared_borrow alpha tau, no mut_borrow alpha (tau0, tau1))
//   - alpha in Gamma
//   - there is no beta <> alpha s.t.: Gamma |- beta <= alpha
//   - can update Gamma to (Gamma \ {alpha}) union {alpha^tombstone}
// - end loan for lifetime alpha:
//   Omega[pi] = loan alpha tau
//   Gamma |- alpha^tombstone
//   ------------------------
//   |- Gamma, Omega => Gamma, Omega[pi] := bottom
// - substitute lifetime(s):
//   Omega[pi] = borrow alpha
//   Gamma |- alpha = beta
//   ---------------------
//   Gamma, Omega => Gamma, Omega[pi] := borrow beta
//   (we need this rule for shared and mut borrows, and similar rules for loans)
// - introduce fresh lifetime:
//   alpha does not appear in Gamma
//   ------------------------------
//   |- Gamma, Omega => Gamma union {alpha}, Omega
// - clear dead lifetime (allows forgetting about useless, dead lifetimes):
//   - no constraint about alpha in Gamma
//   - alpha^tombstone in Gamma
//   |- Gamma, Omega => Gamma \ {alpha^tombstone}, Omega
// - add lifetime constraint:
//   beta or frozen(beta) in Gamma
//   -----------------------------
//   |- Gamma, Omega => Gamma U {alpha <= beta}, Omega
// - clear lifetime constraint (for redundant constraints):
//   Gamma |- alpha <= beta
//   ----------------------
//   Gamma U {alpha <= beta}, Omega => Gamma, Omega
// - subtype (subtype):
//   Omega[x] = pi
//   Gamma |- pi <= pi'
//   ------------------
//   Gamma, Omega => Gamma, Omega[x] := pi'
// - forget a shared loan inside a shared borrow (necessary for the shared/reserved borrow rules):
//   Omega[pi] = shared_borrow alpha tau
//   Omega[pi ++ pi'] = shared_loan alpha' tau'
//   -----------------------------------------------
//   Gamma, Omega => Gamma, Omega[pi ++ pi'] := tau'
//   (add a warning about this rule: we may need to add premises)

The reorganization judgement $#jreorg($Gamma$, $Omega$, $Gamma'$, $Omega'$)$ describes how the lifetime context and environment can be reorganized between evaluation steps. This is a non-deterministic relation: multiple reorganization steps may be applied in sequence.

We use the following auxiliary definitions:

$#pnot_inside_shared($Omega$, $pi$)$ means that path $pi$ does not appear inside a shared loan or a shared borrow:

*Definition ($#box[#raw("not_inside_shared")]$):* $#pnot_inside_shared($Omega$, $pi$) ::= forall pi', #pstrict_prefix($pi'$, $pi$) arrow.r.double Omega[pi'] eq.not #stshrb($dot$, $dot$) and Omega[pi'] eq.not #tshrl($dot$, $dot$)$.

$#pno_borrow_for($Omega$, $alpha$)$ means that there is no borrow for lifetime $alpha$ in environment $Omega$:

*Definition ($#box[#raw("no_borrow_for")]$):* $#pno_borrow_for($Omega$, $alpha$) ::= forall pi, Omega[pi] eq.not #stmutb($alpha$, $dot$) and Omega[pi] eq.not #stshrb($alpha$, $dot$) and Omega[pi] eq.not #tresb($alpha$, $dot$)$.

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
      $#jread($Omega$, $pi$, $#tresb($alpha$, $tau$)$)$,
      $Gamma tack.r alpha = beta$,
      $#jwrite($Omega$, $pi$, $#tresb($beta$, $tau$)$, $Omega'$)$,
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

