#import "../helpers.typ": *
#import "llbc.typ": *
#import "llbca.typ": *

#let pcons_anon_list(held, omega) = $#kw("consAnonList") (#held, #omega)$

= Path definitions and properties

*Definition (prefix):* $pi prec pi' <-> exists pi'', pi' = pi ++ pi''$

*Definition (disjoint paths)*: `disjoint pi pi' := not (pi prec pi') /\ not (pi' prec pi)`

Concatenation equalities between paths (pay attention: it's about paths, not places):
- `forall v_0 v_1 v_2 pi_0 pi_1, v_0[pi_0] = v_1 => v_1[pi_1] = v_2 => v_0[pi_0 ++ pi_1] = v_2`
- `forall v_0 v_2 pi_0 pi_1, v_0[pi_0 ++ pi_1] = v_2 =>
   exists v_1, v_0[pi_0] = v_1 /\ v_1[pi_1] = v_2`
- similar theorems for environments (`Omega[pi_0 ++ pi_1] = v => ...`)
- similar theorems about writing to values/environments

Injectivity of path read/write (for values and environments):
- `|- v[pi] = v' => |- v[pi] = v'' => v'' = v'`
- `|- Omega[pi] = v => |- Omega[pi] = v' => v' = v`
- same for write (the resulting value/environment is the same)

Write then read, disjoint paths:
- `|- Omega[pi] <- v = Omega' => disjoint pi pi' => |- Omega'[pi'] = Omega[pi]`
- `|- Omega[pi] <- v = Omega' =>
   (forall v', |- Omega'[pi ++ pi'] = v' => |- v[pi'] = v') /\
   (forall v', |- v[pi'] = v' => |- Omega'[pi ++ pi'] = v')`
- similar theorems for environments

= Warming up proofs:
- subtyping implies compatibility;
- BC shared subtyping is transitive;

- The simulation still relates each stored view to the concrete value from
  which it originated. `CoreSimInvariant` supplies the mutable and shared
  matching clauses, while `SharedSubtypeVT` itself is environment-free.
  In particular, `PlaceProj-Deref-MutableBorrow-DerefCapa` compares the
  requested lifetime directly with the borrow's $alpha_0$, and
  `PlaceProj-Deref-SharedBorrow` looks up the matching shared loan by $ell$ in
  $Omega$ and continues evaluation through its value, composing the stored
  $P_b$ with the further projection.

- copy: mask and subtyping. `Copy-SharedBorrow` uses $alpha_0$ and $tau_0$
  directly and creates a fresh snapshot
  $#avsb($ell$, $P$, $beta$, $tau'$, $beta$, $tau'$)$.

- Compatible updates preserve compatibility:
  `v_0 ~ v_1 => v_0[pi] = v' => v'' ~ v' => v_0[pi] <- v'' = v'_0 => v'_0 ~ v_1`.
- Similar value-subtyping update lemmas hold in both directions; neither
  statement requires an environment parameter in the value-subtyping
  judgement.

= Typing + subtyping

If $v$ has type $tau$ and $tau <= tau'$ then $v$ has type $tau'$.

= Forward simulation between LLBC^$alpha$ and BC

== Invariant

#let pctxwf(gamma) = $#kw("LftCtxWf") (#gamma)$
#let pvalid_lft(gamma, alpha) = $#kw("ValidLifetime") (#gamma, #alpha)$
#let prelated_mutb(gamma, alpha_l0, alpha_l, tau_f,
    alpha_b0, alpha_b, tau_p) = $#kw("relatedMutb") (
  #gamma, #alpha_l0, #alpha_l, #tau_f,
  #alpha_b0, #alpha_b, #tau_p)$
#let phas_type(gamma, v, tau) = jtypev(gamma, v, tau)
#let pshared_type(gamma, v, tau) = jshared_type(gamma, v, tau)
#let pall_valid_v(gamma, v) = $#kw("AllValidLifetimesV") (#gamma, #v)$
#let pall_valid_e(gamma, omega) = $#kw("AllValidLifetimesE") (#gamma, #omega)$
#let pwell_formed(gamma, v) = $#kw("WellFormed") (#gamma, #v)$
#let pmut_links(gamma, omega) = $#kw("MutLinks") (#gamma, #omega)$
#let pmut_unique(omega) = $#kw("MutUnique") (#omega)$
#let pshared_links(gamma, omega) = $#kw("SharedLinks") (#gamma, #omega)$
#let pshared_loan_unique(omega) = $#kw("SharedLoanUnique") (#omega)$
#let pexposed_dead_mutb(gamma, omega) = $#kw("ExposedDeadMutBorrowForgettable") (#gamma, #omega)$
#let pborrow_dep(omega, l, l2) = $#omega tack.r #l arrow.l.tail #l2$
#let pborrow_acyclic(omega) = $#kw("BorrowAcyclic") (#omega)$
#let panon_droppable(gamma, omega) = $#kw("AnonDroppable") (#gamma, #omega)$
#let pcore_sim_invariant(gamma, held, omega) = $#kw("CoreSimInvariant") (#gamma, #held, #omega)$
#let psim_invariant(gamma, held, omega) = $#kw("SimInvariant") (#gamma, #held, #omega)$
#let pcons_anon(v, omega) = $#kw("consAnon") (#v, #omega)$

The environment-independent value-to-type relations are the canonical judgements
from `llbca.typ`:

$
  #phas_type($Gamma$, $v$, $tau$)
  &::= exists tau',
    #jtobc($v$, $tau'$)
    and Gamma tack.r tau' <= tau, \\
  #pshared_type($Gamma$, $v$, $tau$)
  &::= #jshared_type($Gamma$, $v$, $tau$).
$

*Definition (well-formed lifetime context).*

$
  #pctxwf($Gamma$)
  &::= Gamma."frozen" subset.eq Gamma."live" \\
  &quad and forall alpha beta,
    (Gamma tack.r alpha) arrow.r.double
    (Gamma tack.r alpha <= beta) arrow.r.double
    (Gamma tack.r beta).
$

*Definition (killed lifetime context).*

$
  Gamma."kill"(emptyset) &::= Gamma, \
  Gamma."kill"(alpha)
  &::= (Gamma without {alpha}) union {#ldead($alpha$)}.
$
The set-valued form $Gamma."kill"(Alpha)$ kills every lifetime in $Alpha$ and
retains the lifetime constraints during the operational ending phase.
Constraints mentioning $Alpha$ are removed only when constructing the final
context $Gamma'$.

*Definition (valid optional lifetime).*

$
  #pvalid_lft($Gamma$, $emptyset$) &::= top, \\
  #pvalid_lft($Gamma$, $alpha$) &::= Gamma tack.r alpha.
$
Thus `none` is valid, while `some α` requires $alpha in Gamma."live"$.

*Definition (matching mutable loan and borrow).* The two values agree on the
immutable initial lifetime. The loan may expose a longer current lifetime and
the borrow may expose a shorter optional lifetime.

$
  #prelated_mutb($Gamma$, $alpha_(l,0)$, $alpha_l$,
    $tau_f$, $alpha_(b,0)$, $alpha_b^?$, $tau_p$)
  &::= alpha_(l,0) = alpha_(b,0) \\
  &quad and (Gamma tack.r tau_p subtype tau_f).
$

*Definition (all valid lifetimes in an #llbca value).* Here $Gamma tack.r tau$
is BC's existing lifetime-validity judgement. Bottom annotations remain
opaque; a virtual bottom recurses into its retained value.

#block(width: 100%)[
  #set text(size: 8pt)
$
  #pall_valid_v($Gamma$, $v_"lit"$) &::= top \
  #pall_valid_v($Gamma$, $x$) &::= top \
  #pall_valid_v($Gamma$, $(#ov($v_i$))$)
    &::= forall i, #pall_valid_v($Gamma$, $v_i$) \
  #pall_valid_v($Gamma$,
      $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
    &::= (Gamma tack.r alpha_0) and (Gamma tack.r alpha)
      and (Gamma tack.r tau_f)
      and (forall tau_i in tau_s, Gamma tack.r tau_i) \
  #pall_valid_v($Gamma$,
      $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
    &::= (Gamma tack.r alpha_0)
      and #pvalid_lft($Gamma$, $alpha^?$)
      and (Gamma tack.r tau_p)
      and #pall_valid_v($Gamma$, $v_c$) \
  #pall_valid_v($Gamma$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$)
    &::= #pvalid_lft($Gamma$, $alpha^?$)
      and (Gamma tack.r tau_p) and (Gamma tack.r tau_c) \
  #pall_valid_v($Gamma$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#psome($v$)$)$)
    &::= #pvalid_lft($Gamma$, $alpha^?$)
      and (Gamma tack.r tau_p) and (Gamma tack.r tau_c)
      and #pall_valid_v($Gamma$, $v$) \
  #pall_valid_v($Gamma$,
      $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    &::= (Gamma tack.r alpha_0)
      and (Gamma tack.r alpha)
      and #pall_valid_v($Gamma$, $v$)
      and (Gamma tack.r tau_f)
      and (forall tau_i in tau_s, Gamma tack.r tau_i) \
  #pall_valid_v($Gamma$, $#avfml($alpha^?$, $v$)$)
    &::= #pvalid_lft($Gamma$, $alpha^?$)
      and #pall_valid_v($Gamma$, $v$) \
  #pall_valid_v($Gamma$, $#avsl($ell$, $alpha^?$, $v$)$)
    &::= #pvalid_lft($Gamma$, $alpha^?$)
      and #pall_valid_v($Gamma$, $v$) \
  #pall_valid_v($Gamma$,
      $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    &::= (Gamma tack.r alpha_0)
      and #pvalid_lft($Gamma$, $alpha^?$)
      and (Gamma tack.r tau_0) and (Gamma tack.r tau) \
  #pall_valid_v($Gamma$,
      $#avdsb($alpha^?$, $tau$, $#pnone$)$)
    &::= #pvalid_lft($Gamma$, $alpha^?$) and (Gamma tack.r tau) \
  #pall_valid_v($Gamma$,
      $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$)
    &::= #pvalid_lft($Gamma$, $alpha^?$)
      and (Gamma tack.r tau) and #pall_valid_v($Gamma$, $v$) \
  #pall_valid_v($Gamma$, $#avbox($v$)$)
    &::= #pall_valid_v($Gamma$, $v$) \
  #pall_valid_v($Gamma$, $#avcons($(#ov($v_f$))$)$)
    &::= forall f, #pall_valid_v($Gamma$, $v_f$) \
  #pall_valid_v($Gamma$, $#avrl($ell$, $v$)$)
    &::= #pall_valid_v($Gamma$, $v$) \
  #pall_valid_v($Gamma$, $#avrb($ell$)$) &::= top \
  #pall_valid_v($Gamma$, $#avbot($#pnone$, $tau$)$) &::= top \
  #pall_valid_v($Gamma$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #pall_valid_v($Gamma$, $v$).
$
]

*Definition (all valid lifetimes in an environment).*

$
  #pall_valid_e($Gamma$, $Omega$)
  &::= forall b v,
    ((b, v) in Omega."bindings") arrow.r.double
    #pall_valid_v($Gamma$, $v$).
$

*Definition (well-formed #llbca value).* This environment-independent predicate
collects the local consistency obligations formerly split between value typing,
mutable-loan contracts, and VML contracts.

#block(width: 100%)[
  #set text(size: 8pt)
$
  #pwell_formed($Gamma$, $v_"lit"$) &::= top \
  #pwell_formed($Gamma$, $x$) &::= top \
  #pwell_formed($Gamma$, $(#ov($v_i$))$)
    &::= forall i, #pwell_formed($Gamma$, $v_i$) \
  #pwell_formed($Gamma$,
      $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
    &::= (Gamma tack.r alpha_0 <= alpha)
      and #psubtype_sequence($Gamma$, $tau_f$, $tau_s$) \
  #pwell_formed($Gamma$,
      $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
    &::= (Gamma tack.r alpha^? <= alpha_0)
      and (exists tau_c,
        #jtobc($v_c$, $tau_c$) and #jcompat($tau_c$, $tau_p$))
      and #pwell_formed($Gamma$, $v_c$) \
  #pwell_formed($Gamma$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$)
    &::= #jcompat($tau_p$, $tau_c$)
      and (Gamma tack.r #ldead($alpha^?$)) \
  #pwell_formed($Gamma$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#psome($v$)$)$)
    &::= #jcompat($tau_p$, $tau_c$)
      and (Gamma tack.r #ldead($alpha^?$))
      and (v ~ #tmutb($alpha^?$, $tau_p$, $tau_c$))
      and #jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v$)
      and #pwell_formed($Gamma$, $v$) \
  #pwell_formed($Gamma$,
      $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    &::= #pwell_formed($Gamma$, $v$)
      and (Gamma tack.r alpha_0 <= alpha)
      and #phas_type($Gamma."kill"(alpha_0)$, $v$, $tau_f$)
      and #psubtype_sequence($Gamma$, $tau_f$, $tau_s$)
      and #jforgetv($Gamma$, $alpha_0$, $#kw("true")$, $v$) \
  #pwell_formed($Gamma$, $#avfml($alpha^?$, $v$)$)
    &::= #pwell_formed($Gamma$, $v$) \
  #pwell_formed($Gamma$, $#avsl($ell$, $alpha^?$, $v$)$)
    &::= #pwell_formed($Gamma$, $v$) \
  #pwell_formed($Gamma$,
      $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    &::= (Gamma tack.r alpha^? <= alpha_0)
      and (Gamma tack.r tau_0 <=^& tau) \
  #pwell_formed($Gamma$,
      $#avdsb($alpha^?$, $tau$, $#pnone$)$)
    &::= Gamma tack.r #ldead($alpha^?$) \
  #pwell_formed($Gamma$,
      $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$)
    &::= (Gamma tack.r #ldead($alpha^?$))
      and (v ~ #tshrb($alpha^?$, $tau$))
      and #jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v$)
      and #pwell_formed($Gamma$, $v$) \
  #pwell_formed($Gamma$, $#avbox($v$)$)
    &::= #pwell_formed($Gamma$, $v$) \
  #pwell_formed($Gamma$, $#avcons($(#ov($v_f$))$)$)
    &::= forall f, #pwell_formed($Gamma$, $v_f$) \
  #pwell_formed($Gamma$, $#avrl($ell$, $v$)$)
    &::= #pwell_formed($Gamma$, $v$) \
  #pwell_formed($Gamma$, $#avrb($ell$)$) &::= top \
  #pwell_formed($Gamma$, $#avbot($#pnone$, $tau$)$) &::= top \
  #pwell_formed($Gamma$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v$)
      and (exists tau_v,
        #jtobc($v$, $tau_v$) and #jcompat($tau_v$, $tau$))
      and #pwell_formed($Gamma$, $v$).
$
]

*Definition (mutable loan/borrow links).*

$
  #pmut_links($Gamma$, $Omega$) &::= \\
  & (forall pi_l ell alpha_(l,0) alpha_l tau_f tau_s,
      #jread($Omega$, $pi_l$,
        $#avml($ell$, $alpha_(l,0)$, $alpha_l$, $tau_f$, $tau_s$)$)
      arrow.r.double \\
  & quad exists pi_b alpha_(b,0) alpha_b^? tau_p v_c,
      #jread($Omega$, $pi_b$,
        $#avmb($ell$, $alpha_(b,0)$, $alpha_b^?$, $tau_p$, $v_c$)$)
      and #kw("disjoint") (pi_l, pi_b)
      and #prelated_mutb($Gamma$, $alpha_(l,0)$, $alpha_l$,
        $tau_f$, $alpha_(b,0)$, $alpha_b^?$, $tau_p$)) \\
  & and (forall pi_b ell alpha_(b,0) alpha_b^? tau_p v_c,
      #jread($Omega$, $pi_b$,
        $#avmb($ell$, $alpha_(b,0)$, $alpha_b^?$, $tau_p$, $v_c$)$)
      arrow.r.double \\
  & quad exists pi_l alpha_(l,0) alpha_l tau_f tau_s,
      #jread($Omega$, $pi_l$,
        $#avml($ell$, $alpha_(l,0)$, $alpha_l$, $tau_f$, $tau_s$)$)
      and #kw("disjoint") (pi_l, pi_b)
      and #prelated_mutb($Gamma$, $alpha_(l,0)$, $alpha_l$,
        $tau_f$, $alpha_(b,0)$, $alpha_b^?$, $tau_p$)).
$

*Definition (mutable loan/borrow uniqueness).*

$
  #pmut_unique($Omega$) &::= \\
  & (forall pi pi' ell alpha_0 alpha alpha'_0 alpha'
      tau_f tau_s tau'_f tau'_s,
      #jread($Omega$, $pi$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
      arrow.r.double
      #jread($Omega$, $pi'$,
        $#avml($ell$, $alpha'_0$, $alpha'$, $tau'_f$, $tau'_s$)$)
      arrow.r.double pi' = pi) \\
  & and (forall pi pi' ell alpha_0 alpha^? alpha'_0 alpha'^?
      tau_p tau'_p v_c v'_c,
      #jread($Omega$, $pi$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
      arrow.r.double
      #jread($Omega$, $pi'$,
        $#avmb($ell$, $alpha'_0$, $alpha'^?$, $tau'_p$, $v'_c$)$)
      arrow.r.double pi' = pi).
$

*Definition (shared-loan uniqueness).* Shared borrows are intentionally not
unique.

$
  #pshared_loan_unique($Omega$)
  &::= forall pi pi' ell alpha^? alpha'^? v v',
    #jread($Omega$, $pi$, $#avsl($ell$, $alpha^?$, $v$)$)
    arrow.r.double
    #jread($Omega$, $pi'$, $#avsl($ell$, $alpha'^?$, $v'$)$)
    arrow.r.double pi' = pi.
$

*Definition (shared borrow/loan links).* The matching clauses read the two
reachable values; `PlaceProj-Deref-SharedBorrow` itself is once again indexed
by $Omega$ and performs the loan lookup directly.

$
  #pshared_links($Gamma$, $Omega$)
  &::= forall pi_b ell P alpha_0 tau_0 alpha_b^? tau,
    #jread($Omega$, $pi_b$,
      $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha_b^?$, $tau$)$)
    arrow.r.double \\
  &quad exists pi_l pi' alpha_l^? v_l v',
    #jread($Omega$, $pi_l$, $#avsl($ell$, $alpha_l^?$, $v_l$)$)
    and #kw("disjoint") (pi_l, pi_b) \\
  &quad and (Gamma tack.r alpha_0 <= alpha_l^?) \\
  &quad and #jplaceval($Gamma$, $Omega$, $pi_l pconcat [ploan]$, $v_l$, $P$,
      $#kderef($alpha_0$)$, $v'$, $pi'$) \\
  &quad and #pshared_type($Gamma$, $v'$, $tau_0$).
$

*Definition (remembered forgettability of exposed ended mutable borrows).*
Operational borrow ending creates either an MB with empty current lifetime
(when its fixed lifetime survives) or a payload-free DMB with empty lifetime
(when the fixed lifetime dies). The ending invariant retains evidence that
every such wrapper was legal to end, including occurrences below shared
loans. A DMB created by subtype transport has a hidden payload instead; its
well-formedness stores the payload's forgettability directly.

$
  #pexposed_dead_mutb($Gamma$, $Omega$)
  &::= \\
  &quad (forall pi ell alpha_0 tau_p v_c,
    #jread($Omega$, $pi$,
      $#avmb($ell$, $alpha_0$, $emptyset$, $tau_p$, $v_c$)$)
    arrow.r.double
    #jforgetv($Gamma$, $emptyset$, $#kw("false")$,
      $#avmb($ell$, $alpha_0$, $emptyset$, $tau_p$, $v_c$)$)) \\
  &quad and (forall pi alpha^? tau_p tau_c,
    #jread($Omega$, $pi$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$)
    arrow.r.double
    #jforgetv($Gamma$, $emptyset$, $#kw("false")$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$)).
$

*Definition (mutable-borrow dependency).* We retain the existing acyclicity
condition for active, identifier-bearing mutable loans and borrows. Dead
constructors have no identifier and therefore add no graph node.

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [BorrowDep-Trans],
      $#pborrow_dep($Omega$, $ell$, $ell_0$)
        quad #pborrow_dep($Omega$, $ell_0$, $ell'$)$,
      $#pborrow_dep($Omega$, $ell$, $ell'$)$,
    ) $,
    $ #nrule(
      name: [BorrowDep-MutBorrow],
      $#jread($Omega$, $pi$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$)$)$,
      $(exists Q alpha'_0 alpha' tau'_f tau'_s,
          #jreadty($v$, $Q$,
            $#avml($ell'$, $alpha'_0$, $alpha'$,
              $tau'_f$, $tau'_s$)$))
        quad or (exists Q beta_0 beta^? tau'_p v'_c,
          #jreadty($v$, $Q$,
            $#avmb($ell'$, $beta_0$, $beta^?$, $tau'_p$, $v'_c$)$))$,
      $#pborrow_dep($Omega$, $ell$, $ell'$)$,
    ) $,
  ),
)

$
  #pborrow_acyclic($Omega$)
  &::= forall ell,
    (ell in #loansOf($Omega$)) arrow.r.double
    not #pborrow_dep($Omega$, $ell$, $ell$).
$

*Definition (anonymous droppability).*

$
  #panon_droppable($Gamma$, $Omega$)
  &::= forall b v,
    (((b, v) in Omega."bindings") and b = #kw("anon"))
    arrow.r.double
    #jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v$).
$

Finally, prefix held operand values as anonymous bindings:

$
  #pcons_anon_list($[]$, $Omega$) &::= Omega, \\
  #pcons_anon_list($v :: H$, $Omega$)
    &::= #pcons_anon($v$, $#pcons_anon_list($H$, $Omega$)$).
$

Let
$Xi = #pcons_anon_list($H$, $Omega$)$. Then:

$
  #pcore_sim_invariant($Gamma$, $H$, $Omega$)
  &::= #pctxwf($Gamma$) \\
  &quad and (forall b v,
    ((b, v) in Xi."bindings") arrow.r.double
    #pwell_formed($Gamma$, $v$)) \\
  &quad and #pall_valid_e($Gamma$, $Xi$) \\
  &quad and #pmut_links($Gamma$, $Xi$) \\
  &quad and #pmut_unique($Xi$) \\
  &quad and #pshared_loan_unique($Xi$) \\
  &quad and #pshared_links($Gamma$, $Xi$) \\
  &quad and #pexposed_dead_mutb($Gamma$, $Xi$) \\
  &quad and #panon_droppable($Gamma$, $Omega$), \\
  #psim_invariant($Gamma$, $H$, $Omega$)
  &::= #pcore_sim_invariant($Gamma$, $H$, $Omega$)
    and #pborrow_acyclic($Xi$).
$

Canonical #llbca forgettability and the stored initial/shared views provide
the obligations needed by the non-reorganization simulation, without any
environment-indexed typing or forgettability judgement. In particular,
`ToBc-FakeMutableLoan` preserves the fake mutable loan's tracked optional
lifetime, so BC `Forgettable-MutableLoan` supplies the same
`inside`/deadness gate required by #llbca
`Forgettable-FakeMutableLoan`.

*Theorem (shared-view link for reachable values).* If
$#pcore_sim_invariant($Gamma$, $H$, $Omega$)$ and
$#jread($#pcons_anon_list($H$, $Omega$)$, $pi$, $v$)$, then every stored
shared view in $v$ satisfies its corresponding clause above. Consequently:

$
  #jshared_type($Gamma$, $v$, $tau$)
  arrow.r.double #jcompat($v."toBC"$, $tau$)
$
whenever the outer BC constructor selected by the shared view is live; dead
constructors carry no separate initial view and use their retained current
data directly.

== Reorganization simulation

The target forward-simulation statement is:

*Theorem (simulation between #llbca and BC reorganization).*

$
  #psim_invariant($Gamma$, $[]$, $Omega_l$)
  quad Omega_r = Omega_l."toBC"
  quad #jreorg($Gamma$, $Omega_r$, $Gamma'$, $Omega'_r$)
$

implies that there exists $Omega'_l$ such that:

$
  #jreorg($Gamma$, $Omega_l$, $Gamma'$, $Omega'_l$)
  quad Omega'_r = Omega'_l."toBC"
  quad #psim_invariant($Gamma'$, $[]$, $Omega'_l$).
$

Equivalently, the Lean interface to mechanize is:

```lean
Env.SimInvariant Gamma [] Omega_l ->
Omega_r = Omega_l.toBC ->
BC.Reorg Gamma Omega_r Gamma' Omega'_r ->
exists Omega'_l,
  LLBCA.Reorg Gamma Omega_l Gamma' Omega'_l /\
  Env.SimInvariant Gamma' [] Omega'_l /\
  Omega'_l.toBC = Omega'_r
```

The non-lifetime-ending rules follow directly from their BC counterparts:
reflexivity and transitivity are structural; environment subtyping uses
#llbca retarget completeness; fresh lifetimes and lifetime constraints do not
change the environment.

The `Reorg-EndLifetimes` case is proved by constructing an auxiliary
$#jreorgend($Gamma_d$, $Alpha$, $Omega_l$, $Omega'_l$)$ derivation, where
$Gamma_d = (Gamma without Alpha) union #ldeadset($Alpha$)$. The induction
measure is the total number of value-level lifetime fields belonging to
$Alpha$. It recurses through hidden values and counts the current/fixed
lifetimes carried by loans and borrows, including retained DMB/DSB lifetimes.
The measure-guided construction selects rules at nonempty pending fields, so
each chosen step clears or removes at least one counted occurrence.

Ordinary `EnvWf` cannot be the intermediate induction invariant: after
$Gamma_d$ marks $Alpha$ dead, the environment temporarily still contains
values carrying those lifetimes, so its all-live clause is intentionally
false. The proof instead uses a direct ending-aware invariant over the single
current operational environment.

The invariant contains:

- ending-aware well-formedness, mutable promises,
  shared-view facts, VML linking and future typing,
  virtual-bottom ending forgettability, and ending-aware anonymous
  droppability;
- ending-aware remembered forgettability for every readable payload-free DMB,
  including nested occurrences;
- uniqueness, matching paths, and the acyclic mutable-borrow dependency
  invariant;
- every value lifetime is either live in $Gamma_d$ or belongs to $Alpha$ and
  is pending elimination;
- preservation of the same fixed BC target
  $#jend($Alpha$, $Omega_"step"."toBC"$, $Omega'_r$)$ at every operational
  step.

The ending-aware typing predicate is:

$
  #kw("EndingHasType") (Gamma, Alpha, v, tau)
  &::= exists tau_v tau'_v tau',
    #jtobc($v$, $tau_v$)
    and #jend($Alpha$, $tau_v$, $tau'_v$)
    and #jend($Alpha$, $tau$, $tau'$)
    and Gamma tack.r tau'_v subtype tau'.
$

The ending-phase VML contracts are:

$
  #kw("EndingVmlTyped") (Gamma, Alpha, Omega)
  &::= forall pi alpha_0 alpha v tau_f tau_s,
    #jread($Omega$, $pi$,
      $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    arrow.r.double
    (Gamma tack.r alpha_0 <= alpha)
    and #kw("EndingHasType") (
      Gamma."kill"(alpha_0), Alpha, v, tau_f)
    and #psubtype_sequence($Gamma$, $tau_f$, $tau_s$).
$

Ordinary value well-formedness initializes this predicate: its
$#phas_type($Gamma."kill"(alpha_0)$, $v$, $tau_f$)$ clause supplies the
future witness, and its subtype-sequence clause supplies every stored future
snapshot in $Gamma$. The ending rules retain the corresponding shared
observations explicitly.
The new ending rules do not use a VML as the top-level replacement for an ML;
when a matching ML or an existing VML is removed, `subtypedValSequence` constructs the
final hidden value stored in an FML. Ordinary subtyping steps inside that
hidden value remain unrestricted.

The relaxed invariant carries ending-aware forgettability and
coordinated ended endpoints for the mutable-loan/borrow and VML contracts.
These predicates are proof invariants, not additional operational rule
packages.

The ending-aware shared-view predicate is:

$
  #kw("EndingSharedSubtypeVT") (Gamma, Alpha, v, tau)
  &::= exists v' tau',
    #jend($Alpha$, $v$, $v'$)
    and #jend($Alpha$, $tau$, $tau'$)
    and #jshared_type($Gamma$, $v'$, $tau'$).
$

The value and BC-type endpoints are chosen together and aligned at terminal
cleanup by endpoint equivalence and transport.

The ending-aware BC-type compatibility predicate is:

$
  #kw("EndingCompat") (Alpha, tau_0, tau_1)
  &::= exists tau'_0 tau'_1,
    #jend($Alpha$, $tau_0$, $tau'_0$)
    and #jend($Alpha$, $tau_1$, $tau'_1$)
    and #jcompat($tau'_0$, $tau'_1$).
$

For a value and a BC type, use:

$
  #kw("EndingCompatible") (Alpha, v, tau)
  &::= exists tau_v,
    #jtobc($v$, $tau_v$)
    and #kw("EndingCompat") (Alpha, tau_v, tau).
$

The ending-aware forgettability predicate is:

$
  #kw("EndingForgettable") (Gamma, Alpha, alpha^?, v)
  &::= exists tau_v tau'_v,
    #jtobc($v$, $tau_v$)
    and #jend($Alpha$, $tau_v$, $tau'_v$)
    and #jforget($Gamma$, $alpha^?$, $tau'_v$).
$

The environment-level ending droppability fields are:

$
  #kw("VirtualBottomEndingForgettable") (Gamma, Alpha, Omega)
  &::= forall pi v tau,
    #jread($Omega$, $pi$, $#avbot($#psome($v$)$, $tau$)$)
    arrow.r.double
    #kw("EndingForgettable") (Gamma, Alpha, emptyset, v), \
  #kw("EndingAnonDroppable") (Gamma, Alpha, Omega)
  &::= forall b v,
    (((b, v) in Omega."bindings") and b = #kw("anon"))
    arrow.r.double
    #kw("EndingForgettable") (Gamma, Alpha, emptyset, v).
$

The ending loop also retains the corresponding ending-aware certificate for
every readable payload-free DMB. `ReorgEnd-MutableBorrow-Kill` initializes
this field from `all_endable`; ordinary ending steps preserve it, and the
terminal structural pass converts it into
`ExposedDeadMutBorrowForgettable` in the final context.

Ordinary BC forgettability is not stable under out-of-order lifetime ending:
ending a lifetime that occurs only in a nested mutable-borrow promise may
replace that promise by bottom and invalidate an enclosing contravariant
promise comparison. Strengthening BC `Forgettable-MutableBorrow` with a
recursive promise premise is not suitable: it breaks backward preservation of
forgettability through ordinary subtyping.

The simulation instead reuses the canonical, environment-independent #llbca
`Subtype` ($#jsubv$), `HasType` ($#phas_type$), `SharedSubtypeVT`
($#pshared_type$), and `Forgettable` ($#jforgetv$) judgements directly, as
defined in `llbca.typ`. None of these judgements looks up a matching loan in
$Omega$, so no separate environment-indexed relation is needed for the
current-value retarget performed while ending a mutable borrow.

For a mutable loan
$#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$, define:

$
  #kw("Restorable") (Gamma, Lambda, alpha, v, tau_f, tau_s)
  &::= #jforgetv($Gamma$, $alpha$, $#kw("true")$, $v$)
    and exists v_r,
    #jsubv($Gamma$, $Lambda$, $v$, $v_r$)
    and #phas_type($Gamma."kill"(alpha)$, $v_r$, $tau_f$)
    and #psubtype_sequence(
      $Gamma."kill"(alpha)$, $tau_f$, $tau_s$).
$

The same $v_r$ satisfies the base future contract, while the subtype sequence
records every subsequent future snapshot. Existing shared observations are
transported separately along the explicit value-subtyping derivation. This
certificate is constructed for a selected mutable-ending step; it is not
stored recursively at every mutable borrow in the global invariant.

This certificate does not imply exact `ToBC v_r τ_f`, nor does it need to.
The persistent value well-formedness contract is therefore
$#phas_type($Gamma."kill"(alpha_0)$, $v$, $tau_f$)$ together with
$#psubtype_sequence($Gamma$, $tau_f$, $tau_s$)$. The ending rules consume
these stored views through `subtypedValSequence`.

Canonical `Forgettable-MutableBorrow` already carries exactly the certificate
this step needs: for $#avmb($ell$, $beta_0$, $beta^?$, $tau_p$, $v_c$)$, the
rule requires $#jtypev($Gamma."kill"(beta^?)$, $v_c$, $tau_p$)$ and
$#jforgetv($Gamma$, $beta^?$, $#kw("true")$, $v_c$)$. Composing the promise
typing with `relatedMutb`'s $tau_p <= tau_f$ initializes
the retargeting construction in the killed context, and the recursive
forgettability premise directly supplies $#kw("Restorable")$'s first
conjunct.

For scheduled borrows, `all_endable` supplies forgettability of the whole
mutable borrow in $Gamma_d$, again via canonical `Forgettable-MutableBorrow`:
current-to-promise typing and recursive forgettability of the current value.

Value typing, restoration, and forgettability are proved simultaneously
monotone and stable under lifetime ending; their BC-type premises use
ordinary `Subtype` and `Forgettable` throughout, with no separate pure-BC
relation.

When a mutable borrow whose fixed lifetime is dead is selected for ending,
the matching ML contract and its stored future sequence construct the final
hidden value placed in the replacement FML. The borrow itself becomes an
exact DMB with lifetime $emptyset$.

The ordinary contravariant promise premise of `Subtype-MutableBorrow`,
$tau'_p <= tau_p$, is essential to this completeness argument. For a
reachable source borrow, `relatedMutb` supplies $tau_p <= tau_f$,
so every retargeted promise remains below the matching loan's future.
Ordinary BC subtyping recursively checks nested mutable-borrow promises;
compatibility does not. This supplies the
type-level current-to-future chain used by `Forgettable-MutableBorrow`.
Preservation of `MutLinks` separately supplies matching loans for nested
concrete mutable borrows where the ending invariant needs them.

The current invariant uses canonical anonymous and virtual-bottom
forgettability, and ending initialization converts those certificates to
`EndingForgettable` witnesses.

The mutable ending rules consume canonical LLBC^$alpha$ `subtypedValSequence` directly.
It records the value-subtyping chain and exact `ToBc` image at every stored
future snapshot.

Before ending starts, the ordinary invariant retains canonical virtual-bottom
and anonymous forgettability because the BC subtype prepass still constructs
canonical LLBC^$alpha$ `Subtype` derivations. Ending initialization converts
these certificates to ending-aware forgettability. The ending loop preserves
the selected ended endpoints, so terminal cleanup can recover ordinary
droppability directly.

`EndingWellTyped` mirrors ordinary value well-formedness structurally.
For a mutable borrow whose lifetime is outside $Alpha$, its rule replaces
current-value typing by `EndingHasType` and current/promise compatibility by
`EndingCompat`. A mutable borrow whose lifetime belongs to $Alpha$ instead
carries its matching mutable loan together with
$#phas_type($Gamma."kill"(alpha)$, $v_c$, $tau_f$)$, where `alpha` and
`tau_f` are the matching loan's current lifetime and future type. This is the
same certificate stored by `EndingLoopInvariant.promise`; it is derivable
from mutable matching and `all_endable` even when ordinary promise typing is
not available beneath a shared observation. Such a borrow must be eliminated
before terminal cleanup. The virtual-bottom rule uses ending forgettability,
ending compatibility, and recursively `EndingWellTyped` for the payload. The
mutable-borrow current value is also recursively `EndingWellTyped`. All other
constructors remain structural.

Consequently the complete lifetime-ending simulation constructs
$#jreorgend($Gamma_d$, $Alpha$, $Omega$, $Omega_e$)$ and then applies the
structural environment lifetime-ending map from $Omega_e$ to $Omega'$.
The operational phase removes or retargets all operational occurrences of
lifetimes in $Alpha$, and the structural phase establishes the exact BC
target.

The individual rules deliberately impose no outer-before-inner ordering.
Ending may temporarily break ordinary matching clauses, which is why the
relaxed invariant distinguishes scheduled $Alpha$-components from surviving
components. Active borrows are preserved exactly: a surviving fixed lifetime
produces an empty-current-lifetime MB/SB, while a dead fixed lifetime produces
an exact DMB/DSB. Shared loans likewise remain as `SL ℓ ∅ v`.

The existence of a next step is then argued as follows.

- A DMB or DSB retaining a nonempty lifetime in $Alpha$ uses
  `ReorgEnd-DeadMutableBorrow` or `ReorgEnd-DeadSharedBorrow`, respectively,
  replacing that lifetime by $emptyset$ and strictly decreasing the measure.
- Any shared loan whose lifetime is dead satisfies
  `ReorgEnd-SharedLoan`, replacing its lifetime by $emptyset$.
- A mutable borrow with a live fixed lifetime uses
  `ReorgEnd-MutableBorrow-Keep`, replacing its current lifetime by
  $emptyset$.
- A mutable borrow with a dead fixed lifetime uses
  `ReorgEnd-MutableBorrow-Kill`. The borrow becomes an exact DMB; `subtypedValSequence`
  follows the matching ML's stored future views and replaces that ML by an
  FML whose lifetime is retained exactly when it is live.
- A VML with a dead fixed lifetime uses `ReorgEnd-VirtualMutLoan`.
  `subtypedValSequence` follows its stored future views and produces an FML, retaining
  the current lifetime exactly when it is live.
- An FML with a nonempty lifetime in $Alpha$ uses
  `ReorgEnd-FakeMutableLoan`, replacing that lifetime by $emptyset$ and
  strictly decreasing the measure. An $#avfml($emptyset$, $v$)$ already
  contributes no pending lifetime and needs no such step.
- A shared borrow with a live fixed lifetime uses
  `ReorgEnd-SharedBorrow-Keep`, replacing its current lifetime by
  $emptyset$; with a dead fixed lifetime it uses
  `ReorgEnd-SharedBorrow-Kill` and becomes an exact DSB.

This is an existence proof for a chosen auxiliary sequence; it does not claim
that every possible `ReorgEnd` sequence preserves the relaxed invariant. In
particular, intermediate dangling shared borrows or loans are permitted only
when their lifetimes are in $Alpha$; forgettability supplies the obligations
for any affected outer structure that survives the completed phase.

For mutable borrows, the chosen sequence ends a leaf of the mutable dependency
graph first: if $ell$ is selected, there is no scheduled $ell'$ with
$ell arrow.l.tail ell'$. Finiteness and `BorrowAcyclic` guarantee such a leaf.
This prevents an enclosing mutable borrow from being ended before a nested
mutable borrow has restored its value to the matching loan position.

The mutable-only dependency relation is stable under the mutable-borrow
ending rules. Suppose the mutable loan $ell$ occurs inside the current value
of mutable borrow $k$. Before ending mutable borrow $ell$ there is an edge
$k arrow.l.tail ell$.
If the returned value contains a mutable component $ell'$, there was also an
edge $ell arrow.l.tail ell'$. Moving that value to the mutable-loan position
$ell$ therefore creates only the shortcut $k arrow.l.tail ell'$, which was
already present in the transitive closure. The node $ell$ itself is then
replaced by an identifier-free FML. Thus no new mutable cycle is introduced.
Acyclicity also excludes direct and mutual loan/borrow containment such as:

$
  #avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$,
    $#avml($ell'$, $alpha'_0$, $alpha'$, $tau'_f$, $tau'_s$)$)
  quad
  #avmb($ell'$, $beta_0$, $beta^?$, $tau'_p$,
    $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$).
$

Assignment preservation is non-trivial but compatible with this restricted
graph. Copy results contain no mutable loans or mutable borrows. For moved
assignment values, the existing `AssignmentSafe` shape argument gives a
strict decrease from the assigned value's shape to every mutable loan hidden
inside it. Existing dependency edges are non-increasing in the matching
mutable borrow/loan shape supplied by `EnvWf`. Consequently a newly created
edge cannot close an existing reverse dependency path. This is the key lemma
needed to compose acyclicity preservation with the already-proved core
assignment simulation.

“Shared loans are ignored” means that they are not dependency-graph nodes and
do not originate edges. The structural read in `BorrowDep-MutBorrow` may still
traverse through a shared loan inside a mutable borrow's current value; mutable
components below it are therefore detected, and the same shortcut argument
applies.

At every ending step, the invariant retains
$#jend($Alpha$, $Omega_"step"."toBC"$, $Omega'_r$)$. The Keep rules change
only current lifetimes to $emptyset$. The Kill rules produce DMB/DSB values
whose `ToBc` images are the corresponding empty-lifetime BC borrows. ML and
VML removal follows the complete stored future sequence and produces an FML
whose exact hidden value is the final `subtypedValSequence` witness.

Once $#pnolft($Alpha$, $Omega'_l$)$ holds, the terminal value-level ending
judgement cleans embedded BC-type fields other than intentionally opaque
bottom annotations, and recursively processes hidden DMB/DSB, FML, and
virtual-bottom values while retaining already-cleared wrapper lifetimes. Its
pointwise environment lift constructs $Omega''_l$ satisfying
$#jend($Alpha$, $Omega'_l$, $Omega''_l$)$ and
$Omega''_l."toBC" = Omega'_r$.

The ending invariant deliberately retains ending-aware, rather than ordinary,
anonymous and hidden-value droppability during the operational phase. The
terminal structural pass restores the ordinary invariant in the final
context.

Reserved loans and borrows occur in the paper grammar but are outside the
BC-convertible subset covered by the current Lean mechanization. Their
recursive `no_lifetime_for` and lifetime-ending clauses are included for
completeness;
the simulation theorem never encounters them.

For the VML ending rule, `subtypedValSequence` follows the base future and every stored
snapshot. The resulting FML retains $alpha$ when it is live and uses
$emptyset$ otherwise.

== Exact simulation

The conversion $Omega."toBC"$ discards anonymous bindings and converts the value of every named
binding. Typed-binder annotations are ignored. The simulation therefore does not track a separate
BC input environment: the BC execution starts directly from $Omega."toBC"$.

Intermediate operand results are held in a distinguished prefix. They are stored using anonymous
binders as an implementation device, but are not persistent anonymous values and need not be
droppable. Persistent anonymous values in the base environment must satisfy
$#jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v$)$.

*Operand simulation:*
```lean
simInv Gamma [] Omega ->
Gamma; Omega.toBC |- op down (tau, Omega'_r) ->
exists Omega' v,
  Gamma; Omega |- op down (v, Omega') /\
  simInv Gamma [v] Omega' /\
  |- v ~> tau /\
  Omega'.toBC = Omega'_r
```

The held-value generalization uses the same statement with an arbitrary held prefix $H$; tuple
evaluation extends it with the already-evaluated component.

*Rvalue simulation:* the same exact statement holds for rvalue evaluation.

*Assignment simulation:*
```lean
simInv Gamma [] Omega ->
Gamma; Omega.toBC |- s down (Gamma', Omega'_r) ->
exists Omega',
  Gamma; Omega |- s down (Gamma', Omega') /\
  simInv Gamma' [] Omega' /\
  Omega'.toBC = Omega'_r
```

The proof is decomposed by evaluation rule. Access and write correspondence are stated directly
against $Omega."toBC"$; no environment-subtyping relation is used.