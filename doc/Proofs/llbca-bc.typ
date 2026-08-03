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
- #llbca value-to-type shared subtyping composes with BC shared subtyping:

  $
    #jshared_type($Gamma$, $v$, $tau$)
      quad Gamma tack.r tau ssubtype tau'
      arrow.r.double #jshared_type($Gamma$, $v$, $tau'$).
  $

  The conclusion uses $v$ (not an unbound $v'$). No environment hypothesis is
  needed: live mutable/shared borrows and VMLs carry the initial lifetime/type
  views used by the corresponding rules, while dead mutable/shared borrows
  carry only the current data their rules need, with target lifetime
  $emptyset$.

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
#let prelated_mutb(gamma, alpha_l0, alpha_l, tau_and, tau_f,
    alpha_b0, alpha_b, tau_p, tau_c) = $#kw("relatedMutb") (
  #gamma, #alpha_l0, #alpha_l, #tau_and, #tau_f,
  #alpha_b0, #alpha_b, #tau_p, #tau_c)$
#let phas_type(gamma, v, tau) = jtypev(gamma, v, tau)
#let pshared_type(gamma, v, tau) = jshared_type(gamma, v, tau)
#let pall_valid_v(gamma, v) = $#kw("AllValidLifetimesV") (#gamma, #v)$
#let pall_valid_e(gamma, omega) = $#kw("AllValidLifetimesE") (#gamma, #omega)$
#let pwell_typed(gamma, v) = $#kw("WellTyped") (#gamma, #v)$
#let pmut_links(gamma, omega) = $#kw("MutLinks") (#gamma, #omega)$
#let pmut_unique(omega) = $#kw("MutUnique") (#omega)$
#let pshared_links(gamma, omega) = $#kw("SharedLinks") (#gamma, #omega)$
#let pshared_loan_unique(omega) = $#kw("SharedLoanUnique") (#omega)$
#let pml_invariant(gamma, omega) = $#kw("MutLoanInvariant") (#gamma, #omega)$
#let pvml_invariant(gamma, omega) = $#kw("VmlInvariant") (#gamma, #omega)$
#let pexposed_dead_mutb(gamma, omega) = $#kw("ExposedDeadMutBorrowForgettable") (#gamma, #omega)$
#let pborrow_dep(omega, l, l2) = $#omega tack.r #l arrow.l.tail #l2$
#let pborrow_acyclic(omega) = $#kw("BorrowAcyclic") (#omega)$
#let panon_droppable(gamma, omega) = $#kw("AnonDroppable") (#gamma, #omega)$
#let pcore_sim_invariant(gamma, held, omega) = $#kw("CoreSimInvariant") (#gamma, #held, #omega)$
#let psim_invariant(gamma, held, omega) = $#kw("SimInvariant") (#gamma, #held, #omega)$
#let pcons_anon(v, omega) = $#kw("consAnon") (#v, #omega)$

The environment-free value-to-type relations are the canonical judgements
from `llbca.typ`:

$
  #phas_type($Gamma$, $v$, $tau$)
  &::= exists v',
    #jsubv($Gamma$, $#loansOf($v$)$, $v$, $v'$)
    and #jtobc($v'$, $tau$), \\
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
removes constraints mentioning one of them.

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
    $tau_"&"$, $tau_f$, $alpha_(b,0)$, $alpha_b^?$,
    $tau_p$, $tau_c$)
  &::= alpha_(l,0) = alpha_(b,0) \\
  &quad and (Gamma tack.r alpha_(l,0) <= alpha_l) \\
  &quad and (Gamma tack.r alpha_b^? <= alpha_(b,0)) \\
  &quad and (Gamma tack.r tau_p subtype tau_"&") \\
  &quad and (Gamma tack.r tau_"&" subtype tau_f) \\
  &quad and (Gamma tack.r tau_"&" ssubtype tau_f) \\
  &quad and #jcompat($tau_c$, $tau_p$).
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
      $#avml($ell$, $alpha_0$, $alpha$, $tau_"&"$, $tau_f$)$)
    &::= (Gamma tack.r alpha_0) and (Gamma tack.r alpha)
      and (Gamma tack.r tau_"&") and (Gamma tack.r tau_f) \
  #pall_valid_v($Gamma$,
      $#avdml($alpha^?$, $v$)$)
    &::= #pvalid_lft($Gamma$, $alpha^?$)
      and #pall_valid_v($Gamma$, $v$) \
  #pall_valid_v($Gamma$,
      $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
    &::= (Gamma tack.r alpha_0)
      and #pvalid_lft($Gamma$, $alpha^?$)
      and (Gamma tack.r tau_p)
      and #pall_valid_v($Gamma$, $v_c$) \
  #pall_valid_v($Gamma$,
      $#avdmb($tau_p$, $v_c$)$)
    &::= (Gamma tack.r tau_p)
      and #pall_valid_v($Gamma$, $v_c$) \
  #pall_valid_v($Gamma$,
      $#avvml($alpha^?_"&"$, $alpha^?$, $v$, $tau_"&"$, $tau_f$)$)
    &::= #pvalid_lft($Gamma$, $alpha^?_"&"$)
      and #pvalid_lft($Gamma$, $alpha^?$)
      and #pall_valid_v($Gamma$, $v$)
      and (Gamma tack.r tau_"&") and (Gamma tack.r tau_f) \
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
      $#avdsb($tau$)$)
    &::= (Gamma tack.r tau) \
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

*Definition (well-typed #llbca value).* This predicate is no longer indexed by
an environment. Mutable borrows use their own promise/current value, and
virtual bottoms retain the canonical forgettability certificate.

#block(width: 100%)[
  #set text(size: 8pt)
$
  #pwell_typed($Gamma$, $v_"lit"$) &::= top \
  #pwell_typed($Gamma$, $x$) &::= top \
  #pwell_typed($Gamma$, $(#ov($v_i$))$)
    &::= forall i, #pwell_typed($Gamma$, $v_i$) \
  #pwell_typed($Gamma$,
      $#avml($ell$, $alpha_0$, $alpha$, $tau_"&"$, $tau_f$)$) &::= top \
  #pwell_typed($Gamma$,
      $#avdml($alpha^?$, $v$)$)
    &::= #pwell_typed($Gamma$, $v$) \
  #pwell_typed($Gamma$,
      $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
    &::= exists tau_c,
      #phas_type($Gamma$, $v_c$, $tau_c$)
      and #jcompat($tau_c$, $tau_p$)
      and #pwell_typed($Gamma$, $v_c$) \
  #pwell_typed($Gamma$,
      $#avdmb($tau_p$, $v_c$)$)
    &::= exists tau_c,
      #phas_type($Gamma$, $v_c$, $tau_c$)
      and #jcompat($tau_c$, $tau_p$)
      and #pwell_typed($Gamma$, $v_c$) \
  #pwell_typed($Gamma$,
      $#avvml($alpha^?_"&"$, $alpha^?$, $v$, $tau_"&"$, $tau_f$)$)
    &::= #pwell_typed($Gamma$, $v$) \
  #pwell_typed($Gamma$, $#avfml($alpha^?$, $v$)$)
    &::= #pwell_typed($Gamma$, $v$) \
  #pwell_typed($Gamma$, $#avsl($ell$, $alpha^?$, $v$)$)
    &::= #pwell_typed($Gamma$, $v$) \
  #pwell_typed($Gamma$,
      $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) &::= top \
  #pwell_typed($Gamma$,
      $#avdsb($tau$)$) &::= top \
  #pwell_typed($Gamma$, $#avbox($v$)$)
    &::= #pwell_typed($Gamma$, $v$) \
  #pwell_typed($Gamma$, $#avcons($(#ov($v_f$))$)$)
    &::= forall f, #pwell_typed($Gamma$, $v_f$) \
  #pwell_typed($Gamma$, $#avrl($ell$, $v$)$)
    &::= #pwell_typed($Gamma$, $v$) \
  #pwell_typed($Gamma$, $#avrb($ell$)$) &::= top \
  #pwell_typed($Gamma$, $#avbot($#pnone$, $tau$)$) &::= top \
  #pwell_typed($Gamma$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v$)
      and (exists tau_v,
        #jtobc($v$, $tau_v$) and #jcompat($tau_v$, $tau$))
      and #pwell_typed($Gamma$, $v$).
$
]

*Definition (mutable loan/borrow links).*

$
  #pmut_links($Gamma$, $Omega$) &::= \\
  & (forall pi_l ell alpha_(l,0) alpha_l tau_"&" tau_f,
      #jread($Omega$, $pi_l$,
        $#avml($ell$, $alpha_(l,0)$, $alpha_l$, $tau_"&"$, $tau_f$)$)
      arrow.r.double \\
  & quad exists pi_b alpha_(b,0) alpha_b^? tau_p v_c tau_c,
      #jread($Omega$, $pi_b$,
        $#avmb($ell$, $alpha_(b,0)$, $alpha_b^?$, $tau_p$, $v_c$)$)
      and #jtobc($v_c$, $tau_c$)
      and #kw("disjoint") (pi_l, pi_b)
      and #prelated_mutb($Gamma$, $alpha_(l,0)$, $alpha_l$,
        $tau_"&"$, $tau_f$, $alpha_(b,0)$, $alpha_b^?$,
        $tau_p$, $tau_c$)) \\
  & and (forall pi_b ell alpha_(b,0) alpha_b^? tau_p v_c,
      #jread($Omega$, $pi_b$,
        $#avmb($ell$, $alpha_(b,0)$, $alpha_b^?$, $tau_p$, $v_c$)$)
      arrow.r.double \\
  & quad exists pi_l alpha_(l,0) alpha_l tau_"&" tau_f tau_c,
      #jread($Omega$, $pi_l$,
        $#avml($ell$, $alpha_(l,0)$, $alpha_l$, $tau_"&"$, $tau_f$)$)
      and #jtobc($v_c$, $tau_c$)
      and #kw("disjoint") (pi_l, pi_b)
      and #prelated_mutb($Gamma$, $alpha_(l,0)$, $alpha_l$,
        $tau_"&"$, $tau_f$, $alpha_(b,0)$, $alpha_b^?$,
        $tau_p$, $tau_c$)).
$

*Definition (mutable loan/borrow uniqueness).*

$
  #pmut_unique($Omega$) &::= \\
  & (forall pi pi' ell alpha_0 alpha alpha'_0 alpha'
      tau_"&" tau_f tau'_"&" tau'_f,
      #jread($Omega$, $pi$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau_"&"$, $tau_f$)$)
      arrow.r.double
      #jread($Omega$, $pi'$,
        $#avml($ell$, $alpha'_0$, $alpha'$, $tau'_"&"$, $tau'_f$)$)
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

*Definition (mutable-loan contracts).*

$
  #pml_invariant($Gamma$, $Omega$)
  &::= forall pi ell alpha_0 alpha tau_"&" tau_f,
    #jread($Omega$, $pi$,
      $#avml($ell$, $alpha_0$, $alpha$, $tau_"&"$, $tau_f$)$)
    arrow.r.double \\
  &quad (Gamma tack.r alpha_0 <= alpha) \\
  &quad and (Gamma tack.r tau_"&" subtype tau_f) \\
  &quad and (Gamma tack.r tau_"&" ssubtype tau_f).
$

*Definition (VML invariant).*

$
  #pvml_invariant($Gamma$, $Omega$)
  &::= forall pi alpha^?_"&" alpha^? v tau_"&" tau_f,
    #jread($Omega$, $pi$,
      $#avvml($alpha^?_"&"$, $alpha^?$, $v$, $tau_"&"$, $tau_f$)$)
    arrow.r.double \\
  &quad (Gamma tack.r alpha^?_"&" <= alpha^?) \\
  &quad and #pshared_type(
    $Gamma."kill"(alpha^?_"&" )$, $v$, $tau_"&"$) \\
  &quad and #pshared_type(
    $Gamma."kill"(alpha^? )$, $v$, $tau_"&"$) \\
  &quad and #phas_type(
    $Gamma."kill"(alpha^?_"&" )$, $v$, $tau_f$) \\
  &quad and #phas_type(
    $Gamma."kill"(alpha^? )$, $v$, $tau_f$) \\
  &quad and (Gamma tack.r tau_"&" subtype tau_f) \\
  &quad and (Gamma tack.r tau_"&" ssubtype tau_f) \\
  &quad and #jforgetv($Gamma$, $alpha^?_"&"$, $#kw("true")$, $v$).
$
The two `HasType` clauses (one at $Gamma."kill"(alpha^?_"&" )$, one at
$Gamma."kill"(alpha^? )$) and the added `HasSharedType` clause at
$Gamma."kill"(alpha^? )$ are exactly
$#phas_type($Gamma."kill"(alpha^?_"&" )$, $v$, $tau_f$)$,
$#phas_type($Gamma."kill"(alpha^? )$, $v$, $tau_f$)$, and
$#pshared_type($Gamma."kill"(alpha^? )$, $v$, $tau_"&"$)$: they use the
environment index already carried by $#pvml_invariant$ itself. The final
clause is exactly the hidden-value obligation used by #llbca
`Subtype-VirtualMutableLoan`/`Subtype-VirtualMutableLoan-Right`: the value is
forgettable from inside the ghost mutable borrow while tracking the VML's
fixed lifetime $alpha^?_"&"$, not its current lifetime $alpha^?$.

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
  &quad and (Gamma tack.r alpha_b^? <= alpha_0) \\
  &quad and (Gamma tack.r tau_0 ssubtype tau) \\
  &quad and #jplaceval($Gamma$, $Omega$, $pi_l pconcat [ploan]$, $v_l$, $P$,
      $#kderef($alpha_0$)$, $v'$, $pi'$) \\
  &quad and #pshared_type($Gamma$, $v'$, $tau_0$).
$

*Definition (remembered forgettability of exposed ended mutable borrows).* A
BC mutable borrow with empty lifetime may occur after ending. If it is not
behind a shared loan, the corresponding #llbca value retains evidence that it
was legal to end: it is forgettable in the current (already-killed) context,
by `Forgettable-MutableBorrow`.

$
  #pexposed_dead_mutb($Gamma$, $Omega$)
  &::= forall pi v_b tau_p tau_c,
    #jread($Omega$, $pi$, $v_b$)
    and #jtobc($v_b$, $#tmutb($emptyset$, $tau_p$, $tau_c$)$)
    and not (exists #pstrict_prefix($pi'$, $pi$),
      exists alpha^? tau,
      #jread($Omega."toBC"$, $pi'$,
        $#tshrl($alpha^?$, $tau$)$)) \\
  &quad arrow.r.double
    #jforgetv($Gamma$, $emptyset$, $#kw("false")$, $v_b$).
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
      $(exists Q alpha'_0 alpha' tau'_"&" tau'_f,
          #jreadty($v$, $Q$,
            $#avml($ell'$, $alpha'_0$, $alpha'$,
              $tau'_"&"$, $tau'_f$)$))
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

`Env.WellFormed` is not retained as a separate presented predicate. Its
clauses are merged into `CoreSimInvariant`, since this intended presentation
does not need to manipulate them independently. Let
$Xi = #pcons_anon_list($H$, $Omega$)$. Then:

$
  #pcore_sim_invariant($Gamma$, $H$, $Omega$)
  &::= #pctxwf($Gamma$) \\
  &quad and (forall b v,
    ((b, v) in Xi."bindings") arrow.r.double
    #pwell_typed($Gamma$, $v$)) \\
  &quad and #pall_valid_e($Gamma$, $Xi$) \\
  &quad and #pmut_links($Gamma$, $Xi$) \\
  &quad and #pmut_unique($Xi$) \\
  &quad and #pml_invariant($Gamma$, $Xi$) \\
  &quad and #pvml_invariant($Gamma$, $Xi$) \\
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
`ToBc-DeadMutLoan` preserves the dead mutable loan's tracked optional
lifetime, so BC `Forgettable-MutableLoan` supplies the same
`inside`/deadness gate required by #llbca
`Forgettable-DeadMutableLoan`.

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

The subtyping, shared-subtyping, ending, forgettability, ML/VML preservation,
and shared-view-preserving update sanity theorems are stated in
`llbca.typ`, under `Sanity-check theorems`.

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
measure is the total number of #llbca mutable/shared borrows, concrete
mutable/shared loans, virtual mutable loans for which either value-level
lifetime field ($alpha_"&"$ or $alpha$) is in $Alpha$, and fake mutable loans
whose lifetime is in $Alpha$.

Ordinary `EnvWf` cannot be the intermediate induction invariant: after
$Gamma_d$ marks $Alpha$ dead, the environment temporarily still contains
values carrying those lifetimes, so its all-live clause is intentionally
false. The proof instead uses a direct ending-aware invariant over the single
current operational environment.

The invariant contains:

- ending-aware well-typedness, mutable contracts, mutable promises,
  shared-view facts, VML linking and future typing,
  virtual-bottom ending forgettability, and ending-aware anonymous
  droppability;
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
  &::= forall pi alpha_"&" alpha v tau_"&" tau_f,
    #jread($Omega$, $pi$,
      $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
    arrow.r.double
    #kw("EndingHasType") (
      Gamma."kill"(alpha), Alpha, v, tau_f).
$

Ordinary `VmlInvariant` initializes this predicate: its
$#phas_type($Gamma."kill"(alpha^?_"&" )$, $v$, $tau_f$)$ clause supplies the
future witness, and its added
$#pshared_type($Gamma."kill"(alpha^? )$, $v$, $tau_"&"$)$ clause supplies the
shared-view witness under the current (not just the fixed) killed lifetime.
`ReorgEnd-MutBorrow-KeepLoan` supplies the ending-aware future witness for the
newly created VML.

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

Ordinary BC forgettability is not stable under out-of-order lifetime ending:
ending a lifetime that occurs only in a nested mutable-borrow promise may
replace that promise by bottom and invalidate an enclosing contravariant
promise comparison. Strengthening BC `Forgettable-MutableBorrow` with a
recursive promise premise is not suitable: it breaks backward preservation of
forgettability through ordinary subtyping.

The simulation instead reuses the canonical, environment-free #llbca
`Subtype` ($#jsubv$), `HasType` ($#phas_type$), `SharedSubtypeVT`
($#pshared_type$), and `Forgettable` ($#jforgetv$) judgements directly, as
defined in `llbca.typ`. None of these judgements looks up a matching loan in
$Omega$, so no separate environment-indexed relation is needed for the
current-value retarget performed while ending a mutable borrow.

For a mutable loan
$#avml($ell$, $alpha_0$, $alpha$, $tau_"&"$, $tau_f$)$, define:

$
  #kw("Restorable") (Gamma, Lambda, alpha, v, tau_"&", tau_f)
  &::= #jforgetv($Gamma$, $alpha$, $#kw("true")$, $v$)
    and exists v_r,
    #jsubv($Gamma$, $Lambda$, $v$, $v_r$)
    and #jshared_type($Gamma."kill"(alpha)$, $v_r$, $tau_"&"$)
    and #phas_type($Gamma."kill"(alpha)$, $v_r$, $tau_f$).
$

The same $v_r$ satisfies the loan's shared and future contracts. This
certificate is constructed for a selected mutable-ending step; it is not
stored recursively at every mutable borrow in the global invariant.

This certificate does not imply exact `ToBC v_r τ_f`, nor does it need to.
`mwe-keep-loan-ending-hastype-not-vmltyped.lean` exhibits a literal with all
the current ending premises at a bottom future but no value ending to an
exact representative of that future. The persistent `VmlInvariant` contract
is therefore future-only
$#phas_type($Gamma."kill"(alpha^?_"&" )$, $v$, $tau_f$)$ (`HasType` under the
killed fixed lifetime) together with
$#phas_type($Gamma."kill"(alpha^? )$, $v$, $tau_f$)$ and
$#pshared_type($Gamma."kill"(alpha^? )$, $v$, $tau_"&"$)$ (`HasType`/
`HasSharedType` under the killed current lifetime), and
`ReorgEnd-MutBorrow-KeepLoan` preserves its ending-aware counterpart.

Canonical `Forgettable-MutableBorrow` already carries exactly the certificate
this step needs: for $#avmb($ell$, $beta_0$, $beta^?$, $tau_p$, $v_c$)$, the
rule requires $#jtypev($Gamma$, $v_c$, $tau_p$)$ and
$#jforgetv($Gamma$, $beta^?$, $#kw("true")$, $v_c$)$. Composing the promise
typing with `relatedMutb`'s $tau_p <= tau_"&" <= tau_f$ initializes the
retargeting construction in the killed context, and the recursive
forgettability premise directly supplies $#kw("Restorable")$'s first
conjunct.

For scheduled borrows, `all_endable` supplies forgettability of the whole
mutable borrow in $Gamma_d$, again via canonical `Forgettable-MutableBorrow`:
current-to-promise typing and recursive forgettability of the current value.

Value typing, restoration, and forgettability are proved simultaneously
monotone and stable under lifetime ending; their BC-type premises use
ordinary `Subtype` and `Forgettable` throughout, with no separate pure-BC
relation.

When a mutable borrow is selected for ending, its future-type certificate,
`all_endable`'s forgettability evidence, and the matching `relatedMutb`
contract construct the retargeted shared/future witness. The stronger
premise rules out the former counterexample based on a non-forgettable
nested mutable borrow.

The ordinary contravariant promise premise of `Subtype-MutableBorrow`,
$tau'_p <= tau_p$, is essential to this completeness argument. For a
reachable source borrow, `relatedMutb` supplies $tau_p <= tau_"&" <= tau_f$,
so every retargeted promise remains below the matching loan's future.
Ordinary BC subtyping recursively checks nested mutable-borrow promises;
compatibility does not. This supplies the
type-level current-to-future chain used by `Forgettable-MutableBorrow`.
Preservation of `MutLinks` separately supplies matching loans for nested
concrete mutable borrows where the ending invariant needs them.

The current invariant uses canonical anonymous and virtual-bottom
forgettability, and ending initialization converts those certificates to
`EndingForgettable` witnesses.

The mutable ending rules consume canonical LLBC^$alpha$ `Subtype` for the
current-value retarget: the returned value's shared and future contracts are
stated separately by $#kw("Restorable")$.

Before ending starts, the ordinary invariant retains canonical virtual-bottom
and anonymous forgettability because the BC subtype prepass still constructs
canonical LLBC^$alpha$ `Subtype` derivations. Ending initialization converts
these certificates to ending-aware forgettability. The ending loop preserves
the selected ended endpoints, so terminal cleanup can recover ordinary
droppability directly.

`EndingWellTyped` mirrors the ordinary `WellTyped` judgement structurally.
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
`ReorgEnd-SharedBorrow` may end a shared borrow inside another borrow or its
own shared loan, and `ReorgEnd-SharedLoan` may unwrap a shared loan before its
borrows are removed. Such steps may temporarily break the ordinary matching
clauses, which is why the relaxed invariant distinguishes scheduled
$Alpha$-components from surviving components. BC `all_endable` requires a
scheduled mutable borrow's current type to be below its promised type after
killing the complete group $Alpha$.

When a borrow is ended, its newly created bottom annotation may be any type
compatible with the borrow's current BC type. Existing bottom annotations
remain opaque. This flexibility is necessary for exact simulation: ending an
inner mutable borrow may update the current value of a scheduled outer
mutable borrow before that outer borrow is ended, while preserving its layout.
The same BC-chosen annotation therefore remains available after the update.
The ordinary `Op-Move` rule uses the same principle: the type written into the
vacated bottom need only be compatible with the moved value's BC type.

The existence of a next step is then argued as follows.

- Any shared loan whose lifetime is dead satisfies
  `ReorgEnd-SharedLoan`.
- A mutable borrow whose current loan lifetime is dead uses
  `ReorgEnd-MutBorrow-KillLoan`. If the current loan survives, it uses
  `ReorgEnd-MutBorrow-KeepLoan`, replacing the concrete loan by a VML.
  Retarget completeness supplies the returned value satisfying the explicit
  value-subtyping, shared-view, and ending-aware future-typing premises; this
  step needs no separate forgettability premise beyond the one already
  supplied by canonical `Forgettable-MutableBorrow`.
- A VML whose current lifetime is dead is eliminated by
  `ReorgEnd-VirtualMutLoan`. The rule retains its explicit value-subtyping
  premise.
- A pre-existing VML whose fixed lifetime is dead but whose current lifetime
  survives uses `ReorgEnd-VirtualMutLoan-RetargetFixed`.
- An FML whose lifetime is dead uses `ReorgEnd-FakeMutableLoan`, replacing
  that lifetime by $emptyset$ and strictly decreasing the measure.

- A scheduled shared borrow is either removed with
  `ReorgEnd-SharedBorrow`, or retained inside a virtual bottom with
  `ReorgEnd-SharedBorrow-Keep`. In the latter case the simulation chooses a
  live $alpha'$ with $alpha' <= alpha$, where $alpha$ is the matching
  shared-loan lifetime, and proves separately that this choice preserves the
  complete stored projection path.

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
$ell$
therefore creates only the shortcut $k arrow.l.tail ell'$, which was already
present in the transitive closure. The node $ell$ itself is then removed or
turned into an identifier-free VML. Thus no new mutable cycle is introduced.
Acyclicity also excludes direct and mutual loan/borrow containment such as:

$
  #avmb($ell$, $alpha$, $tau_p$,
    $#avml($ell'$, $alpha'_"&"$, $alpha'$, $tau'_"&"$, $tau'_f$)$)
  quad
  #avmb($ell'$, $beta$, $tau'_p$,
    $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$).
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
$#jend($Alpha$, $Omega_"step"."toBC"$, $Omega'_r$)$. A newly ended borrow
chooses the annotation occurring in $Omega'_r$; compatibility and layout
preservation show that the ending judgement remains derivable after inner
values evolve.

Once $#pnolft($Alpha$, $Omega'_l$)$ holds, the terminal value-level ending
judgement cleans the embedded BC-type fields. Its pointwise environment lift
constructs $Omega''_l$ satisfying
$#jend($Alpha$, $Omega'_l$, $Omega''_l$)$ and
$Omega''_l."toBC" = Omega'_r$. VML hidden values need no independent exact
endpoint alignment because their future contract is `HasType` under the
killed current lifetime rather than `ToBC`.

The ending invariant deliberately retains ending-aware, rather than ordinary,
anonymous and virtual-bottom droppability. `EndingForgettable` does not imply
ordinary `Forgettable` in general, as exhibited by
`mwe-partial-anon-not-droppable.lean`.

The kill-loan and VML rules retain an intermediate future type:

$
  #jtobc($v'$, $tau''_f$)
  quad #jend($Alpha$, $tau''_f$, $tau'_f$)
  quad #jend($Alpha$, $tau_f$, $tau'_f$).
$

Thus the returned value and the old future contract need not be equal before
the terminal type pass; they only have to end at the same target. The
redesigned subtyping and VML future-typing invariant supply the
corresponding operational premises.

The five-field keep-loan case requires two dedicated lemmas:

1. `is_endable_lft_group` and the source lifetime chain determine whether the
   fixed lifetime survives; if it does not, the relaxed invariant permits
   observations scheduled for $Alpha$ to remain temporarily while the fixed
   field is retargeted to the surviving current lifetime;
2. the source mutable-loan contracts, the retarget witness, and
   `retarget_fixed_lft` establish the target VML's lifetime, regular,
   shared-future, and ending-aware inner-typing clauses in the target context.
   Facts needed in a further killed context follow by BC subtyping and typing
   monotonicity.

In particular, the new VML's type-level regular and shared future contracts
come from the source `relatedMutb` clauses under $Gamma$ and are weakened to
the target or further killed contexts when required.

Reserved loans and borrows occur in the paper grammar but are outside the
BC-convertible subset covered by the current Lean mechanization. Their
recursive `no_lifetime_for` and lifetime-ending clauses are included for
completeness;
the simulation theorem never encounters them.

For the VML ending rule, the source relation
$alpha_"&" <= alpha$ and group endability imply that killing the current
lifetime also schedules the fixed lifetime and every associated shared
observation. Its explicit subtype witness and intermediate future type are
chosen from the ending-aware VML invariant. No separate shared-view premise
is needed in the individual step: the full matching invariant is restored
only after all scheduled components have disappeared.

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