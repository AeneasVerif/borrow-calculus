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
- subtyping implies compatibility
- BC shared subtyping is transitive.

- #llbca value-to-type shared subtyping is transitive without a well-formedness
  assumption. The recursive premise of `SharedSubtype-Bot` follows an already
  derived shared view rather than restarting from deterministic conversion:

  $
    #jshared_type($Gamma$, $Omega$, $v$, $tau$)
      quad Gamma tack.r tau ssubtype tau'
      arrow.r.double #jshared_type($Gamma$, $Omega$, $v$, $tau'$).
  $

- The simulation additionally needs to relate a derived shared view to
  deterministic conversion. Write
  $#kw("SharedViewLinked") (Gamma, Omega, v)$ for the premises needed by one
  reachable value:

  - `EnvWf(Gamma, Omega)`, including uniqueness of matching shared loans;
  - `WellTyped(Gamma, v)`, including the typing fact retained by a virtual
    bottom;
  - shared borrows inside $v$ are linked to matching shared loans and place
    evaluations;
  - VMLs inside $v$ satisfy both `VmlLinked` and `VmlTyped`, so their
    shared/future contracts and their inner-value typing are available;
  - concrete mutable loans inside $v$ satisfy their contracts;
  - concrete mutable borrows inside $v$ are linked to matching mutable loans.

  The compatibility bridge is:

  $
    #kw("SharedViewLinked") (Gamma, Omega, v)
      quad #jshared_type($Gamma$, $Omega$, $v$, $tau$)
      arrow.r.double #jcompat($v."toBC"$, $tau$).
  $

  For `SharedSubtype-SharedBorrow`, uniqueness of the matching shared loan and
  compatibility of place-evaluation outputs across shared capabilities relate
  the stored borrow annotation to the loan-derived shared view. For
  `SharedSubtype-VirtualMutableLoan`, VML linking relates $tau_"&"$ to $tau_f$.
  For `SharedSubtype-MutableBorrow`, the matching mutable loan supplies the
  lifetime bound.

  Finally, `CoreSimInvariant(Gamma, H, Omega)` together with
  $#jread($#pcons_anon_list($H$, $Omega$)$, $pi$, $v$)$ implies
  $#kw("SharedViewLinked") (
    Gamma, #pcons_anon_list($H$, $Omega$), v)$, giving the environment-level
  wrapper used by the simulation proofs. The common $H = []$ specialization
  is stated directly over $Omega$.

- copy: mask and subtyping
- shared borrows: mask and subtyping. For place evaluation with capability
  $#kderef($gamma$)$, crossing a mutable borrow uses the shared/fixed lifetime of
  its matching mutable loan. BC `PlaceProj-Deref-MutableBorrow` supplies
  $gamma <= eta$, while #llbca `SharedSubtype-MutableBorrow` supplies
  $eta <= alpha_"&"$ for the matching
  $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$; hence
  $gamma <= alpha_"&"$, exactly the premise required by the #llbca
  `PlaceProj-Deref-MutableBorrow-DerefCapa` rule. Environment well-formedness guarantees
  that the matching mutable loan exists.

  The shared-borrow case follows the same principle. The #llbca
  `PlaceProj-Deref-SharedBorrow` rule already reads the matching shared loan;
  for capability $#kderef($delta$)$ it compares $delta$ with that loan's
  lifetime. BC supplies $delta <= gamma$, and #llbca
  `SharedSubtype-SharedBorrow` supplies $gamma <= beta$ for the matching
  shared loan of lifetime $beta$.

  `SharedSubtype-SharedBorrow` records its stored projection path with
  capability $#kderef($gamma$)$, where $gamma$ is the BC target borrow
  lifetime, rather than merely with `immut`. If a later reborrow uses
  $delta <= gamma$, place evaluation is monotone from
  $#kderef($gamma$)$ to $#kderef($delta$)$, so the stored prefix composes with
  the new suffix. The environment invariant records the corresponding
  reflexive instance with the concrete shared-borrow lifetime.

- Compatible updates preserve compatibility:
  `v_0 ~ v_1 => v_0[pi] = v' => v'' ~ v' => v_0[pi] <- v'' = v'_0 => v'_0 ~ v_1`
- Similar with subtyping (note that subtyping is not symmetric so we have to prove two theorems):
  `v_0 <= v_1 => v_0[pi] = v' => v'' <= v' => v_0[pi] <- v'' = v'_0 => v'_0 <= v_1`
  `v_0 <= v_1 => v_1[pi] = v' => v' <= v'' => v_1[pi] <- v'' = v'_1 => v_0 <= v'_1`

= Typing + subtyping

If $v$ has type $tau$ and $tau <= tau'$ then $v$ has type $tau'$.

= Forward simulation between LLBC^$alpha$ and BC

== Invariant

#let pctxwf(gamma) = $#kw("LftCtxWf") (#gamma)$
#let prelated_mutb(gamma, alpha_s, alpha, tau_s, tau_f, beta, tau_p, tau_c) = $#kw("relatedMutb") (#gamma, #alpha_s, #alpha, #tau_s, #tau_f, #beta, #tau_p, #tau_c)$
#let phas_type(gamma, v, tau) = $#gamma tack.r #v subtype #tau$
#let pshared_type(gamma, omega, v, tau) = jshared_type(gamma, omega, v, tau)
#let pall_live_v(gamma, v) = $#kw("AllLiveV") (#gamma, #v)$
#let pall_live_e(gamma, omega) = $#kw("AllLiveE") (#gamma, #omega)$
#let pwell_typed(gamma, omega, v) = $#kw("WellTyped") (#gamma, #omega, #v)$
#let penv_wf(gamma, omega) = $#kw("EnvWf") (#gamma, #omega)$
#let pvml_linked(gamma, omega) = $#kw("VmlLinked") (#gamma, #omega)$
#let pvml_typed(gamma, omega) = $#kw("VmlTyped") (#gamma, #omega)$
#let pborrow_dep(omega, l, l2) = $#omega tack.r #l arrow.l.tail #l2$
#let pborrow_acyclic(omega) = $#kw("BorrowAcyclic") (#omega)$
#let panon_droppable(gamma, omega) = $#kw("AnonDroppable") (#gamma, #omega)$
#let pcore_sim_invariant(gamma, held, omega) = $#kw("CoreSimInvariant") (#gamma, #held, #omega)$
#let psim_invariant(gamma, held, omega) = $#kw("SimInvariant") (#gamma, #held, #omega)$
#let pcons_anon(v, omega) = $#kw("consAnon") (#v, #omega)$
#let pnone = $#kw("none")$
#let psome(v) = $#kw("some") (#v)$

The auxiliary value-to-type relations used below are:

$
  #phas_type($Gamma$, $v$, $tau$)
  &::= exists tau_v,
    #jtobc($v$, $tau_v$) and Gamma tack.r tau_v subtype tau.
$

*Definition (well-formed lifetime context).*

$
  #pctxwf($Gamma$)
  &::= Gamma."frozen" subset.eq Gamma."live" \
  &quad and forall alpha beta,
    (Gamma tack.r alpha) arrow.r.double
    (Gamma tack.r alpha <= beta) arrow.r.double
    (Gamma tack.r beta).
$

*Definition (killed lifetime context).*

$
  Gamma."kill"(alpha)
  &::= (Gamma without {alpha}) union {#ldead($alpha$)}.
$

*Definition (matching mutable loan and borrow).* The promise-to-shared-type
judgement is checked in the current context. The regular/shared future
contracts are checked after killing the mutable loan's current lifetime.

$
  #prelated_mutb($Gamma$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$,
    $beta$, $tau_p$, $tau_c$)
  &::= (Gamma tack.r tau_p subtype tau_"&") \
  &quad and (Gamma."kill"(alpha) tack.r tau_"&" subtype tau_f) \
  &quad and (Gamma."kill"(alpha) tack.r tau_"&" ssubtype tau_f) \
  &quad and #jcompat($tau_c$, $tau_p$) \
  &quad and (Gamma tack.r beta <= alpha_"&") \
  &quad and (Gamma tack.r alpha_"&" <= alpha) \
  &quad and (Gamma tack.r beta).
$

*Definition (all-live #llbca value).* Here $Gamma tack.r tau$ is the
BC all-live judgement. Bottom annotations are ignored; a virtual bottom
recurses into its preserved value.

$
  #pall_live_v($Gamma$, $v_"lit"$) &::= top \
  #pall_live_v($Gamma$, $x$) &::= top \
  #pall_live_v($Gamma$, $(#ov($v_i$))$)
    &::= forall i, #pall_live_v($Gamma$, $v_i$) \
  #pall_live_v($Gamma$,
      $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
    &::= (Gamma tack.r alpha_"&") and (Gamma tack.r alpha)
      and (Gamma tack.r tau_"&") and (Gamma tack.r tau_f) \
  #pall_live_v($Gamma$, $#avmb($ell$, $alpha$, $tau_p$, $v_c$)$)
    &::= (Gamma tack.r alpha) and (Gamma tack.r tau_p)
      and #pall_live_v($Gamma$, $v_c$) \
  #pall_live_v($Gamma$,
      $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
    &::= (Gamma tack.r alpha_"&") and (Gamma tack.r alpha)
      and #pall_live_v($Gamma$, $v$)
      and (Gamma tack.r tau_"&") and (Gamma tack.r tau_f) \
  #pall_live_v($Gamma$, $#avsl($ell$, $alpha$, $v$)$)
    &::= (Gamma tack.r alpha) and #pall_live_v($Gamma$, $v$) \
  #pall_live_v($Gamma$, $#avsb($ell$, $P$, $alpha$, $tau$)$)
    &::= (Gamma tack.r alpha) and (Gamma tack.r tau) \
  #pall_live_v($Gamma$, $#avbox($v$)$)
    &::= #pall_live_v($Gamma$, $v$) \
  #pall_live_v($Gamma$, $#avcons($(#ov($v_f$))$)$)
    &::= forall f, #pall_live_v($Gamma$, $v_f$) \
  #pall_live_v($Gamma$, $#avrl($ell$, $v$)$)
    &::= #pall_live_v($Gamma$, $v$) \
  #pall_live_v($Gamma$, $#avrb($ell$)$) &::= top \
  #pall_live_v($Gamma$, $#avbot($#pnone$, $tau$)$) &::= top \
  #pall_live_v($Gamma$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #pall_live_v($Gamma$, $v$).
$

*Definition (all-live environment).*

$
  #pall_live_e($Gamma$, $Omega$)
  &::= forall b v,
    ((b, v) in Omega."bindings") arrow.r.double
    #pall_live_v($Gamma$, $v$).
$

*Definition (well-typed #llbca value).*

The relation `HasType` is deliberately subsumptive. In particular, the
mutable-borrow case below may choose a supertype of the value's exact
conversion. The separate `EnvWf` promise/current clause uses `ToBC` directly
and therefore enforces compatibility with the exact current type.
Compatibility is symmetric, so the argument order used in the two clauses is
immaterial. Ordinary `WellTyped` is environment-indexed because a virtual
bottom retains the canonical forgettability certificate needed by ordinary
LLBC^$alpha$ subtyping. The ending-stable partial certificate is additionally
stated separately in the simulation invariant.

$
  #pwell_typed($Gamma$, $Omega$, $v_"lit"$) &::= top \
  #pwell_typed($Gamma$, $Omega$, $x$) &::= top \
  #pwell_typed($Gamma$, $Omega$, $(#ov($v_i$))$)
    &::= forall i, #pwell_typed($Gamma$, $Omega$, $v_i$) \
  #pwell_typed($Gamma$, $Omega$,
    $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$) &::= top \
  #pwell_typed($Gamma$, $Omega$,
    $#avmb($ell$, $alpha$, $tau_p$, $v_c$)$)
    &::= exists tau_c,
    #phas_type($Gamma$, $v_c$, $tau_c$)
    and #jcompat($tau_c$, $tau_p$)
    and #pwell_typed($Gamma$, $Omega$, $v_c$) \
  #pwell_typed($Gamma$, $Omega$,
    $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
    &::= #pwell_typed($Gamma$, $Omega$, $v$) \
  #pwell_typed($Gamma$, $Omega$, $#avsl($ell$, $alpha$, $v$)$)
    &::= #pwell_typed($Gamma$, $Omega$, $v$) \
  #pwell_typed($Gamma$, $Omega$,
    $#avsb($ell$, $P$, $alpha$, $tau$)$) &::= top \
  #pwell_typed($Gamma$, $Omega$, $#avbox($v$)$)
    &::= #pwell_typed($Gamma$, $Omega$, $v$) \
  #pwell_typed($Gamma$, $Omega$, $#avcons($(#ov($v_f$))$)$)
    &::= forall f, #pwell_typed($Gamma$, $Omega$, $v_f$) \
  #pwell_typed($Gamma$, $Omega$, $#avrl($ell$, $v$)$)
    &::= #pwell_typed($Gamma$, $Omega$, $v$) \
  #pwell_typed($Gamma$, $Omega$, $#avrb($ell$)$) &::= top \
  #pwell_typed($Gamma$, $Omega$, $#avbot($#pnone$, $tau$)$) &::= top \
  #pwell_typed($Gamma$, $Omega$,
    $#avbot($#psome($v$)$, $tau$)$)
    &::= #kw("Forgettable") (Gamma, Omega, emptyset, v)
    and (exists tau_v,
      #jtobc($v$, $tau_v$) and #jcompat($tau_v$, $tau$))
    and #pwell_typed($Gamma$, $Omega$, $v$).
$

*Definition (mutable-borrow dependency).*
The judgement
$#pborrow_dep($Omega$, $ell$, $ell'$)$ means that the mutable borrow $ell$
depends, directly or transitively, on the mutable borrow/loan $ell'$. We only
consider mutable borrows and mutable loans found inside a mutable borrow's current
value. We ignore shared loans and shared borrows. The reason why we need to reason
about such dependencies is that ending a mutable borrow in the concrete semantics requires
the loan to not be inside the borrow itself (otherwise the rule is nonsense). Maintaining
the invariant that there are no cycles between mutable borrows gives us the necessary
property.

Reserved loans and borrows are outside the BC-convertible subset covered by
the Lean mechanization and are therefore currently excluded from this judgement.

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
          $#avmb($ell$, $alpha$, $tau_p$, $v$)$)$,
      $(exists Q alpha'_"&" alpha' tau'_"&" tau'_f,
          #jreadty($v$, $Q$,
            $#avml($ell'$, $alpha'_"&"$, $alpha'$,
              $tau'_"&"$, $tau'_f$)$))
        quad or (exists Q beta tau'_p v'_c,
          #jreadty($v$, $Q$,
            $#avmb($ell'$, $beta$, $tau'_p$, $v'_c$)$))$,
      $#pborrow_dep($Omega$, $ell$, $ell'$)$,
    ) $,
  ),
)

*Definition (acyclic mutable-borrow graph).*

$
  #pborrow_acyclic($Omega$)
  &::= forall ell,
    (ell in #loansOf($Omega$)) arrow.r.double
    not #pborrow_dep($Omega$, $ell$, $ell$).
$

*Definition (well-formed environment).* Every shared borrow is connected to
its loan by the _place-projection_ judgement, not by a structural path read.
The output path $pi'$ is explicit.

$
  #penv_wf($Gamma$, $Omega$) &::= \
  & #text(weight: "bold")[Lifetime context] \
  & #pctxwf($Gamma$) \
  & #text(weight: "bold")[Binding well-typedness] \
  & and (forall b v,
      ((b, v) in Omega."bindings") arrow.r.double
      #pwell_typed($Gamma$, $Omega$, $v$)) \
  & #text(weight: "bold")[Every mutable loan has a matching mutable borrow] \
  & and (forall pi_l ell alpha_"&" alpha tau_"&" tau_f,
      #jread($Omega$, $pi_l$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
      arrow.r.double \
  & quad exists pi_b beta tau_p v_c tau_c,
      #jread($Omega$, $pi_b$, $#avmb($ell$, $beta$, $tau_p$, $v_c$)$)
      and #jtobc($v_c$, $tau_c$)
      and #kw("disjoint") (pi_l, pi_b)
      and #prelated_mutb($Gamma$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$,
        $beta$, $tau_p$, $tau_c$)) \
  & #text(weight: "bold")[Every mutable borrow has a matching mutable loan] \
  & and (forall pi_b ell beta tau_p v_c,
      #jread($Omega$, $pi_b$, $#avmb($ell$, $beta$, $tau_p$, $v_c$)$)
      arrow.r.double \
  & quad exists pi_l alpha_"&" alpha tau_"&" tau_f tau_c,
      #jread($Omega$, $pi_l$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
      and #jtobc($v_c$, $tau_c$)
      and #kw("disjoint") (pi_l, pi_b)
      and #prelated_mutb($Gamma$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$,
        $beta$, $tau_p$, $tau_c$)) \
  & #text(weight: "bold")[Mutable-borrow promise/current compatibility] \
  & and (forall pi ell beta tau_p v_c,
      #jread($Omega$, $pi$, $#avmb($ell$, $beta$, $tau_p$, $v_c$)$)
      arrow.r.double \
  & quad exists tau_c,
      #jtobc($v_c$, $tau_c$) and #jcompat($tau_p$, $tau_c$)) \
  & #text(weight: "bold")[All lifetimes occurring in the environment are live] \
  & and #pall_live_e($Gamma$, $Omega$) \
  & #text(weight: "bold")[Mutable-loan uniqueness] \
  & and (forall pi pi' ell alpha_"&" alpha alpha'_"&" alpha'
      tau_"&" tau_f tau'_"&" tau'_f,
      #jread($Omega$, $pi$,
        $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
      arrow.r.double
      #jread($Omega$, $pi'$,
        $#avml($ell$, $alpha'_"&"$, $alpha'$, $tau'_"&"$, $tau'_f$)$)
      arrow.r.double pi' = pi) \
  & #text(weight: "bold")[Mutable-borrow uniqueness] \
  & and (forall pi pi' ell beta beta' tau_p tau'_p v_c v'_c,
      #jread($Omega$, $pi$, $#avmb($ell$, $beta$, $tau_p$, $v_c$)$)
      arrow.r.double
      #jread($Omega$, $pi'$, $#avmb($ell$, $beta'$, $tau'_p$, $v'_c$)$)
      arrow.r.double pi' = pi) \
  & #text(weight: "bold")[Shared-loan uniqueness] \
  & and (forall pi pi' ell alpha alpha' v v',
      #jread($Omega$, $pi$, $#avsl($ell$, $alpha$, $v$)$)
      arrow.r.double
      #jread($Omega$, $pi'$, $#avsl($ell$, $alpha'$, $v'$)$)
      arrow.r.double pi' = pi) \
  & #text(weight: "bold")[Every shared borrow is linked to a matching shared loan] \
  & and (forall pi_b ell P alpha tau_b,
      #jread($Omega$, $pi_b$, $#avsb($ell$, $P$, $alpha$, $tau_b$)$)
      arrow.r.double \
  & quad exists pi_l pi' beta v_l v',
      #jread($Omega$, $pi_l$, $#avsl($ell$, $beta$, $v_l$)$)
      and #kw("disjoint") (pi_l, pi_b) \
  & quad and (Gamma tack.r alpha <= beta) \
  & quad and #jplaceval($Gamma$, $Omega$, $pi_l$, $v_l$, $P$,
        $#kderef($alpha$)$, $v'$, $pi'$) \
  & quad and #pshared_type($Gamma$, $Omega$, $v'$, $tau_b$)).
$

The remaining four additional predicates used by the exact simulation
invariant are:

$
  #pvml_linked($Gamma$, $Omega$)
  &::= forall pi alpha_"&" alpha v tau_"&" tau_f,
    #jread($Omega$, $pi$,
      $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
    arrow.r.double \
  & quad (Gamma tack.r alpha_"&" <= alpha) \
  & quad and (Gamma."kill"(alpha) tack.r tau_"&" subtype tau_f) \
  & quad and (Gamma."kill"(alpha) tack.r tau_"&" ssubtype tau_f), \
  #pvml_typed($Gamma$, $Omega$)
  &::= forall pi alpha_"&" alpha v tau_"&" tau_f,
    #jread($Omega$, $pi$,
      $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
    arrow.r.double
    #phas_type($Gamma."kill"(alpha)$, $v$, $tau_f$), \
  #kw("VirtualBottomPartiallyForgettable") (Gamma, Omega)
  &::= forall pi v tau,
    #jread($Omega$, $pi$, $#avbot($#psome($v$)$, $tau$)$)
    arrow.r.double
    #kw("PartialForgettable") (Gamma, Omega, emptyset, v), \
  #panon_droppable($Gamma$, $Omega$)
  &::= forall b v,
    (((b, v) in Omega."bindings") and b = #kw("anon"))
    arrow.r.double
    #kw("Forgettable") (Gamma, Omega, emptyset, v), \
  #kw("AnonPartiallyDroppable") (Gamma, Omega)
  &::= forall b v,
    (((b, v) in Omega."bindings") and b = #kw("anon"))
    arrow.r.double
    #kw("PartialForgettable") (Gamma, Omega, emptyset, v).
$

Finally, if $#pcons_anon_list($H$, $Omega$)$ prefixes the held values $H$ as anonymous
bindings, the invariant is split into a core invariant and the borrow-graph
acyclicity clause. This lets the structural simulation proofs preserve the
existing core invariant unchanged. Acyclicity preservation is proved in a
separate family of lemmas, using the input acyclicity hypothesis where needed,
and composed at the top-level operand, rvalue, and statement simulation
theorems. Fresh-loan rules cannot close a cycle through the newly introduced
identifier, while moves and wrappers preserve dependencies by relocating the
same loan identifiers.

$
  #pcons_anon_list($[]$, $Omega$) &::= Omega, \
  #pcons_anon_list($v :: H$, $Omega$)
    &::= #pcons_anon($v$, $#pcons_anon_list($H$, $Omega$)$).
$

`VmlTyped` is a future typing contract, not an exact current conversion:

$
  #pvml_typed($Gamma$, $Omega$)
  &::= forall pi alpha_"&" alpha v tau_"&" tau_f,
    #jread($Omega$, $pi$,
      $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
    arrow.r.double
    #phas_type($Gamma."kill"(alpha)$, $v$, $tau_f$).
$

The hidden value is required to have the future type only after the VML's
current lifetime is killed. No global hidden-value forgettability condition is
needed: operations that actually discard a VML obtain the necessary local
premise from the surrounding forgettability derivation.

Consequently terminal cleanup no longer needs to coordinate an independently
chosen exact ending of the hidden value with the future annotation. The VML
erases to `ML α τ_f`, which does not expose the hidden value, and the future
typing contract is transported to the cleaned environment/type.

Here $Omega."bindings"$ is the ordered sequence of binder/value pairs in the
environment; binders are either named or anonymous, and
$#pcons_anon($v$, $Omega$)$ prepends the pair $(#kw("anon"), v)$.

$
  #pcore_sim_invariant($Gamma$, $H$, $Omega$)
  &::= #penv_wf($Gamma$, $#pcons_anon_list($H$, $Omega$)$) \
  &quad and #pvml_linked($Gamma$, $#pcons_anon_list($H$, $Omega$)$) \
  &quad and #pvml_typed($Gamma$, $#pcons_anon_list($H$, $Omega$)$) \
  &quad and #kw("VirtualBottomPartiallyForgettable") (
    Gamma, #pcons_anon_list($H$, $Omega$)) \
  &quad and #panon_droppable($Gamma$, $Omega$), \
  #psim_invariant($Gamma$, $H$, $Omega$)
  &::= #pcore_sim_invariant($Gamma$, $H$, $Omega$) \
  &quad and #pborrow_acyclic($#pcons_anon_list($H$, $Omega$)$).
$

*Theorem (virtual mutable-loan direct retargeting).* Assume
$Gamma tack.r alpha <= beta$ and:

$
  Gamma."kill"(beta) tack.r tau_"&" <= tau_f
  quad Gamma."kill"(beta) tack.r tau_"&" ssubtype tau_f
  quad #phas_type($Gamma."kill"(beta)$, $v$, $tau_f$).
$

Then the VML can evolve its current lifetime directly:

$
  Gamma, Lambda tack.r
    #avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)
    <=
    #avvml($alpha_"&"$, $beta$, $v$, $tau_"&"$, $tau_f$).
$

The proof uses `Subtype-VirtualMutableLoan` with reflexive almost-equal shared
subtyping and reflexive inner-value subtyping in $Gamma."kill"(beta)$.

*Theorem (retargeting to the future type while preserving the shared
view).* Let $v$ be a value reachable in a well-formed environment. Assume:

$
  #penv_wf($Gamma$, $Omega$)
  quad #pvml_linked($Gamma$, $Omega$)
  quad #pvml_typed($Gamma$, $Omega$)
  quad #jread($Omega$, $rho$, $v$)
  quad Gamma tack.r alpha
  quad Gamma tack.r tau_f,
$

and:

$
  #phas_type($Gamma."kill"(alpha)$, $v$, $tau_p$)
  quad Gamma."kill"(alpha) tack.r tau_p subtype tau_"&"
  quad Gamma."kill"(alpha) tack.r tau_"&" subtype tau_f
  quad Gamma."kill"(alpha) tack.r tau_"&" ssubtype tau_f.
$

Then there exists a value $v'$ such that:

$
  Gamma."kill"(alpha), #loansOf($Omega$) tack.r v subtype v'
  quad #phas_type($Gamma."kill"(alpha)$, $v'$, $tau_f$)
  quad #pshared_type(
    $Gamma."kill"(alpha)$, $Omega$, $v'$, $tau_"&"$).
$

The same witness $v'$ satisfies both future typing and the shared-view
conclusion in $Gamma."kill"(alpha)$.

The lifetime $alpha$ is the current mutable-loan lifetime whose death exposes
the future type, so the restoration conclusions are stated directly in the
killed context.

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
mutable/shared loans, and virtual mutable loans for which either value-level
lifetime field ($alpha_"&"$ or $alpha$) is in $Alpha$.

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

Ordinary `VmlTyped` initializes this predicate.
`ReorgEnd-MutBorrow-KeepLoan` supplies the ending-aware future witness for the
newly created VML.

The relaxed invariant carries ending-aware forgettability and
coordinated ended endpoints for the mutable-loan/borrow and VML contracts.
These predicates are proof invariants, not additional operational rule
packages.

The ending-aware shared-view predicate is:

$
  #kw("EndingSharedSubtypeVT") (Gamma, Alpha, Omega, v, tau)
  &::= exists Omega' v' tau',
    #jend($Alpha$, $Omega$, $Omega'$)
    and #jend($Alpha$, $v$, $v'$)
    and #jend($Alpha$, $tau$, $tau'$)
    and #jshared_type($Gamma$, $Omega'$, $v'$, $tau'$).
$

The environment, value, and BC-type endpoints are chosen together. At the
terminal cleanup they are aligned with the actual `Reorg-EndLifetimes` derivation
by endpoint equivalence and transport.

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

The simulation instead uses environment-aware partial judgments over #llbca
values. They are proof artifacts and do not change ordinary BC subtyping,
ordinary BC forgettability, or program casts.

Write

$
  #kw("BCPartialSubtype") (Gamma, tau, tau')
$

for the pure BC partial-subtyping relation. It follows ordinary BC subtyping,
except that mutable-borrow promises are compared by compatibility and
subtyping to bottom does not require ordinary forgettability. The associated
`BCPartialForgettable` judgement replaces the current-to-promise premise of
BC `Forgettable-MutableBorrow` by `BCPartialSubtype`.

The canonical BC partial-subtyping and partial-forgettability rules are
defined in `doc/Proofs/llbca.typ` and used here unchanged.

/*
#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [BCPartialSubtype-Refl],
      $tau = tau'$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-MutableBorrow],
      $tau = #tmutb($alpha$, $tau_p$, $tau_c$)
        quad tau' = #tmutb($beta$, $tau'_p$, $tau'_c$)$,
      $Gamma tack.r alpha >= beta
        quad #jcompat($tau_p$, $tau'_p$)
        quad #kw("PartialSubtype") (Gamma, tau_c, tau'_c)$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-SharedBorrow],
      $tau = #tshrb($alpha$, $sigma$)
        quad tau' = #tshrb($beta$, $sigma'$)$,
      $Gamma tack.r alpha >= beta
        quad Gamma tack.r sigma ssubtype sigma'$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-MutableLoan],
      $tau = #tmutl($alpha$, $sigma$)
        quad tau' = #tmutl($beta$, $sigma'$)$,
      $Gamma tack.r alpha <= beta
        quad #kw("PartialSubtype") (
          Gamma."kill"(beta), sigma, sigma')$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-SharedLoan],
      $tau = #tshrl($alpha$, $sigma$)
        quad tau' = #tshrl($beta$, $sigma'$)$,
      $Gamma tack.r alpha <= beta
        quad #kw("PartialSubtype") (Gamma, sigma, sigma')$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-Box],
      $tau = #tbox($sigma$) quad tau' = #tbox($sigma'$)$,
      $#kw("PartialSubtype") (Gamma, sigma, sigma')$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-Tuple],
      $tau = (sigma_0, sigma_1)
        quad tau' = (sigma'_0, sigma'_1)$,
      $#kw("PartialSubtype") (Gamma, sigma_0, sigma'_0)
        quad #kw("PartialSubtype") (Gamma, sigma_1, sigma'_1)$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-Bot],
      $tau = sigma quad tau' = #tbot($sigma_b$)
        quad #jcompat($sigma_b$, $sigma$)$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-MutableBorrow-Dead-Right],
      $tau' = #tmutb($alpha$, $tau_p$, $tau_c$)
        quad Gamma tack.r #ldead($alpha$)$,
      $#jcompat($tau$, $#tmutb($alpha$, $tau_p$, $tau_c$)$)$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-SharedBorrow-Dead-Right],
      $tau' = #tshrb($alpha$, $sigma$)
        quad Gamma tack.r #ldead($alpha$)$,
      $#jcompat($tau$, $#tshrb($alpha$, $sigma$)$)$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-MutableLoan-Dead-Left],
      $tau = #tmutl($alpha$, $sigma$) quad tau' = sigma'$,
      $Gamma tack.r #ldead($alpha$)
        quad #kw("PartialSubtype") (Gamma, sigma, sigma')$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-SharedLoan-Dead-Left],
      $tau = #tshrl($alpha$, $sigma$) quad tau' = sigma'$,
      $Gamma tack.r #ldead($alpha$)
        quad #kw("PartialSubtype") (Gamma, sigma, sigma')$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-MutableLoan-Right],
      $tau = sigma quad tau' = #tmutl($alpha$, $sigma'$)$,
      $#kw("PartialSubtype") (
        Gamma."kill"(alpha), sigma, sigma')
        quad #kw("PartialForgettable") (Gamma, alpha, sigma)$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
    $ #nrule(
      name: [BCPartialSubtype-SharedLoan-Right],
      $tau = sigma quad tau' = #tshrl($alpha$, $sigma'$)$,
      $#kw("PartialSubtype") (Gamma, sigma, sigma')$,
      $#kw("PartialSubtype") (Gamma, tau, tau')$,
    ) $,
  ),
  caption: [BC partial-subtyping rules],
)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [BCPartialForgettable-Box],
      $#kw("PartialForgettable") (Gamma, alpha^?, sigma)$,
      $#kw("PartialForgettable") (Gamma, alpha^?, #tbox($sigma$))$,
    ) $,
    $ #nrule(
      name: [BCPartialForgettable-Tuple],
      $#kw("PartialForgettable") (Gamma, alpha^?, sigma_0)
        quad #kw("PartialForgettable") (Gamma, alpha^?, sigma_1)$,
      $#kw("PartialForgettable") (
        Gamma, alpha^?, (sigma_0, sigma_1))$,
    ) $,
    $ #nrule(
      name: [BCPartialForgettable-Literal],
      $$,
      $#kw("PartialForgettable") (Gamma, alpha^?, tau_"lit")$,
    ) $,
    $ #nrule(
      name: [BCPartialForgettable-MutableBorrow],
      $#kw("PartialSubtype") (
          Gamma."kill"(beta), tau_c, tau_p)
        quad #kw("PartialForgettable") (Gamma, beta, tau_c)$,
      $#kw("PartialForgettable") (
        Gamma, alpha^?, #tmutb($beta$, $tau_p$, $tau_c$))$,
    ) $,
    $ #nrule(
      name: [BCPartialForgettable-SharedBorrow],
      $$,
      $#kw("PartialForgettable") (
        Gamma, alpha^?, #tshrb($beta$, $sigma$))$,
    ) $,
    $ #nrule(
      name: [BCPartialForgettable-MutableLoan-Outer],
      $#kw("PartialForgettable") (Gamma, emptyset, sigma)
        quad Gamma tack.r #ldead($beta$)$,
      $#kw("PartialForgettable") (
        Gamma, emptyset, #tmutl($beta$, $sigma$))$,
    ) $,
    $ #nrule(
      name: [BCPartialForgettable-MutableLoan-Inner],
      $#kw("PartialForgettable") (
        Gamma."kill"(beta), alpha, sigma)$,
      $#kw("PartialForgettable") (
        Gamma, alpha, #tmutl($beta$, $sigma$))$,
    ) $,
    $ #nrule(
      name: [BCPartialForgettable-SharedLoan-Outer],
      $#kw("PartialForgettable") (Gamma, emptyset, sigma)
        quad Gamma tack.r #ldead($beta$)$,
      $#kw("PartialForgettable") (
        Gamma, emptyset, #tshrl($beta$, $sigma$))$,
    ) $,
    $ #nrule(
      name: [BCPartialForgettable-SharedLoan-Inner],
      $#kw("PartialForgettable") (Gamma, alpha, sigma)$,
      $#kw("PartialForgettable") (
        Gamma, alpha, #tshrl($beta$, $sigma$))$,
    ) $,
    $ #nrule(
      name: [BCPartialForgettable-Bot],
      $$,
      $#kw("PartialForgettable") (Gamma, alpha^?, #tbot($sigma$))$,
    ) $,
  ),
  caption: [BC partial-forgettability rules],
)
*/

Write

$
  #kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')
$

for loan-aware partial #llbca value-to-value subtyping. It contains ordinary
#llbca subtyping, is transitively closed, and adds the following
mutable-borrow rule:

$
  v = #avmb($ell$, $beta$, $tau_p$, $v_c$)
  quad
  v' = #avmb($ell$, $beta'$, $tau'_p$, $v'_c$),
$

the rule requires a matching
$#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$ in $Omega$,
$Gamma tack.r beta >= beta'$, and partial subtyping of $v_c$ to $v'_c$.
It deliberately imposes no relation between $tau_p$ and $tau'_p$: restoration
is checked against the matching mutable loan, whose loan identifier is
preserved. Bottom rules use partial forgettability.

The complete value-to-value rules are:

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PartialSubtype-Refl],
      $v = v'$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-MutableBorrow],
      $v = #avmb($ell$, $beta$, $tau_p$, $v_c$)
        quad v' = #avmb($ell$, $beta'$, $tau'_p$, $v'_c$)$,
      $#jread($Omega$, $pi_l$,
          $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
        quad Gamma tack.r beta >= beta'$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v_c, v'_c)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-SharedBorrow],
      $v = #avsb($ell$, $P$, $alpha$, $tau$)
        quad v' = #avsb($ell$, $P$, $beta$, $tau'$)$,
      $Gamma tack.r alpha >= beta
        quad Gamma tack.r tau ssubtype tau'$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-MutableLoan],
      $v = #avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$,
      $v' = #avml($ell$, $alpha_"&"$, $beta$, $tau'_"&"$, $tau'_f$)$,
      $Gamma tack.r alpha <= beta
        quad #jeqssubtype(
          $Gamma."kill"(alpha_"&")$, $tau_"&"$, $tau'_"&"$)$,
      $#kw("PartialSubtype") (
          Gamma."kill"(beta), tau'_"&", tau'_f)
        quad #kw("PartialSubtype") (
          Gamma."kill"(beta), tau_f, tau'_f)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-VirtualMutableLoan],
      $v = #avvml($alpha_"&"$, $alpha$, $v_i$, $tau_"&"$, $tau_f$)$,
      $v' = #avvml($alpha_"&"$, $beta$, $v'_i$, $tau'_"&"$, $tau'_f$)$,
      $Gamma tack.r alpha <= beta
        quad #jeqssubtype(
          $Gamma."kill"(alpha_"&")$, $tau_"&"$, $tau'_"&"$)$,
      $#kw("PartialSubtype") (
          Gamma."kill"(beta), tau'_"&", tau'_f)
        quad Gamma."kill"(beta) tack.r
          tau'_"&" ssubtype tau'_f
        quad #kw("PartialSubtype") (
          Gamma."kill"(beta), tau_f, tau'_f)$,
      $#kw("PartialSubtype") (
          Gamma."kill"(beta), Omega, Lambda, v_i, v'_i)
        quad #kw("PartialSubtypeVT") (
          Gamma."kill"(beta), Omega, v'_i, tau'_f)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-SharedLoan],
      $v = #avsl($ell$, $alpha$, $v_i$)
        quad v' = #avsl($ell$, $beta$, $v'_i$)$,
      $Gamma tack.r alpha <= beta
        quad #kw("PartialSubtype") (Gamma, Omega, Lambda, v_i, v'_i)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-Box],
      $v = #avbox($v_i$) quad v' = #avbox($v'_i$)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v_i, v'_i)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-Tuple],
      $v = (v_0, v_1) quad v' = (v'_0, v'_1)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v_0, v'_0)$,
      $#kw("PartialSubtype") (
        Gamma, Omega, Lambda union #loansOf($v'_0$), v_1, v'_1)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-Bot],
      $v = v_i quad v' = #avbot($#psome($v'_i$)$, $tau$)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v_i, v'_i)
        quad #kw("PartialForgettable") (Gamma, Omega, emptyset, v'_i)$,
      $#jtobc($v'_i$, $tau'$) quad #jcompat($tau'$, $tau$)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-Bot-Bot-Empty],
      $v = #avbot($#pnone$, $tau$)
        quad v' = #avbot($#pnone$, $tau_b$)$,
      $#jcompat($tau$, $tau_b$)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-Bot-Bot-Same-Value],
      $v = #avbot($#psome($v_i$)$, $tau$)
        quad v' = #avbot($#psome($v_i$)$, $tau_b$)$,
      $#jcompat($tau$, $tau_b$)
        quad #jtobc($v_i$, $tau_i$)
        quad #jcompat($tau_i$, $tau_b$)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-Bot-Bot-Value],
      $v = #avbot($#psome($v_i$)$, $tau$)
        quad v' = #avbot($#psome($v'_i$)$, $tau_b$)$,
      $#jcompat($tau$, $tau_b$)
        quad #kw("PartialSubtype") (Gamma, Omega, Lambda, v_i, v'_i)$,
      $#kw("PartialForgettable") (Gamma, Omega, emptyset, v'_i)
        quad #jtobc($v'_i$, $tau'$) quad #jcompat($tau'$, $tau_b$)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-MutableLoan-Right],
      $v = v_i
        quad v' = #avvml($alpha_"&"$, $alpha$, $v'_i$, $tau_"&"$, $tau_f$)$,
      $Gamma tack.r alpha_"&" <= alpha
        quad #kw("PartialSubtype") (
          Gamma."kill"(alpha), tau_"&", tau_f)
        quad Gamma."kill"(alpha) tack.r tau_"&" ssubtype tau_f$,
      $#kw("PartialSubtype") (
          Gamma."kill"(alpha), Omega, Lambda, v_i, v'_i)
        quad #kw("PartialSubtypeVT") (
          Gamma."kill"(alpha), Omega, v'_i, tau_f)$,
      $#kw("PartialForgettable") (Gamma, Omega, alpha, v_i)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
    $ #nrule(
      name: [PartialSubtype-SharedLoan-Right],
      $v = v_i quad v' = #avsl($ell$, $alpha$, $v'_i$)
        quad ell in.not Lambda$,
      $#kw("PartialSubtype") (
        Gamma, Omega, Lambda union {ell}, v_i, v'_i)$,
      $#kw("PartialSubtype") (Gamma, Omega, Lambda, v, v')$,
    ) $,
  ),
  caption: [#llbca partial value-subtyping rules],
)

Write

$
  #kw("PartialSubtypeVT") (Gamma, Omega, v, tau)
$

for the corresponding value-to-BC-type view. Its mutable-borrow rule likewise
looks up the matching mutable loan, compares the stored and target promises
by compatibility, and recursively checks the current value. This is exactly
the promise condition of BC partial subtyping, so the mutable-borrow fragment
can contribute the corresponding BC partial-subtyping constructor. Matching
loan linkage, including $beta <= alpha_"&"$, remains a separate
`PartialMutBorrowLinked` obligation. The complete `PartialSubtypeVT`
relation is strictly more structural than `PartialHasType`: in particular
its virtual-bottom, VML-skip, and shared-borrow rules are not generally
packagable as `PartialHasType`. Recursive promise coherence is re-established
only by the local restoration theorem, using ordinary subtyping from the
matching `relatedMutb` contract and the selected target; it is not stored in
this ending-stable structural judgement. Other rules retain the ordinary
ownership-sensitive directions; in particular there is no rule that turns a
real bottom current value into an initialized value.
Virtual bottoms with a hidden value may be entered recursively; real bottoms
with no hidden value may not.

The auxiliary predicate used by `PartialSubtypeVT-Typed` is:

$
  #kw("PartialMutBorrowLinked") (Gamma, Omega, v)
  &::= forall Q ell beta tau_p v_c,
    #jreadty($v$, $Q$, $#avmb($ell$, $beta$, $tau_p$, $v_c$)$)
    arrow.r.double \
  &quad exists pi_l alpha_"&" alpha tau_"&" tau_f,
    #jread($Omega$, $pi_l$,
      $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
    and (Gamma tack.r beta <= alpha_"&").
$

The complete value-to-type rules are:

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [PartialSubtypeVT-Typed],
      $#jtobc($v$, $tau_v$)
        quad #kw("PartialSubtype") (Gamma, tau_v, tau)$,
      $#kw("PartialMutBorrowLinked") (Gamma, Omega, v)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-Literal],
      $v = v_"lit" quad tau = tau_"lit"
        quad vty(v_"lit") = tau_"lit"$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-Tuple],
      $v = (v_0, v_1) quad tau = (tau_0, tau_1)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v_0, tau_0)
        quad #kw("PartialSubtypeVT") (Gamma, Omega, v_1, tau_1)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-MutableBorrow],
      $v = #avmb($ell$, $beta$, $tau_p$, $v_c$)
        quad tau = #tmutb($gamma$, $tau'_p$, $tau'_c$)$,
      $#jread($Omega$, $pi_l$,
          $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$)
        quad Gamma tack.r beta >= gamma$,
      $#jcompat($tau_p$, $tau'_p$)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v_c, tau'_c)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-SharedBorrow],
      $v = #avsb($ell$, $P$, $alpha$, $tau_b$)
        quad tau = #tshrb($beta$, $tau'$)$,
      $#jread($Omega$, $pi_l$, $#avsl($ell$, $alpha'$, $v_l$)$)$,
      $#jplaceval($Gamma$, $Omega$, $pi_l$, $v_l$, $P$,
        $#kderef($beta$)$, $v'$, $pi'$)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v', tau')
        quad Gamma tack.r beta <= alpha'$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-MutableLoan],
      $v = #avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)
        quad tau = #tmutl($beta$, $tau'$)$,
      $Gamma tack.r alpha <= beta
        quad #kw("PartialSubtype") (
          Gamma."kill"(beta), tau_f, tau')$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-VirtualMutableLoan],
      $v = #avvml($alpha_"&"$, $alpha$, $v_i$, $tau_"&"$, $tau_f$)
        quad tau = #tmutl($beta$, $tau'$)$,
      $Gamma tack.r alpha <= beta
        quad #kw("PartialSubtype") (
          Gamma."kill"(beta), tau_f, tau')$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-VirtualMutableLoan-Skip],
      $#kw("PartialSubtypeVT") (Gamma, Omega, v_i, tau)$,
      $#kw("PartialSubtypeVT") (
        Gamma, Omega,
        #avvml($alpha_"&"$, $alpha$, $v_i$, $tau_"&"$, $tau_f$), tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-SharedLoan],
      $v = #avsl($ell$, $alpha$, $v_i$)
        quad tau = #tshrl($beta$, $tau'$)$,
      $Gamma tack.r alpha <= beta
        quad #kw("PartialSubtypeVT") (Gamma, Omega, v_i, tau')$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-Box],
      $v = #avbox($v_i$) quad tau = #tbox($tau'$)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v_i, tau')$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-Bot-Bot],
      $v = #avbot($v^?$, $tau_0$) quad tau = #tbot($tau_b$)
        quad #jcompat($tau_0$, $tau_b$)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-Bot-Enter],
      $v = #avbot($#psome($v_i$)$, $tau_0$)
        quad #kw("PartialForgettable") (
          Gamma, Omega, emptyset, v_i)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v_i, tau_0)
        quad #jcompat($tau_0$, $tau$)$,
      $#kw("PartialSubtype") (Gamma, #tbot($tau_0$), tau)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-Bot],
      $tau = #tbot($tau_b$)
        quad #kw("PartialForgettable") (
          Gamma, Omega, emptyset, v)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau_v)$,
      $#jcompat($tau_v$, $tau_b$)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-MutableBorrow-Dead-Right],
      $tau = #tmutb($alpha$, $tau_p$, $tau_c$)
        quad #kw("PartialSubtypeVT") (Gamma, Omega, v, tau_0)$,
      $Gamma tack.r #ldead($alpha$)
        quad #jcompat($tau_0$, $#tmutb($alpha$, $tau_p$, $tau_c$)$)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-SharedBorrow-Dead-Right],
      $tau = #tshrb($alpha$, $tau_b$)
        quad #kw("PartialSubtypeVT") (Gamma, Omega, v, tau_0)$,
      $Gamma tack.r #ldead($alpha$)
        quad #jcompat($tau_0$, $#tshrb($alpha$, $tau_b$)$)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-MutableLoan-Dead-Left],
      $v = #avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)
        quad Gamma tack.r #ldead($alpha$)$,
      $#kw("PartialSubtype") (Gamma, tau_f, tau)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-SharedLoan-Dead-Left],
      $v = #avsl($ell$, $alpha$, $v_i$)
        quad Gamma tack.r #ldead($alpha$)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v_i, tau)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-MutableLoan-Right],
      $tau = #tmutl($alpha$, $tau'$)$,
      $#kw("PartialSubtypeVT") (
          Gamma."kill"(alpha), Omega, v, tau')
        quad #kw("PartialForgettable") (Gamma, Omega, alpha, v)$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
    $ #nrule(
      name: [PartialSubtypeVT-SharedLoan-Right],
      $tau = #tshrl($alpha$, $tau'$)
        quad #kw("PartialSubtypeVT") (Gamma, Omega, v, tau')$,
      $#kw("PartialSubtypeVT") (Gamma, Omega, v, tau)$,
    ) $,
  ),
  caption: [#llbca partial value-to-type subtyping rules],
)

For a mutable loan
$#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$, define:

$
  #kw("PartiallyRestorable") (
    Gamma, Omega, Lambda, alpha, v, tau_"&", tau_f)
  &::= #kw("PartialForgettable") (Gamma, Omega, alpha, v)
    and exists v_r,
    #kw("PartialSubtype") (Gamma, Omega, Lambda, v, v_r)
    and #jshared_type($Gamma."kill"(alpha)$, $Omega$, $v_r$, $tau_"&"$)
    and #kw("PartialSubtypeVT") (
      Gamma."kill"(alpha), Omega, v_r, tau_f).
$

The same $v_r$ satisfies the loan's shared and partial future contracts.
This certificate is constructed for a selected mutable-ending step; it is not
stored recursively at every mutable borrow in the global invariant.

This certificate does not imply exact `ToBC v_r τ_f`, nor does it need to.
`mwe-keep-loan-ending-hastype-not-vmltyped.lean` exhibits a literal with all
the current partial/ending premises at a bottom future but no value ending to
an exact representative of that future. The persistent `VmlTyped` contract is
therefore future-only `HasType` under the killed current lifetime, and
`ReorgEnd-MutBorrow-KeepLoan` preserves its ending-aware counterpart.

Partial forgettability is written:

$
  #kw("PartialForgettable") (Gamma, Omega, alpha^?, v).
$

Its structural rules follow #llbca values. The mutable-borrow rule for
$#avmb($ell$, $beta$, $tau_p$, $v_c$)$ looks up its matching mutable loan and
requires:

$
  #kw("PartialSubtypeVT") (
    Gamma."kill"(beta)."kill"(alpha), Omega, v_c, tau_f)
  quad
  #kw("PartialForgettable") (Gamma, Omega, beta, v_c).
$

The stored $tau_p$ is irrelevant. Outer concrete loans still require their
operative lifetime to be dead. Shared-loan and virtual-bottom payloads are traversed. VML payloads are also
traversed locally: inner VML forgettability checks the hidden value after
killing the VML's current lifetime.

The complete value rules are:

```text
PartialForgettable-Literal / Tuple / Box
  structurally recurse over the corresponding components

PartialForgettable-MutableLoan
  v = ML ℓ α_s α τ_s τ_f
  BCPartialForgettable Γ track (ML α τ_f)
  ----------------------------------------
  PartialForgettable Γ Ω track v

PartialForgettable-MutableBorrow
  v = MB ℓ β τ_p v_c
  Ω[π_l] = ML ℓ α_s α τ_s τ_f
  PartialSubtypeVT ((Γ.kill β).kill α) Ω v_c τ_f
  PartialForgettable Γ Ω (some β) v_c
  ------------------------------------------------
  PartialForgettable Γ Ω track v

PartialForgettable-VirtualMutableLoan-Outer
  v = VML α_s α v_inner τ_s τ_f
  BCPartialForgettable Γ none (ML α τ_f)
  PartialForgettable Γ Ω none v_inner
  ------------------------------------------
  PartialForgettable Γ Ω none v

PartialForgettable-VirtualMutableLoan-Inner
  v = VML α_s α v_inner τ_s τ_f
  BCPartialForgettable Γ (some β) (ML α τ_f)
  PartialForgettable (Γ.kill α) Ω (some β) v_inner
  --------------------------------------------------
  PartialForgettable Γ Ω (some β) v

PartialForgettable-SharedLoan
  v = SL ℓ α v_inner
  BCPartialForgettable Γ track (SL α toBC(v_inner))
  PartialForgettable Γ Ω track v_inner
  ---------------------------------------------
  PartialForgettable Γ Ω track v

PartialForgettable-SharedBorrow
  every shared borrow is partially forgettable

PartialForgettable-Bot-None
  every real bottom is partially forgettable

PartialForgettable-Bot-Some
  v = bot(some v_inner, τ)
  PartialForgettable Γ Ω track v_inner
  -------------------------------------
  PartialForgettable Γ Ω track v
```

Canonical #llbca forgettability implies the simulation-side partial
forgettability judgement. In the mutable-borrow case,
`Forgettable-MutableBorrow` already carries
`PartialHasType` at the matching loan's $tau_f$ after killing $beta$ and
$alpha$. `PartialHasType` implies `PartialSubtypeVT` by
`PartialSubtypeVT-Typed`, so the canonical premise directly supplies the
simulation-side partial future-type premise.

For scheduled borrows, `all_endable` supplies current-to-promise subtyping in
$Gamma_d$. Composing it with `relatedMutb`'s
$tau_p <= tau_"&" <= tau_f$ initializes the same retargeting construction in
the killed context.

BC partial subtyping, partial value typing, partial restoration, and partial
forgettability are proved
simultaneously monotone and stable under lifetime ending. Mutable-borrow
promises need no endpoint alignment: the ended matching loan supplies the
authoritative shared and future endpoints.

The frozen BC mutable-loan rules introduce a separate semantic blocker:
BC subtyping is not transitive. Let $alpha$ be dead and let $beta$, $delta$,
$kappa$, and $epsilon$ be distinct live lifetimes in a context with no
constraints. Choose a payload $v$ that is forgettable after killing $beta$,
because a nested borrow at $beta$ becomes dead, but is not forgettable after
killing $alpha$, where that nested borrow remains live. Then the following
derivations exist:

$
  "ML" alpha v
  <=
  "ML" beta v
  <=
  "ML" delta ("ML" beta v).
$

The first step uses `Subtype-MutableLoan`: the dead-left lifetime rule gives
$alpha <= beta$, and the payload premise is reflexive under
`Γ.kill β`. The second step uses
`Subtype-MutableLoan-Right`, whose source-forgettability premise is available
under `Γ.kill β`. A direct derivation can only use:

- `Subtype-MutableLoan`, which requires
  $v <= "ML" beta v$ under `Γ.kill δ`, but the source is not
  forgettable there; or
- `Subtype-MutableLoan-Dead-Left`, which removes the dead outer $alpha$ but
  still requires $v <= "ML" beta v$ in $Gamma$, where the same source
  forgettability premise is unavailable; or
- `Subtype-MutableLoan-Right`, which requires
  `Forgettable` for the complete source loan while tracking $delta$, but its
  inner premise is checked under `Γ.kill α` and fails.

Thus the killed recursive context selected by `Subtype-MutableLoan` is not
stable under composition with the guarded right-introduction rule. This is
not only a missing induction lemma: the compiling counterexample is
`lean/informal-proof/mwe-mutable-loan-transitivity-gap.lean`. The same file
proves the corresponding non-transitivity result for `BCPartialSubtype`:
the partial mutable-loan and partial right-introduction rules use the same
killed contexts and source partial-forgettability gate. It also proves that
both canonical and partial forgettability fail to be preserved backward
through these source-to-middle derivations: the middle loan is forgettable
while tracking $delta$, but the source loan is not.

When a mutable borrow is selected for ending, its partial future-type
certificate, `all_endable`'s current-to-promise evidence, and the matching
`relatedMutb` contract construct the retargeted shared/future witness.
They do *not* in general imply the remaining source
`PartialForgettable(Gamma, Omega, alpha, v)` premise of
`PartiallyRestorable`.

This is a semantic blocker for `ReorgEnd-MutBorrow-KeepLoan`. Consider a
scheduled borrow `MB ell beta tau_p v` whose matching loan is
`ML ell alpha_s alpha tau_s tau_f`, with `beta, alpha_s` ending and `alpha`
surviving. Let `tau_p = tau_s = tau_f = toBC(v)`, so `all_endable` and every
matching-loan future contract are reflexive. The current value `v` may contain
an unscheduled nested mutable borrow whose current type is compatible with,
but not partially below, its matching loan future. Such a value is well-typed,
has no pending lifetime from the selected group, and satisfies the required
future/shared certificates, but is not partially forgettable while tracking
`alpha`.

Then `ReorgEnd-MutBorrow-KeepBorrow` is unavailable because `alpha_s` is
dead, `ReorgEnd-MutBorrow-KillLoan` is unavailable because `alpha` is live,
and `ReorgEnd-MutBorrow-KeepLoan` is unavailable because its source
forgettability premise fails. Closing the reorganization theorem therefore
requires an additional invariant/rule argument, not only a proof repair.

The same missing recursive certificate affects
`ReorgEnd-MutBorrow-KeepBorrow` when `alpha_s` survives. That rule can fire
operationally, but it stores
`MB ell alpha_s tau_p v` inside a virtual bottom. Preserving even
`VirtualBottomPartiallyForgettable` requires
`PartialForgettable(Gamma, Omega, alpha_s, v)`, which is likewise not implied
by readiness or the current invariant. Thus both surviving-loan branches need
a stronger source-restorability condition.

The ordinary contravariant promise premise of `Subtype-MutableBorrow`,
$tau'_p <= tau_p$, is essential to this completeness argument. For a
reachable source borrow, `relatedMutb` supplies $tau_p <= tau_"&" <= tau_f$,
so every retargeted promise remains below the matching loan's future.
Ordinary BC subtyping recursively checks nested mutable-borrow promises;
neither compatibility nor partial subtyping does so. This supplies the
type-level current-to-future chain used by `Forgettable-MutableBorrow`.
Preservation of `PartialMutBorrowLinked` separately supplies matching loans
for nested concrete mutable borrows; both components are needed to construct
its `PartialHasType` premise.

`PartialSubtypeVT-Bot-Enter` does not expose a hidden payload directly at an
arbitrary target. It requires the payload to be partially forgettable and
partially typed at the bottom annotation `τ_0`; the annotation must be
compatible with the conclusion type, and the exact BC bottom `⊥ τ_0` must
partially subtype the conclusion. Thus a virtual bottom cannot justify the
partial future type of a non-bottom merely by recursively typing its hidden
payload. `PartialSubtypeVT-Bot` likewise requires the complete source value
to be partially forgettable before assigning it a bottom target; compatibility
alone is not permission to hide a non-droppable value.

The pre-ending `CoreSimInvariant` uses canonical `AnonDroppable` and
canonical virtual-bottom payload forgettability inside `WellTyped`; it also
stores `VirtualBottomPartiallyForgettable` for partial retargeting. Source
`Eval-Assign` and ordinary `Subtype-Bot` therefore retain their canonical
environment-aware premises. Ending initialization converts canonical
anonymous and virtual-bottom droppability to `EndingForgettable` witnesses.

The mutable ending rules consume `PartialSubtype` rather than canonical
LLBC^$alpha$ `Subtype` for the current-value retarget. This is sufficient
because the returned value's shared and future contracts are stated
separately, while partial subtyping is the relation stable under earlier
out-of-order ending steps.

Before ending starts, the ordinary invariant retains canonical
virtual-bottom and anonymous forgettability because the BC subtype prepass
still constructs canonical LLBC^$alpha$ `Subtype` derivations. Ending
initialization converts these certificates to ending-aware forgettability,
while partial retargeting certificates remain available separately. The
ending loop preserves the selected ended endpoints, so terminal cleanup can
recover ordinary droppability directly rather than attempting a false
`PartialForgettable → Forgettable` conversion.

`EndingWellTyped` mirrors the ordinary `WellTyped` judgement structurally.
For a mutable borrow whose lifetime is outside $Alpha$, its rule replaces
current-value typing by `EndingHasType` and current/promise compatibility by
`EndingCompat`. A mutable borrow whose lifetime belongs to $Alpha$ instead
carries its matching mutable loan together with
`PartialSubtypeVT((Gamma.kill alpha), Omega, v_c, tau_f)`, where `alpha` and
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
  partial value-subtyping, shared-view, and ending-aware future-typing
  premises, but the source partial-forgettability premise is not currently
  implied by the invariant; this is the KeepLoan semantic blocker above.
- A VML whose current lifetime is dead is eliminated by
  `ReorgEnd-VirtualMutLoan`. The rule retains its explicit value-subtyping
  premise.
- A pre-existing VML whose fixed lifetime is dead but whose current lifetime
  survives uses `ReorgEnd-VirtualMutLoan-RetargetFixed`.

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

The ending invariant deliberately retains ending-aware, rather than merely
partial, anonymous and virtual-bottom droppability. This avoids the false
`PartialForgettable → Forgettable` implication exhibited by
`mwe-partial-anon-not-droppable.lean`.

The kill-loan and VML rules retain an intermediate future type:

$
  #jtobc($v'$, $tau''_f$)
  quad #jend($Alpha$, $tau''_f$, $tau'_f$)
  quad #jend($Alpha$, $tau_f$, $tau'_f$).
$

Thus the returned value and the old future contract need not be equal before
the terminal type pass; they only have to end at the same target. The
redesigned killed-context subtyping and VML future-typing invariant supply the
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
$#jforgetv($Gamma$, $Omega$, $emptyset$, $v$)$.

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