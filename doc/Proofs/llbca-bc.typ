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
#let pwell_typed(gamma, v) = $#kw("WellTyped") (#gamma, #v)$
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

*Definition (matching mutable loan and borrow).* The promise-to-shared-type,
regular-future, and shared-future judgements are checked in the current
lifetime context. Consumers may weaken these facts to a killed context when
ending a lifetime.

$
  #prelated_mutb($Gamma$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$,
    $beta$, $tau_p$, $tau_c$)
  &::= (Gamma tack.r tau_p subtype tau_"&") \
  &quad and (Gamma tack.r tau_"&" subtype tau_f) \
  &quad and (Gamma tack.r tau_"&" ssubtype tau_f) \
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
immaterial. A virtual bottom also retains the typing fact used to create it:
its hidden value must have the corresponding bottom type.

$
  #pwell_typed($Gamma$, $v_"lit"$) &::= top \
  #pwell_typed($Gamma$, $x$) &::= top \
  #pwell_typed($Gamma$, $(#ov($v_i$))$)
    &::= forall i, #pwell_typed($Gamma$, $v_i$) \
  #pwell_typed($Gamma$,
    $#avml($ell$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$)$) &::= top \
  #pwell_typed($Gamma$, $#avmb($ell$, $alpha$, $tau_p$, $v_c$)$)
    &::= exists tau_c,
      #phas_type($Gamma$, $v_c$, $tau_c$)
      and #jcompat($tau_c$, $tau_p$)
      and #pwell_typed($Gamma$, $v_c$) \
  #pwell_typed($Gamma$,
      $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
    &::= #pwell_typed($Gamma$, $v$) \
  #pwell_typed($Gamma$, $#avsl($ell$, $alpha$, $v$)$)
    &::= #pwell_typed($Gamma$, $v$) \
  #pwell_typed($Gamma$, $#avsb($ell$, $P$, $alpha$, $tau$)$) &::= top \
  #pwell_typed($Gamma$, $#avbox($v$)$)
    &::= #pwell_typed($Gamma$, $v$) \
  #pwell_typed($Gamma$, $#avcons($(#ov($v_f$))$)$)
    &::= forall f, #pwell_typed($Gamma$, $v_f$) \
  #pwell_typed($Gamma$, $#avrl($ell$, $v$)$)
    &::= #pwell_typed($Gamma$, $v$) \
  #pwell_typed($Gamma$, $#avrb($ell$)$) &::= top \
  #pwell_typed($Gamma$, $#avbot($#pnone$, $tau$)$) &::= top \
  #pwell_typed($Gamma$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #jforgetv($Gamma$, $emptyset$, $v$)
      and (exists tau_v,
        #jtobc($v$, $tau_v$) and #jcompat($tau_v$, $tau$))
      and #pwell_typed($Gamma$, $v$).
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
      #pwell_typed($Gamma$, $v$)) \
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

The remaining three additional predicates used by the exact simulation
invariant are:

$
  #pvml_linked($Gamma$, $Omega$)
  &::= forall pi alpha_"&" alpha v tau_"&" tau_f,
    #jread($Omega$, $pi$,
      $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
    arrow.r.double \
  & quad (Gamma tack.r alpha_"&" <= alpha) \
  & quad and (Gamma tack.r tau_"&" subtype tau_f) \
  & quad and (Gamma tack.r tau_"&" ssubtype tau_f), \
  #pvml_typed($Gamma$, $Omega$)
  &::= forall pi alpha_"&" alpha v tau_"&" tau_f,
    #jread($Omega$, $pi$,
      $#avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)$)
    arrow.r.double
    #phas_type($Gamma$, $v$, $tau_f$), \
  #panon_droppable($Gamma$, $Omega$)
  &::= forall b v,
    (((b, v) in Omega."bindings") and b = #kw("anon"))
    arrow.r.double
    #jforgetv($Gamma$, $emptyset$, $v$).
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

Here $Omega."bindings"$ is the ordered sequence of binder/value pairs in the
environment; binders are either named or anonymous, and
$#pcons_anon($v$, $Omega$)$ prepends the pair $(#kw("anon"), v)$.

$
  #pcore_sim_invariant($Gamma$, $H$, $Omega$)
  &::= #penv_wf($Gamma$, $#pcons_anon_list($H$, $Omega$)$) \
  &quad and #pvml_linked($Gamma$, $#pcons_anon_list($H$, $Omega$)$) \
  &quad and #pvml_typed($Gamma$, $#pcons_anon_list($H$, $Omega$)$) \
  &quad and #panon_droppable($Gamma$, $Omega$), \
  #psim_invariant($Gamma$, $H$, $Omega$)
  &::= #pcore_sim_invariant($Gamma$, $H$, $Omega$) \
  &quad and #pborrow_acyclic($#pcons_anon_list($H$, $Omega$)$).
$

*Theorem (virtual mutable-loan direct retargeting).* Assume
$Gamma tack.r alpha <= beta$ and:

$
  Gamma tack.r tau_"&" <= tau_f
  quad Gamma tack.r tau_"&" ssubtype tau_f
  quad #phas_type($Gamma$, $v$, $tau_f$).
$

Then the VML can evolve its current lifetime directly:

$
  Gamma, Lambda tack.r
    #avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)
    <=
    #avvml($alpha_"&"$, $beta$, $v$, $tau_"&"$, $tau_f$).
$

The proof uses `Subtype-VirtualMutableLoan` with reflexive almost-equal shared
subtyping, reflexive inner-value subtyping, and the contracts supplied directly
in $Gamma$. No killed-context wrapper is needed.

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
  #phas_type($Gamma$, $v$, $tau_p$)
  quad Gamma tack.r tau_p subtype tau_"&"
  quad Gamma tack.r tau_"&" subtype tau_f
  quad Gamma tack.r tau_"&" ssubtype tau_f.
$

Then there exists a value $v'$ such that:

$
  Gamma, #loansOf($Omega$) tack.r v subtype v'
  quad #phas_type($Gamma$, $v'$, $tau_f$)
  quad #pshared_type($Gamma$, $Omega$, $v'$, $tau_"&"$).
$

The same witness $v'$ satisfies both future typing and the shared-view
conclusion in $Gamma$. Consumers that end $alpha$ may weaken these facts to
$Gamma."kill"(alpha)$.

The lifetime $alpha$ is the current mutable-loan lifetime whose death exposes
the future type. The regular and shared future contracts, resulting future
typing, and shared view remain valid under $Gamma$ and therefore also after
killing $alpha$.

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
current operational environment. No normalized shadow environment is
maintained.

The invariant contains:

- ending-aware well-typedness, mutable contracts, mutable promises,
  shared-view facts, VML linking/typing, and anonymous droppability;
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

The relaxed invariant similarly carries ending-aware forgettability and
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

`EndingWellTyped` mirrors the ordinary `WellTyped` judgement structurally.
For a mutable borrow whose lifetime is outside $Alpha$, its rule replaces
current-value typing by `EndingHasType` and current/promise compatibility by
`EndingCompat`. A mutable borrow whose lifetime belongs to $Alpha$ instead
carries ordinary `HasType` directly at its promise type; such a borrow must be
eliminated before terminal cleanup and therefore needs no terminal
current-type compatibility certificate. The loop invariant separately carries
the stronger `EndingHasType` promise certificate required by the operational
ending rules. Its virtual-bottom rule
uses `EndingForgettable`, `EndingCompatible`, and recursively
`EndingWellTyped` for the payload. The mutable-borrow current value is also
recursively `EndingWellTyped`; its `EndingHasType` target is the same
existential current type used by the corresponding `EndingCompat`
certificate. All other constructors remain structural.

The individual rules deliberately impose no outer-before-inner ordering.
`ReorgEnd-SharedBorrow` may end a shared borrow inside another borrow or its
own shared loan, and `ReorgEnd-SharedLoan` may unwrap a shared loan before its
borrows are removed. Such steps may temporarily break the ordinary matching
clauses, which is why the relaxed invariant distinguishes scheduled
$Alpha$-components from surviving components. BC `all_endable` now permits a
surviving enclosing borrow precisely when the affected mutable borrow is
forgettable after killing $Alpha$.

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
  value-subtyping and shared-view premises. The source and future typing
  premises use `EndingHasType`, because inner-first ending may already have
  replaced nested components by bottoms.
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
judgement only cleans the embedded BC-type fields. The conversion proof uses the element-wise
lifting lemma:

$
  #pnolft($Alpha$, $v$)
  quad #jend($Alpha$, $v."toBC"$, $tau'$)
  arrow.r.double
  exists v',
    #jend($Alpha$, $v$, $v'$)
    quad #jtobc($v'$, $tau'$).
$

Its pointwise environment version turns
$#jend($Alpha$, $Omega'_l."toBC"$, $Omega'_r$)$ into an environment
$Omega''_l$ satisfying $#jend($Alpha$, $Omega'_l$, $Omega''_l$)$ and
$Omega''_l."toBC" = Omega'_r$. This $Omega''_l$ is the conclusion of
`Reorg-EndLifetimes`.

The kill-loan and VML rules use an intermediate future type:

$
  #jtobc($v'$, $tau''_f$)
  quad #jend($Alpha$, $tau''_f$, $tau'_f$)
  quad #jend($Alpha$, $tau_f$, $tau'_f$).
$

Thus the returned value and the old future contract need not be equal before
the terminal type pass; they only have to end at the same target. This avoids
the inconsistent requirement that a value still be typed at the old future
type while converting exactly to its already-ended form.

The individual ending rules do not require
$#pnolft($Alpha$, $v'$)$. A returned value may still contain scheduled inner
components. The chosen loop ends them later, and
$#pnolft($Alpha$, $Omega'_l$)$ is derived only when the global pending count
reaches zero.

The global subtype premise asserting that the source environment subtypes
every $Omega'$ satisfying
$#jend($Alpha$, $Omega_l."toBC"$, $Omega'$)$ is not
needed as a separate induction invariant if retarget completeness is invoked
locally from `all_endable` and the VML typing clauses. It may still be useful
as a derived summary lemma.

The mutable-borrow promise certificate is supplied by the BC `all_endable`
derivation in $Gamma_d$, not by compatibility alone. During the loop it
contains both ending-aware typing and ending-aware forgettability, because
`ReorgEnd-MutBorrow-KeepBorrow` retains the mutable borrow inside a virtual
bottom.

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
$#jforgetv($Gamma$, $emptyset$, $v$)$.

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