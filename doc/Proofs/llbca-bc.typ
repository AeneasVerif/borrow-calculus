#import "../helpers.typ": *
#import "llbc.typ": *
#import "llbca.typ": *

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
- transitivity of subtyping

- copy: mask and subtyping
- shared borrows: mask and subtyping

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
#let panon_droppable(gamma, omega) = $#kw("AnonDroppable") (#gamma, #omega)$
#let psim_invariant(gamma, held, omega) = $#kw("SimInvariant") (#gamma, #held, #omega)$
#let pcons_anon(v, omega) = $#kw("consAnon") (#v, #omega)$
#let pcons_anon_list(held, omega) = $#kw("consAnonList") (#held, #omega)$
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
judgement is checked after killing the fixed shared lifetime. The relations
between the shared and future types are checked after killing the current loan
lifetime.

$
  #prelated_mutb($Gamma$, $alpha_"&"$, $alpha$, $tau_"&"$, $tau_f$,
    $beta$, $tau_p$, $tau_c$)
  &::= (Gamma."kill"(alpha_"&") tack.r tau_p subtype tau_"&") \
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
    &::= #phas_type($Gamma$, $v$, $#tbot($tau$)$)
      and #pwell_typed($Gamma$, $v$).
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
      and #kw("disjoint") (pi_l, pi_b)
      and (Gamma tack.r alpha <= beta)
      and #jplaceval($Omega$, $pi_l$, $v_l$, $P$, $#kimmut$, $v'$, $pi'$)
      and #pshared_type($Gamma$, $Omega$, $v'$, $tau_b$)).
$

The three additional predicates used by the exact simulation invariant are:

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
  #panon_droppable($Gamma$, $Omega$)
  &::= forall b v,
    (((b, v) in Omega."bindings") and b = #kw("anon"))
    arrow.r.double
    (exists tau, #phas_type($Gamma$, $v$, $#tbot($tau$)$)).
$

Finally, if $#pcons_anon_list($H$, $Omega$)$ prefixes the held values $H$ as anonymous
bindings, the exact simulation invariant is:

$
  #pcons_anon_list($[]$, $Omega$) &::= Omega, \
  #pcons_anon_list($v :: H$, $Omega$)
    &::= #pcons_anon($v$, $#pcons_anon_list($H$, $Omega$)$).
$

Here $Omega."bindings"$ is the ordered sequence of binder/value pairs in the
environment; binders are either named or anonymous, and
$#pcons_anon($v$, $Omega$)$ prepends the pair $(#kw("anon"), v)$.

$
  #psim_invariant($Gamma$, $H$, $Omega$)
  &::= #penv_wf($Gamma$, $#pcons_anon_list($H$, $Omega$)$) \
  &quad and #pvml_linked($Gamma$, $#pcons_anon_list($H$, $Omega$)$) \
  &quad and #pvml_typed($Gamma$, $#pcons_anon_list($H$, $Omega$)$) \
  &quad and #panon_droppable($Gamma$, $Omega$).
$

*Theorem (virtual mutable-loan wrapper retargeting).* Assume
$Gamma tack.r alpha <= beta$ and:

$
  quad Gamma."kill"(beta) tack.r tau_f <= tau'_f
  quad Gamma tack.r tau'_f.
$

Then:

#let old-vml = avvml($alpha_"&"$, $alpha$, $v$, $tau_"&"$, $tau_f$)

$
  Gamma, Lambda tack.r
    #old-vml
    <=
    #avvml(
      $beta$, $beta$,
      old-vml,
      $tau'_f$, $tau'_f$
    ).
$

Indeed, killing $beta$ also kills $alpha$. Therefore the inner VML, whose BC
conversion is #tmutl($alpha$, $tau_f$), has type $tau'_f$ because the BC rule
`Subtype-MutableLoan-Dead-Left` applies inside the `HasType` premise. The generalized
`Subtype-MutableLoan-Right` rule then introduces the outer reflexive VML.

This wrapper construction is required for completeness. A stronger claim
that one can always evolve $tau_"&"$ to a shared type satisfying both target
contracts is false: regular subtyping may introduce a live shared-loan
wrapper, while reverse shared subtyping cannot remove that wrapper unless its
lifetime is dead. The outer VML preserves old observations by
`SharedSubtype-VirtualMutableLoan-Skip`, without changing the inner shared
contract.

*Theorem (retargeting to the future type while preserving the shared
view).* Let $v$ be a value reachable in a well-formed environment. Assume:

$
  #penv_wf($Gamma$, $Omega$)
  quad #pvml_linked($Gamma$, $Omega$)
  quad #pvml_typed($Gamma$, $Omega$)
  quad #jread($Omega$, $rho$, $v$)
  quad Gamma tack.r tau_f,
$

and:

$
  #phas_type($Gamma$, $v$, $tau_p$)
  quad Gamma tack.r tau_p subtype tau_"&"
  quad Gamma."kill"(alpha) tack.r tau_"&" subtype tau_f
  quad Gamma."kill"(alpha) tack.r tau_"&" ssubtype tau_f.
$

Then there exists a value $v'$ such that:

$
  Gamma, #loansOf($Omega$) tack.r v subtype v'
  quad #phas_type($Gamma."kill"(alpha)$, $v'$, $tau_f$)
  quad #pshared_type($Gamma."kill"(alpha)$, $Omega$, $v'$, $tau_"&"$).
$

The same witness $v'$ must satisfy both the killed-context future typing and
the shared-view conclusion. It need not convert exactly to $tau_f$: concrete
loans may remain in $v'$ and become subtypes of their future types after
$alpha$ is killed.

For an existing VML, the witness may be a reflexive outer VML containing the
old VML. Killing the new current lifetime makes the old mutable-loan
conversion typable by dead-left subtyping, while shared subtyping skips the
outer wrapper and retains the old shared observation.

The lifetime $alpha$ is the current mutable-loan lifetime whose death exposes
the future type. The regular typing and promise-to-shared premise remain under
$Gamma$; the shared-to-future premises and the resulting shared view are
checked under $Gamma."kill"(alpha)$.

The killed context in the future-typing conclusion is necessary. In the VML
wrapper case, $v'$ converts to a mutable-loan type whose dead-left elimination
is available only after killing the wrapper's current lifetime.

/*

```
LftCtx.wellFormed Gamma :=
  Gamma.frozen included in Gamma.live
```

```
relatedMutb Gamma alpha tau beta tau_p tau_c tau_s? :=
  Gamma.kill alpha |- tau_p <= tau /\ tau_c ~ tau_p /\
  Gamma |- beta <= alpha /\
  Gamma |- beta
```

```
Value.allLive Gamma tau :=
  ... -- recurse in the value (including both promised and current types, but ignoring bottom types - lifetimes in bottom types don't count) and check that all lifetimes referred to in the types are in Gamma.live

Env.allLive Gamma Omega :=
  ... -- for all binders in Omega: the value/type satisfies Value.allLive
```

TODO: wellTyped: this is defined recursively. One of the interesting cases is for the mutable borrows:
```
Gamma |- v <= tau_c
tau_c ~ tau_p
============
Gamma |- wellTyped (MB ell (tau_p|tau_c) v)
```

Remark: <&= stands for the shared subtyping relation.

For Gamma a lifetime context and Omega an LLBC^$alpha$ state:
```
Env.wellFormed Gamma Omega :=
  -- Lifetimes
  Gamma.wellFormed /\
  -- Bindings
  forall x -> v binding in Omega, wellTyped v /\
  -- Relation between mutable loans and borrows
  (forall pi_l l alpha tau, |- Omega[pi_l] = ML l alpha tau =>
   exists pi_b beta tau_p tau_c v, |- Omega[pi_b] = MB l beta (tau_p|tau_c) v /\
   disjoint pi_l pi_b /\
   relatedMutb Gamma alpha tau beta tau_p tau_c) /\
  (forall pi_b beta tau_p tau_c v, |- Omega[pi_b] = MB l beta (tau_p|tau_c) v =>
   exists pi_l l alpha tau, |- Omega[pi_l] = ML l alpha tau /\
   disjoint pi_l pi_b /\
   relatedMutb Gamma alpha tau beta tau_p tau_c) /\
   -- For every borrow, promise type and current type are compatible
   (forall pi_b beta tau_p tau_c v, |- Omega[pi_b] = MB l beta (tau_p|tau_c) v => |- tau_p ~ tau_c)
   -- All lifetimes used are live
   Env.allLive Gamma Omega /\
   -- Unicity of mutable loan/mutable borrow
   (forall pi l apha tau pi' alpha' tau',
    |- Omega[pi] = ML l alpha tau => |- Omega[pi'] = ML l alpha' tau' => pi' = pi)
   (forall pi l apha v tau_p tau_c pi' alpha' v' tau'_p tau'_c,
    |- Omega[pi] = MB l alpha v (tau_p|tau_c) => |- Omega[pi'] = MB l alpha' v' (tau'_p|tau'_c) =>
    pi' = pi)
  -- Shared borrows/loans: for each shared borrow, there exists a corresponding shared loan
  (forall pi_b alpha tau_b, |- Omega[pi_b] = SB l proj alpha tau_b =>
   exists pi_l l beta tau v v', |- Omega[pi_l] = SL l beta tau v /\
   disjoint pi_l pi_b /\
   Gamma |- alpha <= beta /\
   |- v[proj] = v' /\
   Gamma |- v' <&= tau_b) /\
  -- TODO: unicity of shared loans (similar to unicity of mutable borrows/loans) - note that shared borrows are not unique

LftCtx.wellFormed Gamma :=
  (forall alpha beta, Gamma |- alpha => Gamma |- alpha <= beta => Gamma |- beta)
```

*/

== Exact simulation

The conversion $Omega."toBC"$ discards anonymous bindings and converts the value of every named
binding. Typed-binder annotations are ignored. The simulation therefore does not track a separate
BC input environment: the BC execution starts directly from $Omega."toBC"$.

Intermediate operand results are held in a distinguished prefix. They are stored using anonymous
binders as an implementation device, but are not persistent anonymous values and need not be
droppable. Persistent anonymous values in the base environment must satisfy
$Gamma tack.r v <= bot$.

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


== Reorg

End lifetime: TODO