#import "../helpers.typ": *
== Reorganization <sec-reorganization>

The reorganization judgement $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$
describes how the lifetime context and environment can be modified by ending borrows and loans
between evaluation steps. This is a non-deterministic relation: properly choosing which sequence of
reorganizations to apply is part of the borrow-checking implementation.

To define what it means to end a set of lifetimes, we need several auxiliary definitions.

*Definition ($#box[#raw("endable_lifetime_ctx")]$):*
$#pendablelifetimectx($Gamma$, $Alpha$)$ states that no lifetime in $Alpha$
outlives a frozen lifetime, meaning we are allowed to end this set of lifetimes
(we are not allowed to end frozen lifetimes):
$
#pendablelifetimectx($Gamma$, $Alpha$) ::=
  exists.not alpha, thin
    (Gamma tack.r #lfrozen($alpha$)) and
    (#lkill($Gamma$, $Alpha$) tack.r #ldead($alpha$)).
$

*Definition ($#box[#raw("end")]$ on lifetimes and constraints):* $#pendc($Gamma$, $alpha^?$)$
replaces $alpha^?$ by $emptyset$ if it is dead, and $#pendc($Gamma$, $C$)$ replaces the dead
lifetimes of $C$ by $emptyset$ (note that it may introduce trivial constraints of the shape
$emptyset <= beta^?$,
that we keep them so that ending lifetimes does not otherwise modify the types):
$
  #pendc($Gamma$, $alpha^?$) &::= #kw("if") thin Gamma tack.r #ldead($alpha^?$)
    thin #kw("then") thin emptyset thin #kw("else") thin alpha^? \
  #pendc($Gamma$, $C$) &::= {#pendc($Gamma$, $alpha^?$) <= #pendc($Gamma$, $beta^?$) | (alpha^? <= beta^?) in C}
$

*Definition ($#box[#raw("end")]$ judgement):*
The judgement $#jend($cal(D)$, $Gamma$, $tau$, $tau'$)$ replaces dead lifetimes
in $tau$ with $emptyset$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [End-Literal],
      $$,
      $#jend($cal(D)$, $Gamma$, $tau_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [End-Var],
      $$,
      $#jend($cal(D)$, $Gamma$, $a$, $a$)$,
    ) $,
    $ #nrule(
      name: [End-Box],
      $#jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Dead],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($emptyset$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutBorrow-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
        $#tmutb($alpha^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Dead],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#tshrb($alpha^?$, $tau$)$,
        $#tshrb($emptyset$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedBorrow-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#tshrb($alpha^?$, $tau$)$,
        $#tshrb($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Dead],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($emptyset$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-MutLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#tmutl($alpha^?$, $tau$)$,
        $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Dead],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($emptyset$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-SharedLoan-Live],
      $#jlftlive($Gamma$, $alpha^?$)$,
      $#jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#tshrl($alpha^?$, $tau$)$,
        $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [End-Bottom],
      $#jcompat($cal(D)$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#tbot($tau$)$, $#tbot($tau'$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-FnPtr],
      $#pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$)$)
        quad Gamma' = #laddlivev($Gamma$, $#ov($beta$)$)$,
      $forall k. quad #jend($cal(D)$, $Gamma'$, $#topen($#ov($beta$)$, $tau_k$)$, $tau''_k$)
        quad tau'_k = #tclose($#ov($beta$)$, $tau''_k$)$,
      $#jend($cal(D)$, $Gamma'$, $#topen($#ov($beta$)$, $tau$)$, $tau''$)
        quad tau' = #tclose($#ov($beta$)$, $tau''$)
        quad C' = #tclose($#ov($beta$)$, $#pendc($Gamma'$, $#topen($#ov($beta$)$, $C$)$)$)$,
      $#jend($cal(D)$, $Gamma$, $#tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$,
        $#tfnptr($n$, $C'$, $#ov($tau'_k$)$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-ReservedBorrow],
      $alpha'^? = #pendc($Gamma$, $alpha^?$)$,
      $beta'^? = #pendc($Gamma$, $beta^?$)$,
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)$,
      $#jend($cal(D)$, $Gamma$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-ReservedLoan],
      $alpha'^? = #pendc($Gamma$, $alpha^?$)$,
      $beta'^? = #pendc($Gamma$, $beta^?$)$,
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)
        quad #jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)$,
      $#jend($cal(D)$, $Gamma$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Tuple],
      $forall i. quad #jend($cal(D)$, $Gamma$, $tau_i$, $tau'_i$)$,
      $#jend($cal(D)$, $Gamma$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Adt],
      $forall i. quad alpha'^?_i = #pendc($Gamma$, $alpha^?_i$)
        quad forall j. quad #jend($cal(D)$, $Gamma$, $tau_j$, $tau'_j$)$,
      $#jend($cal(D)$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)
        quad forall k. quad #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Gamma$, tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$),
        tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$))$,
    ) $),
    $ #nrule(
      name: [End-Symbolic],
      $$,
      $#jend($cal(D)$, $Gamma$,
        $#tsymb($s$, $tau_"lit"$)$, $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-IfThenElse],
      $#jend($cal(D)$, $Gamma$, $tau_0$, $tau'_0$)
        quad #jend($cal(D)$, $Gamma$, $tau_1$, $tau'_1$)$,
      $#jend($cal(D)$, $Gamma$, $#tite($s$, $tau_0$, $tau_1$)$,
        $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),),
  caption: [BC types: lifetime-ending rules],
)

The types inside bottom annotations are used only for layout information, so we
do not dive recursively into a bottom to end lifetimes. For the same reason
#box[End-Bottom] does not require the annotation to be preserved: it may be
replaced by any _compatible_ type, that is, by any type with the same layout.

We lift the judgement pointwise to environments:
$#jend($cal(D)$, $Gamma$, $Omega$, $Omega'$)$ holds when the bindings have the same
names and the judgement relates each input type to the corresponding output
type.

*Definition ($#box[#raw("endable")]$):*
This predicate defines the conditions under which we can end a set of lifetimes.
Essentially: dead mutable borrows must be forgettable (that's what the condition
implies), and ADTs that contain a dead lifetime must be forgettable.
Note that we only explore current types: we do not recurse into promised types
(these describe contracts that the current values must satisfy, they do not really describe the values we manipulate).

#grid(
  columns: (auto, auto, 1fr),
  column-gutter: 0.5em,
  row-gutter: 0.9em,
  align: top,
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $tau_"lit"$)$], [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $a$)$], [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $(#ov($tau_i$))$)$], [$::=$],
    [$forall i, #pendable($cal(D)$, $Delta$, $Gamma$, $tau_i$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$], [$::=$],
    [
      $((Gamma tack.r #ldead($alpha^?$))
        arrow.r.double$
      #box[
        #jsubtype($cal(D)$, $Delta$,
          $Gamma$, $emptyset$, $tau_c$, $tau_p$,
        )
      ]
      $)$
      #linebreak()
      $quad and #pendable($cal(D)$, $Delta$, $Gamma$, $tau_c$)$
    ],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tshrb($alpha^?$, $tau$)$)$], [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$)$], [$::=$], [$#pendable($cal(D)$, $Delta$, $Gamma$, $tau$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$)$], [$::=$], [$#pendable($cal(D)$, $Delta$, $Gamma$, $tau$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$,
    $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$], [$::=$],
    [$#pendable($cal(D)$, $Delta$, $Gamma$, $tau_p$)$
      #linebreak()
      $quad and ((Gamma tack.r #ldead($beta^?$)) arrow.r.double
        #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau_p$, $tau_f$))$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$,
    $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$], [$::=$],
    [$#pendable($cal(D)$, $Delta$, $Gamma$, $tau_c$)
      and #pendable($cal(D)$, $Delta$, $Gamma$, $tau_f$) and$
      #linebreak()
      $((Gamma tack.r #ldead($alpha^?$)) arrow.r.double$
      #linebreak()
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$,
          $#tmutb($alpha^?$, $tau_p$, $tau_c$)$,
          $#tbot($#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$))$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tbox($tau$)$)$], [$::=$], [$#pendable($cal(D)$, $Delta$, $Gamma$, $tau$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tbot($tau$)$)$], [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tfnptr($n$, $C$, $#ov($tau$)$, $tau$)$)$], [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$]$)$], [$::=$],
    [$exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and$
      #linebreak()
      $quad #kw("if") thin #padtlftpending($Gamma$, $#ov($alpha^?$)$) thin #kw("then")$
      #linebreak()
      $quad quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$,
        $#kw("false")$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$]$)$
      #linebreak()
      $quad #kw("else")$
      #linebreak()
      $quad quad forall j, #dat($T_d$, "forget", $j$)
        arrow.r.double #pendable($cal(D)$, $Delta$, $Gamma$, $tau_j$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)$], [$::=$],
    [$forall k, #pendable($cal(D)$, $Delta$, $Gamma$, $upsilon_k$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tsymb($s$, $tau_"lit"$)$)$],
    [$::=$], [$#kw("true")$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tite($s$, $tau_0$, $tau_1$)$)$],
    [$::=$], [$#pendable($cal(D)$, $Delta$, $Gamma$, $tau_0$)$
      #linebreak()
      $quad and #pendable($cal(D)$, $Delta$, $Gamma$, $tau_1$)$],
)

The ADT case requires that if any of its lifetime parameters is dead, then
the whole ADT is forgettable.
The constraints are a bit strong for the purpose of simplicity: it is possible
to be more precise that than.

The ADT case relies on the following auxiliary predicate:
$
#padtlftpending($Gamma$, $#ov($alpha^?_i$)$) ::=
  exists i < #ov($alpha^?_i$).#kw("length"). thin
  Gamma tack.r #ldead($alpha^?_i$)
$

We lift endability pointwise to environments:
$
#pendable($cal(D)$, $Delta$, $Gamma$, $Omega$) ::=
forall (x, tau) in Omega, thin #pendable($cal(D)$, $Delta$, $Gamma$, $tau$).
$

#info[
The ending judgement was carefully written so that it would preserve forgettability:
$
#pendablelifetimectx($Gamma$, $Alpha$) arrow.r.double \
#jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $tau$) arrow.r.double \
#jend($cal(D)$, $#lkill($Gamma$, $Alpha$)$, $tau$, $tau'$) arrow.r.double \
#jforgetbc($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $emptyset$, $#kw("false")$, $tau'$).
$
]

The reorganization rules are:

For a function $sigma : #kw("Lifetime") arrow #kw("Lifetime")$, the notation
$sigma(Gamma)$ maps $sigma$ over the live and frozen lifetime sets, and over
the lifetimes constraints. The notation $sigma(tau)$ recursively
maps every free lifetime stored in $tau$, and $sigma(Omega)$ applies this operation
to every type in the environment.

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
      $#pendablelifetimectx($Gamma$, $Alpha$)$,
      $#pendable($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$)$,
      $#jend($cal(D)$, $#lkill($Gamma$, $Alpha$)$, $Omega$, $Omega'$)$,
      $Gamma' = #lkill($Gamma$, $Alpha$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $Gamma'$, $Omega'$)$,
    ) $),
    $ #nrule(
      name: [Reorg-Equiv],
      $#jlftctxle($Gamma$, $Gamma'$) quad #jlftctxle($Gamma'$, $Gamma$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $Gamma tack.r alpha quad Gamma tack.r beta$,
      $forall gamma thin gamma' in Gamma.#kw("frozen"), thin
        #jlftle($Gamma union {alpha <= beta}$, $gamma$, $gamma'$) arrow.r.double #jlftle($Gamma$, $gamma$, $gamma'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-CollapseLifetimes],
      $#lsubst($sigma$, $alpha$) = beta quad Gamma tack.r alpha = beta$,
      $alpha in.not Gamma.#kw("frozen")
        quad forall alpha' != alpha, thin #lsubst($sigma$, $alpha'$) = alpha'$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $#lsubst($sigma$, $Gamma$)$, $#lsubst($sigma$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Reorg-SubstLifetimes],
      $sigma : #kw("Lifetime") arrow #kw("Lifetime")
        quad #kw("injective") thin sigma$,
      $forall alpha in Gamma.#kw("frozen"), thin sigma(alpha) = alpha$,
      $sigma(Gamma) = Gamma'
        quad sigma(Omega) = Omega'$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      $forall (x arrow.r.bar tau) in Omega', thin #jallvalid($Gamma$, $tau$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-FreshSymbolic],
      $s in.not #symbof($Omega$)
        quad #jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau_"lit"$, $pi$)$,
      $#jwrite($Omega$, $pi$, $#tsymb($s$, $tau_"lit"$)$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-AddIfThenElse-True],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#tsymb($s$, $#ktrue$)$, $pi$)
        quad #jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $tau$, $pi'$)$,
      $#jcompat($cal(D)$, $tau$, $tau'$)
        quad #jallvalid($Gamma$, $tau'$)
        quad #pwellformed($cal(D)$, $Delta$, $tau'$)$,
      $#jwrite($Omega$, $pi'$, $#tite($s$, $tau$, $tau'$)$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-AddIfThenElse-False],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#tsymb($s$, $#kfalse$)$, $pi$)
        quad #jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $tau$, $pi'$)$,
      $#jcompat($cal(D)$, $tau$, $tau'$)
        quad #jallvalid($Gamma$, $tau'$)
        quad #pwellformed($cal(D)$, $Delta$, $tau'$)$,
      $#jwrite($Omega$, $pi'$, $#tite($s$, $tau'$, $tau$)$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $),
  ),
  caption: [Reorganization rules],
)

The last premise of _Reorg-AddConstraint_ forbids deriving a new ordering between
lifetimes which are frozen in $Gamma$. At the entry of a function body, the frozen
lifetimes are exactly the lifetime parameters of its signature, and the body may not
assume any constraints between them beyond what the signature implies.
Note that we used to check that no extra constraints had been added only when
reaching a #ereturn, but this is unsound in the presence of function pointers.
See counter-example below.

#info[
Why we need to check the constraints between frozen lifetimes at every step:

```rust
fn k<'c>(r: &'c u32) -> &'c u32 {
  return r
}

fn g<'m>(z: for<1> fn(&⟨0,0⟩ u32) -> &'m u32) {
  u := new 0;
  b := &*u;                         // shared loan inside the box, at a fresh λ
  // u -> Box (shared_loan λ u32)
  // b -> &λ u32
  r := z⟨λ⟩(move b);                // BC: r : &'m u32   (z is lifetime-polymorphic in its input)
  // r -> &'m u32

  end λ;                            // r's type does not mention λ
  // u -> Box u32
  // b -> &empty u32
  // r -> &'m u32

  free u;                           // allowed, no loan left on u
  v := *r;                          // r : &'m, 'm live → accepted
  
  abort
}

fn f<'a, 'b>(x: fn(for<1> fn(&'a u32) -> &'b u32)) {
  Reorg-AddConstraint 'b ≤ 'a;            // allowed: both live (frozen), only liveness is checked
  w := fnptr(k, 1, ['a], []);             // w : for<1> fn(&'a u32) -> &'a u32
  x⟨⟩(move w);                            // w ≤ for<1> fn(&'a u32) -> &'b u32  (covariant output, 'b ≤ 'a)
  abort                                   // return check Γ' ⊑ Γ_(f_d) never reached
}

fn main() {
  p := fnptr(f, 0, [a₀, l], []);          // p : fn(fn(for<1> fn(&a₀ u32) -> &l u32))
  end a₀;                                 // p : fn(fn(for<1> fn(&∅ u32) -> &l u32))
  p ≤ fn(fn(for<1> fn(&⟨0,0⟩ u32) -> &l u32));   // Reorg-Subtype: ∅ ≤ β (Lft-Dead-Le)
  x := fnptr(g, 0, [l], []);              // x : fn(for<1> fn(&⟨0,0⟩ u32) -> &l u32)
  p⟨⟩(move x)                             // calls f with g as its argument
}
```
]

#info[
We use symbolic values (and the rules Reorg-FreshSymbolic and
Reorg-AddIfThenElse) to properly borrow-check the use of drop flags: it happens
that a branch drops a value, in which case rustc introduces drop flags
(booleans) to dynamically track whether the value is still valid or not, and
thus conditionally drop it later on. We model drop flags with
$#tsymb($s$, $#tbool$)$, and such conditionally dropped values with
$#tite($s$, $tau$, $#tbot($tau$)$)$.
]

#info[
*Some existing limitations:*
The current design choices come with constraints. For instance, they allow full support of
owned borrows (encoded as `&mut (bot|T)`) but not of uninitialized borrows (e.g., `&mut (T|bot)`).
The reason is that when ending an outer borrow, we require all the inner borrows to be forgettable:
it works for, e.g., `&mut &mut (bot|T)$`, but not for `&mut &mut (T|bot)` as it would require `bot <= T`.
For now we observe that there seems to be more interest in owned types than in uninitiliazed borrows,
but this may change.

*We used to have a weaker notion of endability.* We would recursively explore the context,
only exploring the current types, and stopping whenever we find a mutable borrow whose
lifetime is dead: in that case we would only require the current type to be a subtype of the
promised type (importantly, we would not recursive into the current type to gather additional conditions
about the inner borrows). For instance, all the following types would be endable for 'a (using the
convention that `&'a mut T` is syntactic sugar for `&'a mut (T|T)`):
```rust
// We need (refl): &'b mut (T|bot) <= &'b mut (T|bot):
&'a mut (&'b mut (T|bot))

// No condition for outermost borrow of lifetime 'a, and the condition for the middle borrow
// of lifetime 'a is the same as in the previous example:
&'b mut (&'a mut (&'b mut (T|bot) | &'b mut (T|bot)))

// We stop at the first borrow of lifetime 'a:
// - we only require: &'a mut (T|bot) <= &'a mut (T|bot)
// - we don't need: bot <= T
&'a mut &'a mut (T|bot)
```

The proof used to rely on the (non-local) relation between a borrow and its loan.
Essentially, endability would give us information about the outermost dead borrow, 
but not the inner ones. This is fine, because we could gather information about the
inner borrows by looking at the corresponding loan (in the proof of simulation betwee #llbca and BC,
where we know the concrete link between a borrow and its loan).
For example:

```rust
let x = 0;
let p = &mut x;
let pp = &mut pp;
// x  -> mut_loan 'a u32
// p  -> &'a mut (u32|mut_loan 'a u32)
// pp -> &'a mut (&'a mut (u32|u32)|&'a mut (u32|u32))
```

When ending 'a, in the #llbca environment (which makes the links between borrows and loans concrete),
we require that for all borrows of lifetime 'a, the current type is a subtype of the promised type.
Endability directly gives us the relation for `pp`, but doesn't tell us (generally speaking)
that the borrows inside `pp` satisfy this. However, endability also applies to `p`: by using
the information from the loan (and the fact that the promised type of the borrow is a subtype
of the future type expected by the loan - we maintain that in the invariant), we get that the inner
borrow also satisfies the required contract.

Unfortunately, this broked once we introduce recursive ADTs, as the combination of recursive
ADTs and loans as first-class values introduces cyclic values. For instance:

```rust
struct T<'a> {
    slot: Option<Box<T<'a>>>,
}

let mut x = Box::new(T { slot: None });
let l = &mut *x;
// x -> Box<mut_loan 'b T<'a>>
// l -> &'b mut T<'a>
l.slot = Some(x);
// l contains its own loan!
// x -> bot
// l -> &'b mut (T<'a> | { slot: Option<Box<mut_loan 'b T<'a>>> }
```

The issue is that we don't have any information about the loan corresponding to the
borrow `l`, because this loan is hidden inside the borrow itself (we have no forgettability
information, like with anonymous values or values subtyped to $bot$, and endability does
not have to dive into the current value of the mutable borrow - if, let's say, we end
'a and 'b at the same time: we would stop at the outermost 'b). As a consequence,
we strengthened the endability predicate.

A different solution would be to require the mutable borrows inside shared borrows to
be endable (currently, endability ignores shared borrows). This may allow us
to re-establish the contract for all observable values; non observable values
might not satisfy the contract but they are not observable anyway so it might be
fine (they would just leak).

On the other hand, cyclic values are not a good thing generally speaking as they lead to memory
leaks, so it's probably a better idea to explore a way of constraining the use of loans to forbid
such values from appearing in the first place.
]