#import "../helpers.typ": *
== Reorganization <sec-reorganization>

The reorganization judgement $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$
describes how the lifetime context and environment can be modified by ending borrows and loans
between evaluation steps. This is a non-deterministic relation: properly choosing which sequence of
reorganizations to apply is part of the borrow-checking implementation.

To define what it means to end a set of lifetimes, we need several auxiliary definitions.

*Definition ($#box[#raw("no_outlive_frozen")]$):*
$#pnooutlivefrozen($Gamma$, $Alpha$)$ states that no lifetime in $Alpha$
outlives a frozen lifetime, meaning we are allowed to end this set of lifetimes
(we are not allowed to end frozen lifetimes):
$
#pnooutlivefrozen($Gamma$, $Alpha$) ::=
  forall alpha, thin
    (Gamma tack.r #lfrozen($alpha$)) arrow.r.double
    #jlftlive($#lkill($Gamma$, $Alpha$)$, $alpha$).
$

*Definition ($#box[#raw("end")]$ on lifetimes and constraints):* $#pendc($Gamma$, $alpha^?$)$
replaces $alpha^?$ by $emptyset$ if it is dead, and $#pendc($Gamma$, $cal(C)$)$ replaces the dead
lifetimes of $cal(C)$ by $emptyset$ (note that it may introduce trivial constraints of the shape
$emptyset <= beta^?$,
that we keep them so that ending lifetimes does not otherwise modify the types):
$
  #pendc($Gamma$, $alpha^?$) &::= #kw("if") thin Gamma tack.r #ldead($alpha^?$)
    thin #kw("then") thin emptyset thin #kw("else") thin alpha^? \
  #pendc($Gamma$, $cal(C)$) &::= {#pendc($Gamma$, $alpha^?$) <= #pendc($Gamma$, $beta^?$) | (alpha^? <= beta^?) in cal(C)}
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
    [],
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
    $ #nrule(
      name: [End-Bottom],
      $#jcompat($cal(D)$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#tbot($tau$)$, $#tbot($tau'$)$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-FnPtr],
      $#pfreshv($n$, $#ov($beta$)$, $#plfts($Gamma$) union #plfts($#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$)$)
        quad Gamma' = #laddlivev($Gamma$, $#ov($beta$)$)$,
      $#ov($tau_k$).#kw("length") = #ov($tau'_k$).#kw("length") = #ov($tau''_k$).#kw("length")$,
      $forall k. quad #jend($cal(D)$, $Gamma'$, $#topen($#ov($beta$)$, $tau_k$)$, $tau''_k$)
        quad tau'_k = #tclose($#ov($beta$)$, $tau''_k$)$,
      $#jend($cal(D)$, $Gamma'$, $#topen($#ov($beta$)$, $tau$)$, $tau''$)
        quad tau' = #tclose($#ov($beta$)$, $tau''$)
        quad cal(C)' = #tclose($#ov($beta$)$, $#pendc($Gamma'$, $#topen($#ov($beta$)$, $cal(C)$)$)$)$,
      $#jend($cal(D)$, $Gamma$, $#tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$,
        $#tfnptr($n$, $cal(C)'$, $#ov($tau'_k$)$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Tuple],
      $#ov($tau_i$).#kw("length") = #ov($tau'_i$).#kw("length")$,
      $forall i. quad #jend($cal(D)$, $Gamma$, $tau_i$, $tau'_i$)$,
      $#jend($cal(D)$, $Gamma$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Adt],
      $#ov($alpha^?_i$).#kw("length") = #ov($alpha'^?_i$).#kw("length")
        quad forall i. quad alpha'^?_i = #pendc($Gamma$, $alpha^?_i$)$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jend($cal(D)$, $Gamma$, $tau_j$, $tau'_j$)$,
      $#jend($cal(D)$, $Gamma$, $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")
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
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [End-Variants],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $V.#kw("length") = V'.#kw("length")
        quad forall n. thin #vlookup($V$, $n$) = #pnone arrow.l.r.double #vlookup($V'$, $n$) = #pnone$,
      $forall n, #ov($upsilon_k$), #ov($upsilon'_k$). quad
        #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) and #vlookup($V'$, $n$) = #psome($#ov($upsilon'_k$)$)
        arrow.r.double #ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall n, #ov($upsilon_k$), #ov($upsilon'_k$). quad
        #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) and #vlookup($V'$, $n$) = #psome($#ov($upsilon'_k$)$)
        arrow.r.double forall k. thin #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Gamma$, $#tvariants($Tau$, $#ov($tau_j$)$, $#vlookup($V$, $n$)$)$,
        $#tvariants($Tau$, $#ov($tau'_j$)$, $#vlookup($V'$, $n$)$)$)$,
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
  [$#pendable($cal(D)$, $Delta$, $Gamma$,
    $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$], [$::=$],
    [$#pendable($cal(D)$, $Delta$, $Gamma$, $tau_p$)$
      #linebreak()
      $quad and ((Gamma tack.r #ldead($beta^?$)) arrow.r.double
        #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau_p$, $tau_f$))$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tmutl($alpha^?$, $tau$)$)$], [$::=$], [$#pendable($cal(D)$, $Delta$, $Gamma$, $tau$)$],
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tshrl($alpha^?$, $tau$)$)$], [$::=$], [$#pendable($cal(D)$, $Delta$, $Gamma$, $tau$)$],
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
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tfnptr($n$, $cal(C)$, $#ov($tau$)$, $tau$)$)$], [$::=$], [$#kw("true")$],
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
  [$#pendable($cal(D)$, $Delta$, $Gamma$, $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $n$)$)$)$],
    [$::=$], [$forall n, #ov($upsilon_k$). thin #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double$
      #linebreak()
      $quad forall k, #pendable($cal(D)$, $Delta$, $Gamma$, $upsilon_k$)$],
)

The ADT case requires that if any of its lifetime parameters is dead, then
the whole ADT is forgettable.
The constraints are a bit strong for the purpose of simplicity: it is possible
to be more precise that than.

The ADT case relies on the following auxiliary predicate:
$
#padtlftpending($Gamma$, $#ov($alpha^?_i$)$) ::=
  exists i. thin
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
#pnooutlivefrozen($Gamma$, $Alpha$) arrow.r.double \
#jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $tau$) arrow.r.double \
#jend($cal(D)$, $#lkill($Gamma$, $Alpha$)$, $tau$, $tau'$) arrow.r.double \
#jforgetbc($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $emptyset$, $#kw("false")$, $tau'$).
$
]

*Folding:* we use this predicate to fold ADT constructors that use existential
lifetimes.
Judgement $#jfold($cal(D)$, $Delta$, $Gamma$, $#ov($gamma_l$)$, $tau$, $tau'$)$ folds the
constructor application $tau$ into the ADT $tau'$, binding its existential lifetimes to
$#ov($gamma_l$)$.

#figure(
  $ #nrule(
    name: [Fold-Cons],
    $#dlookup($cal(D)$, $Tau$) = T_d
      quad n < #dfield($T_d$, "constructors").#kw("length")$,
    $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
    $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
      quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
    $#ov($gamma_l$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")
      quad #pnodup($#ov($gamma_l$)$)$,
    $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
      #dat($T_d$, "typeVars", $j$) |-> tau'_j,
      #dconsexistsat($T_d$, $n$, $l$) |-> gamma_l}$,
    $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
    $forall k. quad #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $upsilon_k$,
      $#tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$)$,
    $#jfold($cal(D)$, $Delta$, $Gamma$, $#ov($gamma_l$)$,
      $#tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)$,
      $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
  ) $,
  caption: [Folding a constructor application],
)

*Borrow/loan-free paths:* $#pnoborrowloanpath($tau$, $Pi$)$ states that $Pi$ doesn't go
through borrows or loans (only box dereferences and field projections):
$
  #pnoborrowloanpath($tau$, $#pempty$) &::= #kw("true") \
  #pnoborrowloanpath($#tbox($tau$)$, $* :: Pi$) &::= #pnoborrowloanpath($tau$, $Pi$) \
  #pnoborrowloanpath($(#ov($tau_i$))$, $.i :: Pi$) &::= #pnoborrowloanpath($tau_i$, $Pi$) \
  #pnoborrowloanpath($#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_f$)$)$, $.f :: Pi$)
    &::= #pnoborrowloanpath($upsilon_f$, $Pi$)
$
and $#pnoborrowloanpath($tau$, $Pi$) ::= #kw("false")$ otherwise.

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
      $#pnooutlivefrozen($Gamma$, $Alpha$)$,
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
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-EliminateLifetime],
      $alpha in.not Gamma.#kw("frozen")
        quad alpha in.not #plfts($Omega$)
        quad Gamma' = #lremove($Gamma$, $alpha$)$,
      $forall beta thin gamma, thin beta != alpha arrow.r.double gamma != alpha arrow.r.double
        #jlftle($Gamma$, $beta$, $gamma$) arrow.r.double #jlftle($Gamma'$, $beta$, $gamma$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega$)$,
    ) $),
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
      $#jallvalid($Gamma$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-Fold],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau$, $pi$)
        quad #jfold($cal(D)$, $Delta$, $Gamma$, $#ov($gamma_l$)$, $tau$, $tau'$)$,
      ${#ov($gamma_l$)} subset.eq Gamma.#kw("live")
        quad {#ov($gamma_l$)} inter Gamma.#kw("frozen") = emptyset$,
      $forall (alpha <= beta) in Gamma.#kw("constraints"), thin
        alpha != beta arrow.r.double alpha in.not {#ov($gamma_l$)} and beta in.not {#ov($gamma_l$)}$,
      $#ov($gamma_l$) != [] arrow.r.double #pendable($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
      $#jwrite($Omega$, $pi$, $tau'$, $Omega'$)
        quad Gamma' = #lkill($Gamma$, ${#ov($gamma_l$)}$)$,
      $forall (x arrow.r.bar tau'') in Omega', thin #jallvalid($Gamma'$, $tau''$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-Unfold],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$,
        $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$, $pi$)$,
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad #dfield($T_d$, "constructors").#kw("length") = 1$,
      $#pfreshv($#dconsexists($T_d$, $0$).#kw("length")$, $#ov($gamma$)$, $#plfts($Gamma$)$)
        quad Gamma' = #lextend($Gamma$, $#ov($gamma$)$, $emptyset$)$,
      $#jwrite($Omega$, $pi$,
        tcons($Tau$, $0$, $#ov($tau$)$,
          $(#dfieldtypes($T_d$, $0$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($gamma$)$))$),
        $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-Forget-MutableBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#tmutb($beta$, $tau_p$, $tau_c$)$, $pi$)$,
      $#ov($Pi_k$).#kw("length") = #ov($#ov($gamma$)_k$).#kw("length") = n
        quad tau_0 = tau_c
        quad H = {#ov($gamma$)_0 #pconcat dots #pconcat #ov($gamma$)_(n-1)}$,
      $forall k < n. quad #pnoborrowloanpath($tau_k$, $Pi_k$)
        quad #jreadty($tau_k$, $Pi_k$, $upsilon_k$)
        quad #jfold($cal(D)$, $Delta$, $#lkill($Gamma$, $beta$)$, $#ov($gamma$)_k$,
          $upsilon_k$, $upsilon'_k$)
        quad #jwritety($tau_k$, $Pi_k$, $upsilon'_k$, $tau_(k+1)$)$,
      $#pnodup($#ov($gamma$)_0 #pconcat dots #pconcat #ov($gamma$)_(n-1)$)
        quad H subset.eq Gamma.#kw("live")
        quad H inter Gamma.#kw("frozen") = emptyset
        quad beta in.not H$,
      $forall (alpha <= alpha') in Gamma.#kw("constraints"), thin
        alpha != alpha' arrow.r.double alpha in.not H and alpha' in.not H$,
      $H inter (#plfts($tau_n$) union #plfts($tau_p$)) = emptyset
        quad H != emptyset arrow.r.double #pendable($cal(D)$, $Delta$, $Gamma$, $Omega$)$,
      $#jsubtype($cal(D)$, $Delta$, $#lkill($Gamma$, $beta$)$, $emptyset$, $tau_n$, $tau_p$)$,
      $#jforgetbc($cal(D)$, $Delta$, $#lextendc($Gamma$, ${beta <= gamma | gamma in H}$)$,
        $emptyset$, $#kw("true")$, $tau_c$)$,
      $#jwrite($Omega$, $pi$, $#tbot($#tmutb($beta$, $tau_p$, $tau_c$)$)$, $Omega'$)
        quad Gamma' = #lkill($Gamma$, $H$)$,
      $forall (x arrow.r.bar tau') in Omega', thin #jallvalid($Gamma'$, $tau'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $),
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

*Rules for existential lifetimes:*
Reorg-Fold folds a constructor application with existential lifetimes
$#ov($gamma_l$)$, which must not be used anywhere else.
Reorg-Unfold unfolds a structure type, revealing its existential lifetimes as fresh lifetimes.
We use Reorg-Forget-MutableBorrow to forget a mutable borrow: this is the most powerful
operation, as it allows folding existential lifetimes below the mutable borrow
_while assuming they outlive the borrow's lifetime_.

#info[Rule Reorg-EliminateLifetime should be subsumed by Reorg-CollapseLifetimes if we add lifetime intersection.]

#info[
The two rules that consume lifetimes (Reorg-Fold and Reorg-Forget-MutableBorrow) require the
input environment to be endable: we need this in the simulation proofs of the function calls.

Counter-example:

```rust
struct S {
  exists 'a,
  b : Box<mut_loan 'a u32>,
}

fn g(s : S) {
  // Unfold s, revealing 'a as a fresh 'a2:
  // s -> S { b : Box<mut_loan 'a2 u32> }
  // End 'a2:
  // s -> S { b : Box<u32> }
  *s.b = 1; // or drop the box
}

fn f() {
  let b = Box::new(0);
  let p0 = &mut *b; // fresh lifetime 'a
  // b  -> Box<mut_loan 'a u32>
  // p0 -> &'a mut u32
  let p1 = &mut *p0; // fresh lifetime 'c
  // p0 -> &'a mut (u32 | mut_loan 'c u32)
  // p1 -> &'c mut u32
  // Shorten the lifetime of p0 to ∅:
  // p0 -> &∅ mut (u32 | mut_loan 'c u32)
  // p0 no longer mentions 'a: we lost the link between 'a and its reborrow.
  // p0 is not endable as we don't have mut_loan 'c u32 <= u32.
  let s = S { b : move b };
  // Without the endability premise, we can fold s back, hiding 'a.
  // s -> S
  g(move s);
  let x = *p1; // p1 is still live for BC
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
The reason is that when forgetting an outer borrow (forgettable judgement),
we require all the inner borrows to be forgettable:
it works for, e.g., `&mut &mut (bot|T)$`, but not for `&mut &mut (T|bot)` as it would require `bot <= T`.
Note however that when ending a set of lifetimes (endability judgement), we only require that the dead borrows
have a current type that is a subtype of the promised type.
For now we observe that there seems to be more interest in owned types than in uninitiazed borrows,
but this may change.

*We used to have weaker notions of forgettability and endability.*
A mutable borrow would be forgettable if either the current notion of forgettabiltity
holds, or if its current type is a subtype of its promised type _now_
(we wouldn't assume the lifetime is dead).
For endability, we would recursively explore the context,
entering the current types and ignoring the promised types, and stopping whenever we find a mutable borrow whose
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
