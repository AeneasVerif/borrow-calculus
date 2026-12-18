#import "../helpers.typ": *
== Subtyping <sec-subtyping>

The subtyping judgement $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_1$, $tau_2$)$ means that
$tau_1$ is a subtype of $tau_2$ in declaration context $cal(D)$, variable
context $Delta$, and lifetime context $Gamma$.
Lifetimes are _covariant_ in loans (a loan with a shorter lifetime is a subtype), and
_contravariant_ in borrows (a borrow with a longer lifetime is a subtype).
The judgement additionally carries the following:
- the _mode_ $m in {#mregular, #mshared, #mfnptr}$ distinguishes the different
  kind of subtyping: regular subtyping, _shared_ subtyping (to compare types
  seen through shared borrows and
  admits the additional rules of @fig-subtyping-shared), and _function pointer_
  subtyping. For shared subtyping, the only important rule
  is `Subtype-Shared-SharedLoan-Left`, that allows eliminating shared loans
  through subtyping: shared loans seen through shared borrows don't matter.
  We use the $#mfnptr$ mode to compare the types inside function pointers: see
  the explanations about function pointer subtyping mode.
- a _set of shared loan lifetimes_ $Alpha$, which records
  the lifetimes of directly encompassing shared loans.
  This set of lifetimes allows us to ignore shared loans that are directly inside
  other shared loans with longer lifetimes
  (e.g., $#tshrl($alpha$, $(#tshrl($alpha$, $#tu32$), #tu32)$) <= #tshrl($alpha$, $(#tu32, #tu32)$)$).
  We need it only when performing joins, to push shared loans outside of ADT variants (see the #exlink(<sec-example-joins-adt-loans>)[_Joins (ADTs with loans)_] example).
  This set of lifetimes can be ignored (or replaced with $emptyset$) in all other
  situations.

We define regular subtyping, shared subtyping, regular type equivalence, and
shared type equivalence as follows:
$
  #jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau'$)
  &::= #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#mregular$, $tau$, $tau'$) \
  #jssubtype($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)
  &::= #jmsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#mshared$, $tau$, $tau'$) \
  #jmequiv($cal(D)$, $Delta$, $Gamma$, $m$, $tau$, $tau'$)
  &::= #jmsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $m$, $tau$, $tau'$)
    and #jmsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $m$, $tau'$, $tau$) \
  #jequiv($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)
  &::= #jmequiv($cal(D)$, $Delta$, $Gamma$, $#mregular$, $tau$, $tau'$) \
  #jsequiv($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)
  &::= #jmequiv($cal(D)$, $Delta$, $Gamma$, $#mshared$, $tau$, $tau'$).
$
We use the following helpers to update the mode when subtyping a shared borrow
or the $j$-th type argument of an ADT (@sec-type-declarations):
$
  #pshare($m$) &::= #kw("if") thin m = #mfnptr thin #kw("then") thin #mfnptr
    thin #kw("else") thin #mshared \
  #padtmode($T_d$, $j$, $m$) &::= #kw("if") thin #dat($T_d$, "call", $j$)
    thin #kw("then") thin #mfnptr thin #kw("else") thin m
$

*Variance-indexed comparisons.*
The subtyping rules for ADTs compare the ADT arguments
according to the variance declared for the corresponding binders
(@sec-type-declarations). We therefore introduce the following abbreviations, where
$#kw("variance")$ ranges over ${#vcovar, #vcontra, #vinv}$:
$
  #vmsubtype($cal(D)$, $Delta$, $Gamma$, $m$, $#vcovar$, $tau$, $tau'$)
    &::= #jmsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $m$, $tau$, $tau'$) \
  #vmsubtype($cal(D)$, $Delta$, $Gamma$, $m$, $#vcontra$, $tau$, $tau'$)
    &::= #jmsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $m$, $tau'$, $tau$) \
  #vmsubtype($cal(D)$, $Delta$, $Gamma$, $m$, $#vinv$, $tau$, $tau'$)
    &::= #jmequiv($cal(D)$, $Delta$, $Gamma$, $m$, $tau$, $tau'$) \
  #vsubtype($cal(D)$, $Delta$, $Gamma$, $#kw("variance")$, $tau$, $tau'$)
    &::= #vmsubtype($cal(D)$, $Delta$, $Gamma$, $#mregular$, $#kw("variance")$, $tau$, $tau'$) \
  #vssubtype($cal(D)$, $Delta$, $Gamma$, $#kw("variance")$, $tau$, $tau'$)
    &::= #vmsubtype($cal(D)$, $Delta$, $Gamma$, $#mshared$, $#kw("variance")$, $tau$, $tau'$) \
  #vlftcomp($Gamma$, $#vcovar$, $alpha^?$, $beta^?$)
    &::= Gamma tack.r alpha^? >= beta^? \
  #vlftcomp($Gamma$, $#vcontra$, $alpha^?$, $beta^?$)
    &::= Gamma tack.r alpha^? <= beta^? \
  #vlftcomp($Gamma$, $#vinv$, $alpha^?$, $beta^?$)
    &::= Gamma tack.r alpha^? = beta^?
$

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $tau$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Trans],
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_0$, $tau_1$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_1$, $tau_2$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_0$, $tau_2$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Literal-Value],
      $$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $l i t$, $tau_(l i t)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $m$, $tau'_"p"$, $tau_"p"$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $m$, $tau_"c"$, $tau'_"c"$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $#tmutb($alpha^?$, $tau_"p"$, $tau_"c"$)$, $#tmutb($beta^?$, $tau'_"p"$, $tau'_"c"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^? quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#pshare($m$)$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedBorrow],
      $Gamma tack.r alpha^? <= alpha'^? quad Gamma tack.r beta^? >= beta'^?$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta^?$, $Alpha$)$, $m$,
          $tau_p$, $tau'_p$)
        quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $m$, $tau'_f$, $tau_f$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedBorrow-Activate],
      $m != #mfnptr$,
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedBorrow-Right],
      $$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha^? <= beta^? quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha union {beta^?}$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Subsumed],
      $m != #mfnptr$,
      $beta^? in Alpha quad Gamma tack.r alpha^? <= beta^?$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $m$, $tau'_p$, $tau_p$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $m$,
          $tau_c$, $tau'_c$)
        quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_f$, $tau'_f$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedLoan-Activate],
      $m != #mfnptr$,
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tmutl($beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedLoan-Dead-Right],
      $m != #mfnptr$,$
      Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tmutl($beta^?$, $tau_f$)$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-Box],
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $tau$)
        quad #jcompat($cal(D)$, $tau_b$, $tau$)$,
      $m = #mfnptr arrow.r.double exists tau''. thin tau = #tbot($tau''$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $#tbot($tau_b$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      $m != #mfnptr$,
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $tau_0$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)$,
      $#jcompat($cal(D)$, $tau_0$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_0$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      $m != #mfnptr$,
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $tau_0$)$,
      $#jcompat($cal(D)$, $tau_0$, $#tshrb($alpha^?$, $tau$)$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_0$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $m != #mfnptr$,
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-RightForget],
      $m != #mfnptr$,
      $#jmsubtype($cal(D)$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $tau$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $m != #mfnptr$,
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha union {alpha^?}$, $m$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Tuple],
      $#ov($tau_i$).#kw("length") = #ov($tau'_i$).#kw("length")$,
      $forall i. quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_i$, $tau'_i$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #ov($alpha'^?_i$).#kw("length")
        quad #ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall i. quad vlftcomp(Gamma, dvariance(T_d, "lifetimes", i), alpha^?_i, alpha'^?_i)$,
      $forall j. quad vmsubtype(cal(D), Delta, Gamma, padtmode(T_d, j, m), dvariance(T_d, "typeVars", j), tau_j, tau'_j)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $upsilon_k$, $upsilon'_k$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)$,
        $#tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Cons-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        = #dfield($T_d$, "typeVars").#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")
        quad #dconsexists($T_d$, $n$) = []$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $upsilon_k$,
        $#tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Adt-Struct],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#dfield($T_d$, "constructors").#kw("length") = 1
        quad #dconsexists($T_d$, $0$) = []$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        = #dfield($T_d$, "typeVars").#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $0$).#kw("fields").#kw("length")$,
      $forall k. quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tsubst($sigma$, dconsfield($T_d$, $0$, $k$))$, $upsilon_k$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$,
        $#tcons($Tau$, $0$, $#ov($tau'_j$)$, $#ov($upsilon_k$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-FnPtr],
      $gamma in.not #plfts($Gamma$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$,
      $Gamma' = #lfreshbelow($Gamma$, $gamma$)$,
      $#preplacedead($Gamma$, $gamma$, $tau_"fn"$) = #tfnptr($n$, $cal(C)$, $#ov($tau_k$)$, $tau$)$,
      $#preplacedead($Gamma$, $gamma$, $tau'_"fn"$) = #tfnptr($n'$, $cal(C)'$, $#ov($tau'_k$)$, $tau'$)$,
      $#ov($tau_k$).#kw("length") = #ov($tau'_k$).#kw("length")
        quad #pfreshv($n'$, $#ov($beta$)$, $#plfts($Gamma'$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$)$,
      $Gamma'' = #lextend($Gamma'$, $#ov($beta$)$, $#topen($#ov($beta$)$, $cal(C)'$)$)$,
      $delta in.not #plfts($Gamma''$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$,
      $Gamma''' = #lfreshbelow($Gamma''$, $delta$)$,
      $#ov($iota_i$).#kw("length") = n$,
      $forall i. thin #jlftlive($Gamma'''$, $iota_i$)$,
      $Gamma''' tack.r #topen($#ov($iota_i$)$, $cal(C)$)$,
      $forall k. quad #jmsubtype($cal(D)$, $Delta$, $Gamma'''$, $emptyset$, $#mfnptr$,
          $#topen($#ov($beta$)$, $tau'_k$)$, $#topen($#ov($iota_i$)$, $tau_k$)$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma'''$, $emptyset$, $#mfnptr$,
          $#topen($#ov($iota_i$)$, $tau$)$, $#topen($#ov($beta$)$, $tau'$)$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_"fn"$, $tau'_"fn"$)$,
    ) $),
    $ #nrule(
      name: [Subtype-Symbolic-Elim],
      $m != #mfnptr$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tsymb($s$, $tau_"lit"$)$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SymbolicSubtype],
      $m != #mfnptr quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_"lit"$, $tau'_"lit"$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tsymb($s$, $tau_"lit"$)$, $#tsymb($s$, $tau'_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-IfThenElse],
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_0$, $tau'_0$)
        quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $tau_1$, $tau'_1$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tite($s$, $tau_0$, $tau_1$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Variants],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        = #dfield($T_d$, "typeVars").#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $V.#kw("length") = V'.#kw("length") = #dfield($T_d$, "constructors").#kw("length")$,
      $forall n. quad #vlookup($V$, $n$) != #pnone arrow.r.double #vlookup($V'$, $n$) != #pnone$,
      $forall n, #ov($upsilon_k$), #ov($upsilon'_k$). quad
        #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) and #vlookup($V'$, $n$) = #psome($#ov($upsilon'_k$)$)
        arrow.r.double #ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall n, #ov($upsilon_k$), #ov($upsilon'_k$). quad
        #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) and #vlookup($V'$, $n$) = #psome($#ov($upsilon'_k$)$)
        arrow.r.double forall k. thin #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $upsilon_k$, $upsilon'_k$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> emptyset,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $forall n, #ov($upsilon'_k$). quad #vlookup($V$, $n$) = #pnone
        and #vlookup($V'$, $n$) = #psome($#ov($upsilon'_k$)$) arrow.r.double
        #ov($upsilon'_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall n, #ov($upsilon'_k$). quad #vlookup($V$, $n$) = #pnone
        and #vlookup($V'$, $n$) = #psome($#ov($upsilon'_k$)$) arrow.r.double
        forall k. thin #jcompat($cal(D)$, $#tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$, $upsilon'_k$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tvariants($Tau$, $#ov($tau_j$)$, $#vlookup($V$, $n$)$)$,
        $#tvariants($Tau$, $#ov($tau'_j$)$, $#vlookup($V'$, $n$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Cons-Variants],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad V.#kw("length") = #dfield($T_d$, "constructors").#kw("length")$,
      $#vlookup($V$, $n$) = #psome($#ov($upsilon$)$)
        quad forall n'. thin n' != n arrow.r.double #vlookup($V$, $n'$) = #pnone$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$,
        $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $i$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Variants-Cons],
      $#dlookup($cal(D)$, $Tau$) = T_d
        quad V.#kw("length") = #dfield($T_d$, "constructors").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$)
        quad forall n'. thin n' != n arrow.r.double #vlookup($V$, $n'$) = #pnone$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")
        quad forall k. quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $upsilon_k$, $upsilon'_k$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tvariants($Tau$, $#ov($tau_j$)$, $#vlookup($V$, $i$)$)$,
        $#tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Variants-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        = #dfield($T_d$, "typeVars").#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $V.#kw("length") = #dfield($T_d$, "constructors").#kw("length")$,
      $forall n, #ov($upsilon_k$). quad #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double
        #dconsexists($T_d$, $n$) = []$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $forall n, #ov($upsilon_k$). quad #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double
        #ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall n, #ov($upsilon_k$). quad #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double
        forall k. thin #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$, $upsilon_k$,
          $#tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $m$,
        $#tvariants($Tau$, $#ov($tau_j$)$, $#vlookup($V$, $n$)$)$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
),
  caption: [Subtyping rules (definition)],
)

#v(2em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Shared-Bot],
      $#jcompat($cal(D)$, $tau$, $tau_p$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#mshared$, $tau$, $#tbot($tau_p$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Shared-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_0$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#mshared$, $tau_0$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Shared-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jcompat($cal(D)$, $tau_0$, $#tshrb($alpha^?$, $tau$)$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#mshared$, $tau_0$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Shared-MutableLoan-Right],
      $#jmsubtype($cal(D)$, $Delta$, $#lkill($Gamma$, $alpha^?$)$, $Alpha$, $#mshared$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#mshared$,
        $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Shared-SharedLoan-Left],
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#mshared$, $tau$, $tau'$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#mshared$,
        $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Shared-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $#mshared$,
          $tau_c$, $tau'_c$)
        quad #jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#mshared$, $tau_f$, $tau'_f$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#mshared$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Shared-ReservedLoan-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jmsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#mshared$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tmutl($beta^?$, $tau_f$)$)$,
    ) $),),
  caption: [Additional rules for shared subtyping],
) <fig-subtyping-shared>

*Enclosing shared lifetimes and filtering*:
Subtype-MutableBorrow, Subtype-ReservedBorrow, Subtype-ReservedLoan,
Subtype-Shared-ReservedLoan and Forgettable-MutableBorrow use the
following to update the set of enclosing shared loan lifetimes:
$
  #plftfilter($Gamma$, $alpha$, $Alpha$) &::=
    {gamma | gamma in Gamma.#kw("live") and Gamma tack.r gamma <= alpha
      and exists beta in Alpha, Gamma tack.r gamma <= beta} \
  #plftfilter($Gamma$, $emptyset$, $Alpha$) &::= emptyset
$
where $alpha$, $beta$ and $gamma$ are non-empty lifetimes (the result is lifted
to a set of optional lifetimes).

#info[
Subtype-MutableBorrow in the shared mode is subtle as the lifetime of the mutable borrow may evolve
independently of the lifetime we see through the shared view. For this reason, in the proof,
we have to remember the original lifetime that the borrow and the loan agreed on when the
borrow was created. Moreover, we do not check that the current type is a subtype of the
promised type when ending mutable borrows inside of shared borrows (Subtype-Shared-Bot): this contract is
checked directly on the mutable borrow (not through the _shared view_ the shared borrow
gives us).
]

#info[I considered adding subtyping rules that would allow:
1. converting a mutable borrow to a shared borrow
2. seeing mutable borrows and shared borrows as equivalent when they are behind a shared borrow indirection

After investigating the proofs, I think 1. is possible but tedious and perhaps not that interesting (in many situations we can just introduce a shared reborrow - this doesn't work when converting an ADT that contains mutable borrows, though), while 2. actually does not hold:
```rust
// p0 -> shared_loan 'a &'b mut u32
// p1 -> &'a &'b mut u32 <= &'a &'b u32
p1 = &**p0;
// p0 -> shared_loan 'a &'b mut u32
// p1 -> &'a &'b u32
// p2 -> &'b u32 // points to the inside of p0 actually
//
// End 'a:
// p0 -> &'b mut u32
// p2 -> &'b u32 // reborrows p0, which can modify its borrowed value again!
```
]


*Function pointers (Subtype-FnPtr):*
Because function pointers describe _computations_, in contrast with the other
types that describe data, we can only safely add support for function pointers
if we constrain their subtyping.
The issue is that otherwise, ending lifetimes changes the signature of a function
pointer after its creation, and it may then no longer be safe to call (see the
counter-example below).

#info[
*Function pointer subtyping mode*:
Some subtyping rules are not safe to apply on function pointer types,
hence the #mfnptr subtyping mode.
For instance, it is not safe to allow eliminating dead loans in function pointer types.
Counter-example:
```rust
// Allocates a box, mutably borrows the content, then calls
// continuation f on it (below, we use `f = Box::free`).
fn g<'a>(f: fn(Box<mut_loan 'a u32>)) {
    let mut b: Box<u32> = Box::new(0);
    let r = &'a mut *b;
    // b -> Box<mut_loan 'a u32>
    // r -> &'a mut u32

    // f is not allowed to deallocate b as it contains a loan
    f(move b);

    // we can still use r here
    *r = 1;
}

let g = g::<'a>;
// g -> fn(fn(Box<mut_loan 'a u32))
end('a);
// g -> fn(fn(Box<mut_loan ∅ u32))
//   <= fn(fn(Box<u32)) // the problematic step

// We can now call g with Box::free (!)
let f: fn(Box<u32>) = free<u32>;
g(move f) // use after free
```

As ADTs use type variables in an opaque manner, an ADT may declare some of its
type parameters as `Call` (callable) if they may be used inside function pointers:
if a type parameter is declared as callable, we subtype it with the the #mfnptr subtyping
mode when subtyping the ADT.
]

When subtyping function pointers, we also open the bound lifetimes of the supertype
with fresh lifetimes $#ov($beta$)$, and
instantiate those of the subtype with lifetimes $#ov($iota_i$)$ that need only
be live (this means
in particular that we can substitute some bound lifetimes of the subtype with,
for instance, free lifetimes - i.e., we can partially instantiate the subtype).

Note that _before_ opening the binders in function pointer types,
we replace all dead lifetimes with a fresh lifetime $gamma$ that is
shorter than all live lifetimes in the context.
The reason is that the dead lifetimes are problematic when comparing
function pointers; in particular, they allow replacing a dead, free lifetime
with a bound lifetime, like here (this leads to an unsoundness, see information
snippet below):
$
  #tfnptrnowhere($1$, ${}$, $#tshrb($emptyset$, $#tu32$)$, $#tu32$)
    lt.eq #tfnptrnowhere($1$, ${}$, $#tshrb($#lbound($0$, $0$)$, $#tu32$)$, $#tu32$)
$

The trick is to use the fact that we are allowed to use a function pointer only
if all its lifetimes are live (in practice in the proofs we need to exhibit
a lifetime $gamma$  that is used exactly for the duration of the call):
by "reviving" the dead lifetimes when subtyping two function pointers, we
can prevent the problematic subtyping from happening, while having a type
system that is sound and has the required properties (subtyping is preserved
by ending lifetimes, for instance).
Note that in the implementation for Rust we do not track the $emptyset$
lifetime (all lifetimes in the environment are always live) and replace
types that might need to use $emptyset$ with $bot$. This means that we can
resort to a more natural version of the subtyping rules that do not introduce
the $gamma$ lifetime.

#info[*Why do we need to introduce the fresh lifetime $gamma$ before opening
binders in Subtype-FnPtr?*

Without this, the following program is accepted and performs a
use-after-free:
```rust
fn f<'a>(p: for<'b2> fn(&'b2 u32) -> &'a u32) -> u32 {
    let x = Box::new(0);
    // x -> Box<u32>
    Let r = p(&'c *x);
    // x -> Box<shared_loan 'c u32>
    // r -> &'a u32
    // end('c):
    // x -> Box<u32>
    // r -> &'a u32
    drop(x);
    // r -> &'a u32
    *r
}

fn g<'b2>(y: &'b2 u32) -> &'b2 u32 { y }

fn main() {
    let z: u32 = 0;
    let s = &'ρ z;
    // z -> shared_loan 'ρ u32
    // s -> &'ρ u32
    let q = f<'ρ>;
    // q -> fn(for<'b2> fn(&'b2 u32) -> &'ρ u32) -> u32
    // end('ρ):
    // z -> u32
    // s -> &∅ u32
    // q -> fn(for<'b2> fn(&'b2 u32) -> &∅ u32) -> u32
    //   <= fn(for<'b2> fn(&'b2 u32) -> &'b2 u32) -> u32
    //
    // The subtyping of q uses the contravariance of the function arguments:
    //   for<'b2> fn(&'b2 u32) -> &'b2 u32  <=  for<'b2> fn(&'b2 u32) -> &∅ u32
    // which requires (output type):
    //   &β u32 <= &∅ u32

    let h = g;
    // h -> for<'b2> fn(&'b2 u32) -> &'b2 u32
    q(h);
    // calls f's body with p = g: r points into x, which is freed before *r
}
```
By introducing the lifetime $gamma$, whatever the instantiation $iota$ of `'b2`, the
subtyping requires $iota <= beta$ (input) and $gamma <= iota$ (output), while
$gamma <= beta$ does not hold (rejected).
]

#info[*Why the lifetime $delta$ in Subtype-FnPtr?*
When designing the type system I was very careful not to put too much semantic
content in the lifetimes (which are essentially identifiers) so that we would
have flexibility with regards to the constraints they satisfy. More specifically,
with the borrow-calculus as it is today, it is always possible to _add_
lifetime constraints with `Reorg-AddConstraint`, or replace a lifetime with
another lifetime with `Reorg-CollapseLifetimes`. This flexibility is very convenient
because it opens the possibility of implementing borrow-checkers that are essentially
type-inferencers: because we don't need to guess all the constraints a lifetime
may need to satisfy at the moment we introduce it, the borrow-checker implementation
can be very close to the type system. Going further, there are examples that I don't
see how to accept without this flexibility (see the #exlink(<sec-example-invariant-join>)[_Invariant join_] example, where we join types
that are invariant in their lifetime parameter, for which we
use `Reorg-CollapseLifetimes`).

The cost is that we currently don't have an operation for lifetime intersections,
and function pointer subtyping is where it bites us. This being said, we can probably
make our notion of lifetimes more general to support that (following what RustBelt
does, typically - our lifetimes correspond to atomic lifetimes, but our types could
manipulate intersections of atomic lifetimes instead, so that lifetime inequalities
_combine_ this notion of intersection with the lifetime
constraints carried by the lifetime context), but at the moment I don't see a strong need.
However, if we want to be complete with regards to rustc, we need to support
cases like the following one (this is inspired by comparators and
equality functions):

```rust
fn same<'a>(x: &'a u32, y: &'a u32) -> bool { x == y }
fn apply(p: fn(&u32, &u32) -> bool) -> bool { ... }
apply(same); // 'a must be shorter than two unrelated bound lifetimes
```

The problem is that in rust, `fn(&u32, &u32) -> bool` gets elaborated
to `for<'b, 'c> fn(&'b u32, &'c u32) -> bool`, which means that we need
to be able subtype `for<'a> fn(&'a u32, &'a u32) -> bool` to
`for<'b, 'c> fn(&'b u32, &'c u32) -> bool`.
Note that the type on the left binds a single lifetime, while the type on the
right has two unrelated lifetimes. Skipping the details, when doing the subtyping
we need to be able to use a lifetime that is shorter than both `'b` and `'c`: it
would be trivial if we had a notion of lifetime intersection, but we currently don't.

The trick is to allow subtyping the function pointer parameters by using another
fresh lifetime $delta$ that we assume is shorter than all the lifetimes in the
context (in a sense, it is the intersection of all the lifetimes). As far as I can
say, this is quite general (we could imagine introducing the set of lifetimes
that are shorter than all the subset of live lifetimes in the context, but I
believe that this doesn't actually allow more subtypings).
]

#info[
Subtyping implies shared subtyping: if
$#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau'$)$ and $tau$ is
well-formed, then $#jssubtype($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)$.
See #link("../../lean/BorrowCheck/BC/Proofs/ToShared.lean")[`Subtype.toShared`].
]

#info[
We used to have the following rule, which eliminates a conditional type, together
with a similar shared-subtyping rule (`SharedSubtype-IfThenElse-Elim`):
$ #nrule(
  name: [Subtype-IfThenElse-Elim],
  $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_0$, $tau'$)
    quad #jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_1$, $tau'$)$,
  $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
    $#tite($s$, $tau_0$, $tau_1$)$, $tau'$)$,
) $
We dropped both rules: they are not necessary in practice, and they made the
simulation proofs significantly more complex for technical reasons.
]

#info[
`Subtype-MutableBorrow-Dead-Right` and `Subtype-SharedBorrow-Dead-Right`
(and their shared-mode versions) allow replacing dead borrows with $bot$ in
_promised_ types: subtyping in promised types is indeed contravariant, meaning
we have to go from the right to the left.

They are forbidden in the $#mfnptr$ mode, as they are unsound inside function
pointers.
Example:

```rust
fn f<'a>(p : &'a mut &'a u32, x : &'a u32) { *p = x }

let h : fn(&'a mut &'a u32, &'a u32) = f<'a>;
end('a);
// h -> fn(&'empty mut &'empty u32, &'empty u32)
//
// Importantly, the borrow inside the mutable borrow is stuck at lifetime
// empty (because mutable borrows are invariant) and it must stay so:
// in particular we must preserve the fact that the shared borrow `x` must
// outlive the lifetime of the inner borrow of `p` (otherwise `*p = x`
// is not legal).
//
// But if we allow subtyping `&empty mut` as `bot` and back, we can,
// leveraging the contravariance of function inputs, forget that fact
// and subtype h to (where 'b is some live lifetime):
// h -> fn(&'empty mut &'empty u32, &'empty u32)
//   <= fn(bot(&'empty mut &'empty u32), &'empty u32)
//   <= fn(&'c mut &'b u32, &'d u32)
//
// And now we've lost the link between `p` and `x`: we can now trigger a
// use after free by calling h.
```

However, `Subtype-ReservedBorrow-Right`, which we introduced for the same purpose, is
valid in the presence of function pointers, while `Subtype-ReservedLoan-Dead-Right`
is forbidden in the $#mfnptr$ mode.
] <info-dead-right>

#info[
The original version of `Subtype-MutableLoan-RightForget`
did not require the original type to be forgettable, allowing the following
counterexample:
```
&'a mut (u32|mut_loan 'b u32)
<= mut_loan 'b (&'a mut (u32|mut_loan 'b u32)) by Subtype-MutableLoan-RightForget
<= mut_loan 'b (&'a mut (u32|u32)) by the Subtype-MutableLoan above
```
and now we lost the fact that we can not end 'a without ending 'b first!

The new rule is consistent with the fact that we're essentially creating a "ghost"
mutable borrow that we then forget (it would be equivalent to create a mutable
borrow that we then put in an anonymous variable before forgetting it, modulo
the fact that the current rule can be applied anywhere, including inside a
shared loan).

At some point, we also allowed assuming mutable loan lifetimes are dead
when subtping loans. This is unsound for similar reasons.
```
Subtype-MutableLoan
  Gamma |- alpha <= beta
  Gamma.kill beta |- tau <= tau'
  -----
  Gamma |- mut_loan alpha tau <= mut_loan beta tau'
```
]

#info[
The `Subtype-MutableLoan-RightForget` and `Subtype-SharedLoan-Subsumed` allow us to
prove the following, that we need to make the join operation work:
```rust
Cons (mut_loan 'a T) List<T> <= mut_loan 'a (Cons T List<T>)
                             <= mut_loan 'a List<T>

Cons (shared_loan 'a T) List<T> <= shared_loan 'a (Cons T List<T>)
                                <= shared_loan 'a List<T>
```
We need it to do things like this:
```rust
join(Nil, Cons (mut_loan 'a T) List<T>) = mut_loan 'a ADT<T>
```
]

*Forgettable judgement*:
A type is "forgettable" if we can remove it from the context (by replacing it with a
$bot$) without losing information (all constraints are satisfied between current types and
promised types, etc.).
The forgettable judgement
$#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)$
carries the same parameters as the subtyping judgement except the mode (it
uses regular subtyping), together with the
$#kw("inside")$ boolean that records whether the current type appears inside
a mutable borrow or a box (we need it for loans: a loan is forgettable
only if it appears inside a mutable borrow or a box).

A mutable borrow is forgettable when:
- in the future, when the borrow's lifetime is killed, the current type is
  a subtype of its promised type
- its current type is itself forgettable (at $#kw("inside") = #kw("true")$).

A box is forgettable when its inner type is forgettable at
$#kw("inside") = #kw("true")$. The reason is that forgetting a box does not
deallocate it (it leaks it): the box is thus allowed to contain outer borrows;
in contrast, #box[Eval-Free] separately requires
its inner type to be forgettable at $#kw("inside") = #kw("false")$.
A loan is forgettable when it is inside a mutable borrow or a box, or its lifetime is
dead; a *shared* loan is additionally forgettable when it is subsumed by an
enclosing shared loan recorded in $Alpha$, exactly as in
#box[Subtype-SharedLoan-Subsumed]. Subtyping and forgettability are mutually
recursive.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Subtype],
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau'$)
        quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau'$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $a$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $a$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $tau$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bot],
      $$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FnPtr],
      $$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tfnptr($n$, $cal(C)$, $#ov($tau$)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i. quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_i$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $(#ov($tau_i$))$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $#jsubtype($cal(D)$, $Delta$, $#lkill($Gamma$, $beta^?$)$, $emptyset$, $tau_c$, $tau_p$)
        quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta^?$, $Alpha$)$, $#kw("true")$,
          $tau_c$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tshrb($beta^?$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-ReservedBorrow],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)
        quad #kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta^?$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha union {beta^?}$, $#kw("inside")$, $tau$)$,
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)
        or (exists gamma^? in Alpha, Gamma tack.r beta^? <= gamma^?)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tshrl($beta^?$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-ReservedLoan],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$,
        $Alpha$, $#kw("inside")$, $#tmutl($beta^?$, $tau_f$)$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $#padtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?$)$)$,
      $forall j. quad #dat($T_d$, "forget", $j$) arrow.r.double
        #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$,
          $#kw("false")$, $tau_j$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Cons],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Struct],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?_i$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $#dfield($T_d$, "constructors").#kw("length") = 1
        quad #dconsexists($T_d$, $0$) = []$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k < #dcons($T_d$, $0$).#kw("fields").#kw("length"),
        quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        tsubst($sigma$, dconsfield($T_d$, $0$, $k$)))$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-Symbolic],
      $$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-IfThenElse],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_0$)
        quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_1$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tite($s$, $tau_0$, $tau_1$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Variants],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $V.#kw("length") = #dfield($T_d$, "constructors").#kw("length")$,
      $forall n, #ov($upsilon_k$). quad #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double
        #ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall n, #ov($upsilon_k$). quad #vlookup($V$, $n$) = #psome($#ov($upsilon_k$)$) arrow.r.double
        forall k. thin #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tvariants($Tau$, $#ov($tau$)$, $#vlookup($V$, $n$)$)$)$,
    ) $),),
  caption: [Forgettable rules (definition)],
)

where $#box[#raw("adt_lft_forgettable")]$ checks that the ambient lifetime context
entails every lifetime constraint declared by the ADT:
$
&#padtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?_i$)$) ::= \
&quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
&quad quad #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i} thin #kw("in") \
&quad quad forall (beta <= gamma) in #dfield($T_d$, "lifetimeConstraints"),
  thin Gamma tack.r sigma(beta) <= sigma(gamma)
$

#info[
We need `Forgettable-Subtype` because of ADTs: it may be possible that an ADT
is forgettable only after subtyping. It happens either because its lifetime
constraints are satisfied only after subtyping, or because of contravariant
type parameters that are not forgettable (because they contain a loan) but
can be made forgettable (subtyping in the contravariant direction typically
allows eliminating loans).

Example: $#kw("Contra<")T^−#kw(">") := C$ is declared a contravariant in $T^-$
(though it doesn't use its type parameter).
We can then do: $#tadt[#kw("Contra")][][#tmutl($alpha$, $#kw("u32")$)] <= #tadt[#kw("Contra")][][$#kw("u32")$]$.
We have that $#tadt[#kw("Contra")][][$#kw("u32")$]$ is forgettable, but $#tadt[#kw("Contra")][][#tmutl($alpha$, $#kw("u32")$)]$
is not.
]

*Environment subtyping:*
#metadata(none) <sec-env-subtyping>
Subtyping is lifted to environments pointwise:
$
  #jsubenv($cal(D)$, $Delta$, $Gamma$, $[]$, $[]$) &::= #kw("true") \
  #jsubenv($cal(D)$, $Delta$, $Gamma$,
    $(x arrow.r.bar tau :: Omega)$, $(x' arrow.r.bar tau' :: Omega')$) &::=
    x = x' and #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau$, $tau'$)
      and #jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$) \
  #jsubenv($cal(D)$, $Delta$, $Gamma$, $\_$, $\_$) &::= #kw("false")
$
