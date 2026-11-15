#import "../helpers.typ": *

#let xs(g, a, m, t1, t2) = jxsubtype($cal(D)$, $Delta$, g, a, m, t1, t2)
#let xf(g, al, a, i, t) = jxforget($cal(D)$, $Delta$, g, al, a, i, t)
#let forb = lforbidden($Gamma$)
#let ex(g) = $#g.#kw("exists")$
#let hd(g) = $#g.#kw("hide")$
#let rv(g) = $#g.#kw("reveal")$
#let cons(g) = $#g.#kw("consumed")$

== Subtyping Extended with Self-Referential Types <sec-extended-subtyping>

The extended subtyping judgement $#xs($Gamma$, $Alpha$, $m$, $tau$, $tau'$)$ extends
subtyping (@sec-subtyping) with the folding and unfolding of constructors with
existential lifetimes (@sec-type-declarations).
It is used only by Reorg-Subtype-Exists (@sec-reorganization).

#info[
*Folding and unfolding.* Folding a constructor $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$
into $Tau$ hides its existential lifetimes, taken from $#hd($Gamma$)$; unfolding reveals fresh
lifetimes, taken from $#rv($Gamma$)$.
]

=== Extended lifetime context

An *extended lifetime context* $Gamma = #lxquad($Gamma_0$, $H$, $R$, $Y$)$ is a lifetime
context $#lxctx($Gamma$) = Gamma_0$ (@sec-lifetimes) together with three finite sets of
lifetimes, $#hd($Gamma$) = H$ (the lifetimes that may be hidden by a fold),
$#rv($Gamma$) = R$ (the lifetimes that may be revealed by an unfold) and
$#cons($Gamma$) = Y$ (the lifetimes hidden in another value). We write
$#ex($Gamma$) ::= #hd($Gamma$) union #rv($Gamma$)$ for the lifetimes that may be bound.
In this section, $Gamma$ ranges over extended lifetime contexts, and we write
$Gamma tack.r alpha^? <= beta^?$, $Gamma tack.r #ldead($alpha^?$)$, $Gamma.#kw("live")$,
$Gamma.#kw("frozen")$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$,
$#preplacedead($Gamma$, $gamma$, $tau$)$ and
$#padtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?_i$)$)$ for the corresponding
notions of $#lxctx($Gamma$)$. We define:
$
  #lxext($Gamma_0$) &::= #lxquad($Gamma_0$, $emptyset$, $emptyset$, $emptyset$) \
  #forb &::= #ex($Gamma$) union #cons($Gamma$) \
  #lxseal($Gamma$) &::= #lxquad($#lxctx($Gamma$)$, $emptyset$, $emptyset$, $#forb$) \
  #lxsealifdead($Gamma$, $alpha^?$, $beta^?$) &::= #kw("if") thin alpha^? = emptyset or beta^? = emptyset
    thin #kw("then") thin #lxseal($Gamma$) thin #kw("else") thin Gamma \
  #lxwith($Gamma$, "hide", $X$) &::= #lxquad($#lxctx($Gamma$)$, $X$, $#rv($Gamma$)$, $#cons($Gamma$)$) \
  #lxwith($Gamma$, "reveal", $X$) &::= #lxquad($#lxctx($Gamma$)$, $#hd($Gamma$)$, $X$, $#cons($Gamma$)$) \
  #lkill($Gamma$, $alpha^?$) &::= #lxquad($Gamma'$, $#hd($Gamma$) inter Gamma'.#kw("live")$,
    $#rv($Gamma$) inter Gamma'.#kw("live")$, $#cons($Gamma$)$)
    quad "where" Gamma' = #lkill($#lxctx($Gamma$)$, $alpha^?$) \
  #lextend($Gamma$, $#ov($beta$)$, $cal(C)$) &::= #lxquad($Gamma'$, $#hd($Gamma$) inter Gamma'.#kw("live")$,
    $#rv($Gamma$) inter Gamma'.#kw("live")$, $#cons($Gamma$)$)
    quad "where" Gamma' = #lextend($#lxctx($Gamma$)$, $#ov($beta$)$, $cal(C)$) \
  #lextendc($Gamma$, $cal(C)$) &::= #lextend($Gamma$, $[]$, $cal(C)$) \
  #lfreshbelow($Gamma$, $gamma$) &::=
    #lxquad($#lfreshbelow($#lxctx($Gamma$)$, $gamma$)$, $#hd($Gamma$)$, $#rv($Gamma$)$, $#cons($Gamma$)$) \
  #plfts($Gamma$) &::= #plfts($#lxctx($Gamma$)$) union #cons($Gamma$)
$
The *sealed* context $#lxseal($Gamma$)$ can neither bind nor mention the forbidden
lifetimes of $Gamma$.
The current type of a mutable borrow is compared in $#lxsealifdead($Gamma$, $alpha^?$, $beta^?$)$,
so that no existential is folded or unfolded below a dead borrow.
An extended lifetime context $Gamma$ is *well formed* if $#lxctx($Gamma$)$ is well formed and:
$
  #ex($Gamma$) subset.eq Gamma.#kw("live") and
  #ex($Gamma$) inter Gamma.#kw("frozen") = emptyset and
  #ex($Gamma$) inter #cons($Gamma$) = emptyset and
  #hd($Gamma$) inter #rv($Gamma$) = emptyset.
$

*Split:* $#lxsplit($Gamma$, $#ov($Gamma_k$)$)$ distributes some of the lifetimes of
$#hd($Gamma$)$ and of $#rv($Gamma$)$ among the contexts $#ov($Gamma_k$)$; the lifetimes given to no context are
consumed in all of them:
$
  #lxsplit($Gamma$, $#ov($Gamma_k$)$) ::= & (forall k. thin #lxctx($Gamma_k$) = #lxctx($Gamma$))
    and union.big_k #hd($Gamma_k$) subset.eq #hd($Gamma$)
    and union.big_k #rv($Gamma_k$) subset.eq #rv($Gamma$) \
  & and (forall k thin j. thin k != j arrow.r.double #ex($Gamma_k$) inter #ex($Gamma_j$) = emptyset) \
  & and (forall k. thin #cons($Gamma_k$) = #cons($Gamma$) union (#ex($Gamma$) without #ex($Gamma_k$))).
$

*No forbidden lifetime:* writing $#plftsnl($tau$)$ for the free lifetimes of $tau$
(including those of the constraints of function pointers), ignoring layout annotations
(bottom annotations and the type arguments of unfolded constructors):
$
  #pnoforbidden($Gamma$, $tau$) ::= #plftsnl($tau$) inter #forb = emptyset.
$

#info[
*Splitting.* We split $#ex($Gamma$)$ between sibling values (tuple components,
constructor fields, environment bindings) and between the two steps of ExtForgettable-Subtype.
We seal it in promised types, future types, the current types of dead borrows,
mutable-loan contents, type arguments of ADTs,
function pointers, shared borrows, shared loans and ExtSubtype-Trans.
]

=== Modes

Extended subtyping uses the modes $m in {#mregular, #mshared, #mfnptr}$ and the helpers
$#pshare($m$)$ and $#padtmode($T_d$, $j$, $m$)$ of subtyping (@sec-subtyping).
The contents of shared borrows and shared loans are compared in sealed contexts, so that
constructors with existential lifetimes are never folded or unfolded through them.

#info[
*Function pointers* are compared in a sealed context: they hold no value to hide lifetimes in.
]

=== Judgements

We use the following abbreviations:
$
  #vxsubtype($cal(D)$, $Delta$, $Gamma$, $m$, $#vcovar$, $tau$, $tau'$)
    &::= #xs($Gamma$, $emptyset$, $m$, $tau$, $tau'$) \
  #vxsubtype($cal(D)$, $Delta$, $Gamma$, $m$, $#vcontra$, $tau$, $tau'$)
    &::= #xs($Gamma$, $emptyset$, $m$, $tau'$, $tau$) \
  #vxsubtype($cal(D)$, $Delta$, $Gamma$, $m$, $#vinv$, $tau$, $tau'$)
    &::= #xs($Gamma$, $emptyset$, $m$, $tau$, $tau'$)
    and #xs($Gamma$, $emptyset$, $m$, $tau'$, $tau$)
$

The *extended forgettable judgement* $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$, $tau$)$
additionally carries the lifetime $alpha^?$ of the innermost mutable borrow being forgotten
(set by ExtForgettable-MutableBorrow); when forgetting a constructor, we may assume that its
existential lifetimes outlive $alpha^?$ (ExtForgettable-Cons-Exists).
ExtForgettable-Subtype mirrors Forgettable-Subtype (@sec-subtyping), splitting the context between its two steps.

#info[
*$alpha^?$ only in forgettability.* The assumption $alpha^? <= gamma$ is valid only for a
forgotten borrow, so $alpha^?$ is reset to $emptyset$ in ADT type arguments and wherever
subtyping uses forgettability.
]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ExtSubtype-Refl],
      $#pnoforbidden($Gamma$, $tau$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $tau$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-Literal-Value],
      $$,
      $#xs($Gamma$, $Alpha$, $m$, $l i t$, $tau_(l i t)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Trans],
      $#xs($#lxseal($Gamma$)$, $Alpha$, $m$, $tau_0$, $tau_1$)
        quad #xs($#lxseal($Gamma$)$, $Alpha$, $m$, $tau_1$, $tau_2$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau_0$, $tau_2$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^? quad alpha^?, beta^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $emptyset$, $m$, $tau'_"p"$, $tau_"p"$)$,
      $#xs($#lxsealifdead($Gamma$, $alpha^?$, $beta^?$)$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $m$,
        $tau_"c"$, $tau'_"c"$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tmutb($alpha^?$, $tau_"p"$, $tau_"c"$)$, $#tmutb($beta^?$, $tau'_"p"$, $tau'_"c"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^? quad alpha^?, beta^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#pshare($m$)$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-MutableLoan],
      $Gamma tack.r alpha^? <= beta^? quad alpha^?, beta^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-ReservedBorrow],
      $Gamma tack.r alpha^? <= alpha'^? quad Gamma tack.r beta^? >= beta'^?
        quad alpha^?, alpha'^?, beta^?, beta'^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $#plftfilter($Gamma$, $beta^?$, $Alpha$)$, $m$,
          $tau_p$, $tau'_p$)
        quad #xs($#lxseal($Gamma$)$, $emptyset$, $m$, $tau'_f$, $tau_f$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-ReservedBorrow-Activate],
      $m != #mfnptr quad Gamma tack.r #ldead($alpha^?$) quad beta^? in.not #forb$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-ReservedBorrow-Right],
      $alpha^?, beta^? in.not #forb$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?
        quad alpha^?, alpha'^?, beta^?, beta'^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $emptyset$, $m$, $tau'_p$, $tau_p$)$,
      $#xs($#lxsealifdead($Gamma$, $alpha^?$, $alpha'^?$)$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $m$,
          $tau_c$, $tau'_c$)
        quad #xs($#lxseal($Gamma$)$, $Alpha$, $m$, $tau_f$, $tau'_f$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-ReservedLoan-Activate],
      $m != #mfnptr quad Gamma tack.r #ldead($alpha^?$) quad Gamma tack.r beta^? <= beta'^?
        quad beta^?, beta'^? in.not #forb$,
      $#jcompat($cal(D)$, $tau_c$, $tau_f$)
        quad #xf($Gamma$, $emptyset$, $emptyset$, $#kw("false")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#xs($#lxseal($Gamma$)$, $Alpha$, $m$, $tau_f$, $tau'_f$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tmutl($beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-ReservedLoan-Dead-Right],
      $m != #mfnptr quad Gamma tack.r #ldead($alpha^?$) quad beta^? in.not #forb$,
      $#pnoforbidden($Gamma$, $tau_p$) quad #pnoforbidden($Gamma$, $tau_c$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tmutl($beta^?$, $tau_f$)$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-SharedLoan],
      $Gamma tack.r alpha^? <= beta^? quad alpha^?, beta^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $Alpha union {beta^?}$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-SharedLoan-Subsumed],
      $m != #mfnptr quad beta^? in Alpha quad Gamma tack.r alpha^? <= beta^?
        quad alpha^?, beta^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $),
    $ #nrule(
      name: [ExtSubtype-Box],
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tbox($tau$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-Bot],
      $#xf($Gamma$, $emptyset$, $Alpha$, $#kw("false")$, $tau$)
        quad #jcompat($cal(D)$, $tau_b$, $tau$)$,
      $m = #mfnptr arrow.r.double exists tau''. thin tau = #tbot($tau''$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-MutableLoan-Dead-Left],
      $m != #mfnptr quad Gamma tack.r #ldead($alpha^?$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-SharedLoan-Dead-Left],
      $m != #mfnptr quad Gamma tack.r #ldead($alpha^?$)$,
      $#xs($#lxseal($Gamma$)$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-MutableLoan-Right],
      $m != #mfnptr quad alpha^? in.not #forb$,
      $#xs($#lkill($#lxseal($Gamma$)$, $alpha^?$)$, $Alpha$, $m$, $tau$, $tau'$)
        quad #xf($Gamma$, $emptyset$, $Alpha$, $#kw("true")$, $tau$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-MutableLoan-Same],
      $alpha^? in.not #forb quad #xs($#lxseal($Gamma$)$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-SharedLoan-Right],
      $alpha^? in.not #forb quad #xs($#lxseal($Gamma$)$, $Alpha union {alpha^?}$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Tuple],
      $#ov($tau_i$).#kw("length") = #ov($tau'_i$).#kw("length")
        quad #lxsplit($Gamma$, $#ov($Gamma_i$)$)
        quad #ov($Gamma_i$).#kw("length") = #ov($tau_i$).#kw("length")$,
      $forall i. quad #xs($Gamma_i$, $Alpha$, $m$, $tau_i$, $tau'_i$)$,
      $#xs($Gamma$, $Alpha$, $m$, $(#ov($tau_i$))$, $(#ov($tau'_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #ov($alpha'^?_i$).#kw("length")
        quad #ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall i. quad vlftcomp(Gamma, dvariance(T_d, "lifetimes", i), alpha^?_i, alpha'^?_i)
        quad forall i. quad alpha^?_i, alpha'^?_i in.not #forb$,
      $forall j. quad #pnoforbidden($Gamma$, $tau_j$) and #pnoforbidden($Gamma$, $tau'_j$)$,
      $forall j. quad #vxsubtype($cal(D)$, $Delta$, $#lxseal($Gamma$)$,
        $#padtmode($T_d$, $j$, $m$)$, $#dvariance($T_d$, "typeVars", $j$)$, $tau_j$, $tau'_j$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")
        quad #lxsplit($Gamma$, $#ov($Gamma_k$)$)
        quad #ov($Gamma_k$).#kw("length") = #ov($upsilon_k$).#kw("length")$,
      $forall k. quad #xs($Gamma_k$, $Alpha$, $m$, $upsilon_k$, $upsilon'_k$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)$,
        $#tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Cons-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")
        quad #ov($gamma_l$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")$,
      ${#ov($gamma_l$)} subset.eq #hd($Gamma$) quad #pnodup($#ov($gamma_l$)$)$,
      $forall i. quad alpha'^?_i in.not #forb quad forall j. quad #pnoforbidden($Gamma$, $tau'_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j,
        #dconsexistsat($T_d$, $n$, $l$) |-> gamma_l}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $#lxsplit($#lxwith($Gamma$, "hide", $#hd($Gamma$) without {#ov($gamma_l$)}$)$, $#ov($Gamma_k$)$)
        quad #ov($Gamma_k$).#kw("length") = #ov($upsilon_k$).#kw("length")$,
      $forall k. quad #xs($Gamma_k$, $Alpha$, $m$, $upsilon_k$,
        $#tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Adt-Struct],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#dfield($T_d$, "constructors").#kw("length") = 1$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($gamma_l$).#kw("length") = #dconsexists($T_d$, $0$).#kw("length")
        quad {#ov($gamma_l$)} subset.eq #rv($Gamma$) quad #pnodup($#ov($gamma_l$)$)$,
      $forall i. quad alpha^?_i in.not #forb quad forall j. quad #pnoforbidden($Gamma$, $tau_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j,
        #dconsexistsat($T_d$, $0$, $l$) |-> gamma_l}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $0$).#kw("fields").#kw("length")$,
      $#lxsplit($#lxwith($Gamma$, "reveal", $#rv($Gamma$) without {#ov($gamma_l$)}$)$, $#ov($Gamma_k$)$)
        quad #ov($Gamma_k$).#kw("length") = #ov($upsilon_k$).#kw("length")$,
      $forall k. quad #xs($Gamma_k$, $Alpha$, $m$,
        $#tsubst($sigma$, dconsfield($T_d$, $0$, $k$))$, $upsilon_k$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$,
        $#tcons($Tau$, $0$, $#ov($tau'_j$)$, $#ov($upsilon_k$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-FnPtr],
      $#pnoforbidden($Gamma$, $tau_"fn"$) quad #pnoforbidden($Gamma$, $tau'_"fn"$)$,
      $gamma in.not #plfts($Gamma$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$,
      $Gamma' = #lfreshbelow($#lxseal($Gamma$)$, $gamma$)$,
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
      $forall k. quad #xs($Gamma'''$, $emptyset$, $#mfnptr$,
          $#topen($#ov($beta$)$, $tau'_k$)$, $#topen($#ov($iota_i$)$, $tau_k$)$)$,
      $#xs($Gamma'''$, $emptyset$, $#mfnptr$,
          $#topen($#ov($iota_i$)$, $tau$)$, $#topen($#ov($beta$)$, $tau'$)$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau_"fn"$, $tau'_"fn"$)$,
    ) $),
    $ #nrule(
      name: [ExtSubtype-Symbolic-Elim],
      $m != #mfnptr$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tsymb($s$, $tau_"lit"$)$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-SymbolicSubtype],
      $m != #mfnptr quad #xs($Gamma$, $Alpha$, $m$, $tau_"lit"$, $tau'_"lit"$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tsymb($s$, $tau_"lit"$)$, $#tsymb($s$, $tau'_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-IfThenElse],
      $#xs($Gamma$, $Alpha$, $m$, $tau_0$, $tau'_0$)
        quad #xs($Gamma$, $Alpha$, $m$, $tau_1$, $tau'_1$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tite($s$, $tau_0$, $tau_1$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
  ),
  caption: [Extended subtyping rules (definition)],
) <fig-ext-subtyping>

#v(2em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-SharedLoan-Left],
      $#xs($#lxseal($Gamma$)$, $Alpha$, $#mshared$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $#mshared$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $),
    $ #nrule(
      name: [ExtSubtype-Shared-Bot],
      $#jcompat($cal(D)$, $tau$, $tau_p$)$,
      $#xs($Gamma$, $Alpha$, $#mshared$, $tau$, $#tbot($tau_p$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-Shared-MutableLoan-Right],
      $alpha^? in.not #forb$,
      $#xs($#lkill($#lxseal($Gamma$)$, $alpha^?$)$, $Alpha$, $#mshared$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $#mshared$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?
        quad alpha^?, alpha'^?, beta^?, beta'^? in.not #forb$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
      $#xs($#lxsealifdead($Gamma$, $alpha^?$, $alpha'^?$)$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $#mshared$,
          $tau_c$, $tau'_c$)
        quad #xs($#lxseal($Gamma$)$, $Alpha$, $#mshared$, $tau_f$, $tau'_f$)$,
      $#xs($Gamma$, $Alpha$, $#mshared$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-ReservedLoan-Activate],
      $Gamma tack.r #ldead($alpha^?$) quad beta^? in.not #forb$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#xs($Gamma$, $Alpha$, $#mshared$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tmutl($beta^?$, $tau_f$)$)$,
    ) $),
  ),
  caption: [Additional rules for extended shared subtyping],
) <fig-ext-subtyping-shared>

#v(2em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-Subtype],
      $#lxsplit($Gamma$, $[Gamma_1, Gamma_2]$)$,
      $#xs($Gamma_1$, $Alpha$, $#mregular$, $tau$, $tau'$)
        quad #xf($Gamma_2$, $alpha^?$, $Alpha$, $#kw("inside")$, $tau'$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$, $tau$)$,
    ) $),
    $ #nrule(
      name: [ExtForgettable-Var],
      $#jtyforget($Delta$, $a$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$, $a$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-Box],
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("true")$, $tau$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-Literal],
      $$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-SharedBorrow],
      $#pnoforbidden($Gamma$, $#tshrb($beta^?$, $tau$)$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tshrb($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-Bot],
      $$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-FnPtr],
      $#pnoforbidden($Gamma$, $#tfnptr($n$, $cal(C)$, $#ov($tau$)$, $tau$)$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tfnptr($n$, $cal(C)$, $#ov($tau$)$, $tau$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-Tuple],
      $#lxsplit($Gamma$, $#ov($Gamma_i$)$)
        quad #ov($Gamma_i$).#kw("length") = #ov($tau_i$).#kw("length")$,
      $forall i. quad #xf($Gamma_i$, $alpha^?$, $Alpha$, $#kw("inside")$, $tau_i$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$, $(#ov($tau_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-MutableLoan],
      $beta^? in.not #forb
        quad #xf($#lxseal($Gamma$)$, $alpha^?$, $Alpha$, $#kw("inside")$, $tau$)
        quad #kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta^?$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-SharedLoan],
      $beta^? in.not #forb
        quad #xf($#lxseal($Gamma$)$, $alpha^?$, $Alpha union {beta^?}$, $#kw("inside")$, $tau$)$,
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)
        or (exists gamma^? in Alpha, gamma^? in.not #forb and Gamma tack.r beta^? <= gamma^?)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tshrl($beta^?$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-MutableBorrow],
      $beta^? in.not #forb quad #pnoforbidden($Gamma$, $tau_p$)$,
      $#xs($#lxsealifdead($#lxquad($#lxctx($(#lkill($Gamma$, $beta^?$))$)$, $#hd($(#lkill($Gamma$, $beta^?$))$)$, $emptyset$,
          $#cons($Gamma$) union #rv($Gamma$)$)$, $beta^?$, $beta^?$)$, $emptyset$, $#mregular$, $tau_c$, $tau_p$)$,
      $#xf($#lxsealifdead($Gamma$, $beta^?$, $beta^?$)$, $beta^?$, $#plftfilter($Gamma$, $beta^?$, $Alpha$)$,
        $#kw("true")$, $tau_c$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-ReservedBorrow],
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tresb($alpha'^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-ReservedLoan],
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tmutb($alpha'^?$, $tau_p$, $tau_c$)$)
        quad #xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$, $#tmutl($beta^?$, $tau_f$)$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tresl($alpha'^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha'^?_i$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $forall i. quad alpha'^?_i in.not #forb quad forall j. quad #pnoforbidden($Gamma$, $tau_j$)$,
      $#padtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha'^?_i$)$)$,
      $forall j. quad #dat($T_d$, "forget", $j$) arrow.r.double
        #xf($#lxseal($Gamma$)$, $emptyset$, $emptyset$, $#kw("false")$, $tau_j$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-Cons],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")
        quad n < #dfield($T_d$, "constructors").#kw("length")$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $#lxsplit($Gamma$, $#ov($Gamma_k$)$)
        quad #ov($Gamma_k$).#kw("length") = #ov($upsilon_k$).#kw("length")$,
      $forall k. quad #xf($Gamma_k$, $alpha^?$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-Cons-Exists],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")
        quad n < #dfield($T_d$, "constructors").#kw("length")$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $#ov($gamma_l$).#kw("length") = #dconsexists($T_d$, $n$).#kw("length")
        quad {#ov($gamma_l$)} subset.eq #hd($Gamma$) quad #pnodup($#ov($gamma_l$)$)$,
      $Gamma' = #lextendc($#lxwith($Gamma$, "hide", $#hd($Gamma$) without {#ov($gamma_l$)}$)$,
        ${alpha^? <= gamma_l | l}$)$,
      $#lxsplit($Gamma'$, $#ov($Gamma_k$)$)
        quad #ov($Gamma_k$).#kw("length") = #ov($upsilon_k$).#kw("length")$,
      $forall k. quad #xf($Gamma_k$, $alpha^?$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-Struct],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha'^?_i$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $#dfield($T_d$, "constructors").#kw("length") = 1
        quad #dconsexists($T_d$, $0$) = []$,
      $forall i. quad alpha'^?_i in.not #forb quad forall j. quad #pnoforbidden($Gamma$, $tau_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $#lxsplit($Gamma$, $#ov($Gamma_k$)$)
        quad #ov($Gamma_k$).#kw("length") = #dcons($T_d$, $0$).#kw("fields").#kw("length")$,
      $forall k. quad #xf($Gamma_k$, $alpha^?$, $Alpha$, $#kw("inside")$,
        tsubst($sigma$, dconsfield($T_d$, $0$, $k$)))$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau_j$)$]$)$,
    ) $),
    $ #nrule(
      name: [ExtForgettable-Symbolic],
      $$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    $ #nrule(
      name: [ExtForgettable-IfThenElse],
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$, $tau_0$)
        quad #xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$, $tau_1$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tite($s$, $tau_0$, $tau_1$)$)$,
    ) $,
  ),
  caption: [Extended forgettable rules (definition)],
) <fig-ext-forgettable>

*Extended environment subtyping:* the environment is split between the bindings.
$
  #jxsubenv($cal(D)$, $Delta$, $Gamma$, $[]$, $[]$) &::= #kw("true") \
  #jxsubenv($cal(D)$, $Delta$, $Gamma$,
    $(x arrow.r.bar tau :: Omega)$, $(x' arrow.r.bar tau' :: Omega')$) &::=
    x = x' and exists Gamma_1 thin Gamma_2. thin #lxsplit($Gamma$, $[Gamma_1, Gamma_2]$) \
    & quad and #xs($Gamma_1$, $emptyset$, $#mregular$, $tau$, $tau'$)
      and #jxsubenv($cal(D)$, $Delta$, $Gamma_2$, $Omega$, $Omega'$) \
  #jxsubenv($cal(D)$, $Delta$, $Gamma$, $\_$, $\_$) &::= #kw("false")
$
