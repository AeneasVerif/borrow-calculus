#import "../helpers.typ": *

#let xs(g, a, m, t1, t2) = jxsubtype($cal(D)$, $Delta$, g, a, m, t1, t2)
#let xf(g, al, a, i, t) = jxforget($cal(D)$, $Delta$, g, al, a, i, t)
#let forb = lforbidden($Gamma$)
#let ex(g) = $#g.#kw("exists")$
#let cons(g) = $#g.#kw("consumed")$

== Subtyping Extended with Self-Referential Types <sec-extended-subtyping>

The extended subtyping judgement $#xs($Gamma$, $Alpha$, $m$, $tau$, $tau'$)$ extends
subtyping (@sec-subtyping) with the folding and unfolding of constructors with
existential lifetimes (@sec-type-declarations).
It is used only by Reorg-Subtype-Exists (@sec-reorganization).

#info[
*Use cases.* Folding a constructor $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$ into
$Tau$ hides its existential lifetimes. A hidden lifetime must be live, unconstrained,
and used by a single folded value: the lifetimes that may be bound (hidden by folding,
or revealed by unfolding) are recorded in $#ex($Gamma$)$ and are affine (binding one removes it, and the siblings of the
binding value see it as $#kw("consumed")$). The other rules must neither mention
nor compare forbidden (that is, hidden or consumed) lifetimes, so that a hidden
lifetime occurs only in the tree that hides it.
]

=== Extended lifetime context

An *extended lifetime context* $Gamma = #lxtriple($Gamma_0$, $X$, $Y$)$ is a lifetime
context $#lxctx($Gamma$) = Gamma_0$ (@sec-lifetimes) together with two finite sets of
lifetimes, $#ex($Gamma$) = X$ (the lifetimes that may be bound) and
$#cons($Gamma$) = Y$ (the lifetimes hidden in another value).
In this section, $Gamma$ ranges over extended lifetime contexts, and we write
$Gamma tack.r alpha^? <= beta^?$, $Gamma tack.r #ldead($alpha^?$)$, $Gamma.#kw("live")$,
$Gamma.#kw("frozen")$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$ and
$#preplacedead($Gamma$, $gamma$, $tau$)$ for the corresponding notions of
$#lxctx($Gamma$)$. We define:
$
  #lxext($Gamma_0$) &::= #lxtriple($Gamma_0$, $emptyset$, $emptyset$) \
  #forb &::= #ex($Gamma$) union #cons($Gamma$) \
  #lxseal($Gamma$) &::= #lxtriple($#lxctx($Gamma$)$, $emptyset$, $#forb$) \
  #lxwith($Gamma$, "exists", $X$) &::= #lxtriple($#lxctx($Gamma$)$, $X$, $#cons($Gamma$)$) \
  #lxrestrict($Gamma$, $alpha^?$) &::= #lxtriple($#lxctx($Gamma$)$,
    ${gamma in #ex($Gamma$) | Gamma tack.r alpha^? <= gamma}$,
    $#cons($Gamma$) union {gamma in #ex($Gamma$) | Gamma tack.r.not alpha^? <= gamma}$) \
  #lkill($Gamma$, $Alpha$) &::= #lxtriple($Gamma'$, $#ex($Gamma$) inter Gamma'.#kw("live")$, $#cons($Gamma$)$)
    quad "where" Gamma' = #lkill($#lxctx($Gamma$)$, $Alpha$) \
  #lextend($Gamma$, $#ov($beta$)$, $C$) &::= #lxtriple($Gamma'$, $#ex($Gamma$) inter Gamma'.#kw("live")$, $#cons($Gamma$)$)
    quad "where" Gamma' = #lextend($#lxctx($Gamma$)$, $#ov($beta$)$, $C$) \
  #lextendc($Gamma$, $C$) &::= #lextend($Gamma$, $[]$, $C$) \
  #lfreshbelow($Gamma$, $gamma$) &::=
    #lxtriple($#lfreshbelow($#lxctx($Gamma$)$, $gamma$)$, $#ex($Gamma$)$, $#cons($Gamma$)$) \
  #plfts($Gamma$) &::= #plfts($#lxctx($Gamma$)$) union #cons($Gamma$)
$
The *sealed* context $#lxseal($Gamma$)$ can neither bind nor mention the forbidden
lifetimes of $Gamma$. Below a shared loan of lifetime $alpha^?$, only the lifetimes
of $#ex($Gamma$)$ outliving the loan can be bound, hence $#lxrestrict($Gamma$, $alpha^?$)$
(a dead loan restricts nothing).
An extended lifetime context $Gamma$ is *well formed* if $#lxctx($Gamma$)$ is well formed and:
$
  #ex($Gamma$) subset.eq Gamma.#kw("live") and
  #ex($Gamma$) inter Gamma.#kw("frozen") = emptyset and
  #ex($Gamma$) inter #cons($Gamma$) = emptyset.
$

*Split:* $#lxsplit($Gamma$, $#ov($Gamma_k$)$)$ distributes some of the lifetimes of
$#ex($Gamma$)$ among the contexts $#ov($Gamma_k$)$; the lifetimes given to no context are
consumed in all of them:
$
  #lxsplit($Gamma$, $#ov($Gamma_k$)$) ::= & (forall k. thin #lxctx($Gamma_k$) = #lxctx($Gamma$))
    and union.big_k #ex($Gamma_k$) subset.eq #ex($Gamma$) \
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
constructor fields, environment bindings), which may each hide a lifetime. We do not
split it between the types describing the same value (the current types of borrows
and reserved loans, the branches of a conditional, the content of a box).
We seal promised types and loan future types: binding there would break the agreement
between the promise of a borrow and the future type of its loan. We also seal the
context where binding would be meaningless or duplicable: type arguments of ADTs,
function pointers, shared borrows and ExtSubtype-Trans. Below a live shared loan, only the
lifetimes outliving the loan may be bound, so that copies taken through views of the loan
die first.
]

=== Modes

Extended subtyping replaces the $#mshared$ mode with two shared modes:
$
  m ::= #mregular | #mfnptr | #msharedstrict | #msharedexists($rho^?$)
$
In $#msharedstrict$ the rules are those of shared subtyping, while
$#msharedexists($rho^?$)$ additionally unfolds and folds the existential lifetimes
of constructors seen through a shared borrow, instantiating them with $rho^?$.
We define:
$
  #pxshare($m$, $beta^?$) &::= #kw("if") thin m = #mfnptr thin #kw("then") thin #mfnptr
    thin #kw("else") thin #msharedexists($beta^?$) \
  #pcross($Gamma$, $#msharedexists($rho^?$)$, $beta^?$) &::=
    #kw("if") thin Gamma tack.r rho^? <= beta^? thin #kw("then") thin #msharedexists($rho^?$) \
  & quad #kw("else if") thin Gamma tack.r beta^? <= rho^? thin #kw("then") thin #msharedexists($beta^?$)
    thin #kw("else") thin #msharedstrict \
  #pcross($Gamma$, $m$, $beta^?$) &::= m quad "if" m in {#mregular, #mfnptr, #msharedstrict} \
  #pstrict($#msharedexists($rho^?$)$) &::= #msharedstrict \
  #pstrict($m$) &::= m quad "if" m in {#mregular, #mfnptr, #msharedstrict} \
  #pisshared($m$) &::= m = #msharedstrict or (exists rho^?. thin m = #msharedexists($rho^?$))
$
and we use $#padtmode($T_d$, $j$, $m$)$ as in @sec-subtyping.

#info[
*The view lifetime $rho^?$.* A shared borrow $#tshrb($beta^?$, $tau$)$ always enters
$#msharedexists($beta^?$)$: the innermost shared borrow is the one whose loan freezes
the value. Unfolding a constructor at $rho^?$ is sound because the copies taken out of the
view (e.g., copying a shared borrow field) get a lifetime bounded by $rho^?$, and are thus
dead before the value can be revealed mutably (which requires ending the loan of the
innermost shared borrow), and because the existential lifetimes of every well-formed
declaration are shared-covariant (@sec-adt-exists-shared-cov).
]

#info[
*Crossing a mutable borrow.* Behind $#tmutb($beta^?$, $tau_p$, $tau_c$)$, the value can also
be revealed by the lender once $beta^?$ ends; copies out of the view must thus also be bounded
by $beta^?$. Conversely, ending the view lifetime must cut the view path (otherwise we could
enter a dead loan of the view while the actual loan is live). Both conditions hold for the
shortest of $rho^?$ and $beta^?$, hence $#pcross($Gamma$, $m$, $beta^?$)$; if they are not
comparable, no lifetime works and we switch to $#msharedstrict$. Reserved loans are crossed in
the same manner, with their activation lifetime.
]

#info[
*Loans in views.* The inner type of a mutable loan, the promised types of borrows and the
future types of reserved values describe values that are not in place (or contracts): a value
arriving later would carry a hidden lifetime with no constraint. We compare them at
$#pstrict($m$)$. Likewise, the type arguments of an ADT are opaque (the ADT may store them
behind mutable borrows): we compare them at $#pstrict($m$)$.
]

#info[
*Function pointers.* Existential lifetimes cannot be used inside function pointers
(@sec-type-declarations), and we seal the context when comparing function pointers:
there is no value to hide lifetimes in, and instantiating an existential lifetime
in a contravariant position (e.g., at $rho^?$) would be unsound.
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
existential lifetimes outlive $alpha^?$ (ExtForgettable-Cons-Exists). The promise of a forgotten
mutable borrow mentions no forbidden lifetime, so its subtyping premise cannot re-instantiate an existential
at a lifetime the lender was promised.

#info[
*$alpha^?$ only in forgettability.* The assumption $alpha^? <= gamma$ is valid only because
the borrow is forgotten: nobody can reveal the value before the borrow ends. Assuming it
when subtyping (e.g., in the current type of a live borrow) leads to a use-after-free: once
folded with $alpha^? <= gamma$, the value could be unfolded at a fresh lifetime and its
loans ended while a reborrow of lifetime $alpha^?$ is live. For the same reason,
$alpha^?$ is reset to $emptyset$ in ADT type arguments and wherever subtyping uses
forgettability (including in ExtSubtype-MutableLoan-Right).
]

$
&#pxadtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?_i$)$) ::= \
&quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
&quad exists #ov($alpha'^?_i$). thin #ov($alpha^?_i$).#kw("length") = #ov($alpha'^?_i$).#kw("length") and\
&quad quad (forall i. thin #vlftcomp($Gamma$, dlftvariance($T_d$, $i$), $alpha^?_i$, $alpha'^?_i$)) and
  (forall i. thin alpha'^?_i in.not #forb) and \
&quad quad #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i} thin #kw("in") \
&quad quad forall (beta <= gamma) in #dfield($T_d$, "lifetimeConstraints"),
  thin Gamma tack.r sigma(beta) <= sigma(gamma)
$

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
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_"p"$, $tau_"p"$)$,
      $#xs($Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $#pstrict($m$)$, $tau_"c"$, $tau'_"c"$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tmutb($alpha^?$, $tau_"p"$, $tau_"c"$)$, $#tmutb($beta^?$, $tau'_"p"$, $tau'_"c"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^? quad alpha^?, beta^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#pxshare($m$, $beta^?$)$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tshrb($alpha^?$, $tau$)$, $#tshrb($beta^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-MutableLoan],
      $Gamma tack.r alpha^? <= beta^? quad alpha^?, beta^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $Alpha$, $#pstrict($m$)$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-ReservedBorrow],
      $Gamma tack.r alpha^? <= alpha'^? quad Gamma tack.r beta^? >= beta'^?
        quad alpha^?, alpha'^?, beta^?, beta'^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $#plftfilter($Gamma$, $beta^?$, $Alpha$)$, $#pstrict($m$)$,
          $tau_p$, $tau'_p$)
        quad #xs($#lxseal($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_f$, $tau_f$)$,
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
      $#xs($#lxseal($Gamma$)$, $emptyset$, $#pstrict($m$)$, $tau'_p$, $tau_p$)$,
      $#xs($Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $#pstrict($m$)$,
          $tau_c$, $tau'_c$)
        quad #xs($#lxseal($Gamma$)$, $Alpha$, $#pstrict($m$)$, $tau_f$, $tau'_f$)$,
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
      $#xs($#lxseal($Gamma$)$, $Alpha$, $#pstrict($m$)$, $tau_f$, $tau'_f$)$,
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
      $#xs($#lxrestrict($Gamma$, $alpha^?$)$, $Alpha union {beta^?}$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tshrl($alpha^?$, $tau$)$, $#tshrl($beta^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-SharedLoan-Subsumed],
      $m != #mfnptr quad beta^? in Alpha quad Gamma tack.r alpha^? <= beta^?
        quad alpha^?, beta^? in.not #forb$,
      $#xs($#lxrestrict($Gamma$, $alpha^?$)$, $Alpha$, $m$, $tau$, $tau'$)$,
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
      $#xs($Gamma$, $Alpha$, $#pstrict($m$)$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tmutl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-SharedLoan-Dead-Left],
      $m != #mfnptr quad Gamma tack.r #ldead($alpha^?$)$,
      $#xs($#lxrestrict($Gamma$, $alpha^?$)$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-MutableLoan-Right],
      $m != #mfnptr quad alpha^? in.not #forb$,
      $#xs($#lkill($#lxseal($Gamma$)$, $alpha^?$)$, $Alpha$, $#pstrict($m$)$, $tau$, $tau'$)
        quad #xf($Gamma$, $emptyset$, $Alpha$, $#kw("true")$, $tau$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-MutableLoan-Same],
      $alpha^? in.not #forb quad #xs($#lxseal($Gamma$)$, $Alpha$, $#pstrict($m$)$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-SharedLoan-Right],
      $alpha^? in.not #forb quad #xs($#lxrestrict($Gamma$, $alpha^?$)$, $Alpha union {alpha^?}$, $m$, $tau$, $tau'$)$,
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
        $#padtmode($T_d$, $j$, $#pstrict($m$)$)$, $#dvariance($T_d$, "typeVars", $j$)$, $tau_j$, $tau'_j$)$,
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
      ${#ov($gamma_l$)} subset.eq #ex($Gamma$) quad #pnodup($#ov($gamma_l$)$)$,
      $forall i. quad alpha'^?_i in.not #forb quad forall j. quad #pnoforbidden($Gamma$, $tau'_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j,
        #dconsexistsat($T_d$, $n$, $l$) |-> gamma_l}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $#lxsplit($#lxwith($Gamma$, "exists", $#ex($Gamma$) without {#ov($gamma_l$)}$)$, $#ov($Gamma_k$)$)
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
        quad {#ov($gamma_l$)} subset.eq #ex($Gamma$) quad #pnodup($#ov($gamma_l$)$)$,
      $forall i. quad alpha^?_i in.not #forb quad forall j. quad #pnoforbidden($Gamma$, $tau_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j,
        #dconsexistsat($T_d$, $0$, $l$) |-> gamma_l}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $0$).#kw("fields").#kw("length")$,
      $#lxsplit($#lxwith($Gamma$, "exists", $#ex($Gamma$) without {#ov($gamma_l$)}$)$, $#ov($Gamma_k$)$)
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
      $#preplacedead($Gamma$, $gamma$, $tau_"fn"$) = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$,
      $#preplacedead($Gamma$, $gamma$, $tau'_"fn"$) = #tfnptr($n'$, $C'$, $#ov($tau'_k$)$, $tau'$)$,
      $#ov($tau_k$).#kw("length") = #ov($tau'_k$).#kw("length")
        quad #pfreshv($n'$, $#ov($beta$)$, $#plfts($Gamma'$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$)$,
      $Gamma'' = #lextend($Gamma'$, $#ov($beta$)$, $#topen($#ov($beta$)$, $C'$)$)$,
      $delta in.not #plfts($Gamma''$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$,
      $Gamma''' = #lfreshbelow($Gamma''$, $delta$)$,
      $#ov($iota_i$).#kw("length") = n$,
      $forall i. thin #jlftlive($Gamma'''$, $iota_i$)$,
      $Gamma''' tack.r #topen($#ov($iota_i$)$, $C$)$,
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

#info[
*ExtSubtype-ReservedLoan-Activate* is an activation followed by ExtSubtype-MutableLoan, in which
only the second step is sealed: ExtSubtype-Trans could not compose them, since it seals both steps.
]

#v(2em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-SharedLoan-Left],
      $#pisshared($m$) quad #xs($#lxrestrict($Gamma$, $alpha^?$)$, $Alpha$, $m$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tshrl($alpha^?$, $tau$)$, $tau'$)$,
    ) $),
    $ #nrule(
      name: [ExtSubtype-Shared-Bot],
      $#pisshared($m$) quad #jcompat($cal(D)$, $tau$, $tau_p$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $#tbot($tau_p$)$)$,
    ) $,
    $ #nrule(
      name: [ExtSubtype-Shared-MutableLoan-Right],
      $#pisshared($m$) quad alpha^? in.not #forb$,
      $#xs($#lkill($#lxseal($Gamma$)$, $alpha^?$)$, $Alpha$, $#msharedstrict$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $tau$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-ReservedLoan],
      $#pisshared($m$) quad Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?
        quad alpha^?, alpha'^?, beta^?, beta'^? in.not #forb$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
      $#xs($Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $#msharedstrict$,
          $tau_c$, $tau'_c$)
        quad #xs($#lxseal($Gamma$)$, $Alpha$, $#msharedstrict$, $tau_f$, $tau'_f$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-ReservedLoan-Activate],
      $#pisshared($m$) quad Gamma tack.r #ldead($alpha^?$) quad beta^? in.not #forb$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tmutl($beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-MutableBorrow-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r alpha^? >= beta^? quad alpha^?, beta^? in.not #forb$,
      $#jcompat($cal(D)$, $tau_"p"$, $tau'_"p"$)
        quad #xs($Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $#pcross($Gamma$, $m$, $beta^?$)$,
          $tau_"c"$, $tau'_"c"$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tmutb($alpha^?$, $tau_"p"$, $tau_"c"$)$, $#tmutb($beta^?$, $tau'_"p"$, $tau'_"c"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-MutableLoan-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r rho^? <= beta^? quad alpha^?, rho^?, beta^? in.not #forb$,
      $#xs($#lxseal($Gamma$)$, $Alpha$, $#msharedstrict$, $tau$, $tau'$)$,
      $#xs($Gamma$, $Alpha$, $m$, $#tmutl($alpha^?$, $tau$)$, $#tmutl($beta^?$, $tau'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-ReservedLoan-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r rho^? <= beta'^?
        quad alpha^?, alpha'^?, rho^?, beta^?, beta'^? in.not #forb$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
        quad #xs($Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$, $#pcross($Gamma$, $m$, $alpha'^?$)$,
          $tau_c$, $tau'_c$)$,
      $#xs($#lxseal($Gamma$)$, $Alpha$, $#msharedstrict$, $tau_f$, $tau'_f$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-ReservedBorrow-Exists],
      $m = #msharedexists($rho^?$) quad Gamma tack.r rho^? <= alpha'^? quad Gamma tack.r beta^? >= beta'^?
        quad alpha^?, rho^?, alpha'^?, beta^?, beta'^? in.not #forb$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$) quad #jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-Adt-Struct-View],
      $m = #msharedexists($rho^?$) quad #dlookup($cal(D)$, $Tau$) = T_d
        quad #dfield($T_d$, "constructors").#kw("length") = 1$,
      $#ov($alpha^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")
        quad #ov($tau_j$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length")$,
      $forall i. quad alpha^?_i in.not #forb quad forall j. quad #pnoforbidden($Gamma$, $tau_j$)
        quad rho^? in.not #forb$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j,
        #dconsexistsat($T_d$, $0$, $l$) |-> rho^?}$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$,
        $#tcons($Tau$, $0$, $#ov($tau_j$)$, $(#tsubst($sigma$, $#dfield(dcons($T_d$, $0$), "fields")$))$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtSubtype-Shared-Cons-Adt-View],
      $m = #msharedexists($rho^?$) quad #dlookup($cal(D)$, $Tau$) = T_d
        quad n < #dfield($T_d$, "constructors").#kw("length")$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $forall i. quad alpha'^?_i in.not #forb quad forall j. quad #pnoforbidden($Gamma$, $tau'_j$)
        quad rho^? in.not #forb$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j,
        #dconsexistsat($T_d$, $n$, $l$) |-> rho^?}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $#lxsplit($Gamma$, $#ov($Gamma_k$)$)
        quad #ov($Gamma_k$).#kw("length") = #ov($upsilon_k$).#kw("length")$,
      $forall k. quad #xs($Gamma_k$, $Alpha$, $m$, $upsilon_k$,
        $#tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$)$,
      $#xs($Gamma$, $Alpha$, $m$,
        $#tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)$,
        $#tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$)$,
    ) $),
  ),
  caption: [Additional extended subtyping rules for the shared modes],
) <fig-ext-subtyping-shared>

#info[
*Shape of the shared-mode rules.* The rules of shared subtyping apply in both shared modes
(the components that are not in place are compared at $#msharedstrict$), so that
$#msharedexists($rho^?$)$ derives everything $#msharedstrict$ derives. The
`-Exists` and `-View` rules are the additional rules of $#msharedexists($rho^?$)$: they cross
mutable borrows and reserved loans with $#pcross($Gamma$, $m$, $beta^?$)$, compare the
lifetime of a loan seen through the view with $rho^?$ (ending $rho^?$ must end the
view of the loan), and unfold or fold constructors by instantiating their existential
lifetimes with $rho^?$ (which is sound as the existential lifetimes of well-formed
declarations are shared-covariant, @sec-adt-exists-shared-cov).
]

#v(2em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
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
      $#pnoforbidden($Gamma$, $#tfnptr($n$, $C$, $#ov($tau$)$, $tau$)$)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tfnptr($n$, $C$, $#ov($tau$)$, $tau$)$)$,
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
        quad #xf($#lxrestrict($Gamma$, $beta^?$)$, $alpha^?$, $Alpha union {beta^?}$, $#kw("inside")$, $tau$)$,
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)
        or (exists gamma^? in Alpha, gamma^? in.not #forb and Gamma tack.r beta^? <= gamma^?)$,
      $#xf($Gamma$, $alpha^?$, $Alpha$, $#kw("inside")$,
        $#tshrl($beta^?$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ExtForgettable-MutableBorrow],
      $beta^? in.not #forb quad #pnoforbidden($Gamma$, $tau_p$)
        quad #xs($#lkill($Gamma$, $beta^?$)$, $emptyset$, $#mregular$, $tau_c$, $tau_p$)$,
      $#xf($Gamma$, $beta^?$, $#plftfilter($Gamma$, $beta^?$, $Alpha$)$, $#kw("true")$, $tau_c$)$,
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
      $#pxadtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha'^?_i$)$)$,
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
        quad {#ov($gamma_l$)} subset.eq #ex($Gamma$) quad #pnodup($#ov($gamma_l$)$)$,
      $Gamma' = #lextendc($#lxwith($Gamma$, "exists", $#ex($Gamma$) without {#ov($gamma_l$)}$)$,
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
  #jxsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$) ::= & exists #ov($Gamma_i$). thin
    #lxsplit($Gamma$, $#ov($Gamma_i$)$) and
    #ov($Gamma_i$).#kw("length") = Omega.#kw("length") = Omega'.#kw("length") and \
  & forall i. thin exists x thin tau thin tau'. thin
    #elookup($Omega$, $i$) = (x arrow.r.bar tau) and #elookup($Omega'$, $i$) = (x arrow.r.bar tau')
    and #xs($Gamma_i$, $emptyset$, $#mregular$, $tau$, $tau'$)
$
