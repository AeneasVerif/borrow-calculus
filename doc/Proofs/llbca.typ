#import "../helpers.typ": *

= LLBC^α

$"LLBC"^alpha$ is LLBC with type annotations. The types $tau$ referred to below are BC types.

#let llbca = $"LLBC"^alpha$
#let avml(l, a, t) = $#kw("ML") #l thin #a thin #t$
#let avmb(l, a, tp, vc) = $#kw("MB") #l thin #a thin (#tp | #vc)$
#let avrl(l, v) = $#kw("RL") #l thin #v$
#let avrb(l) = $#kw("RB") #l$
#let avsl(l, a, v, t) = $#kw("SL") #l thin #a thin #v thin #t$
#let avsb(l, p, a, tc) = $#kw("SB") #l thin #p thin #a thin #tc$
#let avbox(v) = $#kw("Box") #v$
#let avcons(v) = $#kw("Cons") (#v)$
#let avbot(t) = $bot(#t)$

/// Access projection on value: Ω ⊢ v[P] ⇒^k v', Π
#let jplaceval(omega, pi, ty, projs, k, ty2, path) = $#omega, #pi tack.r #ty [#projs] =>^#k #ty2, #path$

*Values:*
$
  v ::=& &"               "& "values" \
    & #kw("true") | #kw("false") | #kw("0u32") | #kw("1u32") | ... && "literal values" \
    & x, y, ... && "symbolic values" \
    & (#ov($v$)) && "tuple" \
    & #avml($ell$, $alpha$, $tau$) && "mutable loan" \
    & #avmb($ell$, $alpha$, $tau_"promise"$, $v_"cur"$) && "mutable borrow" \
    & #avsl($ell$, $alpha$, $v$, $tau$) && "shared loan" \
    & #avsb($ell$, $p$, $alpha$, $tau$) && "shared borrow (note that p is a list of *field* projections and *box* derefences)" \
    & #avrl($ell$, $v$) && "reserved loan" \
    & #avrb($ell$) && "reserved borrow" \
    & #avbox($v$) && "box" \
    & #avcons($#ov($v$)$) && "constructor" \
    & #avbot($tau$) && "bottom" \
$

where $ell$ is a unique loan identifier and $alpha$ is a lifetime.
Note that shared borrows point to a shared loan (uniquely identified by $ell$), and inside this shared loan a sub-value identified by the list of field projections $p$ (note that this path is limited to field projections and box dereferences: it doesn't allow borrow dereferences).

#let vcur(l) = $#box[#raw("cur")$(#l)$]$
#let vty(v) = $#box[#raw("type_of")$(#v)$]$
#let strip_shared_loans_v(v) = $#box[#raw("strip_shared_loans")$(#v)$]$
#let vboolneg(v) = $#box[#raw("bool_neg")$(#v)$]$
#let vu32add(v1, v2) = $#box[#raw("u32_add")$(#v1, #v2)$]$

== Path Access

Similarly to BC, an access is controlled by a capability $k in {#kmut, #kread, #kshared($ell^?$)}$.
The rules operate on _values_ rather than types. Note that mutable loans (`ML ℓ α τ`) contain only a type annotation (not a value): they cannot be projected into.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Read-Base],
      $Omega[x] = v quad #jreadty($v$, $Pi$, $v'$)$,
      $#jread($Omega$, $(x, Pi)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-Empty],
      $$,
      $#jreadty($v$, $#pempty$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-DerefBox],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($#avbox($v$)$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($v_c$, $Pi$, $v'$)$,
      $#jreadty($(#avmb($ell$, $alpha$, $tau_p$, $v_c$))$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($#avsl($ell$, $alpha$, $v$, $tau$)$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $#jreadty($v_i$, $Pi$, $v'$)$,
      $#jreadty($(#ov($v$))$, $.i :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldCons],
      $#jreadty($v_f$, $Pi$, $v'$)$,
      $#jreadty($#avcons(ov($v$))$, $.f :: Pi$, $v'$)$,
    ) $,
  ),
  caption: [#llbca path read rules],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Write-Base],
      $Omega[x] = v$,
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwrite($Omega$, $(x, Pi)$, $v_n$, $Omega[x := v']$)$,
    ) $,
    $ #nrule(
      name: [Write-Empty],
      $$,
      $#jwritety($v$, $#pempty$, $v_n$, $v_n$)$,
    ) $,
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avbox($v$))$, $* :: Pi$, $v_n$, $#avbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_n$, $v'_"cur"$)$,
      $#jwritety($(#avmb($ell$, $alpha$, $tau_p$, $v_"cur"$))$, $* :: Pi$, $v_n$, $#avmb($ell$, $alpha$, $tau_p$, $v'_"cur"$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avsl($ell$, $alpha$, $v$, $tau$))$, $#ploan :: Pi$, $v_n$, $#avsl($ell$, $alpha$, $v'$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Write-ReservedLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avrl($ell$, $v$))$, $#ploan :: Pi$, $v_n$, $#avrl($ell$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldTuple],
      $#jwritety($v_i$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#ov($v$))$, $.i :: Pi$, $v_n$, $(v_0, ..., v', ..., v_m)$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldCons],
      $#jwritety($v_f$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($#avcons(ov($v$))$, $.f :: Pi$, $v_n$, $#avcons($v_0, ..., v', ..., v_m$)$)$,
    ) $,
  ),
  caption: [$"LLBC"^alpha$ path write rules],
)

= Place Evaluation

In #llbca, similarly to LLBC, when dereferencing shared borrows we might have to jump to a shared loan elsewhere in the environment.
For this reason, the judgement that evaluates projections over a value are parameterized by an environment and a path prefix (to the left of the $tack.r$).

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      $Omega[x] = v quad #jplaceval($Omega$, $(x, [])$, $v$, $P$, $k$, $v'$, $pi$)$,
      $#jplace($Omega$, $(x, P)$, $k$, $v'$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $k in {kmut, kread, kshared(emptyset)}$,
      $#jplaceval($Omega$, $pi$, $v$, $#pempty$, $k$, $v$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplaceval($Omega$, $pi pconcat [*]$, $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplacety($(#tbox($v$))$, $* :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jplaceval($Omega$, $pi pconcat [*]$, $v_c$, $P$, $k$, $v'$, $pi'$)$,
      $#jplacety($(#avmb($ell$, $alpha$, $tau_p$, $v_c$))$, $* :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Read-SharedBorrow],
      $#jread($Omega$, $pi'$, $#avsl($ell$, $beta$, $v$, $tau_l$)$)$,
      $#jplaceval($Omega$, $pi'$, $v$, $P pconcat P'$, $#kread$, $v'$, $pi''$)$,
      $#jplaceval($Omega$, $pi$, $(#avsb($ell$, $P$, $alpha$, $tau$))$, $* :: P'$, $#kread$, $v'$, $pi''$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Read-SharedLoan],
      $k != kmut quad #jplaceval($Omega$, $pi pconcat [ploan]$, $v$, $P$, $k$, $v'$, $pi$)$,
      $#jplaceval($Omega$, $pi$, $(#avsl($ell$, $alpha$, $v$, $tau$))$, $P$, $k$, $v'$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      $#jread($Omega$, $pi'$, $#avsl($ell$, $beta$, $v$, $tau_l$)$)$,
      $#jplaceval($Omega$, $pi'$, $v$, $P pconcat P'$, $#kshared($gamma$)$, $v'$, $pi''$)$,
      $#jplaceval($Omega$, $pi$, $(#avsb($ell$, $P$, $alpha$, $tau$))$, $* :: P'$, $#kshared($gamma$)$, $v'$, $pi''$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Select-SharedBorrow],
      $#jread($Omega$, $pi'$, $#avsl($ell$, $beta$, $v$, $tau_l$)$)$,
      $#jplaceval($Omega$, $pi'$, $v$, $P pconcat P'$, $#kread$, $v'$, $pi''$)$,
      $#jplaceval($Omega$, $pi$, $(#avsb($ell$, $P$, $alpha$, $tau$))$, $* :: P'$, $#kshared($alpha$)$, $v'$, $pi''$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Select-SharedLoan],
      $#jplaceval($Omega$, $pi pconcat [ploan]$, $v$, $P$, $#kshared($emptyset$)$, $v'$, $pi'$)$,
      $#jplaceval($Omega$, $pi$, $(#avsl($ell$, $alpha$, $v$, $tau$))$, $P$, $#kshared($alpha$)$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $#jplaceval($Omega$, $pi pconcat [.i]$, $v_i$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Omega$, $pi$, $(#ov($v_i$))$, $.i :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Cons],
      $#jplaceval($Omega$, $pi pconcat [.f]$, $v_f$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Omega$, $pi$, $(#tcons($#ov($v_f$)$))$, $.f :: P$, $k$, $v'$, $pi'$)$,
    ) $,
  ),
  caption: [#llbca place evaluation rules],
)

== Conversion from #llbca to BC

#let jtobc(v, t) = $tack.r #v arrow.squiggly #t$

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [ToBc-Literal],
      $$,
      $#jtobc($v_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Tuple],
      $forall i. quad #jtobc($v_i$, $tau_i$)$,
      $#jtobc($(#ov($v_i$))$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutLoan],
      $$,
      $#jtobc($#avml($ell$, $alpha$, $tau$)$, $#tmutl($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutBorrow],
      $#jtobc($v_c$, $tau_c$)$,
      $#jtobc($#avmb($ell$, $alpha$, $tau_p$, $v_c$)$, $#tmutb($alpha$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedLoan],
      $$,
      $#jtobc($#avsl($ell$, $alpha$, $v$, $tau$)$, $#tshrl($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedBorrow],
      $$,
      $#jtobc($#avsb($ell$, $P$, $alpha$, $tau$)$, $#tshrb($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-ReservedLoan],
      $#jtobc($v$, $tau$)$,
      $#jtobc($#avrl($ell$, $v$)$, $#tresl($ell$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-ReservedBorrow],
      $$,
      $#jtobc($#avrb($ell$)$, $#tresb($ell$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Box],
      $#jtobc($v$, $tau$)$,
      $#jtobc($#avbox($v$)$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Cons],
      $forall i. quad #jtobc($v_i$, $tau_i$)$,
      $#jtobc($#avcons($#ov($v_i$)$)$, $#tcons($#ov($tau_i$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Bottom],
      $$,
      $#jtobc($#avbot($tau$)$, $#tbot($tau$)$)$,
    ) $,
  ),
  caption: [Conversion from $"LLBC"^alpha$ to BC],
)

== Compatibility and typing

*Definition (compatibility between #llbca values):*\
$Gamma tack.r v ~ v' := exists tau thin tau', #jtobc($v$, $tau$) and #jtobc($v'$, $tau'$) and #jcompat($tau$, $tau'$)$.

*Definition ((sub-)typing of an #llbca value as a BC type):*\
$Gamma tack.r v <= tau := exists tau_v, #jtobc($v$, $tau_v$) and Gamma tack.r tau_v <= tau$.


== Subtyping

#todo[we need subtyping between #llbca values, so that we can introduce bottom]
#todo[we need a different bottom value that contains an #llbca value (not a BC type)]

== Compatibility (old)

#todo[Compatibility between value and type]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Compat-Refl],
      $$,
      $jcompat(v_"lit", tau_"lit")$,
    ) $,
    $ #nrule(
      name: [Compat-Tuple],
      $forall i. quad jcompat(v_i, v'_i)$,
      $jcompat((#ov($v$)), (#ov($v'$)))$,
    ) $,
    /*$ #nrule(
      name: [Compat-MutableBorrow],
      $jcompat(v_1, v'_1)$,
      $jcompat(#avmb($ell$, $alpha$, $tau_1$, $v_1$), #avmb($ell$, $beta$, $tau'_1$, $v'_1$))$,
    ) $,*/
    /*$ #nrule(
      name: [Compat-SharedBorrow],
      $jcompat(v_1, v'_1)$,
      $jcompat(#avsb($ell$, $alpha$, $tau_1$, $tau_2$), #avsb($ell$, $beta$, $tau'_1$, $tau'_2$))$,
    ) $,*/
    $ #nrule(
      name: [Compat-Box],
      $jcompat(v, v')$,
      $jcompat(#avbox($v$), #avbox($v'$))$,
    ) $,
    $ #nrule(
      name: [Compat-MutableLoan],
      $jcompat(v, tau)$,
      $jcompat(#avml($ell$, $alpha$, $tau$), v)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedLoan],
      $jcompat(v, v')$,
      $jcompat(#avsl($ell$, $alpha$, $v$, $tau$), v')$,
    ) $,
    $ #nrule(
      name: [Compat-Bot],
      $jcompat(v, v')$,
      $jcompat(#avbot($tau$), v')$,
    ) $,
    $ #nrule(
      name: [Compat-Cons],
      $forall i. quad jcompat(v_i, v'_i)$,
      $jcompat(#avcons($#ov($v$)$), #avcons($#ov($v'$)$))$,
    ) $,
  ),
  caption: [Compatibility between $"LLBC"^alpha$ values and BC types],
)

== Subtyping (old)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Compat-Refl],
      $$,
      $jcompat(v, v)$,
    ) $,
    $ #nrule(
      name: [Compat-Symm],
      $jcompat(v', v)$,
      $jcompat(v, v')$,
    ) $,
    $ #nrule(
      name: [Compat-Tuple],
      $forall i. quad jcompat(v_i, v'_i)$,
      $jcompat((#ov($v$)), (#ov($v'$)))$,
    ) $,
    /*$ #nrule(
      name: [Compat-MutableBorrow],
      $jcompat(v_1, v'_1)$,
      $jcompat(#avmb($ell$, $alpha$, $tau_1$, $v_1$), #avmb($ell$, $beta$, $tau'_1$, $v'_1$))$,
    ) $,
    $ #nrule(
      name: [Compat-SharedBorrow],
      $jcompat(v_1, v'_1)$,
      $jcompat(#avsb($ell$, $alpha$, $tau_1$, $tau_2$), #avsb($ell$, $beta$, $tau'_1$, $tau'_2$))$,
    ) $,*/
    $ #nrule(
      name: [Compat-Box],
      $jcompat(v, v')$,
      $jcompat(#avbox($v$), #avbox($v'$))$,
    ) $,
    $ #nrule(
      name: [Compat-MutableLoan],
      $jcompat(v, tau)$,
      $jcompat(#avml($ell$, $alpha$, $tau$), v)$,
    ) $,
    $ #nrule(
      name: [Compat-SharedLoan],
      $jcompat(v, v')$,
      $jcompat(#avsl($ell$, $alpha$, $v$, $tau$), v')$,
    ) $,
    $ #nrule(
      name: [Compat-Bot],
      $jcompat(v, v')$,
      $jcompat(#avbot($tau$), v')$,
    ) $,
    $ #nrule(
      name: [Compat-Cons],
      $forall i. quad jcompat(v_i, v'_i)$,
      $jcompat(#avcons($#ov($v$)$), #avcons($#ov($v'$)$))$,
    ) $,
  ),
  caption: [$"LLBC"^alpha$ value compatibility rules],
)

#remark[Rule Compat-MutableBorrow and Compat-SharedBorrow only constrain the promised type. This is on purpose.]

#todo[Subtype of loans: problem with comparison type/value.
Should we only do comparison: value <= type?
]

Subtyping is between an #llbca value and a BC type, e.g.: $Gamma tack.r v <= tau$.

#todo[Update Subtype-ReservedBorrow-Bot. Also Subtype-Adt (probably need to say `forall j, v_j.toAbstract == tau_j`)]
#todo[Could we define subtyping through the `toAbstract` function? `Gamma |- v <= tau <-> Gamma |- v.toAbstract <= tau`]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
     $ #nrule(
      name: [Subtype-Lit],
      $v_"lit" : tau_"lit" text("literal value")$,
      $Gamma tack.r v <= tau$,
    ) $,
    [],
    /*$ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha >= beta quad Gamma tack.r tau_p >= tau'_p quad Gamma tack.r v_c <= tau_c$,
      $Gamma tack.r #avmb($ell$, $alpha$, $tau_p$, $v_c$) <= #tmutb($beta$, $tau'_p$, $tau_c$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha >= beta quad Gamma tack.r tau_p >= tau'_p quad Gamma tack.r tau_c <= tau'_c$,
      $Gamma tack.r #avsb($ell$, $alpha$, $tau_p$, $tau_c$) <= #tshrbOld($beta$, $tau'_p$, $tau'_c$)$,
    ) $,*/
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha <= beta quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #avml($ell$, $alpha$, $tau$) <= #tmutl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha <= beta quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #avsl($ell$, $alpha$, $v$, $tau$) <= #tshrl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $Gamma tack.r v <= tau$,
      $Gamma tack.r #avbox($v$) <= #avbox($tau$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $forall i. quad Gamma tack.r v_i <= tau_i$,
      $Gamma tack.r (#ov($v_i$)) <= (#ov($tau_i$))$,
    ) $,
    $ #nrule(
      name: [Subtype-Literal-Bot],
      $jcompat(v_"lit", tau_b)$,
      $Gamma tack.r v_"lit" <= #avbot($tau_#kw("b")$)$,
    ) $,
    /*$ #nrule(
      name: [Subtype-MutableBorrow-Bot],
      $jcompat(#avmb($ell$, $alpha$, $tau_p$, $v_c$), tau_#kw("b")) quad (Gamma without {alpha}) union {#ldead($alpha$)} tack.r v_c <= tau_p$,
      $Gamma tack.r #avmb($ell$, $alpha$, $tau_p$, $v_c$) <= #avbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Bot],
      $jcompat(#avsb($ell$, $alpha$, $tau_p$, $tau_c$), tau_#kw("b")) quad (Gamma without {alpha}) union {#ldead($alpha$)} tack.r tau_c <= tau_p$,
      $Gamma tack.r #avsb($ell$, $alpha$, $tau_p$, $tau_c$) <= #avbot($tau_#kw("b")$)$,
    ) $,*/
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha$) quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #avml($ell$, $alpha$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha$) quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #avsl($ell$, $alpha$, $v$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      $Gamma tack.r v <= tau$,
      $Gamma tack.r v <= #tmutl($alpha$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $Gamma tack.r v <= tau$,
      $Gamma tack.r v <= #tshrl($alpha$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Subtype-ReservedBorrow-Bot],
      $$,
      $Gamma tack.r #avrb($ell$) <= #avbot($tau$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r v_j equiv v_j'$,
      $Gamma tack.r #avcons($#ov($v$)$) <= #avcons($#ov($v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Cons],
      $forall i. quad Gamma tack.r v_i <= v_i'$,
      $Gamma tack.r #avcons($#ov($v$)$) <= #avcons($#ov($v'$)$)$,
    ) $,
  ),
  caption: [$"LLBC"^alpha$ subtyping rules],
)

== Typing
#todo[value has type]