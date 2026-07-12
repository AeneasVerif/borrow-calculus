#import "../helpers.typ": *

= LLBC^α

$"LLBC"^alpha$ is LLBC with type annotations. The types $tau$ referred to below are BC types.

#let vml(l, a, t) = $#kw("ML") #l thin #a thin #t$
#let vmb(l, a, tp, vc) = $#kw("MB") #l thin #a thin (#tp | #vc)$
#let vrl(l, v) = $#kw("RL") #l thin #v$
#let vrb(l) = $#kw("RB") #l$
#let vsl(l, a, v, t) = $#kw("SL") #l thin #a thin #v thin #t$
#let vsb(l, a, tp, tc) = $#kw("SB") #l thin #a thin (#tp | #tc)$
#let vbox(v) = $#kw("Box") #v$
#let vcons(v) = $#kw("Cons") (#v)$
#let vbot(t) = $bot(#t)$

*Values:*
$
  v ::=& &"               "& "values" \
    & #kw("true") | #kw("false") | #kw("0u32") | #kw("1u32") | ... && "literal values" \
    & x, y, ... && "symbolic values" \
    & (#ov($v$)) && "tuple" \
    & #vml($ell$, $alpha$, $tau$) && "mutable loan" \
    & #vmb($ell$, $alpha$, $tau_"promise"$, $v_"cur"$) && "mutable borrow" \
    & #vsl($ell$, $alpha$, $v$, $tau$) && "shared loan" \
    & #vsb($ell$, $alpha$, $tau_"promise"$, $tau_"cur"$) && "shared borrow" \
    & #vrl($ell$, $v$) && "reserved loan" \
    & #vrb($ell$) && "reserved borrow" \
    & #vbox($v$) && "box" \
    & #vcons($#ov($v$)$) && "constructor" \
    & #vbot($tau$) && "bottom" \
$

where $ell$ is a unique loan identifier and $alpha$ is a lifetime.

#let vcur(l) = $#box[#raw("cur")$(#l)$]$
#let vty(v) = $#box[#raw("type_of")$(#v)$]$
#let strip_shared_loans_v(v) = $#box[#raw("strip_shared_loans")$(#v)$]$
#let vboolneg(v) = $#box[#raw("bool_neg")$(#v)$]$
#let vu32add(v1, v2) = $#box[#raw("u32_add")$(#v1, #v2)$]$

== Access (read/write)

Similarly to BC, an access is controlled by a capability $k in {#kmut, #kimmut}$.
The rules operate on _values_ rather than types. Note that mutable loans (`ML ℓ α τ`) contain only a type annotation (not a value): they cannot be projected into.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Access-Base],
      $Omega[x] = v quad #jaccessty($v$, $P$, $k$, $v'$, $Pi$)$,
      $#jaccess($Omega$, $(x, P)$, $k$, $v'$, $(x, Pi)$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Base],
      $$,
      $#jaccessty($v$, $#pempty$, $k$, $v$, $#pempty$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Deref-Box],
      $#jaccessty($v$, $P$, $k$, $v'$, $Pi$)$,
      $#jaccessty($#vbox($v$)$, $* :: P$, $k$, $v'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Deref-MutableBorrow],
      $#jaccessty($v_"cur"$, $P$, $k$, $v'$, $Pi$)$,
      $#jaccessty($#vmb($ell$, $alpha$, $tau_"promise"$, $v_"cur"$)$, $* :: P$, $k$, $v'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Deref-SharedBorrow],
      $#jaccessty($v_"cur"$, $P$, $#kimmut$, $v'$, $Pi$)$,
      $#jaccessty($#vsb($ell$, $alpha$, $v_"promise"$, $v_"cur"$)$, $* :: P$, $#kimmut$, $v'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-SharedLoan],
      $P != #pempty quad #jaccessty($v$, $P$, $#kimmut$, $v'$, $Pi$)$,
      $#jaccessty($#vsl($ell$, $alpha$, $v$, $tau$)$, $P$, $#kimmut$, $v'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Field-Tuple],
      $#jaccessty($v_i$, $P$, $k$, $v'$, $Pi$)$,
      $#jaccessty($(#ov($v$))$, $.i :: P$, $k$, $v'$, $.i :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Field-Cons],
      $#jaccessty($v_f$, $P$, $k$, $v'$, $Pi$)$,
      $#jaccessty($#vcons(ov($v$))$, $.f :: P$, $k$, $v'$, $.f :: Pi$)$,
    ) $,
  ),
  caption: [$"LLBC"^alpha$ access rules],
)

#v(1em)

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
      $#jreadty($#vbox($v$)$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($v_"cur"$, $Pi$, $v'$)$,
      $#jreadty($#vmb($ell$, $alpha$, $tau_"promise"$, $v_"cur"$)$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedBorrow],
      $#jreadty($v_"cur"$, $Pi$, $v'$)$,
      $#jreadty($#vsb($ell$, $alpha$, $v_"promise"$, $v_"cur"$)$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($#vsl($ell$, $alpha$, $v$, $tau$)$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $#jreadty($v_i$, $Pi$, $v'$)$,
      $#jreadty($(#ov($v$))$, $.i :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldCons],
      $#jreadty($v_f$, $Pi$, $v'$)$,
      $#jreadty($#vcons(ov($v$))$, $.f :: Pi$, $v'$)$,
    ) $,
  ),
  caption: [$"LLBC"^alpha$ read rules],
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
      $#jwritety($#vbox($v$)$, $* :: Pi$, $v_n$, $#vbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_n$, $v'_"cur"$)$,
      $#jwritety($#vmb($ell$, $alpha$, $tau_p$, $v_"cur"$)$, $* :: Pi$, $v_n$, $#vmb($ell$, $alpha$, $tau_p$, $v'_"cur"$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_n$, $v'_"cur"$)$,
      $#jwritety($#vsb($ell$, $alpha$, $v_p$, $v_"cur"$)$, $* :: Pi$, $v_n$, $#vsb($ell$, $alpha$, $v_p$, $v'_"cur"$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($#vsl($ell$, $alpha$, $v$, $tau$)$, $#ploan :: Pi$, $v_n$, $#vsl($ell$, $alpha$, $v'$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldTuple],
      $#jwritety($v_i$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#ov($v$))$, $.i :: Pi$, $v_n$, $(v_0, ..., v', ..., v_m)$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldCons],
      $#jwritety($v_f$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($#vcons(ov($v$))$, $.f :: Pi$, $v_n$, $#vcons($v_0, ..., v', ..., v_m$)$)$,
    ) $,
  ),
  caption: [$"LLBC"^alpha$ write rules],
)