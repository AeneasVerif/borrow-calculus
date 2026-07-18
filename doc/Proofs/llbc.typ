#import "../helpers.typ": *

= LLBC

LLBC talks about values, not types.

#let vml(l) = $#kw("ML") #l$
#let vmb(l, v) = $#kw("MB") #l thin #v$
#let vrl(l, v) = $#kw("RL") #l thin #v$
#let vrb(l) = $#kw("RB") #l$
#let vsl(l, v) = $#kw("SL") #l thin #v$
#let vsb(l) = $#kw("SB") #l$
#let vbox(v) = $#kw("Box") #v$
#let vcons(v) = $#kw("Cons") (#v)$
#let vbot = $bot$

*Values:*
$
  v ::=& &"               "& "values" \
    & #kw("true") | #kw("false") | #kw("0u32") | #kw("1u32") | ... && "literal values" \
    & x, y, ... && "symbolic values" \
    & (#ov($v$)) && "tuple" \
    & #vml($ell$) && "mutable loan" \
    & #vmb($ell$, $v$) && "mutable borrow" \
    & #vsl($ell$, $v$) && "shared loan" \
    & #vsb($ell$) && "shared borrow" \
    & #vrl($ell$, $v$) && "reserved loan" \
    & #vrb($ell$) && "reserved borrow" \
    & #vbox($v$) && "box" \
    & #vcons($#ov($v$)$) && "constructor" \
    & #vbot && "bottom" \
$

where $ell$ is a unique loan identifier.

== Access (read/write)

Similarly to BC, an access is controlled by a capability $k in {#kmut, #kread, #kshared($ell^?$)}$.
The rules operate on _values_. Note that mutable loans (`ML ℓ`) cannot be projected into.

#todo[shared borrows/loans]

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
      $#jaccessty($v$, $P$, $k$, $v'$, $Pi$)$,
      $#jaccessty($#vmb($ell$, $v$)$, $* :: P$, $k$, $v'$, $* :: Pi$)$,
    ) $,
    /*$ #nrule(
      name: [AccessProj-Deref-SharedBorrow],
      $#jaccessty($v$, $P$, $#kimmut$, $v'$, $Pi$)$,
      $#jaccessty($(#kw("SB") ell thin v)$, $* :: P$, $#kimmut$, $v'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-SharedLoan],
      $P != #pempty quad #jaccessty($v$, $P$, $#kimmut$, $v'$, $Pi$)$,
      $#jaccessty($#vsl($ell$, $v$)$, $P$, $#kimmut$, $v'$, $#ploan :: Pi$)$,
    ) $,*/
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
  caption: [LLBC access rules],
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
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($#vmb($ell$, $v$)$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedBorrow],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#kw("SB") ell thin v)$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($#vsl($ell$, $v$)$, $#ploan :: Pi$, $v'$)$,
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
  caption: [LLBC read rules],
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
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($#vmb($ell$, $v$)$, $* :: Pi$, $v_n$, $#vmb($ell$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedBorrow],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#kw("SB") ell thin v)$, $* :: Pi$, $v_n$, $#vsb($ell$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($#vsl($ell$, $v$)$, $#ploan :: Pi$, $v_n$, $#vsl($ell$, $v'$)$)$,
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
  caption: [LLBC write rules],
)