#import "../helpers.typ": *

= LLBC

LLBC talks about values, not types.

// TODO: introduce auxiliary definitions for ML, MB, RB, SL, SB.
// They will be different from the BC ones of course.
*Values:*
$
  v ::=& &"               "& "values" \
    & #kw("true") | #kw("false") | #kw("0u32") | #kw("1u32") | ... && "literal values" \
    & x, y, ... && "symbolic values" \
    & (#ov($v$)) && "tuple" \
    & #kw("ML") ell && "mutable loan" \
    & #kw("MB") ell thin v && "mutable borrow" \
    & #kw("RB") ell && "reserved borrow" \
    & #kw("SL") ell thin v && "shared loan" \
    & #kw("SB") ell && "shared borrow" \
    & #kw("Box") v && "box" \
    & #kw("Cons") (#ov($v$)) && "constructor" \
    & bot && "bottom" \
$

where $ell$ is a unique loan identifier.

== Access (read/write)

Similarly to BC, an access is controlled by a capability $k in {#kmut, #kimmut}$.
The rules operate on _values_. Note that mutable loans (`ML ℓ`) cannot be projected into.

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
      $#jaccessty($(#kw("Box") v)$, $* :: P$, $k$, $v'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Deref-MutableBorrow],
      $#jaccessty($v$, $P$, $k$, $v'$, $Pi$)$,
      $#jaccessty($(#kw("MB") ell thin v)$, $* :: P$, $k$, $v'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Deref-SharedBorrow],
      $#jaccessty($v$, $P$, $#kimmut$, $v'$, $Pi$)$,
      $#jaccessty($(#kw("SB") ell thin v)$, $* :: P$, $#kimmut$, $v'$, $* :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-SharedLoan],
      $P != #pempty quad #jaccessty($v$, $P$, $#kimmut$, $v'$, $Pi$)$,
      $#jaccessty($(#kw("SL") ell thin v)$, $P$, $#kimmut$, $v'$, $#ploan :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Field-Tuple],
      $#jaccessty($v_i$, $P$, $k$, $v'$, $Pi$)$,
      $#jaccessty($(#ov($v$))$, $.i :: P$, $k$, $v'$, $.i :: Pi$)$,
    ) $,
    $ #nrule(
      name: [AccessProj-Field-Cons],
      $#jaccessty($v_f$, $P$, $k$, $v'$, $Pi$)$,
      $#jaccessty($(#kw("Cons") (#ov($v$)))$, $.f :: P$, $k$, $v'$, $.f :: Pi$)$,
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
      $#jreadty($(#kw("Box") v)$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#kw("MB") ell thin v)$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedBorrow],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#kw("SB") ell thin v)$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#kw("SL") ell thin v)$, $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $#jreadty($v_i$, $Pi$, $v'$)$,
      $#jreadty($(#ov($v$))$, $.i :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldCons],
      $#jreadty($v_f$, $Pi$, $v'$)$,
      $#jreadty($(#kw("Cons") (#ov($v$)))$, $.f :: Pi$, $v'$)$,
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
      $#jwritety($(#kw("Box") v)$, $* :: Pi$, $v_n$, $#kw("Box") v'$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#kw("MB") ell thin v)$, $* :: Pi$, $v_n$, $#kw("MB") ell thin v'$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedBorrow],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#kw("SB") ell thin v)$, $* :: Pi$, $v_n$, $#kw("SB") ell thin v'$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#kw("SL") ell thin v)$, $#ploan :: Pi$, $v_n$, $#kw("SL") ell thin v'$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldTuple],
      $#jwritety($v_i$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#ov($v$))$, $.i :: Pi$, $v_n$, $(v_0, ..., v', ..., v_m)$)$,
    ) $,
    $ #nrule(
      name: [Write-FieldCons],
      $#jwritety($v_f$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#kw("Cons") (#ov($v$)))$, $.f :: Pi$, $v_n$, $#kw("Cons") (v_0, ..., v', ..., v_m)$)$,
    ) $,
  ),
  caption: [LLBC write rules],
)