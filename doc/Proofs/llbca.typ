#import "../helpers.typ": *

= LLBC^α

#let llbca = $"LLBC"^alpha$

$"LLBC"^alpha$ is LLBC with type annotations. The types $tau$ referred to below are BC types.
Note that we make all typing explicit. For instance, the $bot$ value contains a type _and_ an optional value (e.g., $#avbot($v^?$, $tau$)$): if it contains no value, then it is a "real" bottom (that is, an uninitialized value, a moved value, or a borrow that ended), while if it contains a value then it means it is a value that we type as a bottom. We also introduce "virtual" mutable loans (e.g., $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$)$) for the same reason (we sometimes want to type a value as a mutable loan).
Fake mutable loans $#avfml($alpha^?$, $v$)$ represent the simpler
`Subtype-MutableLoan-Same` case: they store only the target lifetime and the
wrapped value.

*Values:*
$
  v ::=& &"               "& "values" \
    & #kw("true") | #kw("false") | #kw("0u32") | #kw("1u32") | ... && "literal values" \
    & x, y, ... && "symbolic values" \
    & #avvar($a$, $v$) && "opaque type variable" \
    & (#ov($v$)) && "tuple" \
    & #avml($ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$) && "mutable loan" \
    & #avmb($ell$, $alpha_0$, $alpha^?$, $tau_"promise"$, $v_"cur"$) && "mutable borrow" \
    & #avdmb($alpha^?$, $tau_"promise"$, $tau_"cur"$, $v^?$) && "dead mutable borrow" \
    & #avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$) && "\"virtual\" mutable loan" \
    & #avfml($alpha^?$, $v$) && "fake mutable loan" \
    & #avsl($ell$, $alpha^?$, $v$) && "shared loan" \
    & #avsb($ell$, $p$, $alpha_0$, $tau_0$, $alpha^?$, $tau$) && "shared borrow (p is a list of projection elements)" \
    & #avdsb($alpha^?$, $tau$, $v^?$) && "dead shared borrow" \
    & #avrl($ell$, $v$) && "reserved loan" \
    & #avrb($ell$) && "reserved borrow" \
    & #avbox($v$) && "box" \
    & #avcons($#ov($v$)$) && "constructor" \
    & #avbot($v^?$, $tau$) && "bottom (with an optional value)" \
$

where $ell$ is a unique loan identifier, $alpha_0, alpha$ are lifetimes, and
$alpha^? ::= alpha | emptyset$ is an optional lifetime. Both VML lifetime
fields are concrete lifetimes.

Mutable and virtual mutable loans store a base future type followed by the
successive future-type snapshots produced by subtyping. The snapshots form a
subtype sequence:
$
  #psubtype_sequence($Delta$, $Gamma$, $tau$, $[]$) &::= top \
  #psubtype_sequence($Delta$, $Gamma$, $tau$, $tau' :: tau_s$)
    &::= (Delta_"BC", Gamma tack.r tau subtype tau')
      and #psubtype_sequence($Delta$, $Gamma$, $tau'$, $tau_s$).
$
The most up-to-date future view is
$#platest($tau_f$, $tau_s$)$. Since $tau_f :: tau_s$ is nonempty, this operation
is total. Sequence extension uses prefix inclusion, written
$#pprefix($tau_s$, $tau'_s$)$.
Note that shared borrows point to a shared loan (uniquely identified by $ell$), and inside this shared loan a sub-value identified by the list of projections $p$.
In a mutable loan, $alpha_0$ is the immutable initial lifetime agreed with
the matching mutable borrow, while $alpha$ is the current loan lifetime.
The type $tau_f$ is the base future type and $tau_s$ records every subsequent
future-type view. A mutable borrow stores the same $alpha_0$ and an optional
current observer lifetime $alpha^?$.

An ended mutable loan is represented by $#avfml($emptyset$, $v$)$. A dead
mutable borrow $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$ retains its
optional lifetime and exact BC promise/current types. It may additionally
hide a forgettable #llbca value. A dead shared borrow
$#avdsb($alpha^?$, $tau$, $v^?$)$ similarly retains its optional lifetime and
exact BC type, with an optional hidden forgettable value. A retained nonempty
lifetime is temporary during lifetime-ending reorganization and is replaced
by $emptyset$ before that phase completes.

== Type-variable context

An #llbca type-variable context $Delta$ contains a partial map from
type-variable names to concrete BC types and a set of the same
$#kw("Copy")$, $#kw("Move")$, and $#kw("Forget")$ constraints used by BC:
$
  Delta.#kw("types") : #kw("String") arrow #kw("Option") thin tau
$
We write $Delta[a] = tau$ when the map contains $a arrow.r tau$, and
$a in Delta$ when such a $tau$ exists. The BC context $Delta_"BC"$ has the
domain of this map as its declared-name set and preserves the constraint set.
The empty type-variable context $emptyset$ has an empty map and no constraints.


== Path Access

Similarly to BC, an access is controlled by a capability
$k in {#kmut, #kimmut, #knoshrderef, #kderef($alpha$)}$.
The rules operate on _values_ rather than types. Note that mutable loans
(`ML ℓ α₀ α τ_f τ_s`) contain only lifetime and type annotations (not a
value): they cannot be projected into. Values retained by fake and virtual
mutable loans can be reached through loan traversal.
Path elements distinguish loan traversal $arrow.b$, virtual-bottom traversal
$arrow.b_(bot)$, and type-variable traversal $#pvar$.

Only a dead borrow containing `some(v)` has a traversable hidden child. A
payload-free DMB/DSB has no value-level child and cannot be entered; such
wrappers represent operationally ended borrows.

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
      name: [Read-Var],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($#avvar($a$, $v$)$, $#pvar :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-DerefBox],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avbox($v$))$, $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-MutableBorrow],
      $#jreadty($v_c$, $Pi$, $v'$)$,
      $#jreadty(
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$))$,
        $* :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-DeadMutableBorrow],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty(
        $(#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$))$,
        $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-DeadSharedBorrow],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty(
        $(#avdsb($alpha^?$, $tau$, $(#psome($v$))$))$,
        $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-VirtualMutableLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty(
        $(#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$))$,
        $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FakeMutableLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avfml($alpha^?$, $v$))$,
        $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-VirtualBottom],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avbot($v$, $tau$))$, $#pbot :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-SharedLoan],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($(#avsl($ell$, $alpha^?$, $v$))$,
        $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $#jreadty($v_i$, $Pi$, $v'$)$,
      $#jreadty($(#ov($v$))$, $.i :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldCons],
      $#jreadty($v_f$, $Pi$, $v'$)$,
      $#jreadty($(#avcons(ov($v$)))$, $.f :: Pi$, $v'$)$,
    ) $,
  ),
  caption: [#llbca path read rules],
)

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1em,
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
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-Var],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($#avvar($a$, $v$)$, $#pvar :: Pi$, $v_n$,
        $#avvar($a$, $v'$)$)$,
    ) $),
    $ #nrule(
      name: [Write-DerefBox],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avbox($v$))$, $* :: Pi$, $v_n$, $#avbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-MutableBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_n$, $v'_"cur"$)$,
      $#jwritety(
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_"cur"$))$,
        $* :: Pi$, $v_n$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v'_"cur"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-DeadMutableBorrow],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety(
        $(#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$))$,
        $#pbot :: Pi$, $v_n$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v'$))$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-DeadSharedBorrow],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety(
        $(#avdsb($alpha^?$, $tau$, $(#psome($v$))$))$,
        $#pbot :: Pi$, $v_n$,
        $#avdsb($alpha^?$, $tau$, $(#psome($v'$))$)$)$,
    ) $),
    $ #nrule(
      name: [Write-VirtualMutableLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety(
        $(#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$))$,
        $#ploan :: Pi$, $v_n$,
        $#avvml($alpha_0$, $alpha$, $v'$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Write-FakeMutableLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avfml($alpha^?$, $v$))$,
        $#ploan :: Pi$, $v_n$, $#avfml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Write-VirtualBottom],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avbot($v$, $tau$))$, $#pbot :: Pi$, $v_n$, $#avbot($v'$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Write-SharedLoan],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#avsl($ell$, $alpha^?$, $v$))$,
        $#ploan :: Pi$, $v_n$, $#avsl($ell$, $alpha^?$, $v'$)$)$,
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
  caption: [#llbca path write rules],
)

= Place Evaluation

In #llbca, similarly to LLBC, when dereferencing shared borrows we might have
to jump to a shared loan elsewhere in the environment. For this reason, the
judgement that evaluates projections over a value is additionally
parameterized by an environment and a path prefix:
$#jplaceval($Gamma$, $Omega$, $pi$, $v$, $P$, $k$, $w$, $pi'$)$. Place
evaluation through values remains value-valued: it never produces a
read-only BC-type view. The top-level `Place-Base` rule reads the starting
variable from $Omega$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      $Omega[x] = v
        quad #jplaceval($Gamma$, $Omega$, $(x, [])$, $v$, $P$, $k$, $w$, $pi$)$,
      $#jplaceg($Gamma$, $Omega$, $(x, P)$, $k$, $w$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Base],
      $$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $v$, $#pempty$, $k$, $v$, $pi$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avbox($v$))$,
        $* :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$,
        $v_c$, $P$, $k$, $v'$, $pi'$)$,
      $k in {#kmut, #kimmut, #knoshrderef}$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$))$,
        $* :: P$, $k$, $v'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow-DerefCapa],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v_c$, $P$,
        $#kderef($gamma$)$, $v'$, $pi'$)$,
      $Gamma tack.r gamma <= alpha_0$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$))$,
        $* :: P$, $#kderef($gamma$)$, $v'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-SharedBorrow],
      $k = #kimmut
        quad or (exists gamma, k = #kderef($gamma$)
          and Gamma tack.r gamma <= alpha_0)$,
      $#jread($Omega$, $pi_l$, $#avsl($ell$, $beta^?$, $v_l$)$)$,
      $#jplaceval($Gamma$, $Omega$, $pi_l pconcat [ploan]$,
        $v_l$, $P_b pconcat P'$, $k$, $v'$, $pi''$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau$))$,
        $* :: P'$, $k$, $v'$, $pi''$)$,
    ) $),
    $ #nrule(
      name: [PlaceProj-Enter-DeadMutableBorrow],
      $k = #kimmut or (exists beta, k = #kderef($beta$))$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [pbot]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-DeadSharedBorrow],
      $k = #kimmut or (exists beta, k = #kderef($beta$))$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [pbot]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avdsb($alpha^?$, $tau$, $(#psome($v$))$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-SharedLoan],
      $k != kmut
        quad #jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$,
          $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avsl($ell$, $alpha^?$, $v$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualMutableLoan],
      $k = #kimmut or (exists beta, k = #kderef($beta$))$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-FakeMutableLoan],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avfml($alpha^?$, $v$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualBottom],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [pbot]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avbot($v$, $tau$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Tuple],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [.i]$,
        $v_i$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#ov($v_i$))$,
        $.i :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Field-Cons],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [.f]$,
        $v_f$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avcons($#ov($v_f$)$))$,
        $.f :: P$, $k$, $v'$, $pi'$)$,
    ) $,
  ),
  caption: [#llbca place evaluation rules],
)

== Conversion from #llbca to BC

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
      name: [ToBc-Var],
      $$,
      $#jtobc($#avvar($a$, $v$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Tuple],
      $forall i. quad #jtobc($v_i$, $tau_i$)$,
      $#jtobc($(#ov($v_i$))$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutLoan],
      $$,
      $#jtobc(
        $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $#tmutl($alpha$, $#platest($tau_f$, $tau_s$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutBorrow],
      $#jtobc($v_c$, $tau_c$)$,
      $#jtobc(
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-DeadMutBorrow],
      $$,
      $#jtobc(
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-VirtualMutLoan],
      $#jtobc(
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $#tmutl($alpha$, $#platest($tau_f$, $tau_s$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-FakeMutableLoan],
      $#jtobc($v$, $tau$)$,
      $#jtobc(
        $#avfml($alpha^?$, $v$)$,
        $#tmutl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedLoan],
      $#jtobc($v$, $tau$)$,
      $#jtobc($#avsl($ell$, $alpha^?$, $v$)$,
        $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedBorrow],
      $$,
      $#jtobc(
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-DeadSharedBorrow],
      $$,
      $#jtobc($#avdsb($alpha^?$, $tau$, $v^?$)$,
        $#tshrb($alpha^?$, $tau$)$)$,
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
      $#jtobc($#avbot($v^?$, $tau$)$, $#tbot($tau$)$)$,
    ) $,
  ),
  caption: [Conversion from $"LLBC"^alpha$ to BC],
)

The conversion of an environment is defined as the conversion of its values, ignoring the anonymous variables (that should always be subtype of $bot$).

== Compatibility and typing

=== Basic
*Definition (compatibility between #llbca values):*\
$Gamma tack.r v ~ v' := exists tau thin tau', #jtobc($v$, $tau$) and #jtobc($v'$, $tau'$) and #jcompat($tau$, $tau'$)$.

*Definition (compatibility between an #llbca value and a BC type):*\
$v ~ tau := exists tau', #jtobc($v$, $tau'$) and #jcompat($tau'$, $tau$)$.

*Definition ((sub-)typing of an #llbca value as a BC type):*\
The value is converted exactly, then its BC type may be widened:
$
  #jtypev($Delta$, $Gamma$, $v$, $tau$)
  &::= exists tau',
    #jtobc($v$, $tau'$)
    and Delta_"BC", Gamma tack.r tau' <= tau.
$

*Definition (forgettable #llbca value):*\
The structural judgement
$#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $v$)$ mirrors BC
forgettability. The optional lifetime is the most recent mutable-borrow
lifetime and `inside` records whether the current position is inside a mutable
borrow. It has no environment parameter and performs no loan lookup.

*Definition (shared subtyping of an #llbca value as a BC type):*\
The judgement $#jshared_type($Delta$, $Gamma$, $v$, $tau$)$ is defined directly.
Live mutable/shared borrows use their stored initial lifetime/type views.
Dead mutable/shared borrows use their retained lifetime and exact stored BC
types, while their optional hidden values provide additional skippable views;
no rule looks up a matching loan.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      column-gutter: 1.5em,
      row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Literal],
      $vty(v_"lit") = tau_"lit"$,
      $#jshared_type($Delta$, $Gamma$, $v_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Var],
      $a in Delta$,
      $#jshared_type($Delta$, $Gamma$, $#avvar($a$, $v$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $Gamma tack.r alpha_0 >= beta^?$,
      $#jcompat($tau_p$, $tau'_p$)
        quad #jshared_type($Delta$, $Gamma$, $v_c$, $tau'_c$)$,
      $#jshared_type($Delta$, $Gamma$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad #jcompat($tau_p$, $tau'_p$)
        quad Delta_"BC", Gamma tack.r tau_c ssubtype tau'_c$,
      $#jshared_type($Delta$, $Gamma$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow-Skip],
      $#jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $Gamma tack.r alpha_0 >= beta^?
        quad Delta_"BC", Gamma tack.r tau_0 ssubtype tau'$,
      $#jshared_type($Delta$, $Gamma$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad Delta_"BC", Gamma tack.r tau ssubtype tau'$,
      $#jshared_type($Delta$, $Gamma$,
        $#avdsb($alpha^?$, $tau$, $v^?$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow-Skip],
      $#jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$,
        $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $Gamma tack.r alpha_0 <= beta^?
        quad tau_"&" in tau_f :: tau_s
        quad Delta_"BC", Gamma tack.r #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type($Delta$, $Gamma$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      $Gamma tack.r alpha_0 <= beta^?
        quad tau_"&" in tau_f :: tau_s
        quad Delta_"BC", Gamma tack.r #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type($Delta$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$,
        $#avfml($alpha^?$, $v$)$,
        $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Skip],
      $#jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$,
        $#avfml($alpha^?$, $v$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $Gamma tack.r alpha^? >= beta^?
        quad #jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $#avsl($ell$, $alpha^?$, $v$)$,
        $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $#avbox($v$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $forall i. quad #jshared_type($Delta$, $Gamma$, $v_i$, $tau'_i$)$,
      $#jshared_type($Delta$, $Gamma$,
        $(#ov($v_i$))$, $(#ov($tau'_i$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($tau$, $tau_b$)$,
      $#jshared_type($Delta$, $Gamma$, $#avbot($v^?$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $#avbot($v$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $v ~ tau_b$,
      $#jshared_type($Delta$, $Gamma$, $v$, $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $#avsl($ell$, $alpha^?$, $v$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jshared_type($Delta$, $Gamma."kill"(alpha^?)$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jshared_type($Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($Delta$, $Gamma$, $v$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad v ~ #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
      $#jshared_type($Delta$, $Gamma$, $v$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad v ~ #tshrb($alpha^?$, $tau$)$,
      $#jshared_type($Delta$, $Gamma$, $v$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $forall i. quad #jshared_type($Delta$, $Gamma$, $v_i$, $tau'_i$)$,
      $#jshared_type($Delta$, $Gamma$,
        $#avcons($#ov($v_i$)$)$, $#tcons($#ov($tau'_i$)$)$)$,
    ) $,
    ),
    caption: figure.caption(
      position: top,
      [Shared subtyping from #llbca values to BC types],
    ),
  )
]

=== Subtyping of #llbca values

#todo["subtyping" is not the proper word]

The value relation is parameterized by a lifetime context and a set of loan
identifiers that we use to express the freshness of the loan identifiers we introduce.

The value relation and the auxiliary sequence relation are mutually
inductively defined. The sequence relation records subtyping steps whose
targets convert to the corresponding BC future views:
#block(width: 100%)[
  #set text(size: 8pt)
$
  #psubtyped_val_sequence($Delta$, $Gamma$, $Lambda$, $v$, $[]$, $v_f$)
    &::= v = v_f \
  #psubtyped_val_sequence($Delta$, 
    $Gamma$, $Lambda$, $v$, $tau :: tau_s$, $v_f$)
    &::= exists v',
      #jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v'$)
      and #jtobc($v'$, $tau$)
      and #psubtyped_val_sequence($Delta$, 
        $Gamma$, $Lambda union loansOf(v)$,
        $v'$, $tau_s$, $v_f$).
$
]

#[
  #show figure: set block(breakable: true)
  #figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Trans],
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v_0$, $v_1$)
        quad #jsubv($Delta$, $Gamma$, $Lambda union loansOf(v_0)$,
          $v_1$, $v_2$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v_0$, $v_2$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad Delta_"BC", Gamma tack.r tau_p >= tau'_p
        quad #jsubv($Delta$, $Gamma$, $Lambda union {ell}$,
          $v_c$, $v'_c$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$,
        $#avmb($ell$, $alpha_0$, $beta^?$, $tau'_p$, $v'_c$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-DeadMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad Delta_"BC", Gamma tack.r tau_p >= tau'_p
        quad Delta_"BC", Gamma tack.r tau_c <= tau'_c$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$,
        $#avdmb($beta^?$, $tau'_p$, $tau'_c$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad Delta_"BC", Gamma tack.r tau ssubtype tau'$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad Delta_"BC", Gamma tack.r tau ssubtype tau'$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avdsb($alpha^?$, $tau$, $v^?$)$,
        $#avdsb($beta^?$, $tau'$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha <= beta
        quad #pprefix($tau_s$, $tau'_s$)$,
      $#psubtype_sequence($Delta$, $Gamma$, $tau_f$, $tau'_s$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $#avml($ell$, $alpha_0$, $beta$, $tau_f$, $tau'_s$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      $Gamma tack.r alpha <= beta
        quad #pprefix($tau_s$, $tau'_s$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v'$)$,
      $#psubtype_sequence($Delta$, $Gamma$, $tau_f$, $tau'_s$)$,
      $#jtobc($v'$, $tau_v$)
        quad Delta_"BC", Gamma."kill"(alpha_0) tack.r tau_v <= tau_f
        quad #jforgetv($Delta$, $Gamma$, $alpha_0$, $#kw("true")$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $#avvml($alpha_0$, $beta$, $v'$, $tau_f$, $tau'_s$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avfml($alpha^?$, $v$)$,
        $#avfml($beta^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha$)
        quad #psubtyped_val_sequence($Delta$, 
          $Gamma$, $Lambda$, $v$, $tau_f :: tau_s$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avfml($alpha^?$, $v$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jsubv($Delta$, $Gamma$, $Lambda union {ell}$, $v$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avsl($ell$, $alpha^?$, $v$)$,
        $#avsl($ell$, $beta^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avbox($v$)$, $#avbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $forall i. quad #jsubv($Delta$, $Gamma$,
        $Lambda union loansOf({v_j | j != i})
          union loansOf({v'_j | j < i})$,
        $v_i$, $v'_i$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($Delta$, $Gamma$, $emptyset$, $#kw("false")$, $v'$)$,
      $v' ~ tau_b$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$,
        $#avbot($#psome($v'$)$, $tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Empty],
      $#jcompat($tau$, $tau_b$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avbot($#pnone$, $tau$)$,
        $#avbot($#pnone$, $tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Value],
      $#jcompat($tau$, $tau'$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$, $w$)$,
      $#jforgetv($Delta$, $Gamma$, $emptyset$, $#kw("false")$, $w$)$,
      $w ~ tau'$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avbot($#psome($v$)$, $tau$)$,
        $#avbot($#psome($w$)$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jcompat($tau_p$, $tau_c$)$,
      $#jforgetv($Delta$, $Gamma$, $emptyset$, $#kw("false")$, $v$)
        quad v ~ #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jforgetv($Delta$, $Gamma$, $emptyset$, $#kw("false")$, $v$)
        quad v ~ #tshrb($alpha^?$, $tau$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$,
        $#avdsb($alpha^?$, $tau$, $(#psome($v$))$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jsubv($Delta$, $Gamma$, $Lambda union {ell}$, $v$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avsl($ell$, $alpha^?$, $v$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Right],
      $Gamma tack.r alpha$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha$, $#kw("true")$, $v'$)$,
      $#jtobc($v'$, $tau_v$)
        quad Delta_"BC", Gamma."kill"(alpha) tack.r tau_v <= tau_f$,
      $#psubtype_sequence($Delta$, $Gamma$, $tau_f$, $tau_s$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$,
        $#avvml($alpha$, $alpha$, $v'$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Right],
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$,
        $#avfml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $ell in.not Lambda
        quad ell in.not loansOf(v)$,
      $#jsubv($Delta$, $Gamma$, $Lambda union {ell}$, $v$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$, $v$,
        $#avsl($ell$, $alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Cons],
      $forall i. quad #jsubv($Delta$, $Gamma$,
        $Lambda union loansOf({v_j | j != i})
          union loansOf({v'_j | j < i})$,
        $v_i$, $v'_i$)$,
      $#jsubv($Delta$, $Gamma$, $Lambda$,
        $#avcons($#ov($v_i$)$)$, $#avcons($#ov($v'_i$)$)$)$,
    ) $,
  ),
  caption: [#llbca subtyping rules],
  )
]

The initial fields $alpha_0$ (mutable loan/borrow/VML) and $tau_0$ (shared
borrow) are immutable under ordinary subtyping. Dead mutable and shared
borrows have no immutable initial lifetime, but retain an optional current
lifetime until the ending phase clears it. Current borrow lifetimes are
contravariant, current loan lifetimes are covariant, promise types are
contravariant, and future-view sequences grow by prefix extension. Ending a
lifetime is not encoded by ordinary subtyping; the dedicated ending phase
introduces dead values and clears retained dead-borrow lifetimes.
There is no ordinary subtyping rule for $#avvar($a$, $v$)$ beyond
reflexivity; in particular, ordinary subtyping cannot modify $v$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $a$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avvar($a$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i. quad #jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $v_i$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $(#ov($v_i$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Cons],
      $forall i. quad #jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $v_i$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avcons($#ov($v_i$)$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $#jtobc($v_c$, $tau_c$)
        quad Delta_"BC", Gamma."kill"(beta^?) tack.r tau_c <= tau_p
        quad #jforgetv($Delta$, $Gamma$, $beta^?$, $#kw("true")$, $v_c$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avmb($ell$, $beta_0$, $beta^?$, $tau_p$, $v_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow-Endable],
      $#jtobc($v_c$, $tau_c$)
        quad Delta_"BC", Gamma tack.r tau_c <= tau_p$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avmb($ell$, $beta_0$, $beta^?$, $tau_p$, $v_c$)$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $#jforgetbc($Delta_"BC"$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avdmb($beta^?$, $tau_p$, $tau_c$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($Delta_"BC"$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avml($ell$, $beta_0$, $beta$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      $#jforgetbc($Delta_"BC"$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$)
        quad #jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $v$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avvml($beta_0$, $beta$, $v$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FakeMutableLoan],
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $v$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avfml($beta^?$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $v$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avsl($ell$, $beta^?$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avsb($ell$, $P$, $beta_0$, $tau_0$, $beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avdsb($beta^?$, $tau$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $v$)$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $#avbox($v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforgetv($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#avbot($v^?$, $tau$)$)$,
    ) $,
  ),
  caption: [#llbca forgettability rules],
)

`Forgettable-MutableBorrow` and `Forgettable-MutableBorrow-Endable` are the
structural counterparts of the canonical BC rules.

#info[
The relation satisfies the following generalized transitivity property:
$
  #jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v'$)
  and #jsubv($Delta$, $Gamma$, $Lambda'$, $v'$, $v''$)
  and #loansOf($v$) subset.eq Lambda
  and Lambda subset.eq Lambda'
  and #loansOf($v'$) subset.eq Lambda'
  ==> #jsubv($Delta$, $Gamma$, $Lambda$, $v$, $v''$).
$
]

== Copy

There is no separate #llbca `Copyable` predicate. It was redundant and mixed
BC types with #llbca values. A value is copyable exactly when the `Copy`
judgement below has a result. In particular, `Copy-SharedBorrow` requires a
shared borrow with any optional current lifetime. A DSB with a hidden value
may instead be skipped when that hidden value is copyable.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Var],
      $#jtycopy($Delta$, $a$)
        quad #jacopy($Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($Delta$, $Gamma$, $#avvar($a$, $v$)$,
        $#avvar($a$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#jacopy($Delta$, $Gamma$, $v_"lit"$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $Delta_"BC", Gamma tack.r tau_0 ssubtype tau'
        quad Gamma tack.r alpha_0 >= beta$,
      $#jacopy($Delta$, $Gamma$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $P$, $beta$, $tau'$, $beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #jacopy($Delta$, $Gamma$, $v_i$, $v'_i$)$,
      $#jacopy($Delta$, $Gamma$, $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jacopy($Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($Delta$, $Gamma$, $#avsl($ell$, $alpha^?$, $v$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-VirtualMutableLoan-Skip],
      $#jacopy($Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($Delta$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-FakeMutableLoan-Skip],
      $#jacopy($Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($Delta$, $Gamma$, $#avfml($alpha^?$, $v$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-DeadMutableBorrow-Skip],
      $#jacopy($Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($Delta$, $Gamma$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-DeadSharedBorrow-Skip],
      $#jacopy($Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($Delta$, $Gamma$,
        $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($Delta$, $Gamma$, $#avbot($v$, $tau$)$, $v'$)$,
    ) $,
  ),
  caption: [#llbca copy rules],
)

== Moveable

An #llbca value is *moveable* (i.e., we can evaluate $#move v$) if all
loans appear behind a pointer indirection (a borrow _or_ a box).

*Definition ($#box[#raw("is_loan")]$):*
$
&#pisloan($#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) = #kw("true") \
&#pisloan($#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$) = #kw("true") \
&#pisloan($#avfml($alpha^?$, $v$)$) = #kw("true") \
&#pisloan($#avsl($ell$, $alpha^?$, $v$)$) = #kw("true") \
&#pisloan($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_borrow")]$):*
$
&#pisborrow($#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$) = #kw("true") \
&#pisborrow($#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$) = #kw("true") \
&#pisborrow(
  $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) = #kw("true") \
&#pisborrow($#avdsb($alpha^?$, $tau$, $v^?$)$) = #kw("true") \
&#pisborrow($\_$) = #kw("false")
$

*Definition ($#box[#raw("is_box")]$):*
$
&#pisbox($#avbox($v$)$) = #kw("true") \
&#pisbox($\_$) = #kw("false")
$

*Definition (moveable):*
$
&#pmoveable($Delta$, $v_"lit"$) = #kw("true") \
&#pmoveable($Delta$, $#avvar($a$, $v$)$) =
  #jtymove($Delta$, $a$) \
&#pmoveable($Delta$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$) = #kw("true") \
&#pmoveable($Delta$, $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$) = #kw("true") \
&#pmoveable($Delta$, 
  $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) = #kw("true") \
&#pmoveable($Delta$, $#avdsb($alpha^?$, $tau$, $v^?$)$) = #kw("true") \
&#pmoveable($Delta$, $#avbox($v$)$) = #kw("true") \
&#pmoveable($Delta$, $#avbot($v^?$, $tau$)$) = #kw("true") \
&#pmoveable($Delta$, $(#ov($v_i$))$) = forall i. #pmoveable($Delta$, $v_i$) \
&#pmoveable($Delta$, $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) = #kw("false") \
&#pmoveable($Delta$, $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$) = #kw("false") \
&#pmoveable($Delta$, $#avfml($alpha^?$, $v$)$) = #kw("false") \
&#pmoveable($Delta$, $#avsl($ell$, $alpha^?$, $v$)$) = #kw("false")
$

== Operand evaluation rules

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Move],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v$, $pi$)
        quad #pmoveable($Delta$, $v$)$,
      $#jtobc($v$, $tau_v$) quad #jcompat($tau_v$, $tau_"bot"$)$,
      $#jwrite($Omega$, $pi$,
        $#avbot($#pnone$, $tau_"bot"$)$, $Omega'$)$,
      $#jeval($Delta$, $Gamma$, $Omega$, $#emove($p$)$, $v$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Copy],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $v$, $pi$)
        quad #jacopy($Delta$, $Gamma$, $v$, $v'$)$,
      $#jsubv($Delta$, $Gamma$, $#loansOf($Omega$)$, $v'$, $v_c$)$,
      $#jeval($Delta$, $Gamma$, $Omega$, $#ecopy($p$)$, $v_"c"$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jeval($Delta$, $Gamma$, $Omega$, $l i t$, $v_(l i t)$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $Omega = Omega_0$,
      $forall i. quad #jeval($Delta$, $Gamma$,
        $(\_ -> v_(i-1), ..., \_ -> v_1, Omega_(i-1))$,
        $o p_i$, $v_i$,
        $(\_ -> v_(i-1), ..., \_ -> v_1, Omega_i)$)$,
      $Omega_n = Omega'$,
      $#jeval($Delta$, $Gamma$, $Omega$, $C(o p_1, ..., o p_n)$,
        $#avcons($v_1, ..., v_n$)$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Tuple],
      $Omega = Omega_0$,
      $forall i. quad #jeval($Delta$, $Gamma$,
        $(\_ -> v_(i-1), ..., \_ -> v_1, Omega_(i-1))$,
        $o p_i$, $v_i$,
        $(\_ -> v_(i-1), ..., \_ -> v_1, Omega_i)$)$,
      $Omega_n = Omega'$,
      $#jeval($Delta$, $Gamma$, $Omega$, $(o p_1, ..., o p_n)$, $(v_1, ..., v_n)$, $Omega'$)$,
    ) $),
  ),
  caption: [#llbca operand evaluation rules],
) <fig-operand-eval>

#info[For the tuple and constructor evaluation, we need to temporarily push the intermediate values into anonymous variables as evaluating the operand afterwards may need to access some of their shared loans. Note however that this should leave the values unchanged: we forbid creating new loans through borrow indirections.]

== Rvalues

Below, by $ell$ fresh we mean that $ell$ does not occur in $Omega$. Borrow
creation always uses concrete, non-empty lifetimes; optional empty lifetimes
are introduced only by ending.

#figure(
  grid(
    columns: 2,
    column-gutter: 0em,
    row-gutter: 2em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_c$, $pi$)$,
      $#jtobc($v_c$, $tau_c$)
        quad #jcompat($tau_p$, $tau_c$)
        quad Gamma tack.r tau_p$,
      $Gamma tack.r beta
        quad Gamma tack.r alpha >= beta
        quad ell in.not Omega$,
      $#jwrite($Omega$, $pi$,
        $#avml($ell$, $alpha$, $alpha$, $tau_p$, $[]$)$, $Omega'$)$,
      $#jeval($Delta$, $Gamma$, $Omega$, $#embrw($p$)$,
        $#avmb($ell$, $alpha$, $beta$, $tau_p$, $v_c$)$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $v$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jsubv($Delta$, $Gamma$, $#loansOf($Omega$)$, $v$, $v_l$)
        quad #jshared_type($Delta$, $Gamma$, $v_l$, $tau_c$)$,
      $Gamma tack.r v_l quad Gamma tack.r tau_c$,
      $ell in.not Omega quad ell in.not v_l$,
      $#jwrite($Omega$, $pi$, $#avsl($ell$, $alpha$, $v_l$)$, $Omega'$)$,
      $#jeval($Delta$, $Gamma$, $Omega$, $#ebrw($p$)$,
        $#avsb($ell$, $#pempty$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $pi_b$)$,
      $#jplacetyg($Gamma$, $tau_0$, $P$, $#kderef($beta$)$, $tau_c$, $Pi$)$,
      $Gamma tack.r alpha_0 >= beta
        quad Delta_"BC", Gamma tack.r tau_c ssubtype tau'_c$,
      $#jeval($Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat (* :: P))$)$,
        $#avsb($ell$, $(P_b pconcat P)$,
          $beta$, $tau'_c$, $beta$, $tau'_c$)$,
        $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avsl($ell$, $alpha$, $v_l$)$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$, $v_l$, $P$,
        $#kderef($beta$)$, $v$, $pi'$)$,
      $#jshared_type($Delta$, $Gamma$, $v$, $tau_c$)
        quad Gamma tack.r tau_c$,
      $#jeval($Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$,
        $#avsb($ell$, $P$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Omega$)$,
    ) $),
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jeval($Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)
        quad #jtobc($v$, $sans("bool")$)$,
      $#jeval($Delta$, $Gamma$, $Omega$, $!o p$, $#vboolneg($v$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      $#jeval($Delta$, $Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #jtobc($v_1$, $sans("u32")$)$,
      $#jeval($Delta$, $Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #jtobc($v_2$, $sans("u32")$)$,
      $#jeval($Delta$, $Gamma$, $Omega$, $o p_1 + o p_2$,
        $#vu32add($v_1$, $v_2$)$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jeval($Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)$,
      $#jeval($Delta$, $Gamma$, $Omega$, $#enew($o p$)$,
        $#avbox($v$)$, $Omega'$)$,
    ) $,
    $... #text("(remaining unops, binops, etc.)")$
  ),
  caption: [#llbca rvalue evaluation rules],
)

== Assignment

At the difference of BC, we move the value that would be overwritten to an anonymous value. The
rvalue and destination values must be compatible.

#figure(
  $ #nrule(
    name: [Eval-Assign],
    $#jeval($Delta$, $Gamma$, $Omega$, $r v$, $v_"rv"$, $Omega_1$)
      quad #jplaceg($Gamma$, $Omega_1$, $p$, $#kmut$,
        $v_"dest"$, $pi_"dest"$)$,
    $#jforgetv($Delta$, $Gamma$, $emptyset$, $#kw("false")$, $v_"dest"$)
      quad #jtobc($v_"dest"$, $tau_"dest"$)
      quad #jforgetbc($Delta_"BC"$, 
        $Gamma$, $emptyset$, $#kw("false")$, $tau_"dest"$)
      quad Gamma tack.r v_"rv" ~ v_"dest"$,
    $#jwrite($Omega_1$, $pi_"dest"$, $v_"rv"$, $Omega_2$)$,
    $Omega' = \_ -> v_"dest", Omega_2$,
    $Delta, Gamma, Omega tack.r #eassign($p$, $r v$) arrow.b.double Omega'$,
  ) $,
  caption: [Assignment rule],
)

== Reorganizations

The predicate $#pnolft($Alpha$, $tau$)$ checks recursively that no BC loan or
borrow in $tau$ carries a lifetime from $Alpha$:

$
  #pnolft($Alpha$, $tau_"lit"$) &::= top \
  #pnolft($Alpha$, $a$) &::= top \
  #pnolft($Alpha$, $(#ov($tau_i$))$)
    &::= forall i. #pnolft($Alpha$, $tau_i$) \
  #pnolft($Alpha$, $#tbox($tau$)$) &::= #pnolft($Alpha$, $tau$) \
  #pnolft($Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
    &::= alpha^? in.not Alpha
      and #pnolft($Alpha$, $tau_p$) and #pnolft($Alpha$, $tau_c$) \
  #pnolft($Alpha$, $#tshrb($alpha^?$, $tau$)$)
    &::= alpha^? in.not Alpha and #pnolft($Alpha$, $tau$) \
  #pnolft($Alpha$, $#tresb_old($ell$, $tau$)$)
    &::= #pnolft($Alpha$, $tau$) \
  #pnolft($Alpha$, $#tmutl($alpha^?$, $tau$)$)
    &::= alpha^? in.not Alpha and #pnolft($Alpha$, $tau$) \
  #pnolft($Alpha$, $#tshrl($alpha^?$, $tau$)$)
    &::= alpha^? in.not Alpha and #pnolft($Alpha$, $tau$) \
  #pnolft($Alpha$, $#tshrresl($alpha$, $tau$)$)
    &::= alpha in.not Alpha and #pnolft($Alpha$, $tau$) \
  #pnolft($Alpha$, $#tadt[$Tau$][$#ov($alpha$)$][$#ov($tau_i$)$]$)
    &::= forall i. #pnolft($Alpha$, $tau_i$) \
  #pnolft($Alpha$, $#tcons($#ov($tau_i$)$)$)
    &::= forall i. #pnolft($Alpha$, $tau_i$) \
  #pnolft($Alpha$, $#tbot($tau$)$) &::= top.
$

The value predicate is analogous. It checks every lifetime field carried by
an #llbca loan or borrow and recurses through nested #llbca values. BC-type
fields are intentionally ignored here: they are cleaned by the subsequent
lifetime-ending judgement.

$
  #pnolft($Alpha$, $v_"lit"$) &::= top \
  #pnolft($Alpha$, $x$) &::= top \
  #pnolft($Alpha$, $#avvar($a$, $v$)$)
    &::= #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $(#ov($v_i$))$)
    &::= forall i, #pnolft($Alpha$, $v_i$) \
  #pnolft($Alpha$,
      $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
    &::= alpha_0 in.not Alpha and alpha in.not Alpha \
  #pnolft($Alpha$,
      $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$)$)
    &::= alpha_0 in.not Alpha and alpha^? in.not Alpha
      and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$)
    &::= alpha^? in.not Alpha \
  #pnolft($Alpha$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#psome($v$)$)$)
    &::= alpha^? in.not Alpha and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$,
      $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    &::= alpha_0 in.not Alpha and alpha in.not Alpha
      and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avfml($alpha^?$, $v$)$)
    &::= alpha^? in.not Alpha and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avsl($ell$, $alpha^?$, $v$)$)
    &::= alpha^? in.not Alpha and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$,
      $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    &::= alpha_0 in.not Alpha and alpha^? in.not Alpha \
  #pnolft($Alpha$, $#avdsb($alpha^?$, $tau$, $#pnone$)$)
    &::= alpha^? in.not Alpha \
  #pnolft($Alpha$, $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$)
    &::= alpha^? in.not Alpha and #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avbox($v$)$) &::= #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avcons($(#ov($v_f$))$)$)
    &::= forall f, #pnolft($Alpha$, $v_f$) \
  #pnolft($Alpha$, $#avrl($ell$, $v$)$) &::= #pnolft($Alpha$, $v$) \
  #pnolft($Alpha$, $#avrb($ell$)$) &::= top \
  #pnolft($Alpha$, $#avbot($#pnone$, $tau$)$) &::= top \
  #pnolft($Alpha$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #pnolft($Alpha$, $v$).
$

For environments:
$
  #pnolft($Alpha$, $Omega$)
  &::= forall b v,
    ((b, v) in Omega."bindings") arrow.r.double
    #pnolft($Alpha$, $v$).
$

The BC lifetime-ending judgement from `doc/BC/12-reorganization.typ` is
lifted structurally to #llbca values. We overload the notation
$#jend($Alpha$, $v$, $v'$)$ for this value judgement. The purpose of this
judgement is, after we ended all borrows and loans for a given lifetime group,
to eliminate the occurrences remaining in their _types_. This judgement
leaves the concrete values unmodified.

#[
  #show figure: set block(breakable: true)
  #figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [EndValue-Literal],
      $$,
      $#jend($Alpha$, $v_"lit"$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Symbolic],
      $$,
      $#jend($Alpha$, $x$, $x$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Var],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avvar($a$, $v$)$,
        $#avvar($a$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Tuple],
      $forall i. quad #jend($Alpha$, $v_i$, $v'_i$)$,
      $#jend($Alpha$, $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    $ #nrule(
      name: [EndValue-MutLoan],
      $#jend($Alpha$, $tau_f$, $tau'_f$)
        quad forall i. #jend($Alpha$, $tau_f^i$, $tau_f'^i$)$,
      $#jend($Alpha$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avml($ell$, $alpha_0$, $alpha$, $tau'_f$, $(#ov($tau_f'^i$))$)$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-MutBorrow],
      $#jend($Alpha$, $tau_p$, $tau'_p$)$,
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$)$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau'_p$, $v'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-DeadMutBorrow-None],
      $#jend($Alpha$, $tau_p$, $tau'_p$)$,
      $#jend($Alpha$, $tau_c$, $tau'_c$)$,
      $#jend($Alpha$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$,
        $#avdmb($alpha^?$, $tau'_p$, $tau'_c$, $#pnone$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-DeadMutBorrow-Some],
      $#jend($Alpha$, $tau_p$, $tau'_p$)$,
      $#jend($Alpha$, $tau_c$, $tau'_c$)$,
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$)$,
        $#avdmb($alpha^?$, $tau'_p$, $tau'_c$, $(#psome($v'$))$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-VirtualMutLoan],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $tau_f$, $tau'_f$)$,
      $forall i. #jend($Alpha$, $tau_f^i$, $tau_f'^i$)$,
      $#jend($Alpha$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avvml($alpha_0$, $alpha$, $v'$, $tau'_f$, $(#ov($tau_f'^i$))$)$)$,
    ) $),
    $ #nrule(
      name: [EndValue-FakeMutableLoan],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$,
        $#avfml($alpha^?$, $v$)$,
        $#avfml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-SharedLoan],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avsl($ell$, $alpha^?$, $v$)$,
        $#avsl($ell$, $alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-SharedBorrow],
      $#jend($Alpha$, $tau_0$, $tau'_0$)
        quad #jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $P$, $alpha_0$, $tau'_0$, $alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-DeadSharedBorrow-None],
      $#jend($Alpha$, $tau$, $tau'$)$,
      $#jend($Alpha$,
        $#avdsb($alpha^?$, $tau$, $#pnone$)$,
        $#avdsb($alpha^?$, $tau'$, $#pnone$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-DeadSharedBorrow-Some],
      $#jend($Alpha$, $tau$, $tau'$)
        quad #jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$,
        $#avdsb($alpha^?$, $tau$, $(#psome($v$))$)$,
        $#avdsb($alpha^?$, $tau'$, $(#psome($v'$))$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Box],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avbox($v$)$, $#avbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Constructor],
      $forall f. quad #jend($Alpha$, $v_f$, $v'_f$)$,
      $#jend($Alpha$, $#avcons($(#ov($v_f$))$)$,
        $#avcons($(#ov($v'_f$))$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-ReservedLoan],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avrl($ell$, $v$)$, $#avrl($ell$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-ReservedBorrow],
      $$,
      $#jend($Alpha$, $#avrb($ell$)$, $#avrb($ell$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Bottom-None],
      $$,
      $#jend($Alpha$, $#avbot($#pnone$, $tau$)$,
        $#avbot($#pnone$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Bottom-Some],
      $#jend($Alpha$, $v$, $v'$)$,
      $#jend($Alpha$, $#avbot($#psome($v$)$, $tau$)$,
        $#avbot($#psome($v'$)$, $tau$)$)$,
    ) $,
  ),
  caption: [#llbca lifetime-ending rules],
)]

Existing bottom annotations are left unchanged. Because
$#pnolft($Alpha$, $v$)$ holds before the lifetime-ending judgement is applied,
the judgement does not remove any remaining value-level loan or borrow
constructor. We lift it pointwise to environments using the same notation.

*Definition (#llbca $#box[#raw("endable")]$):*
The boolean $h$ records whether the current value is hidden. The recursive
component of a mutable borrow is its current value, not its promise. Write
$B(tau) = #pendable($Delta_"BC"$, $Gamma$, $Alpha$, $tau$)$ and
$R_h (v) = #pendablev($Delta$, $Gamma$, $Alpha$, $h$, $v$)$.

#grid(
  columns: (auto, auto, 1fr),
  column-gutter: 0.5em,
  row-gutter: 0.5em,
  [$R_h (v_"lit")$], [$::=$], [$#kw("true")$],
  [$R_h (x)$], [$::=$], [$#kw("true")$],
  [$R_h (#avvar($a$, $v$))$], [$::=$], [$R_h (v)$],
  [$R_h (#ov($v$))$], [$::=$],
    [$forall v_i in (#ov($v$)), R_h (v_i)$],
  [$R_h (#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$))$],
    [$::=$],
    [
      $#kw("if") thin h thin #kw("then true")$
      #linebreak()
      $#kw("else if") thin
        (alpha^? = emptyset or alpha^? in Alpha)
        thin #kw("then")$
      #linebreak()
      #box[
        $quad$
        #jtypev($Delta$, 
          $#lkill($Gamma$, $Alpha$)$, $v_c$, $tau_p$,
        )
      ]
      #linebreak()
      $#kw("else") thin R_h (v_c)$
    ],
  [$R_h (#avml($ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$))$],
    [$::=$],
    [$not h arrow.r.double
      B(#platest($tau_f$, $tau_s$))$],
  [$R_h (#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$))$],
    [$::=$],
    [$R_(#kw("true")) (v)
      and (not h arrow.r.double
        B(#platest($tau_f$, $tau_s$)))$],
  [$R_h (#avfml($alpha^?$, $v$))$], [$::=$], [$R_h (v)$],
  [$R_h (#avsl($ell$, $alpha^?$, $v$))$], [$::=$], [$R_h (v)$],
  [$R_h (#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$))$],
    [$::=$], [$#kw("true")$],
  [$R_h (#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$))$],
    [$::=$], [$#kw("true")$],
  [$R_h (#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$))$],
    [$::=$], [$R_(#kw("true")) (v)$],
  [$R_h (#avdsb($alpha^?$, $tau$, $#pnone$))$],
    [$::=$], [$#kw("true")$],
  [$R_h (#avdsb($alpha^?$, $tau$, $(#psome($v$))$))$],
    [$::=$], [$R_(#kw("true")) (v)$],
  [$R_h (#avbox($v$))$], [$::=$], [$R_h (v)$],
  [$R_h (#avbot($#pnone$, $tau$))$], [$::=$], [$#kw("true")$],
  [$R_h (#avbot($#psome($v$)$, $tau$))$],
    [$::=$], [$R_(#kw("true")) (v)$],
  [$R_h (#avrl($ell$, $v$))$], [$::=$], [$R_h (v)$],
  [$R_h (#avrb($ell$))$], [$::=$], [$#kw("true")$],
  [$R_h (#avcons($#ov($v$)$))$], [$::=$],
    [$forall v_i in (#ov($v$)), R_h (v_i)$],
)

For an #llbca environment, named bindings start visible and anonymous
bindings start hidden:

#grid(
  columns: (auto, auto, 1fr),
  column-gutter: 0.5em,
  [#pendableenv($Delta$, $Gamma$, $Alpha$, $Omega$)], [$::=$],
  [$forall (b, v) in Omega.#kw("bindings"),
    R_(b #kw("is anonymous")) (v)$],
)

The main reorganization rules are:

For a function $sigma : #kw("Lifetime") arrow #kw("Lifetime")$, the notation
$sigma(Gamma)$ maps $sigma$ over the live and frozen lifetime sets and over
both endpoints of every constraint. The notation $sigma(v)$ recursively maps
every lifetime stored directly in an #llbca value and in its embedded BC
types. The notation $sigma(Omega)$ also maps the BC type annotation of each
typed binder, while preserving binders and loan identifiers.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      column-gutter: 1.5em,
      row-gutter: 1.5em,
    $ #nrule(
      name: [Reorg-Refl],
      $$,
      $#jreorg($Delta$, $Gamma$, $Omega$, $Gamma$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Trans],
      $#jreorg($Delta$, $Gamma$, $Omega$, $Gamma_1$, $Omega_1$)
        quad #jreorg($Delta$, $Gamma_1$, $Omega_1$, $Gamma'$, $Omega'$)$,
      $#jreorg($Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($Delta$, $Gamma$, $Omega$, $Omega'$)$,
      $forall (b, v) in Omega', thin Gamma tack.r v$,
      $#jreorg($Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-FreshLifetime],
      $#palpha_not_in($alpha$, $Gamma$)$,
      $#jreorg($Delta$, $Gamma$, $Omega$, $Gamma union {alpha}$, $Omega$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-AddConstraint],
      $Gamma tack.r alpha quad Gamma tack.r beta$,
      $#jreorg($Delta$, $Gamma$, $Omega$, $Gamma union {alpha <= beta}$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-SubstLifetimes],
      $sigma : #kw("Lifetime") arrow #kw("Lifetime")
        quad #kw("injective") thin sigma$,
      $forall alpha in Gamma.#kw("frozen"), thin sigma(alpha) = alpha$,
      $sigma(Gamma) = Gamma'
        quad sigma(Omega) = Omega'$,
      $#jreorg($Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      $#pisendlftgroup($Gamma$, $Alpha$)$,
      $#pendableenv($Delta$, $Gamma$, $Alpha$, $Omega$)$,
      $#jreorgend($Delta$, 
        $#lkill($Gamma$, $Alpha$)$,
        $Alpha$, $Omega$, $Omega_e$)$,
      $#pnolft($Alpha$, $Omega_e$)
        quad #jend($Alpha$, $Omega_e$, $Omega'$)$,
      $Gamma' = #lkill($Gamma$, $Alpha$)
        without {alpha <= beta | alpha in Alpha or beta in Alpha}$,
      $#jreorg($Delta$, $Gamma$, $Omega$,
        $Gamma'$, $Omega'$)$,
    ) $),
    ),
    caption: [#llbca reorganization rules],
  )
]

The auxiliary judgement
$#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega'$)$ ends individual loans and
borrows for $Alpha$. Its rules do not impose a global order; an existence proof
may choose any sequence that reaches an environment satisfying
$#pnolft($Alpha$, $Omega'$)$.

When a mutable loan or VML is removed, `subtypedValSequence` constructs the final
hidden value by following every stored future snapshot. A surviving current
loan lifetime is retained by the resulting FML; a dead one is replaced by
$emptyset$.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 1,
      row-gutter: 1.5em,
    $ #nrule(
      name: [ReorgEnd-Refl],
      $$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-Trans],
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega_1$)
        quad #jreorgend($Delta$, $Gamma$, $Alpha$, $Omega_1$, $Omega'$)$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-DeadMutableBorrow],
      $#jread($Omega$, $pi$,
          $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avdmb($emptyset$, $tau_p$, $tau_c$, $v^?$)$, $Omega'$)$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-DeadSharedBorrow],
      $#jread($Omega$, $pi$,
          $#avdsb($alpha^?$, $tau$, $v^?$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avdsb($emptyset$, $tau$, $v^?$)$, $Omega'$)$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Keep],
      $#jread($Omega$, $pi$,
          $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
        quad Gamma tack.r #ldead($alpha^?$)
        quad Gamma tack.r alpha_0$,
      $#jwrite($Omega$, $pi$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $emptyset$, $tau$)$,
        $Omega'$)$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Kill],
      $#jread($Omega$, $pi$,
          $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
        quad Gamma tack.r #ldead($alpha_0$)$,
      $#jwrite($Omega$, $pi$,
        $#avdsb($emptyset$, $tau$, $#pnone$)$, $Omega'$)$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedLoan],
      $#jread($Omega$, $pi$, $#avsl($ell$, $alpha^?$, $v$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#jwrite($Omega$, $pi$,
        $#avsl($ell$, $emptyset$, $v$)$, $Omega'$)$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutableBorrow-Keep],
      $#jread($Omega$, $pi$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
        quad Gamma tack.r #ldead($alpha^?$)
        quad Gamma tack.r alpha_0$,
      $#jwrite($Omega$, $pi$,
        $#avmb($ell$, $alpha_0$, $emptyset$, $tau_p$, $v_c$)$,
        $Omega'$)$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutableBorrow-Kill],
      $#jread($Omega$, $pi_b$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avml($ell$, $alpha_0$, $alpha_l$, $tau_f$, $tau_s$)$)
        quad #kw("disjoint") (pi_b, pi_l)$,
      $Gamma tack.r #ldead($alpha_0$)
        quad ((Gamma tack.r alpha_l) and alpha'_l = alpha_l
          or (Gamma tack.r #ldead($alpha_l$))
            and alpha'_l = emptyset)$,
      $#jtobc($v_c$, $tau_c$)
        quad #jwrite($Omega$, $pi_b$,
          $#avdmb($emptyset$, $tau_p$, $tau_c$, $#pnone$)$,
          $Omega'$)$,
      $#psubtyped_val_sequence($Delta$, 
        $Gamma$, $#loansOf($Omega$)$, $v_c$,
        $tau_f :: tau_s$, $v_f$)$,
      $#jwrite($Omega'$, $pi_l$,
        $#avfml($alpha'_l$, $v_f$)$, $Omega''$)$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega''$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-VirtualMutLoan],
      $#jread($Omega$, $pi_l$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
        quad Gamma tack.r #ldead($alpha_0$)$,
      $((Gamma tack.r alpha) and alpha' = alpha
          or (Gamma tack.r #ldead($alpha$)) and alpha' = emptyset)$,
      $#psubtyped_val_sequence($Delta$, 
        $Gamma$, $#loansOf($Omega$)$, $v$,
        $tau_f :: tau_s$, $v_f$)$,
      $#jwrite($Omega$, $pi_l$,
        $#avfml($alpha'$, $v_f$)$, $Omega'$)$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-FakeMutableLoan],
      $#jread($Omega$, $pi$, $#avfml($alpha^?$, $v$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#jwrite($Omega$, $pi$, $#avfml($emptyset$, $v$)$, $Omega'$)$,
      $#jreorgend($Delta$, $Gamma$, $Alpha$, $Omega$, $Omega'$)$,
    ) $,
    ),
    caption: [Rules for ending individual #llbca loans and borrows],
  )
]

#info[
We deliberately do not force to end outer borrows before inner borrows - the
rule, that we need for the subtyping relation in BC to be sound, is that if we end
an inner borrow then by the time we reach the end of the reorganization phase we
will have ended its outer borrows.

Note that otherwise we would get into deadlock situations.
Example:

```rust
fn counterexample() {
    let base = false;
    let mut p: (bool, &bool) = (true, &base);

    let ra: &mut &bool = &mut p.1; // mutable loan a
    let whole: &(bool, &bool) = &p; // shared loan b over p
    let rb: &bool = &whole.0;       // SB b with projection .0

    *ra = rb;                       // creates the cycle
    // After we end mutable borrow ra, p has a value that looks like: `SL l (0, SB l [.0])`
}
```
]

`ReorgEnd-MutableBorrow-Kill` and `ReorgEnd-VirtualMutLoan` consume the stored
future snapshots with `subtypedValSequence`. Their resulting FML retains the current
loan lifetime when it is live and uses $emptyset$ otherwise.
