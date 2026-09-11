#import "../helpers.typ": *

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
    & #avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$) && "mutable loan" \
    & #avmb($ell$, $alpha_0$, $alpha^?$, $tau_"promise"$, $v_"cur"$) && "mutable borrow" \
    & #avdmb($alpha^?$, $tau_"promise"$, $tau_"cur"$, $v^?$) && "dead mutable borrow" \
    & #avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$) && "cyclic mutable loan" \
    & #avcmb($ell$, $alpha^?$, $tau_"promise"$, $tau_"cur"$, $v_"cur"$) && "cyclic mutable borrow" \
    & #avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$) && "\"virtual\" mutable loan" \
    & #avfml($alpha^?$, $v$) && "fake mutable loan" \
    & #avsl($#kw("vis")$, $ell$, $alpha^?$, $v$) && "shared loan" \
    & #avsb($ell$, $p$, $alpha_0$, $tau_0$, $alpha^?$, $tau$) && "shared borrow (p is a list of projection elements)" \
    & #avdsb($alpha^?$, $tau$, $v^?$) && "dead shared borrow" \
    & #avrl($ell$, $v$) && "reserved loan" \
    & #avrb($ell$) && "reserved borrow" \
    & #avbox($v$) && "box" \
    & #avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$) && "ADT (or constructor application)" \
    & #avbot($v^?$, $tau$) && "bottom (with an optional value)" \
$

where $ell$ is a unique loan identifier, $alpha_0, alpha$ are lifetimes, and
$alpha^? ::= alpha | emptyset$ is an optional lifetime. Both VML lifetime
fields are concrete lifetimes.

An ADT value #avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$) carries:
- $Tau$: the type identifier, and $n^?$: the constructor index (it is $emptyset$
  when the ADT has no constructor);
- $#kw("cons")$: a boolean recording whether the value must be seen in BC as an
  ADT or as a constructor application (it only influences the conversion to BC);
- $#ov($alpha^?$)$ and $#ov($tau$)$: the lifetime and type arguments;
- $#ov($upsilon$)$: the field values.

Mutable and virtual mutable loans store a base future type followed by the
successive future-type snapshots produced by subtyping. The snapshots form a
subtype sequence:
$
  #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $[]$) &::= top \
  #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau' :: tau_s$)
    &::= (cal(D), Delta_"BC", Gamma, Alpha tack.r tau subtype tau')
      and #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau'$, $tau_s$).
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

In mutable loans, the boolean $#kw("vis")$ records whether the loan is *visible*:
a visible loan converts to BC as a mutable loan (`ToBc-MutLoan-Visible`), while
a hidden one converts to its future view alone (`ToBc-MutLoan-Hidden`).
We need this in the reorganization phase, when ending lifetimes: we may need
to reflect on the BC side that a loan is going to end, before the concrete loan
has actually ended. We request all hidden mutable loans to be for a dead
lifetime, so that such hidden loans can only temporarily be used during a
reorganization phase.

Shared loans carry the same boolean, with the same meaning
(`ToBc-SharedLoan-Visible` and `ToBc-SharedLoan-Hidden`), but a hidden shared
loan works differently: rather than requiring a dead lifetime, we require
that it be *subsumed* by an enclosing shared loan of a longer lifetime -
this mimick BC's #box[Subtype-SharedLoan-Subsumed].

An ended mutable loan is represented by $#avfml($emptyset$, $v$)$. A dead
mutable borrow $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$ retains its
optional lifetime and exact BC promise/current types. It may additionally
hide a forgettable #llbca value. A dead shared borrow
$#avdsb($alpha^?$, $tau$, $v^?$)$ similarly retains its optional lifetime and
exact BC type, with an optional hidden forgettable value. A retained nonempty
lifetime is temporary during lifetime-ending reorganization and is replaced
by $emptyset$ before that phase completes.

*Cyclic mutable borrows and loans:*
Combining recursive ADTs with the possibility of moving values that contain
loans leads to cyclic borrow graphs (!). For instance:
```rust
struct T<'a> {
    slot: Option<Box<T<'a>>>,
}

let mut x = Box::new(T { slot: None });
let l = &mut *x;
// x: Box<mut_loan 'b T<'b>>
// l: &'b mut T<'b>
l.slot = Some(x);
// l contains its own loan!
// l: &'b mut { slot: Option<Box<mut_loan 'b T<'b>>> }
```
This is problematic when ending mutable borrows: we have no valid place to give
back the borrowed value to. We therefore introduce a *cyclic* pair of ended mutable borrow and
loan. A cyclic mutable borrow $#avcmb($ell$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$ retains the borrowed value
$v_c$ in place, and the matching cyclic mutable loan $#avcml($#kw("vis")$, $ell$,
$alpha^?$, $tau_f$, $(#ov($tau_f^i$))$)$ records that the value which belongs at the
loan's place is exactly the content of the borrow. When evaluating places, we can jump
from a cyclic loan to its borrow (the loan has ended, so we pretend the borrowed value has
been put back where it belongs). Note that cyclic borrows and loans create infinite values
(in the example above, we actually made the box point to itself).

`ReorgEnd-MutableBorrow-Cyclic` creates such a pair, and
`ReorgEnd-CyclicMutableBorrow` eliminates it if the cycle has been broken,
for instance by ending an unrelated mutable borrow.

= Environments <sec-llbca-environments>

An #llbca environment is a list of elements, which are either a binding from typed
variable to value or an #eframe, a delimiter that we use to mark the
limit between two different function stacks:
$
  Omega ::=& &"               "& "environment" \
    & [] && "empty" \
    & x : tau |-> v :: Omega && "named binding" \
    & \_ : tau |-> v :: Omega && "anonymous binding" \
    & #eframe :: Omega && "stack frame" \
$
We write $b.#kw("type")$ for the type annotation of a binder $b$.
We write $Omega.#kw("bindings")$ for the list of bindings of $(b, v)$ pairs of $Omega$
after we removed the frame elements.

Anonymous bindings hold values overwritten by assignments that we preserve because
they may contain borrows or loans that we haven't ended yet (the assignment rule moves the
value it is about to overwrite into an anonymous binding (@sec-llbca-statements)).

We push an #eframe whenever we enter a function body.
When relating an #llbca environment to a BC environment, the BC environment only
talks about the current frame (there is thus no notion of frame in BC).
What makes this work is that we require all the lifetimes used outside of the
current frame to be frozen: this way we make sure that reorganization leaves
the frame untouched (this is our "framing rule").

= Type-variable context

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


= Path Access <sec-llbca-path-access>

The $"LLBC"^alpha$ path projections repeat the four BC productions and add three of its own:

*$"LLBC"^alpha$ path projections:*
$
  Pi^alpha ::=& &"               "& "path projection sequence" \
    & #pempty && "empty" \
    & * :: Pi^alpha && "deref" \
    & .f :: Pi^alpha && "field selection" \
    & #ploan :: Pi^alpha && "dive into a loan" \
    & #pbot :: Pi^alpha && "dive into a virtual bottom" \
    & #pvar :: Pi^alpha && "dive into a type-variable wrapper" \
    & #pcycle :: Pi^alpha && "dive into a cyclic mutable borrow" \
$
$
  pi ::= (i, Pi^alpha)
$
Similarly to BC, an access is controlled by a capability
$k in {#kmut, #kimmut, #knoshrderef, #kderef($alpha$)}$.
The rules operate on _values_ rather than types. Note that mutable loans
(`ML vis ℓ α₀ α τ_f τ_s`) contain only lifetime and type annotations (not a
value): they cannot be projected into. Values retained by fake and virtual
mutable loans can be reached through loan traversal.
Path elements distinguish loan traversal $#ploan$, virtual-bottom traversal
$#pbot$, and type-variable traversal $#pvar$.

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
      $#elookup($Omega$, $i$) = v quad #jreadty($v$, $Pi$, $v'$)$,
      $#jread($Omega$, $#tpath($i$, $Pi$)$, $v'$)$,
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
      name: [Read-CyclicMutableBorrow],
      $#jreadty($v_c$, $Pi$, $v'$)$,
      $#jreadty(
        $(#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$))$,
        $#pcycle :: Pi$, $v'$)$,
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
      $#jreadty($(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$))$,
        $#ploan :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $#jreadty($v_i$, $Pi$, $v'$)$,
      $#jreadty($(#ov($v$))$, $.i :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldAdt],
      $#jreadty($upsilon_f$, $Pi$, $v'$)$,
      $#jreadty($(#avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$))$, $.f :: Pi$, $v'$)$,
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
      $#elookup($Omega$, $i$) = v$,
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwrite($Omega$, $#tpath($i$, $Pi$)$, $v_n$,
        $#eupdate($Omega$, $i$, $v'$)$)$,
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
      name: [Write-CyclicMutableBorrow],
      $#jwritety($v_"cur"$, $Pi$, $v_n$, $v'_"cur"$)$,
      $#jwritety(
        $(#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_"cur"$))$,
        $#pcycle :: Pi$, $v_n$,
        $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v'_"cur"$)$)$,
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
      $#jwritety($(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$))$,
        $#ploan :: Pi$, $v_n$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v'$)$)$,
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
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-FieldAdt],
      $#jwritety($upsilon_f$, $Pi$, $v_n$, $upsilon'$)$,
      $#jwritety($(#avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$))$, $.f :: Pi$, $v_n$,
        $(#avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$,
          $(upsilon_0, ..., upsilon', ..., upsilon_m)$))$)$,
    ) $),
  ),
  caption: [#llbca path write rules],
)

= Place Evaluation <sec-llbca-place-evaluation>

In #llbca, similarly to LLBC, when dereferencing shared borrows we might have
to jump to a shared loan elsewhere in the environment. For this reason, the
judgement that evaluates projections over a value is additionally
parameterized by an environment and a path prefix:
$#jplaceval($Gamma$, $Omega$, $pi$, $v$, $P$, $k$, $w$, $pi'$)$. Place
evaluation through values remains value-valued: it never produces a
read-only BC-type view. The top-level `Place-Base` rule reads lookups the
variable from the current frame $#ecurframe($Omega$)$ (@sec-llbca-environments):
we forbid looking up variables from outer frames.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Place-Base],
      $#ecurfindpos($Omega$, $x$) = i quad #elookup($Omega$, $i$) = v$,
      $#jplaceval($Gamma$, $Omega$, $#tpath($i$, $#pempty$)$, $v$, $P$, $k$, $w$, $pi$)$,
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
      $#jread($Omega$, $pi_l$, $#avsl($#kw("vis")$, $ell$, $beta^?$, $v_l$)$)$,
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
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$))$,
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
      name: [PlaceProj-CyclicMutableLoan],
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)$,
      $#jplaceval($Gamma$, $Omega$, $pi_b pconcat [pcycle]$,
        $v_c$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$))$,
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
      name: [PlaceProj-Field-Adt],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [.f]$,
        $upsilon_f$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avadt($Tau$, $n^?$, $#kw("cons")$,
          $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$))$,
        $.f :: P$, $k$, $v'$, $pi'$)$,
    ) $,
  ),
  caption: [#llbca place evaluation rules],
) <fig-llbca-place-eval>

== Outer shared loans <sec-llbca-outer-shared-loans>

Several rules need to manipulate the set of lifetimes of the shared loans that *enclose* a
value --- the set the subtyping index $Alpha$ stands for. The judgement
$#jouterloans($Omega$, $Alpha$, $pi$, $v$, $P$, $Alpha'$, $pi'$)$ walks from $v$
at path $pi$ along the place projections $P$, accumulating that set, and returns
both the set $Alpha'$ and the path $pi'$ it reached.
We disallow dereferencing mutable or shared borrows: entering either of
those would reset the accumulated set, so one simply needs starts a fresh walk from the
borrowed value instead.
A cyclic mutable loan is a *dead* mutable loan, so the value reached through it
is morally inlined in the loan and $Alpha$ is threaded, not reset.

#figure(
  grid(
    columns: (1fr, 1fr),
    column-gutter: 1em,
    row-gutter: 1.2em,
    $ #nrule(
      name: [OuterLoans-Base],
      $$,
      $#jouterloans($Omega$, $Alpha$, $pi$, $v$, $#pempty$, $Alpha$, $pi$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Deref-Box],
      $#jouterloans($Omega$, $Alpha$, $pi pconcat [*]$, $v$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Omega$, $Alpha$, $pi$, $(#avbox($v$))$, $* :: P$,
        $Alpha'$, $pi'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-Enter-SharedLoan],
      $#jouterloans($Omega$,
        $#kw("if") thin #kw("vis") thin #kw("then") thin
          #fsetinsert($alpha^?$, $Alpha$) thin #kw("else") thin Alpha$,
        $pi pconcat [ploan]$, $v$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Omega$, $Alpha$, $pi$,
        $(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$))$, $P$, $Alpha'$, $pi'$)$,
    ) $),
    $ #nrule(
      name: [OuterLoans-Enter-VirtualMutableLoan],
      $#jouterloans($Omega$, $Alpha$, $pi pconcat [ploan]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Omega$, $Alpha$, $pi$,
        $(#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Enter-FakeMutableLoan],
      $#jouterloans($Omega$, $Alpha$, $pi pconcat [ploan]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Omega$, $Alpha$, $pi$, $(#avfml($alpha^?$, $v$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-CyclicMutableLoan],
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)$,
      $#jouterloans($Omega$, $Alpha$, $pi_b pconcat [pcycle]$, $v_c$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Omega$, $Alpha$, $pi$,
        $(#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-Enter-DeadMutableBorrow],
      $#jouterloans($Omega$, $Alpha$, $pi pconcat [pbot]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Omega$, $Alpha$, $pi$,
        $(#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-Enter-DeadSharedBorrow],
      $#jouterloans($Omega$, $Alpha$, $pi pconcat [pbot]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Omega$, $Alpha$, $pi$,
        $(#avdsb($alpha^?$, $tau$, $(#psome($v$))$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $),
    $ #nrule(
      name: [OuterLoans-Enter-VirtualBottom],
      $#jouterloans($Omega$, $Alpha$, $pi pconcat [pbot]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Omega$, $Alpha$, $pi$, $(#avbot($v$, $tau$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Field-Tuple],
      $#jouterloans($Omega$, $Alpha$, $pi pconcat [.i]$, $v_i$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Omega$, $Alpha$, $pi$, $(#ov($v_i$))$, $.i :: P$,
        $Alpha'$, $pi'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-Field-Adt],
      $#jouterloans($Omega$, $Alpha$, $pi pconcat [.f]$, $upsilon_f$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Omega$, $Alpha$, $pi$,
        $(#avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$,
          $#ov($upsilon$)$))$, $.f :: P$, $Alpha'$, $pi'$)$,
    ) $),
  ),
  caption: [#llbca outer shared loans],
)

= Conversion from #llbca to BC <sec-llbca-to-bc>

We write $#envtobc($Omega$)$ for the BC environment obtained by converting
the named bindings of the current frame. Anonymous bindings, binder type
annotations and outer frames do not appear in this view.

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
      name: [ToBc-MutLoan-Visible],
      $$,
      $#jtobc(
        $#avml($#kw("true")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $#tmutl($alpha$, $#platest($tau_f$, $tau_s$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-MutLoan-Hidden],
      $$,
      $#jtobc(
        $#avml($#kw("false")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $#platest($tau_f$, $tau_s$)$)$,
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
      name: [ToBc-CyclicMutLoan-Visible],
      $$,
      $#jtobc(
        $#avcml($#kw("true")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$,
        $#tmutl($alpha^?$, $#platest($tau_f$, $tau_s$)$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-CyclicMutLoan-Hidden],
      $$,
      $#jtobc(
        $#avcml($#kw("false")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$,
        $#platest($tau_f$, $tau_s$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [ToBc-CyclicMutBorrow],
      $$,
      $#jtobc(
        $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $),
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
      name: [ToBc-SharedLoan-Visible],
      $#jtobc($v$, $tau$)$,
      $#jtobc($#avsl($#kw("true")$, $ell$, $alpha^?$, $v$)$,
        $#tshrl($alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-SharedLoan-Hidden],
      $#jtobc($v$, $tau$)$,
      $#jtobc($#avsl($#kw("false")$, $ell$, $alpha^?$, $v$)$, $tau$)$,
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
      name: [ToBc-Bottom],
      $$,
      $#jtobc($#avbot($v^?$, $tau$)$, $#tbot($tau$)$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Tuple],
      $forall i. quad #jtobc($v_i$, $tau_i$)$,
      $#jtobc($(#ov($v_i$))$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Adt],
      $$,
      $#jtobc(avadt($Tau$, $n^?$, $#kw("false")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)$,
    ) $,
    $ #nrule(
      name: [ToBc-Cons],
      $forall k. quad #jtobc($upsilon_k$, $mu_k$)$,
      $#jtobc(avadt($Tau$, $n$, $#kw("true")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($mu$)$))$,
    ) $,),
  caption: [Conversion from $"LLBC"^alpha$ to BC],
)

The conversion of an environment is defined as the conversion of its values, ignoring the
anonymous variables (that should always be subtype of $bot$), and up to the
first $#eframe$ element (the BC environment only sees the current stack frame).

= Compatibility and typing

== Basic <sec-llbca-basic-defs>
*Definition (compatibility between #llbca values):*\
$cal(D) tack.r v ~ v' := exists tau thin tau', #jtobc($v$, $tau$) and #jtobc($v'$, $tau'$) and #jcompat($cal(D)$, $tau$, $tau'$)$.

*Definition (compatibility between an #llbca value and a BC type):*\
$cal(D) tack.r v ~ tau := exists tau', #jtobc($v$, $tau'$) and #jcompat($cal(D)$, $tau'$, $tau$)$.

*Definition ((sub-)typing of an #llbca value as a BC type):*\
The value is converted exactly, then its BC type may be widened:
$
  #phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $tau$)
  &::= exists tau',
    #jtobc($v$, $tau'$)
    and cal(D), Delta_"BC", Gamma, Alpha tack.r tau' <= tau.
$

*Definition (an #llbca value has valid lifetimes):*\
We overload BC's all-live notation $#jallvalid($Gamma$, $tau$)$ ("every lifetime
used in $tau$ is valid in $Gamma$", that is: is live in $Gamma$ or is $emptyset$)
to #llbca values: $#jallvalid($Gamma$, $v$)$
states that every optional lifetime stored in $v$ is empty or live in $Gamma$,
and that every BC type stored in $v$ uses valid lifetimes. Recall that
$#plftvalid($Gamma$, $alpha^?$)$ holds when $alpha^? = emptyset$ or $alpha^?$ is
live in $Gamma$.

$
  #jallvalid($Gamma$, $v_"lit"$) &::= top \
  #jallvalid($Gamma$, $x$) &::= top \
  #jallvalid($Gamma$, $#avvar($a$, $v$)$) &::= #jallvalid($Gamma$, $v$) \
  #jallvalid($Gamma$, $(#ov($v_i$))$)
    &::= forall i. #jallvalid($Gamma$, $v_i$) \
  #jallvalid($Gamma$,
      $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) and #jlftlive($Gamma$, $alpha$)
      and #jallvalid($Gamma$, $tau_f$)
      and forall i. #jallvalid($Gamma$, $tau_f^i$) \
  #jallvalid($Gamma$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) and #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $v_c$) \
  #jallvalid($Gamma$, $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$)
    &::= #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_c$) \
  #jallvalid($Gamma$, $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#psome($v$)$)$)
    &::= #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_c$)
      and #jallvalid($Gamma$, $v$) \
  #jallvalid($Gamma$,
      $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau_f$)
      and forall i. #jallvalid($Gamma$, $tau_f^i$) \
  #jallvalid($Gamma$, $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)
    &::= #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_c$)
      and #jallvalid($Gamma$, $v_c$) \
  #jallvalid($Gamma$,
      $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) and #jlftlive($Gamma$, $alpha$)
      and #jallvalid($Gamma$, $v$) and #jallvalid($Gamma$, $tau_f$)
      and forall i. #jallvalid($Gamma$, $tau_f^i$) \
  #jallvalid($Gamma$, $#avfml($alpha^?$, $v$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $v$) \
  #jallvalid($Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $v$) \
  #jallvalid($Gamma$,
      $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) and #jallvalid($Gamma$, $tau_0$)
      and #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau$) \
  #jallvalid($Gamma$, $#avdsb($alpha^?$, $tau$, $#pnone$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau$) \
  #jallvalid($Gamma$, $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau$)
      and #jallvalid($Gamma$, $v$) \
  #jallvalid($Gamma$, $#avrl($ell$, $v$)$) &::= #jallvalid($Gamma$, $v$) \
  #jallvalid($Gamma$, $#avrb($ell$)$) &::= top \
  #jallvalid($Gamma$, $#avbox($v$)$) &::= #jallvalid($Gamma$, $v$) \
  #jallvalid($Gamma$, avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$))
    &::= forall i. #plftvalid($Gamma$, $alpha^?_i$)
      and forall j. #jallvalid($Gamma$, $tau_j$)
      and forall k. #jallvalid($Gamma$, $upsilon_k$) \
  #jallvalid($Gamma$, $#avbot($#pnone$, $tau$)$) &::= top \
  #jallvalid($Gamma$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #jallvalid($Gamma$, $v$).
$

Unlike $#pnolft($Gamma$, $v$)$, this predicate does look at the BC types stored
inside a value, but — exactly as for $#pnolft($Gamma$, $v$)$ and BC's own
all valid lifetimes predicate — it ignores the BC type carried by a bottom, which is only a
memory-layout witness. It is lifted to lists of values pointwise, and toa
environments by
$
  #jallvalid($Gamma$, $Omega$)
  &::= forall b v,
    ((b, v) in Omega."bindings") arrow.r.double
    #jallvalid($Gamma$, $v$).
$

*Definition (forgettable #llbca value):*\
The structural judgement
$#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$)$ mirrors BC
forgettability.

*Definition (shared subtyping of an #llbca value as a BC type):*\
The judgement $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau$)$ does not
simply delegate the work to BC's shared subtyping.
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
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v_"lit"$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Var],
      $a in Delta$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $#avvar($a$, $v$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $Gamma tack.r alpha_0 >= beta^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
        quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $v_c$, $tau'_c$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
        quad cal(D), Delta_"BC", Gamma tack.r tau_c ssubtype tau'_c$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
      $cal(D), Delta_"BC", Gamma tack.r tau_c ssubtype tau'_c$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow-Skip],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $Gamma tack.r alpha_0 >= beta^?
        quad cal(D), Delta_"BC", Gamma tack.r tau_0 ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), Delta_"BC", Gamma tack.r tau ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avdsb($alpha^?$, $tau$, $v^?$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow-Skip],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $Gamma tack.r alpha_0 <= beta^?$,
      $tau_"&" in tau_f :: tau_s$,
      $cal(D), Delta_"BC", Gamma tack.r #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      $Gamma tack.r alpha_0 <= beta^?$,
      $tau_"&" in tau_f :: tau_s$,
      $cal(D), Delta_"BC", Gamma tack.r #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableLoan],
      $tau_"&" in tau_f :: tau_s$,
      $cal(D), Delta_"BC", Gamma tack.r #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avfml($alpha^?$, $v$)$,
        $#tmutl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan-Skip],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-FakeMutableLoan-Skip],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avfml($alpha^?$, $v$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$,
        $#tshrl($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $#avbox($v$)$, $#tbox($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $forall i. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $v_i$, $tau'_i$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $(#ov($v_i$))$, $(#ov($tau'_i$))$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $#jcompat($cal(D)$, $tau$, $tau_b$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $#avbot($v^?$, $tau$)$,
        $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Enter],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $#avbot($v$, $tau$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $cal(D) tack.r v ~ tau_b$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $#tbot($tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $#jshared_type($cal(D)$, $Delta$, $Gamma."kill"(alpha^?)$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $#tmutl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Right],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $#tshrl($alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad cal(D) tack.r v ~ #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad cal(D) tack.r v ~ #tshrb($alpha^?$, $tau$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $#tshrb($alpha^?$, $tau$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#jcompat($cal(D)$,
        $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$,
        $#tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$)$,
      $n^? = #psome($m$) quad
        m < #dfield($T_d$, "constructors").#kw("length")$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon$).#kw("length") =
        #dcons($T_d$, $m$).#kw("fields").#kw("length")$,
      $forall k. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $upsilon_k$,
        tsubst($sigma$, dconsfield($T_d$, $m$, $k$)))$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        $#tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $#jcompat($cal(D)$,
        $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$,
        $#tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$)$,
      $#ov($upsilon$).#kw("length") = #ov($mu$).#kw("length")$,
      $forall k. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $upsilon_k$, $mu_k$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        tcons($Tau$, $n$, $#ov($alpha'^?$)$, $#ov($tau'$)$, $#ov($mu$)$))$,
    ) $),
    ),
    caption: figure.caption(
      position: top,
      [Shared subtyping from #llbca values to BC types],
    ),
  )
]

== Subtyping of #llbca values <sec-llbca-subtyping>

#todo["subtyping" is not the proper word]

#llbca subtyping relation is similar to BC subtyping. In addition to the
lifetime context and the set $Alpha$ of encompassing shared-loan lifetimes
(introduced with BC subtyping), the value relation is parameterized by a set
$Lambda$ of loan identifiers, which we use to express the freshness of the
loan identifiers we introduce (see `Subtype-SharedLoan-Right`).

The value relation and the auxiliary sequence relation are mutually
inductive. The sequence relation records subtyping steps
that have to go through a sequence of future views:
$
  & #psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
      $[]$, $v_f$) ::= v = v_f \
  & #psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
      $tau :: tau_s$, $v_f$) ::= \
  & quad exists v', thin
      #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)
      and #jtobc($v'$, $tau$) \
  & quad quad and #psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$,
      $Lambda union loansOf(v)$, $v'$, $tau_s$, $v_f$).
$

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
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Trans],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v_0$, $v_1$)
        quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda union loansOf(v_0)$,
          $v_1$, $v_2$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v_0$, $v_2$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $cal(D), Delta_"BC", Gamma, emptyset tack.r tau_p >= tau'_p$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $Lambda union {ell}$,
          $v_c$, $v'_c$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$,
        $#avmb($ell$, $alpha_0$, $beta^?$, $tau'_p$, $v'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-DeadMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $cal(D), Delta_"BC", Gamma, emptyset tack.r tau_p >= tau'_p$,
      $cal(D), Delta_"BC", Gamma, emptyset tack.r tau_c <= tau'_c$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$,
        $#avdmb($beta^?$, $tau'_p$, $tau'_c$, $v^?$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-CyclicMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), Delta_"BC", Gamma, emptyset tack.r tau_p >= tau'_p
        quad cal(D), Delta_"BC", Gamma, emptyset tack.r tau_c <= tau'_c$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$,
        $#avcmb($ell$, $beta^?$, $tau'_p$, $tau'_c$, $v_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), Delta_"BC", Gamma tack.r tau ssubtype tau'$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $beta^?$, $tau'$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), Delta_"BC", Gamma tack.r tau ssubtype tau'$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avdsb($alpha^?$, $tau$, $v^?$)$,
        $#avdsb($beta^?$, $tau'$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha <= beta
        quad #pprefix($tau_s$, $tau'_s$)$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_s$)$,
      $not #kw("vis")' arrow.r.double Gamma tack.r #ldead($beta$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $#avml($#kw("vis")'$, $ell$, $alpha_0$, $beta$, $tau_f$, $tau'_s$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-CyclicMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #pprefix($tau_s$, $tau'_s$)$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_s$)$,
      $not #kw("vis")' arrow.r.double Gamma tack.r #ldead($beta^?$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$,
        $#avcml($#kw("vis")'$, $ell$, $beta^?$, $tau_f$, $tau'_s$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      $Gamma tack.r alpha <= beta$,
      $#pprefix($tau_s$, $tau'_s$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_s$)$,
      $#jtobc($v'$, $tau_v$)$,
      $cal(D), Delta_"BC", Gamma."kill"(alpha_0), Alpha tack.r tau_v <= tau_f$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $#avvml($alpha_0$, $beta$, $v'$, $tau_f$, $tau'_s$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avfml($alpha^?$, $v$)$,
        $#avfml($beta^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$,
          $Gamma$, $Alpha$, $Lambda$, $v$, $tau_f :: tau_s$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avfml($alpha^?$, $v$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha^? <= beta^?$,
      $#kw("vis")' = #llfalse arrow.r.double
        (Gamma tack.r #ldead($beta^?$)
          or exists gamma^? in Alpha, Gamma tack.r beta^? <= gamma^?)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$,
        $(#kw("if") #kw("vis")' #kw("then") Alpha union {beta^?} #kw("else") Alpha)$,
        $Lambda union {ell}$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$,
        $#avsl($#kw("vis")'$, $ell$, $beta^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avbox($v$)$, $#avbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $v'$)$,
      $cal(D) tack.r v' ~ tau_b$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avbot($#psome($v'$)$, $tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Empty],
      $#jcompat($cal(D)$, $tau$, $tau_b$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avbot($#pnone$, $tau$)$,
        $#avbot($#pnone$, $tau_b$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot-Value],
      $#jcompat($cal(D)$, $tau$, $tau'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $w$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $w$)$,
      $cal(D) tack.r w ~ tau'$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avbot($#psome($v$)$, $tau$)$,
        $#avbot($#psome($w$)$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jcompat($cal(D)$, $tau_p$, $tau_c$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $v$)
        quad cal(D) tack.r v ~ #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $v$)
        quad cal(D) tack.r v ~ #tshrb($alpha^?$, $tau$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avdsb($alpha^?$, $tau$, $(#psome($v$))$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda union {ell}$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan-Right],
      $Gamma tack.r alpha$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $v'$)$,
      $#jtobc($v'$, $tau_v$)
        quad cal(D), Delta_"BC", Gamma."kill"(alpha), Alpha tack.r tau_v <= tau_f$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau_s$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avvml($alpha$, $alpha$, $v'$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-FakeMutableLoan-Right],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avfml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $ell in.not Lambda
        quad ell in.not loansOf(v)$,
      $#kw("vis") = #llfalse arrow.r.double
        exists beta^? in Alpha, Gamma tack.r alpha^? <= beta^?$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$,
        $(#kw("if") #kw("vis") #kw("then") Alpha union {alpha^?} #kw("else") Alpha)$,
        $Lambda union {ell}$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v'$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Tuple],
      $forall i. quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $Lambda union loansOf({v_j | j != i})
          union loansOf({v'_j | j < i})$,
        $v_i$, $v'_i$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Adt],
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$,
          $#tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$)$,
      $#ov($upsilon$).#kw("length") = #ov($upsilon'$).#kw("length")$,
      $forall k. quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $Lambda union loansOf({upsilon_j | j != k})
          union loansOf({upsilon'_j | j < k})$,
        $upsilon_k$, $upsilon'_k$)$,
      $#kw("cons")' arrow.r.double exists m. quad n^? = #kw("some") m$,
      $forall m. quad not #kw("cons")' arrow.r.double
       n^? = #kw("some") m arrow.r.double
       (exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d
       and m < #dfield($T_d$, "constructors").#kw("length") and \
       quad #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
         #dat($T_d$, "typeVars", $j$) |-> tau'_j} thin #kw("in") \
       quad forall k. quad
         #phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon'_k$,
           tsubst($sigma$, dconsfield($T_d$, $m$, $k$))))$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        avadt($Tau$, $n^?$, $#kw("cons")'$, $#ov($alpha'^?$)$, $#ov($tau'$)$,
          $#ov($upsilon'$)$))$,
    ) $),),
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
      $#jtyforget($Delta$, $a$, $#kw("inside")'$)
        quad #kw("inside")' arrow.r.double #kw("inside")$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avvar($a$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $#jforgetbc($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avdmb($beta^?$, $tau_p$, $tau_c$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avml($#kw("vis")$, $ell$, $beta_0$, $beta$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-CyclicMutableLoan],
      $#jforgetbc($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta^?$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcml($#kw("vis")$, $ell$, $beta^?$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-CyclicMutableBorrow],
      $cal(D), Delta_"BC", Gamma, emptyset tack.r tau_c <= tau_p$,
      $#jforgetbc($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#kw("true")$, $tau_c$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      $#jforgetbc($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avvml($beta_0$, $beta$, $v$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-FakeMutableLoan],
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avfml($beta^?$, $v$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#kw("vis") = #lltrue arrow.r.double
        (#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)
          or (exists gamma^? in Alpha, Gamma tack.r beta^? <= gamma^?))$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avsl($#kw("vis")$, $ell$, $beta^?$, $v$)$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avsb($ell$, $P$, $beta_0$, $tau_0$, $beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avdsb($beta^?$, $tau$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $#avbox($v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avbot($v^?$, $tau$)$)$,
    ) $,

    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i. quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v_i$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $(#ov($v_i$))$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $#jtobc($v_c$, $tau_c$)
        quad cal(D), Delta_"BC", Gamma."kill"(beta^?), emptyset tack.r tau_c <= tau_p
        quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$, $v_c$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avmb($ell$, $beta_0$, $beta^?$, $tau_p$, $v_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $n^? = #psome($m$) quad
        m < #dfield($T_d$, "constructors").#kw("length") quad
        #ov($upsilon$).#kw("length") =
          #dcons($T_d$, $m$).#kw("fields").#kw("length")$,
      $not #kw("cons") arrow.r.double
        #jforgetbc($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#kw("inside")$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)$,
      $forall k. quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$))$,
    ) $),),
  caption: [#llbca forgettability rules],
)

#info[
The relation satisfies the following generalized transitivity property:
$
  & #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)
      and #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda'$, $v'$, $v''$) \
  & quad and #loansOf($v$) subset.eq Lambda
      and Lambda subset.eq Lambda'
      and #loansOf($v'$) subset.eq Lambda' \
  & quad ==> #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v''$).
$
]

== Environment subtyping <sec-llbca-env-subtyping>

As in BC, subtyping is lifted to environments
pointwise. The only element we have to be careful about is the manipulation of the
set of loan identifiers $Lambda$, to prevent newly introduced shared loans from using
the same id.
$
  #jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$) ::=
    #psubenvaux($cal(D)$, $Delta$, $Gamma$, $#loansOf($Omega$)$, $Omega$, $Omega'$)
$
where
$
  & #psubenvaux($cal(D)$, $Delta$, $Gamma$, $Lambda$, $[]$, $[]$)
      ::= #kw("true") \
  & #psubenvaux($cal(D)$, $Delta$, $Gamma$, $Lambda$,
      $#ebinding($b$, $v$) :: Omega$, $#ebinding($b'$, $v'$) :: Omega'$) ::= \
  & quad b = b'
      and #jsubv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $Lambda$, $v$, $v'$) \
  & quad quad and #psubenvaux($cal(D)$, $Delta$, $Gamma$,
      $Lambda union #loansOf($v'$)$, $Omega$, $Omega'$) \
  & #psubenvaux($cal(D)$, $Delta$, $Gamma$, $Lambda$,
      $#eframe :: Omega$, $#eframe :: Omega'$) ::= \
  & quad #psubenvaux($cal(D)$, $Delta$, $Gamma$, $Lambda$, $Omega$, $Omega'$) \
  & #psubenvaux($cal(D)$, $Delta$, $Gamma$, $Lambda$, $\_$, $\_$)
      ::= #kw("false")
$

= Copy

There is no separate #llbca `Copyable` predicate. It was redundant and mixed
BC types with #llbca values. A value is copyable exactly when the `Copy`
judgement below has a result. In particular, `Copy-SharedBorrow` requires a
shared borrow with any optional current lifetime. A DSB with a hidden value
may instead be skipped when that hidden value is copyable.

The judgement is $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Var],
      $#jtycopy($Delta$, $a$)
        quad #jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avvar($a$, $v$)$,
        $#avvar($a$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v_"lit"$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $cal(D), Delta_"BC", Gamma tack.r tau_0 ssubtype tau'
        quad Gamma tack.r alpha_0 >= beta$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $P$, $beta$, $tau'$, $beta$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #jacopy($cal(D)$, $Delta$, $Gamma$, $v_i$, $v'_i$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedLoan],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-VirtualMutableLoan-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-FakeMutableLoan-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avfml($alpha^?$, $v$)$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-DeadMutableBorrow-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-DeadSharedBorrow-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$,
        $v'$)$,
    ) $,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avbot($v$, $tau$)$, $v'$)$,
    ) $,
  ),
  caption: [#llbca copy rules],
)

= Moveable

An #llbca value is *moveable* (i.e., we can evaluate $#move v$) if all
loans appear behind a pointer indirection (a borrow _or_ a box).

Note that on a type variable value $#avvar($a$, $v$)$ we look at the concrete
value $v$ rather than at the constraint $#jtymove($Delta$, $a$)$: an #llbca
variable always carries the value it stands for, so moveability is a purely
structural property of #llbca values (unlike in BC, where a type variable is
opaque and the constraint is the only available information).

Moveability is a *judgement* $#pamoveable($cal(D)$, $Delta$, $Omega$, $v$)$
rather than a recursive definition, because of the `Moveable-CyclicMutableLoan` rule:
because of this rule, we can't prove termination of the corresponding recursive
definition.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-Literal],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Var],
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $v$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avvar($a$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Tuple],
      $forall i. quad #pamoveable($cal(D)$, $Delta$, $Omega$, $v_i$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $(#ov($v_i$))$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Adt],
      $forall k. quad #pamoveable($cal(D)$, $Delta$, $Omega$, $upsilon_k$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$,
          $#ov($tau$)$, $#ov($upsilon$)$))$,
    ) $,
    $ #nrule(
      name: [Moveable-MutableBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-DeadMutableBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicMutableBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-DeadSharedBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avdsb($alpha^?$, $tau$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Box],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avbox($v$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Bottom],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avbot($v^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-FakeMutableLoan],
      $alpha^? = emptyset
        quad #pamoveable($cal(D)$, $Delta$, $Omega$, $v$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avfml($alpha^?$, $v$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Moveable-CyclicMutableLoan],
      $alpha^? = emptyset$,
      $#jread($Omega$, $pi_l$,
        $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$)
        quad #jwrite($Omega$, $pi_l$, $#avbot($#pnone$, $tau_f$)$, $Omega'$)$,
      $#jread($Omega'$, $pi_b$, $#avcmb($ell$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)
        quad #pamoveable($cal(D)$, $Delta$, $Omega'$, $v_c$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$)$,
    ) $),
    $ #nrule(
      name: [Moveable-SharedLoan],
      $alpha^? = emptyset
        quad #pamoveable($cal(D)$, $Delta$, $Omega$, $v$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)$,
    ) $,
  ),
  caption: [#llbca moveability rules],
)

There is deliberately no rule for a mutable loan or a virtual mutable loan:
neither is ever moveable. A loan is moveable exactly when its lifetime is empty
— a loan for a non-empty lifetime records an outstanding borrow, while a loan
for $emptyset$ can never be claimed, so the place simply holds the value under
it — and a concrete mutable loan always carries a non-empty lifetime.

A cyclic mutable borrow is a dead borrow, so it is moveable for the same reason
as a dead mutable borrow. A cyclic mutable *loan* stores no value: the value
that belongs at its place lives in the matching cyclic mutable borrow, so
moveability has to jump there. Because the borrow may transitively contain the
loan again, we replace the loan by a bottom before recursing; each such step
therefore strictly decreases the number of cyclic mutable loans in $Omega$, which
is what makes the definition well founded. This is also why $#kw("moveable")$
takes the environment $Omega$ as an argument.

= Operand evaluation rules

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Move],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v$, $pi$)
        quad #pamoveable($cal(D)$, $Delta$, $Omega$, $v$)$,
      $#jtobc($v$, $tau_v$) quad #jcompat($cal(D)$, $tau_v$, $tau_"bot"$)$,
      $#jwrite($Omega$, $pi$,
        $#avbot($#pnone$, $tau_"bot"$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#emove($p$)$, $v$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Copy],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $v$, $pi$)
        quad #jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#loansOf($Omega$)$, $v'$, $v_c$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ecopy($p$)$, $v_"c"$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $l i t$, $v_(l i t)$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Tuple],
      $Omega = Omega_0$,
      $forall i. quad #jeval($cal(D)$, $Delta$, $Gamma$,
        $(\_ |-> v_(i-1), ..., \_ |-> v_1, Omega_(i-1))$,
        $o p_i$, $v_i$,
        $(\_ |-> v_(i-1), ..., \_ |-> v_1, Omega_i)$)$,
      $Omega_n = Omega'$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $(o p_1, ..., o p_n)$, $(v_1, ..., v_n)$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $Omega = Omega_0 quad #dlookup($cal(D)$, $Tau$) = T_d
        quad n < #dfield($T_d$, "constructors").#kw("length")$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $forall i. quad #jlftlive($Gamma$, $alpha_i$)$,
      $forall j. quad #jallvalid($Gamma$, $tau_j$)$,
      $forall j. #pwellformed($cal(D)$, $Delta$, $tau_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k. quad cal(D) tack.r upsilon_k ~
        #tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$,
      $forall k. quad #jeval($cal(D)$, $Delta$, $Gamma$,
        $(\_ |-> upsilon_(k-1), ..., \_ |-> upsilon_1, Omega_(k-1))$,
        $o p_k$, $upsilon_k$,
        $(\_ |-> upsilon_(k-1), ..., \_ |-> upsilon_1, Omega_k)$)$,
      $Omega_m = Omega'$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $#dcons($Tau$, $n$) chevron.l #ov($alpha$), #ov($tau$) chevron.r (o p_1, ..., o p_m)$,
        avadt($Tau$, $(#psome($n$))$, $#kw("true")$, $#ov($alpha$)$, $#ov($tau$)$,
          $(upsilon_1, ..., upsilon_m)$), $Omega'$)$,
    ) $),
  ),
  caption: [#llbca operand evaluation rules],
) <fig-operand-eval>

#info[For the tuple and constructor evaluation, we need to temporarily push the intermediate values into anonymous variables as evaluating the operand afterwards may need to access some of their shared loans. Note however that this should leave the values unchanged: we forbid creating new loans through borrow indirections.]

= Rvalues

Below, by $ell$ fresh we mean that $ell$ does not occur in $Omega$. Borrow
creation always uses concrete, non-empty lifetimes; optional empty lifetimes
are introduced only by subtyping or when ending lifetimes during a reorganization
phase.

Operands are also rvalues. Because the reference uses one and the same
judgement for both, there is no rule to state here.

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
        quad #jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad Gamma tack.r tau_p$,
      $Gamma tack.r beta
        quad Gamma tack.r alpha >= beta
        quad ell in.not Omega$,
      $#jwrite($Omega$, $pi$,
        $#avml($#kw("true")$, $ell$, $alpha$, $alpha$, $tau_p$, $[]$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#embrw($p$)$,
        $#avmb($ell$, $alpha$, $beta$, $tau_p$, $v_c$)$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $v$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau_c$)
        quad #jallvalid($Gamma$, $tau_c$)$,
      $ell in.not Omega$,
      $#jwrite($Omega$, $pi$, $#avsl($#lltrue$, $ell$, $alpha$, $v$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($p$)$,
        $#avsb($ell$, $#pempty$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $pi_b$)$,
      $#jread($Omega$, $pi_l$, $#avsl($#kw("vis")$, $ell$, $alpha_l^?$, $v_l$)$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha_0 >= beta$,
      $#jplaceval($Gamma$, $Omega$, $pi_l pconcat [ploan]$, $v_l$,
        $P_b pconcat P$, $#kderef($beta$)$, $v$, $pi'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau_c$)
        quad Gamma tack.r tau_c$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat (* :: P))$)$,
        $#avsb($ell$, $(P_b pconcat P)$,
          $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$,
        $#avsl($#lltrue$, $ell$, $alpha$, $v_l$)$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$, $v_l$, $P$,
        $#kderef($beta$)$, $v$, $pi'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau_c$)
        quad Gamma tack.r tau_c$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$,
        $#avsb($ell$, $P$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Omega$)$,
    ) $),
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)
        quad #jtobc($v$, $sans("bool")$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $!o p$, $#vboolneg($v$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #jtobc($v_1$, $sans("u32")$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #jtobc($v_2$, $sans("u32")$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1 + o p_2$,
        $#vu32add($v_1$, $v_2$)$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#enew($o p$)$,
        $#avbox($v$)$, $Omega'$)$,
    ) $,
    $... #text("(remaining unops, binops, etc.)")$
  ),
  caption: [#llbca rvalue evaluation rules],
)

= Reorganizations <sec-llbca-reorganizations>

The predicate $#pnolft($Gamma$, $tau$)$ checks that every inspected lifetime
in $tau$ is empty or live in the supplied target context $Gamma$. It recurses
through BC types except bottom layout annotations:

#[
  #show math.equation: set block(breakable: true)
$
  #pnolft($Gamma$, $tau_"lit"$) &::= top \
  #pnolft($Gamma$, $a$) &::= top \
  #pnolft($Gamma$, $(#ov($tau_i$))$)
    &::= forall i. #pnolft($Gamma$, $tau_i$) \
  #pnolft($Gamma$, $#tbox($tau$)$) &::= #pnolft($Gamma$, $tau$) \
  #pnolft($Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $tau_p$) \
    &quad and #pnolft($Gamma$, $tau_c$) \
  #pnolft($Gamma$, $#tshrb($alpha^?$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $tau$) \
  #pnolft($Gamma$, $#tresb($ell$, $tau$)$)
    &::= #pnolft($Gamma$, $tau$) \
  #pnolft($Gamma$, $#tmutl($alpha^?$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $tau$) \
  #pnolft($Gamma$, $#tshrl($alpha^?$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $tau$) \
  #pnolft($Gamma$, $#tshrresl($alpha$, $tau$)$)
    &::= #jlftlive($Gamma$, $alpha$) \
    &quad and #pnolft($Gamma$, $tau$) \
  #pnolft($Gamma$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)
    &::= forall i. thin #plftvalid($Gamma$, $alpha^?_i$) \
    &quad and forall j. #pnolft($Gamma$, $tau_j$) \
  #pnolft($Gamma$, $#tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)$)
    &::= forall i. thin #plftvalid($Gamma$, $alpha^?_i$) \
    &quad and forall j. #pnolft($Gamma$, $tau_j$) \
    &quad and forall k. #pnolft($Gamma$, $upsilon_k$) \
  #pnolft($Gamma$, $#tbot($tau$)$) &::= top.
$
]

The value predicate is analogous. It checks every lifetime field carried by
an #llbca loan or borrow and recurses through nested #llbca values. BC-type
fields are intentionally ignored here: they are cleaned by the subsequent
lifetime-ending judgement.

#[
  #show math.equation: set block(breakable: true)
$
  #pnolft($Gamma$, $v_"lit"$) &::= top \
  #pnolft($Gamma$, $x$) &::= top \
  #pnolft($Gamma$, $#avvar($a$, $v$)$)
    &::= #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $(#ov($v_i$))$)
    &::= forall i, #pnolft($Gamma$, $v_i$) \
  #pnolft($Gamma$,
      $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) \
    &quad and #jlftlive($Gamma$, $alpha$) \
  #pnolft($Gamma$,
      $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) \
    &quad and #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#psome($v$)$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $v_c$) \
  #pnolft($Gamma$,
      $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) \
    &quad and #jlftlive($Gamma$, $alpha$) \
    &quad and #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $#avfml($alpha^?$, $v$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$,
      $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) \
    &quad and #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avdsb($alpha^?$, $tau$, $#pnone$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $#avbox($v$)$) &::= #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$))
    &::= forall k. #pnolft($Gamma$, $upsilon_k$) \
  #pnolft($Gamma$, $#avrl($ell$, $v$)$) &::= #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $#avrb($ell$)$) &::= top \
  #pnolft($Gamma$, $#avbot($#pnone$, $tau$)$) &::= top \
  #pnolft($Gamma$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #pnolft($Gamma$, $v$).
$
]

#info[
The lifetime parameters of an #llbca ADT are deliberately ignored by
$#box[#raw("no_lifetime_for")]$. Unlike the lifetime of a loan or of a borrow,
they do not designate a loan or a borrow that the reorganization rules could end:
there is nothing to reorganize, so the reorganization rules cannot eliminate them.
We therefore ignore them here and eliminate them later, in the lifetime-ending
judgement (`EndValue-Adt` replaces by $emptyset$ every lifetime parameter that
is dead in the supplied $Gamma$), exactly as we do for the BC types stored
inside #llbca values.
]

For environments:
$
  #pnolft($Gamma$, $Omega$)
  &::= forall b v,
    ((b, v) in Omega."bindings") arrow.r.double
    #pnolft($Gamma$, $v$).
$

We lift the BC lifetime-ending judgement from `doc/BC/11-reorganization.typ` to
#llbca values; we overload the notation
$#jend($cal(D)$, $Gamma$, $v$, $v'$)$ to also operate over #llbca values.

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
      $#jend($cal(D)$, $Gamma$, $v_"lit"$, $v_"lit"$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Symbolic],
      $$,
      $#jend($cal(D)$, $Gamma$, $x$, $x$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Var],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$, $#avvar($a$, $v$)$,
        $#avvar($a$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-MutLoan],
      $#jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)
        quad forall i. #jend($cal(D)$, $Gamma$, $tau_f^i$, $tau_f'^i$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau'_f$, $(#ov($tau_f'^i$))$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-CyclicMutLoan],
      $#jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)
        quad forall i. #jend($cal(D)$, $Gamma$, $tau_f^i$, $tau_f'^i$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau'_f$, $(#ov($tau_f'^i$))$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-FakeMutableLoan],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avfml($alpha^?$, $v$)$,
        $#avfml($alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-SharedLoan],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$,
        $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-SharedBorrow],
      $#jend($cal(D)$, $Gamma$, $tau_0$, $tau'_0$)
        quad #jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $P$, $alpha_0$, $tau'_0$, $alpha^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-DeadSharedBorrow-None],
      $#jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdsb($alpha^?$, $tau$, $#pnone$)$,
        $#avdsb($alpha^?$, $tau'$, $#pnone$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-DeadSharedBorrow-Some],
      $#jend($cal(D)$, $Gamma$, $tau$, $tau'$)
        quad #jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdsb($alpha^?$, $tau$, $(#psome($v$))$)$,
        $#avdsb($alpha^?$, $tau'$, $(#psome($v'$))$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Box],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$, $#avbox($v$)$, $#avbox($v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-ReservedLoan],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$, $#avrl($ell$, $v$)$, $#avrl($ell$, $v'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-ReservedBorrow],
      $$,
      $#jend($cal(D)$, $Gamma$, $#avrb($ell$)$, $#avrb($ell$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Bottom-None],
      $#jcompat($cal(D)$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#avbot($#pnone$, $tau$)$,
        $#avbot($#pnone$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Bottom-Some],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$) quad #jcompat($cal(D)$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$, $#avbot($#psome($v$)$, $tau$)$,
        $#avbot($#psome($v'$)$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EndValue-Tuple],
      $forall i. quad #jend($cal(D)$, $Gamma$, $v_i$, $v'_i$)$,
      $#jend($cal(D)$, $Gamma$, $(#ov($v_i$))$, $(#ov($v'_i$))$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-MutBorrow],
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$)$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau'_p$, $v'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-DeadMutBorrow-None],
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$,
        $#avdmb($alpha^?$, $tau'_p$, $tau'_c$, $#pnone$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-DeadMutBorrow-Some],
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$)$,
        $#avdmb($alpha^?$, $tau'_p$, $tau'_c$, $(#psome($v'$))$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-CyclicMutBorrow],
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$, $v_c$, $v'_c$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$,
        $#avcmb($ell$, $alpha^?$, $tau'_p$, $tau'_c$, $v'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-VirtualMutLoan],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)$,
      $forall i. #jend($cal(D)$, $Gamma$, $tau_f^i$, $tau_f'^i$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avvml($alpha_0$, $alpha$, $v'$, $tau'_f$, $(#ov($tau_f'^i$))$)$)$,
    ) $),


    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-Adt],
      $forall i. quad alpha'^?_i =
        #kw("if") thin (Gamma tack.r #ldead($alpha^?_i$))
        thin #kw("then") thin emptyset
        thin #kw("else") thin alpha^?_i$,
      $forall j. quad #jend($cal(D)$, $Gamma$, $tau_j$, $rho_j$)$,
      $forall k. quad #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Gamma$, avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$),
        avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha'^?$)$, $#ov($rho$)$,
          $#ov($upsilon'$)$))$,
    ) $),),
  caption: [#llbca lifetime-ending rules],
)]

As in BC, the BC type carried by a bottom is only a memory-layout witness, so
the #box[EndValue-Bottom] rules may replace it by any compatible type rather
than preserving it, exactly as BC's #box[End-Bottom] does. Because
$#pnolft($Gamma$, $v$)$ holds before the lifetime-ending judgement is applied,
the judgement does not remove any remaining value-level loan or borrow
constructor. We lift it pointwise to environments using the same notation;
every value premise retains the supplied target $Gamma$.

*Definition (#llbca $#box[#raw("endable")]$):*
We mirror BC by traversing the values visible from BC while not entering
the sub-values that are hidden.
#[
  #show math.equation: set block(breakable: true)
$  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v_"lit"$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $x$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avvar($a$, $v$)$)
    &::= #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#ov($v$)$)
    &::= forall v_i in (#ov($v$)), #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v_i$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
    &::= ((#lkill($Gamma$, $Alpha$) tack.r #ldead($alpha^?$)) arrow.r.double
        #box[#phas_type($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$,
          $emptyset$, $v_c$, $tau_p$)]) \
    & quad and #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v_c$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)
    &::= #pendable($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$)
    &::= #pendable($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#platest($tau_f$, $tau_s$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
    &::= #pendable($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#platest($tau_f$, $tau_s$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    &::= #pendable($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#platest($tau_f$, $tau_s$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avfml($alpha^?$, $v$)$)
    &::= #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)
    &::= #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$)
    &::= #pendable($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avdsb($alpha^?$, $tau$, $#pnone$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avdsb($alpha^?$, $tau$, $(#psome($v$))$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avbox($v$)$)
    &::= #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avbot($#pnone$, $tau$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avrl($ell$, $v$)$)
    &::= #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avrb($ell$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)$)
    &::= #kw("if") thin #kw("cons") thin #kw("then") thin
        forall upsilon_k in (#ov($upsilon$)), thin
        #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon_k$) \
    & #hide($::=$) #kw("else") thin
        #pendable($cal(D)$, $Delta_"BC"$, $Gamma$, $Alpha$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)
$
]

When an ADT is folded ($#kw("cons") = #kw("false")$), its fields are absent
from the corresponding BC type and are not traversed. Instead, that folded BC
type must remain endable so endability can be transferred to its declared
field types.

For an #llbca environment, only the named bindings of the *current frame* are
checked (@sec-llbca-environments): endability is how the information BC's
endability gives about the BC environment is carried back to the #llbca one, so it
can only speak about what BC can see.

#grid(
  columns: (auto, auto, 1fr),
  column-gutter: 0.5em,
  [#pendableenv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Omega$)], [$::=$],
  [$forall #ebinding($x$, $v$) in #ecurframe($Omega$).#kw("bindings"),
    thin #pendablev($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$)$],
)

The main reorganization rules are:

The premise $forall (b, v) in Omega', thin #jallvalid($Gamma$, $v$)$ of
`Reorg-Subtype` states that subtyping must not introduce a dead lifetime.

For a function $sigma : #kw("Lifetime") arrow #kw("Lifetime")$, the notation
$sigma(Gamma)$ maps $sigma$ over the live and frozen lifetime sets and over
both endpoints of every constraint. The notation $sigma(v)$ recursively maps
every lifetime stored directly in an #llbca value and in its embedded BC
types. The notation $sigma(Omega)$ also maps the BC type annotation of each
typed binder (@sec-llbca-environments), while preserving binders, frames and loan
identifiers.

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
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Trans],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma_1$, $Omega_1$)
        quad #jreorg($cal(D)$, $Delta$, $Gamma_1$, $Omega_1$, $Gamma'$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      $forall (b, v) in Omega', thin #jallvalid($Gamma$, $v$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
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
    $ #nrule(
      name: [Reorg-SubstLifetimes],
      $sigma : #kw("Lifetime") arrow #kw("Lifetime")
        quad #kw("injective") thin sigma$,
      $forall alpha in Gamma.#kw("frozen"), thin sigma(alpha) = alpha$,
      $sigma(Gamma) = Gamma'
        quad sigma(Omega) = Omega'$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      $#pendablelifetimectx($Gamma$, $Alpha$)$,
      $#pendableenv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Omega$)$,
      $#jreorgend($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$, $Omega_e$)$,
      $#pnolft($#lkill($Gamma$, $Alpha$)$, $Omega_e$)
        quad #pclosedcycles($Omega_e$)
        quad #jend($cal(D)$, $#lkill($Gamma$, $Alpha$)$, $Omega_e$, $Omega'$)$,
      $Gamma' = #lkill($Gamma$, $Alpha$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $Gamma'$, $Omega'$)$,
    ) $),
    ),
    caption: [#llbca reorganization rules],
  )
]

We request that no cycles are left broken at the end of the reorganization phase through
the premise $#pclosedcycles($Omega_e$)$ of `Reorg-EndLifetimes`.

*Definition ($#box[#raw("closed_cycles")]$):*
$
  #pclosedcycles($Omega$) := forall pi_l thin #kw("vis") thin ell thin alpha^? thin tau_f thin tau_s. quad
    &#jread($Omega$, $pi_l$,
      $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$)
    arrow.r.double \
  &exists pi_b thin beta^? thin tau_p thin tau_c thin v_c. quad
    #jread($Omega$, $pi_b$, $#avcmb($ell$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)
    and pi_b pconcat [pcycle] prec.eq pi_l
$

That is, every cyclic mutable loan lies *inside* its matching cyclic mutable
borrow (that is, the cyclic mutable borrows and loans remaining in the environment
are truly necessary).

The auxiliary judgement
$#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$ ends individual
loans and borrows under $Gamma$.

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
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-Trans],
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega_1$)
        quad #jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-DeadMutableBorrow],
      $#jread($Omega$, $pi$,
          $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avdmb($emptyset$, $tau_p$, $tau_c$, $v^?$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-DeadSharedBorrow],
      $#jread($Omega$, $pi$,
          $#avdsb($alpha^?$, $tau$, $v^?$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avdsb($emptyset$, $tau$, $v^?$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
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
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Kill],
      $#jread($Omega$, $pi$,
          $#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
        quad Gamma tack.r #ldead($alpha_0$)$,
      $#jwrite($Omega$, $pi$,
        $#avdsb($emptyset$, $tau$, $#pnone$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedLoan],
      $#jread($Omega$, $pi$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#jwrite($Omega$, $pi$,
        $#avsl($#kw("vis")$, $ell$, $emptyset$, $v$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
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
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutableBorrow-Kill],
      $#jread($Omega$, $pi_b$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha_l$, $tau_f$, $tau_s$)$)
        quad #kw("disjoint") (pi_b, pi_l)$,
      $Gamma tack.r #ldead($alpha_0$)
        quad ((Gamma tack.r alpha_l) and alpha'_l = alpha_l
          or (Gamma tack.r #ldead($alpha_l$))
            and alpha'_l = emptyset)$,
      $#jtobc($v_c$, $tau_c$)
        quad #jwrite($Omega$, $pi_b$,
          $#avdmb($emptyset$, $tau_p$, $tau_c$, $#pnone$)$,
          $Omega'$)$,
      $#jread($Omega$, $pi_"src"$, $v_"src"$)
        quad #jouterloans($Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$,
          $Alpha_l$, $pi_l$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$,
        $Gamma$, $Alpha_l$, $#loansOf($Omega$)$, $v_c$,
        $tau_f :: tau_s$, $v_f$)$,
      $v'_f = #kw("if") thin #kw("vis") thin #kw("then")
        thin #avfml($alpha'_l$, $v_f$) thin #kw("else") thin v_f$,
      $#jwrite($Omega'$, $pi_l$, $v'_f$, $Omega''$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega''$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-VirtualMutLoan],
      $#jread($Omega$, $pi_l$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
        quad Gamma tack.r #ldead($alpha_0$)$,
      $((Gamma tack.r alpha) and alpha' = alpha
          or (Gamma tack.r #ldead($alpha$)) and alpha' = emptyset)$,
      $#jread($Omega$, $pi_"src"$, $v_"src"$)
        quad #jouterloans($Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$,
          $Alpha_l$, $pi_l$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$,
        $Gamma$, $Alpha_l$, $#loansOf($Omega$)$, $v$,
        $tau_f :: tau_s$, $v_f$)$,
      $#jwrite($Omega$, $pi_l$,
        $#avfml($alpha'$, $v_f$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-FakeMutableLoan],
      $#jread($Omega$, $pi$, $#avfml($alpha^?$, $v$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#jwrite($Omega$, $pi$, $#avfml($emptyset$, $v$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableBorrow-Keep],
      $#jread($Omega$, $pi$,
        $#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avcmb($ell$, $emptyset$, $tau_p$, $tau_c$, $v_c$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableLoan],
      $#jread($Omega$, $pi$,
        $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#jwrite($Omega$, $pi$,
        $#avcml($#kw("vis")$, $ell$, $emptyset$, $tau_f$, $tau_s$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutableBorrow-Cyclic],
      $#jread($Omega$, $pi_b$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$)$)
        quad #jread($Omega$, $pi_b pconcat [*] pconcat pi_l$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha_l$, $tau_f$, $tau_s$)$)$,
      $Gamma tack.r #ldead($alpha_0$)
        quad ((Gamma tack.r alpha_l) and alpha'_l = alpha_l
          or (Gamma tack.r #ldead($alpha_l$))
            and alpha'_l = emptyset)$,
      $#jwritety($v_c$, $pi_l$,
        $#avcml($#kw("vis")$, $ell$, $alpha'_l$, $tau_f$, $tau_s$)$, $v'_c$)$,
      $#jtobc($v'_c$, $tau_c$)
        quad #jwrite($Omega$, $pi_b$,
          $#avcmb($ell$, $emptyset$, $tau_p$, $tau_c$, $v'_c$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableBorrow],
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$)
        quad #kw("disjoint") (pi_b, pi_l)$,
      $#jwrite($Omega$, $pi_b$,
          $#avdmb($emptyset$, $tau_p$, $tau_c$, $#pnone$)$,
          $Omega'$)$,
      $#jread($Omega$, $pi_"src"$, $v_"src"$)
        quad #jouterloans($Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$,
          $Alpha_l$, $pi_l$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$,
        $Gamma$, $Alpha_l$, $#loansOf($Omega$)$, $v_c$,
        $tau_f :: tau_s$, $v_f$)$,
      $v'_f = #kw("if") thin #kw("vis") thin #kw("then")
        thin #avfml($alpha^?$, $v_f$) thin #kw("else") thin v_f$,
      $#jwrite($Omega'$, $pi_l$, $v'_f$, $Omega''$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega''$)$,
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

`ReorgEnd-MutableBorrow-Kill` gives back a fake mutable loan only when the loan it ends is
visible to BC (a hidden loan is absent from the BC view, while a fake loan is not).

Because we both have (recursive) ADTs and we allow moving values that contain loans,
we may have cycles in the borrow graph. This means it can happen that a mutable loan
lives _inside_ its corresponding mutable borrow. For this reason, ending mutable
borrows has two cases. Either the mutable borrow and its corresponding loan are
at disjoint paths, in which case we can apply `ReorgEnd-MutableBorrow-Kill` to
move the borrowed value back to its original place. Or the loan is inside the
borrow: we have a cycle, and we can't move the value back. When this happens,
we use `ReorgEnd-MutableBorrow-Cyclic` to introduce a pair cyclic ended mutable
borrow/cyclic ended mutable loan. It can happen that the cycle gets broken later:
for instance, ending a mutable borrow can move the ended cyclic mutable loan outside of
its borrow. When that happens, we use `ReorgEnd-CyclicMutableBorrow` to move the
value where it belongs, discarding the cycle altogether.

= Environment refinement <sec-llbca-refinement>

The judgement $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$
changes the representation of one binding or refines one shared-borrow view.
Its reflexive-transitive closure is
$#jrefinestar($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$.
Neither judgement changes the lifetime context, binders, their type annotations,
or frame markers. _Eval-Match-Adt_ uses this closure, then requires its final
conversion to be exactly the environment obtained by BC's constructor write
on the *original* conversion.

Refinement is *checked*: every generator checks the complete rebuilt binding.
Ordinary subtyping and valid lifetimes alone are insufficient. For example,
$#avsl($#lltrue$, $ell$, $emptyset$, $()$)$ may be subtyped to
$#avsl($#llfalse$, $ell$, $emptyset$, $()$)$ at enclosing index $emptyset$.
The target has valid lifetimes, but a hidden shared loan there has neither a
live subsuming loan nor a permissive enclosing context. The checks below
exclude that choice, without changing ordinary subtyping.

== Local consistency of a binding <sec-llbca-local-consistency>

Fix $cal(D)$ and $Delta$ throughout the definitions in this section. The following
are abbreviations for already defined judgements, not additional relations:
$
  B(tau) &::= #pwellformed($cal(D)$, $Delta_"BC"$, $tau$) \
  H_(Gamma, Alpha)(v, tau)
    &::= #phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $tau$) \
  F_(Gamma, Alpha, i)(v)
    &::= #jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $i$, $v$) \
  S_(Gamma, Alpha)(tau_f, tau_s)
    &::= #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau_s$).
$
$B$ is BC's recursive type well-formedness predicate, including the annotations
of bottoms. All sequence quantifiers below range over their valid indices;
the parameter $i$ of $F$ and of a #kw("Forget") constraint is instead a boolean
indirection flag.

We first define the stronger frozen predicates needed by a named-value
payload. For an optional lifetime,
$
  K_(Gamma)(alpha^?) ::= exists alpha, thin alpha^? = #psome($alpha$)
    and alpha in Gamma.#kw("frozen").
$
Thus $K_(Gamma)(emptyset)$ is false. The predicate $K^(B)_(Gamma)(tau)$ is defined
by structural recursion on a BC type: it requires $K_Gamma$ of every lifetime
slot of a mutable/shared borrow, mutable/shared loan or ADT header (folded
or constructor), and
recurses into every component type (both mutable-borrow views, box contents,
tuple components, ADT type arguments and constructor fields). Literal types
and type variables satisfy it unconditionally. A bottom $#tbot($tau$)$
satisfies it unconditionally: its layout annotation is not traversed.
This specifies all BC type forms.

The value predicate $#pvaluefrozen($Gamma$, $v$)$ is written $K^(V)_(Gamma)(v)$
in the following equations. It recurses through retained values as well as
BC-visible ones; as for $K^B$, a bottom's layout annotation is ignored.
$
  K^(V)_(Gamma)(v_"lit") &::= top \
  K^(V)_(Gamma)(#avvar($a$, $v$)) &::= K^(V)_(Gamma)(v) \
  K^(V)_(Gamma)((#ov($v$))) &::= forall i, thin K^(V)_(Gamma)(v_i) \
  K^(V)_(Gamma)(#avbox($v$)) &::= K^(V)_(Gamma)(v) \
  K^(V)_(Gamma)(#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$))
    &::= alpha_0 in Gamma.#kw("frozen") and alpha in Gamma.#kw("frozen") \
    &quad and K^(B)_(Gamma)(tau_f) and forall tau in tau_s, thin K^(B)_(Gamma)(tau) \
  K^(V)_(Gamma)(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$))
    &::= alpha_0 in Gamma.#kw("frozen") and K_(Gamma)(alpha^?)
      and K^(B)_(Gamma)(tau_p) and K^(V)_(Gamma)(v).
$
$
  K^(V)_(Gamma)(#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$))
    &::= K_(Gamma)(alpha^?) and K^(B)_(Gamma)(tau_p) and K^(B)_(Gamma)(tau_c) \
    &quad and (forall v, thin v^? = #psome($v$) ==> K^(V)_(Gamma)(v)) \
  K^(V)_(Gamma)(#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$))
    &::= bot \
  K^(V)_(Gamma)(#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v$))
    &::= K_(Gamma)(alpha^?) and K^(B)_(Gamma)(tau_p) and K^(B)_(Gamma)(tau_c)
      and K^(V)_(Gamma)(v) \
  K^(V)_(Gamma)(#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$))
    &::= alpha_0 in Gamma.#kw("frozen") and alpha in Gamma.#kw("frozen")
      and K^(V)_(Gamma)(v) \
    &quad and K^(B)_(Gamma)(tau_f) and forall tau in tau_s, thin K^(B)_(Gamma)(tau).
$
$
  K^(V)_(Gamma)(#avfml($alpha^?$, $v$))
    &::= K_(Gamma)(alpha^?) and K^(V)_(Gamma)(v) \
  K^(V)_(Gamma)(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$))
    &::= K_(Gamma)(alpha^?) and K^(V)_(Gamma)(v) \
  K^(V)_(Gamma)(#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$))
    &::= alpha_0 in Gamma.#kw("frozen") and K^(B)_(Gamma)(tau_0)
      and K_(Gamma)(alpha^?) and K^(B)_(Gamma)(tau) \
  K^(V)_(Gamma)(#avdsb($alpha^?$, $tau$, $v^?$))
    &::= K_(Gamma)(alpha^?) and K^(B)_(Gamma)(tau)
      and (forall v, thin v^? = #psome($v$) ==> K^(V)_(Gamma)(v)) \
  K^(V)_(Gamma)(#avadt($Tau$, $n^?$, $#kw("cons")$, $#ov($alpha^?$)$,
      $#ov($tau$)$, $#ov($v$)$))
    &::= (forall i, thin K_(Gamma)(alpha^?_i))
      and (forall j, thin K^(B)_(Gamma)(tau_j))
      and (forall k, thin K^(V)_(Gamma)(v_k)) \
  K^(V)_(Gamma)(#avbot($v^?$, $tau$))
    &::= forall v, thin v^? = #psome($v$) ==> K^(V)_(Gamma)(v).
$

In contrast, the *outer-frame* predicate permits empty optional lifetimes:
$
  #pfrozenlfts($Gamma$, $v$) ::=
    #jallvalid($Gamma_"fr"$, $v$).
$
Here $Gamma_"fr"$ is the well-formed frozen context:
$
  Gamma_"fr".#kw("live") &::= Gamma.#kw("frozen") \
  Gamma_"fr".#kw("frozen") &::= Gamma.#kw("frozen") \
  Gamma_"fr".#kw("constraints") &::=
    {alpha <= beta | alpha in Gamma.#kw("frozen")
      and beta in Gamma.#kw("frozen") and #jlftle($Gamma$, $alpha$, $beta$)}.
$
It retains every derivable ordering between concrete frozen endpoints,
not only stored constraints.

The local-consistency predicate $W_(Gamma, Alpha, d)(v)$ has parameters
$cal(D), Delta, Gamma, Alpha, d, v$, with $cal(D), Delta$ suppressed as above
and $d$ a boolean. At a binding root the mode is *strict*, $d = #llfalse$.
The mode only permits an otherwise-unjustified hidden dead shared loan; it
does not waive the other local checks. A named payload, a retained dead-borrow
payload or a retained cyclic-borrow payload explicitly switches to permissive
mode in the equations below.

$
  W_(Gamma, Alpha, d)(v_"lit") &::= top \
  W_(Gamma, Alpha, d)((#ov($v$)))
    &::= forall i, thin W_(Gamma, Alpha, d)(v_i) \
  W_(Gamma, Alpha, d)(#avbox($v$)) &::= W_(Gamma, Alpha, d)(v) \
  W_(Gamma, Alpha, d)(#avvar($a$, $v$))
    &::= exists tau, thin Delta[a] = tau and W_(Gamma, Alpha, #lltrue)(v) \
    &quad and H_(Gamma, Alpha)(v, tau) and K^(V)_(Gamma)(v) and B(tau) \
    &quad and (forall i, thin #jtyforget($Delta$, $a$, $i$)
      ==> F_(Gamma, emptyset, i)(v)).
$
$
  W_(Gamma, Alpha, d)(#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$))
    &::= (Gamma tack.r alpha_0 <= alpha)
      and (not #kw("vis") ==> Gamma tack.r #ldead($alpha$)) \
    &quad and S_(Gamma, Alpha)(tau_f, tau_s)
      and B(tau_f) and forall tau in tau_s, thin B(tau) \
  W_(Gamma, Alpha, d)(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$))
    &::= (Gamma tack.r alpha^? <= alpha_0)
      and (cal(D) tack.r v ~ tau_p) \
    &quad and W_(Gamma, emptyset, d)(v) and B(tau_p).
$
$
  W_(Gamma, Alpha, d)(#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$))
    &::= (cal(D) tack.r tau_p ~ tau_c) and (Gamma tack.r #ldead($alpha^?$))
      and B(tau_p) and B(tau_c) \
  W_(Gamma, Alpha, d)(#avdmb($alpha^?$, $tau_p$, $tau_c$, $#psome($v$)$))
    &::= (cal(D) tack.r tau_p ~ tau_c) and (Gamma tack.r #ldead($alpha^?$)) \
    &quad and H_(Gamma, Alpha)(v, #tmutb($alpha^?$, $tau_p$, $tau_c$))
      and F_(Gamma, Alpha, #llfalse)(v) \
    &quad and W_(Gamma, Alpha, #lltrue)(v) and B(tau_p) and B(tau_c).
$
$
  W_(Gamma, Alpha, d)(#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$))
    &::= (not #kw("vis") ==> Gamma tack.r #ldead($alpha^?$))
      and S_(Gamma, Alpha)(tau_f, tau_s) \
    &quad and B(tau_f) and forall tau in tau_s, thin B(tau) \
  W_(Gamma, Alpha, d)(#avcmb($ell$, $alpha^?$, $tau_p$, $tau_c$, $v$))
    &::= (cal(D) tack.r tau_p ~ tau_c) and (Gamma tack.r #ldead($alpha^?$)) \
    &quad and H_(Gamma, emptyset)(v, tau_c)
      and W_(Gamma, emptyset, #lltrue)(v) and B(tau_p) and B(tau_c).
$
$
  W_(Gamma, Alpha, d)(#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$))
    &::= W_(Gamma, Alpha, d)(v) and (Gamma tack.r alpha_0 <= alpha) \
    &quad and H_(Gamma."kill"(alpha_0), Alpha)(v, tau_f)
      and S_(Gamma, Alpha)(tau_f, tau_s) \
    &quad and F_(Gamma, emptyset, #lltrue)(v)
      and B(tau_f) and forall tau in tau_s, thin B(tau) \
  W_(Gamma, Alpha, d)(#avfml($alpha^?$, $v$)) &::= W_(Gamma, Alpha, d)(v).
$
$
  W_(Gamma, Alpha, d)(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$))
    &::= (not #kw("vis") ==> \
    &quad ((d = #lltrue and (Gamma tack.r #ldead($alpha^?$))) \
    &quad or exists gamma^? in Alpha, thin
        (Gamma tack.r alpha^? <= gamma^?) and not (Gamma tack.r #ldead($gamma^?$)))) \
    &quad and W_(Gamma,
      (#kw("if") #kw("vis") #kw("then") Alpha union {alpha^?} #kw("else") Alpha), d)(v) \
  W_(Gamma, Alpha, d)(#avsb($ell$, $P$, $alpha_0$, $tau_0$, $alpha^?$, $tau$))
    &::= (Gamma tack.r alpha^? <= alpha_0)
      and #jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau_0$, $tau$) \
    &quad and B(tau_0) and B(tau).
$
$
  W_(Gamma, Alpha, d)(#avdsb($alpha^?$, $tau$, $#pnone$))
    &::= (Gamma tack.r #ldead($alpha^?$)) and B(tau) \
  W_(Gamma, Alpha, d)(#avdsb($alpha^?$, $tau$, $#psome($v$)$))
    &::= (Gamma tack.r #ldead($alpha^?$))
      and (cal(D) tack.r v ~ #tshrb($alpha^?$, $tau$)) \
    &quad and F_(Gamma, Alpha, #llfalse)(v)
      and W_(Gamma, Alpha, #lltrue)(v) and B(tau) \
  W_(Gamma, Alpha, d)(#avbot($#pnone$, $tau$)) &::= B(tau) \
  W_(Gamma, Alpha, d)(#avbot($#psome($v$)$, $tau$))
    &::= F_(Gamma, Alpha, #llfalse)(v) and (cal(D) tack.r v ~ tau) \
    &quad and W_(Gamma, Alpha, d)(v) and B(tau).
$
$
  W_(Gamma, Alpha, d)(#avadt($Tau$, $n^?$, $#kw("cons")$,
      $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($v$)$))
    &::= B(#tadt($Tau$, $#ov($alpha^?$)$, $#ov($tau$)$))
      and (forall k, thin W_(Gamma, Alpha, d)(v_k)) \
    &quad and exists T_d c, thin #dlookup($cal(D)$, $Tau$) = T_d
      and n^? = #psome($c$) \
    &quad and #ov($alpha^?$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length") \
    &quad and #ov($tau$).#kw("length") = #dfield($T_d$, "typeVars").#kw("length") \
    &quad and c < #dfield($T_d$, "constructors").#kw("length") \
    &quad and #kw("let") thin tau_f = #dfieldtypes($T_d$, $c$, $#ov($alpha^?$)$, $#ov($tau$)$)
        thin #kw("in") \
    &quad #ov($v$).#kw("length") = tau_f.#kw("length")
      and (forall k, thin cal(D) tack.r v_k ~ tau_(f)[k]) \
    &quad and (not #kw("cons") ==> forall k, thin H_(Gamma, Alpha)(v_k, tau_(f)[k])).
$
These equations define $W$ and $K^V$ on the BC-supported value forms.
The remaining grammar forms (reserved loans, reserved borrows and symbolic
values) do not satisfy these predicates. They have no additional refinement
generators. Neither predicate contains an environment lookup: in particular,
the consistency of a retained CMB with its matching CML is an environment
obligation, not a hidden conjunct of $W$.

== Source contracts and the replacement check <sec-llbca-refinement-check>

The following predicates have parameters $cal(D), Delta, Gamma, Omega, v$.
The environment $Omega$ is the *source* environment, even though $v$ will be
the rebuilt target binding. Physical reads enumerate all borrows nested in $v$,
including borrows hidden by retained-value wrappers.
$
  M_(Omega)(v) ::= forall Pi ell alpha_(b 0) alpha_b^? tau_p v_c, thin \
    #jreadty($v$, $Pi$, $#avmb($ell$, $alpha_(b 0)$, $alpha_b^?$, $tau_p$, $v_c$)$)
      ==> \
    exists pi_l #kw("vis") alpha_(l 0) alpha_l tau_f tau_s, thin \
    #jread($Omega$, $pi_l$,
      $#avml($#kw("vis")$, $ell$, $alpha_(l 0)$, $alpha_l$, $tau_f$, $tau_s$)$)
      and alpha_(l 0) = alpha_(b 0) \
    and #jsubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $emptyset$, $tau_p$, $tau_f$).
$
$
  Q_(Omega)(v) ::= forall Pi ell P_b alpha_0 tau_0 alpha^? tau, thin \
    #jreadty($v$, $Pi$, $#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
      ==> \
    exists pi_l pi_a #kw("vis") beta^? v_l v_a, thin \
    #jread($Omega$, $pi_l$, $#avsl($#kw("vis")$, $ell$, $beta^?$, $v_l$)$)
      and (Gamma tack.r alpha_0 <= beta^?) \
    and #jplaceval($Gamma$, $Omega$, $pi_l pconcat [ploan]$, $v_l$, $P_b$,
      $#kderef($alpha_0$)$, $v_a$, $pi_a$) \
    and #jshared_type($cal(D)$, $Delta$, $Gamma$, $v_a$, $tau_0$).
$
In particular, $Q_Omega$ requires a *finite* projection-evaluation derivation
at the borrow's initial capability; merely choosing a smaller initial type
does not establish this premise. The matching shared loan may be visible or
hidden. $M_Omega$ and $Q_Omega$ do not assert that the target environment is
well formed.

The binding index $i$ counts bindings, ignoring frame markers. Its source binder
and value are obtained from $Omega."bindings"[i]$. The complete replacement
check is:
$
  #pcheckbinding($cal(D)$, $Delta$, $Gamma$, $Omega$, $i$, $v'$) ::= \
    exists b v, thin Omega."bindings"[i] = (b, v) \
    and W_(Gamma, emptyset, #llfalse)(v')
      and #jallvalid($Gamma$, $v'$)
      and M_(Omega)(v') and Q_(Omega)(v') \
    and (b.#kw("binder") = #kw("anon") ==> F_(Gamma, emptyset, #llfalse)(v')) \
    and (i >= #ecurframe($Omega$).#kw("bindings").#kw("length")
      ==> #pfrozenlfts($Gamma$, $v'$)).
$
Here $b.#kw("binder") = #kw("anon")$ means that $b$ is an anonymous typed
binder $\_ : tau_b$, rather than a named binder $x : tau_b$.
An out-of-range source index fails this check. The write in each rule below
replaces just that binding's value, retaining its binder and annotation.
Consequently the frozen binder annotation of an outer-frame binding is
unchanged. The check uses $W$ at strict root mode, but preserves its explicit
permissive subcontexts. In particular, replacing an initial view beneath a
named-value wrapper must still satisfy that wrapper's $K^V$ obligation.
There is no guessed positional frozen guard.

== Cyclic representation and target pairs <sec-llbca-cyclic-refinement>

A cyclic preparation can jointly expose retained constructors, refine the
stored future views of cyclic mutable loans, and lower supported shared-borrow
current views. It is not ordinary subtyping of a retained value.
Define the pure structural relation
$#pcyclicrepr($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$ as follows.
Fix $cal(D), Delta, Gamma$ and abbreviate this relation by $C(v, v')$.
Its list and optional-value lifts, with the same fixed contexts, are
$#pcyclicreprlist($cal(D)$, $Delta$, $Gamma$, $#ov($v$)$, $#ov($v'$)$)$
and $#pcyclicrepropt($cal(D)$, $Delta$, $Gamma$, $v^?$, $v'^?$)$;
write them $C_("list")$ and $C_("opt")$ below:
$
  C_("list")([], []) &::= top \
  C_("list")(v :: #ov($w$), v' :: #ov($w'$))
    &::= C(v, v') and C_("list")(#ov($w$), #ov($w'$)) \
  C_("list")(#ov($v$), #ov($v'$)) &::= bot quad "otherwise" \
  C_("opt")(#pnone, #pnone) &::= top \
  C_("opt")(#psome($v$), #psome($v'$)) &::= C(v, v') \
  C_("opt")(v^?, v'^?) &::= bot quad "otherwise".
$
The following table gives the metadata-preserving cases of $C$. A row means
that $C$ of its source and target is exactly its condition. Repeated
metavariables in the two columns must be equal, including complete stored BC
types and future lists; they are not related by subtyping. The literals
$v_"lit"$ in the first row are the same literal, including its literal type.

#[
  #show figure: set block(breakable: true)
  #figure(
    table(
      columns: (auto, auto, auto),
      align: center,
      inset: 4pt,
      table.header([Source], [Target], [Condition]),
      $v_"lit"$, $v_"lit"$, $top$,
      $#avvar($a$, $v$)$, $#avvar($a$, $v'$)$, $C(v, v')$,
      $(#ov($v$))$, $(#ov($v'$))$, $C_("list")(#ov($v$), #ov($v'$))$,
      $#avbox($v$)$, $#avbox($v'$)$, $C(v, v')$,
      $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
      $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$, $top$,
      $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$)$,
      $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v'$)$, $C(v, v')$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$,
      $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v'^?$)$, $C_("opt")(v^?, v'^?)$,
      $#avcmb($ell$, $beta^?$, $tau_p$, $tau_c$, $v$)$,
      $#avcmb($ell$, $beta^?$, $tau_p$, $tau_c$, $v'$)$, $C(v, v')$,
      $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
      $#avvml($alpha_0$, $alpha$, $v'$, $tau_f$, $tau_s$)$, $C(v, v')$,
      $#avfml($alpha^?$, $v$)$,
      $#avfml($alpha^?$, $v'$)$, $C(v, v')$,
      $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$,
      $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v'$)$, $C(v, v')$,
      $#avdsb($alpha^?$, $tau$, $v^?$)$,
      $#avdsb($alpha^?$, $tau$, $v'^?$)$, $C_("opt")(v^?, v'^?)$,
      $#avbot($v^?$, $tau$)$,
      $#avbot($v'^?$, $tau$)$, $C_("opt")(v^?, v'^?)$,
    ),
    caption: [Metadata-preserving cyclic representation cases],
  ) <fig-llbca-cyclic-representation>
]

There are exactly three metadata exceptions. For boolean flags $q, q'$:
$
  C(&#avadt($Tau$, $n^?$, $q$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($v$)$), \
    &#avadt($Tau$, $n^?$, $q'$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($v'$)$))
    ::= \
    & (q' = q or (q = #llfalse and q' = #lltrue))
      and C_("list")(#ov($v$), #ov($v'$)).
$
$
  C(&#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$), \
    &#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau'_f$, $tau'_s$))
    ::= \
    & #jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau'_f$, $tau_f$)
      and tau'_s.#kw("length") = tau_s.#kw("length") \
    & and forall i < tau_s.#kw("length"), thin
      #jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau'_s[i]$, $tau_s[i]$).
$
$
  C(&#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau$), \
    &#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau'$))
    ::= #jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau'$, $tau$).
$
The shared borrow's initial view and both lifetime fields remain unchanged.
The complete target binding check below additionally requires
$#jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau_0$, $tau'$)$ through $W$,
including when the borrow lies in a retained payload. Thus current lowering
must be supported by the initial view; an initial preparation step may be
needed first. An empty current lifetime stays empty: changing the stored type
does not revive a borrow.

For every other source/target pair, $C(v, v') ::= bot$. In particular, this
includes different value constructors, unequal fixed metadata, a changed
literal, a mismatched list/option shape, and either value being symbolic or
a reserved loan/borrow. These last grammar forms already fail $W$ and gain no
operational support here.

Thus all runtime constructor indices, pointer identifiers, runtime lifetime
slots, ADT lifetime/type arguments, and ordinary mutable/virtual-loan future
annotations are unchanged. CMB promise/current types and SB initial views are
unchanged. Only CML future views and SB current BC types may shared-refine.
The CML suffix is refined pointwise, preserving its length and order; entries
are neither inserted, deleted nor reordered. The old base is not inserted into
the suffix. Ordinary mutable and virtual mutable loan histories remain
identical, as specified by the metadata-preserving table.
Recursion visits box contents, tuple/ADT fields
(including folded fields), mutable-borrow contents, named/VML/FML/SL payloads,
retained CMB/DMB/DSB payloads, and retained bottoms. It follows no pointers,
allocates or deletes nothing, and never ends a lifetime. The complete-binding
check still constrains every such context; structural recursion alone does not
license an unchecked change under a named or retained wrapper.

The additional cyclic check has parameters $cal(D), Delta, Gamma, v'$ and
*no environment parameter*. All its reads and its retained payload are in the
same complete *target* binding:
$
  #pcyclicpairs($cal(D)$, $Delta$, $Gamma$, $v'$) ::= \
    forall Pi_l #kw("vis") ell alpha^? tau_f tau_s, thin \
    #jreadty($v'$, $Pi_l$,
      $#avcml($#kw("vis")$, $ell$, $alpha^?$, $tau_f$, $tau_s$)$)
      ==> \
    exists Pi_b beta^? tau_p tau_c v_c, thin \
    #jreadty($v'$, $Pi_b$, $#avcmb($ell$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)
      and #phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v_c$, $tau_f$).
$
This checks *every* target CML, including ones in nested retained structures,
against its target base and target retained payload at index $emptyset$.
It is precisely the cyclic base/retained-value typing obligation, not a
well-formedness assertion about an output environment. Unlike the mutable
and shared contracts in #kw("check_binding"), it does not consult source
$Omega$.

A separate reverse CMB-to-CML guard is redundant under the source simulation
invariant. Its reverse cyclic contract supplies each source CMB's partner;
#kw("closed_cycles") and uniqueness of mutable/cyclic borrows put that partner
inside this CMB in the same binding. Structural preservation keeps both
physical paths and identifiers. Applying the target check at the preserved
CML finds the very same target CMB by preserved uniqueness, yielding the
reverse typing obligation too. These source facts are existing invariant
fields, not new premises or a strengthened invariant.

The strict target $W$ in #kw("check_binding") separately checks the *new
ordinary future chain*
$#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau'_f$, $tau'_s$)$
at every target CML's actual enclosing index $Alpha$. That index is computed
by $W$'s recursion from the complete binding: visible shared loans insert
their lifetime, hidden ones do not, and mutable-borrow and retained-CMB
contents reset it to $emptyset$. The existing permissive subcontexts remain
as defined in @sec-llbca-local-consistency. No index is guessed or enlarged.
The same check enforces retained CMB typing at its *unchanged current type*,
in addition to the new-base typing above. It also enforces all other local
field/payload contracts, type well-formedness, lifetime validity, source
mutable/shared links, named-payload freezing, anonymous droppability and
outer-frame freezing. Neither the shared base bound nor the pointwise shared
suffix bounds imply validity of the new ordinary chain; that check is
independent and mandatory. No ordinary $tau'_f <= tau_f$ premise is imposed.

== Refinement generators <sec-llbca-refinement-generators>

There are four atomic generators: complete-binding ordinary retargeting,
initial-view refinement, current-view refinement, and joint cyclic
representation refinement. The same reflexive-transitive closure admits all
four; the two statement-level match rules are unchanged.

The dedicated _Refine-Current_ rule uses a restricted physical spine. The predicate
$R_(Gamma)(v, Pi, w)$ is defined by the following disjoint cases and a fallback:
$
  R_(Gamma)(v, [], w) &::= v = w \
  R_(Gamma)(#avbox($v$), * :: Pi, w) &::= R_(Gamma)(v, Pi, w) \
  R_(Gamma)(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$), * :: Pi, w)
    &::= R_(Gamma)(v, Pi, w) \
  R_(Gamma)(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$), #ploan :: Pi, w)
    &::= R_(Gamma)(v, Pi, w) \
  R_(Gamma)(#avfml($alpha^?$, $v$), #ploan :: Pi, w)
    &::= (Gamma tack.r #ldead($alpha^?$)) and R_(Gamma)(v, Pi, w) \
  R_(Gamma)((#ov($v$)), .f :: Pi, w)
    &::= f < #ov($v$).#kw("length") and R_(Gamma)(v_f, Pi, w) \
  R_(Gamma)(#avadt($Tau$, $n^?$, $#lltrue$, $#ov($alpha^?$)$,
      $#ov($tau$)$, $#ov($v$)$), .f :: Pi, w)
    &::= f < #ov($v$).#kw("length") and R_(Gamma)(v_f, Pi, w) \
  R_(Gamma)(v, Pi, w) &::= bot quad "otherwise".
$
There is no spine step into a shared borrow: the update stops at its stored
type. Nor is there a step into an opaque variable, a folded ADT field, a VML
payload or a retained CMB/DMB/DSB payload. Initial-only refinement instead uses
the existing physical read/write rules, including their retained-value paths;
it changes no BC conversion there.
_Refine-Cyclic_ can instead lower supported SB current views inside retained
payloads through $C$, subject to the complete target binding and cyclic-pair
checks. It does not use this restricted spine.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 1,
      row-gutter: 1.5em,
      $ #nrule(
        name: [Refine-Physical],
        $#elookup($Omega$, $i$) = v
          quad #jsubv($cal(D)$, $Delta$, $Gamma$, $emptyset$,
            $#loansOf($Omega$)$, $v$, $v'$)$,
        $#pcheckbinding($cal(D)$, $Delta$, $Gamma$, $Omega$, $i$, $v'$)
          quad #jwrite($Omega$, $#tpath($i$, $#pempty$)$, $v'$, $Omega'$)$,
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      ) $,
      $ #nrule(
        name: [Refine-Initial],
        $#elookup($Omega$, $i$) = v
          quad #jreadty($v$, $Pi$,
            $#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)$,
        $#jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau'_0$, $tau_0$)
          quad #jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau'_0$, $tau$)$,
        $#jwritety($v$, $Pi$,
            $#avsb($ell$, $P_b$, $alpha_0$, $tau'_0$, $alpha^?$, $tau$)$, $v'$)
          quad #pcheckbinding($cal(D)$, $Delta$, $Gamma$, $Omega$, $i$, $v'$)$,
        $#jwrite($Omega$, $#tpath($i$, $#pempty$)$, $v'$, $Omega'$)$,
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      ) $,
      $ #nrule(
        name: [Refine-Current],
        $#elookup($Omega$, $i$) = v
          quad R_(Gamma)(v, Pi,
            #avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau$))
          quad alpha^? != emptyset$,
        $#jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau_0$, $tau'$)
          quad #jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau'$, $tau$)$,
        $#jwritety($v$, $Pi$,
            $#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau'$)$, $v'$)
          quad #pcheckbinding($cal(D)$, $Delta$, $Gamma$, $Omega$, $i$, $v'$)$,
        $#jwrite($Omega$, $#tpath($i$, $#pempty$)$, $v'$, $Omega'$)$,
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      ) $,
      $ #nrule(
        name: [Refine-Cyclic],
        $#elookup($Omega$, $i$) = v
          quad #pcyclicrepr($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
        $#pcheckbinding($cal(D)$, $Delta$, $Gamma$, $Omega$, $i$, $v'$)
          quad #pcyclicpairs($cal(D)$, $Delta$, $Gamma$, $v'$)$,
        $#jwrite($Omega$, $#tpath($i$, $#pempty$)$, $v'$, $Omega'$)$,
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      ) $,
      $ #nrule(
        name: [Refine-Refl],
        $$,
        $#jrefinestar($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega$)$,
      ) $,
      $ #nrule(
        name: [Refine-Step],
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $Omega_1$)
          quad #jrefinestar($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $Omega_2$)$,
        $#jrefinestar($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $Omega_2$)$,
      ) $,
    ),
    caption: [Checked #llbca environment refinement],
  ) <fig-llbca-refinement>
]

In _Refine-Initial_, the $Q_(Omega)(v')$ conjunct of the replacement check,
instantiated at the written borrow, is the actual matching-loan obligation:
the *source* loan and source projection evaluation must support $tau'_0$.
It is not replaced by either shared-subtyping bound. Factoring this obligation
into the whole-binding check also checks every other borrow in the rebuilt
binding. The $W$ and validity conjuncts check the new initial/current BC types,
and the whole-binding frozen checks cover both outer frames and named
payloads. These type-validity and frozen premises need not be duplicated
at the leaf.

_Refine-Physical_ uses ordinary subtyping of a *complete binding*, starting at
$Alpha = emptyset$ and $Lambda = #loansOf($Omega$)$.
Its recursive subtyping derivation computes the enclosing *target*-side
shared-loan index and the sibling freshness sets. It can expose an actual ADT
constructor, adjust its fields and admissible header arguments, remove dead
SL/FML wrappers, or hide a subsumed live shared loan. Hiding retains the live
loan's identifier and payload. Fresh wrappers are only those already allowed
by ordinary subtyping. No refinement rule deletes an arbitrary live loan or
invents a new constructor index. Ordinary subtyping still has no congruence
under an opaque variable or a retained cyclic-borrow payload; the separate
_Refine-Cyclic_ relation can rebuild these payloads under its explicit checks.

_Refine-Initial_ preserves the current view, both lifetime fields, identifier
and stored projections. _Refine-Current_ preserves the initial view and these
other fields. Neither follows the borrow's pointer to replace its referent:
only the selected SB's annotations change. If that SB is physically nested
inside a loan, the enclosing payload is rebuilt as part of the binding.
Their separate steps allow preparing a nested borrow before refining a view
that depends on it. The current-view backward bound expresses genuine shared
refinement, rather than arbitrary replacement of a type.

_Refine-Cyclic_ jointly changes a complete binding, avoiding a required
intermediate state whose new CML base is unsupported by its still-folded
retained payload or unrefined shared-borrow current views. The target cyclic
check must hold after all such changes; local consistency alone does not
establish the new-base contract.
Old shared observations remain available: for each selected old base or
suffix member, choose its corresponding new member. BC's
_SharedSubtype-MutableLoan_ and shared transitivity recover the old observation
from that member's shared lower bound. This argument uses well-formed target
types and declarations and is distinct from the checked ordinary new chain.
_SharedSubtype-SharedBorrow_ continues to read the unchanged initial view
when a shared borrow's current type is lowered.

The latest future is the last new suffix entry, or $tau'_f$ if the suffix is
empty. Thus the CML's *own* BC conversion may change in either case.
When all changes are inside a CMB's conversion-invisible retained payload
and its promise/current types are unchanged, the complete BC image can
nevertheless stay identical. _Refine-Cyclic_ also allows constructor exposure
and supported shared-current refinement outside hidden payloads, so it is
*not* universally BC-invisible.
_Eval-Match-Adt_'s final environment-conversion equality still determines
the exact permitted observed effect of the whole refinement sequence.

== Coverage examples and proof obligations <sec-llbca-refinement-obligations>

The following traces illustrate the checks; they do not establish the general
existence theorem. Take $Delta$ empty and distinct identifiers $ell_0, ell_1$
where both are used. All displayed bindings are named, so the anonymous-binding
check is vacuous; no trace changes an outer frame or introduces a fresh loan.

- *Phantom header.* Let $T$ have one nullary constructor and a covariant
  lifetime parameter, and take these two current-frame bindings:
  $
    #kw("loan") &|-> #avsl($#lltrue$, $ell$, $a$,
      $(#avadt($T$, $#psome($0$)$, $#llfalse$, $[emptyset]$, $[]$, $[]$))$) \
    #kw("borrow") &|-> #avsb($ell$, $[]$, $a$,
      $#tadt($T$, $[a]$, $[]$)$, $a$, $#tadt($T$, $[a]$, $[]$)$).
  $
  With $a$ live, matching $#kw("*borrow")$ first refines the
  borrow's initial view to $#tcons($T$, $0$, $[a]$, $[]$, $[]$)$, then its
  current view to the same type. Shared typing validates the compatible
  header against the actual loan. The physical lifetime $emptyset$ is never
  changed to $a$.
- *Subsumed field loan.* Let $T$ have one constructor with a unit field,
  and let $a$ be live. In a named current-frame binding, the complete value
  $
    #avsl($#lltrue$, $ell_0$, $a$,
      $(#avadt($T$, $#psome($0$)$, $#llfalse$, $[]$, $[]$,
        $[#avsl($#lltrue$, $ell_1$, $a$, $()$)]$))$)
  $
  is physically refined to the same outer loan containing
  $
    #avadt($T$, $#psome($0$)$, $#lltrue$, $[]$, $[]$,
      $[#avsl($#llfalse$, $ell_1$, $a$, $()$)]$).
  $
  The derived index is ${a}$, not $emptyset$. Local consistency justifies the
  hidden field loan by the live outer loan; both identifiers remain. The
  constructor's BC field is exactly unit.
- *Nested shared borrows.* Let $T$ have two nullary constructors, $a$ be live,
  and all three bindings below be named and in the current frame:
  $
    #kw("data") &|-> #avsl($#lltrue$, $ell_0$, $a$,
      $(#avadt($T$, $#psome($0$)$, $#llfalse$, $[]$, $[]$, $[]$))$) \
    #kw("inner") &|-> #avsl($#lltrue$, $ell_1$, $a$,
      $(#avsb($ell_0$, $[]$, $a$, $#tadt($T$, $[]$, $[]$)$,
        $a$, $#tadt($T$, $[]$, $[]$)$))$) \
    #kw("outer") &|-> #avsb($ell_1$, $[]$, $a$,
      $#tshrb($a$, $#tadt($T$, $[]$, $[]$)$)$,
      $a$, $#tshrb($a$, $#tadt($T$, $[]$, $[]$)$)$).
  $
  For a match on $#kw("**outer")$, refine the inner borrow's initial view
  from $#tadt($T$, $[]$, $[]$)$ to $#tcons($T$, $0$, $[]$, $[]$, $[]$)$,
  leaving its current view unchanged. Then refine the outer initial view
  from $#tshrb($a$, $#tadt($T$, $[]$, $[]$)$)$ to
  $#tshrb($a$, $#tcons($T$, $0$, $[]$, $[]$, $[]$)$)$, supported by
  the inner borrow's new initial view. Finally refine the outer current view
  to that same shared constructor type. Only this last step changes BC's
  environment. The physical data and the inner current view remain unchanged.
- *A constructor field through a closed cyclic pair.* Let $T$ have no
  parameters and constructors $C_0(#tbox($#tadt($T$, $[]$, $[]$)$))$ and
  $C_1()$, and let $a$ be live. The two base types used below are
  $
    tau_f &:= #tshrl($a$, $#tadt($T$, $[]$, $[]$)$) \
    tau'_f &:= #tshrl($a$,
      $#tcons($T$, $0$, $[]$, $[]$, $[#tbox($#tadt($T$, $[]$, $[]$)$)]$)$).
  $
  Start with these named current-frame bindings:
  $
    #kw("cycle") &|-> #avcmb($ell_0$, $emptyset$, $tau_f$, $tau_f$,
      $(#avsl($#lltrue$, $ell_1$, $a$,
        $(#avadt($T$, $#psome($0$)$, $#llfalse$, $[]$, $[]$,
          $[#avbox($(#avcml($#lltrue$, $ell_0$, $emptyset$, $tau_f$, $[]$))$)]$))$))$) \
    #kw("borrow") &|-> #avsb($ell_1$, $[]$, $a$,
      $#tcons($T$, $0$, $[]$, $[]$, $[#tbox($#tadt($T$, $[]$, $[]$)$)]$)$,
      $a$, $#tcons($T$, $0$, $[]$, $[]$, $[#tbox($#tadt($T$, $[]$, $[]$)$)]$)$).
  $
  Matching $#kw("*((*borrow).0)")$ reaches the folded constructor $0$:
  the field's CML leads back to its matching CMB's retained payload.
  The first three refinement generators cannot prepare the deeper stored
  constructor view: ordinary subtyping fixes that CMB payload, it contains
  no SB whose initial view could change, and the current-view spine does
  not enter it. This obstruction holds even with the full invariant and
  counted acyclicity and yields a statement-level counterexample for the
  three-generator system. Ending the cycle at the same lifetime context
  does not help: the cyclic loan and borrow are not disjoint.

  One _Refine-Cyclic_ step leaves #kw("borrow") unchanged and replaces only
  the complete #kw("cycle") binding by
  $
    #avcmb($ell_0$, $emptyset$, $tau_f$, $tau_f$,
      $(#avsl($#lltrue$, $ell_1$, $a$,
        $(#avadt($T$, $#psome($0$)$, $#lltrue$, $[]$, $[]$,
          $[#avbox($(#avcml($#lltrue$, $ell_0$, $emptyset$, $tau'_f$, $[]$))$)]$))$))$).
  $
  The CML base is replaced and the retained ADT flag is exposed *jointly*;
  its suffix stays empty. The actual constructor remains $0$ and every
  identifier, lifetime slot, header argument and CMB view is unchanged.
  The new base shared-subtypes the old base. The empty new ordinary chain
  is valid. At the field's enclosing index ${a}$, the dead mutable-loan
  wrapper and subsumed shared-loan wrapper can be removed and the
  constructor folded, giving the boxed field its declared type
  $#tbox($#tadt($T$, $[]$, $[]$)$)$.
  The displayed target retained SL payload $v'_c$ satisfies *both*
  $#phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v'_c$, $tau'_f$)$
  and $#phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v'_c$, $tau_f$)$.
  The former discharges #kw("cyclic_pairs"). The latter is the unchanged
  CMB-current obligation in #kw("check_binding"). Changing the CML annotation
  alone while leaving the retained constructor folded would not supply
  this new-base typing.

  This replacement-only poststate has a fully proved concrete witness with
  the full invariant, the complete binding check, the same loan identifiers
  and every counted dependency edge unchanged. Its CML-local BC image
  *changes*, but its *whole-environment* BC image is identical because the
  enclosing CMB hides the retained payload. This is concrete feasibility,
  not a general preservation theorem for _Refine-Cyclic_.
  The prepared payload now supports the deeper shared view
  $#tcons($T$, $0$, $[]$, $[]$,
    $[#tbox($#tcons($T$, $0$, $[]$, $[]$,
      $[#tbox($#tadt($T$, $[]$, $[]$)$)]$)$)]$)$.
  Refine #kw("borrow")'s initial view to that type, then its current view
  to the same type. These two steps use the existing source-loan and
  shared-bound checks. Only the last step changes the environment's BC
  image, exactly as BC's original deeper constructor write requires.

- *Nonempty future chains.* In the same boxed cycle, take base
  $#tshrl($a$, $#tcons($T$, $0$, $[]$, $[]$,
    $[#tbox($#tadt($T$, $[]$, $[]$)$)]$)$)$
  and singleton suffix $[#tshrl($a$, $#tadt($T$, $[]$, $[]$)$)]$.
  This suffix would keep the CML's latest
  ordinary view folded even if its base were refined further. The complete
  retained payload must still type at the new base, so base-only changes
  cannot support arbitrarily deep observations in that state.
  The pointwise rule may instead refine both the base and the singleton
  suffix entry to
  $
    #tshrl($a$, $#tcons($T$, $0$, $[]$, $[]$,
      $[#tbox($#tcons($T$, $0$, $[]$, $[]$,
        $[#tbox($#tadt($T$, $[]$, $[]$)$)]$)$)]$)$).
  $
  The two equal new entries form an ordinary chain by reflexivity.
  Each still needs its shared lower bound against the corresponding old
  entry, and the retained-payload and complete-binding checks remain
  mandatory. Pointwise shared lowering alone does not prove ordinary-chain
  validity. The guarded boxed self-cycle has a concrete construction at
  every finite observation depth; this is not a completeness claim for
  arbitrary retained graphs.

*Proof obligations.* For the enlarged relation, every permitted refinement, not just a selected good
witness, must preserve the full simulation invariant and counted
borrow-dependency acyclicity. This includes transporting the source contracts
to the target environment, preserving cyclic containment and frozen payload
contracts, and establishing closure preservation. Separately, an exact BC
ADT-match write must admit a finite refinement sequence with the prescribed
final conversion. General finite preparation through nested shared borrows
and cyclic constructor fields is still an existence obligation. In particular,
the new structural relation must transport physical reads, shared observations
and source place evaluations, and the target cyclic check must recover both
cyclic typing directions. None of these general claims is asserted
as a proved theorem here, and neither the invariant nor the public
statement/block simulation postconditions is weakened.

= Indexed view-update helper <sec-llbca-view-update>

_Eval-Match-Adt_ (@fig-llbca-statement-eval) refines the *view* we have of an ADT,
and is the only rule of either system that writes through a place taken at
capability #kimmut. Place evaluation is the wrong tool for that write: on
dereferencing a shared borrow it jumps to the matching shared loan
(@fig-llbca-place-eval, _PlaceProj-Deref-SharedBorrow_), whereas BC's own
_PlaceProj-Deref-SharedBorrow_ stays *inside* the borrow and BC's
_Write-SharedBorrow_ rewrites the type it stores.

The following indexed judgements are retained as *internal shape and
conversion helpers*. _Eval-Match-Adt_ no longer uses their environment-level
conclusion as a premise: it uses checked environment refinement
(@sec-llbca-refinement). A helper derivation alone does not justify a refinement
step or establish preservation of the invariant. In particular, its shared
leaf does not supply the source-loan support and complete-binding checks
required by _Refine-Initial_ and _Refine-Current_. Those steps may require
earlier refinements of other borrows.

The value judgement $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
  $v$, $P$, $tau_n$, $v'$)$
mirrors $#jplaceval($Gamma$, $Omega$, $pi$, $v$, $P$, $k$, $w$, $pi'$)$ at
$k = #kimmut$ and *rebuilds* the value instead of returning the one it reaches:
while it has not dereferenced a shared borrow it updates the #llbca value, and
on dereferencing one it updates the BC *type* the borrow stores --- which is
exactly what BC sees. Its input is the constructor view $tau_n$; a concrete
replacement is chosen only at the physical leaf.
_UpdateView-Base_ requires ordinary value subtyping
$#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$
and exact conversion $#jtobc($v'$, $tau_n$)$.
_UpdateView-Deref-SharedBorrow_ instead writes $tau_n$ into the stored view,
without changing the loan's value. The statement rule still relates its
original accessed concrete value to $tau_n$ by shared typing, not by exact
conversion.

The enclosing shared-loan index $Alpha$ is derived by the descent, not chosen
arbitrarily. _UpdateView-Place_ starts at $emptyset$ for the binding.
_UpdateView-Enter-SharedLoan_ adds the lifetime of a visible shared loan and
leaves $Alpha$ unchanged for a hidden one.
_UpdateView-Deref-MutableBorrow_ resets it to $emptyset$, as
_Subtype-MutableBorrow_ does; boxes, tuple and constructor fields, and fake
mutable loans preserve it. A shared-borrow dereference finishes the update
at the stored view, so it has no recursive physical descent.
The freshness index $Lambda$ starts at $#loansOf($Omega$)$ and is preserved
throughout the descent.

Using the enclosing index is essential when refining a folded ADT inside a
shared loan: a live loan in a field may be hidden by _Subtype-SharedLoan_
because it is subsumed by the enclosing loan. Widening the isolated ADT at
$emptyset$ would lose precisely that justification.

This distinction matters even for an ADT with no fields: a shared view may use
a different phantom lifetime argument from the concrete value, because
_SharedSubtype-Adt_ and _SharedSubtype-Cons_ require compatible rather than
subtyped headers. A physical replacement must still have exactly the BC type
being written.

The descent rebuilds every enclosing node. Since BC's _Eval-Match-Adt_ reads
exactly a folded ADT, any visible loan on the route has already been entered
by place evaluation and must be preserved by this helper's write. No
loan-dropping rule is needed *in this descent*. _Refine-Physical_ separately
admits ordinary normalization within a complete binding.
_UpdateView-Place_ performs the helper's single environment write at the
binding itself.

The two premises $#jplacetyg($Gamma$, $tau$, $P$, $#kimmut$, $\_$, $Pi$)$ and
$#jwritety($tau$, $Pi$, $tau_n$, $tau'$)$ of _UpdateView-Deref-SharedBorrow_ are
*BC's* projection-evaluation and path-write judgements, on types.

The shared leaf of this helper refines both stored views at once: the
*current* view $tau$, which is what
$#jtobc($#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
  $#tshrb($alpha^?$, $tau$)$)$ shows BC, and the *initial* view $tau_0$, which
BC never sees. The local-consistency and source-link requirements
(@sec-llbca-local-consistency and @sec-llbca-refinement-check) tie it to the
shared loan and require
$#jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau_0$, $tau$)$.
The refined initial view must moreover be a *shared subtype* of the one it
replaces, $#jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau'_0$, $tau_0$)$ ---
shared subtyping, since that is the relation everything around a shared borrow
is stated with --- so that the update may only *refine* the view, never rewrite
it arbitrarily. It also keeps that obligation alive: shared subtyping is
transitive, so a value that shared-subtypes $tau'_0$ still
shared-subtypes $tau_0$. What it does *not* do is re-establish the environment
obligation, namely that the value the borrow's projection $P_b$ reaches in the
matching loan shared-subtypes the *stored* view: transitivity composes only
upwards, so $tau'_0$ must be *chosen* to satisfy it. And the
refined pair must itself satisfy the relation
well-formedness asks of a shared borrow,
$#jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau'_0$, $tau'$)$: it does *not*
follow from the first, which relates $tau'_0$ to $tau_0$ and says nothing about
$tau'$.

In this helper, only the *current* view is computed: $tau'$ is $tau$ with $tau_n$ written at the
position $P$ reaches, because that is what BC does and the conversion must
match it exactly. The *initial* view $tau'_0$ is left free, constrained only by
those two conditions --- writing $tau_n$ into $tau_0$ as well would be both
arbitrary and too strong, since $tau_0$ may be folded where $tau$ is not, and
then $P$ would not even reach a position in it.
Refining only $tau$ may break that: unfolding on the right is granted by
_SharedSubtype-Adt-Struct_ alone, which applies only to a type with a single
constructor --- so for every type a #kw("match") is worth writing, a
$tau_0$ still folded at that position could not be related to the refined
$tau$. The initial view is not required to admit the same projection evaluation
as the current view.

Only a shared borrow needs that stored-view treatment. The omitted helper
clauses below describe the *BC-visible spine*, before the helper stops at
a shared borrow's stored type. They are not a completeness argument for
environment refinement: concrete place evaluation can follow a shared
borrow into a retained cyclic structure that BC does not physically see.
_Refine-Cyclic_ supplies joint representation changes there without adding
new clauses to this indexed helper.

- a *mutable loan* and a *virtual mutable loan* store their current lifetime as
  a plain $alpha$ rather than an $alpha^?$, and every lifetime an #llbca value
  stores is valid, so that lifetime is live. A *visible* one converts to
  $#tmutl($alpha$, $tau$)$, which is not a folded ADT and which BC traverses
  only by _PlaceProj-Enter-MutableLoan_, requiring it dead. A *hidden* one
  would show BC its future view directly, an arbitrary type BC could project
  into --- but well-formedness lets a mutable loan be hidden only while that
  same lifetime is dead, so a hidden one cannot exist here at all;
- a *dead mutable borrow*, a *dead shared borrow* and a *cyclic mutable borrow*
  have, by well-formedness, a dead lifetime, and, by validity, a valid one ---
  hence $emptyset$ in a well-formed lifetime context.
  BC's $#tmutb($alpha^?$, $tau_p$, $tau_c$)$ and
  $#tshrb($alpha^?$, $tau$)$ are traversed by consuming a $*$, and both
  _PlaceProj-Deref-MutableBorrow_ and _PlaceProj-Deref-SharedBorrow_ demand a
  non-empty lifetime, so BC cannot dereference any of them;
- a *folded* ADT $#avadt($Tau$, $n^?$, $#llfalse$, $#ov($alpha^?$)$,
  $#ov($tau$)$, $#ov($upsilon$)$)$ does hold field values, but converts to
  $#tadt($Tau$, $#ov($alpha^?$)$, $#ov($tau$)$)$, and BC's only field rule,
  _PlaceProj-Field-Cons_, demands a constructor application --- which is why
  _UpdateView-Field-Adt_ is restricted to $#lltrue$;
- a *virtual bottom* $#avbot($v$, $tau$)$ converts to $#tbot($tau$)$, and a real
  bottom to $#tbot($tau$)$ likewise, which BC cannot project into and which is
  not a folded ADT. A named value $a : v$ converts to the opaque type variable
  $a$, which BC likewise cannot project into or use as the exact ADT view;
- a *cyclic mutable loan* never appears in the whole-environment BC view:
  $#pclosedcycles($Omega$)$ (@sec-llbca-reorganizations) puts every $#kw("CML")$
  strictly inside its matching $#kw("CMB")$, and _ToBc-CyclicMutBorrow_ discards
  that borrow's retained value. Nevertheless, concrete
  _PlaceProj-Deref-SharedBorrow_ and _PlaceProj-CyclicMutableLoan_ can reach
  such retained values without a physical CMB-entry step. The cyclic-field
  example in @sec-llbca-refinement-obligations needs precisely this
  distinction; invisibility does not make the retained typing obligations
  or their preparation unnecessary.

$
  #pissharedloan($#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$) &::= top \
  #pissharedloan($v$) &::= bot quad "otherwise" \
  #pisfakemutloan($#avfml($alpha^?$, $v$)$) &::= top \
  #pisfakemutloan($v$) &::= bot quad "otherwise."
$

_UpdateView-Base_ carries the side condition that $v$ is neither a shared loan
nor a fake mutable loan: those two are the only forms the $#kw("Enter")$ rules
traverse without consuming a projection, so without it the update could stop
*on top of* a loan that place evaluation enters, and replace it by a value that
is not one.

#[
  #show figure: set block(breakable: true)
#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [UpdateView-Place],
      $#ecurfindpos($Omega$, $x$) = i quad #elookup($Omega$, $i$) = v$,
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#loansOf($Omega$)$,
        $v$, $P$, $tau_n$, $v'$)
        quad #jwrite($Omega$, $#tpath($i$, $#pempty$)$, $v'$, $Omega'$)$,
      $#jupdateviewp($cal(D)$, $Delta$, $Gamma$, $Omega$, $(x, P)$, $tau_n$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [UpdateView-Base],
      $not #pissharedloan($v$) and not #pisfakemutloan($v$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)
        quad #jtobc($v'$, $tau_n$)$,
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $v$, $#pempty$, $tau_n$, $v'$)$,
    ) $,
    $ #nrule(
      name: [UpdateView-Deref-SharedBorrow],
      $alpha^? != emptyset$,
      $#jplacetyg($Gamma$, $tau$, $P$, $#kimmut$, $\_$, $Pi$)
        quad #jwritety($tau$, $Pi$, $tau_n$, $tau'$)$,
      $#jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau'_0$, $tau_0$)
        quad #jssubtype($cal(D)$, $Delta_"BC"$, $Gamma$, $tau'_0$, $tau'$)$,
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $(#avsb($ell$, $P_b$, $alpha_0$, $tau_0$, $alpha^?$, $tau$))$,
        $* :: P$, $tau_n$,
        $(#avsb($ell$, $P_b$, $alpha_0$, $tau'_0$, $alpha^?$, $tau'$))$)$,
    ) $,
    $ #nrule(
      name: [UpdateView-Deref-Box],
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $P$, $tau_n$, $v'$)$,
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $(#avbox($v$))$, $* :: P$, $tau_n$,
        $(#avbox($v'$))$)$,
    ) $,
    $ #nrule(
      name: [UpdateView-Deref-MutableBorrow],
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $emptyset$, $Lambda$,
        $v_c$, $P$, $tau_n$, $v'_c$)$,
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$))$,
        $* :: P$, $tau_n$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_p$, $v'_c$))$)$,
    ) $,
    $ #nrule(
      name: [UpdateView-Enter-SharedLoan],
      $#jupdateview($cal(D)$, $Delta$, $Gamma$,
        $(#kw("if") #kw("vis") #kw("then") Alpha union {alpha^?} #kw("else") Alpha)$,
        $Lambda$, $v$, $P$, $tau_n$, $v'$)$,
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$))$, $P$, $tau_n$,
        $(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v'$))$)$,
    ) $,
    $ #nrule(
      name: [UpdateView-Enter-FakeMutableLoan],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $P$, $tau_n$, $v'$)$,
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $(#avfml($alpha^?$, $v$))$,
        $P$, $tau_n$, $(#avfml($alpha^?$, $v'$))$)$,
    ) $,
    $ #nrule(
      name: [UpdateView-Field-Tuple],
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v_i$, $P$, $tau_n$, $v'$)$,
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $(#ov($v$))$, $.i :: P$, $tau_n$,
        $(v_0, ..., v', ..., v_m)$)$,
    ) $,
    $ #nrule(
      name: [UpdateView-Field-Adt],
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $upsilon_f$, $P$, $tau_n$, $upsilon'$)$,
      $#jupdateview($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $(#avadt($Tau$, $n^?$, $#lltrue$, $#ov($alpha^?$)$, $#ov($tau$)$,
          $#ov($upsilon$)$))$,
        $.f :: P$, $tau_n$,
        $(#avadt($Tau$, $n^?$, $#lltrue$, $#ov($alpha^?$)$, $#ov($tau$)$,
          $(upsilon_0, ..., upsilon', ..., upsilon_m)$))$)$,
    ) $,
  ),
  caption: [#llbca view update rules],
) <fig-llbca-view-update>
]

= Statement evaluation <sec-llbca-statements>

As in BC, we only manipulate well-formed lifetime contexts.
A context $Gamma$ is well-formed if, for concrete $alpha$ and $beta$:
$
  &Gamma.#kw("frozen") subset.eq Gamma.#kw("live") \
  &forall (alpha <= beta) in Gamma.#kw("constraints"), thin
      alpha in Gamma.#kw("live") and beta in Gamma.#kw("live").
$

Results $r$ are those of BC. Statement and block evaluation are
indexed by a fuel $n$, and produce a single outcome:

$
  o ::=& &"               "& "outcome" \
    & #oabort && "the program aborted" \
    & #ooutoffuel && "the fuel index was exhausted" \
    & #ostate($r$, $Gamma$, $Omega$) && "control given back with " r \
$

$
  #oisunit($o$) &::= exists Gamma Omega, thin o = #ostate($#runit$, $Gamma$, $Omega$) \
  #oisabort($o$) &::= o = #oabort \
  #oisoutoffuel($o$) &::= o = #ooutoffuel
$

$
  #olift($#oabort$) &::= #oabort \
  #olift($#ooutoffuel$) &::= #ooutoffuel \
  #olift($#ostate($#rreturn$, $Gamma$, $Omega$)$)
    &::= #ostate($#rreturn$, $Gamma$, $Omega$) \
  #olift($#ostate($#rbreak($0$)$, $Gamma$, $Omega$)$)
    &::= #ostate($#runit$, $Gamma$, $Omega$) \
  #olift($#ostate($#rbreak($(n + 1)$)$, $Gamma$, $Omega$)$)
    &::= #ostate($#rbreak($n$)$, $Gamma$, $Omega$) \
  #olift($#ostate($#rcontinue($(n + 1)$)$, $Gamma$, $Omega$)$)
    &::= #ostate($#rcontinue($n$)$, $Gamma$, $Omega$)
$

$
  #lfreezeall($Gamma$) ::= {#kw("live") = Gamma.#kw("live"), thin
    #kw("frozen") = Gamma.#kw("live") union Gamma.#kw("frozen"), thin
    #kw("constraints") = Gamma.#kw("constraints")}
$

$
  #epopframe($#bnil$) &::= #bnil \
  #epopframe($(#eframe, Omega)$) &::= Omega \
  #epopframe($(#ebinding($b$, $v$), Omega)$)
    &::= #ebinding($\_ : b.#kw("type")$, $v$), #epopframe($Omega$)
$

$
  #denvcall($f_d$, $sigma$, $#ov($v$)$) ::=
    & #ov($x_#kw("local") : #tsubst($sigma$, $tau_#kw("local")$)
        |-> #avbot($#pnone$, $#tsubst($sigma$, $tau_#kw("local")$)$)$), \
    & #ov($x_#kw("arg") : #tsubst($sigma$, $tau_#kw("arg")$) |-> v$), \
    & #xout : #tsubst($sigma$, $#dfield($f_d$, "output")$)
        |-> #avbot($#pnone$,
          $#tsubst($sigma$, $#dfield($f_d$, "output")$)$)
$

Writing $#plfts($x$)$ for the set of lifetimes occurring in the type, the value
or the environment $x$:

$
  #psubstfresh($sigma$, $f_d$, $Gamma$, $#ov($alpha$)$, $#ov($tau$)$, $Omega$) ::=
    & (forall beta beta' in.not #dfield($f_d$, "lifetimes"), thin
      sigma(beta) = sigma(beta') arrow.r.double beta = beta') and \
    & (forall beta in.not #dfield($f_d$, "lifetimes"), thin
      not (#jlftlive($Gamma$, $sigma(beta)$))
      and sigma(beta) in.not #ov($alpha$) \
    & quad and (forall j, thin sigma(beta) in.not #plfts($tau_j$))
      and sigma(beta) in.not #plfts($Omega$))
$

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Abort],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$, $#eabort$,
        $#oabort$)$,
    ) $,
    $ #nrule(
      name: [Eval-Nop],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$, $#enop$,
        $#ostate($#runit$, $Gamma$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Return],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$, $#ereturn$,
        $#ostate($#rreturn$, $Gamma$, $Omega$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Break],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$, $#ebreak($m$)$,
        $#ostate($#rbreak($m$)$, $Gamma$, $Omega$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Continue],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#econtinue($m$)$,
        $#ostate($#rcontinue($m$)$, $Gamma$, $Omega$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Assign],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$, $v_"rv"$, $Omega_1$)
        quad #jplaceg($Gamma$, $Omega_1$, $p$, $#kmut$,
          $v_"dest"$, $pi_"dest"$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $v_"dest"$)
        quad #jtobc($v_"dest"$, $tau_"dest"$)
        quad #jcompat($cal(D)$, $v_"rv"$, $v_"dest"$)$,
      $#jwrite($Omega_1$, $pi_"dest"$, $v_"rv"$, $Omega_2$)
        quad Omega' = #epushanon($Omega_2$, $tau_"dest"$, $v_"dest"$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eassign($p$, $r v$)$, $#ostate($#runit$, $Gamma$, $Omega'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Free],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#avbox($v$)$, $pi$)
        quad #jtobc($v$, $tau$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $v$)
        quad #jcompat($cal(D)$, $tau_b$, $#tbox($tau$)$)$,
      $#jwrite($Omega$, $pi$, $#avbot($#pnone$, $tau_b$)$, $Omega_1$)
        quad Omega' = #epushanon($Omega_1$, $tau$, $v$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$, $#efree($p$)$,
        $#ostate($#runit$, $Gamma$, $Omega'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Branch],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$,
        $#avlit($l i t_i$)$, $Omega'$)
        quad #jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega'$, $n$,
          $b_i$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eswitch($o p$, $| #ov($l i t_i arrow.r b$)$,
          $(| \_ arrow.r b_"other")^?$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$,
        $#avlit($l i t$)$, $Omega'$)
        quad forall i, thin l i t_i != l i t$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega'$, $n$,
        $b_"other"$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eswitch($o p$, $| #ov($l i t_i arrow.r b$)$,
          $| \_ arrow.r b_"other"$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Match-Cons],
      $#jplaceg($Gamma$, $#envtobc($Omega$)$, $p$, $#kimmut$,
        tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$), $pi$)
        quad n_l = n$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $m$, $b_l$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $m$,
        $#ematch($p$, $| #ov($#dcons($Tau$, $n_k$) arrow.r b_k$)$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Match-Adt],
      $#jplaceg($Gamma$, $#envtobc($Omega$)$, $p$, $#kimmut$,
        $#tadt($Tau$, $#ov($alpha^?$)$, $#ov($tau$)$)$, $pi_"BC"$)$,
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        avadt($Tau$, $(#psome($c$))$, $#kw("cons")$, $#ov($alpha_0^?$)$,
          $#ov($tau_0$)$, $#ov($v$)$), $pi$)
        quad #dlookup($cal(D)$, $Tau$) = T_d
        quad n_l = c$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $(#psome($c$))$, $#kw("cons")$, $#ov($alpha_0^?$)$,
          $#ov($tau_0$)$, $#ov($v$)$),
        tcons($Tau$, $c$, $#ov($alpha^?$)$, $#ov($tau$)$,
          $(#dfieldtypes($T_d$, $c$, $#ov($alpha^?$)$, $#ov($tau$)$))$))$,
      $#jwrite($#envtobc($Omega$)$, $pi_"BC"$,
        tcons($Tau$, $c$, $#ov($alpha^?$)$, $#ov($tau$)$,
          $(#dfieldtypes($T_d$, $c$, $#ov($alpha^?$)$, $#ov($tau$)$))$), $Omega_("BC", l)$)$,
      $#jrefinestar($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega_l$)
        quad #envtobc($Omega_l$) = Omega_("BC", l)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega_l$, $n$, $b_l$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#ematch($p$, $| #ov($#dcons($Tau$, $n_k$) arrow.r b_k$)$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Loop-OutOfFuel],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $0$, $#eloop($b$)$,
        $#ooutoffuel$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Loop-Continue],
      $#jlftctxle($Gamma$, $Gamma_1$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega_1$)$,
      $#jallvalid($Gamma_1$, $Omega_1$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_1$, $n$, $b$,
        $#ostate($#rcontinue($0$)$, $Gamma'$, $Omega'$)$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma'$, $Omega'$, $n$, $#eloop($b$)$,
        $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n + 1$,
        $#eloop($b$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Loop-Exit],
      $#jlftctxle($Gamma$, $Gamma_1$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega_1$)$,
      $#jallvalid($Gamma_1$, $Omega_1$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_1$, $n$, $b$, $o$)
        quad #olift($o$) = o'$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n + 1$,
        $#eloop($b$)$, $o'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Call-OutOfFuel],
      $$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $0$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$,
        $#ooutoffuel$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Call-Body-Return],
      $#dlookup($cal(D)$, $f$) = f_d
        quad #ov($alpha$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $m = #ov($o p$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")
        quad forall i, thin sigma(#dat($f_d$, "lifetimes", $i$)) = alpha_i
        quad forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) = tau_j$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma$, $Omega_k$,
          $o p_k$, $v_k$, $Omega_(k+1)$)
        quad #psubstfresh($sigma$, $f_d$, $Gamma$, $#ov($alpha$)$, $#ov($tau$)$,
          $Omega_m$)$,
      $Gamma_1 = #lfreezeall($Gamma$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma_1$,
          $(#denvcall($f_d$, $sigma$, $#ov($v$)$), #eframe, Omega_m)$, $Omega_e$)
        quad Omega_e = Omega_c, #eframe, Omega_m$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_e$, $n$,
        $#tsubst($sigma$, $#dfield($f_d$, "body")$)$,
        $#ostate($#rreturn$, $Gamma'$, $Omega'_1$)$)
        quad #jlftctxle($Gamma'$, $Gamma_1$)$,
      $#jplaceg($Gamma'$, $Omega'_1$, $#xout$, $#kmut$, $v_o$, $pi_o$)
        quad #jsubv($cal(D)$, $Delta$, $Gamma'$, $emptyset$,
          $#loansOf($Omega'_1$)$, $v_o$, $v_"out"$)
        quad #jwrite($Omega'_1$, $pi_o$, $v_"out"$, $Omega'_2$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma'$, $Omega'_2$, $#emove($#xout$)$,
        $v_"out"$, $Omega'_3$)$,
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_3$)$),
        thin #jforgetv($cal(D)$, $Delta$, $Gamma'$, $emptyset$,
          $#kw("false")$, $v$)$,
      $Omega'_4 = #epopframe($Omega'_3$)
        quad #jplaceg($Gamma$, $Omega'_4$, $p$, $#kmut$,
          $v_"dest"$, $pi_"dest"$)
        quad #jtobc($v_"dest"$, $tau_"dest"$)
        quad #jcompat($cal(D)$, $v_"out"$, $v_"dest"$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$,
          $v_"dest"$)$,
      $#jwrite($Omega'_4$, $pi_"dest"$, $v_"out"$, $Omega'_5$)
        quad Omega'' = #epushanon($Omega'_5$, $tau_"dest"$, $v_"dest"$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $n + 1$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$,
        $#ostate($#runit$, $Gamma$, $Omega''$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Call-Body-Stop],
      $#dlookup($cal(D)$, $f$) = f_d
        quad #ov($alpha$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $m = #ov($o p$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")
        quad forall i, thin sigma(#dat($f_d$, "lifetimes", $i$)) = alpha_i
        quad forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) = tau_j$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma$, $Omega_k$,
          $o p_k$, $v_k$, $Omega_(k+1)$)
        quad #psubstfresh($sigma$, $f_d$, $Gamma$, $#ov($alpha$)$, $#ov($tau$)$,
          $Omega_m$)$,
      $Gamma_1 = #lfreezeall($Gamma$)
        quad #jsubenv($cal(D)$, $Delta$, $Gamma_1$,
          $(#denvcall($f_d$, $sigma$, $#ov($v$)$), #eframe, Omega_m)$, $Omega_e$)
        quad Omega_e = Omega_c, #eframe, Omega_m$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma_1$, $Omega_e$, $n$,
        $#tsubst($sigma$, $#dfield($f_d$, "body")$)$, $o$)
        quad #oisabort($o$) or #oisoutoffuel($o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $n + 1$,
        $#ecall($p$, $f$, $#ov($alpha$)$, $#ov($tau$)$, $#ov($o p$)$)$, $o$)$,
    ) $),
  ),
  caption: [#llbca statement evaluation rules],
) <fig-llbca-statement-eval>

#figure(
  grid(
    columns: 1,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Eval-Block-Empty],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$, $#bnil$,
        $#ostate($#runit$, $Gamma'$, $Omega'$)$)$,
    ) $,
    $ #nrule(
      name: [Eval-Block-Seq-Continue],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma'$, $Omega'$, $n$, $s$,
        $#ostate($#runit$, $Gamma''$, $Omega''$)$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma''$, $Omega''$, $n$, $b$, $o$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#bcons($s$, $b$)$, $o$)$,
    ) $,
    $ #nrule(
      name: [Eval-Block-Seq-Exit],
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma'$, $Omega'$, $n$, $s$, $o$)
        quad not #oisunit($o$)$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#bcons($s$, $b$)$, $o$)$,
    ) $,
  ),
  caption: [#llbca block evaluation rules],
) <fig-llbca-block-eval>
