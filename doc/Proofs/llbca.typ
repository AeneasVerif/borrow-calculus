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
    & #avlit($(s, #kw("vis"))^?$, $v_"lit"$) && "literal with an optional symbolic id" \
    & #avvar($a$, $v$) && "opaque type variable" \
    & (#ov($v$)) && "tuple" \
    & #avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$) && "mutable loan" \
    & #avmb($ell$, $alpha_0$, $alpha^?$, $tau_("promise",0)$, $tau_"promise"$, $v_"cur"$) && "mutable borrow" \
    & #avdmb($alpha^?$, $tau_"promise"$, $tau_"cur"$, $v^?$) && "dead mutable borrow" \
    & #avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$) && "cyclic mutable loan" \
    & #avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_"promise"$, $tau_"cur"$, $v_"cur"$) && "cyclic mutable borrow" \
    & #avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$) && "\"virtual\" mutable loan" \
    & #avfml($alpha^?$, $v$) && "fake mutable loan" \
    & #avsl($#kw("vis")$, $ell$, $alpha^?$, $v$) && "shared loan" \
    & #avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$) && "shared borrow" \
    & #avdsb($alpha^?$, $tau$, $v^?$) && "dead shared borrow" \
    & #avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$) && "reserved borrow" \
    & #avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)
      && "activated reserved-borrow" \
    & #avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$) && "cyclic reserved borrow" \
    & #avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$) && "reserved loan" \
    & #avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)
      && "activated reserved-loan" \
    & #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)
      && "cyclic reserved loan" \
    & #avbox($v$) && "box" \
    & #avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$) && "ADT (or constructor application)" \
    & #avbot($v^?$, $tau$) && "bottom (with an optional value)" \
    & #avite($s$, $b$, $v$, $tau$) && "conditional value" \
$

$
  v_"lit" ::= (#kw("transparent"), l i t) \
  l i t ::= #lltrue | #llfalse | n_(sans("u32")) | n_(sans("i32")) | ...
$

where $ell$ is a unique loan identifier, $alpha_0, alpha$ are lifetimes, and
$alpha^? ::= alpha | emptyset$ is an optional lifetime. Both VML lifetime
fields are concrete lifetimes.

Here $l i t$ is a concrete literal and $#kw("transparent")$ is a boolean:
BC sees the singleton $l i t$ when it is true, and the ordinary scalar type
$tau_(l i t)$ otherwise. The optional pair $(s, #kw("vis"))^?$ stores an identity $s$:
$#kw("vis")$ controls whether we toBC should retain it.
In $#avite($s$, $b$, $v$, $tau$)$, $b$ records
which conditional branch contains the actual value $v$; $tau$ is the other
branch's BC type. We overload $#symbof($v$)$ to collect symbolic identifiers
in #llbca values. We show an excerpt of the rules here:
$
  #symbof($#avlit($#pnone$, $v_"lit"$)$) &::= emptyset \
  #symbof($#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$) &::= {s} \
  #symbof($#avite($s$, $b$, $v$, $tau$)$)
    &::= {s} union #symbof($v$) union #symbof($tau$).
$
The operation otherwise recurses structurally, taking unions over lists and
optional values. It ignores bottom type annotations and unfolded-constructor
type arguments, but still visits their concrete payloads.

An ADT value #avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$) carries:
- $Tau$: the type identifier, and $n$: the constructor index;
- $#kw("cons")$: a boolean recording whether the value must be seen in BC as a
  folded ADT or as an unfolded constructor application;
- $#ov($alpha^?$)^? ::= #pnone | #psome($#ov($alpha^?$)$)$: an optional list of optional lifetime arguments;
- $#ov($tau$)$: type arguments, used only for layout when $#kw("cons")$ is true;
- $#ov($upsilon$)$: the field values.

Mutable and virtual mutable loans store a base future type followed by the
successive future-type snapshots produced by subtyping. The snapshots form a
subtype sequence:
$
  #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $[]$) &::= top \
  #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau' :: tau_s$)
    &::= (cal(D), #tobc($Delta$), Gamma, Alpha tack.r tau subtype tau')
      and #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau'$, $tau_s$).
$
The most up-to-date future view is
$#platest($tau_f$, $tau_s$)$. Since $tau_f :: tau_s$ is nonempty, this operation
is total. Sequence extension uses prefix inclusion, written
$#pprefix($tau_s$, $tau'_s$)$.
Shared borrows point to a uniquely identified shared loan.
In a mutable loan, $alpha_0$ is the immutable initial lifetime agreed with
the matching mutable borrow, while $alpha$ is the current loan lifetime.
The type $tau_f$ is the base future type and $tau_s$ records every subsequent
future-type view. A mutable borrow stores the same $alpha_0$ and an optional
current observer lifetime $alpha^?$. Its field $tau_(p,0)$ (resp. $tau_(f,0)$
for reserved borrows) records the promise (resp. future type) at creation and is
unchanged by subtyping. Well-formed values satisfy $tau_p <= tau_(p,0)$
(resp. $tau_f <= tau_(f,0)$).

Reserved loans have a component that behaves like a mutable borrow, and a
component that behaves like a mutable loan: they thus use similar ingredients
(initial lifetimes, current lifetimes, shared views).

In mutable loans, the boolean $#kw("vis")$ records whether the loan is *visible*:
a visible loan converts to BC as a mutable loan, while
a hidden one converts to its future view alone (@sec-llbca-to-bc).
We need this in the reorganization phase, when ending lifetimes: we may need
to reflect on the BC side that a loan is going to end, before the concrete loan
has actually ended. We request all hidden mutable loans to be for a dead
lifetime, so that such hidden loans can only temporarily be used during a
reorganization phase.

In RL, $#kw("res")$ controls the BC view: if `true` the BC view is the reserved
loan, while if `false` the BC view is the mutable loan. We need this because
of subtyping: if the current lifetime is dead, BC sees a mutable loan, while
in fact the borrow hasn't been activated, meaning #llbca retains a reserved loan.
The $#kw("vis")$ boolean is similar, and controls the BC view of the mutable loan
part (see mutable loans).

Shared loans carry the same boolean, with the same meaning
(@sec-llbca-to-bc), but a hidden shared
loan works differently: rather than requiring a dead lifetime, we require
that it be *subsumed* by an enclosing shared loan of a longer lifetime -
this mimics BC's #box[Subtype-SharedLoan-Subsumed].

In RB, $#kw("res")$ selects the reserved (`true`) or mutable (`false`) BC view.
The mutable view requires dead $alpha$; it does not move the current value.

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
loan. A cyclic mutable borrow $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$ retains the borrowed value
$v_c$ in place, and the matching cyclic mutable loan $#avcml($#kw("vis")$, $ell$,
$Alpha_c$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$)$ records that the value which belongs at the
loan's place is exactly the content of the borrow. When evaluating places, we can jump
from a cyclic loan to its borrow (the loan has ended, so we pretend the borrowed value has
been put back where it belongs). Note that cyclic borrows and loans create infinite values
(in the example above, we actually made the box point to itself).
The set $Alpha_c$ stored in a cyclic pair (and in cyclic reserved pairs) records
lifetimes of shared loans enclosing the cycle: the content of the cycle is
checked under $Alpha_c$ rather than under an empty set; we need to store a set
because computing it requires a fixed-point.

`ReorgEnd-MutableBorrow-Cyclic` creates such a pair, and
`ReorgEnd-CyclicMutableBorrow` eliminates it if the cycle has been broken,
for instance by ending an unrelated mutable borrow.

We need ARL and ARB because it may happen that the BC view considers there
is still a reserved borrow/loan while it has actually already been activated.
We need CRL and CRB because ADTs may introduce cycle (a simple case consists
in putting a reserved borrow in a mutable borrow whose corresponding loan is
in the reserved loan).

= Environments <sec-llbca-environments>

An #llbca environment is a list of elements, which are either a binding from a
named or anonymous binder to a value or an #eframe, a delimiter marking the
limit between two different function stacks:
$
  Omega ::=& &"               "& "environment" \
    & [] && "empty" \
    & x |-> v :: Omega && "named binding" \
    & \_ |-> v :: Omega && "anonymous binding" \
    & #eframe :: Omega && "stack frame" \
$
Binders $b$ are either names $x$ or the anonymous binder $\_$; they carry no
type annotation (values store their type).
We write $Omega.#kw("bindings")$ for the list of bindings of $(b, v)$ pairs of $Omega$
after we removed the frame elements.

Anonymous bindings hold values overwritten by assignments that we preserve because
they may contain borrows or loans that we haven't ended yet (the assignment rule moves the
value it is about to overwrite into an anonymous binding (@sec-llbca-statements)).

We push an #eframe whenever we enter a function body.
When relating an #llbca environment to a BC environment, the BC environment only
talks about the current frame (there is thus no notion of frame in BC).
What makes this work is that we require all the lifetimes used outside of the
current frame to be frozen, except the lifetimes of hidden shared loans and the
sets $Alpha_c$ stored in cyclic values: this
way we make sure that reorganization leaves the BC view of the frame untouched
(this is our "framing rule").

= Type-variable context

An #llbca type-variable context $Delta$ contains a partial map from
type-variable names to concrete BC types and a set of the same
$#kw("Copy")$, $#kw("Move")$, and $#kw("Forget")$ constraints used by BC:
$
  Delta.#kw("types") : #kw("String") arrow #kw("Option") thin tau
$
We write $Delta[a] = tau$ when the map contains $a arrow.r tau$, and
$a in Delta$ when such a $tau$ exists. The BC context $#tobc($Delta$)$ has the
domain of this map as its declared-name set and preserves the constraint set.
The empty type-variable context $emptyset$ has an empty map and no constraints.

= Path Access <sec-llbca-path-access>

The $"LLBC"^alpha$ path projections repeat the four BC productions and add four of its own:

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
    & #pif :: Pi^alpha && "dive into a conditional's concrete payload" \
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

#[
  #show figure: set block(breakable: true)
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
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$))$,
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
        $(#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$))$,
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
      name: [Read-ActivatedReservedBorrow],
      $#jreadty($v_b$, $Pi$, $v$)$,
      $#jreadty($#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $#ploan :: Pi$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-ReservedLoan],
      $#jreadty($v_c$, $Pi$, $v$)$,
      $#jreadty(
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$, $#ploan :: Pi$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-ActivatedReservedLoan],
      $#jreadty($v_l$, $Pi$, $v$)$,
      $#jreadty($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
        $#ploan :: Pi$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-CyclicReservedLoan],
      $#jreadty($v_c$, $Pi$, $v$)$,
      $#jreadty(
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $#ploan :: Pi$, $v$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldTuple],
      $#jreadty($v_i$, $Pi$, $v'$)$,
      $#jreadty($(#ov($v$))$, $.i :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-FieldAdt],
      $#jreadty($upsilon_f$, $Pi$, $v'$)$,
      $#jreadty($(#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$))$, $.f :: Pi$, $v'$)$,
    ) $,
    $ #nrule(
      name: [Read-IfThenElse],
      $#jreadty($v$, $Pi$, $v'$)$,
      $#jreadty($#avite($s$, $b$, $v$, $tau$)$, $#pif :: Pi$, $v'$)$,
    ) $,
  ),
  caption: [#llbca path read rules],
)
]

#v(1em)

#[
  #show figure: set block(breakable: true)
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
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_"cur"$))$,
        $* :: Pi$, $v_n$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v'_"cur"$)$)$,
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
        $(#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_"cur"$))$,
        $#pcycle :: Pi$, $v_n$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v'_"cur"$)$)$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-ActivatedReservedBorrow],
      $#jwritety($v_b$, $Pi$, $v_n$, $v'_b$)$,
      $#jwritety($#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $#ploan :: Pi$, $v_n$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v'_b$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-ReservedLoan],
      $#jwritety($v_c$, $Pi$, $v_n$, $v'_c$)$,
      $#jwritety(
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$, $#ploan :: Pi$, $v_n$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v'_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-ActivatedReservedLoan],
      $#jwritety($v_l$, $Pi$, $v_n$, $v'_l$)$,
      $#jwritety($#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
        $#ploan :: Pi$, $v_n$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v'_l$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Write-CyclicReservedLoan],
      $#jwritety($v_c$, $Pi$, $v_n$, $v'_c$)$,
      $#jwritety(
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $#ploan :: Pi$, $v_n$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-FieldTuple],
      $#jwritety($v_i$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($(#ov($v$))$, $.i :: Pi$, $v_n$, $(v_0, ..., v', ..., v_m)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-FieldAdt],
      $#jwritety($upsilon_f$, $Pi$, $v_n$, $upsilon'$)$,
      $#jwritety($(#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$))$, $.f :: Pi$, $v_n$,
        $(#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$,
          $(upsilon_0, ..., upsilon', ..., upsilon_m)$))$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Write-IfThenElse],
      $#jwritety($v$, $Pi$, $v_n$, $v'$)$,
      $#jwritety($#avite($s$, $b$, $v$, $tau$)$, $#pif :: Pi$, $v_n$,
        $#avite($s$, $b$, $v'$, $tau$)$)$,
    ) $),
  ),
  caption: [#llbca path write rules],
)
]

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

#[
  #show figure: set block(breakable: true)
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
      name: [PlaceProj-IfThenElse],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [pif]$, $v$, $P$, $k$, $w$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $#avite($s$, $b$, $v$, $tau$)$,
        $P$, $k$, $w$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Deref-Box],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avbox($v$))$,
        $* :: P$, $k$, $v'$, $pi'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$,
        $v_c$, $P$, $k$, $v'$, $pi'$)$,
      $k in {#kmut, #kimmut, #knoshrderef}$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$))$,
        $* :: P$, $k$, $v'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [PlaceProj-Deref-MutableBorrow-DerefCapa],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [*]$, $v_c$, $P$,
        $#kderef($gamma$)$, $v'$, $pi'$)$,
      $Gamma tack.r gamma <= alpha_0$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$))$,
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
        $v_l$, $P'$, $k$, $v'$, $pi''$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$))$,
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
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)$,
      $#jplaceval($Gamma$, $Omega$, $pi_b pconcat [pcycle]$,
        $v_c$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $(#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [PlaceProj-Enter-VirtualBottom],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [pbot]$,
        $v$, $P$, $k$, $v'$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avbot($v$, $tau$))$,
        $P$, $k$, $v'$, $pi'$)$,
    ) $,
    [],
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [PlaceProj-Enter-ActivatedReservedBorrow],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$,
        $v_b$, $P$, $k$, $v$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $P$, $k$, $v$, $pi'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [PlaceProj-CyclicReservedBorrow],
      $k in {#kmut, #kimmut, #knoshrderef}
        or (exists gamma, k = #kderef($gamma$)
          and Gamma tack.r gamma <= beta_0)$,
      $#jread($Omega$, $pi_l$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)$,
      $#jplaceval($Gamma$, $Omega$, $pi_l pconcat [ploan]$,
        $v_c$, $P$, $k$, $v$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta_b^?$, $tau_(b,0)$, $tau_b$, $tau_p$, $tau'_s$)$,
        $* :: P$, $k$, $v$, $pi'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [PlaceProj-Enter-ReservedLoan],
      $k in {#kmut, #kimmut, #knoshrderef}
        or (exists gamma, k = #kderef($gamma$)
          and Gamma tack.r gamma <= alpha_0)$,
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$,
        $v_c$, $P$, $k$, $v$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$,
        $P$, $k$, $v$, $pi'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [PlaceProj-Enter-ActivatedReservedLoan],
      $#jplaceval($Gamma$, $Omega$, $pi pconcat [ploan]$,
        $v_l$, $P$, $k$, $v$, $pi'$)$,
      $#jplaceval($Gamma$, $Omega$, $pi$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
        $P$, $k$, $v$, $pi'$)$,
    ) $),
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
      $#jplaceval($Gamma$, $Omega$, $pi$, $(#avadt($Tau$, $n$, $#kw("cons")$,
          $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$))$,
        $.f :: P$, $k$, $v'$, $pi'$)$,
    ) $,
  ),
  caption: [#llbca place evaluation rules],
) <fig-llbca-place-eval>
]

== Outer shared loans <sec-llbca-outer-shared-loans>

Several rules need to manipulate the set of lifetimes of the shared loans that *enclose* a
value --- the set the subtyping index $Alpha$ stands for. The judgement
$#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $v$, $P$, $Alpha'$, $pi'$)$ walks from $v$
at path $pi$ along the place projections $P$, accumulating that set, and returns
both the set $Alpha'$ and the path $pi'$ it reached.
We disallow dereferencing shared borrows: entering one would reset the
accumulated set, so one simply starts a fresh walk from the borrowed value instead.
Jumping through a cyclic mutable loan, or dereferencing a cyclic reserved borrow,
continues with the set $Alpha_c$ stored in the cyclic pair.

#[
  #show figure: set block(breakable: true)
  #figure(
  grid(
    columns: (1fr, 1fr),
    column-gutter: 1em,
    row-gutter: 1.2em,
    $ #nrule(
      name: [OuterLoans-Base],
      $$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $v$, $#pempty$, $Alpha$, $pi$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-IfThenElse],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [pif]$, $v$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $#avite($s$, $b$, $v$, $tau$)$,
        $P$, $Alpha'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Deref-Box],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [*]$, $v$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $(#avbox($v$))$, $* :: P$,
        $Alpha'$, $pi'$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-Deref-MutableBorrow],
      $#jouterloans($Gamma$, $Omega$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$,
        $pi pconcat [*]$, $v$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$))$, $* :: P$,
        $Alpha'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-Enter-SharedLoan],
      $#jouterloans($Gamma$, $Omega$,
        $#kw("if") thin #kw("vis") thin #kw("then") thin
          #fsetinsert($alpha^?$, $Alpha$) thin #kw("else") thin Alpha$,
        $pi pconcat [ploan]$, $v$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$))$, $P$, $Alpha'$, $pi'$)$,
    ) $),
    $ #nrule(
      name: [OuterLoans-Enter-VirtualMutableLoan],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [ploan]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Enter-FakeMutableLoan],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [ploan]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $(#avfml($alpha^?$, $v$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-CyclicMutableLoan],
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha_c$, $pi_b pconcat [pcycle]$, $v_c$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-CyclicReservedBorrow],
      $#jread($Omega$, $pi_l$,
      $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha_c$, $pi_l pconcat [ploan]$, $v_c$, $P$,
      $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
      $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta_b^?$, $tau_(b,0)$, $tau_b$, $tau_p$, $tau'_s$)$,
      $* :: P$, $Alpha'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-Enter-DeadMutableBorrow],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [pbot]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avdmb($alpha^?$, $tau_p$, $tau_c$, $(#psome($v$))$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-Enter-DeadSharedBorrow],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [pbot]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avdsb($alpha^?$, $tau$, $(#psome($v$))$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $),
    $ #nrule(
      name: [OuterLoans-Enter-VirtualBottom],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [pbot]$, $v$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $(#avbot($v$, $tau$))$, $P$,
        $Alpha'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Enter-ActivatedReservedBorrow],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [ploan]$,
        $v_b$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $P$, $Alpha'$, $pi'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [OuterLoans-Enter-ReservedLoan],
      $#jouterloans($Gamma$, $Omega$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$,
        $pi pconcat [ploan]$, $v_c$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$))$,
        $P$, $Alpha'$, $pi'$)$,
    ) $),
    $ #nrule(
      name: [OuterLoans-Enter-ActivatedReservedLoan],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [ploan]$,
        $v_l$, $P$, $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
        $P$, $Alpha'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Field-Tuple],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [.i]$, $v_i$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$, $(#ov($v_i$))$, $.i :: P$,
        $Alpha'$, $pi'$)$,
    ) $,
    $ #nrule(
      name: [OuterLoans-Field-Adt],
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi pconcat [.f]$, $upsilon_f$, $P$,
        $Alpha'$, $pi'$)$,
      $#jouterloans($Gamma$, $Omega$, $Alpha$, $pi$,
        $(#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$,
          $#ov($upsilon$)$))$, $.f :: P$, $Alpha'$, $pi'$)$,
    ) $,
  ),
  caption: [#llbca outer shared loans],
)
]

= Conversion from #llbca to BC <sec-llbca-to-bc>

The function $#tobc($v$)$ converts an #llbca value to a BC type.

#[
  #show figure: set block(breakable: true)
  #figure(
[
  #show math.equation: set align(left)
  #grid(columns: (auto, auto, auto), align: left,
    column-gutter: 0.8em, row-gutter: 0.6em,
    $ #tobc($(#lltrue, l i t)$) $, $::=$, $l i t$,
    $ #tobc($(#llfalse, l i t)$) $, $::=$, $tau_(l i t)$,
    $ #tobc($(#avlit($#pnone$, $v_"lit"$))$) $, $::=$, $#tobc($v_"lit"$)$,
    $ #tobc($(#avlit($#psome($(s, #llfalse)$)$, $v_"lit"$))$) $,
      $::=$, $#tobc($v_"lit"$)$,
    $ #tobc($(#avlit($#psome($(s, #lltrue)$)$, $v_"lit"$))$) $,
      $::=$, $#tsymb($s$, $#tobc($v_"lit"$)$)$,
    $ #tobc($(#avvar($a$, $v$))$) $, $::=$, $a$,
    $ #tobc($(#ov($v_i$))$) $, $::=$, $(#ov($#tobc($v_i$)$))$,
    $ #tobc($(#avml($#lltrue$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #tmutl($alpha$, $#platest($tau_f$, $tau_s$)$) $,
    $ #tobc($(#avml($#llfalse$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #platest($tau_f$, $tau_s$) $,
    $ #tobc($(#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$))$) $,
      $::=$, $ #tmutb($alpha^?$, $tau_p$, $#tobc($v_c$)$) $,
    $ #tobc($(#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$))$) $,
      $::=$, $ #tmutb($alpha^?$, $tau_p$, $tau_c$) $,
    $ #tobc($(#avcml($#lltrue$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #tmutl($alpha^?$, $#platest($tau_f$, $tau_s$)$) $,
    $ #tobc($(#avcml($#llfalse$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #platest($tau_f$, $tau_s$) $,
    $ #tobc($(#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$))$) $,
      $::=$, $ #tmutb($alpha^?$, $tau_p$, $tau_c$) $,
    $ #tobc($(#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #tmutl($alpha$, $#platest($tau_f$, $tau_s$)$) $,
    $ #tobc($(#avfml($alpha^?$, $v$))$) $,
      $::=$, $ #tmutl($alpha^?$, $#tobc($v$)$) $,
    $ #tobc($(#avsl($#lltrue$, $ell$, $alpha^?$, $v$))$) $,
      $::=$, $ #tshrl($alpha^?$, $#tobc($v$)$) $,
    $ #tobc($(#avsl($#llfalse$, $ell$, $alpha^?$, $v$))$) $,
      $::=$, $ #tobc($v$) $,
    $ #tobc($(#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$))$) $,
      $::=$, $ #tshrb($alpha^?$, $tau$) $,
    $ #tobc($(#avdsb($alpha^?$, $tau$, $v^?$))$) $,
      $::=$, $ #tshrb($alpha^?$, $tau$) $,
    $ #tobc($(#avrb($#lltrue$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$))$) $,
      $::=$, $ #tresb($alpha$, $#platest($tau_p$, $tau_s$)$, $beta^?$, $tau_f$) $,
    $ #tobc($(#avrb($#llfalse$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$))$) $,
      $::=$, $ #tmutb($beta^?$, $tau_f$, $#platest($tau_p$, $tau_s$)$) $,
    $ #tobc($(#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$))$) $,
      $::=$, $ #tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$) $,
    $ #tobc($(#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$))$) $,
      $::=$, $ #tmutb($beta^?$, $tau_f$, $#platest($tau_p$, $tau_s$)$) $,
    $ #tobc($(#avrl($#lltrue$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #tresl($alpha^?$, $tau_p$, $#tobc($v_c$)$, $beta^?$,
        $#platest($tau_f$, $tau_s$)$) $,
    $ #tobc($(#avrl($#llfalse$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#lltrue$, $beta_0$, $beta^?$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #tmutl($beta^?$, $#platest($tau_f$, $tau_s$)$) $,
    $ #tobc($(#avrl($#llfalse$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#llfalse$, $beta_0$, $beta^?$, $tau_f$, $tau_s$))$) $,
      $::=$, $ #platest($tau_f$, $tau_s$) $,
    $ #tobc($(#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$))$) $,
      $::=$, $ #tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$) $,
    $ #tobc($(#avcrl($#lltrue$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$))$) $,
      $::=$, $ #tmutl($beta$, $#platest($tau_f$, $tau_s$)$) $,
    $ #tobc($(#avcrl($#llfalse$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$))$) $,
      $::=$, $ #platest($tau_f$, $tau_s$) $,
    $ #tobc($(#avbox($v$))$) $, $::=$, $ #tbox($#tobc($v$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#lltrue$, $#ov($alpha^?$)^?$,
        $#ov($tau$)$, $#ov($upsilon$)$))$) $,
      $::=$, $ #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($#tobc($upsilon_i$)$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#llfalse$, $(#psome($#ov($alpha^?$)$))$,
        $#ov($tau$)$, $#ov($upsilon$)$))$) $,
      $::=$, $ #tadt($Tau$, $#ov($alpha^?$)$, $#ov($tau$)$) $,
    $ #tobc($(#avadt($Tau$, $n$, $#llfalse$, $#pnone$,
        $#ov($tau$)$, $#ov($upsilon$)$))$) $,
      $::=$, $ #tadt($Tau$, $[]$, $#ov($tau$)$) $,
    $ #tobc($(#avbot($v^?$, $tau$))$) $, $::=$, $ #tbot($tau$) $,
    $ #tobc($(#avite($s$, $#lltrue$, $v$, $tau$))$) $, $::=$,
      $#tite($s$, $#tobc($v$)$, $tau$)$,
    $ #tobc($(#avite($s$, $#llfalse$, $v$, $tau$))$) $, $::=$,
      $#tite($s$, $tau$, $#tobc($v$)$)$,
  )
],
  caption: [Conversion from #llbca values to BC types],
)
]

Sequences of values are converted pointwise.

We lift this function to environments: $#tobc($Omega$)$ retains the named
bindings of the current frame in their original order, replacing each value
$v$ by $#tobc($v$)$, while *discarding anonymous bindings and stopping at the first
#eframe* (BC only sees the visible values in the current frame).

For a substitution over symbolic identifiers $sigma$,
$sigma(tau)$ applies $sigma$ to all the symbolic identifiers in $tau$ by
exploring it recursively.
Here is an excerpt of the rules:
$
  #tsubst($sigma$, $tau_"lit"$) &::= tau_"lit" \
  #tsubst($sigma$, $a$) &::= a \
  #tsubst($sigma$, $#tbot($tau$)$) &::= #tbot($tau$) \
  #tsubst($sigma$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$)
    &::= #tcons($Tau$, $n$, $#ov($tau$)$, $#ov($sigma(upsilon)$)$) \
  #tsubst($sigma$, $#tsymb($s$, $tau_"lit"$)$)
    &::= #tsymb($sigma(s)$, $tau_"lit"$) \
  #tsubst($sigma$, $#tite($s$, $tau_0$, $tau_1$)$)
    &::= #tite($sigma(s)$, $sigma(tau_0)$, $sigma(tau_1)$).
$
We lift this action pointwise to BC environments and define:
$
  #tobc($v$, sigma: $sigma$) &::= #tsubst($sigma$, $#tobc($v$)$) \
  #tobc($Omega$, sigma: $sigma$) &::= #tsubst($sigma$, $#tobc($Omega$)$).
$

= Compatibility and typing

== Basic <sec-llbca-basic-defs>
*Definition (compatibility between #llbca values):*\
$cal(D) tack.r v ~ v' := #jcompat($cal(D)$, $#tobc($v$)$, $#tobc($v'$)$)$.

*Definition (compatibility between an #llbca value and a BC type):*\
$cal(D) tack.r v ~ tau := #jcompat($cal(D)$, $#tobc($v$)$, $tau$)$.

*Definition ((sub-)typing of an #llbca value as a BC type):*\
The value is converted exactly, then its BC type may be widened:
$
  #phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$, $tau$)
  &::= cal(D), #tobc($Delta$), Gamma, Alpha tack.r #tobc($v$) <= tau.
$

*Definition (an #llbca value has valid lifetimes):*\
We overload BC's validity notation $#jallvalid($Gamma$, $tau$)$ ("every lifetime
used in $tau$ is valid in $Gamma$", that is: is live in $Gamma$ or is $emptyset$)
to #llbca values: $#jallvalid($Gamma$, $v$)$
states that every optional lifetime stored in $v$ is empty or live in $Gamma$,
and that every BC type stored in $v$ uses valid lifetimes. Recall that
$#plftvalid($Gamma$, $alpha^?$)$ holds when $alpha^? = emptyset$ or $alpha^?$ is
live in $Gamma$.

#block(breakable: true,
  grid(
    columns: 1,
    align: left,
    row-gutter: 1em,
    $#jallvalid($Gamma$, $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$) ::= top$,
    $#jallvalid($Gamma$, $#avvar($a$, $v$)$) ::= #jallvalid($Gamma$, $v$)$,
    $#jallvalid($Gamma$, $(#ov($v_i$))$)
      ::= forall i. #jallvalid($Gamma$, $v_i$)$,
    $& #jallvalid($Gamma$,
      $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $(#ov($tau_f^i$))$)$) \
    & quad ::= #jlftlive($Gamma$, $alpha_0$) and #jlftlive($Gamma$, $alpha$)
      and #jallvalid($Gamma$, $tau_f$)
      and forall i. #jallvalid($Gamma$, $tau_f^i$)$,
    $& #jallvalid($Gamma$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$) \
    & quad ::= #jlftlive($Gamma$, $alpha_0$) and #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_(p,0)$) \
    & quad and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $v_c$)$,
    $& #jallvalid($Gamma$, $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_c$)$,
    $& #jallvalid($Gamma$, $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#psome($v$)$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$)
      and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_c$)
      and #jallvalid($Gamma$, $v$)$,
    $& #jallvalid($Gamma$,
      $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$) and (forall gamma^? in Alpha_c, #plftvalid($Gamma$, $gamma^?$)) and #jallvalid($Gamma$, $tau_f$)
      and forall i. #jallvalid($Gamma$, $tau_f^i$)$,
    $& #jallvalid($Gamma$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$) and (forall gamma^? in Alpha_c, #plftvalid($Gamma$, $gamma^?$))
      and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_c$)
      and #jallvalid($Gamma$, $v_c$)$,
    $& #jallvalid($Gamma$,
      $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $(#ov($tau_f^i$))$)$) \
    & quad ::= #jlftlive($Gamma$, $alpha_0$) and #jlftlive($Gamma$, $alpha$)
      and #jallvalid($Gamma$, $v$) and #jallvalid($Gamma$, $tau_f$)
      and forall i. #jallvalid($Gamma$, $tau_f^i$)$,
    $#jallvalid($Gamma$, $#avfml($alpha^?$, $v$)$)
      ::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $v$)$,
    $#jallvalid($Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)
      ::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $v$)$,
    $& #jallvalid($Gamma$,
      $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) \
    & quad ::= #jlftlive($Gamma$, $alpha_0$) and #jallvalid($Gamma$, $tau_0$)
      and #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau$)$,
    $#jallvalid($Gamma$, $#avdsb($alpha^?$, $tau$, $#pnone$)$)
      ::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau$)$,
    $& #jallvalid($Gamma$, $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$) \
    & quad ::= #plftvalid($Gamma$, $alpha^?$) and #jallvalid($Gamma$, $tau$)
      and #jallvalid($Gamma$, $v$)$,
    $& #jallvalid($Gamma$,
      $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$) \
    &quad ::= #jlftlive($Gamma$, $alpha_0$) and #jlftlive($Gamma$, $alpha$)
      and #jlftlive($Gamma$, $beta_0$) and #plftvalid($Gamma$, $beta^?$) \
    &quad and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_(f,0)$)
      and #jallvalid($Gamma$, $tau_f$)
      and forall tau in tau_s, #jallvalid($Gamma$, $tau$)$,
    $& #jallvalid($Gamma$,
      $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$) \
    &quad ::= #plftvalid($Gamma$, $alpha^?$) and #plftvalid($Gamma$, $beta^?$)
      and #jallvalid($Gamma$, $v_b$) \
    &quad and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_f$)$,
    $& #jallvalid($Gamma$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$) \
    &quad ::= #jlftlive($Gamma$, $beta_0$) and #plftvalid($Gamma$, $beta^?$) and (forall gamma^? in Alpha_c, #plftvalid($Gamma$, $gamma^?$))
      and #jallvalid($Gamma$, $tau_(f,0)$) and #jallvalid($Gamma$, $tau_f$)
      and #jallvalid($Gamma$, $tau_p$)
      and forall tau in tau_s, #jallvalid($Gamma$, $tau$)$,
    $& #jallvalid($Gamma$,
      $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) \
    &quad ::= #jlftlive($Gamma$, $alpha_0$) and #plftvalid($Gamma$, $alpha^?$)
      and #jlftlive($Gamma$, $beta_0$) and #plftvalid($Gamma$, $beta^?$) \
    &quad and #jallvalid($Gamma$, $v_c$) and #jallvalid($Gamma$, $tau_p$)
      and #jallvalid($Gamma$, $tau_f$)
      and forall tau in tau_s, #jallvalid($Gamma$, $tau$)$,
    $& #jallvalid($Gamma$,
      $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$) \
    &quad ::= #plftvalid($Gamma$, $alpha^?$) and #plftvalid($Gamma$, $beta^?$)
      and #jallvalid($Gamma$, $v_l$) \
    &quad and #jallvalid($Gamma$, $tau_p$) and #jallvalid($Gamma$, $tau_c$)
      and #jallvalid($Gamma$, $tau_f$)$,
    $& #jallvalid($Gamma$,
      $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$) \
    &quad ::= #jlftlive($Gamma$, $beta_0$) and #jlftlive($Gamma$, $beta$) and (forall gamma^? in Alpha_c, #plftvalid($Gamma$, $gamma^?$))
      and #jallvalid($Gamma$, $v_c$) and #jallvalid($Gamma$, $tau_f$) \
    &quad and forall tau in tau_s, #jallvalid($Gamma$, $tau$)$,
    $#jallvalid($Gamma$, $#avbox($v$)$) ::= #jallvalid($Gamma$, $v$)$,
    $#jallvalid($Gamma$, $#avbot($#pnone$, $tau$)$) ::= top$,
    $#jallvalid($Gamma$, $#avbot($#psome($v$)$, $tau$)$)
      ::= #jallvalid($Gamma$, $v$)$,
    $& #jallvalid($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $#pnone$, $#ov($tau$)$, $#ov($upsilon$)$)) \
    & quad ::= forall k. #jallvalid($Gamma$, $upsilon_k$)$,
    $& #jallvalid($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $(#psome($#ov($alpha^?$)$))$, $#ov($tau$)$, $#ov($upsilon$)$)) \
    & quad ::= (forall i. #plftvalid($Gamma$, $alpha^?_i$))
      and (forall j. #jallvalid($Gamma$, $tau_j$)) \
    & quad and forall k. #jallvalid($Gamma$, $upsilon_k$).$,
    $#jallvalid($Gamma$, $#avite($s$, $b$, $v$, $tau$)$)
      ::= #jallvalid($Gamma$, $v$) and #jallvalid($Gamma$, $tau$)$,
  ),
)

Unlike $#pnolft($Gamma$, $v$)$, this predicate does look at the BC types stored
inside a value, but — exactly as for $#pnolft($Gamma$, $v$)$ and BC's own
all valid lifetimes predicate — it ignores bottom annotations and the type
arguments of an ADT without a lifetime list, which are only memory-layout witnesses.
It is lifted to lists of values pointwise, and to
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
SharedSubtype-CyclicMutableBorrow and SharedSubtype-DeadMutableBorrow compare
promises by compatibility: these borrows are dead (their lifetime has ended or
been cleared), so their promise can no longer be exercised.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      column-gutter: 1.5em,
      row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Literal],
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$,
        $l i t$, $tau_"lit"$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avliteral($#kw("transparent")$, $l i t$)$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Var],
      $a in Delta$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $#avvar($a$, $v$)$, $a$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $Gamma tack.r alpha_0 >= beta^?$,
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau'_p$, $tau_(p,0)$)
        quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $v_c$, $tau'_c$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
        quad cal(D), #tobc($Delta$), Gamma tack.r tau_c ssubtype tau'_c$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$,
        $#tmutb($beta^?$, $tau'_p$, $tau'_c$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
      $cal(D), #tobc($Delta$), Gamma tack.r tau_c ssubtype tau'_c$,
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
        quad cal(D), #tobc($Delta$), Gamma tack.r tau_0 ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#tshrb($beta^?$, $tau'$)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-DeadSharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), #tobc($Delta$), Gamma tack.r tau ssubtype tau'$,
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
      $cal(D), #tobc($Delta$), Gamma tack.r #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-VirtualMutableLoan],
      $Gamma tack.r alpha_0 <= beta^?$,
      $tau_"&" in tau_f :: tau_s$,
      $cal(D), #tobc($Delta$), Gamma tack.r #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
        $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-CyclicMutableLoan],
      $tau_"&" in tau_f :: tau_s$,
      $cal(D), #tobc($Delta$), Gamma tack.r #tmutl($beta^?$, $tau_"&"$) ssubtype tau'$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow],
      $Gamma tack.r alpha_0 <= alpha'^? quad Gamma tack.r beta_0 >= beta'^?$,
      $tau_"&" in tau_p :: tau_s
        quad #jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau'_f$, $tau_(f,0)$)$,
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$,
        $#tresb($alpha'^?$, $tau_"&"$, $beta'^?$, $tau'_f$)$, $tau$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-CyclicReservedBorrow],
      $Gamma tack.r beta_0 >= beta'^? quad tau_"&" in tau_p :: tau_s$,
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau'_f$, $tau_(f,0)$)
        quad #jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau_"&"$, $tau'_c$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$,
        $#tmutb($beta'^?$, $tau'_f$, $tau'_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedBorrow],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v_b$,
        $#tmutb($beta'^?$, $tau'_f$, $tau'_p$)$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedBorrow-Skip],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v_b$, $tau$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Dead-Right],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan],
      $Gamma tack.r alpha_0 >= alpha'^? quad Gamma tack.r beta_0 <= beta'^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
        quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $v_c$, $tau'_c$)$,
      $tau_"&" in tau_f :: tau_s$,
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau_"&"$)$, $tau$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-CyclicReservedLoan],
      $Gamma tack.r beta_0 <= beta'^? quad tau_"&" in tau_f :: tau_s$,
      $#jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$,
        $#tmutl($beta'^?$, $tau_"&"$)$, $tau$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedLoan],
      $Gamma tack.r #ldead($alpha'^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
        quad #jssubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v_l$,
        $#tmutl($beta'^?$, $tau'_f$)$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ActivatedReservedLoan-Skip],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v_l$, $tau$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$, $tau$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$,
        $#tmutl($beta^?$, $tau_f$)$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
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
      $#ov($alpha'^?$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau$).#kw("length") = #ov($tau'$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon$).#kw("length") =
        #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $upsilon_k$,
        tsubst($sigma$, dconsfield($T_d$, $n$, $k$)))$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$),
        $#tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $#ov($tau$).#kw("length") = #ov($tau'$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $#ov($upsilon$).#kw("length") = #ov($mu$).#kw("length")$,
      $forall k. quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $upsilon_k$, $mu_k$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$),
        tcons($Tau$, $n$, $#ov($tau'$)$, $#ov($mu$)$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Symbolic-Elim],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avlit($#pnone$, $v_"lit"$)$, $tau_"lit"$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$, $tau_"lit"$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-SymbolicSubtype],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avlit($#pnone$, $v_"lit"$)$, $tau_"lit"$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$,
        $#tsymb($s$, $tau_"lit"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-IfThenElse-True],
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'_0$)
        quad #jcompat($cal(D)$, $tau$, $tau'_1$)
        quad #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau'_1$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avite($s$, $#lltrue$, $v$, $tau$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-IfThenElse-False],
      $#jcompat($cal(D)$, $tau$, $tau'_0$)
        quad #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau'_0$)
        quad #jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau'_1$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$,
        $#avite($s$, $#llfalse$, $v$, $tau$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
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
We reuse BC's $#plftfilter($Gamma$, $alpha$, $Alpha$)$ (see BC subtyping).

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
      and #tobc($v'$) = tau \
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
      name: [Subtype-Literal-Value],
      $$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avliteral($#lltrue$, $l i t$)$, $#avliteral($#llfalse$, $l i t$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_p >= tau'_p$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$,
          $Lambda union {ell}$, $v_c$, $v'_c$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
        $#avmb($ell$, $alpha_0$, $beta^?$, $tau_(p,0)$, $tau'_p$, $v'_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-DeadMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_p >= tau'_p$,
      $cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_c <= tau'_c$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$,
        $#avdmb($beta^?$, $tau'_p$, $tau'_c$, $v^?$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-CyclicMutableBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_p >= tau'_p
        quad cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_c <= tau'_c$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$,
        $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau'_p$, $tau'_c$, $v_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), #tobc($Delta$), Gamma tack.r tau ssubtype tau'$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $beta^?$, $tau'$)$)$,
    ) $),
    $ #nrule(
      name: [Subtype-DeadSharedBorrow],
      $Gamma tack.r alpha^? >= beta^?
        quad cal(D), #tobc($Delta$), Gamma tack.r tau ssubtype tau'$,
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
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$,
        $#avcml($#kw("vis")'$, $ell$, $Alpha_c$, $beta^?$, $tau_f$, $tau'_s$)$)$,
    ) $,
    $ #nrule(
      name: [Subtype-VirtualMutableLoan],
      $Gamma tack.r alpha <= beta$,
      $#pprefix($tau_s$, $tau'_s$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_s$)$,
      $cal(D), #tobc($Delta$), Gamma."kill"(alpha_0), Alpha tack.r #tobc($v'$) <= tau_f$,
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
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedBorrow],
      $Gamma tack.r alpha <= alpha' quad Gamma tack.r beta^? >= beta'^?$,
      $#pprefix($tau_s$, $tau'_s$)
        quad #psubtype_sequence($cal(D)$, $Delta$, $Gamma$,
          $#plftfilter($Gamma$, $beta_0$, $Alpha$)$, $tau_p$, $tau'_s$)$,
      $#jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$, $tau'_f$, $tau_f$)$,
      $not #kw("res")' arrow.r.double Gamma tack.r #ldead($alpha'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$,
        $#avrb($#kw("res")'$, $ell$, $alpha_0$, $alpha'$, $tau_p$, $tau'_s$,
          $beta_0$, $beta'^?$, $tau_(f,0)$, $tau'_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-CyclicReservedBorrow],
      $Gamma tack.r beta^? >= beta'^? quad #pprefix($tau_s$, $tau'_s$)$,
      $#jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$, $tau'_f$, $tau_f$)$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta_0$, $Alpha$)$,
        $tau_p$, $tau'_s$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta'^?$, $tau_(f,0)$, $tau'_f$, $tau_p$, $tau'_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedBorrow],
      $#jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v_b$, $v'_b$)$,
      $#phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v'_b$,
        $#tmutb($beta'^?$, $tau'_f$, $tau'_p$)$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $#avarb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$, $v'_b$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedBorrow-Left],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $v_b$, $[#tmutb($beta^?$, $tau_f$, $tau_p$)]$, $v$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$, $v$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedBorrow-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?$,
      $#jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$, $tau'_p$, $tau_p$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha_0$, $Alpha$)$,
        $Lambda union {ell}$, $v_c$, $v'_c$)$,
      $#pprefix($tau_s$, $tau'_s$)
        quad #psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_s$)$,
      $not #kw("res")' arrow.r.double
        ((Gamma tack.r #ldead($alpha'^?$)) and
          #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$, $v'_c$))$,
      $not #kw("res")' arrow.r.double
        #phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$, $v'_c$, $tau'_p$)$,
      $not #kw("vis")' arrow.r.double Gamma tack.r #ldead($beta'^?$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$,
        $#avrl($#kw("res")'$, $ell$, $alpha_0$, $alpha'^?$, $tau'_p$, $v'_c$,
          $#kw("vis")'$, $beta_0$, $beta'^?$, $tau_f$, $tau'_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-CyclicReservedLoan],
      $Gamma tack.r beta <= beta'
        quad #pprefix($tau_s$, $tau'_s$)$,
      $#psubtype_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_s$)$,
      $not #kw("vis")' arrow.r.double Gamma tack.r #ldead($beta'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $#avcrl($#kw("vis")'$, $ell$, $Alpha_c$, $beta_0$, $beta'$, $tau_f$, $tau'_s$, $v_c$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedLoan],
      $#jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
      $Gamma tack.r #ldead($alpha'^?$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v_l$, $v'_l$)$,
      $#phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v'_l$,
        $#tmutl($beta'^?$, $tau'_f$)$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
        $#avarl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$, $v'_l$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedLoan-Left],
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$, $#kw("false")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $v_l$, $[#tmutl($beta^?$, $tau_f$)]$, $v$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$, $v$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Subtype-ActivatedReservedLoan-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $v$,
        $#tmutl($beta^?$, $tau_f$)$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v$)$)$,
    ) $),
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
      $cal(D), #tobc($Delta$), Gamma."kill"(alpha), Alpha tack.r #tobc($v'$) <= tau_f$,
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
      $(#kw("cons") arrow.l.r.double #ov($alpha^?$)^? = #pnone)
        quad (#kw("cons")' arrow.l.r.double #ov($alpha'^?$)^? = #pnone)$,
      $#ov($tau$).#kw("length") = #ov($tau'$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $forall #ov($alpha^?$), #ov($alpha'^?$).
        thin #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) and
        #ov($alpha'^?$)^? = #psome($#ov($alpha'^?$)$)
        arrow.r.double #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$,
          $#tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$)$,
      $#ov($upsilon$).#kw("length") = #ov($upsilon'$).#kw("length")$,
      $forall k. quad #jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $Lambda union loansOf({upsilon_j | j != k})
          union loansOf({upsilon'_j | j < k})$,
        $upsilon_k$, $upsilon'_k$)$,
      $not #kw("cons")' arrow.r.double
       (exists T_d, #ov($alpha'^?$). thin #ov($alpha'^?$)^? = #psome($#ov($alpha'^?$)$)
       and #dlookup($cal(D)$, $Tau$) = T_d and \
       quad #ov($alpha'^?$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")
       and n < #dfield($T_d$, "constructors").#kw("length") and \
       quad #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
         #dat($T_d$, "typeVars", $j$) |-> tau'_j} thin #kw("in") \
       quad forall k. quad
         #phas_type($cal(D)$, $Delta$, $Gamma$, $Alpha$, $upsilon'_k$,
           tsubst($sigma$, dconsfield($T_d$, $n$, $k$))))$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$),
        avadt($Tau$, $n$, $#kw("cons")'$, $#ov($alpha'^?$)^?$, $#ov($tau'$)$,
          $#ov($upsilon'$)$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Symbolic-Elim],
      $$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avlit($#psome($(s, #lltrue)$)$, $v_"lit"$)$,
        $#avlit($#psome($(s, #llfalse)$)$, $v_"lit"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-SymbolicSubtype],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avlit($#pnone$, $v_"lit"$)$, $#avlit($#pnone$, $v'_"lit"$)$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v'_"lit"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-IfThenElse],
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$, $v$, $v'$)
        quad #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $tau$, $tau'$)$,
      $#jsubv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $Lambda$,
        $#avite($s$, $b$, $v$, $tau$)$, $#avite($s$, $b$, $v'$, $tau'$)$)$,
    ) $),),
  caption: [#llbca subtyping rules],
  )
]

The initial fields $alpha_0$ (mutable loan/borrow/VML), $tau_0$ (shared
borrow), $tau_(p,0)$ (mutable borrow) and $tau_(f,0)$ (reserved and cyclic
reserved borrows) are immutable under ordinary subtyping. Dead mutable and shared
borrows have no immutable initial lifetime, but retain an optional current
lifetime until the ending phase clears it. Current borrow lifetimes are
contravariant, current loan lifetimes are covariant, promise types are
contravariant, and future-view sequences grow by prefix extension. Ending a
lifetime is not encoded by ordinary subtyping; the dedicated ending phase
introduces dead values and clears retained dead-borrow lifetimes.
There is no ordinary subtyping rule for $#avvar($a$, $v$)$ beyond
reflexivity; in particular, ordinary subtyping cannot modify $v$.

#[
  #show figure: set block(breakable: true)
  #figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $a$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avvar($a$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadMutableBorrow],
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avdmb($beta^?$, $tau_p$, $tau_c$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avml($#kw("vis")$, $ell$, $beta_0$, $beta$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-CyclicMutableLoan],
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta^?$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $beta^?$, $tau_f$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-CyclicMutableBorrow],
      $cal(D), #tobc($Delta$), Gamma, emptyset tack.r tau_c <= tau_p$,
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("true")$, $tau_c$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-VirtualMutableLoan],
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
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
        $#avsb($ell$, $beta_0$, $tau_0$, $beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-DeadSharedBorrow],
      $$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avdsb($beta^?$, $tau$, $v^?$)$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ReservedBorrow],
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_f$, $#platest($tau_p$, $tau_s$)$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ActivatedReservedBorrow],
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v_b$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-CyclicReservedBorrow],
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_f$, $#platest($tau_p$, $tau_s$)$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ReservedLoan],
      $#phas_type($cal(D)$, $Delta$, $#lkill($Gamma$, $alpha^?$)$,
        $emptyset$, $v_c$, $tau_p$)
        quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$, $v_c$)$,
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$,
        $Alpha$, $#kw("inside")$,
        $#tmutl($beta^?$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-ActivatedReservedLoan],
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v_l$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Forgettable-CyclicReservedLoan],
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta$, $#platest($tau_f$, $tau_s$)$)$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $v$)$,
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
      $cal(D), #tobc($Delta$), Gamma."kill"(beta^?), emptyset tack.r #tobc($v_c$) <= tau_p
        quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$, $v_c$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avmb($ell$, $beta_0$, $beta^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $(#kw("cons") arrow.l.r.double #ov($alpha^?$)^? = #pnone)
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $n < #dfield($T_d$, "constructors").#kw("length") quad
        #ov($upsilon$).#kw("length") =
          #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $not #kw("cons") arrow.r.double
        exists #ov($alpha^?$). thin #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) and
        #dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length") and
        #jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)$,
      $forall k. quad #jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-IfThenElse],
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $v$)$,
      $#jforgetbc($cal(D)$, $#tobc($Delta$)$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#avite($s$, $b$, $v$, $tau$)$)$,
    ) $),),
  caption: [#llbca forgettability rules],
)
]

#info[
The subtyping relation satisfies the following generalized transitivity property:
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

== Overwritable values <sec-llbca-overwritable>

We define the predicate $#poverwritable($Omega$, $v$)$ which states whether
a value can be overwritable.

An outer shared loan is overwritable only when no shared borrow anywhere in the
environment refers to its identifier:
$
  #llbcNoSharedBorrow($Omega$, $ell$) :=
    forall pi thin alpha_0 thin tau_0 thin alpha^? thin tau. quad
      not (#jread($Omega$, $pi$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$))
$

#grid(
  columns: (auto, auto, 1fr),
  column-gutter: 0.5em,
  row-gutter: 0.9em,
  align: top,
  [$#poverwritable($Omega$, $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avvar($a$, $v$)$)$], [$::=$],
    [$#poverwritable($Omega$, $v$)$],
  [$#poverwritable($Omega$, $(#ov($v$))$)$], [$::=$],
    [$forall v_i in (#ov($v$)), #poverwritable($Omega$, $v_i$)$],
  [$#poverwritable($Omega$, $#avbox($v$)$)$], [$::=$],
    [$#kw("true")$],
  [$#poverwritable($Omega$,
    $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$,
      $#ov($tau$)$, $#ov($upsilon$)$)$)$], [$::=$],
    [$forall upsilon_i in (#ov($upsilon$)), #poverwritable($Omega$, $upsilon_i$)$],
  [$#poverwritable($Omega$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v$)$)$],
    [$::=$], [$#kw("true")$],
  grid.cell(colspan: 3,
    $#poverwritable($Omega$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$) ::= #kw("true")$),
  grid.cell(colspan: 3,
    $#poverwritable($Omega$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)
          ::= #poverwritable($Omega$, $v_b$)$),
  grid.cell(colspan: 3,
    $#poverwritable($Omega$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$)
          ::= #kw("true")$),
  grid.cell(colspan: 3,
    $#poverwritable($Omega$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) ::= #kw("false")$),
  grid.cell(colspan: 3,
    $#poverwritable($Omega$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$)
          ::= #poverwritable($Omega$, $v_l$)$),
  grid.cell(colspan: 3,
    $#poverwritable($Omega$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
          ::= #kw("false")$),
  [$#poverwritable($Omega$, $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#pnone$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avdmb($alpha^?$, $tau_p$, $tau_c$, $#psome($v$)$)$)$],
    [$::=$], [$#poverwritable($Omega$, $v$)$],
  [$#poverwritable($Omega$, $#avdsb($alpha^?$, $tau$, $#pnone$)$)$],
    [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$)$],
    [$::=$], [$#poverwritable($Omega$, $v$)$],
  [$#poverwritable($Omega$, $#avbot($#pnone$, $tau$)$)$], [$::=$], [$#kw("true")$],
  [$#poverwritable($Omega$, $#avbot($#psome($v$)$, $tau$)$)$], [$::=$],
    [$#poverwritable($Omega$, $v$)$],
  [$#poverwritable($Omega$, $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)$],
    [$::=$], [$#poverwritable($Omega$, $v$)$],
  [$#poverwritable($Omega$, $#avfml($alpha^?$, $v$)$)$], [$::=$],
    [$#poverwritable($Omega$, $v$)$],
  [$#poverwritable($Omega$, $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)$],
    [$::=$], [$#kw("false")$],
  [$#poverwritable($Omega$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)$],
    [$::=$], [$#kw("false")$],
  [$#poverwritable($Omega$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)$], [$::=$],
    [
      $#llbcNoSharedBorrow($Omega$, $ell$)$
      #linebreak()
      $quad and #poverwritable($Omega$, $v$)$
    ],
  [$#poverwritable($Omega$, $#avite($s$, $b$, $v$, $tau$)$)$],
    [$::=$], [$#poverwritable($Omega$, $v$)$],
)

= Copy

There is no separate #llbca `Copyable` predicate. It was redundant and mixed
BC types with #llbca values. A value is copyable exactly when the `Copy`
judgement below has a result. In particular, `Copy-SharedBorrow` requires a
shared borrow with any optional current lifetime. A DSB with a hidden value
may instead be skipped when that hidden value is copyable.

The judgement is $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$.

#[
  #show figure: set block(breakable: true)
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
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$,
        $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copy-Literal-Value],
      $ & (q^? = #pnone and q'^? = #pnone) \
        & quad or (q^? = #psome($(s, #kw("vis"))$)
          and q'^? = #psome($(s, #kw("vis")')$)) $,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avliteral($#kw("transparent")$, $l i t$, symbol: $q^?$)$,
        $#avliteral($#kw("transparent")'$, $l i t$, symbol: $q'^?$)$)$,
    ) $),
    $ #nrule(
      name: [Copy-SharedBorrow],
      $cal(D), #tobc($Delta$), Gamma tack.r tau_0 ssubtype tau'
        quad Gamma tack.r alpha_0 >= beta$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $beta$, $tau'$, $beta$, $tau'$)$)$,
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
      name: [Copy-ActivatedReservedBorrow-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v_b$, $v$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$, $v$)$,
    ) $,
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-ActivatedReservedLoan-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v_l$, $v$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$, $v$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Copy-Bottom-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avbot($v$, $tau$)$, $v'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copy-Symbolic-Elim],
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avlit($#pnone$, $v_"lit"$)$, $#avlit($#pnone$, $v'_"lit"$)$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avlit($#psome($(s, #kw("vis"))$)$, $v_"lit"$)$,
        $#avlit($#pnone$, $v'_"lit"$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copy-IfThenElse-Skip],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $#avite($s$, $b$, $v$, $tau$)$, $v'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Copy-IfThenElse],
      $#jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)
        quad #jcompat($cal(D)$, $tau$, $tau'$)
        quad #jallvalid($Gamma$, $tau'$)$,
      $#jacopy($cal(D)$, $Delta$, $Gamma$,
        $#avite($s$, $b$, $v$, $tau$)$, $#avite($s$, $b$, $v'$, $tau'$)$)$,
    ) $),
  ),
  caption: [#llbca copy rules],
)
]

= Moveable

Moveability traverses tuple and ADT fields, opaque type-variable and fake-loan
payloads, and the payloads retained by DMB, DSB, and bottoms.
An absent payload imposes no obligation. Mutable borrows,
shared borrows, cyclic mutable borrows, reserved borrows, cyclic reserved
borrows, and boxes remain opaque boundaries. ARL and ARB delegate to their
underlying values.
Moving a shared loan requires both an empty lifetime and the absence of
corresponding shared borrows in $Omega$, as well as moveability of its payload.

Note that on a type variable value $#avvar($a$, $v$)$ we look at the concrete
value $v$ rather than at the constraint $#jtymove($Delta$, $a$)$: an #llbca
variable always carries the value it stands for, so moveability is a purely
structural property of #llbca values (unlike in BC, where a type variable is
opaque and the constraint is the only available information).

Moveability is a *judgement* $#pamoveable($cal(D)$, $Delta$, $Omega$, $v$)$
rather than a recursive definition, because of the `Moveable-CyclicMutableLoan` rule:
because of this rule, we can't prove termination of the corresponding recursive
definition.

#[
  #show figure: set block(breakable: true)
  #figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Moveable-Literal],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$)$,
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
        avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$,
          $#ov($tau$)$, $#ov($upsilon$)$))$,
    ) $,
    $ #nrule(
      name: [Moveable-MutableBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-DeadMutableBorrow],
      $forall w. quad v^? = #psome($w$) arrow.r.double
        #pamoveable($cal(D)$, $Delta$, $Omega$, $w$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicMutableBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-SharedBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-DeadSharedBorrow],
      $forall w. quad v^? = #psome($w$) arrow.r.double
        #pamoveable($cal(D)$, $Delta$, $Omega$, $w$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avdsb($alpha^?$, $tau$, $v^?$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-ReservedBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-ActivatedReservedBorrow],
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $v_b$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-CyclicReservedBorrow],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-ActivatedReservedLoan],
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $v_l$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Box],
      $$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avbox($v$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-Bottom],
      $forall w. quad v^? = #psome($w$) arrow.r.double
        #pamoveable($cal(D)$, $Delta$, $Omega$, $w$)$,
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
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
        quad #jwrite($Omega$, $pi_l$, $#avbot($#pnone$, $tau_f$)$, $Omega'$)$,
      $#jread($Omega'$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)
        quad #pamoveable($cal(D)$, $Delta$, $Omega'$, $v_c$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)$,
    ) $),
    $ #nrule(
      name: [Moveable-SharedLoan],
      $alpha^? = emptyset
        quad #llbcNoSharedBorrow($Omega$, $ell$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $v$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)$,
    ) $,
    $ #nrule(
      name: [Moveable-IfThenElse],
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $v$)$,
      $#pamoveable($cal(D)$, $Delta$, $Omega$, $#avite($s$, $b$, $v$, $tau$)$)$,
    ) $,
  ),
  caption: [#llbca moveability rules],
)
]

There is deliberately no rule for a mutable loan or a virtual mutable loan:
neither is ever moveable, and both carry non-empty loan lifetimes.
Fake mutable loans and shared loans require an empty lifetime and a moveable
payload. Shared loans additionally require the absence of corresponding
shared borrows in $Omega$; an empty lifetime alone does not guarantee this.

A cyclic mutable borrow remains an opaque borrow boundary, so it is moveable
without inspecting its payload. A cyclic mutable *loan* stores no value: the value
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
      $#jcompat($cal(D)$, $#tobc($v$)$, $tau_"bot"$)$,
      $#jwrite($Omega$, $pi$,
        $#avbot($#pnone$, $tau_"bot"$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#emove($p$)$, $v$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Copy],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$, $v$, $pi$)
        quad #jacopy($cal(D)$, $Delta$, $Gamma$, $v$, $v'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ecopy($p$)$, $v'$, $Omega$)$,
    ) $),
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $l i t$,
        $#avliteral($#llfalse$, $l i t$)$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [Op-Literal-Value],
      $$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $l i t$,
        $#avliteral($#lltrue$, $l i t$)$, $Omega$)$,
    ) $,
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
        avadt($Tau$, $n$, $#kw("true")$, $#pnone$, $#ov($tau$)$,
          $(upsilon_1, ..., upsilon_m)$), $Omega'$)$,
    ) $),
  ),
  caption: [#llbca operand evaluation rules],
) <fig-operand-eval>

#info[For the tuple and constructor evaluation, we need to temporarily push the intermediate values into anonymous variables as evaluating the operand afterwards may need to access some of their shared loans. Note however that this should leave the values unchanged: evaluating operands does not create loans.]

= Rvalues

Below, by $ell$ fresh we mean that $ell$ does not occur in $Omega$. Borrow
creation always uses concrete, non-empty lifetimes; optional empty lifetimes
are introduced only by subtyping or when ending lifetimes during a reorganization
phase.

Operands are also rvalues. Because the reference uses one and the same
judgement for both, there is no rule to state here.

#[
  #show figure: set block(breakable: true)
  #figure(
  grid(
    columns: 2,
    column-gutter: 0em,
    row-gutter: 2em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_c$, $pi$)$,
      $#jcompat($cal(D)$, $tau_p$, $#tobc($v_c$)$)
        quad #jallvalid($Gamma$, $tau_p$)$,
      $Gamma tack.r beta
        quad Gamma tack.r alpha >= beta
        quad ell in.not Omega$,
      $#jwrite($Omega$, $pi$,
        $#avml($#kw("true")$, $ell$, $alpha$, $alpha$, $tau_p$, $[]$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#embrw($p$)$,
        $#avmb($ell$, $alpha$, $beta$, $tau_p$, $tau_p$, $v_c$)$, $Omega'$)$,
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
        $#avsb($ell$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      $#jenlargecyc($Gamma$, $Omega$, $Omega_1$)$,
      $#jplaceg($Gamma$, $Omega_1$, $p$, $#kimmut$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $pi_b$)$,
      $#jread($Omega_1$, $pi_l$, $#avsl($#kw("vis")$, $ell$, $alpha_l^?$, $v_l$)$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha_0 >= beta$,
      $#jplaceval($Gamma$, $Omega_1$, $pi_l pconcat [ploan]$, $v_l$,
        $P$, $#kderef($beta$)$, $v$, $pi'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau_c$)
        quad #jallvalid($Gamma$, $tau_c$)$,
      $ell' in.not Omega_1
        quad #jwrite($Omega_1$, $pi'$, $#avsl($#llfalse$, $ell'$, $beta$, $v$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat (* :: P))$)$,
        $#avsb($ell'$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      $#jenlargecyc($Gamma$, $Omega$, $Omega_1$)$,
      $#jplaceg($Gamma$, $Omega_1$, $p$, $#knoshrderef$,
        $#avsl($#lltrue$, $ell$, $alpha$, $v_l$)$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplaceval($Gamma$, $Omega_1$, $pi pconcat [ploan]$, $v_l$, $P$,
        $#kderef($beta$)$, $v$, $pi'$)$,
      $#jshared_type($cal(D)$, $Delta$, $Gamma$, $v$, $tau_c$)
        quad #jallvalid($Gamma$, $tau_c$)$,
      $ell' in.not Omega_1
        quad #jwrite($Omega_1$, $pi'$, $#avsl($#llfalse$, $ell'$, $beta$, $v$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$,
        $#avsb($ell'$, $beta$, $tau_c$, $beta$, $tau_c$)$,
        $Omega'$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [Rv-ReservedBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $v_c$, $pi$)$,
      $ell in.not loansOf(Omega)
        quad Gamma tack.r alpha quad Gamma tack.r beta
        quad Gamma tack.r alpha <= beta$,
      $#jcompat($cal(D)$, $tau_p$, $#tobc($v_c$)$)
        quad #jcompat($cal(D)$, $tau_p$, $tau_f$)$,
      $#jallvalid($Gamma$, $tau_p$) quad #jallvalid($Gamma$, $tau_f$)$,
      $#jwrite($Omega$, $pi$,
        $#avrl($#lltrue$, $ell$, $alpha$, $alpha$, $tau_p$, $v_c$,
          $#lltrue$, $beta$, $beta$, $tau_f$, $[]$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#tpbrw($p$)$,
        $#avrb($#lltrue$, $ell$, $alpha$, $alpha$, $tau_p$, $[]$, $beta$, $beta$, $tau_f$, $tau_f$)$,
        $Omega'$)$,
    ) $),
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $v$, $Omega'$)
        quad #tobc($v$) = sans("bool")$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $!o p$, $#vboolneg($v$)$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $v_1$, $Omega_1$)
        quad #tobc($v_1$) = sans("u32")$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $v_2$, $Omega_2$)
        quad #tobc($v_2$) = sans("u32")$,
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
]

We define operations over literals in a straightforward manner:
$
  & #vboolneg($#avliteral($#llfalse$, $l i t$, symbol: $(s, #kw("vis"))^?$)$)
    ::= #avliteral($#llfalse$, $(#vboolneg($l i t$))$) \
  & #vu32add(
      $#avliteral($#llfalse$, $l i t_0$, symbol: $(s_0, #kw("vis")_0)^?$)$,
      $#avliteral($#llfalse$, $l i t_1$, symbol: $(s_1, #kw("vis")_1)^?$)$) \
  & quad ::= #avliteral($#llfalse$, $(#vu32add($l i t_0$, $l i t_1$))$).
$

= Reorganizations <sec-llbca-reorganizations>

The predicate $#pnolft($Gamma$, $tau$)$ checks that every inspected lifetime
in $tau$ is empty or live in the supplied target context $Gamma$. It recurses
through BC types except bottom annotations and unfolded constructor layout arguments:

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
  #pnolft($Gamma$, $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #plftvalid($Gamma$, $beta^?$) \
    &quad and #pnolft($Gamma$, $tau_p$) and #pnolft($Gamma$, $tau_f$) \
  #pnolft($Gamma$, $#tmutl($alpha^?$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $tau$) \
  #pnolft($Gamma$, $#tshrl($alpha^?$, $tau$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $tau$) \
  #pnolft($Gamma$,
      $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) and #plftvalid($Gamma$, $beta^?$) \
    &quad and #pnolft($Gamma$, $tau_p$) and #pnolft($Gamma$, $tau_c$) \
    &quad and #pnolft($Gamma$, $tau_f$) \
  #pnolft($Gamma$, $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)
    &::= forall i. thin #plftvalid($Gamma$, $alpha^?_i$) \
    &quad and forall j. #pnolft($Gamma$, $tau_j$) \
  #pnolft($Gamma$, $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon$)$)$)
    &::= forall k. #pnolft($Gamma$, $upsilon_k$) \
  #pnolft($Gamma$, $#tbot($tau$)$) &::= top \
  #pnolft($Gamma$, $#tsymb($s$, $tau_"lit"$)$) &::= top \
  #pnolft($Gamma$, $#tite($s$, $tau_0$, $tau_1$)$)
    &::= #pnolft($Gamma$, $tau_0$) and #pnolft($Gamma$, $tau_1$).
$
]

The value predicate is analogous. It checks every lifetime field carried by
an #llbca loan or borrow and recurses through nested #llbca values. BC-type
fields are intentionally ignored here: they are cleaned by the subsequent
lifetime-ending judgement.

#[
  #show math.equation: set block(breakable: true)
$
  #pnolft($Gamma$, $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$) &::= top \
  #pnolft($Gamma$, $#avvar($a$, $v$)$)
    &::= #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $(#ov($v_i$))$)
    &::= forall i, #pnolft($Gamma$, $v_i$) \
  #pnolft($Gamma$,
      $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) \
    &quad and #jlftlive($Gamma$, $alpha$) \
  #pnolft($Gamma$,
      $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$)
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
  #pnolft($Gamma$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)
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
      $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) \
    &quad and #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avdsb($alpha^?$, $tau$, $#pnone$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
  #pnolft($Gamma$, $#avdsb($alpha^?$, $tau$, $#psome($v$)$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $#avbox($v$)$) &::= #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$))
    &::= forall k. #pnolft($Gamma$, $upsilon_k$) \
  #pnolft($Gamma$,
      $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) \
    &quad and #jlftlive($Gamma$, $alpha$) \
    &quad and #jlftlive($Gamma$, $beta_0$) \
    &quad and #plftvalid($Gamma$, $beta^?$) \
  #pnolft($Gamma$,
      $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #plftvalid($Gamma$, $beta^?$) \
    &quad and #pnolft($Gamma$, $v_b$) \
  #pnolft($Gamma$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$)
    &::= #jlftlive($Gamma$, $beta_0$) \
    &quad and #plftvalid($Gamma$, $beta^?$) \
  #pnolft($Gamma$,
      $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$)
    &::= #jlftlive($Gamma$, $alpha_0$) \
    &quad and #plftvalid($Gamma$, $alpha^?$) \
    &quad and #jlftlive($Gamma$, $beta_0$) \
    &quad and #plftvalid($Gamma$, $beta^?$) \
    &quad and #pnolft($Gamma$, $v_c$) \
  #pnolft($Gamma$,
      $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$)
    &::= #plftvalid($Gamma$, $alpha^?$) \
    &quad and #plftvalid($Gamma$, $beta^?$) \
    &quad and #pnolft($Gamma$, $v_l$) \
  #pnolft($Gamma$,
      $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
    &::= #jlftlive($Gamma$, $beta_0$) \
    &quad and #jlftlive($Gamma$, $beta$) \
    &quad and #pnolft($Gamma$, $v_c$) \
  #pnolft($Gamma$, $#avbot($#pnone$, $tau$)$) &::= top \
  #pnolft($Gamma$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #pnolft($Gamma$, $v$) \
  #pnolft($Gamma$, $#avite($s$, $b$, $v$, $tau$)$)
    &::= #pnolft($Gamma$, $v$).
$
]

#info[
The lifetime parameters of a folded #llbca ADT are deliberately ignored by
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
      $#jend($cal(D)$, $Gamma$,
        $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$,
        $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$)$,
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
      $Alpha'_c = #plftvalidset($Gamma$, $Alpha_c$)$,
      $#jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)
        quad forall i. #jend($cal(D)$, $Gamma$, $tau_f^i$, $tau_f'^i$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $(#ov($tau_f^i$))$)$,
        $#avcml($#kw("vis")$, $ell$, $Alpha'_c$, $alpha^?$, $tau'_f$, $(#ov($tau_f'^i$))$)$)$,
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
        $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
        $#avsb($ell$, $alpha_0$, $tau'_0$, $alpha^?$, $tau'$)$)$,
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
    [],
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-ReservedBorrow],
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jend($cal(D)$, $Gamma$, $tau_s$, $tau'_s$)$,
      $#jend($cal(D)$, $Gamma$, $tau_(f,0)$, $tau'_(f,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau'_p$, $tau'_s$,
          $beta_0$, $beta^?$, $tau'_(f,0)$, $tau'_f$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-ActivatedReservedBorrow],
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)
        quad #jend($cal(D)$, $Gamma$, $v_b$, $v'_b$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
        $#avarb($alpha^?$, $tau'_p$, $beta^?$, $tau'_f$, $v'_b$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-CyclicReservedBorrow],
      $Alpha'_c = #plftvalidset($Gamma$, $Alpha_c$)$,
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jend($cal(D)$, $Gamma$, $tau_s$, $tau'_s$)$,
      $#jend($cal(D)$, $Gamma$, $tau_(f,0)$, $tau'_(f,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$,
        $#avcrb($ell$, $Alpha'_c$, $beta_0$, $beta^?$, $tau'_(f,0)$, $tau'_f$, $tau'_p$, $tau'_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-ReservedLoan],
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jend($cal(D)$, $Gamma$, $v_c$, $v'_c$)$,
      $#jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)
        quad #jend($cal(D)$, $Gamma$, $tau_s$, $tau'_s$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau'_p$, $v'_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau'_f$, $tau'_s$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-ActivatedReservedLoan],
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)
        quad #jend($cal(D)$, $Gamma$, $v_l$, $v'_l$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
        $#avarl($alpha^?$, $tau'_p$, $tau'_c$, $beta^?$, $tau'_f$, $v'_l$)$)$,
    ) $),
    grid.cell(x: 0, colspan: 2,
    $ #nrule(
      name: [EndValue-CyclicReservedLoan],
      $Alpha'_c = #plftvalidset($Gamma$, $Alpha_c$)$,
      $#jend($cal(D)$, $Gamma$, $tau_f$, $tau'_f$)
        quad #jend($cal(D)$, $Gamma$, $tau_s$, $tau'_s$)
        quad #jend($cal(D)$, $Gamma$, $v_c$, $v'_c$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha'_c$, $beta_0$, $beta$, $tau'_f$, $tau'_s$, $v'_c$)$)$,
    ) $),
    $ #nrule(
      name: [EndValue-Box],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$, $#avbox($v$)$, $#avbox($v'$)$)$,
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
      $#jend($cal(D)$, $Gamma$, $tau_(p,0)$, $tau'_(p,0)$)
        quad #jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$,
        $#avmb($ell$, $alpha_0$, $alpha^?$, $tau'_(p,0)$, $tau'_p$, $v'$)$)$,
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
      $Alpha'_c = #plftvalidset($Gamma$, $Alpha_c$)$,
      $#jend($cal(D)$, $Gamma$, $tau_p$, $tau'_p$)$,
      $#jend($cal(D)$, $Gamma$, $tau_c$, $tau'_c$)$,
      $#jend($cal(D)$, $Gamma$, $v_c$, $v'_c$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$,
        $#avcmb($ell$, $Alpha'_c$, $alpha^?$, $tau'_p$, $tau'_c$, $v'_c$)$)$,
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
      $#jend($cal(D)$, $Gamma$, avadt($Tau$, $n$, $#llfalse$, $(#psome($#ov($alpha^?$)$))$, $#ov($tau$)$, $#ov($upsilon$)$),
        avadt($Tau$, $n$, $#llfalse$, $(#psome($#ov($alpha'^?$)$))$, $#ov($rho$)$,
          $#ov($upsilon'$)$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-Cons],
      $#ov($tau$).#kw("length") = #ov($rho$).#kw("length")$,
      $forall j. quad #jcompat($cal(D)$, $tau_j$, $rho_j$)$,
      $forall k. quad #jend($cal(D)$, $Gamma$, $upsilon_k$, $upsilon'_k$)$,
      $#jend($cal(D)$, $Gamma$,
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($tau$)$, $#ov($upsilon$)$),
        avadt($Tau$, $n$, $#lltrue$, $#pnone$, $#ov($rho$)$, $#ov($upsilon'$)$))$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EndValue-IfThenElse],
      $#jend($cal(D)$, $Gamma$, $v$, $v'$)
        quad #jend($cal(D)$, $Gamma$, $tau$, $tau'$)$,
      $#jend($cal(D)$, $Gamma$,
        $#avite($s$, $b$, $v$, $tau$)$, $#avite($s$, $b$, $v'$, $tau'$)$)$,
    ) $),),
  caption: [#llbca lifetime-ending rules],
)]

As in BC, the BC type carried by a bottom is only a memory-layout witness, so
the #box[EndValue-Bottom] rules may replace it by any compatible type rather
than preserving it, exactly as BC's #box[End-Bottom] does.
#box[EndValue-Cons] likewise permits compatible replacements of the constructor's
layout arguments and ends only its actual fields. Because
$#pnolft($Gamma$, $v$)$ holds before the lifetime-ending judgement is applied,
the judgement does not remove any remaining value-level loan or borrow
constructor. We lift it pointwise to environments using the same notation;
every value premise retains the supplied target $Gamma$.

*Definition (#llbca $#box[#raw("endable")]$):*
We mirror BC by traversing the values visible from BC while not entering
the sub-values that are hidden.
#[
  #show math.equation: set block(breakable: true)
$  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avlit($(s, #kw("vis"))^?$, $v_"lit"$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avvar($a$, $v$)$)
    &::= #pendablev($cal(D)$, $Delta$, $Gamma$, $v$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#ov($v$)$)
    &::= forall v_i in (#ov($v$)), #pendablev($cal(D)$, $Delta$, $Gamma$, $v_i$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)
    &::= ((Gamma tack.r #ldead($alpha^?$)) arrow.r.double
        #box[#phas_type($cal(D)$, $Delta$, $Gamma$,
          $emptyset$, $v_c$, $tau_p$)]) \
    & quad and #pendablev($cal(D)$, $Delta$, $Gamma$, $v_c$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $#platest($tau_f$, $tau_s$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$)
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $#platest($tau_f$, $tau_s$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$)
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $#platest($tau_f$, $tau_s$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avfml($alpha^?$, $v$)$)
    &::= #pendablev($cal(D)$, $Delta$, $Gamma$, $v$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$)
    &::= #pendablev($cal(D)$, $Delta$, $Gamma$, $v$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$)
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avdsb($alpha^?$, $tau$, $#pnone$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avdsb($alpha^?$, $tau$, $(#psome($v$))$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avbox($v$)$)
    &::= #pendablev($cal(D)$, $Delta$, $Gamma$, $v$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avbot($#pnone$, $tau$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avbot($#psome($v$)$, $tau$)$)
    &::= #kw("true") \
  #pendablev($cal(D)$, $Delta$, $Gamma$,
      $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
        $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$)
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$,
      $#platest($tau_p$, $tau_s$)$) and \
    &quad ((Gamma tack.r #ldead($beta^?$)) arrow.r.double
      #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$,
        $#platest($tau_p$, $tau_s$)$, $tau_f$)) \
  #pendablev($cal(D)$, $Delta$, $Gamma$,
      $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$,
      $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$)
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$,
      $#tmutb($beta^?$, $tau_f$, $#platest($tau_p$, $tau_s$)$)$)
$
$
  & #pendablev($cal(D)$, $Delta$, $Gamma$,
      $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
        $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) \
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$,
      $#platest($tau_f$, $tau_s$)$) and \
    &quad (#kw("res") arrow.r.double
      (#pendablev($cal(D)$, $Delta$, $Gamma$, $v_c$) and \
    &quad quad ((Gamma tack.r #ldead($alpha^?$)) arrow.r.double \
    &quad quad quad #jsubtype($cal(D)$, $#tobc($Delta$)$, $Gamma$, $emptyset$,
        $#tmutb($alpha^?$, $tau_p$, $#tobc($v_c$)$)$,
        $#tbot($#tmutb($alpha^?$, $tau_p$, $#tobc($v_c$)$)$)$))))
$
$
  #pendablev($cal(D)$, $Delta$, $Gamma$,
      $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$)
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$,
      $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$,
      $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
    &::= #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$,
      $#platest($tau_f$, $tau_s$)$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($upsilon$)$)$)
    &::= #kw("if") thin #kw("cons") thin #kw("then") thin
        forall upsilon_k in (#ov($upsilon$)), thin
        #pendablev($cal(D)$, $Delta$, $Gamma$, $upsilon_k$) \
    & #hide($::=$) #kw("else") thin
        exists #ov($alpha^?$). thin #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) and \
    & quad
        #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$,
          $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$) \
  #pendablev($cal(D)$, $Delta$, $Gamma$, $#avite($s$, $b$, $v$, $tau$)$)
    &::= #pendablev($cal(D)$, $Delta$, $Gamma$, $v$)
      and #pendable($cal(D)$, $#tobc($Delta$)$, $Gamma$, $tau$)
$
]

When an ADT is folded ($#kw("cons") = #kw("false")$), its fields are absent
from the corresponding BC type and are not traversed. Instead, that folded BC
type is checked by BC's endability predicate: a dead direct lifetime argument
requires the whole ADT to be forgettable.

For an #llbca environment, only the named bindings of the *current frame* are
checked (@sec-llbca-environments): endability is how the information BC's
endability gives about the BC environment is carried back to the #llbca one, so it
can only speak about what BC can see.

#grid(
  columns: (auto, auto, 1fr),
  column-gutter: 0.5em,
  [#pendableenv($cal(D)$, $Delta$, $Gamma$, $Omega$)], [$::=$],
  [$forall #ebinding($x$, $v$) in #ecurframe($Omega$).#kw("bindings"),
    thin #pendablev($cal(D)$, $Delta$, $Gamma$, $v$)$],
)

Reorganization is closed under reflexivity and transitivity.

The premise $forall (#ebinding($b$, $v$)) in Omega', thin #jallvalid($Gamma$, $v$)$ of
`Reorg-Subtype` states that subtyping must not introduce a dead lifetime.

*Enlarging cyclic sets.* The judgement $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$
replaces the sets $Alpha_c$ stored in some cyclic pairs (both halves at once) by
larger sets of valid lifetimes. This only weakens the check of the cycles'
contents, and changes neither the BC view nor the LLBC view of $Omega$.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      column-gutter: 1.5em,
      row-gutter: 1.5em,
    $ #nrule(
      name: [EnlargeCyclicSets-Refl],
      $$,
      $#jenlargecyc($Gamma$, $Omega$, $Omega$)$,
    ) $,
    $ #nrule(
      name: [EnlargeCyclicSets-Trans],
      $#jenlargecyc($Gamma$, $Omega$, $Omega_1$)
        quad #jenlargecyc($Gamma$, $Omega_1$, $Omega'$)$,
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EnlargeCyclicSets-Mutable],
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)$,
      $Alpha_c subset.eq Alpha'_c
        quad forall gamma^? in Alpha'_c, thin #plftvalid($Gamma$, $gamma^?$)$,
      $#jwrite($Omega$, $pi_b$,
          $#avcmb($ell$, $Alpha'_c$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$, $Omega_1$)
        quad #jwrite($Omega_1$, $pi_l$,
          $#avcml($#kw("vis")$, $ell$, $Alpha'_c$, $alpha^?$, $tau_f$, $tau_s$)$, $Omega'$)$,
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [EnlargeCyclicSets-Reserved],
      $#jread($Omega$, $pi_l$,
          $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)
        quad #jread($Omega$, $pi_b$,
          $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta_b^?$, $tau_(b,0)$, $tau_b$, $tau_p$, $tau'_s$)$)$,
      $Alpha_c subset.eq Alpha'_c
        quad forall gamma^? in Alpha'_c, thin #plftvalid($Gamma$, $gamma^?$)$,
      $#jwrite($Omega$, $pi_l$,
          $#avcrl($#kw("vis")$, $ell$, $Alpha'_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
          $Omega_1$)
        quad #jwrite($Omega_1$, $pi_b$,
          $#avcrb($ell$, $Alpha'_c$, $beta_0$, $beta_b^?$, $tau_(b,0)$, $tau_b$, $tau_p$, $tau'_s$)$, $Omega'$)$,
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
    ) $),
    ),
    caption: [Enlarging the sets stored in cyclic values],
  )
]

For a function $sigma : #kw("Lifetime") arrow #kw("Lifetime")$, the notation
$sigma(Gamma)$ maps $sigma$ over the live and frozen lifetime sets and over
both endpoints of every constraint. The notation $sigma(v)$ recursively maps
every lifetime stored directly in an #llbca value and in its embedded BC
types. The notation $sigma(Omega)$ applies this operation to every bound value,
while preserving binders, frames and loan identifiers.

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
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma_1$, $Omega_1$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma_1$, $Omega_1$, $Gamma'$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma'$, $Omega'$)$,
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
    $ #nrule(
      name: [Reorg-Subtype],
      $#jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      $forall (#ebinding($b$, $v$)) in Omega', thin #jallvalid($Gamma$, $v$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-EnlargeCyclicSets],
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-EndLifetimes],
      $#pendablelifetimectx($Gamma$, $Alpha$)$,
      $#pendableenv($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$)$,
      $#jreorgend($cal(D)$, $Delta$, $#lkill($Gamma$, $Alpha$)$, $Omega$, $Omega_e$)$,
      $#pnolft($#lkill($Gamma$, $Alpha$)$, $Omega_e$)
        quad #pclosedcycles($Omega_e$)
        quad #jend($cal(D)$, $#lkill($Gamma$, $Alpha$)$, $Omega_e$, $Omega'$)$,
      $Gamma' = #lkill($Gamma$, $Alpha$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $Gamma'$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-FreshSymbolic],
      $s in.not #symbof($Omega$)
        quad #jplaceg($Gamma$, $Omega$, $p$, $#kmut$,
          $#avlit($(s_0, #kw("vis"))^?$, $v_"lit"$)$, $pi$)$,
      $(s_0, #kw("vis"))^? = #pnone
        or (exists s_1, thin (s_0, #kw("vis"))^? = #psome($(s_1, #llfalse)$))$,
      $#jwrite($Omega$, $pi$,
        $#avlit($#psome($(s, #lltrue)$)$, $v_"lit"$)$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-AddIfThenElse-True],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avliteral($#kw("transparent")$, $#lltrue$, symbol: $#psome($(s, #kw("vis"))$)$)$, $pi$)
        quad #jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $v$, $pi'$)$,
      $#jcompat($cal(D)$, $#tobc($v$)$, $tau'$)
        quad #jallvalid($Gamma$, $tau'$)
        quad #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau'$)$,
      $#jwrite($Omega$, $pi'$, $#avite($s$, $#lltrue$, $v$, $tau'$)$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Reorg-AddIfThenElse-False],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avliteral($#kw("transparent")$, $#llfalse$, symbol: $#psome($(s, #kw("vis"))$)$)$, $pi$)
        quad #jplaceg($Gamma$, $Omega$, $p'$, $#kmut$, $v$, $pi'$)$,
      $#jcompat($cal(D)$, $#tobc($v$)$, $tau'$)
        quad #jallvalid($Gamma$, $tau'$)
        quad #pwellformed($cal(D)$, $#tobc($Delta$)$, $tau'$)$,
      $#jwrite($Omega$, $pi'$, $#avite($s$, $#llfalse$, $v$, $tau'$)$, $Omega'$)$,
      $#jreorg($cal(D)$, $Delta$, $Gamma$, $Omega$, $Gamma$, $Omega'$)$,
    ) $),
    ),
    caption: [#llbca reorganization rules],
  )
]

The existing `Reorg-EndLifetimes` check also applies at the end of its
individual-loan-ending subphase.

*Definition ($#box[#raw("closed_cycles")]$):*
$
  & #pclosedcycles($Omega$) := \
  & (forall pi_l thin #kw("vis") thin ell thin Alpha_c thin alpha^? thin tau_f thin tau_s. \
  & quad #jread($Omega$, $pi_l$,
      $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
    arrow.r.double \
  & quad exists pi_b thin beta^? thin tau_p thin tau_c thin v_c. \
  & quad #jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)
    and pi_b pconcat [pcycle] prec.eq pi_l) \
  & and (forall pi_b thin ell thin Alpha_c thin beta_0 thin beta^? thin tau_(f,0) thin tau_f thin tau_p thin tau_s. \
  & quad #jread($Omega$, $pi_b$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$)
    arrow.r.double \
  & quad exists pi_l thin #kw("vis") thin beta thin tau'_f thin tau'_s thin v_c. \
  & quad #jread($Omega$, $pi_l$,
      $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau'_f$, $tau'_s$, $v_c$)$)
    and pi_l pconcat [ploan] prec.eq pi_b)
$

That is, every cyclic mutable loan lies *inside* its matching cyclic mutable
borrow, and every cyclic reserved borrow lies inside its matching
CRL's retained current value. Thus the cyclic pairs remaining in the
environment are truly necessary.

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
          $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
        quad Gamma tack.r #ldead($alpha^?$)
        quad Gamma tack.r alpha_0$,
      $#jwrite($Omega$, $pi$,
        $#avsb($ell$, $alpha_0$, $tau_0$, $emptyset$, $tau$)$,
        $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-SharedBorrow-Kill],
      $#jread($Omega$, $pi$,
          $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$)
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
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)
        quad Gamma tack.r #ldead($alpha^?$)
        quad Gamma tack.r alpha_0$,
      $#jwrite($Omega$, $pi$,
        $#avmb($ell$, $alpha_0$, $emptyset$, $tau_(p,0)$, $tau_p$, $v_c$)$,
        $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutableBorrow-Kill],
      $#jread($Omega$, $pi_b$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha_l$, $tau_f$, $tau_s$)$)
        quad #kw("disjoint") (pi_b, pi_l)$,
      $Gamma tack.r #ldead($alpha_0$)
        quad ((Gamma tack.r alpha_l) and alpha'_l = alpha_l
          or (Gamma tack.r #ldead($alpha_l$))
            and alpha'_l = emptyset)$,
      $#jwrite($Omega$, $pi_b$,
          $#avdmb($emptyset$, $tau_p$, $#tobc($v_c$)$, $#pnone$)$,
          $Omega'$)$,
      $#jread($Omega$, $pi_"src"$, $v_"src"$)
        quad #jouterloans($Gamma$, $Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$,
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
        quad #jouterloans($Gamma$, $Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$,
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
        $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$)$,
      $#jwrite($Omega$, $pi$,
        $#avcmb($ell$, $Alpha_c$, $emptyset$, $tau_p$, $tau_c$, $v_c$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableLoan],
      $#jread($Omega$, $pi$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
        quad Gamma tack.r #ldead($alpha^?$)$,
      $#jwrite($Omega$, $pi$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $emptyset$, $tau_f$, $tau_s$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-MutableBorrow-Cyclic],
      $#jread($Omega$, $pi_b$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$)
        quad #jread($Omega$, $pi_b pconcat [*] pconcat pi_l$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha_l$, $tau_f$, $tau_s$)$)$,
      $Gamma tack.r #ldead($alpha_0$)
        quad ((Gamma tack.r alpha_l) and alpha'_l = alpha_l
          or (Gamma tack.r #ldead($alpha_l$))
            and alpha'_l = emptyset)$,
      $#jwritety($v_c$, $pi_l$,
        $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha'_l$, $tau_f$, $tau_s$)$, $v'_c$)$,
      $#jwrite($Omega$, $pi_b$,
          $#avcmb($ell$, $Alpha_c$, $emptyset$, $tau_p$, $#tobc($v'_c$)$, $v'_c$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicMutableBorrow],
      $#jread($Omega$, $pi_b$, $#avcmb($ell$, $Alpha_c$, $beta^?$, $tau_p$, $tau_c$, $v_c$)$)
        quad #jread($Omega$, $pi_l$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$)
        quad #kw("disjoint") (pi_b, pi_l)$,
      $#jwrite($Omega$, $pi_b$,
          $#avdmb($emptyset$, $tau_p$, $tau_c$, $#pnone$)$,
          $Omega'$)$,
      $#jread($Omega$, $pi_"src"$, $v_"src"$)
        quad #jouterloans($Gamma$, $Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$,
          $Alpha_l$, $pi_l$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$,
        $Gamma$, $Alpha_l$, $#loansOf($Omega$)$, $v_c$,
        $tau_f :: tau_s$, $v_f$)$,
      $v'_f = #kw("if") thin #kw("vis") thin #kw("then")
        thin #avfml($alpha^?$, $v_f$) thin #kw("else") thin v_f$,
      $#jwrite($Omega'$, $pi_l$, $v'_f$, $Omega''$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega''$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-ReservedBorrow-Keep],
      $#jread($Omega$, $pi$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$)$,
      $Gamma tack.r #ldead($beta^?$) quad Gamma tack.r beta_0$,
      $#jwrite($Omega$, $pi$,
        $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
          $beta_0$, $emptyset$, $tau_(f,0)$, $tau_f$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-ReservedBorrow-Activate],
      $#jread($Omega$, $pi_l$,
        $#avrl($#kw("res")_l$, $ell$, $alpha_0$, $alpha_l^?$, $tau_(p,l)$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta_l^?$, $tau_(f,l)$, $tau_(s,l)$)$)$,
      $#jread($Omega$, $pi_b$,
        $#avrb($#kw("res")_b$, $ell$, $alpha_0$, $alpha_b$, $tau_(p,b)$, $tau_(s,b)$,
          $beta_0$, $beta_b^?$, $tau_(f,b,0)$, $tau_(f,b)$)$)$,
      $Gamma tack.r #ldead($alpha_0$) quad #kw("disjoint") (pi_l, pi_b)$,
      $#jread($Omega$, $pi_"src"$, $v_"src"$)
        quad #jouterloans($Gamma$, $Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$,
          $Alpha_b$, $pi_b$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$,
        $#plftfilter($Gamma$, $beta_0$, $Alpha_b$)$,
        $#loansOf($Omega$)$, $v_c$, $tau_(p,b) :: tau_(s,b)$, $v_p$)$,
      $v_b = #avmb($ell$, $beta_0$, $beta_b^?$, $tau_(f,b,0)$, $tau_(f,b)$, $v_p$)$,
      $v'_b = #kw("if") thin #kw("res")_b thin #kw("then")
        thin #avarb($alpha_b$, $#platest($tau_(p,b)$, $tau_(s,b)$)$,
          $beta_b^?$, $tau_(f,b)$, $v_b$)
        thin #kw("else") thin v_b$,
      $beta'_l = #ogetd($beta_l^?$, $beta_0$)
        quad #kw("vis")' = (#kw("vis") and beta_l^? != emptyset)$,
      $v_l = #avml($#kw("vis")'$, $ell$, $beta_0$, $beta'_l$, $tau_(f,l)$, $tau_(s,l)$)$,
      $v'_l = #kw("if") thin (#kw("vis") and beta_l^? = emptyset)
        thin #kw("then") thin #avfml($emptyset$, $v_l$)
        thin #kw("else") thin v_l$,
      $v''_l = #kw("if") thin #kw("res")_l thin #kw("then")
        thin #avarl($alpha_l^?$, $tau_(p,l)$, $#tobc($v_c$)$,
          $beta_l^?$, $#platest($tau_(f,l)$, $tau_(s,l)$)$, $v'_l$)
        thin #kw("else") thin v'_l$,
      $#jwrite($Omega$, $pi_l$, $v''_l$, $Omega_1$)
        quad #jwrite($Omega_1$, $pi_b$, $v'_b$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-ReservedBorrow-Cyclic],
      $#jread($Omega$, $pi_l$,
        $#avrl($#kw("res")_l$, $ell$, $alpha_0$, $alpha_l^?$, $tau_(p,l)$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta_l^?$, $tau_(f,l)$, $tau_(s,l)$)$)$,
      $#jreadty($v_c$, $Pi_b$,
        $#avrb($#kw("res")_b$, $ell$, $alpha_0$, $alpha_b$, $tau_(p,b)$, $tau_(s,b)$,
          $beta_0$, $beta_b^?$, $tau_(f,b,0)$, $tau_(f,b)$)$)$,
      $Gamma tack.r #ldead($alpha_0$)$,
      $v_b = #avcrb($ell$, $Alpha_c$, $beta_0$, $beta_b^?$, $tau_(f,b,0)$, $tau_(f,b)$, $tau_(p,b)$, $tau_(s,b)$)$,
      $v'_b = #kw("if") thin #kw("res")_b thin #kw("then")
        thin #avarb($alpha_b$, $#platest($tau_(p,b)$, $tau_(s,b)$)$,
          $beta_b^?$, $tau_(f,b)$, $v_b$)
        thin #kw("else") thin v_b$,
      $#jwritety($v_c$, $Pi_b$, $v'_b$, $v'_c$)$,
      $beta'_l = #ogetd($beta_l^?$, $beta_0$)
        quad #kw("vis")' = (#kw("vis") and beta_l^? != emptyset)$,
      $v_l = #avcrl($#kw("vis")'$, $ell$, $Alpha_c$, $beta_0$, $beta'_l$,
        $tau_(f,l)$, $tau_(s,l)$, $v'_c$)$,
      $v'_l = #kw("if") thin (#kw("vis") and beta_l^? = emptyset)
        thin #kw("then") thin #avfml($emptyset$, $v_l$)
        thin #kw("else") thin v_l$,
      $v''_l = #kw("if") thin #kw("res")_l thin #kw("then")
        thin #avarl($alpha_l^?$, $tau_(p,l)$, $#tobc($v'_c$)$,
          $beta_l^?$, $#platest($tau_(f,l)$, $tau_(s,l)$)$, $v'_l$)
        thin #kw("else") thin v'_l$,
      $#jwrite($Omega$, $pi_l$, $v''_l$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicReservedBorrow],
      $#jread($Omega$, $pi_l$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$)$,
      $#jread($Omega$, $pi_b$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta_b^?$, $tau_(b,0)$, $tau_b$, $tau_p$, $tau'_s$)$)
        quad #kw("disjoint") (pi_l, pi_b)$,
      $#jread($Omega$, $pi_"src"$, $v_"src"$)
        quad #jouterloans($Gamma$, $Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$,
          $Alpha_b$, $pi_b$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$,
        $#plftfilter($Gamma$, $beta_0$, $Alpha_b$)$,
        $#loansOf($Omega$)$, $v_c$, $tau_p :: tau'_s$, $v_p$)$,
      $#jwrite($Omega$, $pi_l$,
        $#avml($#kw("vis")$, $ell$, $beta_0$, $beta$, $tau_f$, $tau_s$)$, $Omega_1$)$,
      $#jwrite($Omega_1$, $pi_b$,
        $#avmb($ell$, $beta_0$, $beta_b^?$, $tau_(b,0)$, $tau_b$, $v_p$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicReservedBorrow-MutableReturn],
      $#jread($Omega$, $pi_l$,
        $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta_l$, $tau_f$, $tau_s$, $v_c$)$)$,
      $#jreadty($v_c$, $Pi_b$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta_b^?$, $tau_(b,0)$, $tau_b$, $tau_p$, $tau'_s$)$)$,
      $Gamma tack.r #ldead($beta_0$)$,
      $#jwritety($v_c$, $Pi_b$,
        $#avdmb($emptyset$, $tau_b$, $#platest($tau_p$, $tau'_s$)$, $#pnone$)$, $v'_c$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$,
        $#plftfilter($Gamma$, $beta_0$, $Alpha_c$)$,
        $#loansOf($Omega$)$, $v'_c$, $tau_p :: tau'_s$, $v_p$)$,
      $#jread($Omega$, $pi_"src"$, $v_"src"$)
        quad #jouterloans($Gamma$, $Omega$, $emptyset$, $pi_"src"$, $v_"src"$, $P_"src"$,
          $Alpha_l$, $pi_l$)$,
      $#psubtyped_val_sequence($cal(D)$, $Delta$, $Gamma$, $Alpha_l$,
        $#loansOf($Omega$)$, $v_p$, $tau_f :: tau_s$, $v_f$)$,
      $beta'_l = #kw("if") thin (Gamma tack.r #ldead($beta_l$))
        thin #kw("then") thin emptyset thin #kw("else") thin beta_l$,
      $v'_f = #kw("if") thin #kw("vis") thin #kw("then")
        thin #avfml($beta'_l$, $v_f$) thin #kw("else") thin v_f$,
      $#jwrite($Omega$, $pi_l$, $v'_f$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-CyclicReservedBorrow-Keep],
      $#jread($Omega$, $pi$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$)$,
      $Gamma tack.r #ldead($beta^?$) quad Gamma tack.r beta_0$,
      $#jwrite($Omega$, $pi$,
        $#avcrb($ell$, $Alpha_c$, $beta_0$, $emptyset$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-ActivatedReservedBorrow],
      $#jread($Omega$, $pi$,
        $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$)$,
      $alpha'^? = #kw("if") thin (Gamma tack.r #ldead($alpha^?$))
        thin #kw("then") thin emptyset thin #kw("else") thin alpha^?$,
      $beta'^? = #kw("if") thin (Gamma tack.r #ldead($beta^?$))
        thin #kw("then") thin emptyset thin #kw("else") thin beta^?$,
      $#jwrite($Omega$, $pi$,
        $#avarb($alpha'^?$, $tau_p$, $beta'^?$, $tau_f$, $v_b$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-ReservedLoan-Keep],
      $#jread($Omega$, $pi$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$)$,
      $Gamma tack.r #ldead($alpha^?$) quad Gamma tack.r alpha_0$,
      $#jwrite($Omega$, $pi$,
        $#avrl($#kw("res")$, $ell$, $alpha_0$, $emptyset$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-ActivatedReservedLoan],
      $#jread($Omega$, $pi$,
        $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$)$,
      $alpha'^? = #kw("if") thin (Gamma tack.r #ldead($alpha^?$))
        thin #kw("then") thin emptyset thin #kw("else") thin alpha^?$,
      $beta'^? = #kw("if") thin (Gamma tack.r #ldead($beta^?$))
        thin #kw("then") thin emptyset thin #kw("else") thin beta^?$,
      $#jwrite($Omega$, $pi$,
        $#avarl($alpha'^?$, $tau_p$, $tau_c$, $beta'^?$, $tau_f$, $v_l$)$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [ReorgEnd-EnlargeCyclicSets],
      $#jenlargecyc($Gamma$, $Omega$, $Omega'$)$,
      $#jreorgend($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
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
    let rb: &bool = &whole.0;       // hidden shared loan c around p.0, SB c

    *ra = rb;                       // creates the cycle
    // After we end mutable borrow ra, p has a value that looks like: `SL b (SL c true, SB c)`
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

Refinement is the reflexive-transitive closure of environment subtyping
and equality modulo compatible type annotations.

== Equality modulo compatible type annotations <sec-llbca-cyclic-refinement>

The $#prawcyclicrepr($cal(D)$, $v$, $v'$)$ judgement states that $v$ and $v'$
are equal modulo their type annotations, which must simply be compatible, and
modulo the visibility of their shared loans.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      column-gutter: 1.5em,
      row-gutter: 1.5em,
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-Literal],
        $$,
        $#prawcyclicrepr($cal(D)$,
          $#avliteral($#kw("transparent")$, $l i t$, symbol: $(s, #kw("vis"))^?$)$,
          $#avliteral($#kw("transparent")'$, $l i t$, symbol: $(s, #kw("vis"))^?$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-Var],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avvar($a$, $v$)$, $#avvar($a$, $v'$)$)$,
      ) $),
      $ #nrule(
        name: [EqModComp-Tuple],
        $#prawcyclicrepr($cal(D)$, $#ov($v$)$, $#ov($v'$)$)$,
        $#prawcyclicrepr($cal(D)$, $(#ov($v$))$, $(#ov($v'$))$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-Box],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avbox($v$)$, $#avbox($v'$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-MutableLoan],
        $#jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$,
          $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau'_f$, $tau'_s$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-MutableBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
        $#prawcyclicrepr($cal(D)$, $v_c$, $v'_c$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v_c$)$,
          $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau'_p$, $v'_c$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-DeadMutableBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
        $#jcompat($cal(D)$, $tau_c$, $tau'_c$)$,
        $#prawcyclicrepr($cal(D)$, $v^?$, $v'^?$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$,
          $#avdmb($alpha^?$, $tau'_p$, $tau'_c$, $v'^?$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-CyclicMutableLoan],
        $#jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$,
          $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau'_f$, $tau'_s$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-CyclicMutableBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)$,
        $#jcompat($cal(D)$, $tau_c$, $tau'_c$)$,
        $#prawcyclicrepr($cal(D)$, $v_c$, $v'_c$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v_c$)$,
          $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau'_p$, $tau'_c$, $v'_c$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-VirtualMutableLoan],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
        $#jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$,
          $#avvml($alpha_0$, $alpha$, $v'$, $tau'_f$, $tau'_s$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-FakeMutableLoan],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avfml($alpha^?$, $v$)$, $#avfml($alpha^?$, $v'$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-SharedLoan],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$,
          $#avsl($#kw("vis")'$, $ell$, $alpha^?$, $v'$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-SharedBorrow],
        $#jcompat($cal(D)$, $tau_0$, $tau'_0$)$,
        $#jcompat($cal(D)$, $tau$, $tau'$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$,
          $#avsb($ell$, $alpha_0$, $tau'_0$, $alpha^?$, $tau'$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-DeadSharedBorrow],
        $#jcompat($cal(D)$, $tau$, $tau'$)$,
        $#prawcyclicrepr($cal(D)$, $v^?$, $v'^?$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avdsb($alpha^?$, $tau$, $v^?$)$,
          $#avdsb($alpha^?$, $tau'$, $v'^?$)$)$,
      ) $,
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-ReservedBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
          quad #jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_p$, $tau$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$,
            $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$,
          $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau'_p$, $tau'_s$,
            $beta_0$, $beta^?$, $tau_(f,0)$, $tau'_f$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-ActivatedReservedBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
          quad #jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $#prawcyclicrepr($cal(D)$, $v_b$, $v'_b$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v_b$)$,
          $#avarb($alpha^?$, $tau'_p$, $beta^?$, $tau'_f$, $v'_b$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-CyclicReservedBorrow],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
          quad #jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_p$, $tau$)$,
        $#prawcyclicrepr($cal(D)$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$,
          $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau'_f$, $tau'_p$, $tau'_s$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-ReservedLoan],
        $v = #avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$,
        $v' = #avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau'_p$, $v'_c$,
          $#kw("vis")$, $beta_0$, $beta^?$, $tau'_f$, $tau'_s$)$,
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
          quad #jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)
          quad #prawcyclicrepr($cal(D)$, $v_c$, $v'_c$)$,
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-ActivatedReservedLoan],
        $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
          quad #jcompat($cal(D)$, $tau_c$, $tau'_c$)
          quad #jcompat($cal(D)$, $tau_f$, $tau'_f$)$,
        $#prawcyclicrepr($cal(D)$, $v_l$, $v'_l$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v_l$)$,
          $#avarl($alpha^?$, $tau'_p$, $tau'_c$, $beta^?$, $tau'_f$, $v'_l$)$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-CyclicReservedLoan],
        $v = #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v_c$)$,
        $v' = #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau'_f$, $tau'_s$, $v'_c$)$,
        $#jcompat($cal(D)$, $tau_f$, $tau'_f$)
          quad forall tau in tau'_s, #jcompat($cal(D)$, $tau'_f$, $tau$)$,
        $#prawcyclicrepr($cal(D)$, $v_c$, $v'_c$)$,
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
      ) $),
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-Adt],
        $(#kw("cons") arrow.l.r.double #ov($alpha^?$)^? = #pnone)
          quad (#kw("cons")' arrow.l.r.double #ov($alpha'^?$)^? = #pnone)$,
        $forall #ov($beta^?$)^? in {#ov($alpha^?$)^?, #ov($alpha'^?$)^?},
          forall #ov($gamma^?$).
          #ov($beta^?$)^? = #psome($#ov($gamma^?$)$) arrow.r.double
          exists T_d. #dlookup($cal(D)$, $Tau$) = T_d and
          #ov($gamma^?$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
        $forall #ov($alpha^?$), #ov($alpha'^?$).
          thin #ov($alpha^?$)^? = #psome($#ov($alpha^?$)$) and
          #ov($alpha'^?$)^? = #psome($#ov($alpha'^?$)$)
          arrow.r.double #ov($alpha^?$) = #ov($alpha'^?$)$,
        $#ov($tau$).#kw("length") = #ov($tau'$).#kw("length")
          quad forall j < #ov($tau$).#kw("length"),
            #jcompat($cal(D)$, $tau_j$, $tau'_j$)
          quad #prawcyclicrepr($cal(D)$, $#ov($upsilon$)$, $#ov($upsilon'$)$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avadt($Tau$, $n$, $#kw("cons")$, $#ov($alpha^?$)^?$,
            $#ov($tau$)$, $#ov($upsilon$)$)$,
          $#avadt($Tau$, $n$, $#kw("cons")'$, $#ov($alpha'^?$)^?$,
            $#ov($tau'$)$, $#ov($upsilon'$)$)$)$,
      ) $),
      $ #nrule(
        name: [EqModComp-Bottom],
        $#jcompat($cal(D)$, $tau$, $tau'$)$,
        $#prawcyclicrepr($cal(D)$, $v^?$, $v'^?$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avbot($v^?$, $tau$)$, $#avbot($v'^?$, $tau'$)$)$,
      ) $,
      [],
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-IfThenElse],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)
          quad #jcompat($cal(D)$, $tau$, $tau'$)$,
        $#prawcyclicrepr($cal(D)$,
          $#avite($s$, $b$, $v$, $tau$)$, $#avite($s$, $b$, $v'$, $tau'$)$)$,
      ) $),
    ),
    caption: [Equality modulo compatible type annotations],
  ) <fig-llbca-repr>
]

We lift #prawcyclicrepr($cal(D)$, $v$, $v'$) to lists of values,
optional values, and environments.

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      column-gutter: 1.5em,
      row-gutter: 1.5em,
      $ #nrule(
        name: [EqModComp-List-Nil],
        $$,
        $#prawcyclicrepr($cal(D)$, $[]$, $[]$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-List-Cons],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)
          quad #prawcyclicrepr($cal(D)$, $v_s$, $v'_s$)$,
        $#prawcyclicrepr($cal(D)$, $v :: v_s$, $v' :: v'_s$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-None],
        $$,
        $#prawcyclicrepr($cal(D)$, $#pnone$, $#pnone$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-Some],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)$,
        $#prawcyclicrepr($cal(D)$, $#psome($v$)$, $#psome($v'$)$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-Env-Empty],
        $$,
        $#prawcyclicrepr($cal(D)$, $[]$, $[]$)$,
      ) $,
      $ #nrule(
        name: [EqModComp-Env-Frame],
        $#prawcyclicrepr($cal(D)$, $Omega$, $Omega'$)$,
        $#prawcyclicrepr($cal(D)$, $#eframe :: Omega$, $#eframe :: Omega'$)$,
      ) $,
      grid.cell(colspan: 2,
      $ #nrule(
        name: [EqModComp-Env-Binding],
        $#prawcyclicrepr($cal(D)$, $v$, $v'$)
          quad #prawcyclicrepr($cal(D)$, $Omega$, $Omega'$)$,
        $#prawcyclicrepr($cal(D)$,
          $#ebinding($b$, $v$) :: Omega$,
          $#ebinding($b$, $v'$) :: Omega'$)$,
      ) $),
    ),
    caption: [Equality modulo compatible type annotations (lists, optional values and environments)],
  ) <fig-llbca-repr-lifts>
]

== Refinement rules <sec-llbca-refinement-generators>

#[
  #show figure: set block(breakable: true)
  #figure(
    grid(
      columns: 2,
      row-gutter: 1.5em,
      $ #nrule(
        name: [Refine-Subtype],
        $#jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      ) $,
      $ #nrule(
        name: [Refine-EqModComp],
        $#prawcyclicrepr($cal(D)$, $Omega$, $Omega'$)$,
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$)$,
      ) $,
      $ #nrule(
        name: [Refine-Refl],
        $$,
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega$)$,
      ) $,
      $ #nrule(
        name: [Refine-Trans],
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $Omega_1$)$,
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $Omega_2$)$,
        $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega_0$, $Omega_2$)$,
      ) $,
    ),
    caption: [#llbca environment refinement],
  ) <fig-llbca-refinement>
]

= Statement evaluation <sec-llbca-statements>

For symbolic switching, $#pexpand($s$, $b$, $v$)$ traverses all the concrete values,
including the hidden ones, and applies BC's $#kw("expand")$ to every type which
is not used for layout information. It is defined as follows (on BC types,
$#kw("expand")$ is BC's $#kw("expand")$; we lift $#kw("expand")$ pointwise to
lists and optional values):
#[
#show math.equation: set block(breakable: true)
$
  & #pexpand($s$, $b$, $#avlit($(s', #kw("vis"))^?$, $v_"lit"$)$) ::= \
  & quad #avlit($(s', #kw("vis"))^?$, $v_"lit"$) \
  & #pexpand($s$, $b$, $#avvar($a$, $v$)$) ::= #avvar($a$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $(#ov($v$))$) ::= (#pexpand($s$, $b$, $#ov($v$)$)) \
  & #pexpand($s$, $b$, $#avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $tau_f$, $tau_s$)$) ::= \
  & quad #avml($#kw("vis")$, $ell$, $alpha_0$, $alpha$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $tau_s$)$) \
  & #pexpand($s$, $b$, $#avmb($ell$, $alpha_0$, $alpha^?$, $tau_(p,0)$, $tau_p$, $v$)$) ::= \
  & quad #avmb($ell$, $alpha_0$, $alpha^?$, $#pexpand($s$, $b$, $tau_(p,0)$)$, $#pexpand($s$, $b$, $tau_p$)$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avdmb($alpha^?$, $tau_p$, $tau_c$, $v^?$)$) ::= \
  & quad #avdmb($alpha^?$, $#pexpand($s$, $b$, $tau_p$)$, $#pexpand($s$, $b$, $tau_c$)$, $#pexpand($s$, $b$, $v^?$)$) \
  & #pexpand($s$, $b$, $#avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $tau_f$, $tau_s$)$) ::= \
  & quad #avcml($#kw("vis")$, $ell$, $Alpha_c$, $alpha^?$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $tau_s$)$) \
  & #pexpand($s$, $b$, $#avcmb($ell$, $Alpha_c$, $alpha^?$, $tau_p$, $tau_c$, $v$)$) ::= \
  & quad #avcmb($ell$, $Alpha_c$, $alpha^?$, $#pexpand($s$, $b$, $tau_p$)$, $#pexpand($s$, $b$, $tau_c$)$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avvml($alpha_0$, $alpha$, $v$, $tau_f$, $tau_s$)$) ::= \
  & quad #avvml($alpha_0$, $alpha$, $#pexpand($s$, $b$, $v$)$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $tau_s$)$) \
  & #pexpand($s$, $b$, $#avfml($alpha^?$, $v$)$) ::= #avfml($alpha^?$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avsl($#kw("vis")$, $ell$, $alpha^?$, $v$)$) ::= \
  & quad #avsl($#kw("vis")$, $ell$, $alpha^?$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avsb($ell$, $alpha_0$, $tau_0$, $alpha^?$, $tau$)$) ::= \
  & quad #avsb($ell$, $alpha_0$, $#pexpand($s$, $b$, $tau_0$)$, $alpha^?$, $#pexpand($s$, $b$, $tau$)$) \
  & #pexpand($s$, $b$, $#avdsb($alpha^?$, $tau$, $v^?$)$) ::= \
  & quad #avdsb($alpha^?$, $#pexpand($s$, $b$, $tau$)$, $#pexpand($s$, $b$, $v^?$)$) \
  & #pexpand($s$, $b$, $#avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $tau_p$, $tau_s$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$)$) ::= \
  & quad #avrb($#kw("res")$, $ell$, $alpha_0$, $alpha$, $#pexpand($s$, $b$, $tau_p$)$, $#pexpand($s$, $b$, $tau_s$)$, $beta_0$, $beta^?$, $#pexpand($s$, $b$, $tau_(f,0)$)$, $#pexpand($s$, $b$, $tau_f$)$) \
  & #pexpand($s$, $b$, $#avarb($alpha^?$, $tau_p$, $beta^?$, $tau_f$, $v$)$) ::= \
  & quad #avarb($alpha^?$, $#pexpand($s$, $b$, $tau_p$)$, $beta^?$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $tau_(f,0)$, $tau_f$, $tau_p$, $tau_s$)$) ::= \
  & quad #avcrb($ell$, $Alpha_c$, $beta_0$, $beta^?$, $#pexpand($s$, $b$, $tau_(f,0)$)$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $tau_p$)$, $#pexpand($s$, $b$, $tau_s$)$) \
  & #pexpand($s$, $b$, $#avrl($#kw("res")$, $ell$, $alpha_0$, $alpha^?$, $tau_p$, $v$, $#kw("vis")$, $beta_0$, $beta^?$, $tau_f$, $tau_s$)$) ::= \
  & quad #kw("RL") thin #kw("res") thin ell thin (alpha_0, alpha^?) thin
    (#pexpand($s$, $b$, $tau_p$) | #pexpand($s$, $b$, $v$)) thin #kw("vis") \
  & quad quad (beta_0, beta^?) thin #pexpand($s$, $b$, $tau_f$) thin #pexpand($s$, $b$, $tau_s$) \
  & #pexpand($s$, $b$, $#avarl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$, $v$)$) ::= \
  & quad #avarl($alpha^?$, $#pexpand($s$, $b$, $tau_p$)$, $#pexpand($s$, $b$, $tau_c$)$, $beta^?$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $tau_f$, $tau_s$, $v$)$) ::= \
  & quad #avcrl($#kw("vis")$, $ell$, $Alpha_c$, $beta_0$, $beta$, $#pexpand($s$, $b$, $tau_f$)$, $#pexpand($s$, $b$, $tau_s$)$, $#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avbox($v$)$) ::= #avbox($#pexpand($s$, $b$, $v$)$) \
  & #pexpand($s$, $b$, $#avadt($Tau$, $n$, $#lltrue$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($v$)$)$) ::= \
  & quad #avadt($Tau$, $n$, $#lltrue$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#pexpand($s$, $b$, $#ov($v$)$)$) \
  & #pexpand($s$, $b$, $#avadt($Tau$, $n$, $#llfalse$, $#ov($alpha^?$)^?$, $#ov($tau$)$, $#ov($v$)$)$) ::= \
  & quad #avadt($Tau$, $n$, $#llfalse$, $#ov($alpha^?$)^?$, $#pexpand($s$, $b$, $#ov($tau$)$)$, $#pexpand($s$, $b$, $#ov($v$)$)$) \
  & #pexpand($s$, $b$, $#avbot($v^?$, $tau$)$) ::= #avbot($#pexpand($s$, $b$, $v^?$)$, $tau$) \
  & #pexpand($s$, $b$, $#avite($s'$, $b'$, $v$, $tau$)$) ::= \
  & quad #kw("if") thin s = s' thin #kw("then") thin #pexpand($s$, $b$, $v$) \
  & quad #kw("else") thin #avite($s'$, $b'$, $#pexpand($s$, $b$, $v$)$, $#pexpand($s$, $b$, $tau$)$)
$
]
We lift $#kw("expand")$ and $#symbof($v$)$ to environments pointwise over all
bindings, preserving binders and frame delimiters.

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
    &::= #ebinding($\_$, $v$), #epopframe($Omega$)
$

$
  #denvcall($f_d$, $sigma$, $#ov($v$)$) ::=
    & #ov($x_#kw("local") |-> #avbot($#pnone$, $#tsubst($sigma$, $tau_#kw("local")$)$)$), \
    & #ov($x_#kw("arg") |-> v$), \
    & #xout |-> #avbot($#pnone$,
          $#tsubst($sigma$, $#dfield($f_d$, "output")$)$)
$

We write $#plfts($x$)$ for the set of lifetimes occurring in the type, value
or environment $x$. For an environment, this collects lifetimes from its values, including their
embedded BC types.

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
        quad #jcompat($cal(D)$, $v_"rv"$, $v_"dest"$)$,
      $#poverwritable($(\_ |-> v_"rv", Omega_1)$, $v_"dest"$)$,
      $#jwrite($Omega_1$, $pi_"dest"$, $v_"rv"$, $Omega_2$)
        quad Omega' = #epushanon($Omega_2$, $v_"dest"$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eassign($p$, $r v$)$, $#ostate($#runit$, $Gamma$, $Omega'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Free],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $#avbox($v$)$, $pi$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $v$)
        quad #jcompat($cal(D)$, $tau_b$, $#tbox($#tobc($v$)$)$)$,
      $#poverwritable($Omega$, $v$)$,
      $#jwrite($Omega$, $pi$, $#avbot($#pnone$, $tau_b$)$, $Omega_1$)
        quad Omega' = #epushanon($Omega_1$, $v$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$, $#efree($p$)$,
        $#ostate($#runit$, $Gamma$, $Omega'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Branch],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avliteral($#kw("transparent")$, $l i t_i$, symbol: $(s, #kw("vis"))^?$)$, $pi$)
        quad #jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
          $b_i$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eswitch($p$, $| #ov($l i t_i arrow.r b$)$,
          $(| \_ arrow.r b_"other")^?$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Fallback],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avliteral($#kw("transparent")$, $l i t$, symbol: $(s, #kw("vis"))^?$)$, $pi$)
        quad forall i, thin l i t_i != l i t$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $b_"other"$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eswitch($p$, $| #ov($l i t_i arrow.r b$)$,
          $| \_ arrow.r b_"other"$)$, $o$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Match],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        avadt($Tau$, $c$, $#kw("cons")$, $#ov($alpha^?$)^?$,
          $#ov($tau$)$, $#ov($v$)$), $pi$)
        quad n_l = c$,
      $#jrefine($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega_l$)$,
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
      $forall j, thin #pwellformed($cal(D)$, $Delta$, $tau_j$)$,
      $m = #ov($o p$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")
        quad forall i, thin sigma(#dat($f_d$, "lifetimes", $i$)) = alpha_i
        quad forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) = tau_j$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$,
          $o p_k$, $v_k$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $forall k < m, thin #phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$,
        $v_k$, $#tsubst($sigma$, $(#dat($f_d$, "inputs", $k$)).#kw("type")$)$)$,
      $#psubstfresh($sigma$, $f_d$, $Gamma$, $#ov($alpha$)$, $#ov($tau$)$,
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
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_2$)$),
        thin #poverwritable($Omega'_2$, $v$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma'$, $Omega'_2$, $#emove($#xout$)$,
        $v_"out"$, $Omega'_3$)$,
      $forall (#ebinding($b$, $v$)) in #ebindings($#ecurframe($Omega'_3$)$),
        thin #jforgetv($cal(D)$, $Delta$, $Gamma'$, $emptyset$,
          $#kw("false")$, $v$)$,
      $Omega'_4 = #epopframe($Omega'_3$)
        quad #jplaceg($Gamma$, $Omega'_4$, $p$, $#kmut$,
          $v_"dest"$, $pi_"dest"$)
        quad #jcompat($cal(D)$, $v_"out"$, $v_"dest"$)$,
      $#jforgetv($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$,
          $v_"dest"$)$,
      $#poverwritable($(\_ |-> v_"out", Omega'_4)$, $v_"dest"$)$,
      $#jwrite($Omega'_4$, $pi_"dest"$, $v_"out"$, $Omega'_5$)
        quad Omega'' = #epushanon($Omega'_5$, $v_"dest"$)$,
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
      $forall j, thin #pwellformed($cal(D)$, $Delta$, $tau_j$)$,
      $m = #ov($o p$).#kw("length") = #dfield($f_d$, "inputs").#kw("length")
        quad forall i, thin sigma(#dat($f_d$, "lifetimes", $i$)) = alpha_i
        quad forall j, thin sigma(#dat($f_d$, "typeVars", $j$)) = tau_j$,
      $forall k < m, thin #jeval($cal(D)$, $Delta$, $Gamma$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_k)$,
          $o p_k$, $v_k$,
          $(\_ |-> v_(k-1), ..., \_ |-> v_0, Omega_(k+1))$)$,
      $forall k < m, thin #phas_type($cal(D)$, $Delta$, $Gamma$, $emptyset$,
        $v_k$, $#tsubst($sigma$, $(#dat($f_d$, "inputs", $k$)).#kw("type")$)$)$,
      $#psubstfresh($sigma$, $f_d$, $Gamma$, $#ov($alpha$)$, $#ov($tau$)$,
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
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Eval-Switch-Symbolic],
      $#jplaceg($Gamma$, $#tobc($Omega$)$, $p$, $#kimmut$,
        $#tsymb($s$, $#tbool$)$, $pi_"BC"$)$,
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#avliteral($#kw("transparent")$, $c$, symbol: $(s', #kw("vis"))^?$)$, $pi$)
        quad c in {#lltrue, #llfalse}$,
      $#jevalblockfuel($cal(D)$, $Delta$, $Gamma$,
        $#pexpand($s$, $c$, $Omega$)$, $n$, $b_c$, $o$)$,
      $#jevalstmtfuel($cal(D)$, $Delta$, $Gamma$, $Omega$, $n$,
        $#eswitch($p$, $#lltrue arrow.r b_"true" | #llfalse arrow.r b_"false"$,
          $$)$, $o$)$,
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
